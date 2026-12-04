import ECDSAAdd.Submission.Entrant.MainW2A
import ECDSAAdd.Submission.Entrant.CarryReadout
open ECDSAAdd

/-! Entry module. Four more constant-control Toffolis at the head of the backward walk of `postG`
(section `PostCut`), on top of the certificate `PortalCut.A2.certificateP12` of `MainW2A`. -/

namespace ECDSAAdd.Entrant.StairPacket.PostCut
open ECDSAAdd Arithmetic Challenge Baselines MappedCompressed Secp256k1 BalancedField DirectSkywalk OB5
open StairConcreteAssembly Stair44Resources StairHostsSchedule Stair44Outer
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
open WindowParityCaller WindowFieldCosts W2A_Peephole W2A_Cert SignLoanCore SignLoanCore_h31
open ECDSAAdd.Entrant.StairPacket.HeldAnd (Gk Go Gt Fk Gk_app Go_app fr_app ren_app)
open PortalCut PortalCut.A2
open ECDSAAdd.Entrant.StairPacket.OneCtl (mrg)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

/-! ### Kernel-fast helpers -/

/-- Accumulator form of `shiftZeroLeft` (linear kernel unfolding). -/
def szlOnto : List Wire → Program → Program
  | a :: b :: bs, acc => szlOnto (b :: bs) ([.CX a b, .CX b a] ++ acc)
  | _, acc => acc

theorem szlOnto_eq (xs : List Wire) (acc : Program) :
    szlOnto xs acc = JointOdd1588.shiftZeroLeft xs ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b bs => simp only [szlOnto, JointOdd1588.shiftZeroLeft, ih, List.append_assoc]

theorem get4 {f : Aff → Option Aff} {a b c d a' b' c' d' : Aff}
    (h : [a, b, c, d].mapM f = some [a', b', c', d']) :
    f a = some a' ∧ f b = some b' ∧ f c = some c' ∧ f d = some d' := by
  simp only [List.mapM_cons, List.mapM_nil] at h
  cases ha : f a <;> cases hb : f b <;> cases hc : f c <;> cases hd : f d <;> simp_all

/-- A decidable sufficient test for membership in the caller domain. -/
def inC (q : Nat) : Bool :=
  (Nat.ble 16 q && Nat.blt q 2330) || Nat.beq q 2416 || Nat.beq q 2425 || Nat.beq q 2426 || Nat.beq q 2427

theorem inC_sound {q : Wire} (h : inC q = true) : q ∈ StairSemanticFinal.callerDomain := by
  simp only [inC, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
  rcases h with (((⟨h1, h2⟩ | h) | h) | h) | h
  · exact SwapPair.caller_of_range h1 h2
  · subst h; exact StairSemanticFinal.base_mem_caller 2400 (by decide)
  · subst h; exact StairSemanticFinal.base_mem_caller 2409 (by decide)
  · subst h; exact StairSemanticFinal.base_mem_caller 2410 (by decide)
  · subst h; exact StairSemanticFinal.base_mem_caller 2411 (by decide)

def corrOK : List Correction → Bool
  | [] => true
  | .Z t :: cs => inC t && corrOK cs
  | .CZ a b :: cs => inC a && inC b && corrOK cs

def instrOK : Instr → Bool
  | .X t => inC t
  | .CX c t => inC c && inC t
  | .CCX a b t => inC a && inC b && inC t
  | .measureX t c0 c1 => inC t && corrOK c0 && corrOK c1

theorem corr_sound : ∀ (cs : List Correction), corrOK cs = true →
    correctionWires cs ⊆ StairSemanticFinal.callerDomain
  | [], _ => by intro q hq; simp [correctionWires] at hq
  | .Z t :: cs, h => by
    simp only [corrOK, Bool.and_eq_true] at h
    intro q hq
    simp only [correctionWires, Finset.mem_union, Finset.mem_singleton] at hq
    rcases hq with hq | hq
    · subst hq; exact inC_sound h.1
    · exact corr_sound cs h.2 hq
  | .CZ a b :: cs, h => by
    simp only [corrOK, Bool.and_eq_true] at h
    intro q hq
    simp only [correctionWires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with (hq | hq) | hq
    · subst hq; exact inC_sound h.1.1
    · subst hq; exact inC_sound h.1.2
    · exact corr_sound cs h.2 hq

theorem instr_sound (i : Instr) (h : instrOK i = true) : i.wires ⊆ StairSemanticFinal.callerDomain := by
  intro q hq
  cases i with
  | X t =>
    simp only [Instr.wires, Finset.mem_singleton] at hq; subst hq; exact inC_sound h
  | CX c t =>
    simp only [instrOK, Bool.and_eq_true] at h
    simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with hq | hq <;> subst hq
    · exact inC_sound h.1
    · exact inC_sound h.2
  | CCX a b t =>
    simp only [instrOK, Bool.and_eq_true] at h
    simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with hq | hq | hq <;> subst hq
    · exact inC_sound h.1.1
    · exact inC_sound h.1.2
    · exact inC_sound h.2
  | measureX t c0 c1 =>
    simp only [instrOK, Bool.and_eq_true] at h
    simp only [Instr.wires, Finset.mem_union, Finset.mem_singleton] at hq
    rcases hq with (hq | hq) | hq
    · subst hq; exact inC_sound h.1.1
    · exact corr_sound c0 h.1.2 hq
    · exact corr_sound c1 h.2 hq

theorem prog_sound : ∀ (P : Program), P.all instrOK = true → wires P ⊆ StairSemanticFinal.callerDomain
  | [], _ => by intro q hq; simp [wires] at hq
  | i :: P, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    intro q hq
    simp only [wires, Finset.mem_union] at hq
    rcases hq with hq | hq
    · exact instr_sound i h.1 hq
    · exact prog_sound P h.2 hq

/-! ### The tail of `YMf`: the raw window, its kernel check and its placement -/

open ECDSAAdd.Entrant.JointOdd1588 MappedCompressed OffsetBorrowedCanonical Rolling1588 StairWireCheck
  StairFirstPacketKernel StairFirstPacketHosted BalancedCircuit JointInverse1588 in
/-- The raw tail of the first packet core (`firstCoreOdd _ false`), from `unshiftHalfOdd` of the
padded `D` row on: rest of the row, last `d3` triple, carry-loan restore and the first encode. -/
def Bt : Program :=
  renameProgram (Equiv.swap (base 768) (base 0))
    (renameProgram (Equiv.swap (base 719) (base 1032))
      (unshiftHalfOdd portsJ ++ ([.CCX (base 1028) (base 1) portsJ.lower] ++
        (signComplement portsJ.lower portsJ.r ++ ([.measureX portsJ.lower [] [.CZ (base 1028) (base 1)]] ++
          eraseCopy (base 1028) portsJ.r portsJ.y))) ++ [.X (base 1)]) ++ triple 2 3 4 d3) ++
    (G0CarryLoan5.restore (base 1028) (base 0) ++ Prefix1590.firstEncode)

def place (P : Program) : Program :=
  Gk (StairSchedule.fieldRename (StairLoan.rebindMany StairSchedule.exclusiveRoles
    (StairConcreteAssembly.hostPlan.firstPacket false)
    (renameProgram (OB5.sig 511) (renameProgram (shifted (Placement5.pi 0)) P))))

/-- The placed tail of `YMf`. -/
def Tk : Program := place Bt

theorem rebindMany_app : ∀ (rs hs : List Wire) (a b : Program),
    StairLoan.rebindMany rs hs (a ++ b) = StairLoan.rebindMany rs hs a ++ StairLoan.rebindMany rs hs b
  | r :: rs, h :: hs, a, b => by
    simp only [StairLoan.rebindMany, rebindMany_app rs hs a b, ren_app]
  | [], _, a, b => by simp only [StairLoan.rebindMany]
  | _ :: _, [], a, b => by simp only [StairLoan.rebindMany]

theorem place_app (a b : Program) : place (a ++ b) = place a ++ place b := by
  simp only [place, ren_app, rebindMany_app, fr_app, Gk_app]

open ECDSAAdd.Entrant.JointOdd1588 MappedCompressed OffsetBorrowedCanonical Rolling1588 StairWireCheck
  StairFirstPacketKernel StairFirstPacketHosted in
theorem core_suffix : Bt <:+ firstCoreOdd WindowCallerCosts.oddFirstHalf false := by
  simp only [firstCoreOdd, firstBodyShortOdd, firstJointBackOdd, G0CarryLoan5.program, Bt, paddedD_odd,
    jointD_odd, programD_odd, Bool.false_eq_true, ↓reduceIte, ren_app, List.append_assoc]
  repeat first | with_reducible exact List.suffix_refl _ |
    with_reducible refine List.IsSuffix.trans ?_ (List.suffix_append _ _)

theorem ymf_suffix : Tk <:+ Gk OneCtl.YMf := by
  obtain ⟨X, hX⟩ := core_suffix
  have h : Gk (StairSchedule.fieldRename (StairLoan.rebindMany StairSchedule.exclusiveRoles
      (StairConcreteAssembly.hostPlan.firstPacket false)
      (JointOdd1588.placedFirstPacketOdd WindowCallerCosts.oddFirstHalf false))) = place X ++ Tk := by
    rw [Tk, ← place_app, hX]; rfl
  simp only [OneCtl.YMf, Gk_app, List.append_assoc, h]
  repeat first | with_reducible exact List.suffix_refl _ |
    with_reducible refine List.IsSuffix.trans ?_ (List.suffix_append _ _)

open ECDSAAdd.Entrant.JointOdd1588 BalancedCircuit in
/-- Raw check: the four forms are constants at the end of the raw tail (wire `528` is reset 1288
gates back, `734` 1918, `780` 2053, `872`/`873` 427/426). -/
theorem bt_pull : pullSM Bt.reverse [(true, [528]), (true, [734, 734, 780, 528, 873, 872]),
    (true, [528, 873, 873]), (false, [734, 734, 780, 528, 873, 872])] =
    some [(true, []), (true, []), (true, []), (false, [])] := by
  simp only [Bt, unshiftHalfOdd, addHalfOdd, List.append_assoc]
  simp only [← ParkAInputFast.mappedAddTail_eq, ← szlOnto_eq]
  decide +kernel

open ECDSAAdd.Entrant.JointOdd1588 BalancedCircuit in
theorem bt_dom : wires Bt ⊆ StairSemanticFinal.callerDomain := by
  apply prog_sound
  simp only [Bt, unshiftHalfOdd, addHalfOdd, List.append_assoc]
  simp only [← ParkAInputFast.mappedAddTail_eq, ← szlOnto_eq]
  decide +kernel

theorem roles_ok : ∀ r ∈ StairSchedule.exclusiveRoles, r ∈ StairSemanticFinal.callerDomain := by
  have h : StairSchedule.exclusiveRoles.all inC = true := by decide +kernel
  exact fun r hr => inC_sound (List.all_eq_true.mp h r hr)

theorem hosts_ok : ∀ r ∈ StairConcreteAssembly.hostPlan.firstPacket false, r ∈ StairSemanticFinal.callerDomain := by
  have h : (StairConcreteAssembly.hostPlan.firstPacket false).all inC = true := by decide +kernel
  exact fun r hr => inC_sound (List.all_eq_true.mp h r hr)

def RB : Equiv.Perm Wire :=
  StairArchiveInactive.rebinder StairSchedule.exclusiveRoles (StairConcreteAssembly.hostPlan.firstPacket false)

/-- The renaming of a raw form into `Gk`'s input coordinates. -/
def fIn (e : Aff) : Aff :=
  Aff.rename (Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host)
    (Aff.rename HostOB5.hostSwap (Aff.rename RB
      (Aff.rename (OB5.sig 511) (Aff.rename (shifted (Placement5.pi 0)) e))))

def BtIn : Program :=
  renameProgram (Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host)
    (renameProgram HostOB5.hostSwap (renameProgram RB
      (renameProgram (OB5.sig 511) (renameProgram (shifted (Placement5.pi 0)) Bt))))

theorem tk_eq : Tk = Gk BtIn := by
  rw [Tk, place, StairSchedule.fieldRename, StairSchedule.parityRename, StairArchiveInactive.hosts_eq]
  rfl

theorem btIn_dom : wires BtIn ⊆ StairSemanticFinal.callerDomain := by
  have h := StairSemanticFinal.fieldRename_caller _ (StairSemanticFinal.rebindMany_caller _ _ _ roles_ok hosts_ok
    (StairSemanticFinal.rename_caller _ (StairSemanticFinal.preserves_sig 511 (by decide)) _
      (StairSemanticFinal.rename_caller _ (StairSemanticFinal.preserves_shifted_pi 0 (by decide)) _ bt_dom)))
  rw [StairSchedule.fieldRename, StairSchedule.parityRename, StairArchiveInactive.hosts_eq] at h
  exact h

theorem tk_tr {e e' : Aff} (h : pullP Bt e = some e') (hd : (fIn e).2.all inC = true) :
    pullP Tk ((fIn e).rename Fk) = some ((fIn e').rename Fk) := by
  have h1 := pullP_rename (Equiv.injective (shifted (Placement5.pi 0))) h
  have h2 := pullP_rename (OB5.sig_injective 511 (by decide)) h1
  have h3 := pullP_rename (Equiv.injective RB) h2
  have h4 := pullP_rename (Equiv.injective (Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host))
    (pullP_rename HostOB5.hostSwap_injective h3)
  rw [tk_eq]
  exact pullP_Gk btIn_dom (fun q hq => inC_sound (List.all_eq_true.mp hd q hq)) h4

theorem tk_all : pullP Tk (true, [4627]) = some (true, []) ∧
    pullP Tk (true, [5403, 5403, 5404, 4627, 89, 88]) = some (true, []) ∧
    pullP Tk (true, [4627, 89, 89]) = some (true, []) ∧
    pullP Tk (false, [5403, 5403, 5404, 4627, 89, 88]) = some (false, []) := by
  have h := bt_pull
  rw [pullSM_rev] at h
  obtain ⟨h1, h2, h3, h4⟩ := get4 h
  have m1 := tk_tr h1 (by decide +kernel)
  have m2 := tk_tr h2 (by decide +kernel)
  have m3 := tk_tr h3 (by decide +kernel)
  have m4 := tk_tr h4 (by decide +kernel)
  have r1 : (fIn (true, [528])).rename Fk = (true, [4627]) := by decide +kernel
  have r2 : (fIn (true, [734, 734, 780, 528, 873, 872])).rename Fk = (true, [5403, 5403, 5404, 4627, 89, 88]) := by
    decide +kernel
  have r3 : (fIn (true, [528, 873, 873])).rename Fk = (true, [4627, 89, 89]) := by decide +kernel
  have r4 : (fIn (false, [734, 734, 780, 528, 873, 872])).rename Fk = (false, [5403, 5403, 5404, 4627, 89, 88]) := by
    decide +kernel
  rw [r1] at m1; rw [r2] at m2; rw [r3] at m3; rw [r4] at m4
  exact ⟨m1, m2, m3, m4⟩

/-! ### The head of `postG`: `firstUnpackHead` and the head of the backward walk -/

/-- `firstUnpackHead` as placed in `postG`. -/
def UH : Program := Go (Stair44Outer.phasePlace WindowWalkCosts.firstUnpackHead)

def MC : Program := Shadow20.MergeCut.reverse true

/-- The head of the backward walk as placed in `postG`. -/
def MR : Program := Go (Stair44Outer.phasePlace (renameProgram Stair44WalkMap.rest MC))

def Wh : Program := Shadow7.exitRestoreP 425 true ++ (Shadow20.MixedWindow.unpackW true 425 415 ++ Shadow20.MergeCut.headT)

abbrev PD : Program := Shadow20.MergeCut.portD

open Shadow20.MergeCut in
theorem mc_split : ∃ R, MC = Wh ++ (PD ++ R) := by
  have s1 : MC = (interiorRC true).flatten := rfl
  have s2 : ∃ T, interiorRC true = interiorPrefixR true ++ T := ⟨_, rfl⟩
  have s3 : ∃ T, interiorPrefixR true = reversePrefixX true ++ T := ⟨_, rfl⟩
  have s4 : reversePrefixX true = [Shadow7.exitRestoreP 425 true, Shadow20.MixedWindow.unpackW true 425 415, headT,
     portD, ParkEndpoint425.parkInvP425, unleaveX] := by
    simp only [reversePrefixX, ↓reduceIte]
  obtain ⟨T2, h2⟩ := s2
  obtain ⟨T3, h3⟩ := s3
  rw [s1, h2, h3, s4]
  refine ⟨[ParkEndpoint425.parkInvP425, unleaveX].flatten ++ (T3 ++ T2).flatten, ?_⟩
  simp only [Wh, PD, List.cons_append, List.flatten_cons, List.flatten_append, List.append_assoc]

theorem pp_app (a b : Program) :
    Stair44Outer.phasePlace (a ++ b) = Stair44Outer.phasePlace a ++ Stair44Outer.phasePlace b := by
  simp only [Stair44Outer.phasePlace, Stair44Outer.kernelPlace, ren_app]

theorem gp (X : Program) : Go (Stair44Outer.phasePlace X) = Gk (renameProgram Rolling1588Lifetime.phaseHost X) := rfl

theorem relabel_fast : StairPhysicalLayout.phaseRelabel =
    fun q => StairPlaceFast.phaseHostB (StairPlaceFast.fieldPlaceB q) := by
  funext q
  rw [StairPhysicalLayout.phaseRelabel, StairPlaceFast.phaseHost_eqB, StairPlaceFast.fieldPlace_eqB]

/-- Raw check through `firstUnpackHead` (with its relabelling in kernel-fast form). -/
theorem fuh_checks : WindowWalkCosts.firstUnpackHead.length = 2731 ∧
    pullSM WindowWalkCosts.firstUnpackHead.reverse [(true, [528]), (true, [528, 873, 872]), (true, [528, 873, 873]),
      (false, [528, 873, 872])] =
    some [(true, [528]), (true, [1560, 1560, 1561, 528, 873, 872]), (true, [528, 873, 873]),
      (false, [1560, 1560, 1561, 528, 873, 872])] := by
  simp only [WindowWalkCosts.firstUnpackHead, relabel_fast]
  decide +kernel

/-- Raw check through the first three pieces of the backward walk. -/
theorem wh_checks : Wh.length = 2601 ∧
    pullSM Wh.reverse [(true, [528]), (true, [1615, 872]), (true, [1615, 873]), (false, [1615, 872])] =
    some [(true, [528]), (true, [528, 873, 872]), (true, [528, 873, 873]), (false, [528, 873, 872])] := by
  decide +kernel

/-- Raw checks in the portal piece: the four Toffolis and the pulls from them back to its start. -/
theorem pd_checks :
    pullP (PD.take 107) (false, [528]) = some (true, [528]) ∧
    pullP (PD.take 254) (false, [872]) = some (true, [1615, 872]) ∧
    pullP (PD.take 255) (false, [873]) = some (true, [1615, 873]) ∧
    pullP (PD.take 366) (false, [872]) = some (false, [1615, 872]) ∧
    PD[107]? = some (.CCX 1591 528 1592) ∧ PD[254]? = some (.CCX 1589 872 1590) ∧
    PD[255]? = some (.CCX 1590 873 1591) ∧ PD[366]? = some (.CCX 872 1589 1590) := by
  simp only [← pullS_rev]
  decide +kernel

theorem uh_len : UH.length = 2731 := by
  simp only [UH, Go, Stair44Outer.phasePlace, Stair44Outer.kernelPlace, renameProgram, normalizeProgram,
    List.length_map]
  exact fuh_checks.1

theorem pd_len : 367 ≤ PD.length := lt_of_get pd_checks.2.2.2.2.2.2.2

theorem mc_take {k : Nat} (hk : k ≤ PD.length) : MC.take (2601 + k) = Wh ++ PD.take k := by
  obtain ⟨R, hR⟩ := mc_split
  rw [hR, ← wh_checks.1, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
    List.take_append_of_le_length hk]

theorem mc_drop {k : Nat} {x : Instr} (hx : PD[k]? = some x) : ∃ T, MC.drop (2601 + k) = [x] ++ T := by
  obtain ⟨R, hR⟩ := mc_split
  obtain ⟨hk, hx'⟩ := List.getElem?_eq_some_iff.mp hx
  refine ⟨PD.drop (k + 1) ++ R, ?_⟩
  rw [hR, ← wh_checks.1, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
    Nat.add_sub_cancel_left, List.drop_append_of_le_length (by omega), List.drop_eq_getElem_cons hk, hx']
  rfl

theorem mr_take (j : Nat) : MR.take j = Go (Stair44Outer.phasePlace (renameProgram Stair44WalkMap.rest (MC.take j))) := by
  simp only [MR, Go, Stair44Outer.phasePlace, Stair44Outer.kernelPlace, renameProgram, normalizeProgram, List.map_take]

theorem mr_drop (j : Nat) : MR.drop j = Go (Stair44Outer.phasePlace (renameProgram Stair44WalkMap.rest (MC.drop j))) := by
  simp only [MR, Go, Stair44Outer.phasePlace, Stair44Outer.kernelPlace, renameProgram, normalizeProgram, List.map_drop]

theorem mr_get {k : Nat} {x y : Instr} (hx : PD[k]? = some x)
    (hy : Go (Stair44Outer.phasePlace (renameProgram Stair44WalkMap.rest [x])) = [y]) : MR[2601 + k]? = some y := by
  obtain ⟨T, hT⟩ := mc_drop hx
  rw [← List.head?_drop, mr_drop, hT, ren_app, pp_app, Go_app, hy]
  rfl

theorem mc_dom (j : Nat) : wires (MC.take j) ⊆ StairSemanticFinal.callerDomain :=
  (TailB3.wires_sublist (List.take_sublist j MC)).trans (WindowIntegerSites.part true).2

theorem uh_dom : wires (renameProgram Rolling1588Lifetime.phaseHost WindowWalkCosts.firstUnpackHead) ⊆
    StairSemanticFinal.callerDomain := by
  intro q hq
  apply SignLoanCore_h31.mulSitesSign_h31 0
  simp only [SignLoanCore_h31.multiplicationSign_h31, SignLoanCore_h31.mulBeforeSign_h31, wires_append,
    Finset.mem_union, hq, or_true, true_or]

theorem head_tr {k : Nat} (hk : k ≤ PD.length) {e y u v : Aff}
    (h : pullP (WindowWalkCosts.firstUnpackHead ++ renameProgram Stair44WalkMap.rest (Wh ++ PD.take k)) e = some y)
    (hd : (e.rename Rolling1588Lifetime.phaseHost).2.all inC = true)
    (hu : (e.rename Rolling1588Lifetime.phaseHost).rename Fk = u)
    (hv : (y.rename Rolling1588Lifetime.phaseHost).rename Fk = v) :
    pullP (UH ++ MR.take (2601 + k)) u = some v := by
  have h1 := pullP_rename (Equiv.injective Rolling1588Lifetime.phaseHost) h
  have hdom : wires (renameProgram Rolling1588Lifetime.phaseHost
      (WindowWalkCosts.firstUnpackHead ++ renameProgram Stair44WalkMap.rest (Wh ++ PD.take k))) ⊆
      StairSemanticFinal.callerDomain := by
    rw [ren_app, wires_append]
    refine Finset.union_subset uh_dom ?_
    rw [← mc_take hk]
    exact StairSemanticFinal.rename_caller _ StairSemanticFinal.preserves_phaseHost _
      (StairSemanticFinal.rename_caller _ WindowIntegerSites.restOK _ (mc_dom _))
  have h2 := pullP_Gk hdom (fun q hq => inC_sound (List.all_eq_true.mp hd q hq)) h1
  rw [← hu, ← hv, UH, mr_take, mc_take hk, gp, gp, ← Gk_app, ← ren_app]
  exact h2

theorem head_raw {k : Nat} {e m n y : Aff} (hp : pullP (PD.take k) e = some m) (hw : pullP Wh m = some n)
    (hf : pullP WindowWalkCosts.firstUnpackHead n = some y)
    (he : e.rename Stair44WalkMap.rest = e) (hn : n.rename Stair44WalkMap.rest = n) :
    pullP (WindowWalkCosts.firstUnpackHead ++ renameProgram Stair44WalkMap.rest (Wh ++ PD.take k)) e = some y := by
  have a := pullP_rename (Equiv.injective Stair44WalkMap.rest) (pullP_append_of hp hw)
  rw [he, hn] at a
  exact pullP_append_of a hf

theorem head_all :
    pullP (UH ++ MR.take 2708) (false, [4627]) = some (true, [4627]) ∧
    pullP (UH ++ MR.take 2855) (false, [88]) = some (true, [5403, 5403, 5404, 4627, 89, 88]) ∧
    pullP (UH ++ MR.take 2856) (false, [89]) = some (true, [4627, 89, 89]) ∧
    pullP (UH ++ MR.take 2967) (false, [88]) = some (false, [5403, 5403, 5404, 4627, 89, 88]) := by
  obtain ⟨p1, p2, p3, p4, -⟩ := pd_checks
  have hw := wh_checks.2
  rw [pullSM_rev] at hw
  obtain ⟨w1, w2, w3, w4⟩ := get4 hw
  have hf := fuh_checks.2
  rw [pullSM_rev] at hf
  obtain ⟨f1, f2, f3, f4⟩ := get4 hf
  have l := pd_len
  refine ⟨head_tr (k := 107) (by omega) (head_raw p1 w1 f1 (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    head_tr (k := 254) (by omega) (head_raw p2 w2 f2 (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    head_tr (k := 255) (by omega) (head_raw p3 w3 f3 (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    head_tr (k := 366) (by omega) (head_raw p4 w4 f4 (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem mr_gets : MR[2708]? = some (.CCX 5434 4627 5435) ∧ MR[2855]? = some (.CCX 5432 88 5433) ∧
    MR[2856]? = some (.CCX 5433 89 5434) ∧ MR[2967]? = some (.CCX 88 5432 5433) := by
  obtain ⟨-, -, -, -, g1, g2, g3, g4⟩ := pd_checks
  exact ⟨mr_get (k := 107) g1 (by decide +kernel), mr_get (k := 254) g2 (by decide +kernel),
    mr_get (k := 255) g3 (by decide +kernel), mr_get (k := 366) g4 (by decide +kernel)⟩

theorem mr_len : 2968 ≤ MR.length := lt_of_get mr_gets.2.2.2

/-! ### `postG` begins with the window -/

theorem bwd_split : Stair44Outer.phasePlace (WindowWalkCosts.backward true 0) =
    Stair44Outer.phasePlace (renameProgram Stair44WalkMap.rest (Shadow20.MergeCut.reverse true)) ++
    Stair44Outer.phasePlace (renameProgram Stair44WalkMap.rest (Rolling1588.reverse true 16 29) ++
      renameProgram Stair44WalkMap.first (Rolling1588.reverse true 1 15)) := by
  rw [← pp_app]
  congr 1
  unfold WindowWalkCosts.backward
  rw [WindowWalkCosts.rev_zero, List.nil_append]
  simp only [ren_app, List.append_assoc]

theorem postG_prefix (cx cy : Fp) : UH ++ MR <+: Go (HeldAnd.postG cx cy) := by
  unfold HeldAnd.postG
  rw [Go_app, Go_app, Go_app, bwd_split, Go_app]
  refine List.IsPrefix.trans ?_ (List.prefix_append _ _)
  refine List.IsPrefix.trans ?_ (List.prefix_append _ _)
  exact (List.prefix_append_right_inj _).mpr (List.prefix_append _ _)

/-! ### The four cuts -/

def pgEdits (Y : Program) : Program :=
  cutAt (cutAt (cutAt (cutAt Y 5698 []) 5587 [.CX 5433 5434]) 5586 [.CX 5432 5433]) 5439 [.CX 5434 5435]

theorem take_win (cx cy : Fp) (j : Nat) (hj : j ≤ MR.length) :
    (Go (HeldAnd.postG cx cy)).take (2731 + j) = UH ++ MR.take j := by
  obtain ⟨R, hR⟩ := postG_prefix cx cy
  rw [← hR, ← uh_len, List.append_assoc, List.take_append, List.take_of_length_le (by omega),
    Nat.add_sub_cancel_left, List.take_append_of_le_length hj]

theorem get_win (cx cy : Fp) (j : Nat) (x : Instr) (h : MR[j]? = some x) :
    (Go (HeldAnd.postG cx cy))[2731 + j]? = some x := by
  obtain ⟨R, hR⟩ := postG_prefix cx cy
  rw [← hR, ← uh_len, List.append_assoc, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left (lt_of_get h), h]

theorem c5439 (cx cy : Fp) : constOK (Tk ++ (Go (HeldAnd.postG cx cy)).take 5439) 4627 true = true := by
  rw [show (5439 : Nat) = 2731 + 2708 from rfl, take_win cx cy 2708 (by have := mr_len; omega)]
  exact constOK_of_empty (pullP_append_of head_all.1 tk_all.1)

theorem c5586 (cx cy : Fp) : constOK (Tk ++ (Go (HeldAnd.postG cx cy)).take 5586) 88 true = true := by
  rw [show (5586 : Nat) = 2731 + 2855 from rfl, take_win cx cy 2855 (by have := mr_len; omega)]
  exact constOK_of_empty (pullP_append_of head_all.2.1 tk_all.2.1)

theorem c5587 (cx cy : Fp) : constOK (Tk ++ (Go (HeldAnd.postG cx cy)).take 5587) 89 true = true := by
  rw [show (5587 : Nat) = 2731 + 2856 from rfl, take_win cx cy 2856 (by have := mr_len; omega)]
  exact constOK_of_empty (pullP_append_of head_all.2.2.1 tk_all.2.2.1)

theorem c5698 (cx cy : Fp) : constOK (Tk ++ (Go (HeldAnd.postG cx cy)).take 5698) 88 false = true := by
  rw [show (5698 : Nat) = 2731 + 2967 from rfl, take_win cx cy 2967 (by have := mr_len; omega)]
  exact constOK_of_empty (pullP_append_of head_all.2.2.2 tk_all.2.2.2)

theorem pg_window_cut (cx cy : Fp) :
    CutW (Tk ++ pgEdits (Go (HeldAnd.postG cx cy))) (Tk ++ Go (HeldAnd.postG cx cy)) 4 := by
  let Y := Go (HeldAnd.postG cx cy)
  have g4 : Y[5698]? = some (.CCX 88 5432 5433) := get_win cx cy 2967 _ mr_gets.2.2.2
  have g3 : Y[5587]? = some (.CCX 5433 89 5434) := get_win cx cy 2856 _ mr_gets.2.2.1
  have g2 : Y[5586]? = some (.CCX 5432 88 5433) := get_win cx cy 2855 _ mr_gets.2.1
  have g1 : Y[5439]? = some (.CCX 5434 4627 5435) := get_win cx cy 2708 _ mr_gets.1
  let Y1 := cutAt Y 5698 []
  let Y2 := cutAt Y1 5587 [.CX 5433 5434]
  let Y3 := cutAt Y2 5586 [.CX 5432 5433]
  have l := lt_of_get g4
  have l1 : Y1.length = Y.length - 1 := by
    simp only [Y1, cutAt, List.length_append, List.length_take, List.length_drop, List.length_nil]; omega
  have l2 : Y2.length = Y1.length := length_cutAt1 (by omega)
  have h4 := cutW_del Tk Y 5698 88 5432 5433 g4 (c5698 cx cy)
  have h3 := cutW_cx Tk Y1 5587 5433 89 5434
    ((getElem?_cutAt (by decide) l).trans g3) (by decide)
    (by rw [show Y1.take 5587 = Y.take 5587 from take_cutAt (by decide) l]; exact c5587 cx cy)
  have h2 := cutW_cx Tk Y2 5586 5432 88 5433
    ((getElem?_cutAt (by decide) (show 5587 < Y1.length by omega)).trans ((getElem?_cutAt (by decide) l).trans g2))
    (by decide)
    (by simp only [Y2, Y1, take_cutAt (show 5586 ≤ 5587 by decide) (show 5587 < Y1.length by omega),
          take_cutAt (show 5586 ≤ 5698 by decide) l]; exact c5586 cx cy)
  have h1 := cutW_cx Tk Y3 5439 5434 4627 5435
    ((getElem?_cutAt (by decide) (show 5586 < Y2.length by omega)).trans
      ((getElem?_cutAt (by decide) (show 5587 < Y1.length by omega)).trans ((getElem?_cutAt (by decide) l).trans g1)))
    (by decide)
    (by simp only [Y3, Y2, Y1, take_cutAt (show 5439 ≤ 5586 by decide) (show 5586 < Y2.length by omega),
          take_cutAt (show 5439 ≤ 5587 by decide) (show 5587 < Y1.length by omega),
          take_cutAt (show 5439 ≤ 5698 by decide) l]; exact c5439 cx cy)
  exact (h1.trans (h2.trans (h3.trans h4))).cast rfl

/-! ### The entry -/

def Z2_P16 (C : Point) (cx cy : Fp) : Program :=
  HeldAnd.GR.drop (1194 + 1) ++
    (Gk XMf0_Sign ++ (smEdits SMn_h31 ++ (mrg (KMHp_h31.drop 541) 2341 RKM_h31 ++
      (ktEdits ++ Gk OneCtl.YMf)))) ++
    pgEdits (Go (HeldAnd.postG cx cy)) ++ Gt (HeldAnd.encB C)

def entryP16 : Challenge.Entry := fun C => match C with
  | .zero => []
  | @WeierstrassCurve.Affine.Point.some _ _ _ cx cy hc =>
      W1_P12 (.some hc) cx cy ++ (HeldAnd.M1 ++ (W2_Final cx ++ (HeldAnd.M2 ++ Z2_P16 (.some hc) cx cy)))

theorem z2_cut (C : Point) (cx cy : Fp) : CutW (Z2_P16 C cx cy) (Z2_P12 C cx cy) 4 := by
  obtain ⟨X, hX⟩ := ymf_suffix
  let A := HeldAnd.GR.drop (1194 + 1) ++
    (Gk XMf0_Sign ++ (smEdits SMn_h31 ++ (mrg (KMHp_h31.drop 541) 2341 RKM_h31 ++ (ktEdits ++ X))))
  have e1 : Z2_P16 C cx cy = A ++ (Tk ++ pgEdits (Go (HeldAnd.postG cx cy))) ++ Gt (HeldAnd.encB C) := by
    simp only [Z2_P16, A, ← hX, List.append_assoc]
  have e2 : Z2_P12 C cx cy = A ++ (Tk ++ Go (HeldAnd.postG cx cy)) ++ Gt (HeldAnd.encB C) := by
    simp only [Z2_P12, A, ← hX, List.append_assoc]
  rw [e1, e2]
  exact ((CutW.refl A).app (pg_window_cut cx cy)).app (CutW.refl _)

theorem entryP16_cut {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    CutW (entryP16 (.some hc)) (entryP12 (.some hc)) 4 := by
  have r := CutW.refl
  exact ((r _).app ((r _).app ((r _).app ((r _).app (z2_cut (.some hc) cx cy))))).cast rfl

def boundsP16 : Challenge.Bounds := ⟨2003723, 1444874, 1542, 72900000⟩

theorem certificateP16 : Challenge.Certificate entryP16 boundsP16 where
  correct C b R := by
    cases C with
    | zero => exact certificateP12.correct .zero b R
    | @some cx cy hc => exact HeldAnd.Sim.triple (entryP16_cut hc).sim (certificateP12.correct _ b R)
  physical C i hi := by
    cases C with
    | zero => simp [entryP16] at hi
    | @some cx cy hc =>
      rcases (entryP16_cut hc).cov i hi with h | h
      · exact certificateP12.physical _ i h
      · exact h
  toffoli_le C := by
    cases C with
    | zero => change toffoliCount [] ≤ _; unfold toffoliCount; exact Nat.zero_le _
    | @some cx cy hc =>
      have h1 := (entryP16_cut hc).tof
      have h2 := certificateP12.toffoli_le (.some hc)
      simp only [boundsP12] at h2
      show toffoliCount (entryP16 (.some hc)) ≤ 2003723
      omega
  measurements_le C := by
    cases C with
    | zero => change measurementCount [] ≤ _; unfold measurementCount; exact Nat.zero_le _
    | @some cx cy hc =>
      rw [(entryP16_cut hc).mcount]
      exact certificateP12.measurements_le (.some hc)
  qubits_le C := by
    cases C with
    | zero => exact certificateP12.qubits_le .zero
    | @some cx cy hc =>
      have h2 := certificateP12.qubits_le (.some hc)
      exact le_trans (Finset.card_le_card (Finset.union_subset_union (Finset.Subset.refl _) (entryP16_cut hc).wsub)) h2
  gateSlots_le C := by
    cases C with
    | zero => exact certificateP12.gateSlots_le .zero
    | @some cx cy hc =>
      exact le_trans (entryP16_cut hc).slots (certificateP12.gateSlots_le (.some hc))

end ECDSAAdd.Entrant.StairPacket.PostCut

/-! ### Three clean carry-readout reductions (`-3 T`, `-6 M`, `-18 gate slots`)

Each of the three portal slices (`portalCut` in the division forward portal, `smEdits SMn_h31` in
the multiplication kernel portal, and `PD` in the `postG` backward-walk head) ends its top carry
increment after a constant-zero carry Toffoli was removed. At that point the carry scratch, adjacent
carry scratch, and destination carry column are all zero, and the late destination readout commutes
across the intervening instructions. Replacing each window with a single phase-corrected readout
saves 1 Toffoli, 2 measurements, and 6 syntax slots per site (3 T, 6 M, 18 slots total). -/

namespace ECDSAAdd.Entrant.StairPacket.TripleReadout
open ECDSAAdd Arithmetic Challenge Baselines MappedCompressed Secp256k1 BalancedField DirectSkywalk OB5
open StairConcreteAssembly Stair44Resources StairHostsSchedule Stair44Outer
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
open WindowParityCaller WindowFieldCosts W2A_Peephole W2A_Cert SignLoanCore SignLoanCore_h31
open ECDSAAdd.Entrant.StairPacket.HeldAnd (Gk Go Gt Fk Gk_app Go_app fr_app ren_app)
open PortalCut PortalCut.A2 PostCut
open ECDSAAdd.Entrant.StairPacket.OneCtl (mrg)
open ECDSAAdd.Entrant.CarryReadout
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! #### Site 1: Division forward portal (`portalCut`, offsets 441..544) -/

def w1 : Ports := ![871, 1588, 1589, 1590, 873, 872, 1614, 527]
def p1 : Ports := ![4886, 5056, 5061, 5066, 5404, 5403, 5613, 4626]

def phi1 (q : Wire) : Wire := Fk (WindowFieldCosts.gPor q)

private theorem ren_comp (f g : Wire → Wire) (P : Program) :
    renameProgram f (renameProgram g P) = renameProgram (f ∘ g) P := by
  simp only [renameProgram, List.map_map]
  apply List.map_congr_left
  intro i _
  cases i with
  | X _ => rfl
  | CX _ _ => rfl
  | CCX _ _ _ => rfl
  | measureX _ c0 c1 =>
    simp only [Function.comp_apply, renameInstr, List.map_map]
    congr 1 <;> (apply List.map_congr_left; intro c _; cases c <;> rfl)

theorem PhiP_eq_norm_rename (P : Program) : PhiP P = normalizeProgram (renameProgram phi1 P) := by
  rw [PhiP, HeldAnd.Gk_eq, StairSchedule.fieldRename, StairSchedule.parityRename,
    ren_comp, ren_comp, ren_comp, ren_comp]
  rfl

private theorem gPor_caller {q : Wire} (hq : q ∈ TailB2.coreDomList') :
    WindowFieldCosts.gPor q ∈ StairSemanticFinal.callerDomain := by
  have h1 : wires ([.X q] : Program) ⊆ TailB2.coreDomList'.toFinset := by
    intro x hx
    simp only [wires, Instr.wires, Finset.union_empty, Finset.mem_singleton] at hx
    subst hx
    exact List.mem_toFinset.mpr hq
  have h2 := StairSemanticFinal.fieldRename_caller _
    (StairSemanticFinal.borrow_caller _ (TailB2.core450_caller h1))
  apply h2
  simp only [StairSchedule.fieldRename, StairSchedule.parityRename, WindowFieldCosts.gPor,
    WindowFieldCosts.gFrb, renameProgram, renameInstr, List.map, wires, Instr.wires,
    Finset.union_empty, Finset.mem_singleton, Function.comp_apply]

theorem phi1_injOn : Set.InjOn phi1 {q | q ∈ TailB2.coreDomList'} := by
  intro a ha b hb eq
  have h1 : WindowFieldCosts.gPor a = WindowFieldCosts.gPor b :=
    HeldAnd.Fk_injOn _ (gPor_caller ha) _ (gPor_caller hb) eq
  have h2 : TailB2.phiSeg87' a = TailB2.phiSeg87' b := by
    apply Prefix1590.borrow.injective
    apply HostOB5.hostSwap_injective
    exact (Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host).injective h1
  exact TailB2.phiSeg87'_inj a ha b hb h2

theorem phi1_w1 : phi1 ∘ w1 = p1 := by
  funext i; fin_cases i <;> decide +kernel

theorem p1_inj : Function.Injective p1 := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

theorem s1_checks :
    (portalCut.drop 441).take 5 = oldHead w1 ∧
    portalCut[544]? = some (late w1) ∧
    CarryReadout.midOK 872 1614 527 ((portalCut.drop 446).take 98) = true ∧
    pullP (portalCut.take 441) (false, [1589]) = some (false, []) ∧
    pullP (portalCut.take 441) (false, [1590]) = some (false, []) ∧
    pullP (portalCut.take 441) (false, [872]) = some (false, [528, 873, 527, 527, 1615, 872]) ∧
    pullP (portalRaw.take 442) (false, [872]) = some (false, [528, 873, 527, 527, 1615, 872]) := by
  simp only [← pullS_rev]
  decide +kernel

def portalReadoutRaw : Program := replaceWindow portalCut 441 544 (readout w1)

private theorem s1_shape :
    PhiP portalCut = (PhiP portalCut).take 441 ++
      (oldHead p1 ++ ((((PhiP portalCut).drop 446).take 98) ++
        ([late p1] ++ (PhiP portalCut).drop 545))) := by
  have hraw := list_split_window portalCut 441 544 (oldHead w1) (late w1)
    s1_checks.1 (by decide) s1_checks.2.1
  have h1 := congrArg PhiP hraw
  simp only [PhiP_append, PhiP_take, PhiP_drop] at h1
  have ho : PhiP (oldHead w1) = oldHead p1 := by
    rw [PhiP_eq_norm_rename, norm_rename_oldHead phi1 w1 (phi1_w1 ▸ p1_inj), phi1_w1]
  have hl : PhiP [late w1] = [late p1] := by
    rw [PhiP_eq_norm_rename, norm_rename_late phi1 w1 (phi1_w1 ▸ p1_inj), phi1_w1]
  rw [ho, hl] at h1
  exact h1

private theorem s1_middle : Middle p1 (((PhiP portalCut).drop 446).take 98) := by
  have hsub : Scope ((portalCut.drop 446).take 98) :=
    scope_sub ((List.take_sublist 98 _).trans (List.drop_sublist 446 portalCut)) p4Scope
  have hm := middle_of_raw phi1_injOn
    (fun q hq => List.mem_toFinset.mp (hsub hq)) (w := w1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s1_checks.2.2.1
  rw [phi1_w1, ← PhiP_eq_norm_rename, PhiP_take, PhiP_drop] at hm
  exact hm

private theorem s1_clean (m : List Bool) (s : State) :
    Clean p1 (run (Wp ++ (PhiP portalCut).take 441) m s) := by
  have hdom : Scope (portalCut.take 441) := scope_sub (List.take_sublist 441 portalCut) p4Scope
  have hu : constOK ((PhiP portalCut).take 441) 5061 false = true := by
    rw [← PhiP_take]
    exact constOK_of_empty (capPhi hdom s1_checks.2.2.2.1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have hv : constOK ((PhiP portalCut).take 441) 5066 false = true := by
    rw [← PhiP_take]
    exact constOK_of_empty (capPhi hdom s1_checks.2.2.2.2.1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have hd : constOK (Wp ++ (PhiP portalCut).take 441) 5403 false = true := by
    have hp1 := capPhi hdom s1_checks.2.2.2.2.2.1
      (by decide +kernel) (by decide +kernel) (u := (false, [5403])) (by decide +kernel) rfl
    have hp2 := capPhi (scope_sub (List.take_sublist 442 portalRaw) dscope.1) s1_checks.2.2.2.2.2.2
      (by decide +kernel) (by decide +kernel) (u := (false, [5403])) (by decide +kernel) rfl
    rw [PhiP_take] at hp1 hp2
    have heq : pullP ((PhiP portalCut).take 441) (false, [5403]) =
        pullP ((PhiP portalRaw).take 442) (false, [5403]) := hp1.trans hp2.symm
    have old := c442
    simp only [constOK, pullS_rev, pullP_append] at old ⊢
    rwa [heq]
  refine ⟨?_, ?_, ?_⟩
  · rw [run_append]; exact constOK_sound _ 5061 false hu _ _
  · rw [run_append]; exact constOK_sound _ 5066 false hv _ _
  · exact constOK_sound _ 5403 false hd m s

theorem portal_readout_cut : Reduction (Wp ++ PhiP portalReadoutRaw) (Wp ++ PhiP portalCut) 1 := by
  have he : PhiP portalReadoutRaw = replaceWindow (PhiP portalCut) 441 544 (readout p1) := by
    rw [portalReadoutRaw, PhiP_eq_norm_rename, norm_rename_replaceWindow,
      norm_rename_readout phi1 w1 (phi1_w1 ▸ p1_inj), phi1_w1, ← PhiP_eq_norm_rename]
  rw [he]
  exact readout_window_reduction Wp (PhiP portalCut) 441 544 p1 p1_inj s1_shape s1_middle s1_clean

def coreFHeadOC_R : Program := portalReadoutRaw ++ coreRest

def XDf_R : Program :=
  StairSchedule.fieldRename (StairLoan.rebindMany StairSchedule.exclusiveRoles (hostPlan.firstPacket true)
      (JointOdd1588.placedFirstPacketOdd WindowCallerCosts.oddFirstHalf true)) ++
    (StairSchedule.fieldRename FourScratchWindow.clearProgram ++
      StairSchedule.fieldRename (renameProgram Prefix1590.borrow (WindowFieldCosts.group84Sign true ++
        (checkpointPrimitives.unpack 87 ++ renameProgram TailB2.phiSeg87' coreFHeadOC_R))))

theorem xdf_readout_cut : Reduction (Gk XDf_R) (Gk XDf_P4) 1 := by
  obtain ⟨G0, hG0⟩ := WindowFieldCosts.group_suffix
  let P0 := Gk (StairSchedule.fieldRename (StairLoan.rebindMany StairSchedule.exclusiveRoles
      (hostPlan.firstPacket true) (JointOdd1588.placedFirstPacketOdd WindowCallerCosts.oddFirstHalf true))) ++
    (Gk (StairSchedule.fieldRename FourScratchWindow.clearProgram) ++
      Gk (StairSchedule.fieldRename (renameProgram Prefix1590.borrow G0)))
  have eOld : Gk XDf_P4 = P0 ++ ((Wp ++ PhiP portalCut) ++ PhiP coreRest) := by
    rw [XDf_P4, ← hG0, coreFHeadOC_P4]
    simp only [P0, Wp, PhiP, fr_app, ren_app, Gk_app, List.append_assoc]
  have eNew : Gk XDf_R = P0 ++ ((Wp ++ PhiP portalReadoutRaw) ++ PhiP coreRest) := by
    rw [XDf_R, ← hG0, coreFHeadOC_R]
    simp only [P0, Wp, PhiP, fr_app, ren_app, Gk_app, List.append_assoc]
  rw [eNew, eOld]
  exact portal_readout_cut.frame P0 (PhiP coreRest)

/-! #### Site 2: Multiplication kernel portal (`smEdits SMn_h31`, offsets 468..532) -/

def w2 : Ports := ![1762, 1148, 1153, 1158, 1752, 1757, 1283, 527]
def p2 : Ports := ![5605, 4991, 4996, 5001, 5595, 5600, 5126, 4626]

def smCutRaw : Program :=
  cutAt (cutAt (cutAt (cutAt smK 469 []) 397 [.CX 1158 1163]) 396 [.CX 1153 1158]) 301 [.CX 1163 1168]

theorem Gk_cutAt (P : Program) (i : Nat) (g : List Instr) :
    Gk (cutAt P i g) = cutAt (Gk P) i (Gk g) := by
  simp only [cutAt, HeldAnd.Gk_eq, normalizeProgram, renameProgram, List.map_append,
    List.map_take, List.map_drop]

theorem Gk_take (P : Program) (n : Nat) : Gk (P.take n) = (Gk P).take n := by
  simp only [HeldAnd.Gk_eq, normalizeProgram, renameProgram, List.map_take]

theorem Gk_drop (P : Program) (n : Nat) : Gk (P.drop n) = (Gk P).drop n := by
  simp only [HeldAnd.Gk_eq, normalizeProgram, renameProgram, List.map_drop]

theorem smCut_eq : Gk smCutRaw = smEdits SMn_h31 := by
  have g397 : Gk [.CX 1158 1163] = [.CX 5001 5006] := by decide +kernel
  have g396 : Gk [.CX 1153 1158] = [.CX 4996 5001] := by decide +kernel
  have g301 : Gk [.CX 1163 1168] = [.CX 5006 5011] := by decide +kernel
  have gnil : Gk [] = [] := rfl
  simp only [smCutRaw, smEdits, Gk_cutAt, sm_shape, g397, g396, g301, gnil]

theorem inside_cutAt {P g : Program} (hP : Inside P) (i : Nat) (hg : Inside g) :
    Inside (cutAt P i g) :=
  inside_app (inside_app (inside_take i hP) hg) (inside_drop (i + 1) hP)

theorem smCutRaw_caller : Inside smCutRaw :=
  inside_cutAt (inside_cutAt (inside_cutAt (inside_cutAt smK_caller 469 (by intro q hq; simp [wires] at hq))
    397 (inside_cx 1158 1163 (by decide) (by decide)))
    396 (inside_cx 1153 1158 (by decide) (by decide)))
    301 (inside_cx 1163 1168 (by decide) (by decide))

theorem Fk_w2 : Fk ∘ w2 = p2 := by
  funext i; fin_cases i <;> decide +kernel

theorem p2_inj : Function.Injective p2 := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

theorem s2_checks :
    (smCutRaw.drop 468).take 5 = oldHead w2 ∧
    smCutRaw[532]? = some (late w2) ∧
    CarryReadout.midOK 1757 1283 527 ((smCutRaw.drop 473).take 59) = true ∧
    pullP (smCutRaw.take 468) (false, [1153]) = some (false, []) ∧
    pullP (smCutRaw.take 468) (false, [1158]) = some (false, []) ∧
    pullP (smCutRaw.take 468) (false, [1757]) = some (false, [528, 1752, 1288, 1757]) := by
  simp only [← pullS_rev]
  decide +kernel

def smReadoutRaw : Program := replaceWindow smCutRaw 468 532 (readout w2)
def smReadout : Program := Gk smReadoutRaw

private theorem s2_shape :
    smEdits SMn_h31 = (smEdits SMn_h31).take 468 ++
      (oldHead p2 ++ ((((smEdits SMn_h31).drop 473).take 59) ++
        ([late p2] ++ (smEdits SMn_h31).drop 533))) := by
  have hraw := list_split_window smCutRaw 468 532 (oldHead w2) (late w2)
    s2_checks.1 (by decide) s2_checks.2.1
  have h1 := congrArg Gk hraw
  simp only [smCut_eq, Gk_app, Gk_take, Gk_drop] at h1
  have ho : Gk (oldHead w2) = oldHead p2 := by
    rw [HeldAnd.Gk_eq, norm_rename_oldHead Fk w2 (Fk_w2 ▸ p2_inj), Fk_w2]
  have hl : Gk [late w2] = [late p2] := by
    rw [HeldAnd.Gk_eq, norm_rename_late Fk w2 (Fk_w2 ▸ p2_inj), Fk_w2]
  rw [ho, hl] at h1
  exact h1

private theorem s2_middle : Middle p2 (((smEdits SMn_h31).drop 473).take 59) := by
  have hsub : Inside ((smCutRaw.drop 473).take 59) :=
    inside_take 59 (inside_drop 473 smCutRaw_caller)
  have hm := middle_of_raw (D := ↑StairSemanticFinal.callerDomain)
    (fun a ha b hb eq => HeldAnd.Fk_injOn a ha b hb eq)
    (fun q hq => hsub hq) (w := w2)
    (SwapPair.caller_of_range (by decide) (by decide))
    (SwapPair.caller_of_range (by decide) (by decide))
    (SwapPair.caller_of_range (by decide) (by decide))
    s2_checks.2.2.1
  rw [Fk_w2, ← HeldAnd.Gk_eq, Gk_take, Gk_drop, smCut_eq] at hm
  exact hm

private theorem s2_clean (m : List Bool) (s : State) :
    Clean p2 (run (Gk xmTail ++ (smEdits SMn_h31).take 468) m s) := by
  have htake : (smEdits SMn_h31).take 468 = Gk (smCutRaw.take 468) := by
    rw [← smCut_eq, Gk_take]
  have hu : constOK ((smEdits SMn_h31).take 468) 4996 false = true := by
    rw [htake]
    exact constOK_of_empty (placeAff (inside_take 468 smCutRaw_caller) s2_checks.2.2.2.1
      (by decide) (by decide +kernel) (by decide +kernel))
  have hv : constOK ((smEdits SMn_h31).take 468) 5001 false = true := by
    rw [htake]
    exact constOK_of_empty (placeAff (inside_take 468 smCutRaw_caller) s2_checks.2.2.2.2.1
      (by decide) (by decide +kernel) (by decide +kernel))
  have hd : constOK (Gk xmTail ++ (smEdits SMn_h31).take 468) 5600 false = true := by
    rw [htake]
    apply constOK_of_pull (qs := [4557, 4558, 4558, 4557])
    · exact pullP_append_of
        (placeAff (inside_take 468 smCutRaw_caller) s2_checks.2.2.2.2.2
          (by decide) (u := (false, [5600])) (v := (false, [4627, 5595, 5131, 5600]))
          (by decide +kernel) (by decide +kernel))
        (placeAff xmTail_caller xmK469 (by decide) (by decide +kernel) (by decide +kernel))
    · decide
  refine ⟨?_, ?_, ?_⟩
  · rw [run_append]; exact constOK_sound _ 4996 false hu _ _
  · rw [run_append]; exact constOK_sound _ 5001 false hv _ _
  · exact constOK_sound _ 5600 false hd m s

theorem sm_readout_cut : Reduction (Gk XMf0_Sign ++ smReadout) (Gk XMf0_Sign ++ smEdits SMn_h31) 1 := by
  have he : smReadout = replaceWindow (smEdits SMn_h31) 468 532 (readout p2) := by
    rw [smReadout, smReadoutRaw, HeldAnd.Gk_eq, norm_rename_replaceWindow,
      norm_rename_readout Fk w2 (Fk_w2 ▸ p2_inj), Fk_w2, ← HeldAnd.Gk_eq, smCut_eq]
  have hw := readout_window_reduction (Gk xmTail) (smEdits SMn_h31) 468 532 p2 p2_inj
    s2_shape s2_middle s2_clean
  rw [← he] at hw
  obtain ⟨A, hA⟩ := xm_suffix
  have e1 : Gk XMf0_Sign ++ smReadout = Gk A ++ ((Gk xmTail ++ smReadout) ++ []) := by
    rw [← hA, Gk_app]; simp only [List.append_nil, List.append_assoc]
  have e2 : Gk XMf0_Sign ++ smEdits SMn_h31 = Gk A ++ ((Gk xmTail ++ smEdits SMn_h31) ++ []) := by
    rw [← hA, Gk_app]; simp only [List.append_nil, List.append_assoc]
  rw [e1, e2]
  exact hw.frame (Gk A) []

/-! #### Site 3: `postG` backward-walk head portal (`PD` in `pgEdits`, offsets 5697..5800) -/

def p3 : Ports := ![87, 5431, 5432, 5433, 89, 88, 5457, 4626]

def placePD (P : Program) : Program :=
  Go (Stair44Outer.phasePlace (renameProgram Stair44WalkMap.rest P))

def phi3 (q : Wire) : Wire := Fk (Rolling1588Lifetime.phaseHost (Stair44WalkMap.rest q))

theorem placePD_eq (P : Program) : placePD P = normalizeProgram (renameProgram phi3 P) := by
  rw [placePD, PostCut.gp, HeldAnd.Gk_eq, ren_comp, ren_comp]
  rfl

theorem placePD_app (a b : Program) : placePD (a ++ b) = placePD a ++ placePD b := by
  simp only [placePD_eq, normalizeProgram, renameProgram, List.map_append]

theorem placePD_take (P : Program) (n : Nat) : placePD (P.take n) = (placePD P).take n := by
  simp only [placePD_eq, normalizeProgram, renameProgram, List.map_take]

theorem placePD_drop (P : Program) (n : Nat) : placePD (P.drop n) = (placePD P).drop n := by
  simp only [placePD_eq, normalizeProgram, renameProgram, List.map_drop]

theorem placePD_len (P : Program) : (placePD P).length = P.length := by
  simp only [placePD_eq, normalizeProgram, renameProgram, List.length_map]

theorem placePD_cutAt (P : Program) (i : Nat) (g : List Instr) :
    placePD (cutAt P i g) = cutAt (placePD P) i (placePD g) := by
  simp only [cutAt, placePD_app, placePD_take, placePD_drop]

theorem phi3_injOn : Set.InjOn phi3 (↑StairSemanticFinal.callerDomain) := by
  intro a ha b hb eq
  have ha' : Rolling1588Lifetime.phaseHost (Stair44WalkMap.rest a) ∈ StairSemanticFinal.callerDomain :=
    StairSemanticFinal.preserves_phaseHost _ (WindowIntegerSites.restOK _ ha)
  have hb' : Rolling1588Lifetime.phaseHost (Stair44WalkMap.rest b) ∈ StairSemanticFinal.callerDomain :=
    StairSemanticFinal.preserves_phaseHost _ (WindowIntegerSites.restOK _ hb)
  have h1 := HeldAnd.Fk_injOn _ ha' _ hb' eq
  exact Stair44WalkMap.rest.injective (Rolling1588Lifetime.phaseHost.injective h1)

theorem phi3_w1 : phi3 ∘ w1 = p3 := by
  funext i; fin_cases i <;> decide +kernel

theorem p3_inj : Function.Injective p3 := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

def pdCutRaw : Program :=
  cutAt (cutAt (cutAt (cutAt PD 366 []) 255 [.CX 1590 1591]) 254 [.CX 1589 1590]) 107 [.CX 1591 1592]

theorem s3_checks :
    PD.length = 545 ∧
    pdCutRaw.length = 544 ∧
    (pdCutRaw.drop 365).take 5 = oldHead w1 ∧
    pdCutRaw[468]? = some (late w1) ∧
    CarryReadout.midOK 872 1614 527 ((pdCutRaw.drop 370).take 98) = true ∧
    pullP (pdCutRaw.take 365) (false, [1589]) = some (false, []) ∧
    pullP (pdCutRaw.take 365) (false, [1590]) = some (false, []) ∧
    pullP (pdCutRaw.take 365) (false, [872]) = some (false, [1615, 872]) ∧
    pdCutRaw.all PostCut.instrOK = true := by
  simp only [← pullS_rev]
  decide +kernel

theorem pdCutRaw_dom : wires pdCutRaw ⊆ StairSemanticFinal.callerDomain :=
  PostCut.prog_sound pdCutRaw s3_checks.2.2.2.2.2.2.2.2

def pdReadoutRaw : Program := replaceWindow pdCutRaw 365 468 (readout w1)
def pgReadout (Y : Program) : Program := replaceWindow (pgEdits Y) 5697 5800 (readout p3)

private theorem s3_shape :
    placePD pdCutRaw = (placePD pdCutRaw).take 365 ++
      (oldHead p3 ++ ((((placePD pdCutRaw).drop 370).take 98) ++
        ([late p3] ++ (placePD pdCutRaw).drop 469))) := by
  have hraw := list_split_window pdCutRaw 365 468 (oldHead w1) (late w1)
    s3_checks.2.2.1 (by decide) s3_checks.2.2.2.1
  have h1 := congrArg placePD hraw
  simp only [placePD_app, placePD_take, placePD_drop] at h1
  have ho : placePD (oldHead w1) = oldHead p3 := by
    rw [placePD_eq, norm_rename_oldHead phi3 w1 (phi3_w1 ▸ p3_inj), phi3_w1]
  have hl : placePD [late w1] = [late p3] := by
    rw [placePD_eq, norm_rename_late phi3 w1 (phi3_w1 ▸ p3_inj), phi3_w1]
  rw [ho, hl] at h1
  exact h1

private theorem s3_middle : Middle p3 (((placePD pdCutRaw).drop 370).take 98) := by
  have hsub : wires ((pdCutRaw.drop 370).take 98) ⊆ StairSemanticFinal.callerDomain :=
    (TailB3.wires_sublist ((List.take_sublist 98 _).trans (List.drop_sublist 370 pdCutRaw))).trans pdCutRaw_dom
  have hm := middle_of_raw phi3_injOn (fun q hq => hsub hq) (w := w1)
    (PostCut.inC_sound (by decide)) (PostCut.inC_sound (by decide)) (PostCut.inC_sound (by decide))
    s3_checks.2.2.2.2.1
  rw [phi3_w1, ← placePD_eq, placePD_take, placePD_drop] at hm
  exact hm

private theorem pullP_placePD {P : Program} (hP : wires P ⊆ StairSemanticFinal.callerDomain)
    {e e' u v : Aff} (h : pullP P e = some e')
    (he : (Aff.rename (Rolling1588Lifetime.phaseHost ∘ Stair44WalkMap.rest) e).2.all PostCut.inC = true)
    (hu : Aff.rename phi3 e = u) (hv : Aff.rename phi3 e' = v) :
    pullP (placePD P) u = some v := by
  have h1 := pullP_rename (Equiv.injective Rolling1588Lifetime.phaseHost)
    (pullP_rename (Equiv.injective Stair44WalkMap.rest) h)
  have hdom : wires (renameProgram Rolling1588Lifetime.phaseHost (renameProgram Stair44WalkMap.rest P)) ⊆
      StairSemanticFinal.callerDomain :=
    StairSemanticFinal.rename_caller _ StairSemanticFinal.preserves_phaseHost _
      (StairSemanticFinal.rename_caller _ WindowIntegerSites.restOK _ hP)
  have h2 := pullP_Gk hdom (fun q hq => PostCut.inC_sound (List.all_eq_true.mp he q (by
    simpa only [Aff.rename, List.map_map, Function.comp_apply] using hq))) h1
  have hr1 : Aff.rename Fk (Aff.rename Rolling1588Lifetime.phaseHost (Aff.rename Stair44WalkMap.rest e)) = u := by
    rw [← hu]; simp only [Aff.rename, List.map_map]; rfl
  have hr2 : Aff.rename Fk (Aff.rename Rolling1588Lifetime.phaseHost (Aff.rename Stair44WalkMap.rest e')) = v := by
    rw [← hv]; simp only [Aff.rename, List.map_map]; rfl
  rw [hr1, hr2, ← PostCut.gp] at h2
  exact h2

private theorem s3_clean (m : List Bool) (s : State) :
    Clean p3 (run ((Tk ++ (UH ++ placePD Wh)) ++ (placePD pdCutRaw).take 365) m s) := by
  have hdom365 : wires (pdCutRaw.take 365) ⊆ StairSemanticFinal.callerDomain :=
    (TailB3.wires_sublist (List.take_sublist 365 pdCutRaw)).trans pdCutRaw_dom
  have hu : constOK ((placePD pdCutRaw).take 365) 5432 false = true := by
    rw [← placePD_take]
    exact constOK_of_empty (pullP_placePD hdom365 s3_checks.2.2.2.2.2.1
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have hv : constOK ((placePD pdCutRaw).take 365) 5433 false = true := by
    rw [← placePD_take]
    exact constOK_of_empty (pullP_placePD hdom365 s3_checks.2.2.2.2.2.2.1
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have hd : constOK ((Tk ++ (UH ++ placePD Wh)) ++ (placePD pdCutRaw).take 365) 88 false = true := by
    have hw := PostCut.wh_checks.2
    rw [pullSM_rev] at hw
    obtain ⟨-, -, -, w4⟩ := PostCut.get4 hw
    have hf := PostCut.fuh_checks.2
    rw [pullSM_rev] at hf
    obtain ⟨-, -, -, f4⟩ := PostCut.get4 hf
    have hraw_wh : pullP (WindowWalkCosts.firstUnpackHead ++
        renameProgram Stair44WalkMap.rest (Wh ++ pdCutRaw.take 365)) (false, [872]) =
        some (false, [1560, 1560, 1561, 528, 873, 872]) := by
      have a := pullP_rename (Equiv.injective Stair44WalkMap.rest)
        (pullP_append_of s3_checks.2.2.2.2.2.2.2.1 w4)
      have he : Aff.rename Stair44WalkMap.rest (false, [872]) = (false, [872]) := by decide +kernel
      have hn : Aff.rename Stair44WalkMap.rest (false, [528, 873, 872]) = (false, [528, 873, 872]) := by
        decide +kernel
      rw [he, hn] at a
      exact pullP_append_of a f4
    have h1 := pullP_rename (Equiv.injective Rolling1588Lifetime.phaseHost) hraw_wh
    have hdomWh : wires Wh ⊆ StairSemanticFinal.callerDomain := by
      have hwh_take : MC.take 2601 = Wh := by
        obtain ⟨R2, hR2⟩ := PostCut.mc_split
        rw [hR2, ← PostCut.wh_checks.1, List.take_append, List.take_of_length_le (le_refl _),
          Nat.sub_self, List.take_zero, List.append_nil]
      rw [← hwh_take]
      exact PostCut.mc_dom 2601
    have hdom_all : wires (renameProgram Rolling1588Lifetime.phaseHost
        (WindowWalkCosts.firstUnpackHead ++ renameProgram Stair44WalkMap.rest (Wh ++ pdCutRaw.take 365))) ⊆
        StairSemanticFinal.callerDomain := by
      rw [ren_app, wires_append]
      refine Finset.union_subset PostCut.uh_dom ?_
      exact StairSemanticFinal.rename_caller _ StairSemanticFinal.preserves_phaseHost _
        (StairSemanticFinal.rename_caller _ WindowIntegerSites.restOK _
          (by rw [wires_append]; exact Finset.union_subset hdomWh hdom365))
    have h872_inC : (Aff.rename Rolling1588Lifetime.phaseHost (false, [872])).2.all PostCut.inC = true := by
      decide +kernel
    have h2 := pullP_Gk hdom_all (fun q hq => PostCut.inC_sound (List.all_eq_true.mp h872_inC q hq)) h1
    have hu88 : Aff.rename Fk (Aff.rename Rolling1588Lifetime.phaseHost (false, [872])) = (false, [88]) := by
      decide +kernel
    have hv88 : Aff.rename Fk (Aff.rename Rolling1588Lifetime.phaseHost (false, [1560, 1560, 1561, 528, 873, 872])) =
        (false, [5403, 5403, 5404, 4627, 89, 88]) := by decide +kernel
    rw [hu88, hv88] at h2
    have hprog : Gk (renameProgram Rolling1588Lifetime.phaseHost
        (WindowWalkCosts.firstUnpackHead ++ renameProgram Stair44WalkMap.rest (Wh ++ pdCutRaw.take 365))) =
        (UH ++ placePD Wh) ++ (placePD pdCutRaw).take 365 := by
      rw [ren_app, Gk_app, ren_app, ren_app, Gk_app, ← PostCut.gp, ← PostCut.gp, ← PostCut.gp]
      change UH ++ (placePD Wh ++ placePD (pdCutRaw.take 365)) = _
      rw [placePD_take, ← List.append_assoc]
    rw [hprog] at h2
    rw [List.append_assoc]
    exact constOK_of_empty (pullP_append_of h2 PostCut.tk_all.2.2.2)
  refine ⟨?_, ?_, ?_⟩
  · rw [run_append]; exact constOK_sound _ 5432 false hu _ _
  · rw [run_append]; exact constOK_sound _ 5433 false hv _ _
  · exact constOK_sound _ 88 false hd m s

theorem pg_readout_cut (cx cy : Fp) :
    Reduction (Tk ++ pgReadout (Go (HeldAnd.postG cx cy))) (Tk ++ pgEdits (Go (HeldAnd.postG cx cy))) 1 := by
  obtain ⟨R1, hR1⟩ := PostCut.postG_prefix cx cy
  obtain ⟨R2, hR2⟩ := PostCut.mc_split
  let A := UH ++ placePD Wh
  let R := placePD R2 ++ R1
  have hY : Go (HeldAnd.postG cx cy) = A ++ (placePD PD ++ R) := by
    rw [← hR1]
    change (UH ++ placePD MC) ++ R1 = _
    rw [hR2, placePD_app, placePD_app]
    simp only [A, R, List.append_assoc]
  have hA : A.length = 5332 := by
    simp only [A, List.length_append, PostCut.uh_len, placePD_len, PostCut.wh_checks.1]
  have hpd_len : (placePD PD).length = 545 := by rw [placePD_len, s3_checks.1]
  have gc1 : placePD [.CX 1590 1591] = [.CX 5433 5434] := by decide +kernel
  have gc2 : placePD [.CX 1589 1590] = [.CX 5432 5433] := by decide +kernel
  have gc3 : placePD [.CX 1591 1592] = [.CX 5434 5435] := by decide +kernel
  have gnil : placePD [] = [] := by rw [placePD_eq]; rfl
  let B1 := cutAt PD 366 []
  let B2 := cutAt B1 255 [.CX 1590 1591]
  let B3 := cutAt B2 254 [.CX 1589 1590]
  have lB1 : (placePD B1).length = 544 := by
    rw [placePD_len]; simp only [B1, cutAt, List.length_append, List.length_take, List.length_drop,
      List.length_nil, s3_checks.1]; omega
  have lB2 : (placePD B2).length = 544 := by
    rw [placePD_len]; simp only [B2, cutAt, List.length_append, List.length_take, List.length_drop,
      List.length_singleton]; rw [← placePD_len B1, lB1]; omega
  have lB3 : (placePD B3).length = 544 := by
    rw [placePD_len]; simp only [B3, cutAt, List.length_append, List.length_take, List.length_drop,
      List.length_singleton]; rw [← placePD_len B2, lB2]; omega
  have lCut : (placePD pdCutRaw).length = 544 := by rw [placePD_len, s3_checks.2.1]
  have hEd : pgEdits (Go (HeldAnd.postG cx cy)) = A ++ (placePD pdCutRaw ++ R) := by
    unfold pgEdits
    rw [hY]
    have s1 : cutAt (A ++ (placePD PD ++ R)) 5698 [] = A ++ (placePD B1 ++ R) := by
      rw [show B1 = cutAt PD 366 [] from rfl, placePD_cutAt, gnil]
      have := cutAt_frame A (placePD PD) R [] 366 (by omega)
      rw [hA] at this
      exact this
    rw [s1]
    have s2 : cutAt (A ++ (placePD B1 ++ R)) 5587 [.CX 5433 5434] = A ++ (placePD B2 ++ R) := by
      conv_rhs => rw [show B2 = cutAt B1 255 [.CX 1590 1591] from rfl, placePD_cutAt, gc1]
      have := cutAt_frame A (placePD B1) R [.CX 5433 5434] 255 (by omega)
      rw [hA] at this
      exact this
    rw [s2]
    have s3 : cutAt (A ++ (placePD B2 ++ R)) 5586 [.CX 5432 5433] = A ++ (placePD B3 ++ R) := by
      conv_rhs => rw [show B3 = cutAt B2 254 [.CX 1589 1590] from rfl, placePD_cutAt, gc2]
      have := cutAt_frame A (placePD B2) R [.CX 5432 5433] 254 (by omega)
      rw [hA] at this
      exact this
    rw [s3]
    have s4 : cutAt (A ++ (placePD B3 ++ R)) 5439 [.CX 5434 5435] = A ++ (placePD pdCutRaw ++ R) := by
      conv_rhs => rw [show pdCutRaw = cutAt B3 107 [.CX 1591 1592] from rfl, placePD_cutAt, gc3]
      have := cutAt_frame A (placePD B3) R [.CX 5434 5435] 107 (by omega)
      rw [hA] at this
      exact this
    exact s4
  have hRd : pgReadout (Go (HeldAnd.postG cx cy)) =
      A ++ (replaceWindow (placePD pdCutRaw) 365 468 (readout p3) ++ R) := by
    unfold pgReadout
    rw [hEd]
    have := replaceWindow_frame A (placePD pdCutRaw) R (readout p3) 365 468 (by decide) (by omega)
    rw [hA] at this
    exact this
  have hloc := readout_window_reduction (Tk ++ A) (placePD pdCutRaw) 365 468 p3 p3_inj
    s3_shape s3_middle s3_clean
  have hfr := hloc.frame [] R
  simp only [List.nil_append, List.append_assoc] at hfr
  rw [hRd, hEd]
  simpa only [List.append_assoc] using hfr

/-! #### Combined three-site entry and certificate (`2,003,720 T / 1,444,868 M / 1,542 Q`) -/

def W1_R1 (C : Point) (cx cy : Fp) : Program :=
  Gt (HeldAnd.encA C) ++ Go (HeldAnd.preG cx cy) ++
    (Gk XDf_R ++ (mrg (KDp_h31.take 2429) 81 RKD_h31 ++ (sdEdits SDa_h31 ++ Gk YDfB_Sign))) ++
    HeldAnd.Gd.take 1921

def Z2_R2 (C : Point) (cx cy : Fp) : Program :=
  HeldAnd.GR.drop (1194 + 1) ++
    (Gk XMf0_Sign ++ (smReadout ++ (mrg (KMHp_h31.drop 541) 2341 RKM_h31 ++
      (ktEdits ++ Gk OneCtl.YMf)))) ++
    pgReadout (Go (HeldAnd.postG cx cy)) ++ Gt (HeldAnd.encB C)

def entryR3 : Challenge.Entry := fun C => match C with
  | .zero => []
  | @WeierstrassCurve.Affine.Point.some _ _ _ cx cy hc =>
      W1_R1 (.some hc) cx cy ++ (HeldAnd.M1 ++ (W2_Final cx ++ (HeldAnd.M2 ++ Z2_R2 (.some hc) cx cy)))

theorem w1_readout_cut (C : Point) (cx cy : Fp) : Reduction (W1_R1 C cx cy) (W1_P12 C cx cy) 1 := by
  let pre := Gt (HeldAnd.encA C) ++ Go (HeldAnd.preG cx cy)
  let post := (mrg (KDp_h31.take 2429) 81 RKD_h31 ++ (sdEdits SDa_h31 ++ Gk YDfB_Sign)) ++
    HeldAnd.Gd.take 1921
  simpa only [W1_R1, W1_P12, pre, post, List.append_assoc] using xdf_readout_cut.frame pre post

theorem z2_readout_cut (C : Point) (cx cy : Fp) : Reduction (Z2_R2 C cx cy) (Z2_P16 C cx cy) 2 := by
  let km := mrg (KMHp_h31.drop 541) 2341 RKM_h31
  let Z2_Mid :=
    HeldAnd.GR.drop (1194 + 1) ++
      (Gk XMf0_Sign ++ (smReadout ++ (km ++ (ktEdits ++ Gk OneCtl.YMf)))) ++
      pgEdits (Go (HeldAnd.postG cx cy)) ++ Gt (HeldAnd.encB C)
  have hSm : Reduction Z2_Mid (Z2_P16 C cx cy) 1 := by
    let pre := HeldAnd.GR.drop (1194 + 1)
    let post := (km ++ (ktEdits ++ Gk OneCtl.YMf)) ++
      (pgEdits (Go (HeldAnd.postG cx cy)) ++ Gt (HeldAnd.encB C))
    simpa only [Z2_Mid, Z2_P16, km, pre, post, List.append_assoc] using sm_readout_cut.frame pre post
  have hPg : Reduction (Z2_R2 C cx cy) Z2_Mid 1 := by
    obtain ⟨X, hX⟩ := PostCut.ymf_suffix
    let pre := HeldAnd.GR.drop (1194 + 1) ++
      (Gk XMf0_Sign ++ (smReadout ++ (km ++ (ktEdits ++ X))))
    let post := Gt (HeldAnd.encB C)
    have e1 : Z2_R2 C cx cy = pre ++ ((Tk ++ pgReadout (Go (HeldAnd.postG cx cy))) ++ post) := by
      simp only [Z2_R2, km, pre, post, ← hX, List.append_assoc]
    have e2 : Z2_Mid = pre ++ ((Tk ++ pgEdits (Go (HeldAnd.postG cx cy))) ++ post) := by
      simp only [Z2_Mid, pre, post, ← hX, List.append_assoc]
    rw [e1, e2]
    exact (pg_readout_cut cx cy).frame pre post
  exact hPg.trans hSm

theorem entryR3_cut {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    Reduction (entryR3 (.some hc)) (entryP16 (.some hc)) 3 := by
  have hW := w1_readout_cut (.some hc) cx cy
  have hZ := z2_readout_cut (.some hc) cx cy
  have hmid := Reduction.refl (HeldAnd.M1 ++ (W2_Final cx ++ HeldAnd.M2))
  have h1 := hW.app (hmid.app hZ)
  simpa only [entryR3, entryP16, List.append_assoc] using h1

def boundsR3 : Challenge.Bounds := ⟨2003720, 1444868, 1542, 72899982⟩

theorem certificateR3 : Challenge.Certificate entryR3 boundsR3 where
  correct C b R := by
    cases C with
    | zero => exact certificateP16.correct .zero b R
    | @some cx cy hc => exact HeldAnd.Sim.triple (entryR3_cut hc).sim (certificateP16.correct _ b R)
  physical C i hi := by
    cases C with
    | zero => simp [entryR3] at hi
    | @some cx cy hc =>
      rcases (entryR3_cut hc).cov i hi with h | h
      · exact certificateP16.physical _ i h
      · exact h
  toffoli_le C := by
    cases C with
    | zero => change toffoliCount [] ≤ _; unfold toffoliCount; exact Nat.zero_le _
    | @some cx cy hc =>
      have h1 := (entryR3_cut hc).tof
      have h2 := certificateP16.toffoli_le (.some hc)
      simp only [boundsP16] at h2
      show toffoliCount (entryR3 (.some hc)) ≤ 2003720
      omega
  measurements_le C := by
    cases C with
    | zero => change measurementCount [] ≤ _; unfold measurementCount; exact Nat.zero_le _
    | @some cx cy hc =>
      have h1 := (entryR3_cut hc).mcount
      have h2 := certificateP16.measurements_le (.some hc)
      simp only [boundsP16] at h2
      show measurementCount (entryR3 (.some hc)) ≤ 1444868
      omega
  qubits_le C := by
    cases C with
    | zero => exact certificateP16.qubits_le .zero
    | @some cx cy hc =>
      have h2 := certificateP16.qubits_le (.some hc)
      exact le_trans (Finset.card_le_card (Finset.union_subset_union (Finset.Subset.refl _) (entryR3_cut hc).wsub)) h2
  gateSlots_le C := by
    cases C with
    | zero => change 0 ≤ 72899982; exact Nat.zero_le _
    | @some cx cy hc =>
      have h1 := (entryR3_cut hc).slots
      have h2 := certificateP16.gateSlots_le (.some hc)
      simp only [boundsP16] at h2
      show gateSlots (entryR3 (.some hc)) ≤ 72899982
      omega

end ECDSAAdd.Entrant.StairPacket.TripleReadout

namespace ECDSAAdd.Entrant
def entry : Challenge.Entry := StairPacket.TripleReadout.entryR3
def bounds : Challenge.Bounds := StairPacket.TripleReadout.boundsR3
theorem certificate : Challenge.Certificate entry bounds := StairPacket.TripleReadout.certificateR3
end ECDSAAdd.Entrant
