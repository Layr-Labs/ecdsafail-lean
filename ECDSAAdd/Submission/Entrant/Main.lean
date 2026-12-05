import ECDSAAdd.Submission.Entrant.MainW2A
import ECDSAAdd.Submission.Entrant.PairCarry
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

namespace ECDSAAdd.Entrant.StairPacket.DivCarryPair
open ECDSAAdd Arithmetic Challenge Baselines MappedCompressed Secp256k1 BalancedField DirectSkywalk OB5
open StairConcreteAssembly Stair44Resources StairHostsSchedule Stair44Outer
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
open WindowParityCaller WindowFieldCosts W2A_Peephole W2A_Cert SignLoanCore SignLoanCore_h31
open ECDSAAdd.Entrant.StairPacket.HeldAnd (Gk Go Gt Fk Gk_app Go_app fr_app ren_app)
open PortalCut PortalCut.A2 PostCut
open ECDSAAdd.Entrant.StairPacket.OneCtl (mrg)

open ECDSAAdd.Entrant.PairCarry
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def rawPorts : PairCarry.Ports := ![870,1587,1588,871,1589,1590,873,872,1614,526,527]
def physical : PairCarry.Ports := ![4629,5051,5056,4886,5061,5066,5404,5403,5613,4625,4626]

def before : Program := portalCut.take 440
def betweenReads : Program := (portalCut.drop 448).take 95
def afterReads : Program := portalCut.drop 545

def pairedPortal : Program := before ++ (early rawPorts ++ (betweenReads ++ afterReads))

theorem splitPortal : portalCut =
    before ++ (headGates rawPorts ++ (betweenReads ++ ([late0 rawPorts,late1 rawPorts] ++ afterReads))) := by
  decide +kernel

/-- Evaluate the placement with its proven arithmetic form. -/
theorem fastPlace (P : Program) : PhiP P =
    normalizeProgram (renameProgram (StairPlaceFast.outerPlaceB ∘ TailB2.phiSeg87') P) := by
  have eqMap : (fun q => Fk (WindowFieldCosts.gPor q)) =
      StairPlaceFast.outerPlaceB ∘ TailB2.phiSeg87' := by
    funext q
    exact StairPlaceFast.outerPlace_eqB (TailB2.phiSeg87' q)
  rw [← eqMap]
  simp only [PhiP, HeldAnd.Gk_eq, StairSchedule.fieldRename, StairSchedule.parityRename, renameProgram_comp]
  rfl


theorem headPlaced : PhiP (headGates rawPorts) = headGates physical := by
  rw [fastPlace]; decide +kernel

theorem latePlaced : PhiP [late0 rawPorts, late1 rawPorts] = [late0 physical,late1 physical] := by
  rw [fastPlace]; decide +kernel

theorem earlyPlaced : PhiP (early rawPorts) = early physical := by
  rw [fastPlace]; decide +kernel

theorem middleOK : PairCarry.Middle physical (PhiP betweenReads) := by
  rw [fastPlace]; unfold PairCarry.Middle; decide +kernel

theorem cleanBefore (m : List Bool) (s : State) :
    PairCarry.Clean physical (run (Wp ++ PhiP before) m s) := by
  have scratchZero :
      constOK (PhiP before) 5056 false = true ∧ constOK (PhiP before) 5061 false = true ∧
      constOK (PhiP before) 5066 false = true := by
    rw [fastPlace]; decide +kernel
  have heq : pullP (PhiP before) (false, [5403]) =
      pullP ((PhiP PortalCut.portalRaw).take 442) (false, [5403]) := by
    rw [← PhiP_take, fastPlace, fastPlace]
    simp only [← pullS_rev]
    decide +kernel
  have hd : constOK (Wp ++ PhiP before) 5403 false = true := by
    have old := PortalCut.c442
    simp only [constOK, pullS_rev, pullP_append] at old ⊢
    rwa [heq]
  refine ⟨?_, ?_, ?_, constOK_sound _ 5403 false hd m s⟩
  · rw [run_append]; exact constOK_sound _ 5056 false scratchZero.1 _ _
  · rw [run_append]; exact constOK_sound _ 5061 false scratchZero.2.1 _ _
  · rw [run_append]; exact constOK_sound _ 5066 false scratchZero.2.2 _ _

theorem portalPair : Reduction (Wp ++ PhiP pairedPortal) (Wp ++ PhiP portalCut) 2 := by
  have inj : Function.Injective physical := by intro i j; fin_cases i <;> fin_cases j <;> decide
  have h := PairCarry.window (Wp ++ PhiP before) (PhiP betweenReads) physical inj middleOK cleanBefore
  have framed := h.frame [] (PhiP afterReads)
  have old : PhiP portalCut = PhiP before ++ (headGates physical ++ (PhiP betweenReads ++
      ([late0 physical,late1 physical] ++ PhiP afterReads))) := by
    conv_lhs => rw [splitPortal]
    simp only [PhiP_append, headPlaced, latePlaced]
  rw [old]
  simp only [pairedPortal, PhiP_append, earlyPlaced]
  simpa only [List.nil_append, List.append_assoc] using framed

def coreFHeadOC_R : Program := pairedPortal ++ coreRest

def XDf_R : Program :=
  StairSchedule.fieldRename (StairLoan.rebindMany StairSchedule.exclusiveRoles (hostPlan.firstPacket true)
      (JointOdd1588.placedFirstPacketOdd WindowCallerCosts.oddFirstHalf true)) ++
    (StairSchedule.fieldRename FourScratchWindow.clearProgram ++
      StairSchedule.fieldRename (renameProgram Prefix1590.borrow (WindowFieldCosts.group84Sign true ++
        (checkpointPrimitives.unpack 87 ++ renameProgram TailB2.phiSeg87' coreFHeadOC_R))))

theorem xdfPair : Reduction (Gk XDf_R) (Gk XDf_P4) 2 := by
  obtain ⟨G0, hG0⟩ := WindowFieldCosts.group_suffix
  let P0 := Gk (StairSchedule.fieldRename (StairLoan.rebindMany StairSchedule.exclusiveRoles
      (hostPlan.firstPacket true) (JointOdd1588.placedFirstPacketOdd WindowCallerCosts.oddFirstHalf true))) ++
    (Gk (StairSchedule.fieldRename FourScratchWindow.clearProgram) ++
      Gk (StairSchedule.fieldRename (renameProgram Prefix1590.borrow G0)))
  have eOld : Gk XDf_P4 = P0 ++ ((Wp ++ PhiP portalCut) ++ PhiP coreRest) := by
    rw [XDf_P4, ← hG0, coreFHeadOC_P4]
    simp only [P0, Wp, PhiP, fr_app, ren_app, Gk_app, List.append_assoc]
  have eNew : Gk XDf_R = P0 ++ ((Wp ++ PhiP pairedPortal) ++ PhiP coreRest) := by
    rw [XDf_R, ← hG0, coreFHeadOC_R]
    simp only [P0, Wp, PhiP, fr_app, ren_app, Gk_app, List.append_assoc]
  rw [eNew, eOld]
  exact portalPair.frame P0 (PhiP coreRest)

def w1Pair (C : Point) (cx cy : Fp) : Program :=
  Gt (HeldAnd.encA C) ++ Go (HeldAnd.preG cx cy) ++
    (Gk XDf_R ++ (mrg (KDp_h31.take 2429) 81 RKD_h31 ++ (sdEdits SDa_h31 ++ Gk YDfB_Sign))) ++
    HeldAnd.Gd.take 1921

theorem w1Cut (C : Point) (cx cy : Fp) : Reduction (w1Pair C cx cy) (W1_P12 C cx cy) 2 := by
  let pre := Gt (HeldAnd.encA C) ++ Go (HeldAnd.preG cx cy)
  let post := (mrg (KDp_h31.take 2429) 81 RKD_h31 ++ (sdEdits SDa_h31 ++ Gk YDfB_Sign)) ++
    HeldAnd.Gd.take 1921
  simpa only [w1Pair, W1_P12, pre, post, List.append_assoc] using xdfPair.frame pre post


/-! ### The unused multiplication carry column -/

namespace MulColumn

def port : Fin 6 → Wire := ![5605,4991,4996,5001,5595,5600]
def late : Instr := .measureX 5600 [] [.CZ 5126 4626]
def original := smEdits SMn_h31
def mid : Program := (original.drop 473).take 59
def shorter : Program := original.take 468 ++ (mid ++ original.drop 533)

/-- Use closed arithmetic for the physical names when checking small windows. -/
theorem sourceFast : SMn_h31 = normalizeProgram (renameProgram StairPlaceFast.kernelPlaceB smK) := by
  rw [← sm_shape, HeldAnd.Gk_eq]
  have he : Fk = StairPlaceFast.kernelPlaceB := funext StairPlaceFast.kernelPlace_eqB
  rw [he]

theorem containsHead : (original.drop 468).take 5 = DeadColumn.head port := by
  rw [original, sourceFast]; decide +kernel

theorem containsLate : original[532]? = some late := by
  rw [original, sourceFast]; decide +kernel

theorem middleAvoids : port 5 ∉ wires mid := by
  rw [mid, original, sourceFast]; decide +kernel

theorem sameStart : original.take 236 = SMn_h31.take 236 := by
  let y1 := cutAt SMn_h31 469 []
  let y2 := cutAt y1 397 [.CX 5001 5006]
  let y3 := cutAt y2 396 [.CX 4996 5001]
  have l := lt_of_get smG469
  have l1 : y1.length = SMn_h31.length - 1 := by
    simp only [y1, cutAt, List.length_append, List.length_take, List.length_drop, List.length_nil]
    omega
  have l2 : y2.length = y1.length := length_cutAt1 (by omega)
  have l3 : y3.length = y2.length := length_cutAt1 (by omega)
  change (cutAt y3 301 [.CX 5006 5011]).take 236 = _
  rw [take_cutAt (by decide) (by omega), show y3 = cutAt y2 396 [.CX 4996 5001] from rfl,
      take_cutAt (by decide) (by omega), show y2 = cutAt y1 397 [.CX 5001 5006] from rfl,
      take_cutAt (by decide) (by omega), show y1 = cutAt SMn_h31 469 [] from rfl,
      take_cutAt (by decide) l]

-- All three computations inspect a suffix starting after the common prefix.
-- The measured scratch wires reset locally. For the column, the two pulled
-- expressions agree and the existing caller fact supplies its value.
theorem scratchZeros :
    constOK ((original.drop 236).take 232) 4996 false = true ∧
    constOK ((original.drop 236).take 232) 5001 false = true := by
  rw [original, sourceFast]; decide +kernel

theorem matchingColumn :
    pullP ((original.drop 236).take 232) (false,[5600]) =
    pullP ((SMn_h31.drop 236).take 233) (false,[5600]) := by
  rw [original, sourceFast]
  simp only [← pullS_rev]
  decide +kernel

theorem cleanStart (m : List Bool) (s : State) :
    DeadColumn.clean port (run (Gk xmTail ++ original.take 468) m s) := by
  have short := @List.take_add Instr original 236 232
  have long := @List.take_add Instr SMn_h31 236 233
  have hc : constOK (Gk xmTail ++ original.take 468) 5600 false = true := by
    have old := smC469
    have eqn : pullP (original.take 468) (false,[5600]) =
        pullP (SMn_h31.take 469) (false,[5600]) := by
      rw [short, long, pullP_append, pullP_append, sameStart, matchingColumn]
    simp only [constOK, pullS_rev, pullP_append] at old ⊢
    rwa [eqn]
  refine ⟨?_, ?_, constOK_sound _ 5600 false hc m s⟩
  · rw [short, ← List.append_assoc, run_append]
    exact constOK_sound _ 4996 false scratchZeros.1 _ _
  · rw [short, ← List.append_assoc, run_append]
    exact constOK_sound _ 5001 false scratchZeros.2 _ _

theorem split : original = original.take 468 ++
    (DeadColumn.head port ++ (mid ++ ([late] ++ original.drop 533))) := by
  have h0 : original.take 473 = original.take 468 ++ DeadColumn.head port := by
    rw [show 473 = 468 + 5 from rfl, List.take_add, containsHead]
  have h1 : original.take 532 = original.take 473 ++ mid := @List.take_add Instr original 473 59
  have h2 : original.take 533 = original.take 532 ++ [late] := by
    rw [show 533 = 532 + 1 from rfl, List.take_add_one, containsLate]; rfl
  calc
    original = original.take 533 ++ original.drop 533 := (List.take_append_drop ..).symm
    _ = _ := by rw [h2,h1,h0]; simp only [List.append_assoc]

theorem cutTail : Reduction (Gk xmTail ++ shorter) (Gk xmTail ++ original) 1 3 9 := by
  have inj : Function.Injective port := by intro i j; fin_cases i <;> fin_cases j <;> decide
  have h := DeadColumn.window (Gk xmTail ++ original.take 468) mid port inj middleAvoids cleanStart 5126 4626
  have framed := h.frame [] (original.drop 533)
  have old : Gk xmTail ++ original = Gk xmTail ++ (original.take 468 ++
      (DeadColumn.head port ++ (mid ++ ([late] ++ original.drop 533)))) := congrArg (Gk xmTail ++ ·) split
  rw [old]
  simpa only [shorter, late, List.nil_append, List.append_assoc] using framed

theorem cut : Reduction (Gk XMf0_Sign ++ shorter) (Gk XMf0_Sign ++ original) 1 3 9 := by
  obtain ⟨front, eqn⟩ := xm_suffix
  rw [← eqn, Gk_app]
  simpa only [List.append_nil, List.append_assoc] using cutTail.frame (Gk front) []

end MulColumn

def z2Pair (C : Point) (cx cy : Fp) : Program :=
  HeldAnd.GR.drop (1194 + 1) ++
    (Gk XMf0_Sign ++ (MulColumn.shorter ++ (mrg (KMHp_h31.drop 541) 2341 RKM_h31 ++
      (ktEdits ++ Gk OneCtl.YMf)))) ++
    pgEdits (Go (HeldAnd.postG cx cy)) ++ Gt (HeldAnd.encB C)

theorem z2Cut (C : Point) (cx cy : Fp) : Reduction (z2Pair C cx cy) (Z2_P16 C cx cy) 1 3 9 := by
  let lastPart := (mrg (KMHp_h31.drop 541) 2341 RKM_h31 ++ (ktEdits ++ Gk OneCtl.YMf)) ++
    (pgEdits (Go (HeldAnd.postG cx cy)) ++ Gt (HeldAnd.encB C))
  simpa only [z2Pair, Z2_P16, MulColumn.original, lastPart, List.append_assoc] using
    MulColumn.cut.frame (HeldAnd.GR.drop (1194 + 1)) lastPart

def entryPair : Challenge.Entry := fun C => match C with
  | .zero => []
  | @WeierstrassCurve.Affine.Point.some _ _ _ cx cy hc =>
      w1Pair (.some hc) cx cy ++ (HeldAnd.M1 ++ (W2_Final cx ++ (HeldAnd.M2 ++ z2Pair (.some hc) cx cy)))

theorem entryCut {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    Reduction (entryPair (.some hc)) (entryP16 (.some hc)) 3 7 21 :=
  (w1Cut (.some hc) cx cy).app ((Reduction.refl _).app ((Reduction.refl _).app
    ((Reduction.refl _).app (z2Cut (.some hc) cx cy))))

def boundsPair : Challenge.Bounds := ⟨2003720, 1444867, 1542, 72899979⟩

theorem certificatePair : Challenge.Certificate entryPair boundsPair where
  correct C b R := by
    cases C with
    | zero => exact certificateP16.correct .zero b R
    | @some cx cy hc => exact HeldAnd.Sim.triple (entryCut hc).sim (certificateP16.correct _ b R)
  physical C i hi := by
    cases C with
    | zero => simp [entryPair] at hi
    | @some cx cy hc =>
      rcases (entryCut hc).cov i hi with h | h
      · exact certificateP16.physical _ i h
      · exact h
  toffoli_le C := by
    cases C with
    | zero => change toffoliCount [] ≤ _; unfold toffoliCount; exact Nat.zero_le _
    | @some cx cy hc =>
      have h1 := (entryCut hc).tof
      have h2 := certificateP16.toffoli_le (.some hc)
      simp only [boundsP16] at h2
      show toffoliCount (entryPair (.some hc)) ≤ 2003720
      omega
  measurements_le C := by
    cases C with
    | zero => change measurementCount [] ≤ _; unfold measurementCount; exact Nat.zero_le _
    | @some cx cy hc =>
      have h1 := (entryCut hc).mcount
      have h2 := certificateP16.measurements_le (.some hc)
      simp only [boundsP16] at h2
      show measurementCount (entryPair (.some hc)) ≤ 1444867
      omega
  qubits_le C := by
    cases C with
    | zero => exact certificateP16.qubits_le .zero
    | @some cx cy hc =>
      have h2 := certificateP16.qubits_le (.some hc)
      exact le_trans (Finset.card_le_card (Finset.union_subset_union (Finset.Subset.refl _) (entryCut hc).wsub)) h2
  gateSlots_le C := by
    cases C with
    | zero => change 0 ≤ 72899979; exact Nat.zero_le _
    | @some cx cy hc =>
      have h1 := (entryCut hc).slots
      have h2 := certificateP16.gateSlots_le (.some hc)
      simp only [boundsP16] at h2
      show gateSlots (entryPair (.some hc)) ≤ 72899979
      omega

end ECDSAAdd.Entrant.StairPacket.DivCarryPair

namespace ECDSAAdd.Entrant
def entry : Challenge.Entry := StairPacket.DivCarryPair.entryPair
def bounds : Challenge.Bounds := StairPacket.DivCarryPair.boundsPair
theorem certificate : Challenge.Certificate entry bounds := StairPacket.DivCarryPair.certificatePair
end ECDSAAdd.Entrant
