import ECDSAAdd.Submission.Entrant.MainW2A

-- ===== (was Cut16.lean) =====
open ECDSAAdd

/-! Four more constant-control Toffolis at the head of the backward walk of `postG`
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



-- ===== (was ReadoutLib.lean) =====
open ECDSAAdd

/-! Readout moving.  The window
`CCX a b u; CX u d; measureX u [] [CZ a b]; Mid; measureX d [] [CZ f g]`
with `u = 0` on entry, `d` untouched by `Mid` and `f`, `g` never written by `Mid` is simulated by
`measureX d [] [CZ f g, CZ a b]; Mid`: one Toffoli and two measurements fewer. -/

namespace ECDSAAdd.Entrant.StairPacket.Readout
open ECDSAAdd Arithmetic Challenge Baselines Secp256k1
open ECDSAAdd.Entrant.StairPacket.PortalCut
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.HeldAnd (Go Gk Go_app ren_app)
open ECDSAAdd.Entrant.StairPacket.PostCut (pp_app)
open ECDSAAdd.RecordedQuantum (shiftPhase run_shift)
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def oldW (a b u d f g : Wire) (Mid : Program) : Program :=
  [.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] ++ (Mid ++ [.measureX d [] [.CZ f g]])

def newW (a b d f g : Wire) (Mid : Program) : Program :=
  .measureX d [] [.CZ f g, .CZ a b] :: Mid

theorem keep_of_pull {P : Program} {q : Wire} (h : pullP P (false,[q]) = some (false,[q]))
    (m : List Bool) (s : State) : (run P m s).basis q = s.basis q := by
  have := pullP_sound P (false,[q]) (false,[q]) h m s
  simpa [Aff.eval, parity] using this

theorem readout_local (a b u d f g : Wire) (Mid : Program)
    (hau : a ≠ u) (hbu : b ≠ u) (hdu : d ≠ u) (had : a ≠ d) (hbd : b ≠ d)
    (hfd : f ≠ d) (hgd : g ≠ d)
    (hd : d ∉ wires Mid)
    (hf : pullP Mid (false,[f]) = some (false,[f])) (hg : pullP Mid (false,[g]) = some (false,[g]))
    (s : State) (hu : s.basis u = false) (m : List Bool) :
    ∃ m', run (newW a b d f g Mid) m s = run (oldW a b u d f g Mid) m' s := by
  let n := measurementCount Mid
  let m2 := m.headD false
  let X : List Bool := m.tail.take n ++ List.replicate (n - m.tail.length) false
  have hX : X.length = n := by
    simp only [X, List.length_append, List.length_take, List.length_replicate]; omega
  refine ⟨false :: (X ++ m2 :: m.tail.drop n), ?_⟩
  let ab := s.basis a && s.basis b
  let d0 := s.basis d
  let s3 : State := ⟨s.phase, writeBit s.basis d (d0 ^^ ab)⟩
  let s1' : State := ⟨s.phase, writeBit s.basis d false⟩
  have hpre : run [.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] [false] s = s3 := by
    simp only [run, measureAndCorrect, List.headD_cons]
    apply State.extensionality
    · simp [correct, s3]
    · funext w
      simp only [correct, writeBit, Function.update, s3, d0, ab]
      by_cases hwu : w = u
      · subst hwu; simp [hdu.symm, hu, hau, hbu]
      · by_cases hwd : w = d
        · subst hwd; simp [hwu, hdu, had, hbd, hu]
        · simp [hwu, hwd]
  have hold : run (oldW a b u d f g Mid) (false :: (X ++ m2 :: m.tail.drop n)) s =
      measureAndCorrect d [] [.CZ f g] m2 (run Mid X s3) := by
    rw [oldW, run_append]
    have h1 : measurementCount [Instr.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] = 1 := rfl
    rw [h1]
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    rw [hpre, run_append]
    simp only [n] at hX
    rw [List.take_left' hX, List.drop_left' hX]
    rfl
  have hX' : ∀ t, run Mid X t = run Mid m.tail t := by
    intro t
    simp only [X]
    rw [run_pad_false, ← run_take Mid m.tail]
  have hnew : run (newW a b d f g Mid) m s = run Mid X (measureAndCorrect d [] [.CZ f g, .CZ a b] m2 s) := by
    rw [hX']; rfl
  rw [hnew, hold]
  -- compare
  let S := wires Mid
  have hagree : ∀ w ∈ S, s3.basis w = s1'.basis w := by
    intro w hw
    have : w ≠ d := fun h => hd (h ▸ hw)
    simp [s3, s1', writeBit, Function.update, this]
  obtain ⟨hph, hbs⟩ := run_measured_locality Mid S (subset_refl _) s3 s1' X rfl hagree
  have hfA := keep_of_pull hf X s3
  have hgA := keep_of_pull hg X s3
  have hdA := run_preserves_outside Mid X s3 d hd
  have hdB := run_preserves_outside Mid X s1' d hd
  have hshift : measureAndCorrect d [] [.CZ f g, .CZ a b] m2 s =
      shiftPhase ((m2 && d0) ^^ ((m2 && (s.basis f && s.basis g)) ^^ (m2 && ab))) s1' := by
    apply State.extensionality
    · simp only [measureAndCorrect, shiftPhase, s1', ab, d0, writeBit]
      cases m2 <;> simp only [correct, Bool.false_eq_true, ↓reduceIte, if_true, if_false, Bool.true_and, Bool.false_and,
        Function.update_of_ne hfd, Function.update_of_ne hgd, Function.update_of_ne had,
        Function.update_of_ne hbd] <;>
      generalize s.phase = p <;> generalize s.basis d = x <;> generalize s.basis f = xf <;>
      generalize s.basis g = xg <;> generalize s.basis a = xa <;> generalize s.basis b = xb <;>
      revert p x xf xg xa xb <;> decide
    · cases m2 <;> simp only [measureAndCorrect, correct, shiftPhase, s1', Bool.false_eq_true, ↓reduceIte, if_true, if_false]
  rw [hshift, run_shift]
  have e1 : (run Mid X s3).basis d = (d0 ^^ ab) := by
    rw [hdA]; simp only [s3, writeBit, Function.update_self]
  have e2 : (run Mid X s3).basis f = s.basis f := by
    rw [hfA]; simp only [s3, writeBit, Function.update_of_ne hfd]
  have e3 : (run Mid X s3).basis g = s.basis g := by
    rw [hgA]; simp only [s3, writeBit, Function.update_of_ne hgd]
  apply State.extensionality
  · simp only [measureAndCorrect, shiftPhase, writeBit]
    rw [hph]
    cases m2 <;> simp only [correct, Bool.false_eq_true, ↓reduceIte, if_true, if_false, Bool.true_and, Bool.false_and,
        Function.update_of_ne hfd, Function.update_of_ne hgd, e1, e2, e3] <;>
      generalize (run Mid X s1').phase = p <;> generalize d0 = x <;> generalize s.basis f = xf <;>
      generalize s.basis g = xg <;> generalize ab = xa <;>
      revert p x xf xg xa <;> decide
  · funext w
    have key : (writeBit (run Mid X s3).basis d false) w = (run Mid X s1').basis w := by
      simp only [writeBit]
      by_cases hwd : w = d
      · rw [hwd, Function.update_self, hdB]; simp [s1', writeBit]
      · rw [Function.update_of_ne hwd]
        by_cases hwS : w ∈ S
        · exact hbs w hwS
        · rw [run_preserves_outside Mid X s3 w hwS, run_preserves_outside Mid X s1' w hwS]
          simp only [s3, s1', writeBit, Function.update_of_ne hwd]
    cases m2 <;> simpa only [measureAndCorrect, correct, shiftPhase, Bool.false_eq_true, ↓reduceIte, if_true, if_false] using key.symm

/-- `CutW` with a measurement inequality instead of an equality. -/
structure CutM (P Q : Program) (n : Nat) : Prop where
  sim : HeldAnd.Sim P Q
  cov : ∀ j ∈ P, j ∈ Q ∨ instructionValid j
  wsub : wires P ⊆ wires Q
  tof : toffoliCount P + n = toffoliCount Q
  mle : measurementCount P ≤ measurementCount Q
  slots : gateSlots P ≤ gateSlots Q

theorem CutM.ofW {P Q : Program} {n : Nat} (h : CutW P Q n) : CutM P Q n :=
  ⟨h.sim, h.cov, h.wsub, h.tof, le_of_eq h.mcount, h.slots⟩

theorem CutM.refl (P : Program) : CutM P P 0 := CutM.ofW (CutW.refl P)

theorem CutM.app {A A' B B' : Program} {n1 n2 : Nat} (h1 : CutM A A' n1) (h2 : CutM B B' n2) :
    CutM (A ++ B) (A' ++ B') (n1 + n2) where
  sim := HeldAnd.Sim.append h1.sim h2.sim
  cov := by
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · rcases h1.cov j h with h' | h'
      · exact Or.inl (List.mem_append_left _ h')
      · exact Or.inr h'
    · rcases h2.cov j h with h' | h'
      · exact Or.inl (List.mem_append_right _ h')
      · exact Or.inr h'
  wsub := by rw [wires_append, wires_append]; exact Finset.union_subset_union h1.wsub h2.wsub
  tof := by have := h1.tof; have := h2.tof; simp only [toffoliCount_append]; omega
  mle := by have := h1.mle; have := h2.mle; simp only [measurementCount_append]; omega
  slots := by have := h1.slots; have := h2.slots; simp only [gateSlots_append]; omega

theorem CutM.trans {P Q R : Program} {n m : Nat} (h1 : CutM P Q n) (h2 : CutM Q R m) : CutM P R (n + m) where
  sim := HeldAnd.Sim.trans h1.sim h2.sim
  cov := by
    intro j hj
    rcases h1.cov j hj with h | h
    · exact h2.cov j h
    · exact Or.inr h
  wsub := Finset.Subset.trans h1.wsub h2.wsub
  tof := by have := h1.tof; have := h2.tof; omega
  mle := le_trans h1.mle h2.mle
  slots := le_trans h1.slots h2.slots

theorem CutM.cast {P Q : Program} {n m : Nat} (h : CutM P Q n) (e : n = m) : CutM P Q m := e ▸ h

theorem pad_len (m : List Bool) (n : Nat) :
    (m.take n ++ List.replicate (n - m.length) false).length = n := by
  simp only [List.length_append, List.length_take, List.length_replicate]; omega

theorem run_pad (P : Program) (m : List Bool) (s : State) :
    run P (m.take (measurementCount P) ++ List.replicate (measurementCount P - m.length) false) s = run P m s := by
  rw [run_pad_false, run_take]

/-- simulation of a middle piece under a precondition established by the prefix -/
theorem sim_cond (A B2 B C : Program) (Pre : State → Prop) (hA : ∀ m s, Pre (run A m s))
    (hB : ∀ t, Pre t → ∀ m, ∃ m', run B2 m t = run B m' t) :
    HeldAnd.Sim (A ++ (B2 ++ C)) (A ++ (B ++ C)) := by
  intro s m
  obtain ⟨m', h⟩ := hB (run A (m.take (measurementCount A)) s) (hA _ s)
    ((m.drop (measurementCount A)).take (measurementCount B2))
  refine ⟨(m.take (measurementCount A) ++ List.replicate (measurementCount A - m.length) false) ++
    ((m'.take (measurementCount B) ++ List.replicate (measurementCount B - m'.length) false) ++
      (m.drop (measurementCount A)).drop (measurementCount B2)), ?_⟩
  have hmA := pad_len m (measurementCount A)
  have hX := pad_len m' (measurementCount B)
  rw [run_append, run_append, run_append, run_append]
  rw [List.take_left' hmA, List.drop_left' hmA, List.take_left' hX, List.drop_left' hX]
  rw [run_pad_false, h, run_pad_false]
  simp only [run_take]

def midOf (Y : Program) (i j : Nat) : Program := (Y.drop (i + 3)).take (j - (i + 3))

def readAt (Y : Program) (i j : Nat) (a b d f g : Wire) : Program :=
  Y.take i ++ (.measureX d [] [.CZ f g, .CZ a b] :: (midOf Y i j ++ Y.drop (j + 1)))

def siteOK (Y : Program) (i j : Nat) (a b u d f g : Wire) : Bool :=
  decide (Y[i]? = some (.CCX a b u)) && decide (Y[i+1]? = some (.CX u d)) &&
  decide (Y[i+2]? = some (.measureX u [] [.CZ a b])) && decide (Y[j]? = some (.measureX d [] [.CZ f g])) &&
  decide (i + 3 ≤ j) &&
  decide (a ≠ u ∧ b ≠ u ∧ d ≠ u ∧ a ≠ d ∧ b ≠ d ∧ f ≠ d ∧ g ≠ d ∧ a ≠ b ∧ f ≠ g) &&
  decide (d ∉ wires (midOf Y i j)) &&
  decide (pullP (midOf Y i j) (false,[f]) = some (false,[f])) &&
  decide (pullP (midOf Y i j) (false,[g]) = some (false,[g])) &&
  constOK (Y.take i) u false

theorem split_site {Y : Program} {i j : Nat} {x0 x1 x2 xj : Instr}
    (h0 : Y[i]? = some x0) (h1 : Y[i+1]? = some x1) (h2 : Y[i+2]? = some x2) (hj : Y[j]? = some xj)
    (hij : i + 3 ≤ j) :
    Y = Y.take i ++ ([x0, x1, x2] ++ (midOf Y i j ++ [xj])) ++ Y.drop (j + 1) := by
  obtain ⟨l0, e0⟩ := List.getElem?_eq_some_iff.mp h0
  obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.mp h1
  obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.mp h2
  obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.mp hj
  have d0 : Y.drop i = x0 :: x1 :: x2 :: Y.drop (i + 3) := by
    rw [List.drop_eq_getElem_cons l0, List.drop_eq_getElem_cons l1, List.drop_eq_getElem_cons l2, e0, e1, e2]
  have dj : Y.drop j = xj :: Y.drop (j + 1) := by rw [List.drop_eq_getElem_cons lj, ej]
  have dm : Y.drop (i + 3) = midOf Y i j ++ Y.drop j := by
    have := List.take_append_drop (j - (i + 3)) (Y.drop (i + 3))
    rw [List.drop_drop, show i + 3 + (j - (i + 3)) = j by omega] at this
    exact this.symm
  conv_lhs => rw [← List.take_append_drop i Y, d0, dm, dj]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

theorem cutM_readout {Y : Program} {i j : Nat} {a b u d f g : Wire}
    (h : siteOK Y i j a b u d f g = true) : CutM (readAt Y i j a b d f g) Y 1 := by
  simp only [siteOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, hj⟩, hij⟩, ⟨hau, hbu, hdu, had, hbd, hfd, hgd, hab, hfg⟩⟩, hd⟩, hf⟩, hg⟩, hc⟩ := h
  have eY := split_site h0 h1 h2 hj hij
  have eN : readAt Y i j a b d f g =
      Y.take i ++ ([.measureX d [] [.CZ f g, .CZ a b]] ++ midOf Y i j) ++ Y.drop (j + 1) := by
    simp only [readAt, List.cons_append, List.nil_append, List.append_assoc]
  rw [eN]
  suffices hs : CutM (Y.take i ++ ([.measureX d [] [.CZ f g, .CZ a b]] ++ midOf Y i j) ++ Y.drop (j + 1))
      (Y.take i ++ ([.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] ++
      (midOf Y i j ++ [.measureX d [] [.CZ f g]])) ++ Y.drop (j + 1)) 1 by
    rw [← eY] at hs; exact hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := sim_cond (Y.take i) ([.measureX d [] [.CZ f g, .CZ a b]] ++ midOf Y i j)
      ([.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] ++ (midOf Y i j ++ [.measureX d [] [.CZ f g]]))
      (Y.drop (j + 1)) (fun t => t.basis u = false)
      (fun m s => constOK_sound _ _ _ hc m s)
      (fun t ht m => readout_local a b u d f g (midOf Y i j) hau hbu hdu had hbd hfd hgd hd hf hg t ht m)
    simpa only [List.append_assoc] using this
  · intro x hx
    by_cases hxn : x = .measureX d [] [.CZ f g, .CZ a b]
    · right; subst hxn
      simp only [instructionValid, correctionValid, List.mem_cons, List.mem_nil_iff, or_false,
        forall_eq_or_imp, forall_eq]
      exact ⟨fun _ h => h.elim, hfg, hab⟩
    · left
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
      tauto
  · have hM : ∀ q ∈ wires [Instr.measureX d [] [.CZ f g, .CZ a b]],
        q ∈ wires [Instr.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] ∨ q ∈ wires [Instr.measureX d [] [.CZ f g]] := by
      intro q hq
      simp only [wires, Instr.wires, correctionWires, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, List.foldr] at hq ⊢
      tauto
    intro q hq
    simp only [wires_append, Finset.mem_union] at hq ⊢
    rcases hq with (h | (h | h)) | h
    · exact Or.inl (Or.inl h)
    · rcases hM q h with h' | h'
      · exact Or.inl (Or.inr (Or.inl h'))
      · exact Or.inl (Or.inr (Or.inr (Or.inr h')))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr h
  · simp only [toffoliCount_append, toffoliCount]; omega
  · simp only [measurementCount_append, measurementCount]; omega
  · simp only [gateSlots_append]
    simp only [gateSlots, instructionSlots, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil, List.map_append, List.sum_append]; omega

structure Site where
  k : Nat
  i : Nat
  j : Nat
  a : Wire
  b : Wire
  u : Wire
  d : Wire
  f : Wire
  g : Wire
  deriving DecidableEq, Repr, Inhabited

def Site.ok (s : Site) (Y : Program) : Bool := siteOK Y s.i s.j s.a s.b s.u s.d s.f s.g
def Site.edit (s : Site) (Y : Program) : Program := readAt Y s.i s.j s.a s.b s.d s.f s.g

def edit1 (L : List Program) (s : Site) : List Program := L.set s.k (s.edit (L.getD s.k []))
def editAll (L : List Program) (ss : List Site) : List Program := ss.foldl edit1 L

theorem flatten_set {L : List Program} {k : Nat} (hk : k < L.length) (Y : Program) :
    (L.set k Y).flatten = (L.take k).flatten ++ (Y ++ (L.drop (k + 1)).flatten) := by
  rw [List.set_eq_take_append_cons_drop, if_pos hk]
  simp only [List.flatten_append, List.flatten_cons]

theorem flatten_split {L : List Program} {k : Nat} (hk : k < L.length) :
    L.flatten = (L.take k).flatten ++ (L.getD k [] ++ (L.drop (k + 1)).flatten) := by
  conv_lhs => rw [← List.take_append_drop k L, List.drop_eq_getElem_cons hk]
  simp only [List.flatten_append, List.flatten_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
    Option.getD_some]

theorem cutM_set {L : List Program} {k : Nat} (hk : k < L.length) {Y : Program} {n : Nat}
    (h : CutM Y (L.getD k []) n) : CutM (L.set k Y).flatten L.flatten n := by
  rw [flatten_set hk, flatten_split hk]
  exact ((CutM.refl _).app (h.app (CutM.refl _))).cast (by omega)

theorem editAll_cut : ∀ (ss : List Site) (L : List Program),
    (ss.map Site.k).Nodup → (∀ s ∈ ss, s.k < L.length ∧ s.ok (L.getD s.k []) = true) →
    CutM (editAll L ss).flatten L.flatten ss.length
  | [], L, _, _ => CutM.refl _
  | s :: ss, L, hn, hs => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    obtain ⟨hk, hok⟩ := hs s List.mem_cons_self
    have h1 : CutM (edit1 L s).flatten L.flatten 1 := cutM_set hk (cutM_readout hok)
    have hlen : (edit1 L s).length = L.length := List.length_set
    have h2 := editAll_cut ss (edit1 L s) hn.2 (by
      intro t ht
      obtain ⟨tk, tok⟩ := hs t (List.mem_cons_of_mem _ ht)
      have hne : s.k ≠ t.k := fun e => hn.1 ⟨t, ht, e.symm⟩
      refine ⟨hlen ▸ tk, ?_⟩
      have : (edit1 L s).getD t.k [] = L.getD t.k [] := by
        simp only [edit1, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
      rw [this]; exact tok)
    exact (h2.trans h1).cast (by simp only [List.length_cons])

/-! ### The forward walk of `preG` as a list of placed pieces -/

set_option maxRecDepth 100000

def Pl (X : Program) : Program := Go (Stair44Outer.phasePlace (renameProgram Stair44WalkMap.rest X))
def LP : List Program := (Shadow20.MergeCut.interiorFC true).map Pl

theorem Pl_app (a b : Program) : Pl (a ++ b) = Pl a ++ Pl b := by
  simp only [Pl, ren_app, pp_app, Go_app]

theorem Pl_flatten (L : List Program) : Pl L.flatten = (L.map Pl).flatten := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.flatten_cons, Pl_app, ih, List.map_cons]

def preA (cx cy : Fp) : Program :=
  Go (Stair44PointMap.encodeY (EntryFuseOdd.entryYAllOdd layout (-cy))) ++
  Go (Stair44PointMap.switchX (FlagEntry.entryXNew layout (FlagEntry.pkW layout) (-cx))) ++
  Go (Stair44Outer.phasePlace (renameProgram Stair44WalkMap.first (Rolling1588TickGap.forward true 1 15))) ++
  Pl (Rolling1588TickGap.forward true 16 29)

def preB : Program := Go (Stair44Outer.phasePlace WindowWalkCosts.firstPackTail)

theorem preG_split (cx cy : Fp) : Go (HeldAnd.preG cx cy) = preA cx cy ++ (LP.flatten ++ preB) := by
  have hf : Shadow20.MergeCut.forward true = (Shadow20.MergeCut.interiorFC true).flatten := rfl
  unfold HeldAnd.preG WindowWalkCosts.forward
  rw [WindowWalkCosts.fwd_zero, List.append_nil, hf]
  simp only [preA, preB, LP, ← Pl_flatten, Pl, Go_app, pp_app, ren_app, List.append_assoc]
/-- the readout sites in the placed forward walk of `preG` (element, CCX index, late measurement index, wires) -/
def sitesF : List Site := [
  ⟨0, 219, 263, 4629, 5412, 5413, 4886, 5647, 4417⟩,
  ⟨5, 169, 210, 241, 5413, 5414, 242, 5399, 4415⟩,
  ⟨11, 169, 210, 233, 5413, 5414, 234, 5399, 4422⟩,
  ⟨17, 169, 210, 226, 5413, 5414, 227, 5399, 4430⟩,
  ⟨23, 169, 210, 218, 5413, 5414, 219, 5399, 4437⟩,
  ⟨29, 169, 210, 211, 5413, 5414, 212, 5399, 4445⟩,
  ⟨35, 169, 210, 203, 5413, 5414, 204, 5399, 4452⟩,
  ⟨41, 169, 210, 196, 5413, 5414, 197, 5399, 4460⟩,
  ⟨47, 169, 210, 188, 5413, 5414, 189, 5399, 4467⟩,
  ⟨53, 219, 275, 183, 5418, 5419, 184, 5399, 4482⟩,
  ⟨60, 219, 275, 173, 5418, 5419, 174, 5399, 4492⟩,
  ⟨67, 219, 275, 163, 5418, 5419, 164, 5399, 4502⟩,
  ⟨74, 219, 275, 153, 5418, 5419, 154, 5399, 4512⟩,
  ⟨81, 219, 275, 143, 5418, 5419, 144, 5399, 4522⟩,
  ⟨88, 219, 275, 133, 5418, 5419, 134, 5399, 4532⟩,
  ⟨95, 219, 275, 123, 5418, 5419, 124, 5399, 4542⟩,
  ⟨102, 219, 275, 113, 5418, 5419, 114, 5399, 4552⟩,
  ⟨109, 219, 275, 103, 5418, 5419, 104, 5399, 4562⟩,
  ⟨116, 219, 275, 93, 5418, 5419, 94, 5399, 4572⟩,
  ⟨123, 169, 210, 81, 5413, 5414, 82, 5399, 4575⟩,
  ⟨129, 169, 210, 73, 5413, 5414, 74, 5399, 4582⟩,
  ⟨135, 169, 210, 66, 5413, 5414, 67, 5399, 4590⟩,
  ⟨141, 169, 210, 58, 5413, 5414, 59, 5399, 4597⟩]

/-! ### The forward walk after the square (`fwdHeadOC_h31` inside `W2_Final`) -/

def L2 : List Program :=
  Shadow20.MergeCut.interiorPrefixF false ++
    (Shadow20.MergeCut.interiorEdges.flatMap (fun e => e.newF ++ Shadow20.MergeCut.interiorBodyF false e.right) ++
      (Shadow20.MergeCut.edge34P.newF ++ (Shadow20.MergeCut.mid4F ++
        (Shadow20.MergeCut_h31.edge45P_h31.newF ++ Shadow20.MergeCut_h31.mid5F_h31))))

def LQ : List Program := L2.map Pl

theorem fwdHead_eq : OneCtl.GW W2A_Peephole.fwdHeadOC_h31 = LQ.flatten := by
  show Pl W2A_Peephole.fwdHeadOC_h31 = _
  rw [W2A_Peephole.fwdHeadOC_h31, Pl_flatten]
  rfl

/-- the readout sites in the placed walk `LQ` -/
def sitesW : List Site := [
  ⟨0, 219, 263, 4629, 5412, 5413, 4886, 5647, 4417⟩,
  ⟨5, 169, 210, 241, 5413, 5414, 242, 5399, 4415⟩,
  ⟨11, 169, 210, 233, 5413, 5414, 234, 5399, 4422⟩,
  ⟨17, 169, 210, 226, 5413, 5414, 227, 5399, 4430⟩,
  ⟨23, 169, 210, 218, 5413, 5414, 219, 5399, 4437⟩,
  ⟨29, 169, 210, 211, 5413, 5414, 212, 5399, 4445⟩,
  ⟨35, 169, 210, 203, 5413, 5414, 204, 5399, 4452⟩,
  ⟨41, 169, 210, 196, 5413, 5414, 197, 5399, 4460⟩,
  ⟨47, 169, 210, 188, 5413, 5414, 189, 5399, 4467⟩,
  ⟨53, 219, 275, 183, 5418, 5419, 184, 5399, 4482⟩,
  ⟨60, 219, 275, 173, 5418, 5419, 174, 5399, 4492⟩,
  ⟨67, 219, 275, 163, 5418, 5419, 164, 5399, 4502⟩,
  ⟨74, 219, 275, 153, 5418, 5419, 154, 5399, 4512⟩,
  ⟨81, 219, 275, 143, 5418, 5419, 144, 5399, 4522⟩,
  ⟨88, 219, 275, 133, 5418, 5419, 134, 5399, 4532⟩,
  ⟨95, 219, 275, 123, 5418, 5419, 124, 5399, 4542⟩,
  ⟨102, 219, 275, 113, 5418, 5419, 114, 5399, 4552⟩,
  ⟨109, 219, 275, 103, 5418, 5419, 104, 5399, 4562⟩,
  ⟨116, 219, 275, 93, 5418, 5419, 94, 5399, 4572⟩,
  ⟨123, 169, 210, 81, 5413, 5414, 82, 5399, 4575⟩,
  ⟨129, 169, 210, 73, 5413, 5414, 74, 5399, 4582⟩,
  ⟨135, 169, 210, 66, 5413, 5414, 67, 5399, 4590⟩,
  ⟨141, 169, 210, 58, 5413, 5414, 59, 5399, 4597⟩,
  ⟨147, 169, 210, 51, 5413, 5414, 52, 5399, 4605⟩]

end ECDSAAdd.Entrant.StairPacket.Readout


-- ===== (was ReadoutLibX.lean) =====
open ECDSAAdd

/-! Readout moving with a NOT on the readout register in between.  The window
`CCX a b u; CX u d; measureX u [] [CZ a b]; M1; X d; M2; measureX d [] [CZ f g]`
(`u = 0` on entry, `d` untouched by `M1`, `M2`, and `f`, `g` never written) is simulated by
`X d; measureX d [] [CZ f g, CZ a b]; M1; M2`.  This is the last link of each carry-uncompute chain
in the backward walks. -/

namespace ECDSAAdd.Entrant.StairPacket.Readout
open ECDSAAdd Arithmetic Challenge Baselines Secp256k1
open ECDSAAdd.Entrant.StairPacket.PortalCut
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.HeldAnd (Go Gk Go_app ren_app)
open ECDSAAdd.Entrant.StairPacket.PostCut (pp_app UH uh_len pgEdits bwd_split)
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

def flipD (d : Wire) (t : State) : State := ⟨t.phase, writeBit t.basis d (!t.basis d)⟩

theorem run_flip (P : Program) (d : Wire) (hd : d ∉ wires P) (m : List Bool) (t : State) :
    run P m (flipD d t) = flipD d (run P m t) := by
  have hag : ∀ w ∈ wires P, (flipD d t).basis w = t.basis w := by
    intro w hw
    have : w ≠ d := fun h => hd (h ▸ hw)
    simp [flipD, writeBit, Function.update, this]
  obtain ⟨hph, hbs⟩ := run_measured_locality P (wires P) (subset_refl _) (flipD d t) t m rfl hag
  apply State.extensionality
  · simpa [flipD] using hph
  · funext w
    by_cases hw : w ∈ wires P
    · rw [hbs w hw]
      have : w ≠ d := fun h => hd (h ▸ hw)
      simp [flipD, writeBit, Function.update, this]
    · rw [run_preserves_outside P m _ w hw]
      by_cases hwd : w = d
      · subst hwd; simp [flipD, writeBit, run_preserves_outside P m t w hw]
      · simp [flipD, writeBit, Function.update, hwd, run_preserves_outside P m t w hw]

theorem pre_flip (a b u d : Wire) (hau : a ≠ u) (hbu : b ≠ u) (hdu : d ≠ u) (had : a ≠ d) (hbd : b ≠ d)
    (m : List Bool) (t : State) :
    run [.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] m (flipD d t) =
      flipD d (run [.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] m t) := by
  simp only [run, measureAndCorrect, flipD]
  apply State.extensionality
  · cases m.headD false <;> simp [correct, writeBit, Function.update, had, hbd, hdu, hdu.symm, hau, hbu]
  · funext w
    cases m.headD false <;>
    · simp only [correct, writeBit, Function.update, Bool.false_eq_true, ↓reduceIte]
      by_cases hwu : w = u
      · subst hwu; simp [hdu.symm, hau, hbu, had, hbd]
      · by_cases hwd : w = d
        · subst hwd; simp [hwu, had, hbd, hdu, Ne.symm hdu]
        · simp [hwu, hwd, had, hbd]

def oldX (a b u d f g : Wire) (M1 M2 : Program) : Program :=
  [.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] ++ (M1 ++ (.X d :: (M2 ++ [.measureX d [] [.CZ f g]])))

def newX (a b d f g : Wire) (M1 M2 : Program) : Program :=
  .X d :: .measureX d [] [.CZ f g, .CZ a b] :: (M1 ++ M2)

theorem mid_flip (d : Wire) (M1 M2 T : Program) (hd1 : d ∉ wires M1) (τ : List Bool) (t : State) :
    run ((M1 ++ M2) ++ T) τ (flipD d t) = run (M1 ++ (.X d :: (M2 ++ T))) τ t := by
  conv_lhs => rw [List.append_assoc, run_append, run_flip M1 d hd1]
  conv_rhs => rw [run_append]
  rfl

theorem readout_localX (a b u d f g : Wire) (M1 M2 : Program)
    (hau : a ≠ u) (hbu : b ≠ u) (hdu : d ≠ u) (had : a ≠ d) (hbd : b ≠ d)
    (hfd : f ≠ d) (hgd : g ≠ d)
    (hd1 : d ∉ wires M1) (hd2 : d ∉ wires M2)
    (hf : pullP (M1 ++ M2) (false,[f]) = some (false,[f])) (hg : pullP (M1 ++ M2) (false,[g]) = some (false,[g]))
    (s : State) (hu : s.basis u = false) (m : List Bool) :
    ∃ m', run (newX a b d f g M1 M2) m s = run (oldX a b u d f g M1 M2) m' s := by
  have hd : d ∉ wires (M1 ++ M2) := by rw [wires_append, Finset.mem_union]; tauto
  have hu' : (flipD d s).basis u = false := by simp [flipD, writeBit, Function.update, hdu.symm, hu]
  obtain ⟨m', hm⟩ := readout_local a b u d f g (M1 ++ M2) hau hbu hdu had hbd hfd hgd hd hf hg (flipD d s) hu' m
  refine ⟨m', ?_⟩
  have e1 : run (newX a b d f g M1 M2) m s = run (newW a b d f g (M1 ++ M2)) m (flipD d s) := rfl
  rw [e1, hm]
  conv_lhs => rw [oldW, run_append, pre_flip a b u d hau hbu hdu had hbd, mid_flip d M1 M2 _ hd1]
  conv_rhs => rw [oldX, run_append]


def mid1Of (Y : Program) (i p : Nat) : Program := (Y.drop (i + 3)).take (p - (i + 3))
def mid2Of (Y : Program) (p j : Nat) : Program := (Y.drop (p + 1)).take (j - (p + 1))

def readAtX (Y : Program) (i p j : Nat) (a b d f g : Wire) : Program :=
  Y.take i ++ (.X d :: .measureX d [] [.CZ f g, .CZ a b] :: (mid1Of Y i p ++ (mid2Of Y p j ++ Y.drop (j + 1))))

def siteOKX (Y : Program) (i p j : Nat) (a b u d f g : Wire) : Bool :=
  decide (Y[i]? = some (.CCX a b u)) && decide (Y[i+1]? = some (.CX u d)) &&
  decide (Y[i+2]? = some (.measureX u [] [.CZ a b])) && decide (Y[p]? = some (.X d)) &&
  decide (Y[j]? = some (.measureX d [] [.CZ f g])) &&
  decide (i + 3 ≤ p) && decide (p + 1 ≤ j) &&
  decide (a ≠ u ∧ b ≠ u ∧ d ≠ u ∧ a ≠ d ∧ b ≠ d ∧ f ≠ d ∧ g ≠ d ∧ a ≠ b ∧ f ≠ g) &&
  decide (d ∉ wires (mid1Of Y i p)) && decide (d ∉ wires (mid2Of Y p j)) &&
  decide (pullP (mid1Of Y i p ++ mid2Of Y p j) (false,[f]) = some (false,[f])) &&
  decide (pullP (mid1Of Y i p ++ mid2Of Y p j) (false,[g]) = some (false,[g])) &&
  constOK (Y.take i) u false

theorem split_siteX {Y : Program} {i p j : Nat} {x0 x1 x2 xp xj : Instr}
    (h0 : Y[i]? = some x0) (h1 : Y[i+1]? = some x1) (h2 : Y[i+2]? = some x2) (hp : Y[p]? = some xp)
    (hj : Y[j]? = some xj) (hip : i + 3 ≤ p) (hpj : p + 1 ≤ j) :
    Y = Y.take i ++ ([x0, x1, x2] ++ (mid1Of Y i p ++ ([xp] ++ (mid2Of Y p j ++ [xj])))) ++ Y.drop (j + 1) := by
  obtain ⟨l0, e0⟩ := List.getElem?_eq_some_iff.mp h0
  obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.mp h1
  obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.mp h2
  obtain ⟨lp, ep⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.mp hj
  have d0 : Y.drop i = x0 :: x1 :: x2 :: Y.drop (i + 3) := by
    rw [List.drop_eq_getElem_cons l0, List.drop_eq_getElem_cons l1, List.drop_eq_getElem_cons l2, e0, e1, e2]
  have dp : Y.drop p = xp :: Y.drop (p + 1) := by rw [List.drop_eq_getElem_cons lp, ep]
  have dj : Y.drop j = xj :: Y.drop (j + 1) := by rw [List.drop_eq_getElem_cons lj, ej]
  have dm1 : Y.drop (i + 3) = mid1Of Y i p ++ Y.drop p := by
    have := List.take_append_drop (p - (i + 3)) (Y.drop (i + 3))
    rw [List.drop_drop, show i + 3 + (p - (i + 3)) = p by omega] at this
    exact this.symm
  have dm2 : Y.drop (p + 1) = mid2Of Y p j ++ Y.drop j := by
    have := List.take_append_drop (j - (p + 1)) (Y.drop (p + 1))
    rw [List.drop_drop, show p + 1 + (j - (p + 1)) = j by omega] at this
    exact this.symm
  conv_lhs => rw [← List.take_append_drop i Y, d0, dm1, dp, dm2, dj]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

theorem wires_newX_sub (a b u d f g : Wire) : ∀ q ∈ wires [Instr.X d, Instr.measureX d [] [.CZ f g, .CZ a b]],
    q ∈ wires [Instr.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] ∨ q ∈ wires [Instr.measureX d [] [.CZ f g]] := by
  intro q hq
  simp only [wires, Instr.wires, correctionWires, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.notMem_empty, List.foldr] at hq ⊢
  tauto

theorem cutM_readoutX {Y : Program} {i p j : Nat} {a b u d f g : Wire}
    (h : siteOKX Y i p j a b u d f g = true) : CutM (readAtX Y i p j a b d f g) Y 1 := by
  simp only [siteOKX, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, hp⟩, hj⟩, hip⟩, hpj⟩, ⟨hau, hbu, hdu, had, hbd, hfd, hgd, hab, hfg⟩⟩, hd1⟩,
    hd2⟩, hf⟩, hg⟩, hc⟩ := h
  have eY := split_siteX h0 h1 h2 hp hj hip hpj
  have eN : readAtX Y i p j a b d f g =
      Y.take i ++ ([.X d, .measureX d [] [.CZ f g, .CZ a b]] ++ (mid1Of Y i p ++ mid2Of Y p j)) ++ Y.drop (j + 1) := by
    simp only [readAtX, List.cons_append, List.nil_append, List.append_assoc]
  rw [eN]
  suffices hs : CutM (Y.take i ++ ([.X d, .measureX d [] [.CZ f g, .CZ a b]] ++ (mid1Of Y i p ++ mid2Of Y p j)) ++
      Y.drop (j + 1))
      (Y.take i ++ ([.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] ++
      (mid1Of Y i p ++ ([.X d] ++ (mid2Of Y p j ++ [.measureX d [] [.CZ f g]])))) ++ Y.drop (j + 1)) 1 by
    rw [← eY] at hs; exact hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := sim_cond (Y.take i) ([.X d, .measureX d [] [.CZ f g, .CZ a b]] ++ (mid1Of Y i p ++ mid2Of Y p j))
      ([.CCX a b u, .CX u d, .measureX u [] [.CZ a b]] ++
        (mid1Of Y i p ++ (.X d :: (mid2Of Y p j ++ [.measureX d [] [.CZ f g]]))))
      (Y.drop (j + 1)) (fun t => t.basis u = false)
      (fun m s => constOK_sound _ _ _ hc m s)
      (fun t ht m => readout_localX a b u d f g (mid1Of Y i p) (mid2Of Y p j) hau hbu hdu had hbd hfd hgd
        hd1 hd2 hf hg t ht m)
    simpa only [List.append_assoc, List.singleton_append] using this
  · intro x hx
    by_cases hxn : x = .measureX d [] [.CZ f g, .CZ a b]
    · right; subst hxn
      simp only [instructionValid, correctionValid, List.mem_cons, List.mem_nil_iff, or_false,
        forall_eq_or_imp, forall_eq]
      exact ⟨fun _ h => h.elim, hfg, hab⟩
    · left
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
      tauto
  · have hM := wires_newX_sub a b u d f g
    intro q hq
    simp only [wires_append, Finset.mem_union] at hq ⊢
    rcases hq with (h | (h | (h | h))) | h
    · exact Or.inl (Or.inl h)
    · rcases hM q h with h' | h'
      · exact Or.inl (Or.inr (Or.inl h'))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h')))))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr h
  · simp only [toffoliCount_append, toffoliCount]; omega
  · simp only [measurementCount_append, measurementCount]; omega
  · simp only [gateSlots_append]
    simp only [gateSlots, instructionSlots, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil, List.map_append, List.sum_append]; omega


/-! ### Lists of X-sites -/

structure SiteX where
  k : Nat
  i : Nat
  p : Nat
  j : Nat
  a : Wire
  b : Wire
  u : Wire
  d : Wire
  f : Wire
  g : Wire
  deriving DecidableEq, Repr, Inhabited

def SiteX.ok (s : SiteX) (Y : Program) : Bool := siteOKX Y s.i s.p s.j s.a s.b s.u s.d s.f s.g
def SiteX.edit (s : SiteX) (Y : Program) : Program := readAtX Y s.i s.p s.j s.a s.b s.d s.f s.g

def editX1 (L : List Program) (s : SiteX) : List Program := L.set s.k (s.edit (L.getD s.k []))
def editAllX (L : List Program) (ss : List SiteX) : List Program := ss.foldl editX1 L

theorem editAllX_cut : ∀ (ss : List SiteX) (L : List Program),
    (ss.map SiteX.k).Nodup → (∀ s ∈ ss, s.k < L.length ∧ s.ok (L.getD s.k []) = true) →
    CutM (editAllX L ss).flatten L.flatten ss.length
  | [], L, _, _ => CutM.refl _
  | s :: ss, L, hn, hs => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    obtain ⟨hk, hok⟩ := hs s List.mem_cons_self
    have h1 : CutM (editX1 L s).flatten L.flatten 1 := cutM_set hk (cutM_readoutX hok)
    have hlen : (editX1 L s).length = L.length := List.length_set
    have h2 := editAllX_cut ss (editX1 L s) hn.2 (by
      intro t ht
      obtain ⟨tk, tok⟩ := hs t (List.mem_cons_of_mem _ ht)
      have hne : s.k ≠ t.k := fun e => hn.1 ⟨t, ht, e.symm⟩
      refine ⟨hlen ▸ tk, ?_⟩
      have : (editX1 L s).getD t.k [] = L.getD t.k [] := by
        simp only [editX1, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
      rw [this]; exact tok)
    exact (h2.trans h1).cast (by simp only [List.length_cons])

/-! ### The backward walk of `postG` -/

def LRh : List Program := ((Shadow20.MergeCut.interiorRC true).take 5).map Pl
def LR5 : List Program := ((Shadow20.MergeCut.interiorRC true).drop 5).map Pl

def postT (cx cy : Fp) : Program :=
  Go (Stair44Outer.phasePlace (renameProgram Stair44WalkMap.rest (Rolling1588.reverse true 16 29) ++
      renameProgram Stair44WalkMap.first (Rolling1588.reverse true 1 15))) ++
    (Go (Stair44PointMap.switchX (Stair44Outer.phasePlace (ParityXExitInverse23Kernel.x1N cx.val))) ++
      Go (Stair44PointMap.encodeY (EntryFuseOdd.exitYAllOdd layout cy)))

theorem postG_split (cx cy : Fp) : Go (HeldAnd.postG cx cy) = (UH ++ LRh.flatten) ++ (LR5.flatten ++ postT cx cy) := by
  have hm : Shadow20.MergeCut.reverse true = (Shadow20.MergeCut.interiorRC true).flatten := rfl
  have hs : Pl (Shadow20.MergeCut.interiorRC true).flatten = LRh.flatten ++ LR5.flatten := by
    rw [Pl_flatten, LRh, LR5, ← List.flatten_append, ← List.map_append, List.take_append_drop]
  unfold HeldAnd.postG
  rw [Go_app, Go_app, Go_app, bwd_split, Go_app, hm]
  rw [show Go (Stair44Outer.phasePlace (renameProgram Stair44WalkMap.rest (Shadow20.MergeCut.interiorRC true).flatten)) =
    Pl (Shadow20.MergeCut.interiorRC true).flatten from rfl, hs]
  simp only [UH, postT, List.append_assoc]

theorem lrh_len : (UH ++ LRh.flatten).length = 5886 := by
  have h1 : LRh.flatten.length = ((Shadow20.MergeCut.interiorRC true).take 5).flatten.length := by
    simp only [LRh, ← Pl_flatten, Pl, Go, Stair44Outer.phasePlace, Stair44Outer.kernelPlace, renameProgram,
      normalizeProgram, List.length_map]
  rw [List.length_append, uh_len, h1]
  decide +kernel

theorem cutAt_append {A B : Program} {i : Nat} (g : List Instr) (hi : i < A.length) :
    cutAt (A ++ B) i g = cutAt A i g ++ B := by
  unfold cutAt
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
  simp only [List.append_assoc]

theorem length_cutAt (A : Program) (i : Nat) (g : List Instr) (hi : i < A.length) :
    (cutAt A i g).length = A.length - 1 + g.length := by
  simp only [cutAt, List.length_append, List.length_take, List.length_drop]; omega

theorem pgEdits_append {A B : Program} (hA : 5698 < A.length) : pgEdits (A ++ B) = pgEdits A ++ B := by
  have l1 := length_cutAt A 5698 [] hA
  have l2 := length_cutAt (cutAt A 5698 []) 5587 [.CX 5433 5434] (by simp at l1; omega)
  have l3 := length_cutAt (cutAt (cutAt A 5698 []) 5587 [.CX 5433 5434]) 5586 [.CX 5432 5433]
    (by simp at l1 l2; omega)
  simp only [List.length_nil, List.length_singleton] at l1 l2 l3
  unfold pgEdits
  rw [cutAt_append _ hA, cutAt_append _ (by omega), cutAt_append _ (by omega), cutAt_append _ (by omega)]

/-! ### The backward walk before the square (`RB_h31` inside `midGA_W2A`) -/

def LRW : List Program := (Shadow20.MergeCut_h31.interiorRC450P_h31.drop 5).map Pl

theorem rb_eq : W2A_Cert.RB_h31 = LRW.flatten ++ OneCtl.RB := by
  rw [W2A_Cert.RB_h31, show OneCtl.GW W2A_Peephole.revTailOC_h31 = Pl W2A_Peephole.revTailOC_h31 from rfl,
    W2A_Peephole.revTailOC_h31, Pl_flatten]
  rfl

end ECDSAAdd.Entrant.StairPacket.Readout


-- ===== (was ReadoutS4.lean) =====
open ECDSAAdd

/-! Kernel checks of four isolated readout sites: the `edge45P_h31` head inside `XDf_P4`, and the `mrg`
pieces `mrgKD` (W1), `mrg LBHp_h31` and `mrg LFp_h31` (both in `midGA_W2A`). -/

namespace ECDSAAdd.Entrant.StairPacket.Readout
open ECDSAAdd Arithmetic Challenge Baselines MappedCompressed Secp256k1 BalancedField DirectSkywalk OB5
open StairConcreteAssembly Stair44Resources StairHostsSchedule Stair44Outer
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
open WindowParityCaller WindowFieldCosts W2A_Peephole W2A_Cert SignLoanCore SignLoanCore_h31
open ECDSAAdd.Entrant.StairPacket.OneCtl (mrg)
open ECDSAAdd.Entrant.StairPacket.HeldAnd (Gk Go Gt Gk_app fr_app ren_app)
open PortalCut
set_option maxRecDepth 100000

def kdR : Program := readAt (mrg (KDp_h31.take 2429) 81 RKD_h31) 115 141 5089 4941 5094 4896 4605
def lfR : Program := readAt (mrg LFp_h31 81 RLF_h31) 115 141 41 5408 42 5399 4605
def lbR : Program := readAt (mrg LBHp_h31 5912 RLB_h31) 3364 3429 63 5419 64 5445 4627

theorem okKD : siteOK (mrg (KDp_h31.take 2429) 81 RKD_h31) 115 141 5089 4941 4946 5094 4896 4605 = true := by
  decide +kernel
theorem okLF : siteOK (mrg LFp_h31 81 RLF_h31) 115 141 41 5408 5409 42 5399 4605 = true := by
  decide +kernel
theorem okLB : siteOK (mrg LBHp_h31 5912 RLB_h31) 3364 3429 63 5419 5420 64 5445 4627 = true := by
  decide +kernel

theorem cutKD : CutM kdR (mrg (KDp_h31.take 2429) 81 RKD_h31) 1 := cutM_readout okKD
theorem cutLF : CutM lfR (mrg LFp_h31 81 RLF_h31) 1 := cutM_readout okLF
theorem cutLB : CutM lbR (mrg LBHp_h31 5912 RLB_h31) 1 := cutM_readout okLB

/-! ### The `edge45P_h31` head inside `XDf_P4` -/

def xP (X : Program) : Program :=
  Gk (StairSchedule.fieldRename (renameProgram Prefix1590.borrow (renameProgram TailB2.phiSeg87' X)))

def xH : Program := Shadow20.MergeCut_h31.newF45_h31.headD []

def xA : Program :=
  Gk (StairSchedule.fieldRename (StairLoan.rebindMany StairSchedule.exclusiveRoles (hostPlan.firstPacket true)
      (JointOdd1588.placedFirstPacketOdd WindowCallerCosts.oddFirstHalf true))) ++
    (Gk (StairSchedule.fieldRename FourScratchWindow.clearProgram) ++
      (Gk (StairSchedule.fieldRename (renameProgram Prefix1590.borrow (WindowFieldCosts.group84Sign true ++
        checkpointPrimitives.unpack 87))) ++
       xP (portalCut ++ [TailB3.dropCtl 440 (Shadow20.MixedFredCut425.enter15EC Shadow20.MixedWindow425.e4),
         Shadow15End.routed15E Shadow20.MixedWindow425.e4 0 1, Shadow15End.routed15E Shadow20.MixedWindow425.e4 1 14].flatten)))

def xB : Program :=
  xP ((Shadow20.MergeCut_h31.newF45_h31.tail ++
    [ArchiveE5_h31.archiveLoadE5 true, Shadow10End_h31.routedE5 1 9]).flatten)

theorem xP_app (a b : Program) : xP (a ++ b) = xP a ++ xP b := by
  simp only [xP, ren_app, fr_app, Gk_app]

theorem xdf_split : Gk XDf_P4 = xA ++ (xP xH ++ xB) := by
  have hn : Shadow20.MergeCut_h31.newF45_h31 = xH :: Shadow20.MergeCut_h31.newF45_h31.tail := rfl
  have e1 : coreFHeadOC_P4 = portalCut ++ ([TailB3.dropCtl 440 (Shadow20.MixedFredCut425.enter15EC Shadow20.MixedWindow425.e4),
         Shadow15End.routed15E Shadow20.MixedWindow425.e4 0 1, Shadow15End.routed15E Shadow20.MixedWindow425.e4 1 14].flatten ++
      (xH ++ (Shadow20.MergeCut_h31.newF45_h31.tail ++
    [ArchiveE5_h31.archiveLoadE5 true, Shadow10End_h31.routedE5 1 9]).flatten)) := by
    rw [coreFHeadOC_P4, coreRest]
    conv_lhs => rw [hn]
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.cons_append, List.append_assoc, List.nil_append, List.append_nil]
  rw [XDf_P4, e1]
  simp only [xA, xB, ← xP_app]
  simp only [xP, ren_app, fr_app, Gk_app, List.append_assoc]

def xdR : Program := readAt (xP xH) 169 210 5139 4966 0 4896 4605

theorem okXD : siteOK (xP xH) 169 210 5139 4966 4971 0 4896 4605 = true := by decide +kernel

theorem cutXD : CutM xdR (xP xH) 1 := cutM_readout okXD

end ECDSAAdd.Entrant.StairPacket.Readout


-- ===== (was ReadoutS8.lean) =====
open ECDSAAdd

/-! Kernel checks of the X-readout sites in `mrgKM` (`mrg (KMHp_h31.drop 541) 2341 RKM_h31`) and in
`ktEdits`, both in `Z2`. -/

namespace ECDSAAdd.Entrant.StairPacket.Readout
open ECDSAAdd Arithmetic Challenge Baselines
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
open WindowParityCaller WindowFieldCosts W2A_Peephole W2A_Cert SignLoanCore SignLoanCore_h31
open ECDSAAdd.Entrant.StairPacket.OneCtl (mrg)
open PortalCut PortalCut.A2
set_option maxRecDepth 100000

def kmX : Program := readAtX (mrg (KMHp_h31.drop 541) 2341 RKM_h31) 180 190 199 5089 4941 5094 4896 4605
def ktX : Program := readAtX ktEdits 9499 9506 9512 5099 4926 5104 4896 4597

theorem okKMX : siteOKX (mrg (KMHp_h31.drop 541) 2341 RKM_h31) 180 190 199 5089 4941 4946 5094 4896 4605 = true := by
  decide +kernel
theorem okKTX : siteOKX ktEdits 9499 9506 9512 5099 4926 4931 5104 4896 4597 = true := by
  decide +kernel

theorem cutKMX : CutM kmX (mrg (KMHp_h31.drop 541) 2341 RKM_h31) 1 := cutM_readoutX okKMX
theorem cutKTX : CutM ktX ktEdits 1 := cutM_readoutX okKTX

end ECDSAAdd.Entrant.StairPacket.Readout


-- ===== (was ReadoutS1.lean) =====
open ECDSAAdd

/-! Kernel checks of the readout sites (part 1). -/

namespace ECDSAAdd.Entrant.StairPacket.Readout
open ECDSAAdd Challenge
set_option maxRecDepth 100000

theorem ok0 : Site.ok ⟨0, 219, 263, 4629, 5412, 5413, 4886, 5647, 4417⟩ (LP.getD 0 []) = true := by decide +kernel

theorem ok5 : Site.ok ⟨5, 169, 210, 241, 5413, 5414, 242, 5399, 4415⟩ (LP.getD 5 []) = true := by decide +kernel

theorem ok11 : Site.ok ⟨11, 169, 210, 233, 5413, 5414, 234, 5399, 4422⟩ (LP.getD 11 []) = true := by decide +kernel

theorem ok17 : Site.ok ⟨17, 169, 210, 226, 5413, 5414, 227, 5399, 4430⟩ (LP.getD 17 []) = true := by decide +kernel

theorem ok23 : Site.ok ⟨23, 169, 210, 218, 5413, 5414, 219, 5399, 4437⟩ (LP.getD 23 []) = true := by decide +kernel

theorem ok29 : Site.ok ⟨29, 169, 210, 211, 5413, 5414, 212, 5399, 4445⟩ (LP.getD 29 []) = true := by decide +kernel

theorem ok35 : Site.ok ⟨35, 169, 210, 203, 5413, 5414, 204, 5399, 4452⟩ (LP.getD 35 []) = true := by decide +kernel

theorem ok41 : Site.ok ⟨41, 169, 210, 196, 5413, 5414, 197, 5399, 4460⟩ (LP.getD 41 []) = true := by decide +kernel

theorem ok47 : Site.ok ⟨47, 169, 210, 188, 5413, 5414, 189, 5399, 4467⟩ (LP.getD 47 []) = true := by decide +kernel

theorem ok53 : Site.ok ⟨53, 219, 275, 183, 5418, 5419, 184, 5399, 4482⟩ (LP.getD 53 []) = true := by decide +kernel

theorem ok60 : Site.ok ⟨60, 219, 275, 173, 5418, 5419, 174, 5399, 4492⟩ (LP.getD 60 []) = true := by decide +kernel

theorem ok67 : Site.ok ⟨67, 219, 275, 163, 5418, 5419, 164, 5399, 4502⟩ (LP.getD 67 []) = true := by decide +kernel

end ECDSAAdd.Entrant.StairPacket.Readout

