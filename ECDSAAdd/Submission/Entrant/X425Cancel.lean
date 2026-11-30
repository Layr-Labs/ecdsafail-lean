import ECDSAAdd.Submission.Entrant.MainM0

/-! # Exit-425 orient cancel (`d = true`)

The `d = true` exit-425 orient swaps cancel against the portal tail and the `leave15EC e3` lower-8
swaps (45 T + 45 T per walk). This side module holds every lemma and `decide` of that cut, so its
kernel replay runs beside `MainM` instead of extending it. -/

section

namespace ECDSAAdd.Entrant.StairPacket.EndOrient425
open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.ParkEndpoint425
open ECDSAAdd.Entrant.StairPacket.ArchiveBoundary425
open ECDSAAdd.Entrant.StairV3Primitives
open ECDSAAdd.Challenge

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem regA_lit : regA = (List.range 88).map (441 + ·) := by
  have h : regA = rawA.map xRelabelB := List.map_congr_left (fun w _ => xRelabel_eqB w)
  rw [h]; decide +kernel

theorem regB_lit : regB = (List.range 88).map (786 + ·) := by
  have h : regB = rawB.map xRelabelB := List.map_congr_left (fun w _ => xRelabel_eqB w)
  rw [h]; decide +kernel

end ECDSAAdd.Entrant.StairPacket.EndOrient425

end

section

open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Arithmetic.MappedCompressed

section

namespace ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Challenge
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow15End ECDSAAdd.Entrant.StairPacket.Shadow15End.EnterJ15E
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow425
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

/-! ### Exit-425 orient cancel (`d = true`): generic same-control swap cancellation -/

set_option maxHeartbeats 1000000 in
/-- Two controlled swaps of the same pair under the same control cancel. -/
theorem cswap_cancel (c a b : Wire) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    Eqv (fE c [(a, b)] ++ fR c (a, b)) [] := by
  intro m s
  simp only [fE, fR, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, run, writeBit]
  congr 1
  funext q
  simp only [Function.update_apply, hca, hcb, hab, hca.symm, hcb.symm, hab.symm, if_true, if_false]
  by_cases ea : q = a
  · subst ea; simp [hab]; cases s.basis c <;> cases s.basis q <;> cases s.basis b <;> simp
  by_cases eb : q = b
  · subst eb; simp [ea, hab.symm]; cases s.basis c <;> cases s.basis q <;> cases s.basis a <;> simp
  simp [ea, eb]

set_option maxHeartbeats 1000000 in
theorem cswap_cancel' (c a b : Wire) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    Eqv (fR c (a, b) ++ fE c [(a, b)]) [] := by
  intro m s
  simp only [fE, fR, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, run, writeBit]
  congr 1
  funext q
  simp only [Function.update_apply, hca, hcb, hab, hca.symm, hcb.symm, hab.symm, if_true, if_false]
  by_cases ea : q = a
  · subst ea; simp [hab]; cases s.basis c <;> cases s.basis q <;> cases s.basis b <;> simp
  by_cases eb : q = b
  · subst eb; simp [ea, hab.symm]; cases s.basis c <;> cases s.basis q <;> cases s.basis a <;> simp
  simp [ea, eb]

set_option maxHeartbeats 1000000 in
/-- The parity copy `b ⊕ a → x` commutes with the swap of `a, b` (order `b` first). -/
theorem wswapX (c a b x : Wire) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) (hcx : c ≠ x) (hax : a ≠ x)
    (hbx : b ≠ x) : Eqv ([.CX b x, .CX a x] ++ fR c (a, b)) (fR c (a, b) ++ [.CX b x, .CX a x]) := by
  intro m s
  simp only [fR, List.cons_append, List.nil_append, run, writeBit]
  congr 1
  funext q
  simp only [Function.update_apply, hca, hcb, hab, hcx, hax, hbx, hca.symm, hcb.symm, hab.symm,
    hcx.symm, hax.symm, hbx.symm, if_true, if_false]
  by_cases ex : q = x
  · subst ex; simp [hax.symm, hbx.symm]; cases s.basis c <;> cases s.basis a <;> cases s.basis b <;> simp
  by_cases ea : q = a
  · subst ea; simp [ex, hab]
  by_cases eb : q = b
  · subst eb; simp [ex, ea]
  simp [ex, ea, eb]

theorem cancel_rev (c : Wire) (ps : List (Wire × Wire)) (h : Good [c] ps) :
    Eqv (fE c ps.reverse ++ ps.flatMap (fR c)) [] := by
  induction ps with
  | nil => exact Eqv.refl _
  | cons p ps ih =>
    obtain ⟨hca, hcb, hab, _, _, _⟩ := good1 h
    have rest := ih (good_tail h)
    have cs := cswap_cancel c p.1 p.2 hca hcb hab
    have hp : (p.1, p.2) = p := rfl
    rw [hp] at cs
    have e1 : fE c (p :: ps).reverse ++ (p :: ps).flatMap (fR c) =
        fE c ps.reverse ++ ((fE c [p] ++ fR c p) ++ ps.flatMap (fR c)) := by simp [fE]
    rw [e1]
    have s1 : Eqv (fE c ps.reverse ++ ((fE c [p] ++ fR c p) ++ ps.flatMap (fR c)))
        (fE c ps.reverse ++ ([] ++ ps.flatMap (fR c))) :=
      Eqv.appR (Eqv.appL cs (gate_app.mpr ⟨gate_ce _ _, gate_cs _ _⟩) (by intro k hk; simp at hk))
    simpa using s1.trans rest

theorem cancel_fwd (c : Wire) (ps : List (Wire × Wire)) (h : Good [c] ps) :
    Eqv (ps.flatMap (fR c) ++ fE c ps.reverse) [] := by
  induction ps with
  | nil => exact Eqv.refl _
  | cons p ps ih =>
    obtain ⟨hca, hcb, hab, _, _, _⟩ := good1 h
    have rest := ih (good_tail h)
    have cs := cswap_cancel' c p.1 p.2 hca hcb hab
    have hp : (p.1, p.2) = p := rfl
    rw [hp] at cs
    have e1 : (p :: ps).flatMap (fR c) ++ fE c (p :: ps).reverse =
        fR c p ++ ((ps.flatMap (fR c) ++ fE c ps.reverse) ++ fE c [p]) := by simp [fE]
    rw [e1]
    have s1 : Eqv (fR c p ++ ((ps.flatMap (fR c) ++ fE c ps.reverse) ++ fE c [p]))
        (fR c p ++ ([] ++ fE c [p])) :=
      Eqv.appR (Eqv.appL rest (gate_app.mpr ⟨gate_csl _ _, gate_ce _ _⟩) (by intro k hk; simp at hk))
    simpa using s1.trans cs


/-! ### Exit-425 orient cancel (`d = true`, 45 T + 45 T per walk)

For `d = true` the exit runs `portalInvC 425`, whose tail swaps the pairs `topP :: sharedF.reverse`
under control 440, and then `EndOrient425.physP = flipSwap 440 regA regB`, which swaps the pairs
`(441 + i, 786 + i)` (`i = 1..87`) under the same control 440. Pairs `51..87` are the portal tail pairs
and pairs `43..50` are the `ps8` pairs of `leave15EC e3`; each meets its twin with only commuting or
wire-disjoint code in between, so the two swaps cancel outright. The orient keeps its low bit and pairs
`1..42` (`orientO`). The reverse walk is the mirror image (`Wr`, `portalC 425`, `unleave15EC e3`). -/

/-- Mask form of `allNI`: all gates, and neither side's targets touch the other side's wires. -/
def niMask (p q : Program) : Bool :=
  p.all isGate && q.all isGate &&
  (p.map tgt).all (fun w => !(StairLoan.maskOf (MixedFredCut425.wl q)).testBit w) &&
  (q.map tgt).all (fun w => !(StairLoan.maskOf (MixedFredCut425.wl p)).testBit w)

theorem iwl_sub_wl {j : Instr} {q : Program} (h : j ∈ q) :
    ∀ w ∈ MixedFredCut425.iwl j, w ∈ MixedFredCut425.wl q := by
  induction q with
  | nil => simp at h
  | cons k q ih =>
    intro w hw
    simp only [MixedFredCut425.wl, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl hw
    · exact Or.inr (ih h w hw)

theorem niMask_sound (p q : Program) (h : niMask p q = true) : ∀ i ∈ p, ∀ j ∈ q, NonInt i j := by
  simp only [niMask, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨gp, gq⟩, h1⟩, h2⟩ := h
  intro i hi j hj
  have gi := gp i hi
  have gj := gq j hj
  refine ⟨gi, gj, ?_, ?_⟩
  · intro hm
    have a := h1 (tgt i) (List.mem_map.mpr ⟨i, hi, rfl⟩)
    rw [StairLoan.testBit_maskOf] at a
    have b : tgt i ∈ MixedFredCut425.wl q := iwl_sub_wl hj _ ((mem_iwl_gate j gj _).mp hm)
    simp [b] at a
  · intro hm
    have a := h2 (tgt j) (List.mem_map.mpr ⟨j, hj, rfl⟩)
    rw [StairLoan.testBit_maskOf] at a
    have b : tgt j ∈ MixedFredCut425.wl p := iwl_sub_wl hi _ ((mem_iwl_gate i gi _).mp hm)
    simp [b] at a

def orientO : Program :=
  FlipSwap.flipSwap 440 ((List.range 43).map (441 + ·)) ((List.range 43).map (786 + ·))
def restO : List (Wire × Wire) := ps8 ++ (sharedF ++ [topP])
def oH : Program := orientO.take 43
def oM1 : Program := (orientO.drop 43).take 43
def oM2 : Program := orientO.drop 86
def ox : Program := restO.map fun p => Instr.CX p.2 p.1
def oy : Program := restO.map fun p => Instr.CCX 440 p.1 p.2
def F8 : Program := ps8.flatMap (fR 440)
def FS : Program := sharedF.flatMap (fR 440)
def FT : Program := fR 440 topP
def FG : Program := F8 ++ (FS ++ FT)

theorem orient_flip : EndOrient425.physP =
    FlipSwap.flipSwap 440 ((List.range 88).map (441 + ·)) ((List.range 88).map (786 + ·)) := by
  rw [EndOrient425.physP_eq_flipSwap, EndOrient425.regA_lit, EndOrient425.regB_lit]

theorem orient_facts :
    FlipSwap.flipSwap 440 ((List.range 88).map (441 + ·)) ((List.range 88).map (786 + ·)) =
      oH ++ (ox ++ (oM1 ++ (oy ++ (oM2 ++ ox)))) ∧
    niMask ox oM1 = true ∧ niMask (ox ++ oy) oM2 = true ∧ orientO.all isGate = true ∧
    niMask orientO FG = true ∧ niMask Wx (F8 ++ FS) = true ∧
    niMask (fE 440 (topP :: sharedF.reverse)) F8 = true ∧
    niMask (orientO ++ (F8 ++ FS)) Wr = true ∧ niMask FT (fE 440 sharedF) = true := by
  decide +kernel

theorem goodO : Good [440] restO ∧ Good [440] ps8 := by unfold Good; decide +kernel

theorem orient_gate : GateOnly orientO := fun i hi => List.all_eq_true.mp orient_facts.2.2.2.1 i hi

theorem fE_app (c : Wire) (a b : List (Wire × Wire)) : fE c (a ++ b) = fE c a ++ fE c b := by
  simp [fE]

theorem physO : Eqv EndOrient425.physP (orientO ++ FG) := by
  obtain ⟨hP, n1, n2, _, _, _, _, _, _⟩ := orient_facts
  have gX : GateOnly ox := gate_map _ _ (fun _ => rfl)
  have gY : GateOnly oy := gate_map _ _ (fun _ => rfl)
  have gO : GateOnly orientO := orient_gate
  have gM1 : GateOnly oM1 := fun i hi => gO i (List.mem_of_mem_drop (List.mem_of_mem_take hi))
  have gM2 : GateOnly oM2 := fun i hi => gO i (List.mem_of_mem_drop hi)
  have c1 := commP ox oM1 gX gM1 (niMask_sound _ _ n1)
  have c2 := commP (ox ++ oy) oM2 (gate_app.mpr ⟨gX, gY⟩) gM2 (niMask_sound _ _ n2)
  have hT : passT 440 restO = ox ++ oy ++ ox := rfl
  have hs := passT_seq 440 restO goodO.1
  have hF : restO.flatMap (fR 440) = FG := by
    simp only [restO, FG, F8, FS, FT, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
  have hO : orientO = oH ++ (oM1 ++ oM2) := by
    unfold oH oM1 oM2
    rw [show (86 : Nat) = 43 + 43 from rfl, ← List.drop_drop, List.take_append_drop,
      List.take_append_drop]
  rw [orient_flip, hP]
  have s1 : Eqv (oH ++ (ox ++ (oM1 ++ (oy ++ (oM2 ++ ox)))))
      (oH ++ (oM1 ++ ((ox ++ oy) ++ (oM2 ++ ox)))) := by
    have e : ox ++ (oM1 ++ (oy ++ (oM2 ++ ox))) = (ox ++ oM1) ++ (oy ++ (oM2 ++ ox)) := by
      simp only [List.append_assoc]
    have e' : oM1 ++ ((ox ++ oy) ++ (oM2 ++ ox)) = (oM1 ++ ox) ++ (oy ++ (oM2 ++ ox)) := by
      simp only [List.append_assoc]
    rw [e, e']
    exact Eqv.appR (Eqv.appL c1 (gate_app.mpr ⟨gX, gM1⟩) (gate_app.mpr ⟨gM1, gX⟩))
  have s2 : Eqv (oH ++ (oM1 ++ ((ox ++ oy) ++ (oM2 ++ ox))))
      (oH ++ (oM1 ++ (oM2 ++ passT 440 restO))) := by
    have e : (ox ++ oy) ++ (oM2 ++ ox) = ((ox ++ oy) ++ oM2) ++ ox := by
      simp only [List.append_assoc]
    have e' : oM2 ++ passT 440 restO = (oM2 ++ (ox ++ oy)) ++ ox := by
      rw [hT]; simp only [List.append_assoc]
    rw [e, e']
    exact Eqv.appR (Eqv.appR (Eqv.appL c2 (gate_app.mpr ⟨gate_app.mpr ⟨gX, gY⟩, gM2⟩)
      (gate_app.mpr ⟨gM2, gate_app.mpr ⟨gX, gY⟩⟩)))
  have s3 : Eqv (oH ++ (oM1 ++ (oM2 ++ passT 440 restO))) (orientO ++ FG) := by
    have e : oH ++ (oM1 ++ (oM2 ++ passT 440 restO)) = orientO ++ passT 440 restO := by
      rw [hO]; simp only [List.append_assoc]
    rw [e, ← hF]
    exact Eqv.appR hs
  exact s1.trans (s2.trans s3)

theorem physO_mc : measurementCount EndOrient425.physP = measurementCount (orientO ++ FG) := by
  rw [EndOrient425.counts.2.1]
  exact (gate_mc (P := orientO ++ FG) (gate_app.mpr ⟨orient_gate, gate_app.mpr ⟨gate_csl _ _,
    gate_app.mpr ⟨gate_csl _ _, gate_cs _ _⟩⟩⟩)).symm

theorem gFG : GateOnly FG := gate_app.mpr ⟨gate_csl _ _, gate_app.mpr ⟨gate_csl _ _, gate_cs _ _⟩⟩

/-- `Wx` (the parity copy of the top pair) commutes with all 45 cancelled swaps. -/
theorem wxFG : Eqv (Wx ++ FG) (FG ++ Wx) := by
  have n := orient_facts.2.2.2.2.2.1
  have gW : GateOnly Wx := by intro k hk; simp [Wx] at hk; rcases hk with rfl | rfl <;> rfl
  have g8S : GateOnly (F8 ++ FS) := gate_app.mpr ⟨gate_csl _ _, gate_csl _ _⟩
  have c1 := commP Wx (F8 ++ FS) gW g8S (niMask_sound _ _ n)
  have c2 : Eqv (Wx ++ FT) (FT ++ Wx) :=
    wswapX 440 528 873 1615 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e1 : Wx ++ FG = (Wx ++ (F8 ++ FS)) ++ FT := by simp only [FG, List.append_assoc]
  have e2 : FG ++ Wx = (F8 ++ FS) ++ (FT ++ Wx) := by simp only [FG, List.append_assoc]
  rw [e1, e2]
  refine (Eqv.appL c1 (gate_app.mpr ⟨gW, g8S⟩) (gate_app.mpr ⟨g8S, gW⟩)).trans ?_
  have e3 : ((F8 ++ FS) ++ Wx) ++ FT = (F8 ++ FS) ++ (Wx ++ FT) := by simp only [List.append_assoc]
  rw [e3]
  exact Eqv.appR c2

def midZ : Program := leaveB ++ (ParkEndpoint425.parkP425 ++ portalInvM)
def tailT : Program := Wx ++ orientO

theorem exitT_facts :
    True ∧
    toffoliCount tailT = 42 ∧ measurementCount tailT = 0 ∧ toffoliCount tlF = 37 ∧ measurementCount tlF = 0 ∧
    gateSlots tailT ≤ gateSlots tlF + 264 ∧
    (MixedFredCut425.wl tailT).all (fun q =>
      (StairLoan.maskOf (MixedFredCut425.wl (tlF ++
        FlipSwap.flipSwap 440 ((List.range 88).map (441 + ·)) ((List.range 88).map (786 + ·))))).testBit q) = true ∧
    tailT.all physicalGateCheck = true := by
  decide +kernel

theorem portalInv_split : MixedFredCut425.portalInvC 425 = portalInvM ++ tlF := by
  rw [← pf1]; exact (List.take_append_drop _ _).symm

theorem exitT_eqv (R : Program) :
    Eqv (leaveX ++ (ParkEndpoint425.parkP425 ++ (portalInvM ++ (tailT ++ R))))
      (MixedFredCut425.leave15EC e3 ++ (ParkEndpoint425.parkP425 ++
        (MixedFredCut425.portalInvC 425 ++ (EndOrient425.physP ++ R)))) := by
  have g8 : GateOnly F8 := gate_csl _ _
  have gS : GateOnly FS := gate_csl _ _
  have gT : GateOnly FT := gate_cs _ _
  have gO : GateOnly orientO := orient_gate
  have gL : GateOnly (fE 440 ps8) := gate_ce _ _
  have gL' : GateOnly (fE 440 ps8.reverse) := gate_ce _ _
  have gT1 : GateOnly (fE 440 [topP]) := gate_ce _ _
  have gT2 : GateOnly (fE 440 sharedF.reverse) := gate_ce _ _
  have gE : GateOnly ([] : Program) := by intro k hk; simp at hk
  have hTS : fE 440 (topP :: sharedF.reverse) = fE 440 [topP] ++ fE 440 sharedF.reverse :=
    fE_cons 440 topP sharedF.reverse
  have hR : MixedFredCut425.leave15EC e3 ++ (ParkEndpoint425.parkP425 ++
        (MixedFredCut425.portalInvC 425 ++ (EndOrient425.physP ++ R))) =
      leaveA ++ (fE 440 ps8 ++ (midZ ++ (fE 440 [topP] ++ (fE 440 sharedF.reverse ++
        (Wx ++ (EndOrient425.physP ++ R)))))) := by
    rw [leave_split, portalInv_split]; unfold tlF; rw [hTS]; simp only [midZ, List.append_assoc]
  have hL : leaveX ++ (ParkEndpoint425.parkP425 ++ (portalInvM ++ (tailT ++ R))) =
      leaveA ++ (midZ ++ (Wx ++ (orientO ++ R))) := by
    simp only [leaveX, midZ, tailT, List.append_assoc]
  rw [hR, hL]
  apply Eqv.symm
  -- 1. the orient splits into the kept part and the 45 cancelled swaps
  have s1 : Eqv (Wx ++ (EndOrient425.physP ++ R)) (FG ++ (Wx ++ (orientO ++ R))) := by
    have a := Eqv.appR (P := Wx) (Eqv.appLm (Q := R) physO physO_mc)
    refine a.trans ?_
    have c := commP orientO FG gO gFG (niMask_sound _ _ orient_facts.2.2.2.2.1)
    have b : Eqv (Wx ++ ((orientO ++ FG) ++ R)) (Wx ++ ((FG ++ orientO) ++ R)) :=
      Eqv.appR (Eqv.appL c (gate_app.mpr ⟨gO, gFG⟩) (gate_app.mpr ⟨gFG, gO⟩))
    refine b.trans ?_
    have gW : GateOnly Wx := by intro k hk; simp [Wx] at hk; rcases hk with rfl | rfl <;> rfl
    have e1 : Wx ++ ((FG ++ orientO) ++ R) = (Wx ++ FG) ++ (orientO ++ R) := by
      simp only [List.append_assoc]
    have e2 : FG ++ (Wx ++ (orientO ++ R)) = (FG ++ Wx) ++ (orientO ++ R) := by
      simp only [List.append_assoc]
    rw [e1, e2]
    exact Eqv.appL wxFG (gate_app.mpr ⟨gW, gFG⟩) (gate_app.mpr ⟨gFG, gW⟩)
  refine (Eqv.appR (Eqv.appR (Eqv.appR (Eqv.appR (Eqv.appR s1))))).trans ?_
  -- 2. the lower-8 swaps travel left to `leave15EC e3`'s twins
  set Q := Wx ++ (orientO ++ R)
  have s2 : Eqv (fE 440 [topP] ++ (fE 440 sharedF.reverse ++ (FG ++ Q)))
      (F8 ++ (fE 440 [topP] ++ (fE 440 sharedF.reverse ++ (FS ++ (FT ++ Q))))) := by
    have c := commP (fE 440 (topP :: sharedF.reverse)) F8 (gate_ce _ _) g8
      (niMask_sound _ _ orient_facts.2.2.2.2.2.2.1)
    rw [hTS] at c
    have e1 : fE 440 [topP] ++ (fE 440 sharedF.reverse ++ (FG ++ Q)) =
        ((fE 440 [topP] ++ fE 440 sharedF.reverse) ++ F8) ++ (FS ++ (FT ++ Q)) := by
      simp only [FG, List.append_assoc]
    have e2 : F8 ++ (fE 440 [topP] ++ (fE 440 sharedF.reverse ++ (FS ++ (FT ++ Q)))) =
        (F8 ++ (fE 440 [topP] ++ fE 440 sharedF.reverse)) ++ (FS ++ (FT ++ Q)) := by
      simp only [List.append_assoc]
    rw [e1, e2]
    exact Eqv.appL c (gate_app.mpr ⟨gate_app.mpr ⟨gT1, gT2⟩, g8⟩) (gate_app.mpr ⟨g8, gate_app.mpr ⟨gT1, gT2⟩⟩)
  refine (Eqv.appR (Eqv.appR (Eqv.appR s2))).trans ?_
  set W := fE 440 [topP] ++ (fE 440 sharedF.reverse ++ (FS ++ (FT ++ Q)))
  have hd : Disjoint (wires F8) (wires midZ) := by
    have h1 : wires F8 ⊆ wires (fE 440 ps8) := sub_mask _ _ (by decide +kernel)
    have h2 : wires midZ ⊆ wires midY := by
      intro q hq; simp only [midY, midZ, wires_append, Finset.mem_union] at hq ⊢; tauto
    exact (Disjoint.mono_left h1 midY_disj).mono_right h2
  have s3 : Eqv (midZ ++ (F8 ++ W)) (F8 ++ (midZ ++ W)) := by
    have c := (eqv_comm_disj F8 midZ (gate_mc g8) hd).symm
    have hm : measurementCount (midZ ++ F8) = measurementCount (F8 ++ midZ) := by
      simp [measurementCount_append, Nat.add_comm]
    have a := Eqv.appLm (Q := W) c hm
    simpa only [List.append_assoc] using a
  refine (Eqv.appR (Eqv.appR s3)).trans ?_
  -- 3. cancel: lower 8, then the 36 shared pairs, then the top pair
  have s4 : Eqv (fE 440 ps8 ++ (F8 ++ (midZ ++ W))) (midZ ++ W) := by
    have r := fE_rev 440 ps8 goodO.2
    have k : Eqv (fE 440 ps8 ++ F8) [] :=
      (Eqv.appL r.symm gL gL').trans (cancel_rev 440 ps8 goodO.2)
    have a := Eqv.appL (Q := midZ ++ W) k (gate_app.mpr ⟨gL, g8⟩) gE
    simpa only [List.append_assoc, List.nil_append] using a
  refine (Eqv.appR s4).trans ?_
  have s5 : Eqv W Q := by
    have k1 := cancel_rev 440 sharedF goods.2.1
    have k2 : Eqv (fE 440 [topP] ++ FT) [] := cswap_cancel 440 528 873 (by decide) (by decide) (by decide)
    have a1 : Eqv (fE 440 sharedF.reverse ++ (FS ++ (FT ++ Q))) (FT ++ Q) := by
      have a := Eqv.appL (Q := FT ++ Q) k1 (gate_app.mpr ⟨gT2, gS⟩) gE
      simpa only [List.append_assoc, List.nil_append] using a
    have a2 : Eqv (fE 440 [topP] ++ (FT ++ Q)) Q := by
      have a := Eqv.appL (Q := Q) k2 (gate_app.mpr ⟨gT1, gT⟩) gE
      simpa only [List.append_assoc, List.nil_append] using a
    exact (Eqv.appR a1).trans a2
  exact Eqv.appR (Eqv.appR s5)

theorem exitT_rel (R : Program) :
    Rel 90 (leaveX ++ (ParkEndpoint425.parkP425 ++ (portalInvM ++ (tailT ++ R))))
      (MixedFredCut425.leave15EC e3 ++ (ParkEndpoint425.parkP425 ++
        (MixedFredCut425.portalInvC 425 ++ (EndOrient425.physP ++ R)))) where
  run_eq := exitT_eqv R
  mc_eq := by
    have hl : measurementCount (MixedFredCut425.leave15EC e3) = measurementCount leaveX := by
      rw [leave_split]; simp [leaveX, measurementCount_append, mc_L8]
    have h1 := exitT_facts.2.2.1
    have h2 := exitT_facts.2.2.2.2.1
    have h3 := EndOrient425.counts.2.1
    rw [portalInv_split]
    simp only [measurementCount_append]; omega
  tc_eq := by
    have hl : toffoliCount (MixedFredCut425.leave15EC e3) = toffoliCount leaveX + 8 := by
      rw [leave_split]; simp [leaveX, toffoliCount_append, tc_L8]; omega
    have h1 := exitT_facts.2.1
    have h2 := exitT_facts.2.2.2.1
    have h3 := EndOrient425.counts.1
    rw [portalInv_split]
    simp only [toffoliCount_append]; omega
  wires_sub := by
    have hlw : wires leaveX ⊆ wires (MixedFredCut425.leave15EC e3) := by
      rw [leave_split]; intro q hq; simp [leaveX, wires_append] at hq ⊢; tauto
    have htw : wires tailT ⊆ wires (tlF ++ EndOrient425.physP) := by
      rw [orient_flip]; exact sub_mask _ _ exitT_facts.2.2.2.2.2.2.1
    rw [portalInv_split]
    intro q hq; simp only [wires_append, Finset.mem_union] at hq htw ⊢
    rcases hq with h | h | h | h | h
    · exact Or.inl (hlw h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
    · rcases Finset.mem_union.mp (htw h) with h' | h'
      · exact Or.inr (Or.inr (Or.inl (Or.inr h')))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  slots_le := by
    have hlg : gateSlots leaveX + gateSlots (fE 440 ps8) = gateSlots (MixedFredCut425.leave15EC e3) := by
      rw [leave_split]; simp [leaveX, gateSlots_append]; omega
    have hts := exitT_facts.2.2.2.2.2.1
    have hps := EndOrient425.counts.2.2
    rw [portalInv_split]
    simp only [gateSlots_append]; omega
  phys h := by
    have hlp : GatePhysical (MixedFredCut425.leave15EC e3) → GatePhysical leaveX := by
      rw [leave_split]; intro hp; simp only [gatePhysical_append, leaveX] at hp ⊢; exact ⟨hp.1, hp.2.2⟩
    have htp : GatePhysical tailT := physicalGateCheck_correct _ exitT_facts.2.2.2.2.2.2.2
    rw [portalInv_split] at h
    simp only [gatePhysical_append] at h ⊢
    exact ⟨hlp h.1, h.2.1, h.2.2.1.1, htp, h.2.2.2.2⟩

/-! Reverse orient cancel (`d = true`): `EndOrient425.physP` + `portalC 425` head + `unleave15EC e3`, 45 + 45 T -/

def portD : Program := (MixedFredCut425.portalC 425).drop 113
def midRT : Program := portD ++ (ParkEndpoint425.parkInvP425 ++ unA)
def headT : Program := Wr ++ orientO

theorem rexitT_facts :
    True ∧
    toffoliCount headT = 42 ∧ measurementCount headT = 0 ∧ toffoliCount tlR = 37 ∧ measurementCount tlR = 0 ∧
    gateSlots headT ≤ 264 + gateSlots tlR ∧
    (MixedFredCut425.wl headT).all (fun q =>
      (StairLoan.maskOf (MixedFredCut425.wl
        (FlipSwap.flipSwap 440 ((List.range 88).map (441 + ·)) ((List.range 88).map (786 + ·)) ++ tlR))).testBit q) = true ∧
    headT.all physicalGateCheck = true := by
  decide +kernel

theorem portal_splitT : MixedFredCut425.portalC 425 = tlR ++ portD := by
  rw [← pr2]; exact (List.take_append_drop _ _).symm

theorem rexitT_eqv (R : Program) :
    Eqv (headT ++ (portD ++ (ParkEndpoint425.parkInvP425 ++ (unleaveX ++ R))))
      (EndOrient425.physP ++ (MixedFredCut425.portalC 425 ++
        (ParkEndpoint425.parkInvP425 ++ (MixedFredCut425.unleave15EC e3 ++ R)))) := by
  have g8 : GateOnly F8 := gate_csl _ _
  have gS : GateOnly FS := gate_csl _ _
  have gT : GateOnly FT := gate_cs _ _
  have gO : GateOnly orientO := orient_gate
  have gW : GateOnly Wr := by intro k hk; simp [Wr] at hk; rcases hk with rfl | rfl <;> rfl
  have gL' : GateOnly (fE 440 ps8.reverse) := gate_ce _ _
  have gT3 : GateOnly (fE 440 sharedF) := gate_ce _ _
  have gT4 : GateOnly (fE 440 [topP]) := gate_ce _ _
  have gE : GateOnly ([] : Program) := by intro k hk; simp at hk
  have hR : EndOrient425.physP ++ (MixedFredCut425.portalC 425 ++
        (ParkEndpoint425.parkInvP425 ++ (MixedFredCut425.unleave15EC e3 ++ R))) =
      EndOrient425.physP ++ (Wr ++ (fE 440 sharedF ++ (fE 440 [topP] ++
        (midRT ++ (fE 440 ps8.reverse ++ (unB ++ R)))))) := by
    rw [portal_splitT, unleave_split]; unfold tlR; rw [fE_app]
    simp only [midRT, List.append_assoc]
  have hL : headT ++ (portD ++ (ParkEndpoint425.parkInvP425 ++ (unleaveX ++ R))) =
      Wr ++ (orientO ++ (midRT ++ (unB ++ R))) := by
    simp only [headT, midRT, unleaveX, List.append_assoc]
  rw [hR, hL]
  apply Eqv.symm
  set X := fE 440 sharedF ++ (fE 440 [topP] ++ (midRT ++ (fE 440 ps8.reverse ++ (unB ++ R))))
  -- 1. split the orient, move `Wr` to the front
  have s1 : Eqv (EndOrient425.physP ++ (Wr ++ X)) (Wr ++ (orientO ++ (F8 ++ (FS ++ (FT ++ X))))) := by
    have a := Eqv.appLm (Q := Wr ++ X) physO physO_mc
    refine a.trans ?_
    have wt : Eqv (FT ++ Wr) (Wr ++ FT) :=
      wswap 440 528 873 1615 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have gK : GateOnly (orientO ++ (F8 ++ FS)) := gate_app.mpr ⟨gO, gate_app.mpr ⟨g8, gS⟩⟩
    have c := commP (orientO ++ (F8 ++ FS)) Wr gK gW (niMask_sound _ _ orient_facts.2.2.2.2.2.2.2.1)
    have e1 : (orientO ++ FG) ++ (Wr ++ X) = (orientO ++ (F8 ++ FS)) ++ ((FT ++ Wr) ++ X) := by
      simp only [FG, List.append_assoc]
    rw [e1]
    have b := Eqv.appR (P := orientO ++ (F8 ++ FS))
      (Eqv.appL (Q := X) wt (gate_app.mpr ⟨gT, gW⟩) (gate_app.mpr ⟨gW, gT⟩))
    refine b.trans ?_
    have e2 : (orientO ++ (F8 ++ FS)) ++ ((Wr ++ FT) ++ X) = ((orientO ++ (F8 ++ FS)) ++ Wr) ++ (FT ++ X) := by
      simp only [List.append_assoc]
    have e3 : Wr ++ (orientO ++ (F8 ++ (FS ++ (FT ++ X)))) = (Wr ++ (orientO ++ (F8 ++ FS))) ++ (FT ++ X) := by
      simp only [List.append_assoc]
    rw [e2, e3]
    exact Eqv.appL c (gate_app.mpr ⟨gK, gW⟩) (gate_app.mpr ⟨gW, gK⟩)
  refine s1.trans ?_
  -- 2. cancel the 36 shared pairs and the top pair against the portal head
  set Y := midRT ++ (fE 440 ps8.reverse ++ (unB ++ R))
  have s2 : Eqv (FS ++ (FT ++ (fE 440 sharedF ++ (fE 440 [topP] ++ Y)))) Y := by
    have c := commP FT (fE 440 sharedF) gT gT3 (niMask_sound _ _ orient_facts.2.2.2.2.2.2.2.2)
    have a1 : Eqv (FS ++ (FT ++ (fE 440 sharedF ++ (fE 440 [topP] ++ Y))))
        (FS ++ (fE 440 sharedF ++ (FT ++ (fE 440 [topP] ++ Y)))) := by
      have e1 : FT ++ (fE 440 sharedF ++ (fE 440 [topP] ++ Y)) =
          (FT ++ fE 440 sharedF) ++ (fE 440 [topP] ++ Y) := by simp only [List.append_assoc]
      have e2 : fE 440 sharedF ++ (FT ++ (fE 440 [topP] ++ Y)) =
          (fE 440 sharedF ++ FT) ++ (fE 440 [topP] ++ Y) := by simp only [List.append_assoc]
      rw [e1, e2]
      exact Eqv.appR (Eqv.appL c (gate_app.mpr ⟨gT, gT3⟩) (gate_app.mpr ⟨gT3, gT⟩))
    have k1 : Eqv (FS ++ fE 440 sharedF) [] :=
      (Eqv.appR (fE_rev 440 sharedF goods.2.1).symm).trans (cancel_fwd 440 sharedF goods.2.1)
    have a2 : Eqv (FS ++ (fE 440 sharedF ++ (FT ++ (fE 440 [topP] ++ Y)))) (FT ++ (fE 440 [topP] ++ Y)) := by
      have a := Eqv.appL (Q := FT ++ (fE 440 [topP] ++ Y)) k1 (gate_app.mpr ⟨gS, gT3⟩) gE
      simpa only [List.append_assoc, List.nil_append] using a
    have k2 : Eqv (FT ++ fE 440 [topP]) [] := cswap_cancel' 440 528 873 (by decide) (by decide) (by decide)
    have a3 : Eqv (FT ++ (fE 440 [topP] ++ Y)) Y := by
      have a := Eqv.appL (Q := Y) k2 (gate_app.mpr ⟨gT, gT4⟩) gE
      simpa only [List.append_assoc, List.nil_append] using a
    exact a1.trans (a2.trans a3)
  refine (Eqv.appR (Eqv.appR (Eqv.appR s2))).trans ?_
  -- 3. the lower-8 swaps travel right to `unleave15EC e3`'s twins
  have hd : Disjoint (wires F8) (wires midRT) := by
    have h1 : wires F8 ⊆ wires (fE 440 ps8.reverse) := sub_mask _ _ (by decide +kernel)
    have hp : portD = portB := by
      unfold portB portalCM portD
      rw [List.drop_left' (by decide +kernel)]
    have h2 : midRT = midR := by simp only [midRT, midR, hp]
    rw [h2]
    exact Disjoint.mono_left h1 (disj_mask _ _ rexit_facts.2.2.1)
  have s3 : Eqv (F8 ++ Y) (midRT ++ (unB ++ R)) := by
    have c := eqv_comm_disj F8 midRT (gate_mc g8) hd
    have hm : measurementCount (F8 ++ midRT) = measurementCount (midRT ++ F8) := by
      simp [measurementCount_append, Nat.add_comm]
    have a := Eqv.appLm (Q := fE 440 ps8.reverse ++ (unB ++ R)) c hm
    have k := cancel_fwd 440 ps8 goodO.2
    have b : Eqv (midRT ++ (F8 ++ (fE 440 ps8.reverse ++ (unB ++ R)))) (midRT ++ (unB ++ R)) := by
      have a' := Eqv.appL (Q := unB ++ R) k (gate_app.mpr ⟨g8, gL'⟩) gE
      exact Eqv.appR (by simpa only [List.append_assoc, List.nil_append] using a')
    have e1 : F8 ++ Y = (F8 ++ midRT) ++ (fE 440 ps8.reverse ++ (unB ++ R)) := by
      simp only [Y, List.append_assoc]
    rw [e1]
    refine a.trans ?_
    simpa only [List.append_assoc] using b
  exact Eqv.appR (Eqv.appR s3)

theorem rexitT_rel (R : Program) :
    Rel 90 (headT ++ (portD ++ (ParkEndpoint425.parkInvP425 ++ (unleaveX ++ R))))
      (EndOrient425.physP ++ (MixedFredCut425.portalC 425 ++
        (ParkEndpoint425.parkInvP425 ++ (MixedFredCut425.unleave15EC e3 ++ R)))) where
  run_eq := rexitT_eqv R
  mc_eq := by
    have gL : GateOnly (fE 440 ps8.reverse) := gate_ce _ _
    have h0 := gate_mc gL
    have h1 := rexitT_facts.2.2.1
    have h2 := rexitT_facts.2.2.2.2.1
    have h3 := EndOrient425.counts.2.1
    rw [portal_splitT, unleave_split]
    simp only [unleaveX, measurementCount_append]; omega
  tc_eq := by
    have h0 := rexit_small.2.2.2.2.2.1
    have h1 := rexitT_facts.2.1
    have h2 := rexitT_facts.2.2.2.1
    have h3 := EndOrient425.counts.1
    rw [portal_splitT, unleave_split]
    simp only [unleaveX, toffoliCount_append]; omega
  wires_sub := by
    have hhw : wires headT ⊆ wires (EndOrient425.physP ++ tlR) := by
      rw [orient_flip]; exact sub_mask _ _ rexitT_facts.2.2.2.2.2.2.1
    rw [portal_splitT, unleave_split]
    intro q hq
    simp only [unleaveX, wires_append, Finset.mem_union] at hq hhw ⊢
    rcases hq with h | h | h | (h | h) | h
    · rcases Finset.mem_union.mp (hhw h) with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl (Or.inl h'))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  slots_le := by
    have h1 := rexitT_facts.2.2.2.2.2.1
    have h2 := EndOrient425.counts.2.2
    rw [portal_splitT, unleave_split]
    simp only [unleaveX, gateSlots_append]; omega
  phys h := by
    have hp : GatePhysical headT := physicalGateCheck_correct _ rexitT_facts.2.2.2.2.2.2.2
    rw [portal_splitT, unleave_split] at h
    simp only [unleaveX, gatePhysical_append] at h ⊢
    exact ⟨hp, h.2.1.2, h.2.2.1, ⟨h.2.2.2.1.1, h.2.2.2.1.2.2⟩, h.2.2.2.2⟩

end ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut

end

end
