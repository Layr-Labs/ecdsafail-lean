
import ECDSAAdd.Submission.Entrant.FullLogic
import ECDSAAdd.Submission.Entrant.StairSideA
import ECDSAAdd.Submission.Entrant.Stair44Stock
import ECDSAAdd.Submission.Entrant.OddField
import ECDSAAdd.Submission.Entrant.MainP1
import ECDSAAdd.Submission.Entrant.Mixed20D
import ECDSAAdd.Submission.Entrant.MainM0
import ECDSAAdd.Submission.Entrant.MainA
import ECDSAAdd.Submission.Entrant.Wave3Initial
import ECDSAAdd.Submission.Entrant.MainW3
import ECDSAAdd.Submission.Entrant.MainT4

section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.W4_Q1518_SweepConstGeWire

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge W4_Q1518_Assembly
open W4_Q1518_Late450 W4_Q1518_Late450_Stack Rolling1588Lifetime
open W4_Q1518_ShadowCodec450 W4_Q1518_ShadowCodec450Bridge W4_Q1518_ShadowCodec450Core

/-! ## 1. General Wire-Update Commutation & Bit-Length Helpers -/

private def setWire (s : State) (w : Wire) (b : Bool) : State :=
  ⟨s.phase, writeBit s.basis w b⟩

private theorem run_setWire_comm (P : Program) (m : List Bool) (s : State) (w : Wire) (b : Bool)
    (hw : w ∉ wires P) :
    run P m (setWire s w b) = setWire (run P m s) w b := by
  have hAg : ∀ q ∈ wires P, (setWire s w b).basis q = s.basis q := fun q hq => by
    have hne : q ≠ w := fun e => hw (e ▸ hq)
    simp [setWire, writeBit, Function.update, hne]
  have hloc := Arithmetic.run_local_increment P (setWire s w b) s m hAg
  apply State.extensionality
  · have hph := hloc.1
    change ((run P m (setWire s w b)).phase ^^ s.phase) = ((run P m s).phase ^^ s.phase) at hph
    have hxor : ∀ x y z : Bool, (x ^^ z) = (y ^^ z) → x = y := by decide
    exact hxor _ _ _ hph
  · funext q
    by_cases hqw : q = w
    · subst hqw
      rw [run_preserves_outside P m (setWire s q b) q hw]
      simp [setWire, writeBit, Function.update]
    · have hR : (setWire (run P m s) w b).basis q = (run P m s).basis q := by
        simp [setWire, writeBit, Function.update, hqw]
      rw [hR]
      by_cases hqp : q ∈ wires P
      · exact hloc.2 q hqp
      · rw [run_preserves_outside P m (setWire s w b) q hqp, run_preserves_outside P m s q hqp]
        simp [setWire, writeBit, Function.update, hqw]

private theorem natBitLength_lt_iff (w k : Nat) (hk : 1 ≤ k) :
    StairCodec.natBitLength w < k ↔ w < 2 ^ (k - 1) := by
  by_cases hw : w = 0
  · subst hw
    have hpow : 0 < 2 ^ (k - 1) := Nat.pow_pos (by decide)
    simp [StairCodec.natBitLength, hpow]
    omega
  · have hdef : StairCodec.natBitLength w = Nat.log2 w + 1 := by
      unfold StairCodec.natBitLength
      simp [hw]
    rw [hdef]
    constructor
    · intro hlt
      exact (Nat.log2_lt hw).mp (by omega)
    · intro hlt
      have := (Nat.log2_lt hw).mpr hlt
      omega

private theorem mem_decSites_of_cases (L : StairCodec.Layout) (B : Nat) (q : Wire)
    (h : q ∈ StairCodec.reg L.S B ∨ q ∈ StairCodec.reg L.D B ∨
      q ∈ StairCodec.reg L.A (StairCodec.bitWidth B) ∨ q = L.z ∨ q = L.t ∨
      q ∈ (StairCodec.lowDecoder L B).sites ∨ q ∈ (StairCodec.highDecoder L B).sites) :
    q ∈ decSites L B := by
  simp only [decSites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rcases h with h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]

theorem run_eq_of_agree_support {P Q : Program} (hsub : wires P ⊆ wires Q)
    (m : List Bool) (s1 s2 : State)
    (hag : ∀ q ∈ wires Q, s1.basis q = s2.basis q)
    (hrun : run P m s2 = run Q m s2) :
    run P m s1 = run Q m s1 := by
  have h1 := Arithmetic.run_local_increment P s1 s2 m (fun q hq => hag q (hsub hq))
  have h2 := Arithmetic.run_local_increment Q s1 s2 m hag
  apply State.extensionality
  · have hp1 := h1.1; have hp2 := h2.1
    rw [hrun] at hp1
    have hxor : ∀ a b c : Bool, (a ^^ c) = (b ^^ c) → a = b := by decide
    exact hxor _ _ _ (hp1.trans hp2.symm)
  · funext q
    by_cases hq : q ∈ wires Q
    · by_cases hp : q ∈ wires P
      · rw [h1.2 q hp, h2.2 q hq, hrun]
      · rw [run_preserves_outside P m s1 q hp, h2.2 q hq, ← hrun, run_preserves_outside P m s2 q hp, hag q hq]
    · have hp : q ∉ wires P := fun h => hq (hsub h)
      rw [run_preserves_outside P m s1 q hp, run_preserves_outside Q m s1 q hq]

/-! ## 2. Fused `packDec` (`ZeroT_ConstGe` for `pack`) -/

def toggleUncond (z fU : Wire) : Program := [.CX z fU, .X fU]
def toggleCtrl (fF z fU : Wire) : Program := [.CCX fF z fU, .CX fF fU]

theorem toggleUncond_run (z fU : Wire) (hne : z ≠ fU) (s : State) (m : List Bool) :
    run (toggleUncond z fU) m s = setWire s fU (s.basis fU ^^ !s.basis z) := by
  unfold toggleUncond setWire
  apply State.extensionality
  · simp [run]
  · funext q
    by_cases hq : q = fU
    · subst hq
      simp only [run, writeBit, Function.update, hne, ↓reduceDIte, ↓reduceIte]
      cases s.basis q <;> cases s.basis z <;> rfl
    · simp [run, writeBit, Function.update, hq]

theorem toggleCtrl_run (fF z fU : Wire) (h1 : fF ≠ fU) (h2 : z ≠ fU) (s : State) (m : List Bool) :
    run (toggleCtrl fF z fU) m s = setWire s fU (s.basis fU ^^ (s.basis fF && !s.basis z)) := by
  unfold toggleCtrl setWire
  apply State.extensionality
  · simp [run]
  · funext q
    by_cases hq : q = fU
    · subst hq
      simp only [run, writeBit, Function.update, h1, h2, ↓reduceDIte, ↓reduceIte]
      cases s.basis q <;> cases s.basis fF <;> cases s.basis z <;> rfl
    · simp [run, writeBit, Function.update, hq]

def packDecHi (L : StairCodec.Layout) (B thresh : Nat) : Program :=
  let ld := StairCodec.lowDecoder L B
  let hd := StairCodec.highDecoder L B
  [.X L.z] ++ StairCodec.decoderInit ld (StairCodec.lowBits L B) ++
  StairCodec.decoderInit hd (StairCodec.highBits L B) ++
  StairCodec.packFirstStep L B ++
  (((List.range (B - 2)).reverse.take (B - 1 - thresh)).flatMap (StairCodec.packStep L B))

def packDecLo (L : StairCodec.Layout) (B thresh : Nat) : Program :=
  let ld := StairCodec.lowDecoder L B
  let hd := StairCodec.highDecoder L B
  (((List.range (B - 2)).reverse.drop (B - 1 - thresh)).flatMap (StairCodec.packStep L B)) ++
  [.measureX L.z [] [.CZ (StairCodec.outAt hd 0 L.z) (StairCodec.outAt ld 0 L.z)]] ++
  StairCodec.PackA.eraseDecoderA hd ++ StairCodec.PackA.eraseDecoderA ld

def packDecFused (L : StairCodec.Layout) (B thresh : Nat) (toggle : Program) : Program :=
  packDecHi L B thresh ++ toggle ++ packDecLo L B thresh

theorem packDec_eq_hi_lo (L : StairCodec.Layout) (B thresh : Nat) :
    packDec L B = packDecHi L B thresh ++ packDecLo L B thresh := by
  unfold packDec packDecHi packDecLo
  have hsplit : (List.range (B - 2)).reverse =
      (List.range (B - 2)).reverse.take (B - 1 - thresh) ++
      (List.range (B - 2)).reverse.drop (B - 1 - thresh) := (List.take_append_drop _ _).symm
  conv_lhs => rw [hsplit]
  simp only [List.flatMap_append, List.append_assoc]

theorem packDecFused_counts (L : StairCodec.Layout) (B thresh : Nat) (toggle : Program) :
    toffoliCount (packDecFused L B thresh toggle) = toffoliCount (packDec L B) + toffoliCount toggle ∧
    measurementCount (packDecFused L B thresh toggle) = measurementCount (packDec L B) + measurementCount toggle ∧
    Challenge.gateSlots (packDecFused L B thresh toggle) = Challenge.gateSlots (packDec L B) + Challenge.gateSlots toggle := by
  rw [packDec_eq_hi_lo L B thresh]
  unfold packDecFused
  simp only [toffoliCount_append, measurementCount_append, Challenge.gateSlots_append]
  omega

theorem packDecFused_physical (L : StairCodec.Layout) (B thresh : Nat) (toggle : Program)
    (hp : GatePhysical (packDec L B)) (ht : GatePhysical toggle) :
    GatePhysical (packDecFused L B thresh toggle) := by
  rw [packDec_eq_hi_lo L B thresh, gatePhysical_append] at hp
  unfold packDecFused
  rw [gatePhysical_append, gatePhysical_append]
  exact ⟨⟨hp.1, ht⟩, hp.2⟩

theorem packDecLo_wires_sub (L : StairCodec.Layout) (B thresh : Nat) :
    wires (packDecLo L B thresh) ⊆ wires (packDec L B) := by
  rw [packDec_eq_hi_lo L B thresh, wires_append]
  exact Finset.subset_union_right

theorem packDecFused_wires (L : StairCodec.Layout) (B thresh : Nat) (toggle : Program) :
    wires (packDecFused L B thresh toggle) = wires (packDec L B) ∪ wires toggle := by
  rw [packDec_eq_hi_lo L B thresh]
  unfold packDecFused
  simp only [wires_append]
  ext q; simp only [Finset.mem_union]; tauto

private theorem packStep_range_inv (L : StairCodec.Layout) (B u v : Nat) (sigma : Bool)
    (hd : StairCodec.CodecDomain B u v sigma) (hn : L.Nodup B) :
    ∀ (n r : Nat), n ≤ r → r ≤ B - 2 →
      ∀ (st : StairCodec.SweepState) (s : State) (m : List Bool),
        StairCodec.PackSweepInvariant B u v sigma r st →
        StairCodec.RealizesUnpackSweep L B st s.basis →
        let progSteps := (((List.range r).reverse.take n).flatMap (StairCodec.packStep L B))
        ∃ st',
          StairCodec.PackSweepInvariant B u v sigma (r - n) st' ∧
          StairCodec.RealizesUnpackSweep L B st' (run progSteps m s).basis
  | 0, r, _, _, st, s, m, hinv, hreal => by
      simpa using ⟨st, hinv, hreal⟩
  | n + 1, r, hnr, hrB, st, s, m, hinv, hreal => by
      have hrpos : 0 < r := by omega
      have htake : (List.range r).reverse.take (n + 1) = (r - 1) :: (List.range (r - 1)).reverse.take n := by
        cases r with
        | zero => omega
        | succ r' =>
          rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.take_succ_cons]
          rfl
      have hstep := StairCodec.PackA.packStep_correctA L B u v r sigma hd hn hrpos (by omega) st s
        (m.take (measurementCount (StairCodec.packStep L B (r - 1)))) hinv hreal
      have hih := packStep_range_inv L B u v sigma hd hn n (r - 1) (by omega) (by omega)
        (StairCodec.packSweepStep B r st) _ (m.drop (measurementCount (StairCodec.packStep L B (r - 1))))
        hstep.2.1 hstep.2.2
      obtain ⟨st', hinv', hreal'⟩ := hih
      refine ⟨st', by simpa [show r - 1 - n = r - (n + 1) by omega] using hinv', ?_⟩
      change StairCodec.RealizesUnpackSweep L B st' (run (((List.range r).reverse.take (n + 1)).flatMap (StairCodec.packStep L B)) m s).basis
      rw [htake, List.flatMap_cons, run_append]
      exact hreal'

private theorem regValue_testBit : ∀ (r : List Wire) (b : BasisState) (i : Nat),
    i < r.length → (regValue r b).testBit i = b (r.getD i 0)
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: as, b, 0, _ => by
      cases h : b a <;> simp [regValue, h, Nat.testBit_eq_decide_div_mod_eq, Nat.add_mod]
  | a :: as, b, i + 1, hi => by
      have ih := regValue_testBit as b i (by simp at hi; omega)
      change ((if b a then 1 else 0) + 2 * regValue as b).testBit (i + 1) = b (as.getD i 0)
      cases h : b a <;> simp [h, Nat.testBit_succ, Nat.add_div, ih]

/-- Exact value of `L.z` right after `packDecHi L B thresh` on any valid codec-mid state. -/
theorem packDecHi_z_eq (L : StairCodec.Layout) (B thresh u v : Nat) (sigma : Bool)
    (hd : StairCodec.CodecDomain B u v sigma) (hnd : (decSites L B).Nodup)
    (hth1 : 1 ≤ thresh) (hthB : thresh ≤ B - 1)
    (s : State) (m : List Bool)
    (hS : regValue (StairCodec.reg L.S B) s.basis = v - 1)
    (hDlo : regValue (StairCodec.reg L.D (B - 1)) s.basis = u - sigma.toNat)
    (hDsign : s.basis (L.D (B - 1)) = sigma)
    (hWork : StairCodec.cleanOn (decWorkSites L B) s.basis) :
    (run (packDecHi L B thresh) m s).basis L.z = !decide (thresh ≤ StairCodec.natBitLength (u - sigma.toNat)) := by
  have hB : 3 ≤ B := hd.1
  let Lv := virtLayout L B
  have hvn : Lv.Nodup B := virtLayout_nodup L B hnd
  have hS_nd : (StairCodec.reg L.S B).Nodup := StairCodec.S_nodup Lv B hvn
  have hD_nd : (StairCodec.reg L.D B).Nodup := StairCodec.D_nodup Lv B hvn
  let sWord := u + v
  let dWord := StairCodec.signedWord B u sigma
  let b0 : BasisState := fun q =>
    if q ∈ StairCodec.reg L.S B then sWord.testBit ((StairCodec.reg L.S B).idxOf q)
    else if q ∈ StairCodec.reg L.D B then dWord.testBit ((StairCodec.reg L.D B).idxOf q)
    else if q ∈ StairCodec.workSites Lv B then false
    else s.basis q
  let s0 : State := ⟨s.phase, b0⟩
  have hS0_bit : ∀ i < B, b0 (L.S i) = sWord.testBit i := by
    intro i hi
    have hmem : L.S i ∈ StairCodec.reg L.S B := StairCodec.reg_mem L.S B i hi
    have hidx : (StairCodec.reg L.S B).idxOf (L.S i) = i := by
      have hg : (StairCodec.reg L.S B)[i]'(by simp [StairCodec.reg, hi]) = L.S i := by simp [StairCodec.reg]
      rw [← hg, List.Nodup.idxOf_getElem hS_nd]
    simp [b0, hmem, hidx]
  have hD0_bit : ∀ i < B, b0 (L.D i) = dWord.testBit i := by
    intro i hi
    have hmem : L.D i ∈ StairCodec.reg L.D B := StairCodec.reg_mem L.D B i hi
    have hnotS : L.D i ∉ StairCodec.reg L.S B := fun hs =>
      StairCodec.sep_S_rest Lv B hvn hs (List.mem_append_left _ hmem) rfl
    have hidx : (StairCodec.reg L.D B).idxOf (L.D i) = i := by
      have hg : (StairCodec.reg L.D B)[i]'(by simp [StairCodec.reg, hi]) = L.D i := by simp [StairCodec.reg]
      rw [← hg, List.Nodup.idxOf_getElem hD_nd]
    simp [b0, hnotS, hmem, hidx]
  have hS0_val : regValue (StairCodec.reg Lv.S B) b0 = u + v := by
    apply StairCodec.regValue_eq_of_bits _ _ (u + v)
    · simp only [StairCodec.reg, List.length_map, List.length_range]
      have hw_lt := StairCodec.domain_w_lt_top B u v sigma hd
      have hv_lt := StairCodec.domain_v_lt_top B u v sigma hd
      have h2B : 2 ^ B = 2 ^ (B - 1) + 2 ^ (B - 1) := by
        have h1 : 2 ^ B = 2 ^ (B - 1) * 2 := by
          conv_lhs => rw [show B = (B - 1) + 1 by omega, Nat.pow_succ]
        omega
      cases sigma <;> simp only [Bool.toNat_false, Bool.toNat_true] at hw_lt <;> omega
    · intro i hi
      have hi' : i < B := by simpa [StairCodec.reg] using hi
      rw [List.getD_eq_getElem _ _ hi]; simp only [StairCodec.reg, List.getElem_map, List.getElem_range]
      exact hS0_bit i hi'
  have hD0_val : regValue (StairCodec.reg Lv.D B) b0 = StairCodec.signedWord B u sigma := by
    apply StairCodec.regValue_eq_of_bits _ _ dWord
    · simp only [StairCodec.reg, List.length_map, List.length_range]
      dsimp only [dWord]; unfold StairCodec.signedWord
      cases sigma <;> simp [Nat.mod_lt _ (Nat.two_pow_pos B)]
    · intro i hi
      have hi' : i < B := by simpa [StairCodec.reg] using hi
      rw [List.getD_eq_getElem _ _ hi]; simp only [StairCodec.reg, List.getElem_map, List.getElem_range]
      exact hD0_bit i hi'
  have hW0_clean : StairCodec.cleanOn (StairCodec.workSites Lv B) b0 := by
    intro q hq
    have hnotS : q ∉ StairCodec.reg L.S B := fun hs =>
      StairCodec.sep_S_rest Lv B hvn hs (List.mem_append_right _ hq) rfl
    have hnotD : q ∉ StairCodec.reg L.D B := fun hd' =>
      StairCodec.sep_D_work Lv B hvn hd' hq rfl
    simp [b0, hnotS, hnotD, hq]
  have hci : StairCodec.CodecInput Lv B u v sigma s0.basis := ⟨hS0_val, hD0_val, hW0_clean⟩
  let mA := List.replicate (measurementCount (StairCodec.PackA.packArithmeticA Lv B)) false
  have hAr := StairCodec.PackA.packArithmetic_correctA Lv B u v sigma hd hvn s0 mA hci
  obtain ⟨sA, hsA⟩ : ∃ z, run (StairCodec.PackA.packArithmeticA Lv B) mA s0 = z := ⟨_, rfl⟩
  rw [hsA] at hAr
  have hArS0 : sA.basis (L.S 0) = false := hAr.2.2.2.1
  have hArSi : ∀ i, 0 < i → i < B → sA.basis (L.S i) = (v - 1).testBit i := hAr.2.2.2.2.1
  have hArDlo : regValue (StairCodec.reg L.D (B - 1)) sA.basis = u - sigma.toNat := hAr.2.1
  have hArDsign : sA.basis (L.D (B - 1)) = sigma := hAr.2.2.1
  have hArW : StairCodec.cleanOn (decWorkSites L B) sA.basis := fun q hq => by
    apply hAr.2.2.2.2.2 q
    simp only [decWorkSites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hq
    simp only [StairCodec.workSites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc]
    rcases hq with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hAgree_dec : ∀ q ∈ decSites L B, sA.basis q = s.basis q := by
    intro q hq
    simp only [decSites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hq
    rcases hq with hSq | hDq | hAq | hzq | htq | hlq | hhq
    · simp only [StairCodec.reg, List.mem_map, List.mem_range] at hSq
      obtain ⟨i, hi, rfl⟩ := hSq
      have hts := regValue_testBit (StairCodec.reg L.S B) s.basis i (by simp [StairCodec.reg]; omega)
      rw [hS] at hts
      have hge : (StairCodec.reg L.S B).getD i 0 = L.S i := by
        rw [List.getD_eq_getElem _ _ (by simp [StairCodec.reg]; omega)]; simp [StairCodec.reg]
      rw [hge] at hts
      by_cases hi0 : i = 0
      · subst hi0
        have hv0 : (v - 1).testBit 0 = false := by
          rw [Nat.testBit_zero]; have h1 := hd.2.1; have h2 := hd.2.2.1
          simp [show (v - 1) % 2 = 0 by omega]
        rw [hArS0, ← hts, hv0]
      · rw [hArSi i (by omega) hi, ← hts]
    · simp only [StairCodec.reg, List.mem_map, List.mem_range] at hDq
      obtain ⟨i, hi, rfl⟩ := hDq
      by_cases hiTop : i = B - 1
      · subst hiTop; rw [hArDsign, hDsign]
      · have hilt : i < B - 1 := by omega
        have htA := regValue_testBit (StairCodec.reg L.D (B - 1)) sA.basis i (by simp [StairCodec.reg]; omega)
        have htS := regValue_testBit (StairCodec.reg L.D (B - 1)) s.basis i (by simp [StairCodec.reg]; omega)
        rw [hArDlo] at htA; rw [hDlo] at htS
        have hge : (StairCodec.reg L.D (B - 1)).getD i 0 = L.D i := by
          rw [List.getD_eq_getElem _ _ (by simp [StairCodec.reg]; omega)]; simp [StairCodec.reg]
        rw [← hge, ← htA, htS]
    · rw [hArW q (by simp [decWorkSites, hAq]), hWork q (by simp [decWorkSites, hAq])]
    · subst hzq; rw [hArW L.z (by simp [decWorkSites]), hWork L.z (by simp [decWorkSites])]
    · subst htq; rw [hArW L.t (by simp [decWorkSites]), hWork L.t (by simp [decWorkSites])]
    · rw [hArW q (by simp [decWorkSites, hlq]), hWork q (by simp [decWorkSites, hlq])]
    · rw [hArW q (by simp [decWorkSites, hhq]), hWork q (by simp [decWorkSites, hhq])]
  have hhi_sub : wires (packDecHi L B thresh) ⊆ (decSites L B).toFinset := by
    intro q hq
    have h1 : q ∈ wires (packDec L B) := by
      rw [packDec_eq_hi_lo L B thresh, wires_append]; exact Finset.mem_union_left _ hq
    exact packDec_wires_sub L B hB hnd h1
  have hz_in : L.z ∈ wires (packDecHi L B thresh) := by
    unfold packDecHi
    simp only [wires_append, Finset.mem_union]
    left; left; left; left; simp [wires, Instr.wires]
  have hEqZ : (run (packDecHi L B thresh) m s).basis L.z = (run (packDecHi Lv B thresh) m sA).basis Lv.z :=
    ((Arithmetic.run_local_increment (packDecHi L B thresh) sA s m
      (fun q hq => hAgree_dec q (List.mem_toFinset.mp (hhi_sub hq)))).2 L.z hz_in).symm
  rw [hEqZ]
  let pInitRest := [.X Lv.z] ++ StairCodec.decoderInit (StairCodec.lowDecoder Lv B) (StairCodec.lowBits Lv B) ++
    StairCodec.decoderInit (StairCodec.highDecoder Lv B) (StairCodec.highBits Lv B)
  have hpInit_mc : measurementCount pInitRest = 0 := by
    have hlo := (StairCodec.decoderInit_counts (StairCodec.lowDecoder Lv B) (StairCodec.lowBits Lv B)).2
    have hhi := (StairCodec.decoderInit_counts (StairCodec.highDecoder Lv B) (StairCodec.highBits Lv B)).2
    simp [pInitRest, measurementCount_append, measurementCount, hlo, hhi]
  have hInit := StairCodec.PackA.packInit_correctA Lv B u v sigma hd hvn s0 mA hci
  have hInit_eq : run (StairCodec.PackA.packInitA Lv B) mA s0 = run pInitRest [] sA := by
    have hsp : StairCodec.PackA.packInitA Lv B = StairCodec.PackA.packArithmeticA Lv B ++ pInitRest := by
      unfold StairCodec.PackA.packInitA pInitRest; simp only [List.append_assoc]
    rw [hsp, run_append, show mA.take (measurementCount (StairCodec.PackA.packArithmeticA Lv B)) = mA by
      simp [mA], hsA, show mA.drop (measurementCount (StairCodec.PackA.packArithmeticA Lv B)) = [] by simp [mA]]
  rw [hInit_eq] at hInit
  have hfs_eq : run (StairCodec.packFirstStep Lv B ++ (((List.range (B - 2)).reverse.take (B - 1 - thresh)).flatMap (StairCodec.packStep Lv B))) m (run pInitRest [] sA) =
      run (StairCodec.packStep Lv B (B - 2) ++ (((List.range (B - 2)).reverse.take (B - 1 - thresh)).flatMap (StairCodec.packStep Lv B))) m (run pInitRest [] sA) := by
    exact StairCodec.packFirstStep_run_suffix Lv B _ _ m (by
      have hreal := hInit.2.2
      rw [hreal.2.1]; exact (hInit.2.1.2.1.trans (by simp [StairCodec.domain_w_lt_top B u v sigma hd])))
  have hHi_split : packDecHi Lv B thresh =
      pInitRest ++ (StairCodec.packFirstStep Lv B ++ (((List.range (B - 2)).reverse.take (B - 1 - thresh)).flatMap (StairCodec.packStep Lv B))) := by
    unfold packDecHi pInitRest; simp only [List.append_assoc]
  rw [hHi_split, run_append, hpInit_mc, List.take_zero, List.drop_zero, hfs_eq, run_append]
  have hStep0 := StairCodec.PackA.packStep_correctA Lv B u v (B - 1) sigma hd hvn (by omega) (le_refl _)
    (StairCodec.initialSweepState B (u - sigma.toNat) v) (run pInitRest [] sA)
    (m.take (measurementCount (StairCodec.packStep Lv B (B - 2)))) hInit.2.1 hInit.2.2
  have hB1 : B - 1 - 1 = B - 2 := by omega
  rw [hB1] at hStep0
  obtain ⟨st', hinv', hreal'⟩ := packStep_range_inv Lv B u v sigma hd hvn (B - 1 - thresh) (B - 2)
    (by omega) (le_refl _) _ _ (m.drop (measurementCount (StairCodec.packStep Lv B (B - 2))))
    hStep0.2.1 hStep0.2.2
  rw [hreal'.2.1, hinv'.2.1]
  have hsub : B - 2 - (B - 1 - thresh) = thresh - 1 := by omega
  rw [hsub]
  have hiff := natBitLength_lt_iff (u - sigma.toNat) thresh hth1
  by_cases hc : thresh ≤ StairCodec.natBitLength (u - sigma.toNat)
  · have hlt : ¬ (u - sigma.toNat < 2 ^ (thresh - 1)) := fun h => by have := hiff.mpr h; omega
    simp [hc, hlt]
  · have hlt : u - sigma.toNat < 2 ^ (thresh - 1) := hiff.mp (by omega)
    simp [hc, hlt]

/-- Generic fused-pack equivalence (unconditional `constGeUncond`, for `410/425/450`). -/
theorem packDecFused_eq_uncond (L : StairCodec.Layout) (B thresh u v : Nat) (sigma : Bool) (fU : Wire)
    (hd : StairCodec.CodecDomain B u v sigma) (hnd : (decSites L B).Nodup)
    (hth1 : 1 ≤ thresh) (hthB : thresh ≤ B - 1)
    (hfU : fU ∉ decSites L B)
    (s : State) (m : List Bool)
    (hS : regValue (StairCodec.reg L.S B) s.basis = v - 1)
    (hDlo : regValue (StairCodec.reg L.D (B - 1)) s.basis = u - sigma.toNat)
    (hDsign : s.basis (L.D (B - 1)) = sigma)
    (hWork : StairCodec.cleanOn (decWorkSites L B) s.basis) :
    run (packDecFused L B thresh (toggleUncond L.z fU)) m s =
      setWire (run (packDec L B) m s) fU
        (s.basis fU ^^ decide (thresh ≤ StairCodec.natBitLength (u - sigma.toNat))) := by
  have hB : 3 ≤ B := hd.1
  have hfU_not_pack : fU ∉ wires (packDec L B) := fun hw =>
    hfU (List.mem_toFinset.mp (packDec_wires_sub L B hB hnd hw))
  have hfU_not_hi : fU ∉ wires (packDecHi L B thresh) := fun hw =>
    hfU_not_pack (by rw [packDec_eq_hi_lo L B thresh, wires_append]; exact Finset.mem_union_left _ hw)
  have hfU_not_lo : fU ∉ wires (packDecLo L B thresh) := fun hw =>
    hfU_not_pack (packDecLo_wires_sub L B thresh hw)
  have hz_ne : L.z ≠ fU := fun e => hfU (e ▸ by simp [decSites])
  have ht_mc : measurementCount (toggleUncond L.z fU) = 0 := rfl
  unfold packDecFused
  rw [run_append (packDecHi L B thresh ++ toggleUncond L.z fU), measurementCount_append, ht_mc, Nat.add_zero,
      run_append (packDecHi L B thresh), List.take_take, Nat.min_self,
      toggleUncond_run L.z fU hz_ne,
      run_preserves_outside (packDecHi L B thresh) _ s fU hfU_not_hi,
      packDecHi_z_eq L B thresh u v sigma hd hnd hth1 hthB s _ hS hDlo hDsign hWork,
      Bool.not_not,
      run_setWire_comm (packDecLo L B thresh) _ _ fU _ hfU_not_lo]
  congr 1
  rw [packDec_eq_hi_lo L B thresh, run_append]

/-- Generic fused-pack equivalence (controlled `constGeToggle`, for `380`). -/
theorem packDecFused_eq_ctrl (L : StairCodec.Layout) (B thresh u v : Nat) (sigma : Bool) (fF fU : Wire)
    (hd : StairCodec.CodecDomain B u v sigma) (hnd : (decSites L B).Nodup)
    (hth1 : 1 ≤ thresh) (hthB : thresh ≤ B - 1)
    (hfF : fF ∉ decSites L B) (hfU : fU ∉ decSites L B) (hfFU : fF ≠ fU)
    (s : State) (m : List Bool)
    (hS : regValue (StairCodec.reg L.S B) s.basis = v - 1)
    (hDlo : regValue (StairCodec.reg L.D (B - 1)) s.basis = u - sigma.toNat)
    (hDsign : s.basis (L.D (B - 1)) = sigma)
    (hWork : StairCodec.cleanOn (decWorkSites L B) s.basis) :
    run (packDecFused L B thresh (toggleCtrl fF L.z fU)) m s =
      setWire (run (packDec L B) m s) fU
        (s.basis fU ^^ (s.basis fF && decide (thresh ≤ StairCodec.natBitLength (u - sigma.toNat)))) := by
  have hB : 3 ≤ B := hd.1
  have hfU_not_pack : fU ∉ wires (packDec L B) := fun hw =>
    hfU (List.mem_toFinset.mp (packDec_wires_sub L B hB hnd hw))
  have hfF_not_hi : fF ∉ wires (packDecHi L B thresh) := fun hw =>
    hfF (List.mem_toFinset.mp (packDec_wires_sub L B hB hnd
      (by rw [packDec_eq_hi_lo L B thresh, wires_append]; exact Finset.mem_union_left _ hw)))
  have hfU_not_hi : fU ∉ wires (packDecHi L B thresh) := fun hw =>
    hfU_not_pack (by rw [packDec_eq_hi_lo L B thresh, wires_append]; exact Finset.mem_union_left _ hw)
  have hfU_not_lo : fU ∉ wires (packDecLo L B thresh) := fun hw =>
    hfU_not_pack (packDecLo_wires_sub L B thresh hw)
  have hz_ne : L.z ≠ fU := fun e => hfU (e ▸ by simp [decSites])
  have ht_mc : measurementCount (toggleCtrl fF L.z fU) = 0 := rfl
  unfold packDecFused
  rw [run_append (packDecHi L B thresh ++ toggleCtrl fF L.z fU), measurementCount_append, ht_mc, Nat.add_zero,
      run_append (packDecHi L B thresh), List.take_take, Nat.min_self,
      toggleCtrl_run fF L.z fU hfFU hz_ne,
      run_preserves_outside (packDecHi L B thresh) _ s fU hfU_not_hi,
      run_preserves_outside (packDecHi L B thresh) _ s fF hfF_not_hi,
      packDecHi_z_eq L B thresh u v sigma hd hnd hth1 hthB s _ hS hDlo hDsign hWork,
      Bool.not_not,
      run_setWire_comm (packDecLo L B thresh) _ _ fU _ hfU_not_lo]
  congr 1
  rw [packDec_eq_hi_lo L B thresh, run_append]

/-! ## 3. Fused `unpackDecOpt` (`ZeroT_ConstGe` for `unpack`) -/

def unpackDecLo (L : StairCodec.Layout) (B thresh : Nat) (high : Program) : Program :=
  let ld := StairCodec.lowDecoder L B
  let hd := StairCodec.highDecoder L B
  ld.program ++ high ++
  [.CCX (StairCodec.outAt hd 0 L.z) (StairCodec.outAt ld 0 L.z) L.z] ++
  unpackSweepOpt L B 0 (thresh - 1)

def unpackDecHi (L : StairCodec.Layout) (B thresh : Nat) : Program :=
  unpackSweepOpt L B (thresh - 1) (B - 1 - thresh) ++
  StairCodec.unpackLastStep L B ++
  unpackCleanupNoX L B

def unpackDecFused (L : StairCodec.Layout) (B thresh : Nat) (high toggle : Program) : Program :=
  unpackDecLo L B thresh high ++ toggle ++ unpackDecHi L B thresh

private theorem unpackSweepOpt_split (L : StairCodec.Layout) (B : Nat) :
    ∀ (a b j : Nat), unpackSweepOpt L B j (a + b) =
      unpackSweepOpt L B j a ++ unpackSweepOpt L B (j + a) b
  | 0, b, j => by simp [unpackSweepOpt]
  | a + 1, b, j => by
      rw [Nat.add_right_comm, unpackSweepOpt, unpackSweepOpt,
          unpackSweepOpt_split L B a b (j + 1), List.append_assoc,
          show j + 1 + a = j + (a + 1) by omega]

theorem unpackDecOptWithHigh_eq_lo_hi (L : StairCodec.Layout) (B thresh : Nat) (high : Program)
    (hth1 : 1 ≤ thresh) (hthB : thresh ≤ B - 1) :
    unpackDecOptWithHigh L B high = unpackDecLo L B thresh high ++ unpackDecHi L B thresh := by
  unfold unpackDecOptWithHigh unpackSweepPrefixOptWithHigh unpackDecLo unpackDecHi
  have hsum : (thresh - 1) + (B - 1 - thresh) = B - 2 := by omega
  have hsp : (List.range (B - 2)).flatMap (unpackStepOpt L B) =
      unpackSweepOpt L B 0 (thresh - 1) ++ unpackSweepOpt L B (thresh - 1) (B - 1 - thresh) := by
    rw [List.range_eq_range', ← unpackSweepOpt_eq_range L B 0 (B - 2)]
    have h := unpackSweepOpt_split L B (thresh - 1) (B - 1 - thresh) 0
    rwa [hsum, Nat.zero_add] at h
  dsimp only
  rw [hsp]
  simp only [List.append_assoc]

theorem unpackDecFused_counts (L : StairCodec.Layout) (B thresh : Nat) (high toggle : Program)
    (hth1 : 1 ≤ thresh) (hthB : thresh ≤ B - 1) :
    toffoliCount (unpackDecFused L B thresh high toggle) =
      toffoliCount (unpackDecOptWithHigh L B high) + toffoliCount toggle ∧
    measurementCount (unpackDecFused L B thresh high toggle) =
      measurementCount (unpackDecOptWithHigh L B high) + measurementCount toggle ∧
    Challenge.gateSlots (unpackDecFused L B thresh high toggle) =
      Challenge.gateSlots (unpackDecOptWithHigh L B high) + Challenge.gateSlots toggle := by
  rw [unpackDecOptWithHigh_eq_lo_hi L B thresh high hth1 hthB]
  unfold unpackDecFused
  simp only [toffoliCount_append, measurementCount_append, Challenge.gateSlots_append]
  omega

theorem unpackDecFused_physical (L : StairCodec.Layout) (B thresh : Nat) (high toggle : Program)
    (hth1 : 1 ≤ thresh) (hthB : thresh ≤ B - 1)
    (hp : GatePhysical (unpackDecOptWithHigh L B high)) (ht : GatePhysical toggle) :
    GatePhysical (unpackDecFused L B thresh high toggle) := by
  rw [unpackDecOptWithHigh_eq_lo_hi L B thresh high hth1 hthB, gatePhysical_append] at hp
  unfold unpackDecFused
  rw [gatePhysical_append, gatePhysical_append]
  exact ⟨⟨hp.1, ht⟩, hp.2⟩

theorem unpackDecFused_wires (L : StairCodec.Layout) (B thresh : Nat) (high toggle : Program)
    (hth1 : 1 ≤ thresh) (hthB : thresh ≤ B - 1) :
    wires (unpackDecFused L B thresh high toggle) = wires (unpackDecOptWithHigh L B high) ∪ wires toggle := by
  rw [unpackDecOptWithHigh_eq_lo_hi L B thresh high hth1 hthB]
  unfold unpackDecFused
  simp only [wires_append]
  ext q; simp only [Finset.mem_union]; tauto

theorem unpackDecLo_wires_sub (L : StairCodec.Layout) (B thresh : Nat) (high : Program)
    (hB : 3 ≤ B) (hth1 : 1 ≤ thresh) (hthB : thresh ≤ B - 1)
    (hhigh_wires : wires high ⊆ (decSites L B).toFinset) :
    wires (unpackDecLo L B thresh high) ⊆ (decSites L B).toFinset := by
  intro q hq
  unfold unpackDecLo at hq
  simp only [wires_append, Finset.mem_union] at hq
  rcases hq with (((h | h) | h) | h)
  · have hm := StairCodec.oneHot_program_support (StairCodec.lowBits L B) L.lowWork h
    rcases List.mem_append.mp (List.mem_toFinset.mp hm) with ha | hl
    · exact List.mem_toFinset.mpr (mem_decSites_of_cases L B q (Or.inr (Or.inr (Or.inl (List.mem_of_mem_take ha)))))
    · exact List.mem_toFinset.mpr (mem_decSites_of_cases L B q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl)))))))
  · exact hhigh_wires h
  · have hsw : q ∈ wires (unpackDecOpt L B) := by
      rw [unpackDecOpt.eq_def, unpackDecOptWithHigh.eq_def, unpackSweepPrefixOptWithHigh.eq_def]
      simp only [wires_append, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    exact unpackDecOpt_wires_sub L B hB hsw
  · have hsw : q ∈ wires (unpackDecOpt L B) := by
      rw [unpackDecOpt.eq_def, unpackDecOptWithHigh.eq_def, unpackSweepPrefixOptWithHigh.eq_def]
      have hsum : (thresh - 1) + (B - 1 - thresh) = B - 2 := by omega
      have hsp : (List.range (B - 2)).flatMap (unpackStepOpt L B) =
          unpackSweepOpt L B 0 (thresh - 1) ++ unpackSweepOpt L B (thresh - 1) (B - 1 - thresh) := by
        rw [List.range_eq_range', ← unpackSweepOpt_eq_range L B 0 (B - 2)]
        have h' := unpackSweepOpt_split L B (thresh - 1) (B - 1 - thresh) 0
        rwa [hsum, Nat.zero_add] at h'
      dsimp only
      rw [hsp]
      simp only [wires_append, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inr (Or.inl h)))
    exact unpackDecOpt_wires_sub L B hB hsw

theorem compactCode_virt (L : StairCodec.Layout) (B u v : Nat) (sigma : Bool)
    (hB : 3 ≤ B) (s : State) (hc : CompactCodeDec L B u v sigma s.basis) :
    StairCodec.CompactCode (virtLayout L B) B u v sigma
      (fun q => if q ∈ StairCodec.reg (virtLayout L B).C (B - 2) then false else s.basis q) := by
  let Lv := virtLayout L B
  let b0 : BasisState := fun q => if q ∈ StairCodec.reg Lv.C (B - 2) then false else s.basis q
  have hC_out : ∀ q ∈ decSites L B, q ∉ StairCodec.reg Lv.C (B - 2) := by
    intro q hq hm
    have hlt : q < (decSites L B).foldr max 0 + 1 := Nat.lt_succ_of_le (le_foldr_max _ q hq)
    simp only [StairCodec.reg, Lv, virtLayout, List.mem_map, List.mem_range] at hm
    obtain ⟨i, _, rfl⟩ := hm
    exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_right _ _))
  have hag0 : ∀ q ∈ decSites L B, b0 q = s.basis q := fun q hq => by simp [b0, hC_out q hq]
  have hlo_eq : StairCodec.lowDecoder Lv B = StairCodec.lowDecoder L B := rfl
  have hhi_eq : StairCodec.highDecoder Lv B = StairCodec.highDecoder L B := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change regValue (StairCodec.reg L.A (StairCodec.bitWidth B)) b0 = StairCodec.natBitLength (u - sigma.toNat)
    rw [regValue_congr _ _ _ (fun q hq => hag0 q (mem_decSites_of_cases L B q (Or.inr (Or.inr (Or.inl hq)))))]; exact hc.1
  · change regValue (StairCodec.reg L.D (B - 2)) b0 = StairCodec.compactF B (u - sigma.toNat) v
    rw [regValue_congr _ _ _ (fun q hq => hag0 q (mem_decSites_of_cases L B q (Or.inr (Or.inl (StairCodec.reg_mem_mono L.D (B - 2) B (by omega) hq)))))]; exact hc.2.1
  · change b0 (L.D (B - 2)) = false
    rw [hag0 _ (mem_decSites_of_cases L B _ (Or.inr (Or.inl (StairCodec.reg_mem L.D B (B - 2) (by omega)))))]; exact hc.2.2.1
  · change b0 (L.D (B - 1)) = sigma
    rw [hag0 _ (mem_decSites_of_cases L B _ (Or.inr (Or.inl (StairCodec.reg_mem L.D B (B - 1) (by omega)))))]; exact hc.2.2.2.1
  · change regValue (StairCodec.reg L.S B) b0 = 0
    rw [regValue_congr _ _ _ (fun q hq => hag0 q (mem_decSites_of_cases L B q (Or.inl hq)))]; exact hc.2.2.2.2.1
  · intro q hq
    simp only [StairCodec.workSites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hlo_eq, hhi_eq] at hq
    rcases hq with (((hC | (rfl | rfl)) | hl) | hh)
    · simp [b0, hC]
    · change b0 L.z = false; rw [hag0 _ (mem_decSites_of_cases L B _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; exact hc.2.2.2.2.2 L.z (by simp)
    · change b0 L.t = false; rw [hag0 _ (mem_decSites_of_cases L B _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))]; exact hc.2.2.2.2.2 L.t (by simp)
    · change b0 q = false; rw [hlo_eq] at hl; rw [hag0 _ (mem_decSites_of_cases L B _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl)))))))]; exact hc.2.2.2.2.2 q (by simp [hl])
    · change b0 q = false; rw [hhi_eq] at hh; rw [hag0 _ (mem_decSites_of_cases L B _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hh)))))))]; exact hc.2.2.2.2.2 q (by simp [hh])

private theorem unpackSweepOpt_virt (L : StairCodec.Layout) (B : Nat) :
    ∀ n j, unpackSweepOpt (virtLayout L B) B j n = unpackSweepOpt L B j n
  | 0, _ => rfl
  | n + 1, j => by simp only [unpackSweepOpt, unpackSweepOpt_virt L B n (j + 1)]; rfl

private theorem unpackDecLo_virt (L : StairCodec.Layout) (B thresh : Nat) (high : Program) :
    unpackDecLo (virtLayout L B) B thresh high = unpackDecLo L B thresh high := by
  unfold unpackDecLo; rw [unpackSweepOpt_virt]; rfl

/-- Exact value of `L.z` right after `unpackDecLo L B thresh high`. -/
theorem unpackDecLo_z_eq (L : StairCodec.Layout) (B thresh u v : Nat) (sigma : Bool) (high : Program)
    (hd : StairCodec.CodecDomain B u v sigma) (hnd : (decSites L B).Nodup)
    (hth1 : 1 ≤ thresh) (hthB : thresh ≤ B - 1)
    (hhigh_mc : measurementCount high = 0)
    (hhigh_wires : wires high ⊆ (decSites L B).toFinset)
    (s : State) (m : List Bool)
    (hc : CompactCodeDec L B u v sigma s.basis)
    (hhi_run : run high [] (run (StairCodec.lowDecoder L B).program []
        ⟨s.phase, fun q => if q ∈ StairCodec.reg (virtLayout L B).C (B - 2) then false else s.basis q⟩) =
      run (StairCodec.highDecoder L B).program [] (run (StairCodec.lowDecoder L B).program []
        ⟨s.phase, fun q => if q ∈ StairCodec.reg (virtLayout L B).C (B - 2) then false else s.basis q⟩)) :
    (run (unpackDecLo L B thresh high) m s).basis L.z =
      !decide (thresh ≤ StairCodec.natBitLength (u - sigma.toNat)) := by
  have hB : 3 ≤ B := hd.1
  let Lv := virtLayout L B
  have hvn : Lv.Nodup B := virtLayout_nodup L B hnd
  let s0 : State := ⟨s.phase, fun q => if q ∈ StairCodec.reg Lv.C (B - 2) then false else s.basis q⟩
  have hC_out : ∀ q ∈ decSites L B, q ∉ StairCodec.reg Lv.C (B - 2) := by
    intro q hq hm
    have hlt : q < (decSites L B).foldr max 0 + 1 := Nat.lt_succ_of_le (le_foldr_max _ q hq)
    simp only [StairCodec.reg, Lv, virtLayout, List.mem_map, List.mem_range] at hm
    obtain ⟨i, _, rfl⟩ := hm
    exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_right _ _))
  have hlo_sub := unpackDecLo_wires_sub L B thresh high hB hth1 hthB hhigh_wires
  have hz_in : L.z ∈ wires (unpackDecLo L B thresh high) := by
    unfold unpackDecLo
    simp only [wires_append, Finset.mem_union]
    left; right; simp [wires, Instr.wires]
  have hAg0 : ∀ q ∈ wires (unpackDecLo L B thresh high), s0.basis q = s.basis q := fun q hq => by
    simp [s0, hC_out q (List.mem_toFinset.mp (hlo_sub hq))]
  have hEqZ : (run (unpackDecLo L B thresh high) m s).basis L.z =
      (run (unpackDecLo Lv B thresh high) m s0).basis Lv.z := by
    rw [unpackDecLo_virt]
    exact ((Arithmetic.run_local_increment (unpackDecLo L B thresh high) s0 s m hAg0).2 L.z hz_in).symm
  rw [hEqZ]
  have hlm : measurementCount (StairCodec.lowDecoder Lv B).program = 0 := StairCodec.oneHot_program_measurements _ _
  have hhm : measurementCount (StairCodec.highDecoder Lv B).program = 0 := StairCodec.oneHot_program_measurements _ _
  have hcc0 : StairCodec.CompactCode Lv B u v sigma s0.basis := compactCode_virt L B u v sigma hB s hc
  let decInit := (StairCodec.lowDecoder Lv B).program ++ (StairCodec.highDecoder Lv B).program ++
    [.CCX (StairCodec.outAt (StairCodec.highDecoder Lv B) 0 Lv.z) (StairCodec.outAt (StairCodec.lowDecoder Lv B) 0 Lv.z) Lv.z]
  have hinit := StairCodec.compact_unpack_sweep_n Lv B u v sigma hd hvn s0 [] hcc0 0 (by omega)
  simp only [StairCodec.unpackSweepProgram, StairCodec.unpackSweepRun, List.append_nil] at hinit
  have hinv0 := StairCodec.initialUnpackSweepState_invariant B u v sigma hd
  have hrun_lo : run (unpackDecLo Lv B thresh high) m s0 =
      run (unpackSweepOpt Lv B 0 (thresh - 1)) m (run decInit [] s0) := by
    unfold unpackDecLo
    rw [run_append, run_append, run_append]
    simp only [measurementCount_append, hlm, hhigh_mc, measurementCount, Nat.add_zero, List.take_zero, List.drop_zero]
    have hhi' : run high [] (run (StairCodec.lowDecoder Lv B).program [] s0) =
        run (StairCodec.highDecoder Lv B).program [] (run (StairCodec.lowDecoder Lv B).program [] s0) := hhi_run
    rw [hhi']
    simp only [decInit, run_append, measurementCount_append, hlm, hhm, measurementCount, Nat.add_zero, List.take_zero, List.drop_zero]
  rw [hrun_lo]
  have hsw := unpackSweepOpt_correct Lv B u v sigma hd hvn (thresh - 1) 0 (by omega)
    (StairCodec.initialUnpackSweepState B (u - sigma.toNat) v) (run decInit [] s0) m hinv0 hinit.2
  have hinv1 := StairCodec.unpackSweepRun_invariant B u v sigma 0 (thresh - 1) hd (by omega)
    (StairCodec.initialUnpackSweepState B (u - sigma.toNat) v) hinv0
  rw [Nat.zero_add] at hinv1
  rw [hsw.2.2.1, hinv1.2.1]
  have hiff := natBitLength_lt_iff (u - sigma.toNat) thresh hth1
  by_cases hc' : thresh ≤ StairCodec.natBitLength (u - sigma.toNat)
  · have hlt : ¬ (u - sigma.toNat < 2 ^ (thresh - 1)) := fun h => by have := hiff.mpr h; omega
    simp [hc', hlt]
  · have hlt : u - sigma.toNat < 2 ^ (thresh - 1) := hiff.mp (by omega)
    simp [hc', hlt]

/-- Generic fused-unpack equivalence (unconditional `constGeUncond`, for `410/425/450`). -/
theorem unpackDecFused_eq_uncond (L : StairCodec.Layout) (B thresh u v : Nat) (sigma : Bool)
    (high : Program) (fU : Wire)
    (hd : StairCodec.CodecDomain B u v sigma) (hnd : (decSites L B).Nodup)
    (hth1 : 1 ≤ thresh) (hthB : thresh ≤ B - 1)
    (hhigh_mc : measurementCount high = 0)
    (hhigh_wires : wires high ⊆ (decSites L B).toFinset)
    (hfU : fU ∉ decSites L B)
    (s : State) (m : List Bool)
    (hc : CompactCodeDec L B u v sigma s.basis)
    (hhi_run : run high [] (run (StairCodec.lowDecoder L B).program []
        ⟨s.phase, fun q => if q ∈ StairCodec.reg (virtLayout L B).C (B - 2) then false else s.basis q⟩) =
      run (StairCodec.highDecoder L B).program [] (run (StairCodec.lowDecoder L B).program []
        ⟨s.phase, fun q => if q ∈ StairCodec.reg (virtLayout L B).C (B - 2) then false else s.basis q⟩)) :
    run (unpackDecFused L B thresh high (toggleUncond L.z fU)) m s =
      run (unpackDecOptWithHigh L B high) m
        (setWire s fU (s.basis fU ^^ decide (thresh ≤ StairCodec.natBitLength (u - sigma.toNat)))) := by
  have hB : 3 ≤ B := hd.1
  have hfU_not_lo : fU ∉ wires (unpackDecLo L B thresh high) := fun hw =>
    hfU (List.mem_toFinset.mp (unpackDecLo_wires_sub L B thresh high hB hth1 hthB hhigh_wires hw))
  have hz_ne : L.z ≠ fU := fun e => hfU (e ▸ by simp [decSites])
  have ht_mc : measurementCount (toggleUncond L.z fU) = 0 := rfl
  rw [unpackDecOptWithHigh_eq_lo_hi L B thresh high hth1 hthB]
  unfold unpackDecFused
  rw [run_append (unpackDecLo L B thresh high ++ toggleUncond L.z fU), measurementCount_append, ht_mc, Nat.add_zero,
      run_append (unpackDecLo L B thresh high), List.take_take, Nat.min_self,
      toggleUncond_run L.z fU hz_ne,
      run_preserves_outside (unpackDecLo L B thresh high) _ s fU hfU_not_lo,
      unpackDecLo_z_eq L B thresh u v sigma high hd hnd hth1 hthB hhigh_mc hhigh_wires s _ hc hhi_run,
      Bool.not_not,
      run_append (unpackDecLo L B thresh high),
      run_setWire_comm (unpackDecLo L B thresh high) _ s fU _ hfU_not_lo]

/-! ## 4. `GF2Cut132` (`B = 132`, `j = 114`, `-1 T`) + Controlled Fused Unpack (`-7 T, -7 M`) -/

def unpackStep132_114_GF2 (L : StairCodec.Layout) : Program :=
  let hd := StairCodec.highDecoder L 132
  let ld := StairCodec.lowDecoder L 132
  [.X L.t,
   .CX (StairCodec.outAt hd 7 L.z) L.t,
   .CX (StairCodec.outAt ld 0 L.z) L.t,
   .CX (StairCodec.outAt ld 1 L.z) L.t,
   .CX (StairCodec.outAt ld 2 L.z) L.t,
   .CX (StairCodec.outAt ld 3 L.z) L.t] ++
  (StairCodec.unpackStep L 132 114).tail

def unpackDecHi132_GF2 (L : StairCodec.Layout) (thresh : Nat) : Program :=
  unpackSweepOpt L 132 (thresh - 1) (114 - (thresh - 1)) ++
  unpackStep132_114_GF2 L ++
  unpackSweepOpt L 132 115 (130 - 115) ++
  StairCodec.unpackLastStep L 132 ++
  unpackCleanupNoX L 132

def unpackDecFused132 (L : StairCodec.Layout) (thresh : Nat) (high toggle : Program) : Program :=
  unpackDecLo L 132 thresh high ++ toggle ++ unpackDecHi132_GF2 L thresh

private theorem gf2_132_114_exact :
    ∀ a : Fin 132,
      (true ^^ (decide (115 ≤ a.val ∧ a.val / 16 = 7)) ^^
        (if a.val < 115 then true else decide (a.val % 16 = 0)) ^^
        (if a.val < 115 then false else decide (a.val % 16 = 1)) ^^
        (if a.val < 115 then false else decide (a.val % 16 = 2)) ^^
        (if a.val < 115 then false else decide (a.val % 16 = 3))) =
      decide (a.val = 115) := by decide +kernel

private theorem outAt_ne_t_132 (L : StairCodec.Layout) (hn : L.Nodup 132) :
    (∀ k, StairCodec.outAt (StairCodec.highDecoder L 132) k L.z ≠ L.t) ∧
    (∀ k, StairCodec.outAt (StairCodec.lowDecoder L 132) k L.z ≠ L.t) := by
  have hzt : L.z ≠ L.t := StairCodec.sep_z_t L 132 hn
  have hA_ne_t : ∀ q ∈ StairCodec.reg L.A (StairCodec.bitWidth 132), q ≠ L.t := fun q hq =>
    StairCodec.sep_A_rest L 132 hn hq (by simp [StairCodec.workSites])
  have hD_ne_t : ∀ q ∈ (StairCodec.lowDecoder L 132).sites ++ (StairCodec.highDecoder L 132).sites, q ≠ L.t := fun q hq =>
    (StairCodec.sep_ZT_decoders L 132 hn (by simp) hq).symm
  constructor <;> intro k
  · by_cases hk : k < (StairCodec.highDecoder L 132).outputs.length
    · have hmem : StairCodec.outAt (StairCodec.highDecoder L 132) k L.z ∈ (StairCodec.highDecoder L 132).outputs := by
        unfold StairCodec.outAt; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      rcases List.mem_append.mp ((StairCodec.oneHot_structural _ _).2.1 _ hmem) with ha | hh
      · exact hA_ne_t _ (List.mem_of_mem_drop ha)
      · exact hD_ne_t _ (List.mem_append_right _ hh)
    · unfold StairCodec.outAt; rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; exact hzt
  · by_cases hk : k < (StairCodec.lowDecoder L 132).outputs.length
    · have hmem : StairCodec.outAt (StairCodec.lowDecoder L 132) k L.z ∈ (StairCodec.lowDecoder L 132).outputs := by
        unfold StairCodec.outAt; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      rcases List.mem_append.mp ((StairCodec.oneHot_structural _ _).2.1 _ hmem) with ha | hl
      · exact hA_ne_t _ (List.mem_of_mem_take ha)
      · exact hD_ne_t _ (List.mem_append_left _ hl)
    · unfold StairCodec.outAt; rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; exact hzt

theorem unpackStep132_114_GF2_run (L : StairCodec.Layout) (u v : Nat) (sigma : Bool)
    (hd : StairCodec.CodecDomain 132 u v sigma) (hn : L.Nodup 132)
    (st : StairCodec.SweepState) (s : State) (m : List Bool)
    (hinv : StairCodec.UnpackSweepInvariant 132 u v sigma 114 st)
    (hreal : StairCodec.RealizesUnpackSweep L 132 st s.basis) :
    run (unpackStep132_114_GF2 L) m s = run (unpackStepOpt L 132 114) m s := by
  have hkind : W4_ShadowCodec.findCutKind 132 114 = 0 := by decide
  have hopt : unpackStepOpt L 132 114 = StairCodec.unpackStep L 132 114 := by
    unfold unpackStepOpt; rw [hkind]; rfl
  rw [hopt]
  let hd132 := StairCodec.highDecoder L 132
  let ld132 := StairCodec.lowDecoder L 132
  let frontNew : Program :=
    [.X L.t,
     .CX (StairCodec.outAt hd132 7 L.z) L.t,
     .CX (StairCodec.outAt ld132 0 L.z) L.t,
     .CX (StairCodec.outAt ld132 1 L.z) L.t,
     .CX (StairCodec.outAt ld132 2 L.z) L.t,
     .CX (StairCodec.outAt ld132 3 L.z) L.t]
  let frontOld : Program :=
    [.CCX (StairCodec.outAt hd132 7 L.z) (StairCodec.outAt ld132 3 L.z) L.t]
  have hOld_eq : StairCodec.unpackStep L 132 114 = frontOld ++ (StairCodec.unpackStep L 132 114).tail := rfl
  have hNew_eq : unpackStep132_114_GF2 L = frontNew ++ (StairCodec.unpackStep L 132 114).tail := rfl
  rw [hOld_eq, hNew_eq, run_append frontNew, run_append frontOld]
  have hmcN : measurementCount frontNew = 0 := rfl
  have hmcO : measurementCount frontOld = 0 := rfl
  rw [hmcN, hmcO, List.take_zero, List.drop_zero]
  congr 1
  obtain ⟨hHne, hLne⟩ := outAt_ne_t_132 L hn
  rcases hreal with ⟨ha, hz, ht, hdrail, hsrail, hlow, hhigh⟩
  have haBound : st.a < 2 ^ StairCodec.bitWidth 132 := by
    rw [← ha]
    simpa [StairCodec.reg] using regValue_lt (StairCodec.reg L.A (StairCodec.bitWidth 132)) s.basis
  have hbw : StairCodec.bitWidth 132 = 8 := by decide
  have hH7 : s.basis (StairCodec.outAt hd132 7 L.z) = decide (7 = st.a / 16) := by
    simpa [hd132, hbw] using (StairCodec.pairDecoder_parts_of_sites L 132 st.a 115 hn s.basis ha haBound (by decide) hlow hhigh).1
  have hL0 : s.basis (StairCodec.outAt ld132 0 L.z) = decide (0 = st.a % 16) := by
    simpa [ld132, hbw] using (StairCodec.pairDecoder_parts_of_sites L 132 st.a 0 hn s.basis ha haBound (by decide) hlow hhigh).2
  have hL1 : s.basis (StairCodec.outAt ld132 1 L.z) = decide (1 = st.a % 16) := by
    simpa [ld132, hbw] using (StairCodec.pairDecoder_parts_of_sites L 132 st.a 1 hn s.basis ha haBound (by decide) hlow hhigh).2
  have hL2 : s.basis (StairCodec.outAt ld132 2 L.z) = decide (2 = st.a % 16) := by
    simpa [ld132, hbw] using (StairCodec.pairDecoder_parts_of_sites L 132 st.a 2 hn s.basis ha haBound (by decide) hlow hhigh).2
  have hL3 : s.basis (StairCodec.outAt ld132 3 L.z) = decide (3 = st.a % 16) := by
    simpa [ld132, hbw] using (StairCodec.pairDecoder_parts_of_sites L 132 st.a 3 hn s.basis ha haBound (by decide) hlow hhigh).2
  have ha_lt : StairCodec.natBitLength (u - sigma.toNat) < 132 := by
    have := StairCodec.domain_w_bitLength_le 132 u v sigma hd; omega
  have hst_a : st.a = if 114 < StairCodec.natBitLength (u - sigma.toNat) then StairCodec.natBitLength (u - sigma.toNat) else 0 := by
    have h := hinv.2.2.1
    by_cases hc : 114 < StairCodec.natBitLength (u - sigma.toNat)
    · have hge : 2 ^ 114 ≤ u - sigma.toNat := by
        have := (natBitLength_lt_iff (u - sigma.toNat) 115 (by decide)).not.mp (by omega)
        omega
      simpa [hc, hge, Nat.not_lt.mpr hge] using h
    · have hlt : u - sigma.toNat < 2 ^ 114 := (natBitLength_lt_iff (u - sigma.toNat) 115 (by decide)).mp (by omega)
      simpa [hc, hlt] using h
  have hgf := gf2_132_114_exact ⟨StairCodec.natBitLength (u - sigma.toNat), ha_lt⟩
  have hbit_eq :
      (true ^^ s.basis (StairCodec.outAt hd132 7 L.z) ^^
        s.basis (StairCodec.outAt ld132 0 L.z) ^^
        s.basis (StairCodec.outAt ld132 1 L.z) ^^
        s.basis (StairCodec.outAt ld132 2 L.z) ^^
        s.basis (StairCodec.outAt ld132 3 L.z)) =
      (s.basis (StairCodec.outAt hd132 7 L.z) && s.basis (StairCodec.outAt ld132 3 L.z)) := by
    rw [hH7, hL0, hL1, hL2, hL3, hst_a]
    by_cases hc : 114 < StairCodec.natBitLength (u - sigma.toNat)
    · have h115 : 115 ≤ StairCodec.natBitLength (u - sigma.toNat) := by omega
      have hnotlt : ¬ StairCodec.natBitLength (u - sigma.toNat) < 115 := by omega
      simp only [hc, ↓reduceIte]
      have hgf' : (true ^^ decide (7 = StairCodec.natBitLength (u - sigma.toNat) / 16) ^^
          decide (0 = StairCodec.natBitLength (u - sigma.toNat) % 16) ^^
          decide (1 = StairCodec.natBitLength (u - sigma.toNat) % 16) ^^
          decide (2 = StairCodec.natBitLength (u - sigma.toNat) % 16) ^^
          decide (3 = StairCodec.natBitLength (u - sigma.toNat) % 16)) =
          decide (StairCodec.natBitLength (u - sigma.toNat) = 115) := by
        simpa [h115, hnotlt, eq_comm] using hgf
      have hrhs : (decide (7 = StairCodec.natBitLength (u - sigma.toNat) / 16) &&
          decide (3 = StairCodec.natBitLength (u - sigma.toNat) % 16)) =
          decide (StairCodec.natBitLength (u - sigma.toNat) = 115) := by
        by_cases h1 : StairCodec.natBitLength (u - sigma.toNat) = 115
        · simp [h1]
        · simp only [h1, decide_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          omega
      exact hgf'.trans hrhs.symm
    · simp [hc]
  apply State.extensionality
  · simp [frontNew, frontOld, run]
  · funext q
    by_cases hqt : q = L.t
    · subst hqt
      dsimp only [frontNew, frontOld, hd132, ld132]
      simp only [run, writeBit, Function.update, hHne 7, hLne 0, hLne 1, hLne 2, hLne 3, ↓reduceDIte, ↓reduceIte]
      have hxor_assoc : ∀ t a b c d e : Bool,
          (((((!t ^^ a) ^^ b) ^^ c) ^^ d) ^^ e) = (t ^^ (true ^^ a ^^ b ^^ c ^^ d ^^ e)) := by decide
      rw [hxor_assoc]
      exact congrArg (s.basis L.t ^^ ·) hbit_eq
    · simp [frontNew, frontOld, run, writeBit, Function.update, hqt]

private theorem outAt_mem_decSites (L : StairCodec.Layout) (B k : Nat) :
    StairCodec.outAt (StairCodec.highDecoder L B) k L.z ∈ decSites L B ∧
    StairCodec.outAt (StairCodec.lowDecoder L B) k L.z ∈ decSites L B := by
  constructor
  · by_cases hk : k < (StairCodec.highDecoder L B).outputs.length
    · have hmem : StairCodec.outAt (StairCodec.highDecoder L B) k L.z ∈ (StairCodec.highDecoder L B).outputs := by
        unfold StairCodec.outAt; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      rcases List.mem_append.mp ((StairCodec.oneHot_structural _ _).2.1 _ hmem) with ha | hh
      · exact mem_decSites_of_cases L B _ (Or.inr (Or.inr (Or.inl (List.mem_of_mem_drop ha))))
      · exact mem_decSites_of_cases L B _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hh))))))
    · unfold StairCodec.outAt; rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
      exact mem_decSites_of_cases L B _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · by_cases hk : k < (StairCodec.lowDecoder L B).outputs.length
    · have hmem : StairCodec.outAt (StairCodec.lowDecoder L B) k L.z ∈ (StairCodec.lowDecoder L B).outputs := by
        unfold StairCodec.outAt; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      rcases List.mem_append.mp ((StairCodec.oneHot_structural _ _).2.1 _ hmem) with ha | hl
      · exact mem_decSites_of_cases L B _ (Or.inr (Or.inr (Or.inl (List.mem_of_mem_take ha))))
      · exact mem_decSites_of_cases L B _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl))))))
    · unfold StairCodec.outAt; rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
      exact mem_decSites_of_cases L B _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

theorem unpackStep132_114_GF2_wires_sub (L : StairCodec.Layout) :
    wires (unpackStep132_114_GF2 L) ⊆ (decSites L 132).toFinset := by
  intro q hq
  unfold unpackStep132_114_GF2 at hq
  rw [wires_append, Finset.mem_union] at hq
  rcases hq with hF | hT
  · simp only [wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact List.mem_toFinset.mpr (mem_decSites_of_cases L 132 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact List.mem_toFinset.mpr (outAt_mem_decSites L 132 7).1
    · exact List.mem_toFinset.mpr (mem_decSites_of_cases L 132 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact List.mem_toFinset.mpr (outAt_mem_decSites L 132 0).2
    · exact List.mem_toFinset.mpr (mem_decSites_of_cases L 132 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact List.mem_toFinset.mpr (outAt_mem_decSites L 132 1).2
    · exact List.mem_toFinset.mpr (mem_decSites_of_cases L 132 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact List.mem_toFinset.mpr (outAt_mem_decSites L 132 2).2
    · exact List.mem_toFinset.mpr (mem_decSites_of_cases L 132 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact List.mem_toFinset.mpr (outAt_mem_decSites L 132 3).2
    · exact List.mem_toFinset.mpr (mem_decSites_of_cases L 132 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · have hsw : q ∈ wires (unpackDecOpt L 132) := by
      rw [unpackDecOpt.eq_def, unpackDecOptWithHigh.eq_def, unpackSweepPrefixOptWithHigh.eq_def]
      have hsp : (List.range 130).flatMap (unpackStepOpt L 132) =
          unpackSweepOpt L 132 0 114 ++ (unpackStepOpt L 132 114 ++ unpackSweepOpt L 132 115 15) := by
        rw [List.range_eq_range', ← unpackSweepOpt_eq_range L 132 0 130]
        simpa using unpackSweepOpt_split L 132 114 16 0
      dsimp only; rw [hsp]; simp only [wires_append, Finset.mem_union]
      have hopt : unpackStepOpt L 132 114 = StairCodec.unpackStep L 132 114 := by
        unfold unpackStepOpt; rw [show W4_ShadowCodec.findCutKind 132 114 = 0 by decide]; rfl
      have hstep_sub : wires (StairCodec.unpackStep L 132 114).tail ⊆ wires (unpackStepOpt L 132 114) := by
        rw [hopt]
        have heq : StairCodec.unpackStep L 132 114 =
            [.CCX (StairCodec.outAt (StairCodec.highDecoder L 132) 7 L.z) (StairCodec.outAt (StairCodec.lowDecoder L 132) 3 L.z) L.t] ++
            (StairCodec.unpackStep L 132 114).tail := rfl
        rw [heq, wires_append]; exact Finset.subset_union_right
      exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (hstep_sub hT)))))
    exact unpackDecOpt_wires_sub L 132 (by decide) hsw

theorem unpackDecFused132_counts (L : StairCodec.Layout) (high toggle : Program) :
    toffoliCount (unpackDecFused132 L 74 high toggle) + 1 =
      toffoliCount (unpackDecOptWithHigh L 132 high) + toffoliCount toggle ∧
    measurementCount (unpackDecFused132 L 74 high toggle) =
      measurementCount (unpackDecOptWithHigh L 132 high) + measurementCount toggle ∧
    Challenge.gateSlots (unpackDecFused132 L 74 high toggle) =
      Challenge.gateSlots (unpackDecOptWithHigh L 132 high) + Challenge.gateSlots toggle + 5 := by
  have hkind : W4_ShadowCodec.findCutKind 132 114 = 0 := by decide
  have hstep_eq : unpackStepOpt L 132 114 =
      [.CCX (StairCodec.outAt (StairCodec.highDecoder L 132) 7 L.z) (StairCodec.outAt (StairCodec.lowDecoder L 132) 3 L.z) L.t] ++
      (StairCodec.unpackStep L 132 114).tail := by
    unfold unpackStepOpt; rw [hkind]; rfl
  have hhi_split : unpackDecHi L 132 74 =
      unpackSweepOpt L 132 73 41 ++ unpackStepOpt L 132 114 ++
      unpackSweepOpt L 132 115 15 ++ StairCodec.unpackLastStep L 132 ++ unpackCleanupNoX L 132 := by
    unfold unpackDecHi
    have h1 : unpackSweepOpt L 132 73 57 = unpackSweepOpt L 132 73 41 ++ unpackSweepOpt L 132 114 16 := by
      simpa using unpackSweepOpt_split L 132 41 16 73
    have h2 : unpackSweepOpt L 132 114 16 = unpackStepOpt L 132 114 ++ unpackSweepOpt L 132 115 15 := rfl
    rw [show 132 - 1 - 74 = 57 by decide, show 74 - 1 = 73 by decide, h1, h2]
    simp only [List.append_assoc]
  rw [unpackDecOptWithHigh_eq_lo_hi L 132 74 high (by decide) (by decide), hhi_split]
  unfold unpackDecFused132 unpackDecHi132_GF2 unpackStep132_114_GF2
  rw [show 74 - 1 = 73 by decide, show 114 - 73 = 41 by decide, show 130 - 115 = 15 by decide, hstep_eq]
  simp only [toffoliCount_append, measurementCount_append, Challenge.gateSlots, List.map_append, List.sum_append,
    toffoliCount, measurementCount, List.map, List.sum_cons, List.sum_nil, Challenge.instructionSlots]
  omega

/-- Full controlled fused-unpack equivalence for `B = 132` (`thresh = 74`, `constGeToggle` + `GF2Cut132`!). -/
theorem unpackDecFused132_eq_ctrl (L : StairCodec.Layout) (u v : Nat) (sigma : Bool)
    (high : Program) (fF fU : Wire)
    (hd : StairCodec.CodecDomain 132 u v sigma) (hnd : (decSites L 132).Nodup)
    (hhigh_mc : measurementCount high = 0)
    (hhigh_wires : wires high ⊆ (decSites L 132).toFinset)
    (hfF : fF ∉ decSites L 132) (hfU : fU ∉ decSites L 132) (hfFU : fF ≠ fU)
    (s : State) (m : List Bool)
    (hc : CompactCodeDec L 132 u v sigma s.basis)
    (hhi_run : run high [] (run (StairCodec.lowDecoder L 132).program []
        ⟨s.phase, fun q => if q ∈ StairCodec.reg (virtLayout L 132).C 130 then false else s.basis q⟩) =
      run (StairCodec.highDecoder L 132).program [] (run (StairCodec.lowDecoder L 132).program []
        ⟨s.phase, fun q => if q ∈ StairCodec.reg (virtLayout L 132).C 130 then false else s.basis q⟩)) :
    run (unpackDecFused132 L 74 high (toggleCtrl fF L.z fU)) m s =
      run (unpackDecOptWithHigh L 132 high) m
        (setWire s fU (s.basis fU ^^ (s.basis fF && decide (74 ≤ StairCodec.natBitLength (u - sigma.toNat))))) := by
  have hmc_step : measurementCount (unpackStep132_114_GF2 L) = measurementCount (unpackStepOpt L 132 114) := by
    have hkind : W4_ShadowCodec.findCutKind 132 114 = 0 := by decide
    unfold unpackStep132_114_GF2 unpackStepOpt
    rw [hkind]
    change measurementCount ([.X L.t, .CX _ L.t, .CX _ L.t, .CX _ L.t, .CX _ L.t, .CX _ L.t] ++ (StairCodec.unpackStep L 132 114).tail) =
      measurementCount ([.CCX _ _ L.t] ++ (StairCodec.unpackStep L 132 114).tail)
    simp only [measurementCount_append, measurementCount]
  have hhi_split_old : unpackDecHi L 132 74 =
      unpackSweepOpt L 132 73 41 ++ unpackStepOpt L 132 114 ++
      unpackSweepOpt L 132 115 15 ++ StairCodec.unpackLastStep L 132 ++ unpackCleanupNoX L 132 := by
    unfold unpackDecHi
    have h1 : unpackSweepOpt L 132 73 57 = unpackSweepOpt L 132 73 41 ++ unpackSweepOpt L 132 114 16 := by
      simpa using unpackSweepOpt_split L 132 41 16 73
    have h2 : unpackSweepOpt L 132 114 16 = unpackStepOpt L 132 114 ++ unpackSweepOpt L 132 115 15 := rfl
    rw [show 132 - 1 - 74 = 57 by decide, show 74 - 1 = 73 by decide, h1, h2]
    simp only [List.append_assoc]
  have hfU_not_lo : fU ∉ wires (unpackDecLo L 132 74 high) := fun hw =>
    hfU (List.mem_toFinset.mp (unpackDecLo_wires_sub L 132 74 high (by decide) (by decide) (by decide) hhigh_wires hw))
  have hfF_not_lo : fF ∉ wires (unpackDecLo L 132 74 high) := fun hw =>
    hfF (List.mem_toFinset.mp (unpackDecLo_wires_sub L 132 74 high (by decide) (by decide) (by decide) hhigh_wires hw))
  have hz_ne : L.z ≠ fU := fun e => hfU (e ▸ by simp [decSites])
  have ht_mc : measurementCount (toggleCtrl fF L.z fU) = 0 := rfl
  let sFlip := setWire s fU (s.basis fU ^^ (s.basis fF && decide (74 ≤ StairCodec.natBitLength (u - sigma.toNat))))
  have hFusedEqOld : run (unpackDecFused L 132 74 high (toggleCtrl fF L.z fU)) m s =
      run (unpackDecOptWithHigh L 132 high) m sFlip := by
    rw [unpackDecOptWithHigh_eq_lo_hi L 132 74 high (by decide) (by decide)]
    unfold unpackDecFused
    rw [run_append (unpackDecLo L 132 74 high ++ toggleCtrl fF L.z fU), measurementCount_append, ht_mc, Nat.add_zero,
        run_append (unpackDecLo L 132 74 high), List.take_take, Nat.min_self,
        toggleCtrl_run fF L.z fU hfFU hz_ne,
        run_preserves_outside (unpackDecLo L 132 74 high) _ s fU hfU_not_lo,
        run_preserves_outside (unpackDecLo L 132 74 high) _ s fF hfF_not_lo,
        unpackDecLo_z_eq L 132 74 u v sigma high hd hnd (by decide) (by decide) hhigh_mc hhigh_wires s _ hc hhi_run,
        Bool.not_not,
        run_append (unpackDecLo L 132 74 high),
        run_setWire_comm (unpackDecLo L 132 74 high) _ s fU _ hfU_not_lo]
  rw [← hFusedEqOld]
  unfold unpackDecFused132 unpackDecFused unpackDecHi132_GF2
  rw [show 74 - 1 = 73 by decide, show 114 - 73 = 41 by decide, show 130 - 115 = 15 by decide, hhi_split_old]
  have hlo_mc : measurementCount (unpackDecLo L 132 74 high ++ toggleCtrl fF L.z fU) =
      measurementCount (unpackDecLo L 132 74 high) := by simp [measurementCount_append, ht_mc]
  rw [run_append (unpackDecLo L 132 74 high ++ toggleCtrl fF L.z fU),
      run_append (unpackDecLo L 132 74 high ++ toggleCtrl fF L.z fU)]
  set mid1 := run (unpackDecLo L 132 74 high ++ toggleCtrl fF L.z fU)
    (m.take (measurementCount (unpackDecLo L 132 74 high ++ toggleCtrl fF L.z fU))) s
  set mHi := m.drop (measurementCount (unpackDecLo L 132 74 high ++ toggleCtrl fF L.z fU))
  simp only [List.append_assoc, run_append, hmc_step]
  set mid114 := run (unpackSweepOpt L 132 73 41) (mHi.take (measurementCount (unpackSweepOpt L 132 73 41))) mid1
  set m114 := (mHi.drop (measurementCount (unpackSweepOpt L 132 73 41))).take (measurementCount (unpackStepOpt L 132 114))
  have h114_eq : run (unpackStep132_114_GF2 L) m114 mid114 = run (unpackStepOpt L 132 114) m114 mid114 := by
    let Lv := virtLayout L 132
    have hvn : Lv.Nodup 132 := virtLayout_nodup L 132 hnd
    have hC_out : ∀ q ∈ decSites L 132, q ∉ StairCodec.reg Lv.C 130 := by
      intro q hq hm
      have hlt : q < (decSites L 132).foldr max 0 + 1 := Nat.lt_succ_of_le (le_foldr_max _ q hq)
      simp only [StairCodec.reg, Lv, virtLayout, List.mem_map, List.mem_range] at hm
      obtain ⟨i, _, rfl⟩ := hm
      exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_right _ _))
    let s0 : State := ⟨s.phase, fun q => if q ∈ StairCodec.reg Lv.C 130 then false else s.basis q⟩
    have hcc0 : StairCodec.CompactCode Lv 132 u v sigma s0.basis := compactCode_virt L 132 u v sigma (by decide) s hc
    let pPre114 := unpackDecLo L 132 74 high ++ unpackSweepOpt L 132 73 41
    have hpPre114_sub : wires pPre114 ⊆ (decSites L 132).toFinset := by
      intro q hq
      unfold pPre114 at hq
      rw [wires_append, Finset.mem_union] at hq
      rcases hq with h | h
      · exact unpackDecLo_wires_sub L 132 74 high (by decide) (by decide) (by decide) hhigh_wires h
      · have hsw : q ∈ wires (unpackDecOpt L 132) := by
          rw [unpackDecOpt.eq_def, unpackDecOptWithHigh.eq_def, unpackSweepPrefixOptWithHigh.eq_def]
          have hsp : (List.range 130).flatMap (unpackStepOpt L 132) =
              unpackSweepOpt L 132 0 73 ++ (unpackSweepOpt L 132 73 41 ++ unpackSweepOpt L 132 114 16) := by
            rw [List.range_eq_range', ← unpackSweepOpt_eq_range L 132 0 130]
            have ha := unpackSweepOpt_split L 132 73 57 0
            have hb := unpackSweepOpt_split L 132 41 16 73
            simpa using ha.trans (by rw [hb])
          dsimp only; rw [hsp]; simp only [wires_append, Finset.mem_union]
          exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h))))
        exact unpackDecOpt_wires_sub L 132 (by decide) hsw
    have hfU_not_41 : fU ∉ wires (unpackSweepOpt L 132 73 41) := fun hw =>
      hfU (List.mem_toFinset.mp (hpPre114_sub (by rw [wires_append]; exact Finset.mem_union_right _ hw)))
    have hmid114_eq : mid114 = setWire (run pPre114 m s) fU
        (s.basis fU ^^ (s.basis fF && decide (74 ≤ StairCodec.natBitLength (u - sigma.toNat)))) := by
      have hmid1_eq : mid1 = setWire (run (unpackDecLo L 132 74 high) (m.take (measurementCount (unpackDecLo L 132 74 high))) s) fU
          (s.basis fU ^^ (s.basis fF && decide (74 ≤ StairCodec.natBitLength (u - sigma.toNat)))) := by
        simp only [mid1, hlo_mc, run_append, List.take_take, Nat.min_self]
        rw [toggleCtrl_run fF L.z fU hfFU hz_ne,
            run_preserves_outside (unpackDecLo L 132 74 high) _ s fU hfU_not_lo,
            run_preserves_outside (unpackDecLo L 132 74 high) _ s fF hfF_not_lo,
            unpackDecLo_z_eq L 132 74 u v sigma high hd hnd (by decide) (by decide) hhigh_mc hhigh_wires s _ hc hhi_run,
            Bool.not_not]
      simp only [mid114, hmid1_eq]
      rw [run_setWire_comm (unpackSweepOpt L 132 73 41) _ _ fU _ hfU_not_41]
      congr 1
      unfold pPre114
      rw [run_append]
      simp only [mHi, hlo_mc]
      exact run_take (unpackSweepOpt L 132 73 41) _ _
    -- Show `run pPre114 m s0` reaches `RealizesUnpackSweep Lv 132` at `j = 114`!
    have hlm : measurementCount (StairCodec.lowDecoder Lv 132).program = 0 := StairCodec.oneHot_program_measurements _ _
    have hhm : measurementCount (StairCodec.highDecoder Lv 132).program = 0 := StairCodec.oneHot_program_measurements _ _
    let decInit := (StairCodec.lowDecoder Lv 132).program ++ (StairCodec.highDecoder Lv 132).program ++
      [.CCX (StairCodec.outAt (StairCodec.highDecoder Lv 132) 0 Lv.z) (StairCodec.outAt (StairCodec.lowDecoder Lv 132) 0 Lv.z) Lv.z]
    have hinit := StairCodec.compact_unpack_sweep_n Lv 132 u v sigma hd hvn s0 [] hcc0 0 (by decide)
    simp only [StairCodec.unpackSweepProgram, StairCodec.unpackSweepRun, List.append_nil] at hinit
    have hinv0 := StairCodec.initialUnpackSweepState_invariant 132 u v sigma hd
    have hpPre_eq_114 : run pPre114 m s0 = run (unpackSweepOpt Lv 132 0 114) m (run decInit [] s0) := by
      have hsp114 : unpackSweepOpt Lv 132 0 114 = unpackSweepOpt Lv 132 0 73 ++ unpackSweepOpt Lv 132 73 41 := by
        simpa using unpackSweepOpt_split Lv 132 73 41 0
      have hlo_v : unpackDecLo Lv 132 74 high = unpackDecLo L 132 74 high := unpackDecLo_virt L 132 74 high
      have hsw_v : unpackSweepOpt Lv 132 73 41 = unpackSweepOpt L 132 73 41 := unpackSweepOpt_virt L 132 41 73
      have hp_eq : pPre114 =
          ((StairCodec.lowDecoder Lv 132).program ++ high ++
           [.CCX (StairCodec.outAt (StairCodec.highDecoder Lv 132) 0 Lv.z) (StairCodec.outAt (StairCodec.lowDecoder Lv 132) 0 Lv.z) Lv.z]) ++
          unpackSweepOpt Lv 132 0 114 := by
        unfold pPre114; rw [← hlo_v, ← hsw_v, hsp114]; unfold unpackDecLo
        simp only [List.append_assoc]
      rw [hp_eq, run_append]
      have hmc_init : measurementCount ((StairCodec.lowDecoder Lv 132).program ++ high ++
          [.CCX (StairCodec.outAt (StairCodec.highDecoder Lv 132) 0 Lv.z) (StairCodec.outAt (StairCodec.lowDecoder Lv 132) 0 Lv.z) Lv.z]) = 0 := by
        simp [measurementCount_append, hlm, hhigh_mc, measurementCount]
      rw [hmc_init, List.take_zero, List.drop_zero]
      congr 1
      rw [run_append, run_append]
      simp only [measurementCount_append, hlm, hhigh_mc, measurementCount, Nat.add_zero, List.take_zero, List.drop_zero]
      have hhi' : run high [] (run (StairCodec.lowDecoder Lv 132).program [] s0) =
          run (StairCodec.highDecoder Lv 132).program [] (run (StairCodec.lowDecoder Lv 132).program [] s0) := hhi_run
      rw [hhi']
      simp only [decInit, run_append, measurementCount_append, hlm, hhm, measurementCount, Nat.add_zero, List.take_zero, List.drop_zero]
    have hsw114 := unpackSweepOpt_correct Lv 132 u v sigma hd hvn 114 0 (by decide)
      (StairCodec.initialUnpackSweepState 132 (u - sigma.toNat) v) (run decInit [] s0) m hinv0 hinit.2
    have hinv114 := StairCodec.unpackSweepRun_invariant 132 u v sigma 0 114 hd (by decide)
      (StairCodec.initialUnpackSweepState 132 (u - sigma.toNat) v) hinv0
    rw [Nat.zero_add] at hinv114
    rw [← hpPre_eq_114] at hsw114
    have hstep_s0 : run (unpackStep132_114_GF2 L) m114 (run pPre114 m s0) =
        run (unpackStepOpt L 132 114) m114 (run pPre114 m s0) :=
      unpackStep132_114_GF2_run Lv u v sigma hd hvn _ (run pPre114 m s0) m114 hinv114 hsw114.2
    -- Transfer from `run pPre114 m s0` to `mid114` by `decSites` agreement!
    have hAg114 : ∀ q ∈ decSites L 132, mid114.basis q = (run pPre114 m s0).basis q := by
      intro q hq
      have hne : q ≠ fU := fun e => hfU (e ▸ hq)
      rw [hmid114_eq]
      simp only [setWire, writeBit, Function.update, hne, ↓reduceIte]
      by_cases hp : q ∈ wires pPre114
      · exact (Arithmetic.run_local_increment pPre114 s s0 m
          (fun w hw => (by simp [s0, hC_out w (List.mem_toFinset.mp (hpPre114_sub hw))] : s0.basis w = s.basis w).symm)).2 q hp
      · rw [run_preserves_outside pPre114 m s q hp, run_preserves_outside pPre114 m s0 q hp]
        simp [s0, hC_out q hq]
    have hstep_old_sub : wires (unpackStepOpt L 132 114) ⊆ (decSites L 132).toFinset := by
      intro q hq
      have hsw : q ∈ wires (unpackDecOpt L 132) := by
        rw [unpackDecOpt.eq_def, unpackDecOptWithHigh.eq_def, unpackSweepPrefixOptWithHigh.eq_def]
        have hsp : (List.range 130).flatMap (unpackStepOpt L 132) =
            unpackSweepOpt L 132 0 114 ++ (unpackStepOpt L 132 114 ++ unpackSweepOpt L 132 115 15) := by
          rw [List.range_eq_range', ← unpackSweepOpt_eq_range L 132 0 130]
          simpa using unpackSweepOpt_split L 132 114 16 0
        dsimp only; rw [hsp]; simp only [wires_append, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hq))))
      exact unpackDecOpt_wires_sub L 132 (by decide) hsw
    have h1 := Arithmetic.run_local_increment (unpackStep132_114_GF2 L) mid114 (run pPre114 m s0) m114
      (fun q hq => hAg114 q (List.mem_toFinset.mp (unpackStep132_114_GF2_wires_sub L hq)))
    have h2 := Arithmetic.run_local_increment (unpackStepOpt L 132 114) mid114 (run pPre114 m s0) m114
      (fun q hq => hAg114 q (List.mem_toFinset.mp (hstep_old_sub hq)))
    apply State.extensionality
    · have hp1 := h1.1; have hp2 := h2.1
      rw [hstep_s0] at hp1
      have hxor : ∀ a b c : Bool, (a ^^ c) = (b ^^ c) → a = b := by decide
      exact hxor _ _ _ (hp1.trans hp2.symm)
    · funext q
      by_cases hq : q ∈ decSites L 132
      · by_cases hp : q ∈ wires (unpackStep132_114_GF2 L)
        · by_cases ho : q ∈ wires (unpackStepOpt L 132 114)
          · rw [h1.2 q hp, h2.2 q ho, hstep_s0]
          · rw [h1.2 q hp, run_preserves_outside (unpackStepOpt L 132 114) m114 mid114 q ho, hstep_s0,
                run_preserves_outside (unpackStepOpt L 132 114) m114 _ q ho, hAg114 q hq]
        · by_cases ho : q ∈ wires (unpackStepOpt L 132 114)
          · rw [run_preserves_outside (unpackStep132_114_GF2 L) m114 mid114 q hp, h2.2 q ho, ← hstep_s0,
                run_preserves_outside (unpackStep132_114_GF2 L) m114 _ q hp, hAg114 q hq]
          · rw [run_preserves_outside (unpackStep132_114_GF2 L) m114 mid114 q hp,
                run_preserves_outside (unpackStepOpt L 132 114) m114 mid114 q ho]
      · have hp : q ∉ wires (unpackStep132_114_GF2 L) := fun h => hq (List.mem_toFinset.mp (unpackStep132_114_GF2_wires_sub L h))
        have ho : q ∉ wires (unpackStepOpt L 132 114) := fun h => hq (List.mem_toFinset.mp (hstep_old_sub h))
        rw [run_preserves_outside (unpackStep132_114_GF2 L) m114 mid114 q hp,
            run_preserves_outside (unpackStepOpt L 132 114) m114 mid114 q ho]
  rw [h114_eq]

theorem unpackDecFused132_physical (L : StairCodec.Layout) (high toggle : Program)
    (hnd : (decSites L 132).Nodup)
    (hp : GatePhysical (unpackDecOptWithHigh L 132 high)) (ht : GatePhysical toggle) :
    GatePhysical (unpackDecFused132 L 74 high toggle) := by
  have hkind : W4_ShadowCodec.findCutKind 132 114 = 0 := by decide
  have hstep_eq : unpackStepOpt L 132 114 =
      [.CCX (StairCodec.outAt (StairCodec.highDecoder L 132) 7 L.z) (StairCodec.outAt (StairCodec.lowDecoder L 132) 3 L.z) L.t] ++
      (StairCodec.unpackStep L 132 114).tail := by
    unfold unpackStepOpt; rw [hkind]; rfl
  have hhi_split : unpackDecHi L 132 74 =
      unpackSweepOpt L 132 73 41 ++ unpackStepOpt L 132 114 ++
      unpackSweepOpt L 132 115 15 ++ StairCodec.unpackLastStep L 132 ++ unpackCleanupNoX L 132 := by
    unfold unpackDecHi
    have h1 : unpackSweepOpt L 132 73 57 = unpackSweepOpt L 132 73 41 ++ unpackSweepOpt L 132 114 16 := by
      simpa using unpackSweepOpt_split L 132 41 16 73
    have h2 : unpackSweepOpt L 132 114 16 = unpackStepOpt L 132 114 ++ unpackSweepOpt L 132 115 15 := rfl
    rw [show 132 - 1 - 74 = 57 by decide, show 74 - 1 = 73 by decide, h1, h2]
    simp only [List.append_assoc]
  rw [unpackDecOptWithHigh_eq_lo_hi L 132 74 high (by decide) (by decide), hhi_split, hstep_eq] at hp
  simp only [gatePhysical_append] at hp
  obtain ⟨hHne, hLne⟩ := outAt_ne_t_132 (virtLayout L 132) (virtLayout_nodup L 132 hnd)
  have hfront : GatePhysical
      [.X L.t,
       .CX (StairCodec.outAt (StairCodec.highDecoder L 132) 7 L.z) L.t,
       .CX (StairCodec.outAt (StairCodec.lowDecoder L 132) 0 L.z) L.t,
       .CX (StairCodec.outAt (StairCodec.lowDecoder L 132) 1 L.z) L.t,
       .CX (StairCodec.outAt (StairCodec.lowDecoder L 132) 2 L.z) L.t,
       .CX (StairCodec.outAt (StairCodec.lowDecoder L 132) 3 L.z) L.t] := by
    simp only [GatePhysical, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, PhysicalInstr, ProperGate]
    exact ⟨trivial, hHne 7, hLne 0, hLne 1, hLne 2, hLne 3⟩
  unfold unpackDecFused132 unpackDecHi132_GF2 unpackStep132_114_GF2
  rw [show 74 - 1 = 73 by decide, show 114 - 73 = 41 by decide, show 130 - 115 = 15 by decide]
  simp only [gatePhysical_append]
  exact ⟨⟨hp.1, ht⟩, ⟨⟨⟨⟨hp.2.1.1.1.1, ⟨hfront, hp.2.1.1.1.2.2⟩⟩, hp.2.1.1.2⟩, hp.2.1.2⟩, hp.2.2⟩⟩

/-! ## Part B: Concrete Checkpoint Bodies (`380, 410, 425, 450`) -/

open W4_Q1518_ShadowBridge W4_Q1518_ShadowSpec W4_Q1518_ShadowCodec450

private def S62_lit : List Wire := [466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 2425]
private def D62_lit : List Wire := [1051, 1056, 1061, 1066, 1071, 1076, 1081, 1086, 1091, 1096, 1101, 1106, 1111, 1116, 1750, 1747, 1745, 1742, 1740, 1737, 1735, 1732, 1730, 1727, 1725, 1722, 1181, 1186, 1191, 1196, 1201, 1206, 1211, 1216, 1221, 1226, 1231, 1236, 1241, 1246, 1251, 1256, 1261, 1266, 1271, 1276, 1281, 1286, 1291, 1296, 1812, 1807, 1802, 1797, 1792, 1787, 1782, 1777, 1772, 1767, 1762, 1757]
private def A6_lit : List Wire := [1619, 1618, 1616, 1614, 1613, 1611]
private def C44_lit : List Wire := [1053, 1058, 1063, 1068, 1073, 1078, 1083, 1088, 1093, 1098, 1103, 1108, 1113, 1118, 1720, 1717, 1715, 1712, 1710, 1707, 1705, 1702, 1700, 1697, 1695, 1692, 1183, 1188, 1193, 1198, 1203, 1208, 1213, 1218, 1223, 1228, 1233, 1238, 1243, 1248, 1253]
private def C6_lit : List Wire := [1053, 1058, 1063, 1068, 1073, 1078]
private def decWorkNoA_lit : List Wire := [1053, 1058, 1063, 1068, 1073, 1078, 1083, 1088, 1093, 1098, 1103, 1108, 1113, 1118, 1720, 1717, 1715, 1712, 1710, 1707, 1705, 1702, 1700, 1697, 1695, 1692, 1183, 1188]
private def unrelFlat_lit : List Wire := [526, 1757, 466, 1051, 467, 1056, 468, 1061, 469, 1066, 470, 1071, 471, 1076, 472, 1081, 473, 1086, 474, 1091, 475, 1096, 476, 1101, 477, 1106, 478, 1111, 479, 1116, 480, 1750, 481, 1747, 482, 1745, 483, 1742, 484, 1740, 485, 1737, 486, 1735, 487, 1732, 488, 1730, 489, 1727, 490, 1725, 491, 1722, 492, 1181, 493, 1186, 494, 1191, 495, 1196, 496, 1201, 497, 1206, 498, 1211, 499, 1216, 500, 1221, 501, 1226, 502, 1231, 503, 1236, 504, 1241, 505, 1246, 506, 1251, 507, 1256, 508, 1261, 509, 1266, 510, 1271, 511, 1276, 512, 1281, 513, 1286, 514, 1291, 515, 1296, 516, 1812, 517, 1807, 518, 1802, 519, 1797, 520, 1792, 521, 1787, 522, 1782, 523, 1777, 524, 1772, 525, 1767]

private theorem S62_eq_lit : W4_ShadowCodec.reg layout450Q1518.S 62 = S62_lit := by
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
private theorem D62_eq_lit : W4_ShadowCodec.reg layout450Q1518.D 62 = D62_lit := by
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
private theorem A6_eq_lit : W4_ShadowCodec.reg layout450Q1518.A 6 = A6_lit := by
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
private theorem C44_eq_lit : W4_ShadowCodec.reg layout450Q1518.C (39 + 2) = C44_lit := by
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
private theorem C6_eq_lit : W4_ShadowCodec.reg layout450Q1518.C 6 = C6_lit := by
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
private theorem decWorkNoA_eq_lit :
    [codecLayout450.z, codecLayout450.t] ++ (StairCodec.lowDecoder codecLayout450 62).sites ++
      (StairCodec.highDecoder codecLayout450 62).sites = decWorkNoA_lit := by
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
private theorem unrelFlat_eq_lit : (unrelPairs62.flatMap fun p => [p.1, p.2]) = unrelFlat_lit := by
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
private theorem flags450_vals_local :
    flagF450 = 1278 ∧ flagU450 = 1283 ∧ flagN450 = 1288 := by
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

private theorem all_mem_of_lit {l1 l2 : List Wire} (h : l1.all (fun w => l2.contains w) = true) :
    ∀ q ∈ l1, q ∈ l2 := fun q hq => List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)

private theorem all_disj_of_lit {l1 l2 : List Wire} (h : l1.all (fun w => !(l2.contains w)) = true) :
    ∀ q ∈ l1, q ∉ l2 := fun q hq hm => by
  have hb := List.all_eq_true.mp h q hq
  rw [List.contains_iff_mem.mpr hm] at hb; cases hb

private theorem decWorkSites450_eq : decWorkSites codecLayout450 62 = A6_lit ++ decWorkNoA_lit := by
  have hA : StairCodec.reg codecLayout450.A (StairCodec.bitWidth 62) = A6_lit := by
    rw [show StairCodec.bitWidth 62 = 6 by decide, show codecLayout450.A = layout450Q1518.A by rw [codecLayout450.eq_def],
      ← shadow_reg_eq_codec_reg]; exact A6_eq_lit
  unfold decWorkSites
  rw [hA, List.append_assoc, List.append_assoc, ← List.append_assoc [codecLayout450.z, codecLayout450.t], decWorkNoA_eq_lit]

private theorem decWork_in_C_A_450 :
    (∀ q ∈ decWorkSites codecLayout450 62,
      q ∈ W4_ShadowCodec.reg layout450Q1518.A 6 ∨ q ∈ W4_ShadowCodec.reg layout450Q1518.C (39 + 2)) ∧
    (∀ q ∈ W4_ShadowCodec.reg layout450Q1518.C 6,
      q ∈ [codecLayout450.z, codecLayout450.t] ++ (StairCodec.lowDecoder codecLayout450 62).sites ++
        (StairCodec.highDecoder codecLayout450 62).sites) := by
  have h1 : ∀ q ∈ A6_lit ++ decWorkNoA_lit, q ∈ A6_lit ++ C44_lit := all_mem_of_lit (by decide +kernel)
  have h2 : ∀ q ∈ C6_lit, q ∈ decWorkNoA_lit := all_mem_of_lit (by decide +kernel)
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · rw [decWorkSites450_eq] at hq
    rw [A6_eq_lit, C44_eq_lit]; exact List.mem_append.mp (h1 q hq)
  · rw [C6_eq_lit] at hq; rw [decWorkNoA_eq_lit]; exact h2 q hq

private theorem parts450_sep :
    ∀ q ∈ W4_ShadowCodec.reg layout450Q1518.A 6 ++ W4_ShadowCodec.reg layout450Q1518.C (39 + 2),
      q ≠ flagF450 ∧ q ≠ flagU450 ∧ q ≠ flagN450 ∧
      q ∉ W4_ShadowCodec.reg layout450Q1518.S 62 ∧ q ∉ W4_ShadowCodec.reg layout450Q1518.D 62 := by
  have hd : ∀ q ∈ A6_lit ++ C44_lit, q ∉ ([1278, 1283, 1288] ++ S62_lit ++ D62_lit) :=
    all_disj_of_lit (by decide +kernel)
  intro q hq
  rw [A6_eq_lit, C44_eq_lit] at hq
  rw [flags450_vals_local.1, flags450_vals_local.2.1, flags450_vals_local.2.2, S62_eq_lit, D62_eq_lit]
  have h := hd q hq
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2, h.1.2, h.2⟩

private theorem rel62_omits_unrel :
    layout450Q1518.S 61 ∉ unrelPairs62.flatMap (fun p => [p.1, p.2]) ∧
    bSite62Eff 60 ∉ unrelPairs62.flatMap (fun p => [p.1, p.2]) := by
  have hS61 : layout450Q1518.S 61 = 2425 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  have hB60 : bSite62Eff 60 = 1762 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  rw [hS61, hB60, unrelFlat_eq_lit]
  decide +kernel

def pack380BodyG0_Z : Program :=
  shadowPackPreG0 layout380Aligned 132 73 flagU380 flagN380 ++
  packDecFused codecLayout380 132 74 (toggleCtrl flagF380 codecLayout380.z flagU380) ++
  relocate132

def unpack380BodyG0_Z : Program :=
  unrelocate132 ++
  unpackDecFused132 codecLayout380 74 (high132Program codecLayout380)
    (toggleCtrl flagF380 codecLayout380.z flagU380) ++
  W4_ShadowCodecBridge.shadowUnpackPostG0 layout380Aligned 132 73 flagU380 flagN380

def firstPack380Tail_Z : Program :=
  phaseBMove132Full ++ renameProgram StairPhysicalLayout.phaseRelabel pack380BodyG0_Z

def firstUnpack380Head_Z : Program :=
  renameProgram StairPhysicalLayout.phaseRelabel unpack380BodyG0_Z ++ phaseBReturn132Full

def pack410BodyG0_Z : Program :=
  shadowPack0bPreG0 layout410Aligned 102 58 flagF410 flagU410 flagN410 ++
  packDecFused codecLayout410 102 60 (toggleUncond codecLayout410.z flagU410) ++
  relocate102

def unpack410BodyG0_Z : Program :=
  unrelocate102 ++
  unpackDecFused codecLayout410 102 60 (high102Program codecLayout410)
    (toggleUncond codecLayout410.z flagU410) ++
  W4_ShadowCodecBridge.shadowUnpack0bPostG0 layout410Aligned 102 58 flagF410 flagU410 flagN410

def pack425BodyG0_Z : Program :=
  shadowPack0bPreG0 layout425Q1518 87 51 flagF425 flagU425 flagN425 ++
  packDecFused codecLayout425 87 53 (toggleUncond codecLayout425.z flagU425) ++
  relocate87Eff

def unpack425BodyG0_Z : Program :=
  unrelocate87Eff ++
  unpackDecFused codecLayout425 87 53 (StairCodec.highProgram codecLayout425 87)
    (toggleUncond codecLayout425.z flagU425) ++
  W4_ShadowCodecBridge.shadowUnpack0bPostG0 layout425Q1518 87 51 flagF425 flagU425 flagN425

def pack450BodyG0_Z : Program :=
  shadowPack0bPreG0 layout450Q1518 62 39 flagF450 flagU450 flagN450 ++
  packDecFused codecLayout450 62 41 (toggleUncond codecLayout450.z flagU450) ++
  relocate62Eff

def unpack450BodyG0_Z : Program :=
  unrelocate62Eff ++
  unpackDecFused codecLayout450 62 41 (StairCodec.highProgram codecLayout450 62)
    (toggleUncond codecLayout450.z flagU450) ++
  W4_ShadowCodecBridge.shadowUnpack0bPostG0 layout450Q1518 62 39 flagF450 flagU450 flagN450

/-! ### B.1 Exact Count Deltas (`-76 T, -78 M` across 14 sites!) -/

private def constGeGs : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, k => (if k % 2 = 0 then 3 else 13) + constGeGs n (k / 2)

private theorem constGeRec_counts : ∀ (A anc : List Wire) (K : Nat) (f3 f4 cur : Wire),
    A.length = anc.length →
    toffoliCount (W4_ShadowCodec.constGeRec A anc K f3 f4 cur) = A.length + 1 ∧
    measurementCount (W4_ShadowCodec.constGeRec A anc K f3 f4 cur) = A.length ∧
    f3 ∈ wires (W4_ShadowCodec.constGeRec A anc K f3 f4 cur) ∧
    f4 ∈ wires (W4_ShadowCodec.constGeRec A anc K f3 f4 cur) ∧
    Challenge.gateSlots (W4_ShadowCodec.constGeRec A anc K f3 f4 cur) = constGeGs A.length K
  | [], _, _, _, _, _, _ => by
      refine ⟨rfl, rfl, ?_, ?_, rfl⟩ <;> simp [W4_ShadowCodec.constGeRec, wires, Instr.wires]
  | a :: as, w :: ws, K, f3, f4, cur, hlen => by
      have ih := constGeRec_counts as ws (K / 2) f3 f4 w (by simpa using hlen)
      unfold W4_ShadowCodec.constGeRec
      split_ifs with h
      · simp only [toffoliCount_append, measurementCount_append, Challenge.gateSlots_append,
          wires_append, Finset.mem_union]
        refine ⟨by simp [toffoliCount, ih.1]; omega,
                by simp [measurementCount, ih.2.1],
                Or.inl (Or.inr ih.2.2.1),
                Or.inl (Or.inr ih.2.2.2.1),
                ?_⟩
        have h1 : Challenge.gateSlots [.CCX a cur w] = 1 := rfl
        have h2 : Challenge.gateSlots [.measureX w [] [.CZ a cur]] = 2 := rfl
        rw [h1, h2, ih.2.2.2.2]; simp only [List.length_cons, constGeGs, if_pos h]; omega
      · simp only [toffoliCount_append, measurementCount_append, Challenge.gateSlots_append,
          wires_append, Finset.mem_union]
        refine ⟨by simp [toffoliCount, ih.1]; omega,
                by simp [measurementCount, ih.2.1],
                Or.inl (Or.inr ih.2.2.1),
                Or.inl (Or.inr ih.2.2.2.1),
                ?_⟩
        have h1 : Challenge.gateSlots [.X a, .X cur, .CCX a cur w, .X w, .X cur, .X a] = 6 := rfl
        have h2 : Challenge.gateSlots [.X a, .X cur, .X w, .measureX w [] [.CZ a cur], .X cur, .X a] = 7 := rfl
        rw [h1, h2, ih.2.2.2.2]; simp only [List.length_cons, constGeGs, if_neg h]; omega
  | _ :: _, [], _, _, _, _, hlen => by simp at hlen

private theorem constGeUncondRec_counts : ∀ (A anc : List Wire) (K : Nat) (f4 cur : Wire),
    A.length = anc.length →
    toffoliCount (W4_ShadowCodecBridge.constGeUncondRec A anc K f4 cur) = A.length ∧
    measurementCount (W4_ShadowCodecBridge.constGeUncondRec A anc K f4 cur) = A.length ∧
    f4 ∈ wires (W4_ShadowCodecBridge.constGeUncondRec A anc K f4 cur) ∧
    Challenge.gateSlots (W4_ShadowCodecBridge.constGeUncondRec A anc K f4 cur) = constGeGs A.length K
  | [], _, _, _, _, _ => by
      refine ⟨rfl, rfl, ?_, rfl⟩; simp [W4_ShadowCodecBridge.constGeUncondRec, wires, Instr.wires]
  | a :: as, w :: ws, K, f4, cur, hlen => by
      have ih := constGeUncondRec_counts as ws (K / 2) f4 w (by simpa using hlen)
      unfold W4_ShadowCodecBridge.constGeUncondRec
      split_ifs with h
      · simp only [toffoliCount_append, measurementCount_append, Challenge.gateSlots_append,
          wires_append, Finset.mem_union]
        refine ⟨by simp [toffoliCount, ih.1]; omega,
                by simp [measurementCount, ih.2.1],
                Or.inl (Or.inr ih.2.2.1),
                ?_⟩
        have h1 : Challenge.gateSlots [.CCX a cur w] = 1 := rfl
        have h2 : Challenge.gateSlots [.measureX w [] [.CZ a cur]] = 2 := rfl
        rw [h1, h2, ih.2.2.2]; simp only [List.length_cons, constGeGs, if_pos h]; omega
      · simp only [toffoliCount_append, measurementCount_append, Challenge.gateSlots_append,
          wires_append, Finset.mem_union]
        refine ⟨by simp [toffoliCount, ih.1]; omega,
                by simp [measurementCount, ih.2.1],
                Or.inl (Or.inr ih.2.2.1),
                ?_⟩
        have h1 : Challenge.gateSlots [.X a, .X cur, .CCX a cur w, .X w, .X cur, .X a] = 6 := rfl
        have h2 : Challenge.gateSlots [.X a, .X cur, .X w, .measureX w [] [.CZ a cur], .X cur, .X a] = 7 := rfl
        rw [h1, h2, ih.2.2.2]; simp only [List.length_cons, constGeGs, if_neg h]; omega
  | _ :: _, [], _, _, _, hlen => by simp at hlen

private theorem constGe_380_info (L : W4_ShadowCodec.Layout) (f3 f4 : Wire) :
    toffoliCount (W4_ShadowCodec.constGeToggle L 132 73 f3 f4) = 7 ∧
    measurementCount (W4_ShadowCodec.constGeToggle L 132 73 f3 f4) = 6 ∧
    Challenge.gateSlots (W4_ShadowCodec.constGeToggle L 132 73 f3 f4) = 59 ∧
    f3 ∈ wires (W4_ShadowCodec.constGeToggle L 132 73 f3 f4) ∧
    f4 ∈ wires (W4_ShadowCodec.constGeToggle L 132 73 f3 f4) := by
  have hbw : W4_ShadowCodec.bitWidth 132 = 8 := by decide
  have heq : W4_ShadowCodec.constGeToggle L 132 73 f3 f4 =
      W4_ShadowCodec.constGeRec ((W4_ShadowCodec.reg L.A 8).drop 2) ((W4_ShadowCodec.reg L.C 8).drop 2) 45 f3 f4 (L.A 1) := by
    unfold W4_ShadowCodec.constGeToggle; rw [hbw]
    simp [W4_ShadowCodec.reg, List.range_succ_eq_map, W4_ShadowCodec.constGeSkip]
  rw [heq]
  have hr := constGeRec_counts ((W4_ShadowCodec.reg L.A 8).drop 2) ((W4_ShadowCodec.reg L.C 8).drop 2) 45 f3 f4 (L.A 1)
    (by simp [W4_ShadowCodec.reg])
  have hlen : ((W4_ShadowCodec.reg L.A 8).drop 2).length = 6 := by simp [W4_ShadowCodec.reg]
  rw [hlen] at hr
  exact ⟨hr.1, hr.2.1, hr.2.2.2.2, hr.2.2.1, hr.2.2.2.1⟩

private theorem constGe_410_info (L : W4_ShadowCodec.Layout) (f4 : Wire) :
    toffoliCount (W4_ShadowCodecBridge.constGeUncond L 102 58 f4) = 4 ∧
    measurementCount (W4_ShadowCodecBridge.constGeUncond L 102 58 f4) = 4 ∧
    Challenge.gateSlots (W4_ShadowCodecBridge.constGeUncond L 102 58 f4) = 23 ∧
    f4 ∈ wires (W4_ShadowCodecBridge.constGeUncond L 102 58 f4) := by
  have hbw : W4_ShadowCodec.bitWidth 102 = 7 := by decide
  have heq : W4_ShadowCodecBridge.constGeUncond L 102 58 f4 =
      W4_ShadowCodecBridge.constGeUncondRec ((W4_ShadowCodec.reg L.A 7).drop 3) ((W4_ShadowCodec.reg L.C 7).drop 3) 8 f4 (L.A 2) := by
    unfold W4_ShadowCodecBridge.constGeUncond; rw [hbw]
    simp [W4_ShadowCodec.reg, List.range_succ_eq_map, W4_ShadowCodecBridge.constGeUncondSkip]
  rw [heq]
  have hr := constGeUncondRec_counts ((W4_ShadowCodec.reg L.A 7).drop 3) ((W4_ShadowCodec.reg L.C 7).drop 3) 8 f4 (L.A 2)
    (by simp [W4_ShadowCodec.reg])
  have hlen : ((W4_ShadowCodec.reg L.A 7).drop 3).length = 4 := by simp [W4_ShadowCodec.reg]
  rw [hlen] at hr
  exact ⟨hr.1, hr.2.1, hr.2.2.2, hr.2.2.1⟩

private theorem constGe_425_info (L : W4_ShadowCodec.Layout) (f4 : Wire) :
    toffoliCount (W4_ShadowCodecBridge.constGeUncond L 87 51 f4) = 6 ∧
    measurementCount (W4_ShadowCodecBridge.constGeUncond L 87 51 f4) = 6 ∧
    Challenge.gateSlots (W4_ShadowCodecBridge.constGeUncond L 87 51 f4) = 49 ∧
    f4 ∈ wires (W4_ShadowCodecBridge.constGeUncond L 87 51 f4) := by
  have hbw : W4_ShadowCodec.bitWidth 87 = 7 := by decide
  have heq : W4_ShadowCodecBridge.constGeUncond L 87 51 f4 =
      W4_ShadowCodecBridge.constGeUncondRec ((W4_ShadowCodec.reg L.A 7).drop 1) ((W4_ShadowCodec.reg L.C 7).drop 1) 37 f4 (L.A 0) := by
    unfold W4_ShadowCodecBridge.constGeUncond; rw [hbw]
    simp [W4_ShadowCodec.reg, List.range_succ_eq_map, W4_ShadowCodecBridge.constGeUncondSkip]
  rw [heq]
  have hr := constGeUncondRec_counts ((W4_ShadowCodec.reg L.A 7).drop 1) ((W4_ShadowCodec.reg L.C 7).drop 1) 37 f4 (L.A 0)
    (by simp [W4_ShadowCodec.reg])
  have hlen : ((W4_ShadowCodec.reg L.A 7).drop 1).length = 6 := by simp [W4_ShadowCodec.reg]
  rw [hlen] at hr
  exact ⟨hr.1, hr.2.1, hr.2.2.2, hr.2.2.1⟩

private theorem constGe_450_info (L : W4_ShadowCodec.Layout) (f4 : Wire) :
    toffoliCount (W4_ShadowCodecBridge.constGeUncond L 62 39 f4) = 5 ∧
    measurementCount (W4_ShadowCodecBridge.constGeUncond L 62 39 f4) = 5 ∧
    Challenge.gateSlots (W4_ShadowCodecBridge.constGeUncond L 62 39 f4) = 46 ∧
    f4 ∈ wires (W4_ShadowCodecBridge.constGeUncond L 62 39 f4) := by
  have hbw : W4_ShadowCodec.bitWidth 62 = 6 := by decide
  have heq : W4_ShadowCodecBridge.constGeUncond L 62 39 f4 =
      W4_ShadowCodecBridge.constGeUncondRec ((W4_ShadowCodec.reg L.A 6).drop 1) ((W4_ShadowCodec.reg L.C 6).drop 1) 11 f4 (L.A 0) := by
    unfold W4_ShadowCodecBridge.constGeUncond; rw [hbw]
    simp [W4_ShadowCodec.reg, List.range_succ_eq_map, W4_ShadowCodecBridge.constGeUncondSkip]
  rw [heq]
  have hr := constGeUncondRec_counts ((W4_ShadowCodec.reg L.A 6).drop 1) ((W4_ShadowCodec.reg L.C 6).drop 1) 11 f4 (L.A 0)
    (by simp [W4_ShadowCodec.reg])
  have hlen : ((W4_ShadowCodec.reg L.A 6).drop 1).length = 5 := by simp [W4_ShadowCodec.reg]
  rw [hlen] at hr
  exact ⟨hr.1, hr.2.1, hr.2.2.2, hr.2.2.1⟩

private theorem constGe_exact_counts :
    (toffoliCount (W4_ShadowCodec.constGeToggle layout380Aligned 132 73 flagF380 flagU380) = 7 ∧
     measurementCount (W4_ShadowCodec.constGeToggle layout380Aligned 132 73 flagF380 flagU380) = 6 ∧
     Challenge.gateSlots (W4_ShadowCodec.constGeToggle layout380Aligned 132 73 flagF380 flagU380) = 59) ∧
    (toffoliCount (W4_ShadowCodecBridge.constGeUncond layout410Aligned 102 58 flagU410) = 4 ∧
     measurementCount (W4_ShadowCodecBridge.constGeUncond layout410Aligned 102 58 flagU410) = 4 ∧
     Challenge.gateSlots (W4_ShadowCodecBridge.constGeUncond layout410Aligned 102 58 flagU410) = 23) ∧
    (toffoliCount (W4_ShadowCodecBridge.constGeUncond layout425Q1518 87 51 flagU425) = 6 ∧
     measurementCount (W4_ShadowCodecBridge.constGeUncond layout425Q1518 87 51 flagU425) = 6 ∧
     Challenge.gateSlots (W4_ShadowCodecBridge.constGeUncond layout425Q1518 87 51 flagU425) = 49) ∧
    (toffoliCount (W4_ShadowCodecBridge.constGeUncond layout450Q1518 62 39 flagU450) = 5 ∧
     measurementCount (W4_ShadowCodecBridge.constGeUncond layout450Q1518 62 39 flagU450) = 5 ∧
     Challenge.gateSlots (W4_ShadowCodecBridge.constGeUncond layout450Q1518 62 39 flagU450) = 46) :=
  ⟨⟨(constGe_380_info _ _ _).1, (constGe_380_info _ _ _).2.1, (constGe_380_info _ _ _).2.2.1⟩,
   ⟨(constGe_410_info _ _).1, (constGe_410_info _ _).2.1, (constGe_410_info _ _).2.2.1⟩,
   ⟨(constGe_425_info _ _).1, (constGe_425_info _ _).2.1, (constGe_425_info _ _).2.2.1⟩,
   ⟨(constGe_450_info _ _).1, (constGe_450_info _ _).2.1, (constGe_450_info _ _).2.2.1⟩⟩

private theorem toggleCtrl_counts (a b c : Wire) :
    toffoliCount (toggleCtrl a b c) = 1 ∧ measurementCount (toggleCtrl a b c) = 0 ∧
    Challenge.gateSlots (toggleCtrl a b c) = 2 := ⟨rfl, rfl, rfl⟩

private theorem toggleUncond_counts (a b : Wire) :
    toffoliCount (toggleUncond a b) = 0 ∧ measurementCount (toggleUncond a b) = 0 ∧
    Challenge.gateSlots (toggleUncond a b) = 2 := ⟨rfl, rfl, rfl⟩

private theorem add_mid_eq {a b c d e f k : Nat} (h1 : b = d + e) (h2 : e + k = f) :
    a + b + c + k = a + d + f + c := by omega

private theorem add_mid_eq_sub1 {a b c d e f k : Nat} (h1 : b + 1 = d + e) (h2 : e + k = f + 1) :
    a + b + c + k = a + f + d + c := by omega

private theorem add_mid_eq_u {a b c d e f k : Nat} (h1 : b = d + e) (h2 : e + k = f) :
    a + b + c + k = a + f + d + c := by omega

theorem pack380BodyG0_Z_counts :
    toffoliCount pack380BodyG0_Z + 6 = toffoliCount pack380BodyG0 ∧
    measurementCount pack380BodyG0_Z + 6 = measurementCount pack380BodyG0 ∧
    Challenge.gateSlots pack380BodyG0_Z + 57 = Challenge.gateSlots pack380BodyG0 := by
  have hc := packDecFused_counts codecLayout380 132 74 (toggleCtrl flagF380 codecLayout380.z flagU380)
  have ht := toggleCtrl_counts flagF380 codecLayout380.z flagU380
  have hg := constGe_exact_counts.1
  rw [pack380BodyG0_Z.eq_def, pack380BodyG0.eq_def]
  simp only [toffoliCount_append, measurementCount_append, Challenge.gateSlots_append]
  refine ⟨?_, ?_, ?_⟩
  · apply add_mid_eq hc.1; rw [ht.1, hg.1]
  · apply add_mid_eq hc.2.1; rw [ht.2.1, hg.2.1]
  · apply add_mid_eq hc.2.2; rw [ht.2.2, hg.2.2]

theorem unpack380BodyG0_Z_counts :
    toffoliCount unpack380BodyG0_Z + 7 = toffoliCount unpack380BodyG0_S ∧
    measurementCount unpack380BodyG0_Z + 6 = measurementCount unpack380BodyG0_S ∧
    Challenge.gateSlots unpack380BodyG0_Z + 52 = Challenge.gateSlots unpack380BodyG0_S := by
  have hc := unpackDecFused132_counts codecLayout380 (high132Program codecLayout380)
    (toggleCtrl flagF380 codecLayout380.z flagU380)
  have ht := toggleCtrl_counts flagF380 codecLayout380.z flagU380
  have hg := constGe_exact_counts.1
  rw [unpack380BodyG0_Z.eq_def, unpack380BodyG0_S.eq_def]
  simp only [toffoliCount_append, measurementCount_append, Challenge.gateSlots_append]
  have hgs : ∀ a b c d e f : Nat, b = d + e + 5 → e = 2 → f = 59 → a + b + c + 52 = a + f + d + c := by omega
  refine ⟨?_, ?_, ?_⟩
  · apply add_mid_eq_sub1 hc.1; rw [ht.1, hg.1]
  · apply add_mid_eq_u hc.2.1; rw [ht.2.1, hg.2.1]
  · exact hgs _ _ _ _ _ _ hc.2.2 ht.2.2 hg.2.2

theorem pack410BodyG0_Z_counts :
    toffoliCount pack410BodyG0_Z + 4 = toffoliCount pack410BodyG0 ∧
    measurementCount pack410BodyG0_Z + 4 = measurementCount pack410BodyG0 ∧
    Challenge.gateSlots pack410BodyG0_Z + 21 = Challenge.gateSlots pack410BodyG0 := by
  have hc := packDecFused_counts codecLayout410 102 60 (toggleUncond codecLayout410.z flagU410)
  have ht := toggleUncond_counts codecLayout410.z flagU410
  have hg := constGe_exact_counts.2.1
  rw [pack410BodyG0_Z.eq_def, pack410BodyG0.eq_def]
  simp only [toffoliCount_append, measurementCount_append, Challenge.gateSlots_append]
  refine ⟨?_, ?_, ?_⟩
  · apply add_mid_eq hc.1; rw [ht.1, hg.1]
  · apply add_mid_eq hc.2.1; rw [ht.2.1, hg.2.1]
  · apply add_mid_eq hc.2.2; rw [ht.2.2, hg.2.2]

theorem unpack410BodyG0_Z_counts :
    toffoliCount unpack410BodyG0_Z + 4 = toffoliCount unpack410BodyG0_S ∧
    measurementCount unpack410BodyG0_Z + 4 = measurementCount unpack410BodyG0_S ∧
    Challenge.gateSlots unpack410BodyG0_Z + 21 = Challenge.gateSlots unpack410BodyG0_S := by
  have hc := unpackDecFused_counts codecLayout410 102 60 (high102Program codecLayout410)
    (toggleUncond codecLayout410.z flagU410) (by decide) (by decide)
  have ht := toggleUncond_counts codecLayout410.z flagU410
  have hg := constGe_exact_counts.2.1
  rw [unpack410BodyG0_Z.eq_def, unpack410BodyG0_S.eq_def]
  simp only [toffoliCount_append, measurementCount_append, Challenge.gateSlots_append]
  refine ⟨?_, ?_, ?_⟩
  · apply add_mid_eq_u hc.1; rw [ht.1, hg.1]
  · apply add_mid_eq_u hc.2.1; rw [ht.2.1, hg.2.1]
  · apply add_mid_eq_u hc.2.2; rw [ht.2.2, hg.2.2]

theorem pack425BodyG0_Z_counts :
    toffoliCount pack425BodyG0_Z + 6 = toffoliCount pack425BodyG0 ∧
    measurementCount pack425BodyG0_Z + 6 = measurementCount pack425BodyG0 ∧
    Challenge.gateSlots pack425BodyG0_Z + 47 = Challenge.gateSlots pack425BodyG0 := by
  have hc := packDecFused_counts codecLayout425 87 53 (toggleUncond codecLayout425.z flagU425)
  have ht := toggleUncond_counts codecLayout425.z flagU425
  have hg := constGe_exact_counts.2.2.1
  rw [pack425BodyG0_Z.eq_def, pack425BodyG0.eq_def]
  simp only [toffoliCount_append, measurementCount_append, Challenge.gateSlots_append]
  refine ⟨?_, ?_, ?_⟩
  · apply add_mid_eq hc.1; rw [ht.1, hg.1]
  · apply add_mid_eq hc.2.1; rw [ht.2.1, hg.2.1]
  · apply add_mid_eq hc.2.2; rw [ht.2.2, hg.2.2]

theorem unpack425BodyG0_Z_counts :
    toffoliCount unpack425BodyG0_Z + 6 = toffoliCount unpack425BodyG0 ∧
    measurementCount unpack425BodyG0_Z + 6 = measurementCount unpack425BodyG0 ∧
    Challenge.gateSlots unpack425BodyG0_Z + 47 = Challenge.gateSlots unpack425BodyG0 := by
  have hc := unpackDecFused_counts codecLayout425 87 53 (StairCodec.highProgram codecLayout425 87)
    (toggleUncond codecLayout425.z flagU425) (by decide) (by decide)
  have ht := toggleUncond_counts codecLayout425.z flagU425
  have hg := constGe_exact_counts.2.2.1
  rw [unpack425BodyG0_Z.eq_def, unpack425BodyG0.eq_def, unpackDecOpt.eq_def]
  simp only [toffoliCount_append, measurementCount_append, Challenge.gateSlots_append]
  refine ⟨?_, ?_, ?_⟩
  · apply add_mid_eq_u hc.1; rw [ht.1, hg.1]
  · apply add_mid_eq_u hc.2.1; rw [ht.2.1, hg.2.1]
  · apply add_mid_eq_u hc.2.2; rw [ht.2.2, hg.2.2]

theorem pack450BodyG0_Z_counts :
    toffoliCount pack450BodyG0_Z + 5 = toffoliCount pack450BodyG0 ∧
    measurementCount pack450BodyG0_Z + 5 = measurementCount pack450BodyG0 ∧
    Challenge.gateSlots pack450BodyG0_Z + 44 = Challenge.gateSlots pack450BodyG0 := by
  have hc := packDecFused_counts codecLayout450 62 41 (toggleUncond codecLayout450.z flagU450)
  have ht := toggleUncond_counts codecLayout450.z flagU450
  have hg := constGe_exact_counts.2.2.2
  rw [pack450BodyG0_Z.eq_def, pack450BodyG0.eq_def]
  simp only [toffoliCount_append, measurementCount_append, Challenge.gateSlots_append]
  refine ⟨?_, ?_, ?_⟩
  · apply add_mid_eq hc.1; rw [ht.1, hg.1]
  · apply add_mid_eq hc.2.1; rw [ht.2.1, hg.2.1]
  · apply add_mid_eq hc.2.2; rw [ht.2.2, hg.2.2]

theorem unpack450BodyG0_Z_counts :
    toffoliCount unpack450BodyG0_Z + 5 = toffoliCount unpack450BodyG0 ∧
    measurementCount unpack450BodyG0_Z + 5 = measurementCount unpack450BodyG0 ∧
    Challenge.gateSlots unpack450BodyG0_Z + 44 = Challenge.gateSlots unpack450BodyG0 := by
  have hc := unpackDecFused_counts codecLayout450 62 41 (StairCodec.highProgram codecLayout450 62)
    (toggleUncond codecLayout450.z flagU450) (by decide) (by decide)
  have ht := toggleUncond_counts codecLayout450.z flagU450
  have hg := constGe_exact_counts.2.2.2
  rw [unpack450BodyG0_Z.eq_def, unpack450BodyG0.eq_def, unpackDecOpt.eq_def]
  simp only [toffoliCount_append, measurementCount_append, Challenge.gateSlots_append]
  refine ⟨?_, ?_, ?_⟩
  · apply add_mid_eq_u hc.1; rw [ht.1, hg.1]
  · apply add_mid_eq_u hc.2.1; rw [ht.2.1, hg.2.1]
  · apply add_mid_eq_u hc.2.2; rw [ht.2.2, hg.2.2]

/-! ### B.2 Wire Inclusion (`wires newBody ⊆ wires oldBody`) & `GatePhysical` -/

private theorem z_mem_packDec (L : StairCodec.Layout) (B : Nat) : L.z ∈ wires (packDec L B) := by
  unfold packDec; simp [wires_append, wires, Instr.wires]

private theorem z_mem_unpackDec (L : StairCodec.Layout) (B : Nat) (high : Program) :
    L.z ∈ wires (unpackDecOptWithHigh L B high) := by
  unfold unpackDecOptWithHigh unpackSweepPrefixOptWithHigh
  simp only [wires_append, Finset.mem_union]
  left; left; left; right; simp [wires, Instr.wires]

private theorem constGe_flag_mems :
    (flagF380 ∈ wires (W4_ShadowCodec.constGeToggle layout380Aligned 132 73 flagF380 flagU380) ∧
     flagU380 ∈ wires (W4_ShadowCodec.constGeToggle layout380Aligned 132 73 flagF380 flagU380)) ∧
    flagU410 ∈ wires (W4_ShadowCodecBridge.constGeUncond layout410Aligned 102 58 flagU410) ∧
    flagU425 ∈ wires (W4_ShadowCodecBridge.constGeUncond layout425Q1518 87 51 flagU425) ∧
    flagU450 ∈ wires (W4_ShadowCodecBridge.constGeUncond layout450Q1518 62 39 flagU450) :=
  ⟨⟨(constGe_380_info _ _ _).2.2.2.1, (constGe_380_info _ _ _).2.2.2.2⟩,
   (constGe_410_info _ _).2.2.2, (constGe_425_info _ _).2.2.2, (constGe_450_info _ _).2.2.2⟩

theorem pack380BodyG0_Z_wires_sub : wires pack380BodyG0_Z ⊆ wires pack380BodyG0 := by
  intro q hq
  rw [pack380BodyG0_Z.eq_def] at hq; rw [pack380BodyG0.eq_def]
  simp only [wires_append, packDecFused_wires, Finset.mem_union] at hq ⊢
  rcases hq with (hpre | (hdec | htog)) | hrel
  · exact Or.inl (Or.inl (Or.inl hpre))
  · exact Or.inl (Or.inl (Or.inr hdec))
  · simp only [toggleCtrl, wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc] at htog
    rcases htog with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inr constGe_flag_mems.1.1)
    · exact Or.inl (Or.inl (Or.inr (z_mem_packDec codecLayout380 132)))
    · exact Or.inl (Or.inr constGe_flag_mems.1.2)
    · exact Or.inl (Or.inr constGe_flag_mems.1.1)
    · exact Or.inl (Or.inr constGe_flag_mems.1.2)
  · exact Or.inr hrel

theorem pack410BodyG0_Z_wires_sub : wires pack410BodyG0_Z ⊆ wires pack410BodyG0 := by
  intro q hq
  rw [pack410BodyG0_Z.eq_def] at hq; rw [pack410BodyG0.eq_def]
  simp only [wires_append, packDecFused_wires, Finset.mem_union] at hq ⊢
  rcases hq with (hpre | (hdec | htog)) | hrel
  · exact Or.inl (Or.inl (Or.inl hpre))
  · exact Or.inl (Or.inl (Or.inr hdec))
  · simp only [toggleUncond, wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc] at htog
    rcases htog with rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inr (z_mem_packDec codecLayout410 102)))
    · exact Or.inl (Or.inr constGe_flag_mems.2.1)
    · exact Or.inl (Or.inr constGe_flag_mems.2.1)
  · exact Or.inr hrel

theorem pack425BodyG0_Z_wires_sub : wires pack425BodyG0_Z ⊆ wires pack425BodyG0 := by
  intro q hq
  rw [pack425BodyG0_Z.eq_def] at hq; rw [pack425BodyG0.eq_def]
  simp only [wires_append, packDecFused_wires, Finset.mem_union] at hq ⊢
  rcases hq with (hpre | (hdec | htog)) | hrel
  · exact Or.inl (Or.inl (Or.inl hpre))
  · exact Or.inl (Or.inl (Or.inr hdec))
  · simp only [toggleUncond, wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc] at htog
    rcases htog with rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inr (z_mem_packDec codecLayout425 87)))
    · exact Or.inl (Or.inr constGe_flag_mems.2.2.1)
    · exact Or.inl (Or.inr constGe_flag_mems.2.2.1)
  · exact Or.inr hrel

theorem pack450BodyG0_Z_wires_sub : wires pack450BodyG0_Z ⊆ wires pack450BodyG0 := by
  intro q hq
  rw [pack450BodyG0_Z.eq_def] at hq; rw [pack450BodyG0.eq_def]
  simp only [wires_append, packDecFused_wires, Finset.mem_union] at hq ⊢
  rcases hq with (hpre | (hdec | htog)) | hrel
  · exact Or.inl (Or.inl (Or.inl hpre))
  · exact Or.inl (Or.inl (Or.inr hdec))
  · simp only [toggleUncond, wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc] at htog
    rcases htog with rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inr (z_mem_packDec codecLayout450 62)))
    · exact Or.inl (Or.inr constGe_flag_mems.2.2.2)
    · exact Or.inl (Or.inr constGe_flag_mems.2.2.2)
  · exact Or.inr hrel

private theorem mem_wires_flatMap {α : Type} {l : List α} {f : α → Program} {a : α} {q : Wire}
    (ha : a ∈ l) (hq : q ∈ wires (f a)) : q ∈ wires (l.flatMap f) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.flatMap_cons, wires_append, Finset.mem_union]
    rcases List.mem_cons.mp ha with rfl | hxs
    · exact Or.inl hq
    · exact Or.inr (ih hxs)

private theorem ld380_0123_mem_lowDec_gen (L : StairCodec.Layout) :
    StairCodec.outAt (StairCodec.lowDecoder L 132) 0 L.z ∈ wires (StairCodec.lowDecoder L 132).program ∧
    StairCodec.outAt (StairCodec.lowDecoder L 132) 1 L.z ∈ wires (StairCodec.lowDecoder L 132).program ∧
    StairCodec.outAt (StairCodec.lowDecoder L 132) 2 L.z ∈ wires (StairCodec.lowDecoder L 132).program ∧
    StairCodec.outAt (StairCodec.lowDecoder L 132) 3 L.z ∈ wires (StairCodec.lowDecoder L 132).program := by
  have hbw : StairCodec.bitWidth 132 = 8 := by decide
  have hbits : StairCodec.lowBits L 132 = [L.A 0, L.A 1, L.A 2, L.A 3] := by
    unfold StairCodec.lowBits; rw [hbw]; simp [StairCodec.reg, List.range_succ_eq_map]
  have h1 : (StairCodec.oneHot [L.A 3] L.lowWork).used = 1 ∧ (StairCodec.oneHot [L.A 3] L.lowWork).outputs.length = 2 := by
    rw [StairCodec.oneHot]; exact ⟨rfl, rfl⟩
  have h2 : (StairCodec.oneHot [L.A 2, L.A 3] L.lowWork).used = 5 ∧ (StairCodec.oneHot [L.A 2, L.A 3] L.lowWork).outputs.length = 4 := by
    rw [StairCodec.oneHot]; dsimp only; rw [h1.1, h1.2]
    have hL : (List.range 2).map (fun i => L.lowWork (1 + 2 + i)) = [L.lowWork 3, L.lowWork 4] := by simp [List.range_succ_eq_map]
    have hR : (List.range 2).map (fun i => L.lowWork (1 + i)) = [L.lowWork 1, L.lowWork 2] := by simp [List.range_succ_eq_map]
    rw [hL, hR]; exact ⟨rfl, rfl⟩
  have h3 : (StairCodec.oneHot [L.A 1, L.A 2, L.A 3] L.lowWork).used = 13 ∧ (StairCodec.oneHot [L.A 1, L.A 2, L.A 3] L.lowWork).outputs.length = 8 := by
    rw [StairCodec.oneHot]; dsimp only; rw [h2.1, h2.2]
    have hL : (List.range 4).map (fun i => L.lowWork (5 + 4 + i)) = [L.lowWork 9, L.lowWork 10, L.lowWork 11, L.lowWork 12] := by simp [List.range_succ_eq_map]
    have hR : (List.range 4).map (fun i => L.lowWork (5 + i)) = [L.lowWork 5, L.lowWork 6, L.lowWork 7, L.lowWork 8] := by simp [List.range_succ_eq_map]
    rw [hL, hR]; exact ⟨rfl, rfl⟩
  have hout :
      StairCodec.outAt (StairCodec.oneHot [L.A 0, L.A 1, L.A 2, L.A 3] L.lowWork) 0 L.z = L.lowWork 21 ∧
      StairCodec.outAt (StairCodec.oneHot [L.A 0, L.A 1, L.A 2, L.A 3] L.lowWork) 1 L.z = L.lowWork 13 ∧
      StairCodec.outAt (StairCodec.oneHot [L.A 0, L.A 1, L.A 2, L.A 3] L.lowWork) 2 L.z = L.lowWork 22 ∧
      StairCodec.outAt (StairCodec.oneHot [L.A 0, L.A 1, L.A 2, L.A 3] L.lowWork) 3 L.z = L.lowWork 14 := by
    unfold StairCodec.outAt
    rw [StairCodec.oneHot]; dsimp only; rw [h3.1, h3.2]
    have hL : (List.range 8).map (fun i => L.lowWork (13 + 8 + i)) =
        [L.lowWork 21, L.lowWork 22, L.lowWork 23, L.lowWork 24, L.lowWork 25, L.lowWork 26, L.lowWork 27, L.lowWork 28] := by
      simp [List.range_succ_eq_map]
    have hR : (List.range 8).map (fun i => L.lowWork (13 + i)) =
        [L.lowWork 13, L.lowWork 14, L.lowWork 15, L.lowWork 16, L.lowWork 17, L.lowWork 18, L.lowWork 19, L.lowWork 20] := by
      simp [List.range_succ_eq_map]
    rw [hL, hR]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hzero : ∀ i < 8,
      L.lowWork (21 + i) ∈ wires (StairCodec.oneHot [L.A 0, L.A 1, L.A 2, L.A 3] L.lowWork).program ∧
      L.lowWork (13 + i) ∈ wires (StairCodec.oneHot [L.A 0, L.A 1, L.A 2, L.A 3] L.lowWork).program := by
    intro i hi
    rw [StairCodec.oneHot]; dsimp only; rw [h3.1, h3.2]
    simp only [wires_append, Finset.mem_union]
    have hmem : ∀ q ∈ wires
        [.CX ((StairCodec.oneHot [L.A 1, L.A 2, L.A 3] L.lowWork).outputs.getD i (L.A 0)) (L.lowWork (21 + i)),
         .CX (L.lowWork (13 + i)) (L.lowWork (21 + i))],
        q ∈ wires ((List.range 8).flatMap (fun j =>
          [.CX ((StairCodec.oneHot [L.A 1, L.A 2, L.A 3] L.lowWork).outputs.getD j (L.A 0))
               (((List.range 8).map (fun k => L.lowWork (13 + 8 + k))).getD j (L.A 0)),
           .CX (((List.range 8).map (fun k => L.lowWork (13 + k))).getD j (L.A 0))
               (((List.range 8).map (fun k => L.lowWork (13 + 8 + k))).getD j (L.A 0))])) := by
      intro q hq
      refine mem_wires_flatMap (List.mem_range.mpr hi) ?_
      have hz : ((List.range 8).map (fun k => L.lowWork (13 + 8 + k))).getD i (L.A 0) = L.lowWork (21 + i) := by
        rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
      have ho : ((List.range 8).map (fun k => L.lowWork (13 + k))).getD i (L.A 0) = L.lowWork (13 + i) := by
        rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
      rw [hz, ho]; exact hq
    exact ⟨Or.inr (hmem _ (by simp [wires, Instr.wires])),
           Or.inr (hmem _ (by simp [wires, Instr.wires]))⟩
  unfold StairCodec.lowDecoder; rw [hbits, hout.1, hout.2.1, hout.2.2.1, hout.2.2.2]
  exact ⟨(hzero 0 (by decide)).1, (hzero 0 (by decide)).2,
         (hzero 1 (by decide)).1, (hzero 1 (by decide)).2⟩

theorem unpackDecFused132_wires_sub_old (L : StairCodec.Layout) (high toggle : Program) :
    wires (unpackDecFused132 L 74 high toggle) ⊆
      wires (unpackDecOptWithHigh L 132 high) ∪ wires toggle := by
  have hkind : W4_ShadowCodec.findCutKind 132 114 = 0 := by decide
  have hstep_eq : unpackStepOpt L 132 114 =
      [.CCX (StairCodec.outAt (StairCodec.highDecoder L 132) 7 L.z)
            (StairCodec.outAt (StairCodec.lowDecoder L 132) 3 L.z) L.t] ++
      (StairCodec.unpackStep L 132 114).tail := by
    unfold unpackStepOpt; rw [hkind]; rfl
  have hhi_split : unpackDecHi L 132 74 =
      unpackSweepOpt L 132 73 41 ++ unpackStepOpt L 132 114 ++
      unpackSweepOpt L 132 115 15 ++ StairCodec.unpackLastStep L 132 ++
      unpackCleanupNoX L 132 := by
    unfold unpackDecHi
    have h1 : unpackSweepOpt L 132 73 57 = unpackSweepOpt L 132 73 41 ++ unpackSweepOpt L 132 114 16 := by
      simpa using unpackSweepOpt_split L 132 41 16 73
    have h2 : unpackSweepOpt L 132 114 16 = unpackStepOpt L 132 114 ++ unpackSweepOpt L 132 115 15 := rfl
    rw [show 132 - 1 - 74 = 57 by decide, show 74 - 1 = 73 by decide, h1, h2]
    simp only [List.append_assoc]
  have hlo_mem : ∀ w ∈ wires (StairCodec.lowDecoder L 132).program,
      w ∈ wires (unpackDecLo L 132 74 high) := fun w hw => by
    unfold unpackDecLo; simp only [wires_append, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl hw))
  have hld := ld380_0123_mem_lowDec_gen L
  intro q hq
  rw [unpackDecOptWithHigh_eq_lo_hi L 132 74 high (by decide) (by decide), hhi_split, hstep_eq]
  rw [unpackDecFused132.eq_def, unpackDecHi132_GF2.eq_def, unpackStep132_114_GF2.eq_def] at hq
  rw [show 74 - 1 = 73 by decide, show 114 - 73 = 41 by decide, show 130 - 115 = 15 by decide] at hq
  simp only [wires_append, Finset.mem_union] at hq ⊢
  rcases hq with (hlo | htog) | ((((hs41 | (hF | hT)) | hs15) | hlast) | hcl)
  · exact Or.inl (Or.inl hlo)
  · exact Or.inr htog
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl hs41)))))
  · simp only [wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc] at hF
    rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by simp [wires, Instr.wires])))))))
    · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by simp [wires, Instr.wires])))))))
    · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by simp [wires, Instr.wires])))))))
    · exact Or.inl (Or.inl (hlo_mem _ hld.1))
    · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by simp [wires, Instr.wires])))))))
    · exact Or.inl (Or.inl (hlo_mem _ hld.2.1))
    · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by simp [wires, Instr.wires])))))))
    · exact Or.inl (Or.inl (hlo_mem _ hld.2.2.1))
    · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by simp [wires, Instr.wires])))))))
    · exact Or.inl (Or.inl (hlo_mem _ hld.2.2.2))
    · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by simp [wires, Instr.wires])))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr hT))))))
  · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr hs15))))
  · exact Or.inl (Or.inr (Or.inl (Or.inr hlast)))
  · exact Or.inl (Or.inr (Or.inr hcl))

theorem unpack380BodyG0_Z_wires_sub : wires unpack380BodyG0_Z ⊆ wires unpack380BodyG0_S := by
  intro q hq
  rw [unpack380BodyG0_Z.eq_def] at hq; rw [unpack380BodyG0_S.eq_def]
  simp only [wires_append, Finset.mem_union] at hq ⊢
  rcases hq with (hunrel | hdec) | hpost
  · exact Or.inl (Or.inl (Or.inl hunrel))
  · rcases Finset.mem_union.mp (unpackDecFused132_wires_sub_old codecLayout380 _ _ hdec) with hd | htog
    · exact Or.inl (Or.inr hd)
    · simp only [toggleCtrl, wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc] at htog
      rcases htog with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inr constGe_flag_mems.1.1))
      · exact Or.inl (Or.inr (z_mem_unpackDec codecLayout380 132 _))
      · exact Or.inl (Or.inl (Or.inr constGe_flag_mems.1.2))
      · exact Or.inl (Or.inl (Or.inr constGe_flag_mems.1.1))
      · exact Or.inl (Or.inl (Or.inr constGe_flag_mems.1.2))
  · exact Or.inr hpost

theorem unpack410BodyG0_Z_wires_sub : wires unpack410BodyG0_Z ⊆ wires unpack410BodyG0_S := by
  intro q hq
  rw [unpack410BodyG0_Z.eq_def] at hq; rw [unpack410BodyG0_S.eq_def]
  simp only [wires_append, unpackDecFused_wires codecLayout410 102 60 _ _ (by decide) (by decide), Finset.mem_union] at hq ⊢
  rcases hq with (hunrel | (hdec | htog)) | hpost
  · exact Or.inl (Or.inl (Or.inl hunrel))
  · exact Or.inl (Or.inr hdec)
  · simp only [toggleUncond, wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc] at htog
    rcases htog with rfl | rfl | rfl
    · exact Or.inl (Or.inr (z_mem_unpackDec codecLayout410 102 _))
    · exact Or.inl (Or.inl (Or.inr constGe_flag_mems.2.1))
    · exact Or.inl (Or.inl (Or.inr constGe_flag_mems.2.1))
  · exact Or.inr hpost

theorem unpack425BodyG0_Z_wires_sub : wires unpack425BodyG0_Z ⊆ wires unpack425BodyG0 := by
  intro q hq
  rw [unpack425BodyG0_Z.eq_def] at hq; rw [unpack425BodyG0.eq_def, unpackDecOpt.eq_def]
  simp only [wires_append, unpackDecFused_wires codecLayout425 87 53 _ _ (by decide) (by decide), Finset.mem_union] at hq ⊢
  rcases hq with (hunrel | (hdec | htog)) | hpost
  · exact Or.inl (Or.inl (Or.inl hunrel))
  · exact Or.inl (Or.inr hdec)
  · simp only [toggleUncond, wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc] at htog
    rcases htog with rfl | rfl | rfl
    · exact Or.inl (Or.inr (z_mem_unpackDec codecLayout425 87 _))
    · exact Or.inl (Or.inl (Or.inr constGe_flag_mems.2.2.1))
    · exact Or.inl (Or.inl (Or.inr constGe_flag_mems.2.2.1))
  · exact Or.inr hpost

theorem unpack450BodyG0_Z_wires_sub : wires unpack450BodyG0_Z ⊆ wires unpack450BodyG0 := by
  intro q hq
  rw [unpack450BodyG0_Z.eq_def] at hq; rw [unpack450BodyG0.eq_def, unpackDecOpt.eq_def]
  simp only [wires_append, unpackDecFused_wires codecLayout450 62 41 _ _ (by decide) (by decide), Finset.mem_union] at hq ⊢
  rcases hq with (hunrel | (hdec | htog)) | hpost
  · exact Or.inl (Or.inl (Or.inl hunrel))
  · exact Or.inl (Or.inr hdec)
  · simp only [toggleUncond, wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc] at htog
    rcases htog with rfl | rfl | rfl
    · exact Or.inl (Or.inr (z_mem_unpackDec codecLayout450 62 _))
    · exact Or.inl (Or.inl (Or.inr constGe_flag_mems.2.2.2))
    · exact Or.inl (Or.inl (Or.inr constGe_flag_mems.2.2.2))
  · exact Or.inr hpost

private def instrPhysB : Instr → Bool
  | .X _ => true
  | .CX a b => a != b
  | .CCX a b c => (a != c) && (b != c)
  | .measureX _ _ _ => true

private theorem gatePhysical_of_allB (P : Program) (h : P.all instrPhysB = true) : GatePhysical P := by
  intro g hg
  have hb := List.all_eq_true.mp h g hg
  cases g with
  | X _ => trivial
  | CX a b => exact bne_iff_ne.mp hb
  | CCX a b c =>
    simp only [instrPhysB, Bool.and_eq_true, bne_iff_ne] at hb
    exact hb
  | measureX _ _ _ => trivial

private theorem gatePhysical_rename_on {P : Program} {f : Wire → Wire} {n : Nat}
    (hp : GatePhysical P) (hw : wires P ⊆ Finset.range n)
    (hinj : ∀ a < n, ∀ b < n, f a = f b → a = b) :
    GatePhysical (renameProgram f P) := by
  intro g hg
  unfold renameProgram at hg
  rcases List.mem_map.mp hg with ⟨i, hi, rfl⟩
  have hpi := hp i hi
  have hsub : Instr.wires i ⊆ Finset.range n := fun q hq =>
    hw (by
      clear hg hp hpi hinj hw
      induction P with
      | nil => cases hi
      | cons a t ih =>
        simp only [wires, List.foldr_cons, Finset.mem_union]
        rcases List.mem_cons.mp hi with rfl | ht
        · exact Or.inl hq
        · exact Or.inr (ih ht))
  cases i with
  | X a => trivial
  | CX a b =>
    intro e
    have ha : a < n := Finset.mem_range.mp (hsub (by simp [Instr.wires]))
    have hb : b < n := Finset.mem_range.mp (hsub (by simp [Instr.wires]))
    exact hpi (hinj a ha b hb e)
  | CCX a b c =>
    have ha : a < n := Finset.mem_range.mp (hsub (by simp [Instr.wires]))
    have hb : b < n := Finset.mem_range.mp (hsub (by simp [Instr.wires]))
    have hc : c < n := Finset.mem_range.mp (hsub (by simp [Instr.wires]))
    exact ⟨fun e => hpi.1 (hinj a ha c hc e), fun e => hpi.2 (hinj b hb c hc e)⟩
  | measureX _ _ _ => trivial

private theorem toggle_physical_all :
    GatePhysical (toggleCtrl flagF380 codecLayout380.z flagU380) ∧
    GatePhysical (toggleUncond codecLayout410.z flagU410) ∧
    GatePhysical (toggleUncond codecLayout425.z flagU425) ∧
    GatePhysical (toggleUncond codecLayout450.z flagU450) := by
  have hz380 : codecLayout380.z ≠ flagU380 := fun e => by
    have hnd := decSites_disjoint_flags.1
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd
    exact hnd.2.1.2 (e ▸ by simp [decSites])
  have hf380 : flagF380 ≠ flagU380 := by decide
  have hz410 : codecLayout410.z ≠ flagU410 := fun e => by
    have hnd := decSites_disjoint_flags.2.1
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd
    exact hnd.2.1.2 (e ▸ by simp [decSites])
  have hz425 : codecLayout425.z ≠ flagU425 := fun e => by
    have hnd := decSites_disjoint_flags.2.2
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd
    exact hnd.2.1.2 (e ▸ by simp [decSites])
  have hz450 : codecLayout450.z ≠ flagU450 := fun e => by
    have hnd := sites450_nodup_and_good.2.2.1
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd
    exact hnd.2.1.2 (e ▸ by simp [decSites])
  simp only [toggleCtrl, toggleUncond, GatePhysical, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, PhysicalInstr, ProperGate]
  exact ⟨⟨⟨hf380, hz380⟩, hf380⟩, hz410, hz425, hz450⟩

private theorem high132Program_physical (L : StairCodec.Layout) (hnd : (decSites L 132).Nodup) :
    GatePhysical (high132Program L) := by
  have hdp : GatePhysical decoder132Pruned := gatePhysical_of_allB _ (by decide)
  have hdw : wires decoder132Pruned ⊆ Finset.range 33 := fun q hq =>
    Finset.mem_range.mpr (of_decide_eq_true (StairWireCheck.allSites_sound (fun w => decide (w < 33)) _ (by decide) q hq))
  have hvn := virtLayout_nodup L 132 hnd
  have hpool : StairCodec.reg (high132Map (virtLayout L 132)) 33 =
      (StairCodec.highDecoder (virtLayout L 132) 132).sites ++
        StairCodec.highBits (virtLayout L 132) 132 := by
    have h1 : StairCodec.highDecoder (virtLayout L 132) 132 =
        StairCodec.highDecoder { virtLayout L 132 with A := fun i => (virtLayout L 132).A (i + 1) } 87 := by
      unfold StairCodec.highDecoder StairCodec.highBits; rfl
    have h2 : StairCodec.highBits (virtLayout L 132) 132 =
        StairCodec.highBits { virtLayout L 132 with A := fun i => (virtLayout L 132).A (i + 1) } 87 := by
      unfold StairCodec.highBits; rfl
    rw [h1, h2]
    exact StairCodec.high87_pool { virtLayout L 132 with A := fun i => (virtLayout L 132).A (i + 1) }
  have hmap : high132Map (virtLayout L 132) = high132Map L := rfl
  have hreg : (StairCodec.reg (high132Map L) 33).Nodup := by
    rw [← hmap, hpool, List.nodup_append_comm]
    exact StairCodec.highDecoder_nodup _ 132 hvn
  exact gatePhysical_rename_on hdp hdw (fun a ha b hb e => by
    by_contra hne; exact StairCodec.reg_ne _ 33 a b hreg ha hb hne e)

private theorem high102Program_physical (L : StairCodec.Layout) (hnd : (decSites L 102).Nodup) :
    GatePhysical (high102Program L) := by
  have hdp : GatePhysical decoder102Pruned := gatePhysical_of_allB _ (by decide)
  have hdw : wires decoder102Pruned ⊆ Finset.range 33 := fun q hq =>
    Finset.mem_range.mpr (of_decide_eq_true (StairWireCheck.allSites_sound (fun w => decide (w < 33)) _ (by decide) q hq))
  have hvn := virtLayout_nodup L 102 hnd
  have hpool : StairCodec.reg (StairCodec.high87Map (virtLayout L 102)) 33 =
      (StairCodec.highDecoder (virtLayout L 102) 102).sites ++
        StairCodec.highBits (virtLayout L 102) 102 := by
    have h1 : StairCodec.highDecoder (virtLayout L 102) 102 =
        StairCodec.highDecoder (virtLayout L 102) 87 := by
      unfold StairCodec.highDecoder StairCodec.highBits; rfl
    have h2 : StairCodec.highBits (virtLayout L 102) 102 =
        StairCodec.highBits (virtLayout L 102) 87 := by
      unfold StairCodec.highBits; rfl
    rw [h1, h2]
    exact StairCodec.high87_pool _
  have hmap : StairCodec.high87Map (virtLayout L 102) = StairCodec.high87Map L := rfl
  have hreg : (StairCodec.reg (StairCodec.high87Map L) 33).Nodup := by
    rw [← hmap, hpool, List.nodup_append_comm]
    exact StairCodec.highDecoder_nodup _ 102 hvn
  exact gatePhysical_rename_on hdp hdw (fun a ha b hb e => by
    by_contra hne; exact StairCodec.reg_ne _ 33 a b hreg ha hb hne e)

theorem bodies_Z_physical :
    GatePhysical pack380BodyG0_Z ∧ GatePhysical unpack380BodyG0_Z ∧
    GatePhysical pack410BodyG0_Z ∧ GatePhysical unpack410BodyG0_Z ∧
    GatePhysical pack425BodyG0_Z ∧ GatePhysical unpack425BodyG0_Z ∧
    GatePhysical pack450BodyG0_Z ∧ GatePhysical unpack450BodyG0_Z := by
  have hcb := W4_Q1518_ShadowBridge.checkpoint_bodies_physical
  have hp380 : GatePhysical pack380BodyG0 := hcb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hu380 : GatePhysical unpack380BodyG0 := hcb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp410 : GatePhysical pack410BodyG0 := hcb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hu410 : GatePhysical unpack410BodyG0 := hcb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp425 : GatePhysical pack425BodyG0 := hcb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hu425 : GatePhysical unpack425BodyG0 := hcb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hp450 : GatePhysical pack450BodyG0 := by
    have h := W4_Q1518_ShadowCodec450Core.newDiv450Core_phys
    rw [W4_Q1518_ShadowCodec450Core.newDiv450Core.eq_def] at h
    rw [gatePhysical_append] at h
    exact h.2
  have hu450 : GatePhysical unpack450BodyG0 := by
    have h := W4_Q1518_ShadowCodec450Core.newMul450Core_phys
    rw [W4_Q1518_ShadowCodec450Core.newMul450Core.eq_def] at h
    rw [gatePhysical_append, gatePhysical_append] at h
    exact h.1.1
  have h132_phys : GatePhysical (high132Program codecLayout380) :=
    high132Program_physical codecLayout380 sites380_410_425_nodup_and_good.2.1
  have h102_phys : GatePhysical (high102Program codecLayout410) :=
    high102Program_physical codecLayout410 sites380_410_425_nodup_and_good.2.2.2.1
  rw [pack380BodyG0.eq_def] at hp380; rw [unpack380BodyG0.eq_def, unpackDecOpt.eq_def] at hu380
  rw [pack410BodyG0.eq_def] at hp410; rw [unpack410BodyG0.eq_def, unpackDecOpt.eq_def] at hu410
  rw [pack425BodyG0.eq_def] at hp425; rw [unpack425BodyG0.eq_def, unpackDecOpt.eq_def] at hu425
  rw [pack450BodyG0.eq_def] at hp450; rw [unpack450BodyG0.eq_def, unpackDecOpt.eq_def] at hu450
  simp only [gatePhysical_append] at hp380 hu380 hp410 hu410 hp425 hu425 hp450 hu450
  have hu380S_dec : GatePhysical (unpackDecOptWithHigh codecLayout380 132 (high132Program codecLayout380)) := by
    rw [unpackDecOptWithHigh.eq_def, unpackSweepPrefixOptWithHigh.eq_def] at hu380 ⊢
    simp only [gatePhysical_append] at hu380 ⊢
    exact ⟨⟨⟨⟨⟨hu380.1.2.1.1.1.1.1, h132_phys⟩, hu380.1.2.1.1.1.2⟩, hu380.1.2.1.1.2⟩, hu380.1.2.1.2⟩, hu380.1.2.2⟩
  have hu410S_dec : GatePhysical (unpackDecOptWithHigh codecLayout410 102 (high102Program codecLayout410)) := by
    rw [unpackDecOptWithHigh.eq_def, unpackSweepPrefixOptWithHigh.eq_def] at hu410 ⊢
    simp only [gatePhysical_append] at hu410 ⊢
    exact ⟨⟨⟨⟨⟨hu410.1.2.1.1.1.1.1, h102_phys⟩, hu410.1.2.1.1.1.2⟩, hu410.1.2.1.1.2⟩, hu410.1.2.1.2⟩, hu410.1.2.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pack380BodyG0_Z.eq_def]; simp only [gatePhysical_append]
    exact ⟨⟨hp380.1.1.1, packDecFused_physical _ _ _ _ hp380.1.1.2 toggle_physical_all.1⟩, hp380.2⟩
  · rw [unpack380BodyG0_Z.eq_def]; simp only [gatePhysical_append]
    exact ⟨⟨hu380.1.1.1, unpackDecFused132_physical codecLayout380 _ _ sites380_410_425_nodup_and_good.2.1 hu380S_dec toggle_physical_all.1⟩, hu380.2⟩
  · rw [pack410BodyG0_Z.eq_def]; simp only [gatePhysical_append]
    exact ⟨⟨hp410.1.1.1, packDecFused_physical _ _ _ _ hp410.1.1.2 toggle_physical_all.2.1⟩, hp410.2⟩
  · rw [unpack410BodyG0_Z.eq_def]; simp only [gatePhysical_append]
    exact ⟨⟨hu410.1.1.1, unpackDecFused_physical _ _ _ _ _ (by decide) (by decide) hu410S_dec toggle_physical_all.2.1⟩, hu410.2⟩
  · rw [pack425BodyG0_Z.eq_def]; simp only [gatePhysical_append]
    exact ⟨⟨hp425.1.1.1, packDecFused_physical _ _ _ _ hp425.1.1.2 toggle_physical_all.2.2.1⟩, hp425.2⟩
  · rw [unpack425BodyG0_Z.eq_def]; simp only [gatePhysical_append]
    exact ⟨⟨hu425.1.1.1, unpackDecFused_physical _ _ _ _ _ (by decide) (by decide) hu425.1.2 toggle_physical_all.2.2.1⟩, hu425.2⟩
  · rw [pack450BodyG0_Z.eq_def]; simp only [gatePhysical_append]
    exact ⟨⟨hp450.1.1.1, packDecFused_physical _ _ _ _ hp450.1.1.2 toggle_physical_all.2.2.2⟩, hp450.2⟩
  · rw [unpack450BodyG0_Z.eq_def]; simp only [gatePhysical_append]
    exact ⟨⟨hu450.1.1.1, unpackDecFused_physical _ _ _ _ _ (by decide) (by decide) hu450.1.2 toggle_physical_all.2.2.2⟩, hu450.2⟩

/-! ### B.3 Generic Body-Glue Helpers & Semantic Equivalence for ALL 8 Bodies -/

theorem packBody_glue {pre decFused decOld cGe rel : Program} (s : State) (m : List Bool)
    (hmc : measurementCount decFused = measurementCount decOld)
    (hmid : ∀ m1 m2,
      run decFused m2 (run pre m1 s) =
        run cGe [] (run decOld m2 (run pre m1 s))) :
    ∃ m', run (pre ++ decFused ++ rel) m s = run (pre ++ decOld ++ cGe ++ rel) m' s := by
  let m1 := m.take (measurementCount pre)
  let mR1 := m.drop (measurementCount pre)
  let m2 := mR1.take (measurementCount decOld)
  let m4 := mR1.drop (measurementCount decOld)
  refine ⟨WindowFieldJourney.joinTapes pre m1
    (WindowFieldJourney.joinTapes decOld m2 (WindowFieldJourney.joinTapes cGe [] m4)), ?_⟩
  rw [List.append_assoc pre decFused rel, run_append pre, run_append decFused, hmc]
  rw [List.append_assoc pre decOld, List.append_assoc pre, List.append_assoc decOld,
      WindowFieldJourney.joined, WindowFieldJourney.joined, WindowFieldJourney.joined, hmid m1 m2]

theorem unpackBody_glue {unrel decFused decOld cGe post : Program} (s : State) (m : List Bool)
    (hmc_u : measurementCount unrel = 0)
    (hmc_d : measurementCount decFused = measurementCount decOld)
    (hmid : ∀ m2,
      run decFused m2 (run unrel [] s) =
        run decOld m2 (run cGe [] (run unrel [] s))) :
    ∃ m', run (unrel ++ decFused ++ post) m s = run (unrel ++ cGe ++ decOld ++ post) m' s := by
  refine ⟨WindowFieldJourney.joinTapes cGe [] m, ?_⟩
  rw [List.append_assoc unrel decFused post, run_append unrel, hmc_u, List.take_zero, List.drop_zero,
      run_append decFused, hmc_d]
  rw [List.append_assoc unrel cGe, List.append_assoc unrel, List.append_assoc cGe,
      run_append unrel, hmc_u, List.take_zero, List.drop_zero,
      WindowFieldJourney.joined, run_append decOld, hmid]

theorem state_eq_setWire_of_constGe {s2 s3 : State} {fU : Wire} {b : Bool}
    (hph : s3.phase = s2.phase) (hfU : s3.basis fU = b)
    (hout : ∀ q, q ≠ fU → s3.basis q = s2.basis q) :
    s3 = setWire s2 fU b := by
  apply State.extensionality
  · exact hph
  · funext q
    by_cases hq : q = fU
    · subst hq; simp [setWire, writeBit, Function.update, hfU]
    · simp [setWire, writeBit, Function.update, hq, hout q hq]

theorem maskDisj_sound {a b : List Wire}
    (h : (StairLoan.maskOf a &&& StairLoan.maskOf b) = 0) :
    ∀ q ∈ a, q ∉ b := by
  intro q hqa hqb
  have h1 : (StairLoan.maskOf a).testBit q = true := (StairLoan.testBit_maskOf a q).trans (decide_eq_true hqa)
  have h2 : (StairLoan.maskOf b).testBit q = true := (StairLoan.testBit_maskOf b q).trans (decide_eq_true hqb)
  have h0 : (StairLoan.maskOf a &&& StairLoan.maskOf b).testBit q = false := by rw [h]; simp
  rw [Nat.testBit_and, h1, h2] at h0
  simp at h0

theorem maskSub_sound {a b : List Wire}
    (h : (StairLoan.maskOf a &&& StairLoan.maskOf b) = StairLoan.maskOf a) :
    ∀ q ∈ a, q ∈ b := by
  intro q hqa
  have h1 : (StairLoan.maskOf a).testBit q = true := (StairLoan.testBit_maskOf a q).trans (decide_eq_true hqa)
  have h2 : (StairLoan.maskOf a &&& StairLoan.maskOf b).testBit q = true := by rw [h]; exact h1
  rw [Nat.testBit_and, h1, Bool.true_and] at h2
  exact of_decide_eq_true ((StairLoan.testBit_maskOf b q).symm.trans h2)

/-- `t = 380` pack equivalence (`-6 T, -6 M`). -/
theorem pack380BodyG0_Z_eq (u v : Nat) (σ : Bool) (h : SkywalkAny 132 73 u v σ)
    (s : State) (m : List Bool)
    (hsh : OrientedShadow layout380Aligned 132 73 flagF380 flagU380 flagN380 u v σ s.basis)
    (hA0 : ∀ q ∈ W4_ShadowCodec.reg layout380Aligned.A 8, s.basis q = false) :
    ∃ m', run pack380BodyG0_Z m s = run pack380BodyG0 m' s := by
  have hall := sites380_sub_nodup.2.2.2.2
  have hflags_not_dec : flagF380 ∉ decSites codecLayout380 132 ∧ flagU380 ∉ decSites codecLayout380 132 := by
    have hnd := decSites_disjoint_flags.1
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd
    exact ⟨hnd.1.2.2, hnd.2.1.2⟩
  have hfFU : flagF380 ≠ flagU380 := by decide
  have hmc : measurementCount (packDecFused codecLayout380 132 74 (toggleCtrl flagF380 codecLayout380.z flagU380)) =
      measurementCount (packDec codecLayout380 132) := by
    have hc := (packDecFused_counts codecLayout380 132 74 (toggleCtrl flagF380 codecLayout380.z flagU380)).2.1
    have ht : measurementCount (toggleCtrl flagF380 codecLayout380.z flagU380) = 0 := rfl
    rw [hc, ht, Nat.add_zero]
  rw [pack380BodyG0_Z.eq_def, pack380BodyG0.eq_def]
  refine packBody_glue s m hmc (fun m1 m2 => ?_)
  obtain ⟨s1, hs1⟩ : ∃ z, run (shadowPackPreG0 layout380Aligned 132 73 flagU380 flagN380) m1 s = z := ⟨_, rfl⟩
  rw [hs1]
  have hp1 := shadowPackPreG0_to_codecMid_any layout380Aligned 132 73 flagU380 flagN380 u v σ h s m1
    sites380_sub_nodup.1 hsh.hsgn hsh.hSlo hsh.hDlo hsh.hShi hsh.hDhi hsh.hC0
    (by rw [hsh.hf4]; exact f4_high_split_any h)
  rw [hs1] at hp1
  have hs1_work : StairCodec.cleanOn (decWorkSites codecLayout380 132) s1.basis := by
    intro q hq
    have hmem := List.all_eq_true.mp decWork_in_C_A_380.1 q hq
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hmem
    rcases hmem with hA | hC
    · have hcnt := List.nodup_iff_count_le_one.mp hall q; simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
      have hpos := List.count_pos_iff.mpr hA
      have hqs : q ≠ flagN380 := fun e => by subst e; simp at hcnt; omega
      have hqS : q ∉ W4_ShadowCodec.reg layout380Aligned.S 132 := fun hm => by have := List.count_pos_iff.mpr hm; omega
      have hqD : q ∉ W4_ShadowCodec.reg layout380Aligned.D 132 := fun hm => by have := List.count_pos_iff.mpr hm; omega
      rw [hp1.2.2.2 q hqs hqS hqD, hA0 q hA]
    · exact hp1.2.1.hC0 q hC
  have hS1 : regValue (StairCodec.reg codecLayout380.S 132) s1.basis = v - 1 := by
    rw [← shadow_reg_eq_codec_reg, ← shadow_regValue_eq_codec]; exact hp1.2.1.hS
  have hDlo1 : regValue (StairCodec.reg codecLayout380.D 131) s1.basis = u - σ.toNat := by
    rw [← shadow_reg_eq_codec_reg, ← shadow_regValue_eq_codec]; exact hp1.2.1.hDlo
  rw [packDecFused_eq_ctrl codecLayout380 132 74 u v σ flagF380 flagU380 h.toCodecDomain
      sites380_410_425_nodup_and_good.2.1 (by decide) (by decide) hflags_not_dec.1 hflags_not_dec.2 hfFU
      s1 m2 hS1 hDlo1 hp1.2.1.hDsign hs1_work]
  obtain ⟨s2, hs2⟩ : ∃ z, run (packDec codecLayout380 132) m2 s1 = z := ⟨_, rfl⟩
  rw [hs2]
  have hp2 := packDec_run codecLayout380 132 u v σ h.toCodecDomain sites380_410_425_nodup_and_good.2.1
    s1 m2 hS1 hDlo1 hp1.2.1.hDsign hs1_work
  rw [hs2] at hp2
  have hdec_C8 : ∀ q ∈ W4_ShadowCodec.reg layout380Aligned.C 8, s2.basis q = false := by
    have hsub : ∀ q ∈ W4_ShadowCodec.reg layout380Aligned.C 8,
        q ∈ [codecLayout380.z, codecLayout380.t] ++ (StairCodec.lowDecoder codecLayout380 132).sites ++
          (StairCodec.highDecoder codecLayout380 132).sites :=
      maskSub_sound (by decide +kernel)
    intro q hq; exact hp2.2.1.2.2.2.2.2 q (hsub q hq)
  have hp3 := W4_ShadowCodec.constGeToggle_run layout380Aligned 132 73 flagF380 flagU380 s2 []
    (by decide) sites380_sub_nodup.2.1 hdec_C8
  have hs2_A : W4_ShadowCodec.regValue (W4_ShadowCodec.reg layout380Aligned.A 8) s2.basis =
      StairCodec.natBitLength (u - σ.toNat) := by
    rw [shadow_reg_eq_codec_reg, shadow_regValue_eq_codec]; exact hp2.2.1.1
  symm
  refine state_eq_setWire_of_constGe hp3.1 ?_ hp3.2.2
  have hbw : W4_ShadowCodec.bitWidth 132 = 8 := by decide
  rw [hp3.2.1, hbw, hp2.2.2 flagU380 hflags_not_dec.2, hp2.2.2 flagF380 hflags_not_dec.1, hs2_A]

/-- `t = 410` pack equivalence (`-4 T, -4 M`). -/
theorem pack410BodyG0_Z_eq (u v : Nat) (σ : Bool) (h : SkywalkAny 102 58 u v σ)
    (s : State) (m : List Bool)
    (hsh : OrientedShadow layout410Aligned 102 58 flagF410 flagU410 flagN410 u v σ s.basis)
    (hA0 : ∀ q ∈ W4_ShadowCodec.reg layout410Aligned.A 7, s.basis q = false) :
    ∃ m', run pack410BodyG0_Z m s = run pack410BodyG0 m' s := by
  have hall := sites410_sub_nodup.2.2.2.2
  have hflagU_not_dec : flagU410 ∉ decSites codecLayout410 102 := by
    have hnd := decSites_disjoint_flags.2.1
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd
    exact hnd.2.1.2
  have hmc : measurementCount (packDecFused codecLayout410 102 60 (toggleUncond codecLayout410.z flagU410)) =
      measurementCount (packDec codecLayout410 102) := by
    have hc := (packDecFused_counts codecLayout410 102 60 (toggleUncond codecLayout410.z flagU410)).2.1
    have ht : measurementCount (toggleUncond codecLayout410.z flagU410) = 0 := rfl
    rw [hc, ht, Nat.add_zero]
  rw [pack410BodyG0_Z.eq_def, pack410BodyG0.eq_def]
  refine packBody_glue s m hmc (fun m1 m2 => ?_)
  obtain ⟨s1, hs1⟩ : ∃ z, run (shadowPack0bPreG0 layout410Aligned 102 58 flagF410 flagU410 flagN410) m1 s = z := ⟨_, rfl⟩
  rw [hs1]
  have hp1 := shadowPack0bPreG0_to_codecMid_any layout410Aligned 102 58 flagF410 flagU410 flagN410 u v σ h s m1
    sites410_sub_nodup.1 hsh
  rw [hs1] at hp1
  have hs1_work : StairCodec.cleanOn (decWorkSites codecLayout410 102) s1.basis := by
    intro q hq
    have hmem := List.all_eq_true.mp decWork_in_C_A_410.1 q hq
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hmem
    rcases hmem with hA | hC
    · have hcnt := List.nodup_iff_count_le_one.mp hall q; simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
      have hpos := List.count_pos_iff.mpr hA
      have h1 : q ≠ flagF410 := fun e => by subst e; simp at hcnt; omega
      have h2 : q ≠ flagU410 := fun e => by subst e; simp at hcnt; omega
      have h3 : q ≠ flagN410 := fun e => by subst e; simp at hcnt; omega
      have h4 : q ∉ W4_ShadowCodec.reg layout410Aligned.S 102 := fun hm => by have := List.count_pos_iff.mpr hm; omega
      have h5 : q ∉ W4_ShadowCodec.reg layout410Aligned.D 102 := fun hm => by have := List.count_pos_iff.mpr hm; omega
      rw [hp1.2.2.2.2 q h1 h2 h3 h4 h5, hA0 q hA]
    · exact hp1.2.1.hC0 q hC
  have hS1 : regValue (StairCodec.reg codecLayout410.S 102) s1.basis = v - 1 := by
    rw [← shadow_reg_eq_codec_reg, ← shadow_regValue_eq_codec]; exact hp1.2.1.hS
  have hDlo1 : regValue (StairCodec.reg codecLayout410.D 101) s1.basis = u - σ.toNat := by
    rw [← shadow_reg_eq_codec_reg, ← shadow_regValue_eq_codec]; exact hp1.2.1.hDlo
  rw [packDecFused_eq_uncond codecLayout410 102 60 u v σ flagU410 h.toCodecDomain
      sites380_410_425_nodup_and_good.2.2.2.1 (by decide) (by decide) hflagU_not_dec
      s1 m2 hS1 hDlo1 hp1.2.1.hDsign hs1_work]
  obtain ⟨s2, hs2⟩ : ∃ z, run (packDec codecLayout410 102) m2 s1 = z := ⟨_, rfl⟩
  rw [hs2]
  have hp2 := packDec_run codecLayout410 102 u v σ h.toCodecDomain sites380_410_425_nodup_and_good.2.2.2.1
    s1 m2 hS1 hDlo1 hp1.2.1.hDsign hs1_work
  rw [hs2] at hp2
  have hdec_C7 : ∀ q ∈ W4_ShadowCodec.reg layout410Aligned.C 7, s2.basis q = false := by
    have hsub : ∀ q ∈ W4_ShadowCodec.reg layout410Aligned.C 7,
        q ∈ [codecLayout410.z, codecLayout410.t] ++ (StairCodec.lowDecoder codecLayout410 102).sites ++
          (StairCodec.highDecoder codecLayout410 102).sites :=
      maskSub_sound (by decide +kernel)
    intro q hq; exact hp2.2.1.2.2.2.2.2 q (hsub q hq)
  have hp3 := W4_ShadowCodecBridge.constGeUncond_run layout410Aligned 102 58 flagU410 s2 []
    (by decide) sites410_sub_nodup.2.1 hdec_C7
  have hs2_A : W4_ShadowCodec.regValue (W4_ShadowCodec.reg layout410Aligned.A 7) s2.basis =
      StairCodec.natBitLength (u - σ.toNat) := by
    rw [shadow_reg_eq_codec_reg, shadow_regValue_eq_codec]; exact hp2.2.1.1
  symm
  refine state_eq_setWire_of_constGe hp3.1 ?_ hp3.2.2
  have hbw : W4_ShadowCodec.bitWidth 102 = 7 := by decide
  rw [hp3.2.1, hbw, hp2.2.2 flagU410 hflagU_not_dec, hs2_A]

theorem codecLayout425_S_eq : codecLayout425.S = layout425Q1518.S := by
  rw [codecLayout425.eq_def]
theorem codecLayout425_D_eq : codecLayout425.D = layout425Q1518.D := by
  rw [codecLayout425.eq_def]
theorem codecLayout425_A_eq : codecLayout425.A = layout425Q1518.A := by
  rw [codecLayout425.eq_def]

/-- `t = 425` pack equivalence (`-6 T, -6 M`). -/

private theorem codecLayout450_S_eq : codecLayout450.S = layout450Q1518.S := by
  rw [codecLayout450.eq_def]
private theorem codecLayout450_D_eq : codecLayout450.D = layout450Q1518.D := by
  rw [codecLayout450.eq_def]
private theorem codecLayout450_A_eq : codecLayout450.A = layout450Q1518.A := by
  rw [codecLayout450.eq_def]

theorem movePairs_meas0 : ∀ (l : List (Wire × Wire)),
    measurementCount (l.flatMap fun p => StairPhysicalLayout.moveWire p.1 p.2) = 0
  | [] => rfl
  | _ :: t => by
      simp only [List.flatMap_cons, measurementCount_append, movePairs_meas0 t]; rfl

/-- `t = 450` pack equivalence (`-5 T, -5 M`). -/
theorem pack450BodyG0_Z_eq (u v : Nat) (σ : Bool) (h : SkywalkAny 62 39 u v σ)
    (s : State) (m : List Bool)
    (hsh : OrientedShadow layout450Q1518 62 39 flagF450 flagU450 flagN450 u v σ s.basis)
    (hA0 : ∀ q ∈ W4_ShadowCodec.reg layout450Q1518.A 6, s.basis q = false) :
    ∃ m', run pack450BodyG0_Z m s = run pack450BodyG0 m' s := by
  have hflagU_not_dec : flagU450 ∉ decSites codecLayout450 62 := by
    have hnd := sites450_nodup_and_good.2.2.1
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd
    exact hnd.2.1.2
  have hmc : measurementCount (packDecFused codecLayout450 62 41 (toggleUncond codecLayout450.z flagU450)) =
      measurementCount (packDec codecLayout450 62) := by
    have hc := (packDecFused_counts codecLayout450 62 41 (toggleUncond codecLayout450.z flagU450)).2.1
    have ht : measurementCount (toggleUncond codecLayout450.z flagU450) = 0 := rfl
    rw [hc, ht, Nat.add_zero]
  rw [pack450BodyG0_Z.eq_def, pack450BodyG0.eq_def]
  refine packBody_glue s m hmc (fun m1 m2 => ?_)
  obtain ⟨s1, hs1⟩ : ∃ z, run (shadowPack0bPreG0 layout450Q1518 62 39 flagF450 flagU450 flagN450) m1 s = z := ⟨_, rfl⟩
  rw [hs1]
  have hp1 := shadowPack0bPreG0_to_codecMid_any layout450Q1518 62 39 flagF450 flagU450 flagN450 u v σ h s m1
    sites450_nodup_and_good.2.2.2.1 hsh
  rw [hs1] at hp1
  have hs1_work : StairCodec.cleanOn (decWorkSites codecLayout450 62) s1.basis := by
    intro q hq
    rcases decWork_in_C_A_450.1 q hq with hA | hC
    · obtain ⟨h1, h2, h3, h4, h5⟩ := parts450_sep q (List.mem_append_left _ hA)
      rw [hp1.2.2.2.2 q h1 h2 h3 h4 h5, hA0 q hA]
    · exact hp1.2.1.hC0 q hC
  have hS1 : regValue (StairCodec.reg codecLayout450.S 62) s1.basis = v - 1 := by
    rw [codecLayout450_S_eq, ← shadow_reg_eq_codec_reg, ← shadow_regValue_eq_codec]; exact hp1.2.1.hS
  have hDlo1 : regValue (StairCodec.reg codecLayout450.D 61) s1.basis = u - σ.toNat := by
    rw [codecLayout450_D_eq, ← shadow_reg_eq_codec_reg, ← shadow_regValue_eq_codec]; exact hp1.2.1.hDlo
  have hDsign1 : s1.basis (codecLayout450.D 61) = σ := by
    rw [codecLayout450_D_eq]; exact hp1.2.1.hDsign
  rw [packDecFused_eq_uncond codecLayout450 62 41 u v σ flagU450 h.toCodecDomain
      sites450_nodup_and_good.2.1 (by decide) (by decide) hflagU_not_dec
      s1 m2 hS1 hDlo1 hDsign1 hs1_work]
  obtain ⟨s2, hs2⟩ : ∃ z, run (packDec codecLayout450 62) m2 s1 = z := ⟨_, rfl⟩
  rw [hs2]
  have hp2 := packDec_run codecLayout450 62 u v σ h.toCodecDomain sites450_nodup_and_good.2.1
    s1 m2 hS1 hDlo1 hDsign1 hs1_work
  rw [hs2] at hp2
  have hdec_C6 : ∀ q ∈ W4_ShadowCodec.reg layout450Q1518.C 6, s2.basis q = false :=
    fun q hq => hp2.2.1.2.2.2.2.2 q (decWork_in_C_A_450.2 q hq)
  have hp3 := W4_ShadowCodecBridge.constGeUncond_run layout450Q1518 62 39 flagU450 s2 []
    (by decide) sites450_nodup_and_good.2.2.2.2.1 hdec_C6
  have hs2_A : W4_ShadowCodec.regValue (W4_ShadowCodec.reg layout450Q1518.A 6) s2.basis =
      StairCodec.natBitLength (u - σ.toNat) := by
    rw [← codecLayout450_A_eq, shadow_reg_eq_codec_reg, shadow_regValue_eq_codec]; exact hp2.2.1.1
  symm
  refine state_eq_setWire_of_constGe hp3.1 ?_ hp3.2.2
  have hbw : W4_ShadowCodec.bitWidth 62 = 6 := by decide
  rw [hp3.2.1, hbw, hp2.2.2 flagU450 hflagU_not_dec, hs2_A]

/-- Helper: `regValue` agreement from pointwise bit agreement on `StairCodec.reg`. -/
theorem regValue_eq_of_pointwise (f g : Nat → Wire) (b1 b2 : BasisState) :
    ∀ n, (∀ i, i < n → b1 (f i) = b2 (g i)) →
      regValue (StairCodec.reg f n) b1 = regValue (StairCodec.reg g n) b2
  | 0, _ => rfl
  | n + 1, h => by
    apply StairCodec.regValue_eq_of_bits
    · simp only [StairCodec.reg, List.length_map, List.length_range]
      simpa [StairCodec.reg] using regValue_lt (StairCodec.reg g (n + 1)) b2
    · intro i hi
      have hilt : i < n + 1 := by simpa [StairCodec.reg] using hi
      have hg1 : (StairCodec.reg f (n + 1)).getD i 0 = f i := by
        rw [List.getD_eq_getElem _ _ hi]; simp [StairCodec.reg]
      have hg2 : (StairCodec.reg g (n + 1)).getD i 0 = g i := by
        rw [List.getD_eq_getElem _ _ (by simp [StairCodec.reg]; omega)]; simp [StairCodec.reg]
      rw [hg1, h i hilt, ← hg2, regValue_testBit _ _ _ (by simp [StairCodec.reg]; omega)]

theorem regValue_zero_of_all_false (r : List Wire) (b : BasisState) (h : ∀ q ∈ r, b q = false) :
    regValue r b = 0 := by
  induction r with
  | nil => rfl
  | cons a t ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    change (if b a then 1 else 0) + 2 * regValue t b = 0
    rw [ha, ht]; rfl

/-- Generic `CompactCodeDec` after `unrelPairs = [(L.S (B-2), L.D (B-1))] ++ range(B-2).map (S i, D i)`. -/
theorem compactCodeDec_of_unrel (L : StairCodec.Layout) (B u v : Nat) (σ : Bool)
    (s s1 : State)
    (hB : 3 ≤ B)
    (pairs : List (Wire × Wire))
    (hpairs : pairs = [(L.S (B - 2), L.D (B - 1))] ++ (List.range (B - 2)).map (fun i => (L.S i, L.D i)))
    (hp1 : (∀ p ∈ pairs, s1.basis p.1 = false ∧ s1.basis p.2 = s.basis p.1) ∧
           (∀ q, q ∉ pairs.flatMap (fun p => [p.1, p.2]) → s1.basis q = s.basis q))
    (hA_out : ∀ q ∈ StairCodec.reg L.A (StairCodec.bitWidth B), q ∉ pairs.flatMap (fun p => [p.1, p.2]))
    (hD2_out : L.D (B - 2) ∉ pairs.flatMap (fun p => [p.1, p.2]))
    (hS1_out : L.S (B - 1) ∉ pairs.flatMap (fun p => [p.1, p.2]))
    (hW_out : ∀ q ∈ [L.z, L.t] ++ (StairCodec.lowDecoder L B).sites ++ (StairCodec.highDecoder L B).sites,
      q ∉ pairs.flatMap (fun p => [p.1, p.2]))
    (hA : regValue (StairCodec.reg L.A (StairCodec.bitWidth B)) s.basis = StairCodec.natBitLength (u - σ.toNat))
    (hS : regValue (StairCodec.reg L.S (B - 2)) s.basis = StairCodec.compactF B (u - σ.toNat) v)
    (hSign : s.basis (L.S (B - 2)) = σ)
    (hSlast : s.basis (L.S (B - 1)) = false)
    (hD2 : s.basis (L.D (B - 2)) = false)
    (hW0 : ∀ q ∈ [L.z, L.t] ++ (StairCodec.lowDecoder L B).sites ++ (StairCodec.highDecoder L B).sites, s.basis q = false) :
    CompactCodeDec L B u v σ s1.basis := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [regValue_congr _ _ _ (fun q hq => hp1.2 q (hA_out q hq))]; exact hA
  · rw [regValue_eq_of_pointwise L.D L.S s1.basis s.basis (B - 2) (fun i hi => by
      exact (hp1.1 (L.S i, L.D i) (by rw [hpairs]; exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))).2)]
    exact hS
  · rw [hp1.2 _ hD2_out, hD2]
  · exact ((hp1.1 (L.S (B - 2), L.D (B - 1)) (by rw [hpairs]; simp)).2).trans hSign
  · apply regValue_zero_of_all_false
    intro q hq
    simp only [StairCodec.reg, List.mem_map, List.mem_range] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    by_cases hi1 : i = B - 1
    · subst hi1; rw [hp1.2 _ hS1_out, hSlast]
    · by_cases hi2 : i = B - 2
      · subst hi2; exact (hp1.1 (L.S (B - 2), L.D (B - 1)) (by rw [hpairs]; simp)).1
      · exact (hp1.1 (L.S i, L.D i) (by rw [hpairs]; exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩))).1
  · intro q hq; rw [hp1.2 q (hW_out q hq), hW0 q hq]

private theorem high132_wires_in_dec_gen (L : StairCodec.Layout) :
    wires (high132Program L) ⊆ (decSites L 132).toFinset := by
  have hdw : wires decoder132Pruned ⊆ Finset.range 33 := fun q hq =>
    Finset.mem_range.mpr (of_decide_eq_true (StairWireCheck.allSites_sound (fun w => decide (w < 33)) _ (by decide) q hq))
  intro q hq
  rw [high132Program, renameProgram_support, Finset.mem_image] at hq
  obtain ⟨u, hu, rfl⟩ := hq
  have hu33 : u < 33 := Finset.mem_range.mp (hdw hu)
  have hmem : high132Map L u ∈ StairCodec.reg (high132Map L) 33 := StairCodec.reg_mem _ 33 u hu33
  have hpool : StairCodec.reg (high132Map L) 33 = (StairCodec.highDecoder L 132).sites ++ StairCodec.highBits L 132 := by
    have h1 : StairCodec.highDecoder L 132 = StairCodec.highDecoder { L with A := fun i => L.A (i + 1) } 87 := by
      unfold StairCodec.highDecoder StairCodec.highBits; rfl
    have h2 : StairCodec.highBits L 132 = StairCodec.highBits { L with A := fun i => L.A (i + 1) } 87 := by
      unfold StairCodec.highBits; rfl
    rw [h1, h2]; exact StairCodec.high87_pool { L with A := fun i => L.A (i + 1) }
  rw [hpool, List.mem_append] at hmem
  rcases hmem with hh | ha
  · exact List.mem_toFinset.mpr (mem_decSites_of_cases L 132 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hh)))))))
  · exact List.mem_toFinset.mpr (mem_decSites_of_cases L 132 _ (Or.inr (Or.inr (Or.inl (List.mem_of_mem_drop ha)))))

theorem high132_wires_in_dec :
    wires (high132Program codecLayout380) ⊆ (decSites codecLayout380 132).toFinset :=
  high132_wires_in_dec_gen codecLayout380

private theorem high102_wires_in_dec_gen (L : StairCodec.Layout) :
    wires (high102Program L) ⊆ (decSites L 102).toFinset := by
  have hdw : wires decoder102Pruned ⊆ Finset.range 33 := fun q hq =>
    Finset.mem_range.mpr (of_decide_eq_true (StairWireCheck.allSites_sound (fun w => decide (w < 33)) _ (by decide) q hq))
  intro q hq
  rw [high102Program, renameProgram_support, Finset.mem_image] at hq
  obtain ⟨u, hu, rfl⟩ := hq
  have hu33 : u < 33 := Finset.mem_range.mp (hdw hu)
  have hmem : StairCodec.high87Map L u ∈ StairCodec.reg (StairCodec.high87Map L) 33 := StairCodec.reg_mem _ 33 u hu33
  have hpool : StairCodec.reg (StairCodec.high87Map L) 33 = (StairCodec.highDecoder L 102).sites ++ StairCodec.highBits L 102 := by
    have h1 : StairCodec.highDecoder L 102 = StairCodec.highDecoder L 87 := by
      unfold StairCodec.highDecoder StairCodec.highBits; rfl
    have h2 : StairCodec.highBits L 102 = StairCodec.highBits L 87 := by
      unfold StairCodec.highBits; rfl
    rw [h1, h2]; exact StairCodec.high87_pool L
  rw [hpool, List.mem_append] at hmem
  rcases hmem with hh | ha
  · exact List.mem_toFinset.mpr (mem_decSites_of_cases L 102 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hh)))))))
  · exact List.mem_toFinset.mpr (mem_decSites_of_cases L 102 _ (Or.inr (Or.inr (Or.inl (List.mem_of_mem_drop ha)))))

theorem high102_wires_in_dec :
    wires (high102Program codecLayout410) ⊆ (decSites codecLayout410 102).toFinset :=
  high102_wires_in_dec_gen codecLayout410

theorem high87_wires_in_dec :
    wires (StairCodec.highProgram codecLayout425 87) ⊆ (decSites codecLayout425 87).toFinset := by
  intro q hq
  have h1 : q ∈ wires (unpackDecOpt codecLayout425 87) := by
    rw [unpackDecOpt.eq_def, unpackDecOptWithHigh.eq_def, unpackSweepPrefixOptWithHigh.eq_def]
    simp only [wires_append, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hq))))
  exact unpackDecOpt_wires_sub codecLayout425 87 (by decide) h1

private theorem high62_wires_in_dec :
    wires (StairCodec.highProgram codecLayout450 62) ⊆ (decSites codecLayout450 62).toFinset := by
  intro q hq
  rw [StairCodec.highProgram_62] at hq
  have hm := StairCodec.oneHot_program_support (StairCodec.highBits codecLayout450 62) codecLayout450.highWork hq
  rcases List.mem_append.mp (List.mem_toFinset.mp hm) with ha | hh
  · exact List.mem_toFinset.mpr (mem_decSites_of_cases codecLayout450 62 q (Or.inr (Or.inr (Or.inl (List.mem_of_mem_drop ha)))))
  · exact List.mem_toFinset.mpr (mem_decSites_of_cases codecLayout450 62 q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hh)))))))

theorem layout425_D_eq : layout425Q1518.D = bSite87Eff := by
  rw [layout425Q1518.eq_def]
private theorem layout450_D_eq : layout450Q1518.D = bSite62Eff := by
  rw [layout450Q1518.eq_def]

theorem lowDecoder_virt (L : StairCodec.Layout) (B : Nat) :
    StairCodec.lowDecoder (virtLayout L B) B = StairCodec.lowDecoder L B := rfl

theorem highDecoder_virt (L : StairCodec.Layout) (B : Nat) :
    StairCodec.highDecoder (virtLayout L B) B = StairCodec.highDecoder L B := rfl

theorem high132Program_virt (L : StairCodec.Layout) :
    high132Program (virtLayout L 132) = high132Program L := rfl

theorem high102Program_virt (L : StairCodec.Layout) :
    high102Program (virtLayout L 102) = high102Program L := rfl

theorem highProgram_virt (L : StairCodec.Layout) (B : Nat) :
    StairCodec.highProgram (virtLayout L B) B = StairCodec.highProgram L B := rfl

theorem highBits_132_getD (L : StairCodec.Layout) (i : Nat) (hi : i < 4) :
    (StairCodec.highBits L 132).getD i 0 = L.A (4 + i) := by
  have hbw : StairCodec.bitWidth 132 = 8 := by decide
  unfold StairCodec.highBits; rw [hbw]
  have hreg : StairCodec.reg L.A 8 = [L.A 0, L.A 1, L.A 2, L.A 3, L.A 4, L.A 5, L.A 6, L.A 7] := by
    simp [StairCodec.reg, List.range_succ_eq_map]
  rw [hreg]; interval_cases i <;> rfl

theorem highBits_102_getD (L : StairCodec.Layout) (i : Nat) (hi : i < 4) :
    (StairCodec.highBits L 102).getD i 0 = L.A (3 + i) := by
  have hbw : StairCodec.bitWidth 102 = 7 := by decide
  unfold StairCodec.highBits; rw [hbw]
  have hreg : StairCodec.reg L.A 7 = [L.A 0, L.A 1, L.A 2, L.A 3, L.A 4, L.A 5, L.A 6] := by
    simp [StairCodec.reg, List.range_succ_eq_map]
  rw [hreg]; interval_cases i <;> rfl

theorem highBits_87_getD (L : StairCodec.Layout) (i : Nat) (hi : i < 4) :
    (StairCodec.highBits L 87).getD i 0 = L.A (3 + i) := by
  have hbw : StairCodec.bitWidth 87 = 7 := by decide
  unfold StairCodec.highBits; rw [hbw]
  have hreg : StairCodec.reg L.A 7 = [L.A 0, L.A 1, L.A 2, L.A 3, L.A 4, L.A 5, L.A 6] := by
    simp [StairCodec.reg, List.range_succ_eq_map]
  rw [hreg]; interval_cases i <;> rfl


theorem hhi_run_87 (L : StairCodec.Layout) (u v : Nat) (σ : Bool)
    (hd : StairCodec.CodecDomain 87 u v σ) (hnd : (decSites L 87).Nodup)
    (s1 : State) (hcc1 : CompactCodeDec L 87 u v σ s1.basis) :
    run (StairCodec.highProgram L 87) []
      (run (StairCodec.lowDecoder L 87).program []
        ⟨s1.phase, fun q => if q ∈ StairCodec.reg (virtLayout L 87).C 85 then false else s1.basis q⟩) =
    run (StairCodec.highDecoder L 87).program []
      (run (StairCodec.lowDecoder L 87).program []
        ⟨s1.phase, fun q => if q ∈ StairCodec.reg (virtLayout L 87).C 85 then false else s1.basis q⟩) := by
  let Lv := virtLayout L 87
  have hvn : Lv.Nodup 87 := virtLayout_nodup L 87 hnd
  let s0 : State := ⟨s1.phase, fun q => if q ∈ StairCodec.reg Lv.C 85 then false else s1.basis q⟩
  have hcc0 := compactCode_virt L 87 u v σ (by decide) s1 hcc1
  rcases hcc0 with ⟨hvalue, _, _, _, _, hclean⟩
  have hlen := StairCodec.domain_w_bitLength_le 87 u v σ hd
  change StairCodec.natBitLength (u - σ.toNat) ≤ 86 at hlen
  have hlo := StairCodec.lowDecoder_output Lv 87 (StairCodec.natBitLength (u - σ.toNat)) hvn s0 []
    hvalue (by change _ < 128; omega)
    (fun q hq => hclean q (List.mem_append_left _ (List.mem_append_right _ hq)))
  rw [← highProgram_virt L 87, ← highDecoder_virt L 87, ← lowDecoder_virt L 87, StairCodec.highProgram_87]
  exact StairCodec.high87_run Lv hvn (StairCodec.natBitLength (u - σ.toNat) / 8) (by omega)
    (run (StairCodec.lowDecoder Lv 87).program [] s0) []
    (fun i hi => by
      rw [hlo.2.1 (Lv.A (3 + i)) (fun hq =>
        StairCodec.sep_A_rest Lv 87 hvn (StairCodec.reg_mem Lv.A _ (3 + i) (by change 3 + i < 7; omega))
          (List.mem_append_left _ (List.mem_append_right _ hq)) rfl)]
      have hh := StairCodec.highBits_read Lv 87 (StairCodec.natBitLength (u - σ.toNat)) i s0.basis
        hvalue (by change i < 4; exact hi)
      rw [highBits_87_getD Lv i hi] at hh; exact hh)
    (fun q hq => by
      rw [hlo.2.1 q (fun hlq => StairCodec.sep_low_high Lv 87 hvn hlq hq rfl)]
      exact hclean q (List.mem_append_right _ hq))

/-- `t = 380` unpack equivalence (`-7 T, -7 M`, includes `GF2Cut132` `-1 T`!). -/

theorem unpack450BodyG0_Z_eq (u v : Nat) (σ : Bool) (h : SkywalkAny 62 39 u v σ)
    (s : State) (m : List Bool) (hrest : RestState450 u v σ s.basis) :
    ∃ m', run unpack450BodyG0_Z m s = run unpack450BodyG0 m' s := by
  have hflagU_not_dec : flagU450 ∉ decSites codecLayout450 62 := by
    have hnd := sites450_nodup_and_good.2.2.1
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd
    exact hnd.2.1.2
  have hmc_d : measurementCount (unpackDecFused codecLayout450 62 41 (StairCodec.highProgram codecLayout450 62)
      (toggleUncond codecLayout450.z flagU450)) =
      measurementCount (unpackDecOpt codecLayout450 62) := by
    have hc := (unpackDecFused_counts codecLayout450 62 41 (StairCodec.highProgram codecLayout450 62)
      (toggleUncond codecLayout450.z flagU450) (by decide) (by decide)).2.1
    have ht : measurementCount (toggleUncond codecLayout450.z flagU450) = 0 := rfl
    rw [unpackDecOpt.eq_def, hc, ht, Nat.add_zero]
  have hm_unrel : measurementCount unrelocate62Eff = 0 := by
    rw [relocate62Eff_eq_pairs.2]; exact movePairs_meas0 unrelPairs62
  rw [unpack450BodyG0_Z.eq_def, unpack450BodyG0.eq_def]
  refine unpackBody_glue s m hm_unrel hmc_d (fun m2 => ?_)
  have hdst0 : ∀ p ∈ unrelPairs62, s.basis p.2 = false := by
    intro p hp; simp only [unrelPairs62, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hp
    rcases hp with rfl | ⟨i, hi, rfl⟩
    · exact hrest.hD0 _ (by rw [layout450_D_eq]; simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨61, by decide, rfl⟩)
    · exact hrest.hD0 _ (by rw [layout450_D_eq]; simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨i, by omega, rfl⟩)
  have hp1 := movePairs_spec unrelPairs62 s [] sites450_nodup_and_good.2.2.2.2.2.2.1 hdst0
  rw [← relocate62Eff_eq_pairs.2] at hp1
  obtain ⟨s1, hs1⟩ : ∃ z, run unrelocate62Eff [] s = z := ⟨_, rfl⟩
  rw [hs1] at hp1 ⊢
  have hdisj :
      (∀ q ∈ StairCodec.reg codecLayout450.A 6, q ∉ unrelPairs62.flatMap fun p => [p.1, p.2]) ∧
      codecLayout450.D 60 ∉ unrelPairs62.flatMap (fun p => [p.1, p.2]) ∧
      codecLayout450.S 61 ∉ unrelPairs62.flatMap (fun p => [p.1, p.2]) ∧
      (∀ q ∈ [codecLayout450.z, codecLayout450.t] ++ (StairCodec.lowDecoder codecLayout450 62).sites ++
          (StairCodec.highDecoder codecLayout450 62).sites, q ∉ unrelPairs62.flatMap fun p => [p.1, p.2]) ∧
      (∀ q ∈ W4_ShadowCodec.reg layout450Q1518.C 6, q ∉ unrelPairs62.flatMap fun p => [p.1, p.2]) ∧
      (∀ q ∈ [codecLayout450.z, codecLayout450.t] ++ (StairCodec.lowDecoder codecLayout450 62).sites ++
          (StairCodec.highDecoder codecLayout450 62).sites, q ∈ W4_ShadowCodec.reg layout450Q1518.C (39 + 2)) := by
    have hA_lit : StairCodec.reg codecLayout450.A 6 = W4_ShadowCodec.reg layout450Q1518.A 6 := by
      rw [codecLayout450_A_eq, shadow_reg_eq_codec_reg]
    have hD1 : ∀ q ∈ W4_ShadowCodec.reg layout450Q1518.A 6 ++
        ([codecLayout450.z, codecLayout450.t] ++ (StairCodec.lowDecoder codecLayout450 62).sites ++
          (StairCodec.highDecoder codecLayout450 62).sites) ++ W4_ShadowCodec.reg layout450Q1518.C 6,
        q ∉ unrelPairs62.flatMap fun p => [p.1, p.2] := by
      rw [A6_eq_lit, decWorkNoA_eq_lit, C6_eq_lit, unrelFlat_eq_lit]
      exact maskDisj_sound (by decide +kernel)
    have hS1 : ∀ q ∈ [codecLayout450.z, codecLayout450.t] ++ (StairCodec.lowDecoder codecLayout450 62).sites ++
          (StairCodec.highDecoder codecLayout450 62).sites,
        q ∈ W4_ShadowCodec.reg layout450Q1518.C (39 + 2) := by
      rw [decWorkNoA_eq_lit, C44_eq_lit]
      exact maskSub_sound (by decide +kernel)
    refine ⟨fun q hq => hD1 q (by rw [hA_lit] at hq; simp [hq]),
            by rw [codecLayout450_D_eq, layout450_D_eq]; exact rel62_omits_unrel.2,
            by rw [codecLayout450_S_eq]; exact rel62_omits_unrel.1,
            fun q hq => hD1 q (List.mem_append_left _ (List.mem_append_right _ hq)),
            fun q hq => hD1 q (by simp [hq]), hS1⟩
  have hunrel450_eq : unrelPairs62 = [(codecLayout450.S (62 - 2), codecLayout450.D (62 - 1))] ++
      (List.range (62 - 2)).map (fun i => (codecLayout450.S i, codecLayout450.D i)) := by
    rw [codecLayout450_S_eq, codecLayout450_D_eq, layout450_D_eq]; rfl
  have hcc1 : CompactCodeDec codecLayout450 62 u v σ s1.basis :=
    compactCodeDec_of_unrel codecLayout450 62 u v σ s s1 (by decide) unrelPairs62 hunrel450_eq
      ⟨hp1.2.1, hp1.2.2⟩ hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2.1
      (by rw [show StairCodec.bitWidth 62 = 6 by decide]; exact hrest.hA.trans (natBitLength_eq_bitLen _).symm)
      hrest.hS
      (by rw [codecLayout450_S_eq]; exact hrest.hSign)
      (by rw [codecLayout450_S_eq]; exact hrest.hS61)
      (by rw [codecLayout450_D_eq]; exact hrest.hD0 _ (by simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨60, by decide, rfl⟩))
      (fun q hq => hrest.hC0 q (hdisj.2.2.2.2.2 q hq))
  have hhigh_mc : measurementCount (StairCodec.highProgram codecLayout450 62) = 0 :=
    (StairCodec.highProgram_counts codecLayout450 62).2.trans (StairCodec.oneHot_program_measurements _ _)
  have hhi_run : run (StairCodec.highProgram codecLayout450 62) []
      (run (StairCodec.lowDecoder codecLayout450 62).program []
        ⟨s1.phase, fun q => if q ∈ StairCodec.reg (virtLayout codecLayout450 62).C 60 then false else s1.basis q⟩) =
      run (StairCodec.highDecoder codecLayout450 62).program []
      (run (StairCodec.lowDecoder codecLayout450 62).program []
        ⟨s1.phase, fun q => if q ∈ StairCodec.reg (virtLayout codecLayout450 62).C 60 then false else s1.basis q⟩) := by
    rw [StairCodec.highProgram_62]
  rw [unpackDecOpt.eq_def]
  rw [unpackDecFused_eq_uncond codecLayout450 62 41 u v σ (StairCodec.highProgram codecLayout450 62) flagU450
      h.toCodecDomain sites450_nodup_and_good.2.1 (by decide) (by decide) hhigh_mc high62_wires_in_dec
      hflagU_not_dec s1 m2 hcc1 hhi_run]
  have hs1_C6 : ∀ q ∈ W4_ShadowCodec.reg layout450Q1518.C 6, s1.basis q = false := fun q hq => by
    rw [hp1.2.2 q (hdisj.2.2.2.2.1 q hq)]
    exact hrest.hC0 q (by
      simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range] at hq ⊢
      obtain ⟨i, hi, rfl⟩ := hq; exact ⟨i, by omega, rfl⟩)
  have hp2 := W4_ShadowCodecBridge.constGeUncond_run layout450Q1518 62 39 flagU450 s1 []
    (by decide) sites450_nodup_and_good.2.2.2.2.1 hs1_C6
  apply congrArg (run (unpackDecOptWithHigh codecLayout450 62 (StairCodec.highProgram codecLayout450 62)) m2)
  symm
  refine state_eq_setWire_of_constGe hp2.1 ?_ hp2.2.2
  have hbw : W4_ShadowCodec.bitWidth 62 = 6 := by decide
  have hs1_A : W4_ShadowCodec.regValue (W4_ShadowCodec.reg layout450Q1518.A 6) s1.basis =
      StairCodec.natBitLength (u - σ.toNat) := by
    rw [← codecLayout450_A_eq, shadow_reg_eq_codec_reg, shadow_regValue_eq_codec]; exact hcc1.1
  rw [hp2.2.1, hbw, hs1_A]

end ECDSAAdd.Entrant.W4_Q1518_SweepConstGeWire
end
