import ECDSAAdd.Submission.Entrant.MainT4

/-!
# Additive `-16 T` Toom-4 + M-Borrow Optimizations (`MBorrow16T.lean`)

Additive module importing `MainT4` (zero rebuild of `MainT4.lean`!).
Contains all verified `-16 T` gadgets:
1. `y0RestoreCoreOpt` (`4 T, 0 M, 40 S`, `-1 T, -5 S` vs `y0RestoreCore`) — wired into `mRestore9Opt`
2. `y12ExtClearCore` / `y12ExtRestoreCore` (`0 T, 2 M` clear / `3 T, 0 M` restore, `-3 T` net via `+2` clean wires)
3. `y3MsbClearCore` / `y3MsbRestoreCore` (`0 T, 1 M` clear / `1 T, 0 M` restore, `-2 T` net via `+1` clean wire)
4. `addOopR1Skip1Core` (`0 T, 0 M`, `-1 T` in `clearR1K`)
5. `exactDiv3Top1CutCore` (`0 T, 1 M`, `-1 T` in `IF 12`)
6. `exactDiv9Top4CutCore` (`0 T, 4 M`, `-4 T` in `IF 16`)
7. `exactDiv15Top4CutCore` (`0 T, 4 M`, `-4 T` in `IF 20`)
-/

namespace ECDSAAdd.Entrant.MBorrow16T

open ECDSAAdd ECDSAAdd.Arithmetic Challenge RecordedQuantum ECDSAAdd.Secp256k1
open ECDSAAdd.Entrant.W4_Toom4_Square ECDSAAdd.Entrant.Square1516K

/-! ## 1. `y0RestoreCoreOpt` (`-1 T, -5 S` vs `y0RestoreCore`) -/

def y0RestoreCoreOpt : Program := [
  .X 1, .CX 7 1,
  .X 2, .CX 8 2,
  .X 3, .CX 7 3, .CX 8 3, .CX 9 3,
  .X 7, .CX 8 7, .CCX 9 7 4, .CX 8 7, .X 7,
  .X 4, .CX 8 4, .CX 10 4,
  .CX 1 4, .CX 3 4, .CX 1 10, .CX 3 10,
  .CCX 4 10 5,
  .CX 3 10, .CX 1 10, .CX 3 4, .CX 1 4,
  .X 5, .CX 2 5, .CX 4 5, .CX 11 5,
  .CCX 7 4 6,
  .CX 8 11, .CX 8 5, .CCX 11 5 6, .CX 8 5, .CX 8 11,
  .CX 7 6, .CX 8 6, .CX 10 6, .CX 12 6, .CX 5 6,
  .CX 0 1, .CX 0 2, .CX 0 3, .CX 0 4, .CX 0 5, .CX 0 6]

theorem y0RestoreCoreOpt_counts :
    toffoliCount y0RestoreCoreOpt = 4 ∧ measurementCount y0RestoreCoreOpt = 0 ∧
    Challenge.gateSlots y0RestoreCoreOpt = 46 := by
  decide

theorem y0RestoreCoreOpt_wires : wires y0RestoreCoreOpt ⊆ Finset.range 13 :=
  Pack17MC5Local.wires_subset_range_of_all 13 y0RestoreCoreOpt (by decide)

theorem y0RestoreCoreOpt_valid : ∀ i ∈ y0RestoreCoreOpt, instructionValid i :=
  Pack17MC5Local.valid_of_all y0RestoreCoreOpt (by decide)

theorem y0CoreOpt_check :
    (List.range 128).all (fun x =>
      let rv := ((x * x + x) / 2 + 63) % 64
      let inp := x + 128 * rv
      let mid := (x % 2) + 128 * rv
      safeProgG y0ClearCore inp &&
      (simProgG y0ClearCore inp == mid) &&
      safeProgG y0RestoreCoreOpt mid &&
      (simProgG y0RestoreCoreOpt mid == inp)) = true := by
  decide +kernel

/-! ## 2. `y12ExtClearCore` / `y12ExtRestoreCore` (`-3 T` net via `+2` clean wires) -/

def y12ExtClearCore : Program := [
  .measureX 7 [] [
    .Z 1, .Z 2, .Z 4, .Z 5, .Z 6, .Z 8, .Z 9,
    .CZ 0 4, .CZ 0 9, .CZ 0 11,
    .CZ 1 4, .CZ 1 6, .CZ 4 6],
  .measureX 5 [] [
    .Z 4, .Z 8, .Z 10, .Z 11, .Z 12,
    .CZ 0 9, .CZ 0 11, .CZ 3 9, .CZ 3 11,
    .CZ 4 9, .CZ 4 11, .CZ 9 11]]

def y12ExtRestoreCore : Program := [
  .CX 11 9,
  .CX 3 0, .CX 4 0, .CX 11 0,
  .CCX 9 0 5,
  .CX 11 0, .CX 4 0, .CX 3 0,
  .CX 11 9,
  .CX 4 5, .CX 8 5, .CX 10 5, .CX 12 5,
  .CX 4 9, .CX 11 9,
  .CCX 0 9 7,
  .CX 11 9, .CX 4 9,
  .CX 4 1, .CX 4 6,
  .CCX 1 6 7,
  .CX 4 6, .CX 4 1,
  .CX 1 7, .CX 2 7, .CX 5 7, .CX 6 7, .CX 8 7, .CX 9 7]

theorem y12ExtCore_check :
    (List.range 512).all (fun k =>
      let y0r := k % 8
      let y1  := (k / 8) % 8
      let y2  := (k / 64) % 4
      let y3  := (k / 256) % 2
      let y0  := 2 * y0r + 1
      let r3  := (y0 + 2 * y1 + 4 * y2 + 8 * y3) * (y0 + 2 * y1 + 4 * y2 + 8 * y3)
      let r4  := (y0 + 64 - 2 * y1 + 4 * y2 + 64 - 8 * y3) * (y0 + 64 - 2 * y1 + 4 * y2 + 64 - 8 * y3)
      let r3_45 := (r3 / 16) % 4
      let r4_45 := (r4 / 16) % 4
      let inp := k + 512 * r3_45 + 2048 * r4_45
      let mid := inp - (if inp.testBit 5 then 32 else 0) - (if inp.testBit 7 then 128 else 0)
      safeProgG y12ExtClearCore inp &&
      (simProgG y12ExtClearCore inp == mid) &&
      safeProgG y12ExtRestoreCore mid &&
      (simProgG y12ExtRestoreCore mid == inp)) = true := by
  decide +kernel

/-! ## 3. `y3MsbClearCore` / `y3MsbRestoreCore` (`-2 T` net via `+1` clean wire) -/

def y3MsbClearCore : Program := [
  .measureX 2 [] [.Z 0, .Z 1, .CZ 0 1]]

def y3MsbRestoreCore : Program := [
  .X 0, .X 1, .CCX 0 1 2, .X 2, .X 1, .X 0]

theorem y3MsbCore_check :
    (List.range 4).all (fun mask =>
      let b0 := mask % 2
      let b1 := (mask / 2) % 2
      let y := if b0 == 1 || b1 == 1 then 1 else 0
      let inp := mask + 4 * y
      safeProgG y3MsbClearCore inp &&
      (simProgG y3MsbClearCore inp == mask) &&
      safeProgG y3MsbRestoreCore mask &&
      (simProgG y3MsbRestoreCore mask == inp)) = true := by
  decide +kernel

/-! ## 4. `addOopR1Skip1Core` (`-1 T`), `exactDiv3/9/15TopCutCore` (`-9 T`) -/

def addOopR1Skip1Core : Program := [
  .CX 0 4, .CX 1 4, .CX 2 5, .CX 3 5]

def exactDiv3Top1CutCore : Program := [
  .CX 2 3, .CX 2 1, .CX 2 0,
  .measureX 3 [] [.CZ 0 1],
  .CX 2 0, .CX 2 1]

def exactDiv9Top4CutCore : Program := [
  .CX 1 5, .CX 2 6, .CX 3 7,
  .measureX 8 [] [.CZ 3 7],
  .measureX 7 [] [.CZ 2 6],
  .measureX 6 [] [.CZ 1 5],
  .CX 4 5, .CX 4 3, .CX 4 0,
  .measureX 5 [] [.CZ 0 3],
  .CX 4 0, .CX 4 3]

def exactDiv15Top4CutCore : Program := [
  .CX 1 6, .CX 2 7, .CX 3 8, .CX 4 9,
  .X 3, .measureX 9 [] [.CZ 3 8], .X 3,
  .X 2, .measureX 8 [] [.CZ 2 7], .X 2,
  .X 1, .measureX 7 [] [.CZ 1 6], .X 1,
  .CX 4 6, .CX 4 5, .X 0, .CX 4 0,
  .measureX 6 [] [.CZ 5 0],
  .CX 4 0, .X 0, .CX 4 5]

theorem exactDivCuts_check :
    ((List.range 8).all (fun mask =>
      let q129 := mask % 2; let q130 := (mask / 2) % 2; let c130 := (mask / 4) % 2
      let a131 := (q129 + q130 + c130) / 2; let inp := mask + 8 * a131
      safeProgG exactDiv3Top1CutCore inp && (simProgG exactDiv3Top1CutCore inp == mask))) &&
    ((List.range 32).all (fun mask =>
      let q125 := mask % 2; let q126 := (mask / 2) % 2; let q127 := (mask / 4) % 2
      let q128 := (mask / 8) % 2; let c128 := (mask / 16) % 2
      let c129 := (q128 + q125 + c128) / 2; let a129 := (q126 + c129) % 2
      let c130 := (q126 + c129) / 2; let a130 := (q127 + c130) % 2
      let c131 := (q127 + c130) / 2; let a131 := (q128 + c131) % 2; let a132 := (q128 + c131) / 2
      let inp := mask + 32 * a129 + 64 * a130 + 128 * a131 + 256 * a132
      safeProgG exactDiv9Top4CutCore inp && (simProgG exactDiv9Top4CutCore inp == mask))) &&
    ((List.range 64).all (fun mask =>
      let q123 := mask % 2; let q124 := (mask / 2) % 2; let q125 := (mask / 4) % 2
      let q126 := (mask / 8) % 2; let q127 := (mask / 16) % 2; let c127 := (mask / 32) % 2
      let a127 := (q127 + q123 + c127) % 2; let c128 := (a127 + q127 + c127) / 2
      let a128 := (q124 + c128) % 2; let c129 := (a128 + c128) / 2
      let a129 := (q125 + c129) % 2; let c130 := (a129 + c129) / 2
      let a130 := (q126 + c130) % 2; let c131 := (a130 + c130) / 2
      let a131 := (q127 + c131) % 2; let c132 := (a131 + c131) / 2
      if c132 != 0 then true
      else
        let inp := mask + 64 * a128 + 128 * a129 + 256 * a130 + 512 * a131
        safeProgG exactDiv15Top4CutCore inp && (simProgG exactDiv15Top4CutCore inp == mask))) = true := by
  decide +kernel

/-! ## 5. Additive `mRestore9Opt` & `coreO24_KWithMid_y0Opt` (`-1 T` drop-in, zero `MainT4` rebuild) -/

def mRestore9Opt (M : List Wire) (L : LeafRegs) : Program :=
  renameProgram (fun i => (y0Ws M L).getD i 0) y0RestoreCoreOpt ++
  renameProgram (fun i => (y12Ws M L).getD i 0) y12RestoreCore

theorem mRestore9Opt_stat {U : List Wire} (M : List Wire) (L : LeafRegs)
    (hctx : CtxOK U (M ++ W4_Toom4_Square.leafRegsWires L))
    (hM : M.length = 255) (hL : W4_Toom4_Square.LeafRegsLen L) :
    ProgStat U (mRestore9Opt M L) ⟨5, 0, 58⟩ := by
  have hc0 := y0Ws_ctx M L hctx
  have hc12 := y12Ws_ctx M L hctx hM hL
  have hl0 : (y0Ws M L).length = 13 := by simp [y0Ws, hM, hL.1]
  have hl12 : (y12Ws M L).length = 9 := rfl
  have s0R := rename_prog_stat 13 y0RestoreCoreOpt (y0Ws M L) ⟨4, 0, 46⟩ hl0 hc0
    y0RestoreCoreOpt_wires y0RestoreCoreOpt_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have s12R := rename_prog_stat 9 y12RestoreCore (y12Ws M L) ⟨1, 0, 12⟩ hl12 hc12
    y12RestoreCore_wires y12RestoreCore_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (s0R.append s12R).of_eq rfl

private theorem r0PosVal_mod64_loc (y : Nat) (hy : y < 2 ^ 63) :
    OptSquareR34.PosR0.r0PosVal y % 64 = (((y % 128) * (y % 128) + y % 128) / 2 + 63) % 64 := by
  have htri : (y * y + y) / 2 % 64 = ((y % 128) * (y % 128) + y % 128) / 2 % 64 := by
    have hsp := (Nat.mod_add_div y 128).symm
    conv_lhs => rw [hsp]
    set x := y % 128; set q := y / 128
    have hp : (x + 128 * q) * (x + 128 * q) + (x + 128 * q) =
        (x * x + x) + 2 * (64 * (q * (2 * x + 128 * q + 1))) := by ring
    rw [hp, Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_mod_self_left]
  rw [OptSquareR34.PosR0.r0PosVal_eq_ite y hy]
  by_cases h0 : y = 0
  · subst h0; norm_num
  · rw [if_neg h0]
    have hpos : 1 ≤ (y * y + y) / 2 := by
      have hy1 : 1 ≤ y := Nat.pos_of_ne_zero h0
      have : 1 ≤ y * y := Nat.mul_pos hy1 hy1
      omega
    omega

private theorem tb_eq_of_div_mod_loc {a b i j : Nat} (h : (a / 2 ^ i) % 2 = (b / 2 ^ j) % 2) :
    a.testBit i = b.testBit j := by
  simp only [Nat.testBit_eq_decide_div_mod_eq, h]

theorem mBorrow9_opt_cancels (M : List Wire) (L : LeafRegs)
    (hnd : (M ++ W4_Toom4_Sem7a.leafRegsWires L).Nodup)
    (hM : M.length = 255) (hL : W4_Toom4_Sem7a.LeafRegsLen L)
    (s : State)
    (hLv : OptSquareR34.LeafValuesR34 (W4_Toom4_Sem7a.y0rOf (regValue M s.basis))
      (W4_Toom4_Sem7a.y1Of (regValue M s.basis))
      (W4_Toom4_Sem7a.y2Of (regValue M s.basis))
      (W4_Toom4_Sem7a.y3Of (regValue M s.basis)) L s.basis) :
    Cancels (mBorrow9 M L) (mRestore9Opt M L) s := by
  obtain ⟨hB_sp, hB_can⟩ := mBorrow9_spec M L hnd hM hL s hLv
  have hc_self : CtxOK (M ++ W4_Toom4_Square.leafRegsWires L) (M ++ W4_Toom4_Square.leafRegsWires L) := ⟨hnd, fun _ h => h⟩
  have hnd0 : (y0Ws M L).Nodup := (y0Ws_ctx M L hc_self).nodup
  have hl0 : (y0Ws M L).length = 13 := by simp [y0Ws, hM, hL.1]
  have hndM : M.Nodup := (List.nodup_append.mp hnd).1
  set mV := regValue M s.basis
  set y0rV := W4_Toom4_Sem7a.y0rOf mV
  have hmV_lt : mV < 2 ^ 255 := by simpa [hM] using OptSquareCore.regValue_lt M s.basis
  obtain ⟨hy0_lt, _, _, _, _, _⟩ := W4_Toom4_Arith7.odd_limb_decomp mV hmV_lt
  set x := y0rV % 128
  have hx_lt : x < 128 := Nat.mod_lt _ (by decide)
  set rv := ((x * x + x) / 2 + 63) % 64
  have hrv_eq : regValue L.r0Hi s.basis % 64 = rv := by rw [hLv.1]; exact r0PosVal_mod64_loc y0rV hy0_lt
  set inp0 := x + 128 * rv
  set mid0 := (x % 2) + 128 * rv
  have hchkOpt := List.all_eq_true.mp y0CoreOpt_check x (List.mem_range.mpr hx_lt)
  dsimp only at hchkOpt; simp only [Bool.and_eq_true, beq_iff_eq] at hchkOpt
  obtain ⟨⟨_, hs0ROpt⟩, hsim0ROpt⟩ := hchkOpt
  have hchkOrig := List.all_eq_true.mp y0Core_check x (List.mem_range.mpr hx_lt)
  dsimp only at hchkOrig; simp only [Bool.and_eq_true, beq_iff_eq] at hchkOrig
  obtain ⟨⟨_, hs0R⟩, hsim0R⟩ := hchkOrig
  intro m1 m2
  set o := run (mBorrow9 M L) m1 s
  obtain ⟨ho_ph, ho_m9, ho_fr⟩ := hB_sp m1
  have hy0_get : ∀ i, i < 13 → (y0Ws M L).getD i 0 = if i < 7 then M.getD i 0 else L.r0Hi.getD (i - 7) 0 := by
    intro i hi; dsimp only [y0Ws]
    by_cases h7 : i < 7
    · rw [if_pos h7, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_take, hM, hL.1]; omega),
          List.getElem_append_left (by simp only [List.length_take, hM]; omega), List.getElem_take,
          List.getD_eq_getElem _ _ (by omega)]
    · rw [if_neg h7, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_take, hM, hL.1]; omega),
          List.getElem_append_right (by simp only [List.length_take, hM]; omega), List.getElem_take,
          List.getD_eq_getElem _ _ (by have := hL.1; omega)]
      simp [hM]
  have hag_mid : ∀ i, i < 13 → o.basis ((y0Ws M L).getD i 0) = mid0.testBit i := by
    intro i hi; rw [hy0_get i hi]
    by_cases h7 : i < 7
    · rw [if_pos h7]
      match i with
      | 0 =>
        have hnm : M.getD 0 0 ∉ m9Of M := by
          intro hm; rcases List.mem_map.mp hm with ⟨j, hj, he⟩
          have hjlt : j < 255 := of_decide_eq_true (List.all_eq_true.mp (by decide : m9Idxs.all (· < 255) = true) j hj)
          have h0j := getD_inj_of_nodup hndM (by omega) (by omega) he
          subst h0j; exact absurd hj (by decide)
        rw [ho_fr _ hnm, (regValue_testBit M s.basis 0 (by omega)).symm]
        have hxm : mV % 2 = x % 2 := by
          have h1 : mV % 128 = x := (Nat.mod_mod_of_dvd mV (⟨2 ^ 56, by norm_num⟩ : 128 ∣ 2 ^ 63)).symm
          omega
        exact tb_eq_of_div_mod_loc (by dsimp only [mid0]; omega)
      | 1 => rw [ho_m9 _ (List.mem_map.mpr ⟨1, by decide, rfl⟩)]; symm; simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]; dsimp only [mid0]; omega
      | 2 => rw [ho_m9 _ (List.mem_map.mpr ⟨2, by decide, rfl⟩)]; symm; simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]; dsimp only [mid0]; omega
      | 3 => rw [ho_m9 _ (List.mem_map.mpr ⟨3, by decide, rfl⟩)]; symm; simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]; dsimp only [mid0]; omega
      | 4 => rw [ho_m9 _ (List.mem_map.mpr ⟨4, by decide, rfl⟩)]; symm; simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]; dsimp only [mid0]; omega
      | 5 => rw [ho_m9 _ (List.mem_map.mpr ⟨5, by decide, rfl⟩)]; symm; simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]; dsimp only [mid0]; omega
      | 6 => rw [ho_m9 _ (List.mem_map.mpr ⟨6, by decide, rfl⟩)]; symm; simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]; dsimp only [mid0]; omega
      | _ + 7 => omega
    · rw [if_neg h7]
      have hnm : L.r0Hi.getD (i - 7) 0 ∉ m9Of M := fun hm =>
        (List.nodup_append.mp hnd).2.2 _ (m9Of_sub hM _ hm) _
          (by simp only [W4_Toom4_Sem7a.leafRegsWires, List.mem_append,
               getD_mem_of_lt (by have := hL.1; omega : i - 7 < L.r0Hi.length), true_or]) rfl
      rw [ho_fr _ hnm, ← regValue_testBit L.r0Hi s.basis (i - 7) (by have := hL.1; omega)]
      apply tb_eq_of_div_mod_loc
      generalize regValue L.r0Hi s.basis = r_val at hrv_eq ⊢
      have hrv_val : rv = r_val % 64 := hrv_eq.symm
      dsimp only [mid0]
      rw [hrv_val]
      match i with
      | 7 => simp only [Nat.reduceSub, Nat.reducePow]; clear * -; omega
      | 8 => simp only [Nat.reduceSub, Nat.reducePow]; clear * -; omega
      | 9 => simp only [Nat.reduceSub, Nat.reducePow]; clear * -; omega
      | 10 => simp only [Nat.reduceSub, Nat.reducePow]; clear * -; omega
      | 11 => simp only [Nat.reduceSub, Nat.reducePow]; clear * -; omega
      | 12 => simp only [Nat.reduceSub, Nat.reducePow]; clear * -; omega
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega
      | _ + 13 => omega
  have hmcOpt : measurementCount (renameProgram (fun i => (y0Ws M L).getD i 0) y0RestoreCoreOpt) = 0 := by
    rw [(renameProgram_counts _ _).2]; decide
  have hmcOrig : measurementCount (renameProgram (fun i => (y0Ws M L).getD i 0) y0RestoreCore) = 0 := by
    rw [(renameProgram_counts _ _).2]; decide
  have hStepEq : run (renameProgram (fun i => (y0Ws M L).getD i 0) y0RestoreCoreOpt) [] o =
      run (renameProgram (fun i => (y0Ws M L).getD i 0) y0RestoreCore) [] o := by
    obtain ⟨hp1, hb1, ho1⟩ := rename_safeProg_run 13 y0RestoreCoreOpt (y0Ws M L) hl0 hnd0 y0RestoreCoreOpt_wires mid0 hs0ROpt o [] hag_mid
    obtain ⟨hp2, hb2, ho2⟩ := rename_safeProg_run 13 y0RestoreCore (y0Ws M L) hl0 hnd0 y0RestoreCore_wires mid0 hs0R o [] hag_mid
    refine state_ext (hp1.trans hp2.symm) (funext fun w => ?_)
    by_cases hw : w ∈ y0Ws M L
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      rw [← List.getD_eq_getElem _ 0 hi, hb1 i (hl0 ▸ hi), hb2 i (hl0 ▸ hi), hsim0ROpt, hsim0R]
    · exact (ho1 w hw).trans (ho2 w hw).symm
  have hEq : run (mRestore9Opt M L) m2 o = run (mRestore9 M L) m2 o := by
    unfold mRestore9Opt mRestore9
    rw [run_append, run_append, hmcOpt, hmcOrig, List.take_zero, List.drop_zero, hStepEq]
  exact hEq.trans (hB_can m1 m2)

def coreO24_KOfMid_y0Opt (V : Nat) (out M : List Wire) (G : Wire) (pool : Pool) (midP : Program) : Program :=
  let leafRegs := (toom4LeavesMake M pool).2.2.1
  let p37 := (toom4LeavesMake M pool).2.2.2
  let leafRegsBack := (OptSquareCFull.toom4BackTupleCFullOf V out M G pool).1
  let p44 := (OptSquareCFull.toom4BackTupleCFullOf V out M G pool).2
  let mk := (toom4LeavesMakeK M leafRegs p37 ++ mBorrow9 M leafRegs) ++ swapList (kept9Of p37) (m9Of M)
  let mid := midP ++
    routePerm (W4_Toom4_Square.leafRegsWires leafRegsBack ++ p44) (W4_Toom4_Square.leafRegsWires leafRegs ++ p37)
  let cl := swapList (kept9Of p37) (m9Of M) ++ (mRestore9Opt M leafRegs ++ toom4LeavesClearK M leafRegs p37)
  mk ++ mid ++ cl

def coreO24_KWithMid_y0Opt (V : Nat) (midP : Program) : Program :=
  coreO24_KOfMid_y0Opt V toom4Out toom4M toom4G OptSquare.cleanPool1003 midP

def coreKTotalCntY0Opt : Counts :=
  let mk := (toom4LeavesMakeKCnt.add ⟨0, 4, 53⟩).add ⟨0, 0, 27⟩
  let mid := (OptSquareCFull.buildToom4MidCntCFull 83).2.1.add ⟨0, 0, 3009⟩
  let cl := (⟨0, 0, 27⟩ : Counts).add ((⟨5, 0, 58⟩ : Counts).add toom4LeavesClearKCnt)
  (mk.add mid).add cl

theorem coreKY0Opt_tc_val : coreKTotalCntY0Opt.tc = 41615 := by decide +kernel
theorem coreKY0Opt_mc_le : coreKTotalCntY0Opt.mc ≤ 41514 := by decide +kernel
theorem coreKY0Opt_sl_le : coreKTotalCntY0Opt.sl ≤ 650000 := by decide +kernel

attribute [local irreducible] toom4Out toom4M OptSquare.cleanPool1003 toom4LeavesMake
  OptSquareCFull.toom4BackTupleCFullOf OptSquareCFull.toom4MidCFullOf
  toom4LeavesMakeK toom4LeavesClearK mBorrow9 mRestore9Opt swapList
  OptSquare.toom4U_1003 in
theorem coreO24_K_y0Opt_static (V : Nat) :
    (∀ w ∈ wires (coreO24_KWithMid_y0Opt V (OptSquareCFull.toom4MidCFullOf V toom4Out toom4M toom4G OptSquare.cleanPool1003)), w ∈ OptSquare.toom4U_1003) ∧
    GatePhysical (coreO24_KWithMid_y0Opt V (OptSquareCFull.toom4MidCFullOf V toom4Out toom4M toom4G OptSquare.cleanPool1003)) ∧
    toffoliCount (coreO24_KWithMid_y0Opt V (OptSquareCFull.toom4MidCFullOf V toom4Out toom4M toom4G OptSquare.cleanPool1003)) = 41615 ∧
    measurementCount (coreO24_KWithMid_y0Opt V (OptSquareCFull.toom4MidCFullOf V toom4Out toom4M toom4G OptSquare.cleanPool1003)) ≤ 41514 ∧
    Challenge.gateSlots (coreO24_KWithMid_y0Opt V (OptSquareCFull.toom4MidCFullOf V toom4Out toom4M toom4G OptSquare.cleanPool1003)) ≤ 650000 := by
  have hctx := OptSquare.toom4U_1003_ctxOK
  have hnd := OptSquare.toom4AllWires_1003_nodup
  have hMkZ := W4_Toom4_Sem7a.toom4LeavesMake_spec toom4M OptSquare.cleanPool1003
    (nodup_le hnd (fun w => by simp only [List.count_append]; omega))
    toom4M_length (by rw [OptSquare.cleanPool1003_length]; decide) ⟨false, fun _ => false⟩ [] (fun _ _ => rfl)
  obtain ⟨hL_len, hp37_l, hPerm1, _, _, _, _⟩ := hMkZ
  set leafRegs := (toom4LeavesMake toom4M OptSquare.cleanPool1003).2.2.1
  set p37 := (toom4LeavesMake toom4M OptSquare.cleanPool1003).2.2.2
  have hp37_83 : p37.length = 83 := by dsimp only [p37]; rw [hp37_l, OptSquare.cleanPool1003_length]
  have hPerm1_c : ∀ w, (W4_Toom4_Square.leafRegsWires leafRegs).count w + p37.count w = OptSquare.cleanPool1003.count w := fun w => by
    have := hPerm1.count_eq (a := w)
    simp only [W4_Toom4_Sem7a.leafRegsWires, W4_Toom4_Square.leafRegsWires, List.count_append] at this ⊢; exact this
  have hc_MLp := hctx.of_count_le (l2 := toom4M ++ W4_Toom4_Square.leafRegsWires leafRegs ++ p37)
    (fun w => by have := hPerm1_c w; simp only [List.count_append]; omega)
  have hc_ML := hc_MLp.of_count_le (l2 := toom4M ++ W4_Toom4_Square.leafRegsWires leafRegs)
    (fun w => by simp only [List.count_append]; omega)
  obtain ⟨stLM, stLC⟩ := toom4LeavesK_stat toom4M leafRegs p37 hc_MLp toom4M_length hL_len hp37_83
  obtain ⟨stBM, _⟩ := mBorrow9_stat toom4M leafRegs hc_ML toom4M_length hL_len
  have stBC := mRestore9Opt_stat toom4M leafRegs hc_ML toom4M_length hL_len
  have hndMP : (toom4M ++ OptSquare.cleanPool1003).Nodup := nodup_le hnd (fun w => by simp only [List.count_append]; omega)
  have hk9_sub : ∀ w ∈ kept9Of p37, w ∈ p37 := fun w hw =>
    (List.mem_append.mp hw).elim List.mem_of_mem_take (fun h => List.mem_of_mem_drop (List.mem_of_mem_drop h))
  have hk9_nd : (kept9Of p37).Nodup := nodup_le hc_MLp.nodup (fun w => by
    have c1 := count_take_add_drop p37 6 w; have c2 := count_drop_le (p37.drop 6) 74 w
    simp only [kept9Of, kept6Of, kept3Of, List.count_append]; omega)
  have hm9_nd : (m9Of toom4M).Nodup := m9Of_nodup (List.nodup_append.mp hndMP).1 toom4M_length
  have hnd_sw : (kept9Of p37 ++ m9Of toom4M).Nodup := List.nodup_append.mpr ⟨hk9_nd, hm9_nd, fun a ha b hb he =>
    (List.nodup_append.mp hndMP).2.2 b (m9Of_sub toom4M_length b hb) a (hPerm1.subset (List.mem_append_right _ (hk9_sub a ha))) he.symm⟩
  have hk9_l : (kept9Of p37).length = 9 := by simp [kept9Of, kept6Of, kept3Of, hp37_83]
  have stSw : ProgStat OptSquare.toom4U_1003 (swapList (kept9Of p37) (m9Of toom4M)) ⟨0, 0, 27⟩ :=
    (swapList_stat (kept9Of p37) (m9Of toom4M) (by simp [hk9_l, m9Of, m9Idxs]) hnd_sw (fun w hw =>
      hc_MLp.sub w ((List.mem_append.mp hw).elim (fun h => by simp [hk9_sub w h])
        (fun h => by simp [m9Of_sub toom4M_length w h])))).of_eq (by simp [hk9_l])
  have hMid := OptSquareCFull.buildToom4MidCFull_stat V toom4Out toom4M toom4G OptSquare.cleanPool1003 83
    hctx toom4Out_length toom4M_length hL_len hp37_83 hPerm1_c OptSquareCFull.coreCFull_mid_ok
  set srcP := W4_Toom4_Square.leafRegsWires (OptSquareCFull.toom4BackTupleCFullOf V toom4Out toom4M toom4G OptSquare.cleanPool1003).1 ++
    (OptSquareCFull.toom4BackTupleCFullOf V toom4Out toom4M toom4G OptSquare.cleanPool1003).2
  set dstP := W4_Toom4_Square.leafRegsWires leafRegs ++ p37
  have hPerm_sd : List.Perm srcP dstP := List.perm_iff_count.mpr (fun w => by
    have h1 := hMid.2.2.2 w; have h2 := hPerm1_c w
    simp only [srcP, dstP, List.count_append]; omega)
  have hnd_dst : dstP.Nodup := hPerm1.nodup_iff.mpr (List.nodup_append.mp hndMP).2.1
  have hdst_l : dstP.length = 1003 := hPerm1.length_eq.trans OptSquare.cleanPool1003_length
  have stRt : OptSquareCFull.ProgStatLe OptSquare.toom4U_1003 (routePerm srcP dstP) ⟨0, 0, 3009⟩ := by
    have h := routePerm_statLe dstP srcP (hPerm_sd.nodup_iff.mpr hnd_dst) hPerm_sd
      (fun w hw => hctx.sub w (by simp [hPerm1.subset hw]))
    rw [hdst_l] at h
    exact h
  have stAll : OptSquareCFull.ProgStatLe OptSquare.toom4U_1003
      (coreO24_KWithMid_y0Opt V (OptSquareCFull.toom4MidCFullOf V toom4Out toom4M toom4G OptSquare.cleanPool1003))
      coreKTotalCntY0Opt :=
    ((((stLM.append stBM).append stSw).toLe.append (hMid.1.append stRt)).append
      (stSw.append (stBC.append stLC)).toLe)
  have hGP : GatePhysical (coreO24_KWithMid_y0Opt V (OptSquareCFull.toom4MidCFullOf V toom4Out toom4M toom4G OptSquare.cleanPool1003)) := by
    intro i hi; have h := stAll.phys i hi
    cases i with | X _ | measureX _ _ _ => exact trivial | CX _ _ => exact h | CCX _ _ _ => exact ⟨h.2.1, h.2.2⟩
  exact ⟨stAll.sub, hGP, stAll.tc.trans coreKY0Opt_tc_val, by rw [stAll.mc]; exact coreKY0Opt_mc_le, le_trans stAll.sl coreKY0Opt_sl_le⟩

private theorem replace_mid_static_y0 (U : List Wire) (mk mid0 mid1 rt cl : Program)
    (cT cM cS dT dM : Nat)
    (h0 : (∀ w ∈ wires (mk ++ (mid0 ++ rt) ++ cl), w ∈ U) ∧
          GatePhysical (mk ++ (mid0 ++ rt) ++ cl) ∧
          toffoliCount (mk ++ (mid0 ++ rt) ++ cl) = cT ∧
          measurementCount (mk ++ (mid0 ++ rt) ++ cl) ≤ cM ∧
          Challenge.gateSlots (mk ++ (mid0 ++ rt) ++ cl) ≤ cS)
    (hT : toffoliCount mid1 + dT = toffoliCount mid0)
    (hM : measurementCount mid1 + dM = measurementCount mid0)
    (hS : Challenge.gateSlots mid1 ≤ Challenge.gateSlots mid0)
    (hW : wires mid1 ⊆ wires mid0)
    (hGP : GatePhysical mid0 → GatePhysical mid1) :
    (∀ w ∈ wires (mk ++ (mid1 ++ rt) ++ cl), w ∈ U) ∧
    GatePhysical (mk ++ (mid1 ++ rt) ++ cl) ∧
    toffoliCount (mk ++ (mid1 ++ rt) ++ cl) = cT - dT ∧
    measurementCount (mk ++ (mid1 ++ rt) ++ cl) ≤ cM - dM ∧
    Challenge.gateSlots (mk ++ (mid1 ++ rt) ++ cl) ≤ cS := by
  obtain ⟨hU0, hG0, hT0, hM0, hS0⟩ := h0
  refine ⟨fun w hw => hU0 w ?_, ?_, ?_, ?_, ?_⟩
  · simp only [wires_append] at hw ⊢
    exact Finset.union_subset_union
      (Finset.union_subset_union (Finset.Subset.refl _)
        (Finset.union_subset_union hW (Finset.Subset.refl _)))
      (Finset.Subset.refl _) hw
  · simp only [gatePhysical_append] at hG0 ⊢
    exact ⟨⟨hG0.1.1, ⟨hGP hG0.1.2.1, hG0.1.2.2⟩⟩, hG0.2⟩
  · simp only [toffoliCount_append] at hT0 ⊢; clear * - hT0 hT; omega
  · simp only [measurementCount_append] at hM0 ⊢; clear * - hM0 hM; omega
  · simp only [Challenge.gateSlots_append] at hS0 ⊢; clear * - hS0 hS; omega

attribute [local irreducible] toom4Out toom4M OptSquare.cleanPool1003 toom4LeavesMake
  OptSquareCFull.toom4BackTupleCFullOf OptSquareCFull.toom4MidCFullOf
  toom4LeavesMakeK toom4LeavesClearK mBorrow9 mRestore9Opt swapList
  OptSquare.toom4U_1003 toffoliCount measurementCount Challenge.gateSlots wires GatePhysical in
theorem coreO24_KWithMid_y0Opt_static (V : Nat) (midP : Program) (dT dM : Nat)
    (hT : toffoliCount midP + dT =
      toffoliCount (OptSquareCFull.toom4MidCFullOf V toom4Out toom4M toom4G OptSquare.cleanPool1003))
    (hM : measurementCount midP + dM =
      measurementCount (OptSquareCFull.toom4MidCFullOf V toom4Out toom4M toom4G OptSquare.cleanPool1003))
    (hS : Challenge.gateSlots midP ≤
      Challenge.gateSlots (OptSquareCFull.toom4MidCFullOf V toom4Out toom4M toom4G OptSquare.cleanPool1003))
    (hW : wires midP ⊆
      wires (OptSquareCFull.toom4MidCFullOf V toom4Out toom4M toom4G OptSquare.cleanPool1003))
    (hGP : GatePhysical (OptSquareCFull.toom4MidCFullOf V toom4Out toom4M toom4G OptSquare.cleanPool1003) →
      GatePhysical midP) :
    (∀ w ∈ wires (coreO24_KWithMid_y0Opt V midP), w ∈ OptSquare.toom4U_1003) ∧
    GatePhysical (coreO24_KWithMid_y0Opt V midP) ∧
    toffoliCount (coreO24_KWithMid_y0Opt V midP) = 41615 - dT ∧
    measurementCount (coreO24_KWithMid_y0Opt V midP) ≤ 41514 - dM ∧
    Challenge.gateSlots (coreO24_KWithMid_y0Opt V midP) ≤ 650000 :=
  replace_mid_static_y0 OptSquare.toom4U_1003 _ _ midP _ _ 41615 41514 650000 dT dM
    (coreO24_K_y0Opt_static V) hT hM hS hW hGP

attribute [local irreducible] toom4LeavesMake OptSquareCFull.toom4MidCFullOf
  OptSquareCFull.toom4BackTupleCFullOf toom4LeavesMakeK toom4LeavesClearK
  mBorrow9 mRestore9Opt swapList in
theorem coreO24_KOfMid_y0Opt_spec (V : Nat)
    (out M : List Wire) (G : Wire) (pool : Pool) (U : List Wire) (midP : Program)
    (hctx : CtxOK U (out ++ M ++ [G] ++ pool))
    (hnd : (out ++ M ++ [G] ++ pool).Nodup)
    (hout : out.length = 256) (hM : M.length = 255) (hpoolLen : pool.length = 1003)
    (hMid_eq : ∀ (X Mval : Nat) (_hX : X < p) (_hM : Mval < 2 ^ 255) (s1 : State) (m' : List Bool),
      regValue out s1.basis = X →
      s1.basis ((M.drop 62).headD 0) = decide (2 ^ 62 ≤ W4_Toom4_Sem7a.y0rOf Mval) →
      (s1.basis ((M.drop 191).headD 0)).toNat = W4_Toom4_Sem7a.y3Of Mval % 2 →
      OptSquareR34.LeafValuesR34 (W4_Toom4_Sem7a.y0rOf Mval) (W4_Toom4_Sem7a.y1Of Mval)
        (W4_Toom4_Sem7a.y2Of Mval) (W4_Toom4_Sem7a.y3Of Mval) (toom4LeavesMake M pool).2.2.1 s1.basis →
      W4_Toom4_Sem.AllZero (toom4LeavesMake M pool).2.2.2 s1.basis →
      ∃ m0, run midP m' s1 = run (OptSquareCFull.toom4MidCFullOf V out M G pool) m0 s1) :
    ∀ (X Mval : Nat) (Bc : Bool) (_hX : X < p) (_hM : Mval < 2 ^ 255)
      (s0 : State) (m : List Bool),
      s0.basis G = Bc → regValue out s0.basis = X → regValue M s0.basis = Mval →
      (∀ q ∈ pool, s0.basis q = false) →
      (run (coreO24_KOfMid_y0Opt V out M G pool midP) m s0).phase = s0.phase ∧
      regValue out (run (coreO24_KOfMid_y0Opt V out M G pool midP) m s0).basis =
        p - 1 - ((X + p - (if Bc then ((2 * Mval + 1) * (2 * Mval + 1) + 2 ^ 193 * V + foldDelta) % p else 0)) % p) ∧
      ∀ q, q ∉ out → (run (coreO24_KOfMid_y0Opt V out M G pool midP) m s0).basis q = s0.basis q := by
  intro X Mval Bc hX hMlt s0 m hG hOut hMval hPool0
  set leafRegs := (toom4LeavesMake M pool).2.2.1
  set p37 := (toom4LeavesMake M pool).2.2.2
  set leafRegsBack := (OptSquareCFull.toom4BackTupleCFullOf V out M G pool).1
  set p44 := (OptSquareCFull.toom4BackTupleCFullOf V out M G pool).2
  have hMkZ := W4_Toom4_Sem7a.toom4LeavesMake_spec M pool
    (nodup_le hnd (fun w => by simp only [List.count_append]; omega))
    hM (by omega) ⟨false, fun _ => false⟩ [] (fun _ _ => rfl)
  obtain ⟨hL_len, hp37_l, hPerm1, _, _, _, _⟩ := hMkZ
  have hp37_83 : p37.length = 83 := by dsimp only [p37]; rw [hp37_l, hpoolLen]
  have hPerm1_c : ∀ w, (W4_Toom4_Square.leafRegsWires leafRegs).count w + p37.count w = pool.count w := fun w => by
    have := hPerm1.count_eq (a := w)
    simp only [W4_Toom4_Sem7a.leafRegsWires, W4_Toom4_Square.leafRegsWires, List.count_append] at this ⊢; exact this
  set S := M ++ pool
  have hndS : S.Nodup := nodup_le hnd (fun w => by simp only [S, List.count_append]; omega)
  have hcS : CtxOK S S := ⟨hndS, fun _ h => h⟩
  have hc_MLp : CtxOK S (M ++ W4_Toom4_Square.leafRegsWires leafRegs ++ p37) :=
    hcS.of_count_le (fun w => by have := hPerm1_c w; simp only [S, List.count_append]; omega)
  have hc_ML : CtxOK S (M ++ W4_Toom4_Square.leafRegsWires leafRegs) :=
    hc_MLp.of_count_le (fun w => by simp only [List.count_append]; omega)
  have hk9_l : (kept9Of p37).length = 9 := by simp [kept9Of, kept6Of, kept3Of, hp37_83]
  have hm9_l : (m9Of M).length = 9 := rfl
  have hk9_sub : ∀ w ∈ kept9Of p37, w ∈ p37 := fun w hw =>
    (List.mem_append.mp hw).elim List.mem_of_mem_take (fun h => List.mem_of_mem_drop (List.mem_of_mem_drop h))
  have hk9_nd : (kept9Of p37).Nodup := nodup_le hc_MLp.nodup (fun w => by
    have c1 := count_take_add_drop p37 6 w; have c2 := count_drop_le (p37.drop 6) 74 w
    simp only [kept9Of, kept6Of, kept3Of, List.count_append]; omega)
  have hm9_nd : (m9Of M).Nodup := m9Of_nodup (List.nodup_append.mp hndS).1 hM
  have hnd_sw : (kept9Of p37 ++ m9Of M).Nodup := List.nodup_append.mpr ⟨hk9_nd, hm9_nd, fun a ha b hb he =>
    (List.nodup_append.mp hndS).2.2 b (m9Of_sub hM b hb) a (hPerm1.subset (List.mem_append_right _ (hk9_sub a ha))) he.symm⟩
  have hsw_sub : ∀ w ∈ kept9Of p37 ++ m9Of M, w ∈ S := fun w hw =>
    (List.mem_append.mp hw).elim (fun h => List.mem_append_right _ (hPerm1.subset (List.mem_append_right _ (hk9_sub w h))))
      (fun h => List.mem_append_left _ (m9Of_sub hM w h))
  obtain ⟨stLM, stLC⟩ := toom4LeavesK_stat M leafRegs p37 hc_MLp hM hL_len hp37_83
  obtain ⟨stBM, _⟩ := mBorrow9_stat M leafRegs hc_ML hM hL_len
  have stBC := mRestore9Opt_stat M leafRegs hc_ML hM hL_len
  have stSw := swapList_stat (kept9Of p37) (m9Of M) (by omega) hnd_sw hsw_sub
  set mk := (toom4LeavesMakeK M leafRegs p37 ++ mBorrow9 M leafRegs) ++ swapList (kept9Of p37) (m9Of M)
  set cl := swapList (kept9Of p37) (m9Of M) ++ (mRestore9Opt M leafRegs ++ toom4LeavesClearK M leafRegs p37)
  have hmk_w := ((stLM.append stBM).append stSw).sub
  have hcl_w := (stSw.append (stBC.append stLC)).sub
  obtain ⟨hL_sp, hL_can⟩ := toom4LeavesK_spec M leafRegs p37 hc_MLp.nodup hM hL_len hp37_83 s0
    (fun w hw => hPool0 w (hPerm1.subset (List.mem_append_left _ hw)))
    (fun w hw => hPool0 w (hPerm1.subset (List.mem_append_right _ hw)))
  have hL_eq := run_eq_nil_of_phase (fun m' => (hL_sp m').1)
  set sa := run (toom4LeavesMakeK M leafRegs p37) [] s0
  obtain ⟨hsa_ph, hsa_Lv, hsa_p74, hsa_fr⟩ := hL_sp []
  have hsa_M : regValue M sa.basis = regValue M s0.basis := OptSquareCore.regValue_congr M _ _ (fun w hw =>
    hsa_fr w (fun hm => (List.nodup_append.mp hndS).2.2 w hw w
      (hPerm1.subset ((List.mem_append.mp hm).elim (List.mem_append_left _) (fun h => List.mem_append_right _ (hk9_sub w h)))) rfl))
  obtain ⟨hB_sp, _⟩ := mBorrow9_spec M leafRegs hc_ML.nodup hM hL_len sa (by rw [hsa_M]; exact hsa_Lv)
  have hB_can := mBorrow9_opt_cancels M leafRegs hc_ML.nodup hM hL_len sa (by rw [hsa_M]; exact hsa_Lv)
  have hB_eq := run_eq_nil_of_phase (fun m' => (hB_sp m').1)
  set sb := run (mBorrow9 M leafRegs) [] sa
  obtain ⟨hsb_ph, hsb_m9, hsb_fr⟩ := hB_sp []
  have hSw_sp := fun m' => swapList_run (kept9Of p37) (m9Of M) (by omega) hnd_sw m' sb
  have hmk_ph : ∀ m', (run mk m' s0).phase = s0.phase := fun m' => by
    dsimp only [mk]; rw [run_append, run_append, hL_eq, hB_eq]
    exact (hSw_sp _).1.trans (hsb_ph.trans hsa_ph)
  have hmk_can : Cancels mk cl s0 :=
    Cancels.seq (Cancels.seq hL_can (fun m1 => by rw [hL_eq]; exact hB_can))
      (fun m12 => by rw [run_append, hL_eq, hB_eq]; exact swapList_self_inv _ _ (by omega) hnd_sw sb)
  set s1 := run mk [] s0
  have hs1_eq : s1 = run (swapList (kept9Of p37) (m9Of M)) [] sb := by
    simp [s1, mk, run_append, sa, sb]
  obtain ⟨_, hs1_idx, hs1_fr⟩ := hSw_sp []
  have hdisj_out_S : ∀ w ∈ out, w ∉ S := count_disj hnd (fun w => by simp only [S, List.count_append]; omega)
  have hG_nS : G ∉ S := count_disj hnd (A := [G]) (B := S) (fun w => by simp only [S, List.count_append]; omega) G (by simp)
  have hs1_G : s1.basis G = Bc := (run_preserves_outside mk [] s0 G (fun hm => hG_nS (hmk_w _ hm))).trans hG
  have hs1_out : regValue out s1.basis = X :=
    (OptSquareCore.regValue_congr out _ _ (fun w hw => run_preserves_outside mk [] s0 w (fun hm => hdisj_out_S w hw (hmk_w _ hm)))).trans hOut
  have hs1_M_keep : ∀ w ∈ M, w ∉ m9Of M → s1.basis w = s0.basis w := fun w hw hnm => by
    have hnk : w ∉ kept9Of p37 := fun hm => (List.nodup_append.mp hndS).2.2 w hw w (hPerm1.subset (List.mem_append_right _ (hk9_sub w hm))) rfl
    rw [hs1_eq, hs1_fr w (by simp [hnk, hnm]), hsb_fr w hnm,
        hsa_fr w (fun hm => (List.nodup_append.mp hndS).2.2 w hw w
          (hPerm1.subset ((List.mem_append.mp hm).elim (List.mem_append_left _) (fun h => List.mem_append_right _ (hk9_sub w h)))) rfl)]
  obtain ⟨hn62, hn191⟩ := m9Of_not_62_191 (List.nodup_append.mp hndS).1 hM
  have hs1_y0r62 : s1.basis ((M.drop 62).headD 0) = decide (2 ^ 62 ≤ W4_Toom4_Sem7a.y0rOf Mval) := by
    rw [hs1_M_keep _ (headD_drop_mem_l M 62 (by omega)) hn62, ← hMval]
    exact (OptSquareR34.PosR0.headD_drop_62_spec M hM s0.basis).2
  have hs1_y30 : (s1.basis ((M.drop 191).headD 0)).toNat = W4_Toom4_Sem7a.y3Of Mval % 2 := by
    rw [hs1_M_keep _ (headD_drop_mem_l M 191 (by omega)) hn191, ← hMval]
    exact (W4_Toom4_Sem7a.headD_drop_191_spec M hM s0.basis).2
  have hs1_Lv : OptSquareR34.LeafValuesR34 (W4_Toom4_Sem7a.y0rOf Mval) (W4_Toom4_Sem7a.y1Of Mval)
      (W4_Toom4_Sem7a.y2Of Mval) (W4_Toom4_Sem7a.y3Of Mval) leafRegs s1.basis := by
    have hmap : (W4_Toom4_Sem7a.leafRegsWires leafRegs).map s1.basis = (W4_Toom4_Sem7a.leafRegsWires leafRegs).map sa.basis :=
      List.map_congr_left (fun w hw => by
        have hnm : w ∉ m9Of M := fun hm => (List.nodup_append.mp hndS).2.2 w (m9Of_sub hM w hm) w (hPerm1.subset (List.mem_append_left _ hw)) rfl
        have hnk : w ∉ kept9Of p37 := fun hm =>
          count_disj hc_MLp.nodup (A := W4_Toom4_Square.leafRegsWires leafRegs) (B := p37)
            (fun u => by simp only [List.count_append]; omega) w hw (hk9_sub w hm)
        rw [hs1_eq, hs1_fr w (by simp [hnk, hnm]), hsb_fr w hnm])
    exact leafValuesR34_of_map hL_len hL_len hmap (by rw [← hMval]; exact hsa_Lv)
  have hs1_p37_0 : W4_Toom4_Sem.AllZero p37 s1.basis := by
    intro w hw
    by_cases hwk : w ∈ kept9Of p37
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwk
      rw [hs1_eq, (hs1_idx i hi).1]; exact hsb_m9 _ (List.getElem_mem _)
    · have hw74 : w ∈ p74Of p37 := by
        have hsp1 := (List.take_append_drop 6 p37).symm
        rw [hsp1] at hw
        rcases List.mem_append.mp hw with h | h
        · exact absurd (List.mem_append_left _ h) hwk
        · rw [← List.take_append_drop 74 (p37.drop 6)] at h
          exact (List.mem_append.mp h).elim id (fun h2 => absurd (List.mem_append_right _ h2) hwk)
      have hnm : w ∉ m9Of M := fun hm => (List.nodup_append.mp hndS).2.2 w (m9Of_sub hM w hm) w (hPerm1.subset (List.mem_append_right _ hw)) rfl
      rw [hs1_eq, hs1_fr w (by simp [hwk, hnm]), hsb_fr w hnm]; exact hsa_p74 w hw74
  set srcP := W4_Toom4_Square.leafRegsWires leafRegsBack ++ p44
  set dstP := W4_Toom4_Square.leafRegsWires leafRegs ++ p37
  set mid := midP ++ routePerm srcP dstP
  have hMid_sp := fun m' => OptSquareCFull.toom4MidCFullOf_spec_K V out M G pool U hctx hnd hout hM hpoolLen
    X Mval Bc hX hMlt s1 m' hs1_G hs1_out hs1_y0r62 hs1_y30 hs1_Lv hs1_p37_0
  have hMid_nil : ∀ m0, run (OptSquareCFull.toom4MidCFullOf V out M G pool) m0 s1 =
      run (OptSquareCFull.toom4MidCFullOf V out M G pool) [] s1 :=
    run_eq_nil_of_phase (fun m0 => (hMid_sp m0).1)
  have hMid_eq' : ∀ m', run midP m' s1 = run (OptSquareCFull.toom4MidCFullOf V out M G pool) [] s1 := fun m' => by
    obtain ⟨m0, hm0⟩ := hMid_eq X Mval hX hMlt s1 m' hs1_out hs1_y0r62 hs1_y30 hs1_Lv hs1_p37_0
    exact hm0.trans (hMid_nil m0)
  have hPerm_sd : List.Perm srcP dstP := (hMid_sp []).2.2.2.1.trans hPerm1.symm
  have hnd_src : srcP.Nodup := (hMid_sp []).2.2.2.1.nodup_iff.mpr (List.nodup_append.mp hndS).2.1
  have hmid_ph : ∀ m', (run mid m' s1).phase = s0.phase := fun m' => by
    dsimp only [mid]; rw [run_append, hMid_eq']
    exact ((routePerm_spec dstP srcP hnd_src hPerm_sd _ _).1.trans (hMid_sp _).1).trans (hmk_ph [])
  set s7 := run (OptSquareCFull.toom4MidCFullOf V out M G pool) [] s1
  set s8 := run (routePerm srcP dstP) [] s7
  have hmid0 : run mid [] s1 = s8 := by simp [mid, run_append, hMid_eq', s7, s8]
  obtain ⟨_, hs7_out, hLb_len, _, hs7_Lv, hs7_p44, hs7_fr⟩ := hMid_sp []
  obtain ⟨_, hs8_map, hs8_fr⟩ := routePerm_spec dstP srcP hnd_src hPerm_sd [] s7
  have hLw_len : (W4_Toom4_Square.leafRegsWires leafRegs).length = (W4_Toom4_Square.leafRegsWires leafRegsBack).length := by
    obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := hL_len
    obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := hLb_len
    simp [W4_Toom4_Square.leafRegsWires, leafRegs, leafRegsBack, a0, a1, a2, a3, a4, a5, a6, c0, c1, c2, c3, c4, c5, c6]
  have hmap_sp : (W4_Toom4_Square.leafRegsWires leafRegs).map s8.basis ++ p37.map s8.basis =
      (W4_Toom4_Square.leafRegsWires leafRegsBack).map s7.basis ++ p44.map s7.basis := by
    simpa [dstP, srcP, s8, List.map_append] using hs8_map
  obtain ⟨hmap_L, hmap_p⟩ := List.append_inj hmap_sp (by simp [hLw_len])
  have hs8_Lv := leafValuesR34_of_map hL_len hLb_len hmap_L hs7_Lv
  have hs8_p37 : W4_Toom4_Sem.AllZero p37 s8.basis := fun w hw => by
    have hm : s8.basis w ∈ p37.map s8.basis := List.mem_map_of_mem hw
    rw [hmap_p] at hm; rcases List.mem_map.mp hm with ⟨u, hu, he⟩
    exact he.symm.trans (hs7_p44 u hu)
  have hmid_fr : ∀ w, w ∉ out → (run mid [] s1).basis w = s1.basis w := by
    intro w hwo; rw [hmid0]
    by_cases hwp : w ∈ pool
    · rcases List.mem_append.mp (hPerm1.symm.subset hwp) with hL' | hp'
      · exact leafValuesR34_unique hL_len hs8_Lv hs1_Lv w hL'
      · exact (hs8_p37 w hp').trans (hs1_p37_0 w hp').symm
    · rw [hs8_fr w (fun hm => hwp (hPerm1.subset hm)), hs7_fr w (by simp [hwo, hwp])]
  obtain ⟨hcp, hcin, hcout⟩ := run_conj_fwd_frame (mk := mk) (b := mid) (cl := cl)
    (S := S) (M := out) hmk_w hcl_w hdisj_out_S hmk_ph hmk_can hmid_ph hmid_fr
  refine ⟨hcp m, ?_, hcout m⟩
  rw [OptSquareCore.regValue_congr out _ s7.basis (fun w hw => by
    change (run (mk ++ mid ++ cl) m s0).basis w = s7.basis w
    rw [hcin m w hw, hmid0, hs8_fr w (fun hm => hdisj_out_S w hw (List.mem_append_right _ (hPerm1.subset hm)))])]
  exact hs7_out

attribute [local irreducible] coreO24_KOfMid_y0Opt toom4LeavesMake OptSquareCFull.toom4MidCFullOf
  toom4Out toom4M OptSquare.cleanPool1003 OptSquare.toom4U_1003 ECDSAAdd.run in
theorem coreO24_KWithMid_y0Opt_spec (V : Nat) (midP : Program)
    (hMid_eq : ∀ (X Mval : Nat) (_hX : X < p) (_hM : Mval < 2 ^ 255) (s1 : State) (m' : List Bool),
      regValue toom4Out s1.basis = X →
      s1.basis ((toom4M.drop 62).headD 0) = decide (2 ^ 62 ≤ W4_Toom4_Sem7a.y0rOf Mval) →
      (s1.basis ((toom4M.drop 191).headD 0)).toNat = W4_Toom4_Sem7a.y3Of Mval % 2 →
      OptSquareR34.LeafValuesR34 (W4_Toom4_Sem7a.y0rOf Mval) (W4_Toom4_Sem7a.y1Of Mval)
        (W4_Toom4_Sem7a.y2Of Mval) (W4_Toom4_Sem7a.y3Of Mval)
        (toom4LeavesMake toom4M OptSquare.cleanPool1003).2.2.1 s1.basis →
      W4_Toom4_Sem.AllZero (toom4LeavesMake toom4M OptSquare.cleanPool1003).2.2.2 s1.basis →
      ∃ m0, run midP m' s1 = run (OptSquareCFull.toom4MidCFullOf V toom4Out toom4M toom4G OptSquare.cleanPool1003) m0 s1) :
    ∀ (X Mval : Nat) (Bc : Bool) (_hX : X < p) (_hM : Mval < 2 ^ 255)
      (s0 : State) (m : List Bool),
      s0.basis toom4G = Bc → regValue toom4Out s0.basis = X → regValue toom4M s0.basis = Mval →
      (∀ q ∈ OptSquare.cleanPool1003, s0.basis q = false) →
      (run (coreO24_KWithMid_y0Opt V midP) m s0).phase = s0.phase ∧
      regValue toom4Out (run (coreO24_KWithMid_y0Opt V midP) m s0).basis =
        p - 1 - ((X + p - (if Bc then ((2 * Mval + 1) * (2 * Mval + 1) + 2 ^ 193 * V + foldDelta) % p else 0)) % p) ∧
      ∀ q, q ∉ toom4Out → (run (coreO24_KWithMid_y0Opt V midP) m s0).basis q = s0.basis q :=
  coreO24_KOfMid_y0Opt_spec V toom4Out toom4M toom4G OptSquare.cleanPool1003 OptSquare.toom4U_1003 midP
    OptSquare.toom4U_1003_ctxOK OptSquare.toom4AllWires_1003_nodup toom4Out_length toom4M_length
    OptSquare.cleanPool1003_length hMid_eq

end ECDSAAdd.Entrant.MBorrow16T
