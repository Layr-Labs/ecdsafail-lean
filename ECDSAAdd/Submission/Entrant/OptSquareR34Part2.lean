import ECDSAAdd.Submission.Entrant.OptSquareR34Part1

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open private
  ECDSAAdd.Entrant.OptSquare.clearR12Opt_spec
  ECDSAAdd.Entrant.OptSquare.clearR12Opt_stat
  ECDSAAdd.Entrant.OptSquare.clearR5Opt_spec
  ECDSAAdd.Entrant.OptSquare.clearR5Opt_stat
  ECDSAAdd.Entrant.OptSquare.clearR6Opt_spec
  ECDSAAdd.Entrant.OptSquare.clearR6Opt_stat
  ECDSAAdd.Entrant.OptSquare.count_mem_of_le
  ECDSAAdd.Entrant.OptSquare.count_tail_le
  ECDSAAdd.Entrant.OptSquare.decide_mod2_natAbs_sub
  ECDSAAdd.Entrant.OptSquare.decide_mod2_odd_sum3
  ECDSAAdd.Entrant.OptSquare.decide_mod2_r5
  ECDSAAdd.Entrant.OptSquare.makeR21Opt_spec
  ECDSAAdd.Entrant.OptSquare.makeR21Opt_stat
  ECDSAAdd.Entrant.OptSquare.makeR5Opt_spec
  ECDSAAdd.Entrant.OptSquare.makeR5Opt_stat
  ECDSAAdd.Entrant.OptSquare.makeR6Opt_spec
  ECDSAAdd.Entrant.OptSquare.makeR6Opt_stat
  ECDSAAdd.Entrant.OptSquare.odd_abs_diff_sgn_bit0
  ECDSAAdd.Entrant.OptSquare.odd_abs_diff_sq_identity
  ECDSAAdd.Entrant.OptSquare.odd_sq_low3_bits
  ECDSAAdd.Entrant.OptSquare.odd_sq_sum_bit3
  ECDSAAdd.Entrant.OptSquare.partialRecomputeAddOop_spec
  ECDSAAdd.Entrant.OptSquare.partialRecomputeAddOop_stat
  ECDSAAdd.Entrant.OptSquare.partialUncomputeAddOop0T_spec
  ECDSAAdd.Entrant.OptSquare.partialUncomputeAddOop0T_stat
  ECDSAAdd.Entrant.OptSquare.r4LinearBase_run_spec
  ECDSAAdd.Entrant.OptSquare.r4LinearExt_run_spec
  ECDSAAdd.Entrant.OptSquare.regValue_drop_add_carry
  ECDSAAdd.Entrant.OptSquare.sq_low2_bits
from ECDSAAdd.Submission.Entrant.MainT4

namespace ECDSAAdd.Entrant.OptSquareR34

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic ECDSAAdd.Entrant
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7 W4_Toom4_Sem7a

section LeavesProofs

private theorem headD_mem_of_pos (l : List Wire) (h : 0 < l.length) : l.headD 0 ∈ l := by
  simpa only [List.drop_zero] using headD_drop_mem l 0 h

private theorem l_count_take_drop (l : List Wire) (k : Nat) (w : Wire) :
    (l.take k).count w + (l.drop k).count w = l.count w := by
  rw [← List.count_append, List.take_append_drop]

private theorem l_count_headD_tail (l : List Wire) (hl : 1 ≤ l.length) (w : Wire) :
    ([l.headD 0] : List Wire).count w + l.tail.count w = l.count w := by
  cases l with
  | nil => simp at hl
  | cons a rs => simp only [List.headD_cons, List.tail_cons, List.count_cons, List.count_nil]; omega

private theorem l_count_first2_le (l : List Wire) (hl : 2 ≤ l.length) (w : Wire) :
    ([l.headD 0, (l.drop 1).headD 0] : List Wire).count w ≤ l.count w := by
  rcases l with _ | ⟨a, _ | ⟨b, rs⟩⟩ <;> try (simp at hl)
  simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega

private theorem l_count_first3_le (l : List Wire) (hl : 3 ≤ l.length) (w : Wire) :
    ([l.headD 0, (l.drop 1).headD 0, (l.drop 2).headD 0] : List Wire).count w ≤ l.count w := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, rs⟩⟩⟩ <;> try (simp at hl)
  simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega

private theorem l_count_u0_hi_pool27 (u0_hi : List Wire) (hu0 : u0_hi.length = 66) (w : Wire) :
    (u0_hi.take 2 ++ u0_hi.drop 28).count w ≤ u0_hi.count w := by
  have h1 := l_count_take_drop u0_hi 2 w
  have h2 : (u0_hi.drop 28).count w ≤ (u0_hi.drop 2).count w := by
    rw [show (28 : Nat) = 2 + 26 by omega, ← List.drop_drop]; exact W4_Toom4_Square.count_drop_le _ 26 w
  simp only [List.count_append]; omega

private theorem l_count_r4_02_d3 (r4 : List Wire) (hr4 : r4.length = 135) (w : Wire) :
    ([r4.headD 0, (r4.drop 2).headD 0] : List Wire).count w +
      ([(r4.drop 1).headD 0] : List Wire).count w + (r4.drop 3).count w = r4.count w := by
  rcases r4 with _ | ⟨a, _ | ⟨b, _ | ⟨c, rs⟩⟩⟩ <;> try (simp at hr4)
  simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega

private theorem l_allZero_of_count_le {l1 l2 : List Wire} {b : BasisState}
    (hle : ∀ w, l1.count w ≤ l2.count w) (hz : AllZero l2 b) : AllZero l1 b := fun w hw =>
  hz w (List.count_pos_iff.mp (lt_of_lt_of_le (List.count_pos_iff.mpr hw) (hle w)))

private theorem l_count_mem_of_le {l1 l2 : List Wire} {w : Wire}
    (hle : ∀ u, l1.count u ≤ l2.count u) (hm : w ∈ l1) : w ∈ l2 :=
  List.count_pos_iff.mp (lt_of_lt_of_le (List.count_pos_iff.mpr hm) (hle w))

private theorem l_decide_add_mod2 (a b : Nat) :
    decide ((a + b) % 2 = 1) = (decide (a % 2 = 1) ^^ decide (b % 2 = 1)) := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [Nat.add_mod, ha, hb]

private theorem l_regValue_bit_at (r : List Wire) (b : BasisState) (i : Nat) (hi : i < r.length) :
    b ((r.drop i).headD 0) = decide ((regValue r b / 2 ^ i) % 2 = 1) := by
  have h1 := regValue_getElem_eq r i hi b
  have heq : (r.drop i).headD 0 = r[i]'hi := by
    cases hd : r.drop i with
    | nil => exfalso; have := congrArg List.length hd; simp at this; omega
    | cons x xs =>
      simp only [List.headD_cons]
      have := congrArg (·[0]?) hd
      simp [List.getElem?_drop, List.getElem?_eq_getElem hi] at this
      exact this.symm
  rw [heq]; exact h1

private theorem l_regValue_neg_r3_bit0 (r : List Wire) (b : BasisState) (k : Nat)
    (hr : r.length = 136) (hq_le : (k * k + k) / 2 ≤ 2 ^ 133)
    (hv : regValue (r.drop 3) b = (2 ^ 133 - (k * k + k) / 2) % 2 ^ 133) :
    b ((r.drop 3).headD 0) = decide ((((2 * k + 1) * (2 * k + 1)) / 8) % 2 = 1) := by
  have h := l_regValue_bit_at (r.drop 3) b 0 (by simp [hr])
  simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at h
  rw [h, hv]; congr 1
  obtain ⟨q, hq⟩ := oddLeaf_even_sq_add k
  have hdiv1 : (k * k + k) / 2 = q := by
    have : k * k + k = k ^ 2 + k := by ring
    rw [this, hq, Nat.mul_div_cancel_left _ (by omega)]
  have hdiv2 : ((2 * k + 1) * (2 * k + 1)) / 8 = q := by
    have : (2 * k + 1) * (2 * k + 1) = 1 + 8 * q := by nlinarith
    omega
  rw [hdiv1] at hq_le
  rw [hdiv1, hdiv2]
  have hmod : ((2 ^ 133 - q) % 2 ^ 133) % 2 = (2 ^ 133 - q) % 2 :=
    Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))
  rw [hmod]
  have hsub_mod : (2 ^ 133 - q) % 2 = q % 2 := by
    have hev : 2 ∣ 2 ^ 133 := dvd_pow_self 2 (by omega)
    rcases hev with ⟨m, hm⟩
    have hm' : 2 ^ 133 = 2 * m := hm
    omega
  rw [hsub_mod]

private theorem r4LinearBaseNoR30_stat {U : List Wire} (y0r y1 y2 y3 u0_hi u1 r3 : List Wire) (r5_0 r1_0 r2_0 : Wire)
    (hctx : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ r3 ++ [r5_0, r1_0, r2_0]))
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hu0 : u0_hi.length = 66) (hu1 : u1.length = 67) (hr3 : r3.length = 136) :
    let base := OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0
    ProgStat U (base.take 7 ++ base.drop 8) ⟨0, 0, 16⟩ := by
  dsimp only; unfold OptSquare.r4LinearBase; dsimp only
  have hu : ∀ (x : Wire), (∀ w, ([x] : List Wire).count w ≤
      (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ r3 ++ [r5_0, r1_0, r2_0]).count w) → x ∈ U :=
    fun x h => CtxOK.mem_of_count_le hctx h
  have hne : ∀ (a b : Wire), (∀ w, ([a] : List Wire).count w + ([b] : List Wire).count w ≤
      (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ r3 ++ [r5_0, r1_0, r2_0]).count w) → a ≠ b :=
    fun a b h => CtxOK.ne_of_count_le hctx (fun w => by
      have := h w; simp only [W4_Toom4_Square.count_cons_eq, List.count_nil] at this ⊢; omega)
  have hy00 : ∀ w, ([y0r.headD 0] : List Wire).count w ≤ y0r.count w := by simpa using count_headD_at y0r 0 (by omega)
  have hy01 : ∀ w, ([(y0r.drop 1).headD 0] : List Wire).count w ≤ y0r.count w := count_headD_at y0r 1 (by omega)
  have hy10 : ∀ w, ([y1.headD 0] : List Wire).count w ≤ y1.count w := by simpa using count_headD_at y1 0 (by omega)
  have hy11 : ∀ w, ([(y1.drop 1).headD 0] : List Wire).count w ≤ y1.count w := count_headD_at y1 1 (by omega)
  have hy12 : ∀ w, ([(y1.drop 2).headD 0] : List Wire).count w ≤ y1.count w := count_headD_at y1 2 (by omega)
  have hy20 : ∀ w, ([y2.headD 0] : List Wire).count w ≤ y2.count w := by simpa using count_headD_at y2 0 (by omega)
  have hy30 : ∀ w, ([y3.headD 0] : List Wire).count w ≤ y3.count w := by simpa using count_headD_at y3 0 (by omega)
  have hu00 : ∀ w, ([u0_hi.headD 0] : List Wire).count w ≤ u0_hi.count w := by simpa using count_headD_at u0_hi 0 (by omega)
  have hu01 : ∀ w, ([(u0_hi.drop 1).headD 0] : List Wire).count w ≤ u0_hi.count w := count_headD_at u0_hi 1 (by omega)
  have hu10 : ∀ w, ([u1.headD 0] : List Wire).count w ≤ u1.count w := by simpa using count_headD_at u1 0 (by omega)
  have hu11 : ∀ w, ([(u1.drop 1).headD 0] : List Wire).count w ≤ u1.count w := count_headD_at u1 1 (by omega)
  have hu12 : ∀ w, ([(u1.drop 2).headD 0] : List Wire).count w ≤ u1.count w := count_headD_at u1 2 (by omega)
  have g1 := ProgStat.CX (hu (y0r.headD 0) (fun w => by have := hy00 w; simp only [List.count_append]; omega))
    (hu (u0_hi.headD 0) (fun w => by have := hu00 w; simp only [List.count_append]; omega))
    (hne (y0r.headD 0) (u0_hi.headD 0) (fun w => by have := hy00 w; have := hu00 w; simp only [List.count_append]; omega))
  have g2 := ProgStat.CX (hu ((y0r.drop 1).headD 0) (fun w => by have := hy01 w; simp only [List.count_append]; omega))
    (hu ((u0_hi.drop 1).headD 0) (fun w => by have := hu01 w; simp only [List.count_append]; omega))
    (hne ((y0r.drop 1).headD 0) ((u0_hi.drop 1).headD 0) (fun w => by have := hy01 w; have := hu01 w; simp only [List.count_append]; omega))
  have g3 := ProgStat.CX (hu (y2.headD 0) (fun w => by have := hy20 w; simp only [List.count_append]; omega))
    (hu ((u0_hi.drop 1).headD 0) (fun w => by have := hu01 w; simp only [List.count_append]; omega))
    (hne (y2.headD 0) ((u0_hi.drop 1).headD 0) (fun w => by have := hy20 w; have := hu01 w; simp only [List.count_append]; omega))
  have g4 := ProgStat.CX (hu (y1.headD 0) (fun w => by have := hy10 w; simp only [List.count_append]; omega))
    (hu (u1.headD 0) (fun w => by have := hu10 w; simp only [List.count_append]; omega))
    (hne (y1.headD 0) (u1.headD 0) (fun w => by have := hy10 w; have := hu10 w; simp only [List.count_append]; omega))
  have g5 := ProgStat.CX (hu ((y1.drop 1).headD 0) (fun w => by have := hy11 w; simp only [List.count_append]; omega))
    (hu ((u1.drop 1).headD 0) (fun w => by have := hu11 w; simp only [List.count_append]; omega))
    (hne ((y1.drop 1).headD 0) ((u1.drop 1).headD 0) (fun w => by have := hy11 w; have := hu11 w; simp only [List.count_append]; omega))
  have g6 := ProgStat.CX (hu ((y1.drop 2).headD 0) (fun w => by have := hy12 w; simp only [List.count_append]; omega))
    (hu ((u1.drop 2).headD 0) (fun w => by have := hu12 w; simp only [List.count_append]; omega))
    (hne ((y1.drop 2).headD 0) ((u1.drop 2).headD 0) (fun w => by have := hy12 w; have := hu12 w; simp only [List.count_append]; omega))
  have g7 := ProgStat.CX (hu (y3.headD 0) (fun w => by have := hy30 w; simp only [List.count_append]; omega))
    (hu ((u1.drop 2).headD 0) (fun w => by have := hu12 w; simp only [List.count_append]; omega))
    (hne (y3.headD 0) ((u1.drop 2).headD 0) (fun w => by have := hy30 w; have := hu12 w; simp only [List.count_append]; omega))
  have hr5 : ∀ w, ([r5_0] : List Wire).count w ≤ ([r5_0, r1_0, r2_0] : List Wire).count w := fun w => by
    simp only [W4_Toom4_Square.count_cons_eq, List.count_nil]; omega
  have hr1 : ∀ w, ([r1_0] : List Wire).count w ≤ ([r5_0, r1_0, r2_0] : List Wire).count w := fun w => by
    simp only [W4_Toom4_Square.count_cons_eq, List.count_nil]; omega
  have hr2 : ∀ w, ([r2_0] : List Wire).count w ≤ ([r5_0, r1_0, r2_0] : List Wire).count w := fun w => by
    simp only [W4_Toom4_Square.count_cons_eq, List.count_nil]; omega
  have g9 := ProgStat.CX (hu (y3.headD 0) (fun w => by have := hy30 w; simp only [List.count_append]; omega))
    (hu r5_0 (fun w => by have := hr5 w; simp only [List.count_append]; omega))
    (hne (y3.headD 0) r5_0 (fun w => by have := hy30 w; have := hr5 w; simp only [List.count_append]; omega))
  have g10 := ProgStat.X (hu r1_0 (fun w => by have := hr1 w; simp only [List.count_append]; omega))
  have g11 := ProgStat.CX (hu (y1.headD 0) (fun w => by have := hy10 w; simp only [List.count_append]; omega))
    (hu r1_0 (fun w => by have := hr1 w; simp only [List.count_append]; omega))
    (hne (y1.headD 0) r1_0 (fun w => by have := hy10 w; have := hr1 w; simp only [List.count_append]; omega))
  have g12 := ProgStat.CX (hu (y2.headD 0) (fun w => by have := hy20 w; simp only [List.count_append]; omega))
    (hu r1_0 (fun w => by have := hr1 w; simp only [List.count_append]; omega))
    (hne (y2.headD 0) r1_0 (fun w => by have := hy20 w; have := hr1 w; simp only [List.count_append]; omega))
  have g13 := ProgStat.CX (hu (y3.headD 0) (fun w => by have := hy30 w; simp only [List.count_append]; omega))
    (hu r1_0 (fun w => by have := hr1 w; simp only [List.count_append]; omega))
    (hne (y3.headD 0) r1_0 (fun w => by have := hy30 w; have := hr1 w; simp only [List.count_append]; omega))
  have g14 := ProgStat.X (hu r2_0 (fun w => by have := hr2 w; simp only [List.count_append]; omega))
  have g15 := ProgStat.CX (hu (y1.headD 0) (fun w => by have := hy10 w; simp only [List.count_append]; omega))
    (hu r2_0 (fun w => by have := hr2 w; simp only [List.count_append]; omega))
    (hne (y1.headD 0) r2_0 (fun w => by have := hy10 w; have := hr2 w; simp only [List.count_append]; omega))
  have g16 := ProgStat.CX (hu (y2.headD 0) (fun w => by have := hy20 w; simp only [List.count_append]; omega))
    (hu r2_0 (fun w => by have := hr2 w; simp only [List.count_append]; omega))
    (hne (y2.headD 0) r2_0 (fun w => by have := hy20 w; have := hr2 w; simp only [List.count_append]; omega))
  have g17 := ProgStat.CX (hu (y3.headD 0) (fun w => by have := hy30 w; simp only [List.count_append]; omega))
    (hu r2_0 (fun w => by have := hr2 w; simp only [List.count_append]; omega))
    (hne (y3.headD 0) r2_0 (fun w => by have := hy30 w; have := hr2 w; simp only [List.count_append]; omega))
  exact (g1.append (g2.append (g3.append (g4.append (g5.append (g6.append (g7.append
    (g9.append (g10.append (g11.append (g12.append (g13.append (g14.append (g15.append (g16.append g17))))))))))))))).of_eq
    (by simp [Counts.add])

private theorem r4LinearNoR30_run_spec (y0r y1 y2 y3 u0_hi u1 g2 r3 : List Wire) (sgnM2 r5_0 r1_0 r2_0 : Wire)
    (hnd : (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ [sgnM2, r5_0, r1_0, r2_0]).Nodup)
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hu0 : u0_hi.length = 66) (hu1 : u1.length = 67) (hg2 : g2.length = 67) (hr3 : r3.length = 136)
    (s : State) (m : List Bool) :
    let base := OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0
    let p := (base.take 7 ++ base.drop 8) ++
      OptSquare.r4LinearExt (y0r.headD 0) (y1.headD 0) (g2.headD 0) ((g2.drop 1).headD 0) ((r3.drop 3).headD 0) sgnM2
    let tgts := [u0_hi.headD 0, (u0_hi.drop 1).headD 0, u1.headD 0, (u1.drop 1).headD 0,
      (u1.drop 2).headD 0, (r3.drop 3).headD 0, sgnM2, r5_0, r1_0, r2_0]
    let out := run p m s
    out.phase = s.phase ∧
    out.basis (u0_hi.headD 0) = (s.basis (u0_hi.headD 0) ^^ s.basis (y0r.headD 0)) ∧
    out.basis ((u0_hi.drop 1).headD 0) = (s.basis ((u0_hi.drop 1).headD 0) ^^ s.basis ((y0r.drop 1).headD 0) ^^ s.basis (y2.headD 0)) ∧
    out.basis (u1.headD 0) = (s.basis (u1.headD 0) ^^ s.basis (y1.headD 0)) ∧
    out.basis ((u1.drop 1).headD 0) = (s.basis ((u1.drop 1).headD 0) ^^ s.basis ((y1.drop 1).headD 0)) ∧
    out.basis ((u1.drop 2).headD 0) = (s.basis ((u1.drop 2).headD 0) ^^ s.basis ((y1.drop 2).headD 0) ^^ s.basis (y3.headD 0)) ∧
    out.basis ((r3.drop 3).headD 0) = (s.basis ((r3.drop 3).headD 0) ^^ s.basis ((g2.drop 1).headD 0) ^^ s.basis (g2.headD 0) ^^ s.basis (y1.headD 0)) ∧
    out.basis sgnM2 = (s.basis sgnM2 ^^ s.basis (g2.headD 0) ^^ s.basis (y0r.headD 0) ^^ s.basis (y1.headD 0)) ∧
    out.basis r5_0 = (s.basis r5_0 ^^ s.basis (y3.headD 0)) ∧
    out.basis r1_0 = (!(s.basis r1_0) ^^ s.basis (y1.headD 0) ^^ s.basis (y2.headD 0) ^^ s.basis (y3.headD 0)) ∧
    out.basis r2_0 = (!(s.basis r2_0) ^^ s.basis (y1.headD 0) ^^ s.basis (y2.headD 0) ^^ s.basis (y3.headD 0)) ∧
    (∀ q, q ∉ tgts → out.basis q = s.basis q) := by
  dsimp only
  have hnd_b : (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ r3 ++ [r5_0, r1_0, r2_0]).Nodup :=
    nodup_of_count_le_local hnd (fun w => by simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega)
  have hnd_e : [y0r.headD 0, y1.headD 0, g2.headD 0, (g2.drop 1).headD 0, (r3.drop 3).headD 0, sgnM2].Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have ha := count_headD_at y0r 0 (by omega) w
      have hb := count_headD_at y1 0 (by omega) w
      have hc := l_count_first2_le g2 (by omega) w
      have hd := count_headD_at r3 3 (by omega) w
      simp only [List.drop_zero] at ha hb
      simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at ha hb hc hd ⊢; omega)
  -- Show `run (base.take 7 ++ base.drop 8) m1 s` = flip `r3.headD 0` on `run base m1 s`!
  have hr30_ne : ∀ w ∈ [y0r.headD 0, (y0r.drop 1).headD 0, y1.headD 0, (y1.drop 1).headD 0,
      (y1.drop 2).headD 0, y2.headD 0, y3.headD 0, u0_hi.headD 0, (u0_hi.drop 1).headD 0,
      u1.headD 0, (u1.drop 1).headD 0, (u1.drop 2).headD 0, r5_0, r1_0, r2_0], w ≠ r3.headD 0 := by
    intro w hw he; subst he
    have hcnt := List.nodup_iff_count.mp hnd_b (r3.headD 0)
    have h0 := count_headD_at r3 0 (by omega) (r3.headD 0)
    have ha := l_count_first2_le y0r (by omega) (r3.headD 0)
    have hb := l_count_first3_le y1 (by omega) (r3.headD 0)
    have hc := count_headD_at y2 0 (by omega) (r3.headD 0)
    have hd := count_headD_at y3 0 (by omega) (r3.headD 0)
    have he' := l_count_first2_le u0_hi (by omega) (r3.headD 0)
    have hf := l_count_first3_le u1 (by omega) (r3.headD 0)
    simp only [List.drop_zero, List.count_cons, beq_self_eq_true, ↓reduceIte, List.count_nil] at h0 hc hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at hcnt ha hb hc hd he' hf
    rcases hw with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
      (simp only [h, beq_self_eq_true, ↓reduceIte] at ha hb hc hd he' hf h0 hcnt; omega)
  obtain ⟨m1, m2, hr⟩ := run_append2 _ _ m s; rw [hr]; clear hr
  have hbase_eq : ∀ q,
      (run ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7 ++
        (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8) m1 s).basis q =
      if q = r3.headD 0 then s.basis (r3.headD 0)
      else (run (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0) m1 s).basis q := by
    intro q
    have hflip : ∀ (w0 : Wire) (st : State) (p : Program),
        (∀ g ∈ p, ∀ w ∈ wires [g], w ≠ w0) →
        (∀ g ∈ p, ∀ a b c, g ≠ .measureX a b c) →
        run p [] ⟨st.phase, writeBit st.basis w0 (!st.basis w0)⟩ =
          ⟨(run p [] st).phase, writeBit (run p [] st).basis w0 (!(run p [] st).basis w0)⟩ := by
      intro w0 st p hp hnm
      induction p generalizing st with
      | nil => rfl
      | cons g gs ih =>
        have hg := hp g List.mem_cons_self
        have hgs : ∀ g' ∈ gs, ∀ w ∈ wires [g'], w ≠ w0 := fun g' hg' => hp g' (List.mem_cons_of_mem _ hg')
        have hnm_g := hnm g List.mem_cons_self
        have hnm_gs : ∀ g' ∈ gs, ∀ a b c, g' ≠ .measureX a b c := fun g' hg' => hnm g' (List.mem_cons_of_mem _ hg')
        cases g with
        | X t =>
          have ht : t ≠ w0 := hg t (by simp [wires, Instr.wires])
          have heq : (⟨st.phase, writeBit (writeBit st.basis w0 (!st.basis w0)) t
                (!(writeBit st.basis w0 (!st.basis w0) t))⟩ : State) =
              ⟨st.phase, writeBit (writeBit st.basis t (!st.basis t)) w0 (!(writeBit st.basis t (!st.basis t) w0))⟩ := by
            refine OptSquareCore.state_ext rfl (fun u => ?_)
            by_cases hu : u = t
            · subst hu; simp [writeBit, Function.update_apply, ht, ht.symm]
            · by_cases hr' : u = w0
              · subst hr'; simp [writeBit, Function.update_apply, ht, ht.symm]
              · simp [writeBit, Function.update_apply, hu, hr']
          change run gs [] _ = _
          rw [heq]; exact ih ⟨st.phase, writeBit st.basis t (!st.basis t)⟩ hgs hnm_gs
        | CX c t =>
          have hc : c ≠ w0 := hg c (by simp [wires, Instr.wires])
          have ht : t ≠ w0 := hg t (by simp [wires, Instr.wires])
          have heq : (⟨st.phase, writeBit (writeBit st.basis w0 (!st.basis w0)) t
                (writeBit st.basis w0 (!st.basis w0) t ^^
                 writeBit st.basis w0 (!st.basis w0) c)⟩ : State) =
              ⟨st.phase, writeBit (writeBit st.basis t (st.basis t ^^ st.basis c)) w0
                (!(writeBit st.basis t (st.basis t ^^ st.basis c) w0))⟩ := by
            refine OptSquareCore.state_ext rfl (fun u => ?_)
            by_cases hu : u = t
            · subst hu; simp [writeBit, Function.update_apply, ht, ht.symm, hc, hc.symm]
            · by_cases hr' : u = w0
              · subst hr'; simp [writeBit, Function.update_apply, ht, ht.symm]
              · simp [writeBit, Function.update_apply, hu, hr']
          change run gs [] _ = _
          rw [heq]; exact ih ⟨st.phase, writeBit st.basis t (st.basis t ^^ st.basis c)⟩ hgs hnm_gs
        | CCX a b t =>
          have ha : a ≠ w0 := hg a (by simp [wires, Instr.wires])
          have hb' : b ≠ w0 := hg b (by simp [wires, Instr.wires])
          have ht : t ≠ w0 := hg t (by simp [wires, Instr.wires])
          have heq : (⟨st.phase, writeBit (writeBit st.basis w0 (!st.basis w0)) t
                (writeBit st.basis w0 (!st.basis w0) t ^^
                 (writeBit st.basis w0 (!st.basis w0) a &&
                  writeBit st.basis w0 (!st.basis w0) b))⟩ : State) =
              ⟨st.phase, writeBit (writeBit st.basis t (st.basis t ^^ (st.basis a && st.basis b))) w0
                (!(writeBit st.basis t (st.basis t ^^ (st.basis a && st.basis b)) w0))⟩ := by
            refine OptSquareCore.state_ext rfl (fun u => ?_)
            by_cases hu : u = t
            · subst hu; simp [writeBit, Function.update_apply, ht, ht.symm, ha, ha.symm, hb', hb'.symm]
            · by_cases hr' : u = w0
              · subst hr'; simp [writeBit, Function.update_apply, ht, ht.symm]
              · simp [writeBit, Function.update_apply, hu, hr']
          change run gs [] _ = _
          rw [heq]; exact ih ⟨st.phase, writeBit st.basis t (st.basis t ^^ (st.basis a && st.basis b))⟩ hgs hnm_gs
        | measureX a b c => exact absurd rfl (hnm_g a b c)
    have hno_m1 : run ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7 ++
        (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8) m1 s =
        run ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7 ++
        (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8) [] s := by
      have hm0 : measurementCount ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7 ++
        (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8) = 0 := rfl
      rw [← run_take, hm0, List.take_zero]
    have hno_mb : run (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0) m1 s =
        run (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0) [] s := by
      have hm0 : measurementCount (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0) = 0 := rfl
      rw [← run_take, hm0, List.take_zero]
    rw [hno_m1, hno_mb]
    have hsp : OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0 =
        (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7 ++
        [.X (r3.headD 0)] ++ (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8 := rfl
    have hfl := hflip (r3.headD 0) (run ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7) [] s)
      ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8)
      (fun g hg w hw => by
        unfold OptSquare.r4LinearBase at hg
        simp only [List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        all_goals
          simp only [wires, Instr.wires, Finset.union_empty, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            Finset.mem_insert, Finset.mem_singleton, List.toFinset_cons, List.toFinset_nil] at hw
          first
          | (rcases hw with hw|hw <;> (subst hw; exact hr30_ne _ (by simp)))
          | (subst hw; exact hr30_ne _ (by simp)))
      (fun g hg a b c h => by
        unfold OptSquare.r4LinearBase at hg
        simp only [List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases h)
    have hb_eq : run (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0) [] s =
        ⟨(run ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7 ++
          (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8) [] s).phase,
         writeBit (run ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7 ++
          (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8) [] s).basis
          (r3.headD 0)
          (!(run ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7 ++
          (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8) [] s).basis (r3.headD 0))⟩ := by
      conv_lhs => rw [hsp]
      rw [run_append, run_append, run_append]
      simpa only [List.take_nil, List.drop_nil] using hfl
    have hph : (run ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7 ++
        (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8) [] s).basis (r3.headD 0) = s.basis (r3.headD 0) := by
      have hrb := ECDSAAdd.Entrant.OptSquare.r4LinearBase_run_spec y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0 hnd_b hy0r hy1 hy2 hy3 hu0 hu1 hr3 s []
      have h1 := congrArg (fun st => st.basis (r3.headD 0)) hb_eq
      dsimp only at h1; rw [writeBit_self] at h1
      rw [hrb.2.2.2.2.2.2.1] at h1
      cases h1' : (run ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7 ++
        (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8) [] s).basis (r3.headD 0) <;>
        cases h2' : s.basis (r3.headD 0) <;>
        rw [h1', h2'] at h1 <;> cases h1
    by_cases hq : q = r3.headD 0
    · subst hq; exact (by simpa only [↓reduceIte] using hph)
    · simp only [hq, ↓reduceIte]; rw [hb_eq]; dsimp only; rw [writeBit_of_ne _ _ hq]
  have hrb := ECDSAAdd.Entrant.OptSquare.r4LinearBase_run_spec y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0 hnd_b hy0r hy1 hy2 hy3 hu0 hu1 hr3 s m1
  dsimp only at hrb
  set s1 := run ((OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).take 7 ++
    (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0).drop 8) m1 s
  have hs1_ph : s1.phase = s.phase := rfl
  have he := ECDSAAdd.Entrant.OptSquare.r4LinearExt_run_spec (y0r.headD 0) (y1.headD 0) (g2.headD 0) ((g2.drop 1).headD 0) ((r3.drop 3).headD 0) sgnM2 hnd_e s1 m2
  dsimp only at he
  set tgtsB := [u0_hi.headD 0, (u0_hi.drop 1).headD 0, u1.headD 0, (u1.drop 1).headD 0,
    (u1.drop 2).headD 0, (r3.drop 3).headD 0, sgnM2, r5_0, r1_0, r2_0]
  have hne_r30_of : ∀ u, (u = u0_hi.headD 0 ∨ u = (u0_hi.drop 1).headD 0 ∨ u = u1.headD 0 ∨
      u = (u1.drop 1).headD 0 ∨ u = (u1.drop 2).headD 0 ∨ u = r5_0 ∨ u = r1_0 ∨ u = r2_0) →
      u ≠ r3.headD 0 := fun u hu => hr30_ne u (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
  have hnotB : ∀ u, (u = y0r.headD 0 ∨ u = y1.headD 0 ∨ u = g2.headD 0 ∨ u = (g2.drop 1).headD 0 ∨
      u = (r3.drop 3).headD 0 ∨ u = sgnM2) →
      u ∉ [u0_hi.headD 0, (u0_hi.drop 1).headD 0, u1.headD 0, (u1.drop 1).headD 0,
        (u1.drop 2).headD 0, r3.headD 0, r5_0, r1_0, r2_0] := fun u hu hm => by
    have hc := List.nodup_iff_count.mp hnd u
    have ha := count_headD_at y0r 0 (by omega) u
    have hb' := count_headD_at y1 0 (by omega) u
    have hc' := l_count_first2_le g2 (by omega) u
    have hd0 := count_headD_at r3 0 (by omega) u
    have hr3_03 : ([r3.headD 0] : List Wire).count u + ([(r3.drop 3).headD 0] : List Wire).count u ≤ r3.count u := by
      rcases r3 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rs⟩⟩⟩⟩ <;> try (simp at hr3)
      simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega
    have hu0t := l_count_first2_le u0_hi (by omega) u
    have hu1t := l_count_first3_le u1 (by omega) u
    have hpos := List.count_pos_iff.mpr hm
    simp only [List.drop_zero] at ha hb' hd0
    simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at hc ha hb' hc' hr3_03 hu0t hu1t hd0 hpos
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;>
      (simp only [beq_self_eq_true, ↓reduceIte] at ha hb' hc' hr3_03 hc; omega)
  have hne_ext : ∀ u, (u = u0_hi.headD 0 ∨ u = (u0_hi.drop 1).headD 0 ∨ u = u1.headD 0 ∨
      u = (u1.drop 1).headD 0 ∨ u = (u1.drop 2).headD 0 ∨ u = r5_0 ∨ u = r1_0 ∨ u = r2_0) →
      u ≠ (r3.drop 3).headD 0 ∧ u ≠ sgnM2 := fun u hu => by
    constructor
    · intro h; exact hnotB u (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
    · intro h; exact hnotB u (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
  have hs1_val : ∀ u, u ≠ r3.headD 0 → s1.basis u = (run (OptSquare.r4LinearBase y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0) m1 s).basis u :=
    fun u hu => by have := hbase_eq u; simpa only [hu, ↓reduceIte] using this
  have hs1_r33 : s1.basis ((r3.drop 3).headD 0) = s.basis ((r3.drop 3).headD 0) := by
    rw [hs1_val _ (fun he => hnotB _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by rw [he]; simp))]
    exact hrb.2.2.2.2.2.2.2.2.2.2 _ (hnotB _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have hs1_sgn : s1.basis sgnM2 = s.basis sgnM2 := by
    rw [hs1_val _ (fun he => hnotB _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (by rw [he]; simp))]
    exact hrb.2.2.2.2.2.2.2.2.2.2 _ (hnotB _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  have hs1_g21 : s1.basis ((g2.drop 1).headD 0) = s.basis ((g2.drop 1).headD 0) := by
    rw [hs1_val _ (fun he => hnotB _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by rw [he]; simp))]
    exact hrb.2.2.2.2.2.2.2.2.2.2 _ (hnotB _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hs1_g20 : s1.basis (g2.headD 0) = s.basis (g2.headD 0) := by
    rw [hs1_val _ (fun he => hnotB _ (Or.inr (Or.inr (Or.inl rfl))) (by rw [he]; simp))]
    exact hrb.2.2.2.2.2.2.2.2.2.2 _ (hnotB _ (Or.inr (Or.inr (Or.inl rfl))))
  have hs1_y00 : s1.basis (y0r.headD 0) = s.basis (y0r.headD 0) := by
    rw [hs1_val _ (fun he => hnotB _ (Or.inl rfl) (by rw [he]; simp))]
    exact hrb.2.2.2.2.2.2.2.2.2.2 _ (hnotB _ (Or.inl rfl))
  have hs1_y10 : s1.basis (y1.headD 0) = s.basis (y1.headD 0) := by
    rw [hs1_val _ (fun he => hnotB _ (Or.inr (Or.inl rfl)) (by rw [he]; simp))]
    exact hrb.2.2.2.2.2.2.2.2.2.2 _ (hnotB _ (Or.inr (Or.inl rfl)))
  refine ⟨he.1.trans hs1_ph, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he.2.2.2 _ (hne_ext _ (by tauto)).1 (hne_ext _ (by tauto)).2, hs1_val _ (hne_r30_of _ (by tauto)), hrb.2.1]
  · rw [he.2.2.2 _ (hne_ext _ (by tauto)).1 (hne_ext _ (by tauto)).2, hs1_val _ (hne_r30_of _ (by tauto)), hrb.2.2.1]
  · rw [he.2.2.2 _ (hne_ext _ (by tauto)).1 (hne_ext _ (by tauto)).2, hs1_val _ (hne_r30_of _ (by tauto)), hrb.2.2.2.1]
  · rw [he.2.2.2 _ (hne_ext _ (by tauto)).1 (hne_ext _ (by tauto)).2, hs1_val _ (hne_r30_of _ (by tauto)), hrb.2.2.2.2.1]
  · rw [he.2.2.2 _ (hne_ext _ (by tauto)).1 (hne_ext _ (by tauto)).2, hs1_val _ (hne_r30_of _ (by tauto)), hrb.2.2.2.2.2.1]
  · rw [he.2.1, hs1_r33, hs1_g21, hs1_g20, hs1_y10]
  · rw [he.2.2.1, hs1_sgn, hs1_g20, hs1_y00, hs1_y10]
  · rw [he.2.2.2 _ (hne_ext _ (by tauto)).1 (hne_ext _ (by tauto)).2, hs1_val _ (hne_r30_of _ (by tauto)), hrb.2.2.2.2.2.2.2.1]
  · rw [he.2.2.2 _ (hne_ext _ (by tauto)).1 (hne_ext _ (by tauto)).2, hs1_val _ (hne_r30_of _ (by tauto)), hrb.2.2.2.2.2.2.2.2.1]
  · rw [he.2.2.2 _ (hne_ext _ (by tauto)).1 (hne_ext _ (by tauto)).2, hs1_val _ (hne_r30_of _ (by tauto)), hrb.2.2.2.2.2.2.2.2.2.1]
  · intro q hq
    simp only [tgtsB, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [he.2.2.2 q hq.2.2.2.2.2.1 hq.2.2.2.2.2.2.1]
    by_cases hr' : q = r3.headD 0
    · rw [hr']; have := hbase_eq (r3.headD 0); simpa only [↓reduceIte] using this
    · rw [hs1_val q hr']
      exact hrb.2.2.2.2.2.2.2.2.2.2 q (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hr', hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2⟩)

private theorem r4LinearExt_stat_local {U : List Wire} (y0r_0 y1_0 g2_0 g2_1 r3_3 sgnM2 : Wire)
    (hctx : CtxOK U [y0r_0, y1_0, g2_0, g2_1, r3_3, sgnM2]) :
    ProgStat U (OptSquare.r4LinearExt y0r_0 y1_0 g2_0 g2_1 r3_3 sgnM2) ⟨0, 0, 6⟩ := by
  unfold OptSquare.r4LinearExt
  have hmem : ∀ w ∈ [y0r_0, y1_0, g2_0, g2_1, r3_3, sgnM2], w ∈ U := fun w hw => hctx.sub w hw
  have hnd := hctx.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨_, _, _, _, hy0s⟩, ⟨_, _, hy1r, hy1s⟩, ⟨_, hg0r, hg0s⟩, ⟨hg1r, _⟩, _⟩ := hnd
  exact ((ProgStat.CX (hmem g2_1 (by simp)) (hmem r3_3 (by simp)) hg1r).append
    ((ProgStat.CX (hmem g2_0 (by simp)) (hmem r3_3 (by simp)) hg0r).append
    ((ProgStat.CX (hmem y1_0 (by simp)) (hmem r3_3 (by simp)) hy1r).append
    ((ProgStat.CX (hmem g2_0 (by simp)) (hmem sgnM2 (by simp)) hg0s).append
    ((ProgStat.CX (hmem y0r_0 (by simp)) (hmem sgnM2 (by simp)) hy0s).append
     (ProgStat.CX (hmem y1_0 (by simp)) (hmem sgnM2 (by simp)) hy1s)))))).of_eq rfl

def r4Free27Cnt : Counts :=
  (⟨0, 0, 22⟩ : Counts).add (OptSquare.partialUncomputeAddOop0TCnt 36 38 39)

def r4Restore27Cnt : Counts :=
  (OptSquare.partialRecomputeAddOopCnt 36 38 39).add ⟨0, 0, 22⟩

def r4SqWrapMakeR34Cnt : Counts :=
  (r4Free27Cnt.add negR4BodyMakeCnt).add r4Restore27Cnt

def r4SqWrapClearR34Cnt : Counts :=
  (r4Free27Cnt.add negR4BodyClearCnt).add r4Restore27Cnt

def makeR34R34Cnt : Counts :=
  ((((((((addShiftedOopCnt 63 64 1 66).add (addShiftedOopCnt 64 64 2 67)).add
    (addOutOfPlaceCnt 66 67 67)).add negR3BodyMakeCnt).add
    (uncomputeAddOop0TCnt 66 67 67)).add (oddAbsDiffHalfMakeCnt 66 67 67)).add
    r4SqWrapMakeR34Cnt).add (oddAbsDiffHalfClearCnt 66 67 67)).add
    (uncomputeAddShiftedOop0TCnt 64 64 2 67) |>.add (uncomputeAddShiftedOop0TCnt 63 64 1 66)

def clearR43R34Cnt : Counts :=
  ((((((((addShiftedOopCnt 63 64 1 66).add (addShiftedOopCnt 64 64 2 67)).add
    (oddAbsDiffHalfMakeCnt 66 67 67)).add r4SqWrapClearR34Cnt).add
    (oddAbsDiffHalfClearCnt 66 67 67)).add (addOutOfPlaceCnt 66 67 67)).add
    negR3BodyClearCnt).add (uncomputeAddOop0TCnt 66 67 67)).add
    (uncomputeAddShiftedOop0TCnt 64 64 2 67) |>.add (uncomputeAddShiftedOop0TCnt 63 64 1 66)

def toom4LeavesMakeR34Cnt (pLen : Nat) : Counts :=
  ((((OptSquare.makeR21OptCnt (594 + pLen)).add OptSquare.makeR5OptCnt).add
    OptSquare.makeR6OptCnt).add makeR34R34Cnt).add (directSquareMakeCnt 63 125 true)

def toom4LeavesClearR34Cnt (pLen : Nat) : Counts :=
  ((((pairedClearCnt 63 125 true).add clearR43R34Cnt).add
    OptSquare.clearR6OptCnt).add OptSquare.clearR5OptCnt).add (OptSquare.clearR12OptCnt (594 + pLen))

private theorem r4SqWrapMakeR34_stat {U : List Wire} (y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra : List Wire)
    (sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire)
    (hctx : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ r4 ++ scExtra ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]))
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hu0 : u0_hi.length = 66) (hu1 : u1.length = 67) (hg2 : g2.length = 67)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hse : scExtra.length = 9) :
    ProgStat U (r4SqWrapMakeR34 y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1)
      r4SqWrapMakeR34Cnt := by
  unfold r4SqWrapMakeR34 r4SqWrapMakeR34Cnt r4FreeProg27 r4RestoreProg27 r4Free27Cnt r4Restore27Cnt r4PoolOf27; dsimp only
  have hc_base : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ r3 ++ [r5_0, r1_0, r2_0]) :=
    CtxOK.of_count_le hctx (fun w => by simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega)
  have hc_ext : CtxOK U [y0r.headD 0, y1.headD 0, g2.headD 0, (g2.drop 1).headD 0, (r3.drop 3).headD 0, sgnM2] :=
    CtxOK.of_count_le hctx (fun w => by
      have _a := count_headD_at y0r 0 (by omega) w; have _b := count_headD_at y1 0 (by omega) w
      have _c := l_count_first2_le g2 (by omega) w; have _d := count_headD_at r3 3 (by omega) w
      simp only [List.drop_zero] at _a _b
      simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at _a _b _c _d ⊢; omega)
  have hc_pu : CtxOK U (y0r.drop 27 ++ y2.drop 26 ++ u0_hi.drop 27) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := W4_Toom4_Square.count_drop_le y0r 27 w; have h2 := W4_Toom4_Square.count_drop_le y2 26 w
      have h3 := W4_Toom4_Square.count_drop_le u0_hi 27 w; simp only [List.count_append]; omega)
  have hc_body : CtxOK U (g2 ++ r4.drop 3 ++ [(r4.drop 1).headD 0] ++
      (scExtra ++ [r4.headD 0, (r4.drop 2).headD 0] ++ u0_hi.take 2 ++ u1.take 3 ++ r3.take 4 ++
        [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] ++ u0_hi.drop 28)) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := l_count_r4_02_d3 r4 hr4 w; have h2 := l_count_u0_hi_pool27 u0_hi hu0 w
      have h3 := W4_Toom4_Square.count_take_le u1 3 w; have h4 := W4_Toom4_Square.count_take_le r3 4 w
      simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at h1 h2 h3 h4 ⊢; omega)
  have hbase := r4LinearBaseNoR30_stat y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0 hc_base hy0r hy1 hy2 hy3 hu0 hu1 hr3
  have hext := r4LinearExt_stat_local _ _ _ _ _ _ hc_ext
  have hlin := (hbase.append hext).of_eq (by decide : (⟨0, 0, 16⟩ : Counts).add ⟨0, 0, 6⟩ = ⟨0, 0, 22⟩)
  have hpu := ECDSAAdd.Entrant.OptSquare.partialUncomputeAddOop0T_stat (y0r.drop 27) (y2.drop 26) (u0_hi.drop 27) (by simp [hu0]) hc_pu
  have hpr := ECDSAAdd.Entrant.OptSquare.partialRecomputeAddOop_stat (y0r.drop 27) (y2.drop 26) (u0_hi.drop 27) (by simp [hu0]) hc_pu
  have hbd := negR4BodyMake_stat g2 (r4.drop 3) ((r4.drop 1).headD 0) _ hc_body hg2 (by simp [hr4])
    (by simp [List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop, hse, hu0, hu1, hr3])
  simp only [List.length_drop, hy0r, hy2, hu0] at hpu hpr
  have htail := (hpr.append hbase).append hext
  have hraw := ((hlin.append hpu).append hbd).append htail
  rw [show (63 - 27 : Nat) = 36 by omega, show (64 - 26 : Nat) = 38 by omega, show (66 - 27 : Nat) = 39 by omega] at hraw
  exact hraw.of_eq (by simp only [r4Free27Cnt, r4Restore27Cnt, Counts.add])

private theorem r4SqWrapClearR34_stat {U : List Wire} (y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra : List Wire)
    (sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire)
    (hctx : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ r4 ++ scExtra ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]))
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hu0 : u0_hi.length = 66) (hu1 : u1.length = 67) (hg2 : g2.length = 67)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hse : scExtra.length = 9) :
    ProgStat U (r4SqWrapClearR34 y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1)
      r4SqWrapClearR34Cnt := by
  unfold r4SqWrapClearR34 r4SqWrapClearR34Cnt r4FreeProg27 r4RestoreProg27 r4Free27Cnt r4Restore27Cnt r4PoolOf27; dsimp only
  have hc_base : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ r3 ++ [r5_0, r1_0, r2_0]) :=
    CtxOK.of_count_le hctx (fun w => by simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega)
  have hc_ext : CtxOK U [y0r.headD 0, y1.headD 0, g2.headD 0, (g2.drop 1).headD 0, (r3.drop 3).headD 0, sgnM2] :=
    CtxOK.of_count_le hctx (fun w => by
      have _a := count_headD_at y0r 0 (by omega) w; have _b := count_headD_at y1 0 (by omega) w
      have _c := l_count_first2_le g2 (by omega) w; have _d := count_headD_at r3 3 (by omega) w
      simp only [List.drop_zero] at _a _b
      simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at _a _b _c _d ⊢; omega)
  have hc_pu : CtxOK U (y0r.drop 27 ++ y2.drop 26 ++ u0_hi.drop 27) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := W4_Toom4_Square.count_drop_le y0r 27 w; have h2 := W4_Toom4_Square.count_drop_le y2 26 w
      have h3 := W4_Toom4_Square.count_drop_le u0_hi 27 w; simp only [List.count_append]; omega)
  have hc_body : CtxOK U (g2 ++ r4.drop 3 ++ [(r4.drop 1).headD 0] ++
      (scExtra ++ [r4.headD 0, (r4.drop 2).headD 0] ++ u0_hi.take 2 ++ u1.take 3 ++ r3.take 4 ++
        [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] ++ u0_hi.drop 28)) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := l_count_r4_02_d3 r4 hr4 w; have h2 := l_count_u0_hi_pool27 u0_hi hu0 w
      have h3 := W4_Toom4_Square.count_take_le u1 3 w; have h4 := W4_Toom4_Square.count_take_le r3 4 w
      simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at h1 h2 h3 h4 ⊢; omega)
  have hbase := r4LinearBaseNoR30_stat y0r y1 y2 y3 u0_hi u1 r3 r5_0 r1_0 r2_0 hc_base hy0r hy1 hy2 hy3 hu0 hu1 hr3
  have hext := r4LinearExt_stat_local _ _ _ _ _ _ hc_ext
  have hlin := (hbase.append hext).of_eq (by decide : (⟨0, 0, 16⟩ : Counts).add ⟨0, 0, 6⟩ = ⟨0, 0, 22⟩)
  have hpu := ECDSAAdd.Entrant.OptSquare.partialUncomputeAddOop0T_stat (y0r.drop 27) (y2.drop 26) (u0_hi.drop 27) (by simp [hu0]) hc_pu
  have hpr := ECDSAAdd.Entrant.OptSquare.partialRecomputeAddOop_stat (y0r.drop 27) (y2.drop 26) (u0_hi.drop 27) (by simp [hu0]) hc_pu
  have hbd := negR4BodyClear_stat g2 (r4.drop 3) ((r4.drop 1).headD 0) _ hc_body hg2 (by simp [hr4])
    (by simp [List.length_append, List.length_cons, List.length_nil, List.length_take, List.length_drop, hse, hu0, hu1, hr3])
  simp only [List.length_drop, hy0r, hy2, hu0] at hpu hpr
  have htail := (hpr.append hbase).append hext
  have hraw := ((hlin.append hpu).append hbd).append htail
  rw [show (63 - 27 : Nat) = 36 by omega, show (64 - 26 : Nat) = 38 by omega, show (66 - 27 : Nat) = 39 by omega] at hraw
  exact hraw.of_eq (by simp only [r4Free27Cnt, r4Restore27Cnt, Counts.add])

private theorem r4FreeProg27_spec (y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra : List Wire)
    (sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire)
    (hnd : (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ r4 ++ scExtra ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]).Nodup)
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hu0 : u0_hi.length = 66) (hu1 : u1.length = 67) (hg2 : g2.length = 67)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hse : scExtra.length = 9)
    (s : State) (m : List Bool)
    (hu0_v : regValue u0_hi s.basis = regValue y0r s.basis + 2 * regValue y2 s.basis)
    (hu1_v : regValue u1 s.basis = regValue y1 s.basis + 4 * regValue y3 s.basis)
    (hr3_0 : s.basis (r3.headD 0) = false) (hr3_1 : s.basis ((r3.drop 1).headD 0) = false) (hr3_2 : s.basis ((r3.drop 2).headD 0) = false)
    (hr3_3 : s.basis ((r3.drop 3).headD 0) = (s.basis ((g2.drop 1).headD 0) ^^ s.basis (g2.headD 0) ^^ s.basis (y1.headD 0)))
    (hsgn : s.basis sgnM2 = (s.basis (g2.headD 0) ^^ s.basis (y0r.headD 0) ^^ s.basis (y1.headD 0)))
    (hr5_0 : s.basis r5_0 = s.basis (y3.headD 0)) (hr5_1 : s.basis r5_1 = false)
    (hr1_0 : s.basis r1_0 = !(s.basis (y1.headD 0) ^^ s.basis (y2.headD 0) ^^ s.basis (y3.headD 0))) (hr1_1 : s.basis r1_1 = false)
    (hr2_0 : s.basis r2_0 = !(s.basis (y1.headD 0) ^^ s.basis (y2.headD 0) ^^ s.basis (y3.headD 0))) (hr2_1 : s.basis r2_1 = false)
    (hse0 : AllZero scExtra s.basis) :
    let out := run (r4FreeProg27 y0r y1 y2 y3 u0_hi u1 g2 r3 sgnM2 r5_0 r1_0 r2_0) m s
    let tgts := [u0_hi.headD 0, (u0_hi.drop 1).headD 0, u1.headD 0, (u1.drop 1).headD 0,
      (u1.drop 2).headD 0, (r3.drop 3).headD 0, sgnM2, r5_0, r1_0, r2_0]
    let cin := decide (2 ^ 26 ≤ regValue (y0r.drop 1) s.basis % 2 ^ 26 + regValue y2 s.basis % 2 ^ 26)
    out.phase = s.phase ∧
    AllZero (scExtra ++ u0_hi.take 2 ++ u1.take 3 ++ r3.take 4 ++
      [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] ++ u0_hi.drop 28) out.basis ∧
    out.basis ((u0_hi.drop 27).headD 0) = cin ∧
    ∀ q, q ∉ tgts ++ u0_hi.drop 27 → out.basis q = s.basis q := by
  dsimp only; unfold r4FreeProg27; dsimp only
  obtain ⟨m1, m2, hr⟩ := run_append2 _ _ m s; rw [hr]; clear hr
  have hnd_lin : (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ [sgnM2, r5_0, r1_0, r2_0]).Nodup :=
    nodup_of_count_le_local hnd (fun w => by simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega)
  set s1 := run _ m1 s
  obtain ⟨hp1, hb_u00, hb_u01, hb_u10, hb_u11, hb_u12, hb_r33, hb_sgn, hb_r50, hb_r10, hb_r20, hfr1⟩ :=
    r4LinearNoR30_run_spec y0r y1 y2 y3 u0_hi u1 g2 r3 sgnM2 r5_0 r1_0 r2_0 hnd_lin hy0r hy1 hy2 hy3 hu0 hu1 hg2 hr3 s m1
  set tgts := [u0_hi.headD 0, (u0_hi.drop 1).headD 0, u1.headD 0, (u1.drop 1).headD 0,
    (u1.drop 2).headD 0, (r3.drop 3).headD 0, sgnM2, r5_0, r1_0, r2_0]
  have htgts_cnt : ∀ w, tgts.count w ≤ (u0_hi.take 2).count w + (u1.take 3).count w +
      (r3.take 4).count w + ([sgnM2, r5_0, r1_0, r2_0] : List Wire).count w := by
    intro w
    have hu0_2 : u0_hi.take 2 = [u0_hi.headD 0, (u0_hi.drop 1).headD 0] := by
      rcases u0_hi with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> try (simp at hu0)
      rfl
    have hu1_3 : u1.take 3 = [u1.headD 0, (u1.drop 1).headD 0, (u1.drop 2).headD 0] := by
      rcases u1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hu1)
      rfl
    have hr3_4 : r3.take 4 = [r3.headD 0, (r3.drop 1).headD 0, (r3.drop 2).headD 0, (r3.drop 3).headD 0] := by
      rcases r3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> try (simp at hr3)
      rfl
    rw [hu0_2, hu1_3, hr3_4]; simp only [tgts, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega
  have hdisj_pu : ∀ q ∈ y0r.drop 27 ++ y2.drop 26 ++ u0_hi.drop 27, q ∉ tgts := fun q hq hm => by
    have hc := List.nodup_iff_count.mp hnd q; have ht := htgts_cnt q
    have hu0s : (u0_hi.take 2).count q + (u0_hi.drop 27).count q ≤ u0_hi.count q := by
      have h1 := l_count_take_drop u0_hi 2 q
      have h2 : (u0_hi.drop 27).count q ≤ (u0_hi.drop 2).count q := by
        rw [show (27 : Nat) = 2 + 25 by omega, ← List.drop_drop]; exact W4_Toom4_Square.count_drop_le _ 25 q
      omega
    have hy0 := W4_Toom4_Square.count_drop_le y0r 27 q; have hy2d := W4_Toom4_Square.count_drop_le y2 26 q
    have hu1t := W4_Toom4_Square.count_take_le u1 3 q; have hr3t := W4_Toom4_Square.count_take_le r3 4 q
    have hp1' := List.count_pos_iff.mpr hq; have hp2' := List.count_pos_iff.mpr hm
    simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at hc ht hp1' hp2'; omega
  have hnd_pu : (y0r.drop 27 ++ y2.drop 26 ++ u0_hi.drop 27).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have h1 := W4_Toom4_Square.count_drop_le y0r 27 w; have h2 := W4_Toom4_Square.count_drop_le y2 26 w
      have h3 := W4_Toom4_Square.count_drop_le u0_hi 27 w; simp only [List.count_append]; omega)
  have hu0_d1 : regValue (u0_hi.drop 1) s.basis = (regValue (y0r.drop 1) s.basis + regValue y2 s.basis) % 2 ^ (u0_hi.drop 1).length := by
    rw [regValue_drop_eq, regValue_drop_eq, hu0_v, List.length_drop, hu0, Nat.pow_one]
    have hlt1 : regValue y0r s.basis < 2 ^ 63 := by simpa [hy0r] using regValue_lt y0r s.basis
    have hlt2 : regValue y2 s.basis < 2 ^ 64 := by simpa [hy2] using regValue_lt y2 s.basis
    rw [show (regValue y0r s.basis + 2 * regValue y2 s.basis) / 2 = regValue y0r s.basis / 2 + regValue y2 s.basis by omega,
        Nat.mod_eq_of_lt (by omega)]
  have hs1_val : regValue (u0_hi.drop 27) s1.basis =
      (regValue (y0r.drop 27) s1.basis + regValue (y2.drop 26) s1.basis +
        (decide (2 ^ 26 ≤ regValue (y0r.drop 1) s.basis % 2 ^ 26 + regValue y2 s.basis % 2 ^ 26)).toNat) % 2 ^ (u0_hi.drop 27).length := by
    rw [regValue_congr (u0_hi.drop 27) _ s.basis (fun q hq => hfr1 q (hdisj_pu q (by simp [hq]))),
        regValue_congr (y0r.drop 27) _ s.basis (fun q hq => hfr1 q (hdisj_pu q (by simp [hq]))),
        regValue_congr (y2.drop 26) _ s.basis (fun q hq => hfr1 q (hdisj_pu q (by simp [hq])))]
    have h := ECDSAAdd.Entrant.OptSquare.regValue_drop_add_carry (y0r.drop 1) y2 (u0_hi.drop 1) 26 s.basis (by simp [hu0]) hu0_d1
    simpa only [List.drop_drop] using h
  have hpu := ECDSAAdd.Entrant.OptSquare.partialUncomputeAddOop0T_spec (y0r.drop 27) (y2.drop 26) (u0_hi.drop 27) hnd_pu
    (by simp [hu0]) (by simp [hy0r, hu0]) (by simp [hy2, hu0]) s1 m2 _ hs1_val
  have hs_u00 : s.basis (u0_hi.headD 0) = s.basis (y0r.headD 0) := by
    have h1 := l_regValue_bit_at u0_hi s.basis 0 (by omega); have h2 := l_regValue_bit_at y0r s.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at h1 h2
    rw [h1, hu0_v, show (regValue y0r s.basis + 2 * regValue y2 s.basis) % 2 = regValue y0r s.basis % 2 by omega, ← h2]
  have hs_u01 : s.basis ((u0_hi.drop 1).headD 0) = (s.basis ((y0r.drop 1).headD 0) ^^ s.basis (y2.headD 0)) := by
    have h1 := l_regValue_bit_at u0_hi s.basis 1 (by omega); have h2 := l_regValue_bit_at y0r s.basis 1 (by omega)
    have h3 := l_regValue_bit_at y2 s.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one, Nat.pow_one] at h1 h2 h3
    rw [h1, h2, h3, hu0_v, show (regValue y0r s.basis + 2 * regValue y2 s.basis) / 2 = regValue y0r s.basis / 2 + regValue y2 s.basis by omega, l_decide_add_mod2]
  have hs_u10 : s.basis (u1.headD 0) = s.basis (y1.headD 0) := by
    have h1 := l_regValue_bit_at u1 s.basis 0 (by omega); have h2 := l_regValue_bit_at y1 s.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at h1 h2
    rw [h1, hu1_v, show (regValue y1 s.basis + 4 * regValue y3 s.basis) % 2 = regValue y1 s.basis % 2 by omega, ← h2]
  have hs_u11 : s.basis ((u1.drop 1).headD 0) = s.basis ((y1.drop 1).headD 0) := by
    have h1 := l_regValue_bit_at u1 s.basis 1 (by omega); have h2 := l_regValue_bit_at y1 s.basis 1 (by omega)
    simp only [Nat.pow_one] at h1 h2
    rw [h1, hu1_v, show ((regValue y1 s.basis + 4 * regValue y3 s.basis) / 2) % 2 = (regValue y1 s.basis / 2) % 2 by omega, ← h2]
  have hs_u12 : s.basis ((u1.drop 2).headD 0) = (s.basis ((y1.drop 2).headD 0) ^^ s.basis (y3.headD 0)) := by
    have h1 := l_regValue_bit_at u1 s.basis 2 (by omega); have h2 := l_regValue_bit_at y1 s.basis 2 (by omega)
    have h3 := l_regValue_bit_at y3 s.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at h1 h2 h3
    rw [h1, h2, h3, hu1_v, show (2 : Nat) ^ 2 = 4 from rfl, show (regValue y1 s.basis + 4 * regValue y3 s.basis) / 4 = regValue y1 s.basis / 4 + regValue y3 s.basis by omega, l_decide_add_mod2]
  have htl27 : (u0_hi.drop 27).tail = u0_hi.drop 28 := by rw [← List.drop_one, List.drop_drop]
  refine ⟨hpu.1.trans hp1, ?_, hpu.2.1, fun q hq => ?_⟩
  · intro q hq
    have hu0_2 : u0_hi.take 2 = [u0_hi.headD 0, (u0_hi.drop 1).headD 0] := by
      rcases u0_hi with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> try (simp at hu0)
      rfl
    have hu1_3 : u1.take 3 = [u1.headD 0, (u1.drop 1).headD 0, (u1.drop 2).headD 0] := by
      rcases u1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hu1)
      rfl
    have hr3_4 : r3.take 4 = [r3.headD 0, (r3.drop 1).headD 0, (r3.drop 2).headD 0, (r3.drop 3).headD 0] := by
      rcases r3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> try (simp at hr3)
      rfl
    have hnot_d27 : ∀ u, (u ∈ scExtra ∨ u ∈ u0_hi.take 2 ∨ u ∈ u1.take 3 ∨ u ∈ r3.take 4 ∨
        u ∈ ([sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire)) → u ∉ u0_hi.drop 27 := by
      intro u hu hm
      have hc := List.nodup_iff_count.mp hnd u
      have hu0s : (u0_hi.take 2).count u + (u0_hi.drop 27).count u ≤ u0_hi.count u := by
        have h1 := l_count_take_drop u0_hi 2 u
        have h2 : (u0_hi.drop 27).count u ≤ (u0_hi.drop 2).count u := by
          rw [show (27 : Nat) = 2 + 25 by omega, ← List.drop_drop]; exact W4_Toom4_Square.count_drop_le _ 25 u
        omega
      have hu1t := W4_Toom4_Square.count_take_le u1 3 u; have hr3t := W4_Toom4_Square.count_take_le r3 4 u
      have hpos2 := List.count_pos_iff.mpr hm
      simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at hc hu0s hu1t hr3t
      rcases hu with hu|hu|hu|hu|hu <;>
        (have hpos1 := List.count_pos_iff.mpr hu; simp only [W4_Toom4_Square.count_cons_eq, List.count_nil] at hpos1; omega)
    have hnot_tgts : ∀ u, (u ∈ scExtra ∨ u = r3.headD 0 ∨ u = (r3.drop 1).headD 0 ∨ u = (r3.drop 2).headD 0 ∨
        u = r5_1 ∨ u = r1_1 ∨ u = r2_1) → u ∉ tgts := by
      intro u hu hm
      have hc := List.nodup_iff_count.mp hnd u
      have hu0t := W4_Toom4_Square.count_take_le u0_hi 2 u; have hu1t := W4_Toom4_Square.count_take_le u1 3 u
      have hr3_sp : (r3.take 4).count u = ([r3.headD 0] : List Wire).count u + ([(r3.drop 1).headD 0] : List Wire).count u +
          ([(r3.drop 2).headD 0] : List Wire).count u + ([(r3.drop 3).headD 0] : List Wire).count u := by
        rw [hr3_4]; simp only [W4_Toom4_Square.count_cons_eq, List.count_nil]; omega
      have hr3t := W4_Toom4_Square.count_take_le r3 4 u
      have ht2 : tgts.count u ≤ (u0_hi.take 2).count u + (u1.take 3).count u +
          ([(r3.drop 3).headD 0] : List Wire).count u + ([sgnM2, r5_0, r1_0, r2_0] : List Wire).count u := by
        rw [hu0_2, hu1_3]; simp only [tgts, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega
      have hpos2 := List.count_pos_iff.mpr hm
      simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at hc hu0t hu1t hr3_sp hr3t ht2
      rcases hu with hu|rfl|rfl|rfl|rfl|rfl|rfl
      · have hpos1 := List.count_pos_iff.mpr hu; omega
      · simp only [beq_self_eq_true, ↓reduceIte] at hr3_sp; omega
      · simp only [beq_self_eq_true, ↓reduceIte] at hr3_sp; omega
      · simp only [beq_self_eq_true, ↓reduceIte] at hr3_sp; omega
      · simp only [beq_self_eq_true, ↓reduceIte] at hc; omega
      · simp only [beq_self_eq_true, ↓reduceIte] at hc; omega
      · simp only [beq_self_eq_true, ↓reduceIte] at hc; omega
    simp only [List.mem_append] at hq
    rcases hq with (((((hse_m | hu0_m) | hu1_m) | hr3_m) | h7_m) | hd28_m)
    · rw [hpu.2.2.2 q (hnot_d27 q (Or.inl hse_m)), hfr1 q (hnot_tgts q (Or.inl hse_m)), hse0 q hse_m]
    · rw [hpu.2.2.2 q (hnot_d27 q (Or.inr (Or.inl hu0_m)))]
      rw [hu0_2] at hu0_m; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu0_m
      rcases hu0_m with rfl | rfl
      · rw [hb_u00, hs_u00, Bool.xor_self]
      · rw [hb_u01, hs_u01]; cases s.basis ((y0r.drop 1).headD 0) <;> cases s.basis (y2.headD 0) <;> rfl
    · rw [hpu.2.2.2 q (hnot_d27 q (Or.inr (Or.inr (Or.inl hu1_m))))]
      rw [hu1_3] at hu1_m; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu1_m
      rcases hu1_m with rfl | rfl | rfl
      · rw [hb_u10, hs_u10, Bool.xor_self]
      · rw [hb_u11, hs_u11, Bool.xor_self]
      · rw [hb_u12, hs_u12]; cases s.basis ((y1.drop 2).headD 0) <;> cases s.basis (y3.headD 0) <;> rfl
    · rw [hpu.2.2.2 q (hnot_d27 q (Or.inr (Or.inr (Or.inr (Or.inl hr3_m)))))]
      rw [hr3_4] at hr3_m; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr3_m
      rcases hr3_m with rfl | rfl | rfl | rfl
      · rw [hfr1 _ (hnot_tgts _ (Or.inr (Or.inl rfl))), hr3_0]
      · rw [hfr1 _ (hnot_tgts _ (Or.inr (Or.inr (Or.inl rfl)))), hr3_1]
      · rw [hfr1 _ (hnot_tgts _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hr3_2]
      · rw [hb_r33, hr3_3]; cases s.basis ((g2.drop 1).headD 0) <;> cases s.basis (g2.headD 0) <;> cases s.basis (y1.headD 0) <;> rfl
    · rw [hpu.2.2.2 q (hnot_d27 q (Or.inr (Or.inr (Or.inr (Or.inr h7_m)))))]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h7_m
      rcases h7_m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hb_sgn, hsgn]; cases s.basis (g2.headD 0) <;> cases s.basis (y0r.headD 0) <;> cases s.basis (y1.headD 0) <;> rfl
      · rw [hb_r50, hr5_0, Bool.xor_self]
      · rw [hfr1 _ (hnot_tgts _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), hr5_1]
      · rw [hb_r10, hr1_0]; cases s.basis (y1.headD 0) <;> cases s.basis (y2.headD 0) <;> cases s.basis (y3.headD 0) <;> rfl
      · rw [hfr1 _ (hnot_tgts _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), hr1_1]
      · rw [hb_r20, hr2_0]; cases s.basis (y1.headD 0) <;> cases s.basis (y2.headD 0) <;> cases s.basis (y3.headD 0) <;> rfl
      · rw [hfr1 _ (hnot_tgts _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))), hr2_1]
    · exact hpu.2.2.1 q (htl27.symm ▸ hd28_m)
  · simp only [List.mem_append, not_or] at hq
    rw [hpu.2.2.2 q hq.2, hfr1 q hq.1]

private theorem r4RestoreProg27_spec (y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra : List Wire)
    (sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire)
    (hnd : (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ r4 ++ scExtra ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]).Nodup)
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hu0 : u0_hi.length = 66) (hu1 : u1.length = 67) (hg2 : g2.length = 67)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hse : scExtra.length = 9)
    (s sMid : State) (m : List Bool)
    (hu0_v : regValue u0_hi s.basis = regValue y0r s.basis + 2 * regValue y2 s.basis)
    (hu1_v : regValue u1 s.basis = regValue y1 s.basis + 4 * regValue y3 s.basis)
    (hr3_3 : s.basis ((r3.drop 3).headD 0) = (s.basis ((g2.drop 1).headD 0) ^^ s.basis (g2.headD 0) ^^ s.basis (y1.headD 0)))
    (hsgn : s.basis sgnM2 = (s.basis (g2.headD 0) ^^ s.basis (y0r.headD 0) ^^ s.basis (y1.headD 0)))
    (hr5_0 : s.basis r5_0 = s.basis (y3.headD 0))
    (hr1_0 : s.basis r1_0 = !(s.basis (y1.headD 0) ^^ s.basis (y2.headD 0) ^^ s.basis (y3.headD 0)))
    (hr2_0 : s.basis r2_0 = !(s.basis (y1.headD 0) ^^ s.basis (y2.headD 0) ^^ s.basis (y3.headD 0)))
    (hMid_cin : sMid.basis ((u0_hi.drop 27).headD 0) =
      decide (2 ^ 26 ≤ regValue (y0r.drop 1) s.basis % 2 ^ 26 + regValue y2 s.basis % 2 ^ 26))
    (hMid_d28 : AllZero (u0_hi.drop 28) sMid.basis)
    (hMid_tgts : AllZero [u0_hi.headD 0, (u0_hi.drop 1).headD 0, u1.headD 0, (u1.drop 1).headD 0,
      (u1.drop 2).headD 0, (r3.drop 3).headD 0, sgnM2, r5_0, r1_0, r2_0] sMid.basis)
    (hMid_out : ∀ q, q ∉ r4 ++ [u0_hi.headD 0, (u0_hi.drop 1).headD 0, u1.headD 0, (u1.drop 1).headD 0,
      (u1.drop 2).headD 0, (r3.drop 3).headD 0, sgnM2, r5_0, r1_0, r2_0] ++ u0_hi.drop 27 → sMid.basis q = s.basis q) :
    let out := run (r4RestoreProg27 y0r y1 y2 y3 u0_hi u1 g2 r3 sgnM2 r5_0 r1_0 r2_0) m sMid
    out.phase = sMid.phase ∧
    (∀ q ∈ r4, out.basis q = sMid.basis q) ∧
    (∀ q, q ∉ r4 → out.basis q = s.basis q) := by
  dsimp only; unfold r4RestoreProg27; dsimp only; rw [List.append_assoc]
  obtain ⟨m1, m2, hr⟩ := run_append2 _ _ m sMid; rw [hr]; clear hr
  set tgts := [u0_hi.headD 0, (u0_hi.drop 1).headD 0, u1.headD 0, (u1.drop 1).headD 0,
    (u1.drop 2).headD 0, (r3.drop 3).headD 0, sgnM2, r5_0, r1_0, r2_0]
  have hnd_lin : (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ [sgnM2, r5_0, r1_0, r2_0]).Nodup :=
    nodup_of_count_le_local hnd (fun w => by simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega)
  have hnd_pr : (y0r.drop 27 ++ y2.drop 26 ++ u0_hi.drop 27).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have h1 := W4_Toom4_Square.count_drop_le y0r 27 w; have h2 := W4_Toom4_Square.count_drop_le y2 26 w
      have h3 := W4_Toom4_Square.count_drop_le u0_hi 27 w; simp only [List.count_append]; omega)
  have htl27 : (u0_hi.drop 27).tail = u0_hi.drop 28 := by rw [← List.drop_one, List.drop_drop]
  have hpr := ECDSAAdd.Entrant.OptSquare.partialRecomputeAddOop_spec (y0r.drop 27) (y2.drop 26) (u0_hi.drop 27) hnd_pr
    (by simp [hu0]) (by simp [hy0r, hu0]) (by simp [hy2, hu0]) sMid m1 _ hMid_cin (htl27 ▸ hMid_d28)
  set s1 := run (OptSquare.partialRecomputeAddOop (y0r.drop 27) (y2.drop 26) (u0_hi.drop 27)) m1 sMid
  obtain ⟨hp2, hb_u00, hb_u01, hb_u10, hb_u11, hb_u12, hb_r33, hb_sgn, hb_r50, hb_r10, hb_r20, hfr2⟩ :=
    r4LinearNoR30_run_spec y0r y1 y2 y3 u0_hi u1 g2 r3 sgnM2 r5_0 r1_0 r2_0 hnd_lin hy0r hy1 hy2 hy3 hu0 hu1 hg2 hr3 s1 m2
  have htgts_cnt : ∀ w, tgts.count w ≤ (u0_hi.take 2).count w + (u1.take 3).count w +
      (r3.take 4).count w + ([sgnM2, r5_0, r1_0, r2_0] : List Wire).count w := by
    intro w
    have hu0_2 : u0_hi.take 2 = [u0_hi.headD 0, (u0_hi.drop 1).headD 0] := by
      rcases u0_hi with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> try (simp at hu0)
      rfl
    have hu1_3 : u1.take 3 = [u1.headD 0, (u1.drop 1).headD 0, (u1.drop 2).headD 0] := by
      rcases u1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hu1)
      rfl
    have hr3_4 : r3.take 4 = [r3.headD 0, (r3.drop 1).headD 0, (r3.drop 2).headD 0, (r3.drop 3).headD 0] := by
      rcases r3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> try (simp at hr3)
      rfl
    rw [hu0_2, hu1_3, hr3_4]; simp only [tgts, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega
  have hdisj_yg : ∀ q, (q ∈ y0r ∨ q ∈ y1 ∨ q ∈ y2 ∨ q ∈ y3 ∨ q ∈ g2) → q ∉ r4 ++ tgts ++ u0_hi.drop 27 := fun q hq hm => by
    have hc := List.nodup_iff_count.mp hnd q; have ht := htgts_cnt q
    have hu0s : (u0_hi.take 2).count q + (u0_hi.drop 27).count q ≤ u0_hi.count q := by
      have h1 := l_count_take_drop u0_hi 2 q
      have h2 : (u0_hi.drop 27).count q ≤ (u0_hi.drop 2).count q := by
        rw [show (27 : Nat) = 2 + 25 by omega, ← List.drop_drop]; exact W4_Toom4_Square.count_drop_le _ 25 q
      omega
    have hu1t := W4_Toom4_Square.count_take_le u1 3 q; have hr3t := W4_Toom4_Square.count_take_le r3 4 q
    have hp2' := List.count_pos_iff.mpr hm
    simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at hc ht hu0s hu1t hr3t hp2'
    rcases hq with hq|hq|hq|hq|hq <;> (have hpos1 := List.count_pos_iff.mpr hq; omega)
  have hdisj_tgts_d27 : ∀ q ∈ tgts, q ∉ u0_hi.drop 27 := fun q hq hm => by
    have hc := List.nodup_iff_count.mp hnd q; have ht := htgts_cnt q
    have hu0s : (u0_hi.take 2).count q + (u0_hi.drop 27).count q ≤ u0_hi.count q := by
      have h1 := l_count_take_drop u0_hi 2 q
      have h2 : (u0_hi.drop 27).count q ≤ (u0_hi.drop 2).count q := by
        rw [show (27 : Nat) = 2 + 25 by omega, ← List.drop_drop]; exact W4_Toom4_Square.count_drop_le _ 25 q
      omega
    have hu1t := W4_Toom4_Square.count_take_le u1 3 q; have hr3t := W4_Toom4_Square.count_take_le r3 4 q
    have hp1' := List.count_pos_iff.mpr hq; have hp2' := List.count_pos_iff.mpr hm
    simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at hc ht hu0s hu1t hr3t hp1' hp2'; omega
  have hdisj_r4 : ∀ q ∈ r4, q ∉ tgts ∧ q ∉ u0_hi.drop 27 := fun q hq => by
    have hc := List.nodup_iff_count.mp hnd q; have ht := htgts_cnt q
    have hu0t := W4_Toom4_Square.count_take_le u0_hi 2 q; have hu0d := W4_Toom4_Square.count_drop_le u0_hi 27 q
    have hu1t := W4_Toom4_Square.count_take_le u1 3 q; have hr3t := W4_Toom4_Square.count_take_le r3 4 q
    have hp1' := List.count_pos_iff.mpr hq
    simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at hc ht hu0t hu0d hu1t hr3t
    exact ⟨fun hm => by have hpos2 := List.count_pos_iff.mpr hm; omega,
           fun hm => by have hpos2 := List.count_pos_iff.mpr hm; omega⟩
  have hs1_yg : ∀ q, (q ∈ y0r ∨ q ∈ y1 ∨ q ∈ y2 ∨ q ∈ y3 ∨ q ∈ g2) → s1.basis q = s.basis q := fun q hq => by
    have hnd27 := hdisj_yg q hq
    rw [hpr.2.2 q (fun hm => hnd27 (by simp [hm])), hMid_out q hnd27]
  have hs1_d27 : ∀ q ∈ u0_hi.drop 27, s1.basis q = s.basis q := by
    have hval_eq : regValue (u0_hi.drop 27) s1.basis = regValue (u0_hi.drop 27) s.basis := by
      rw [hpr.2.1,
          regValue_congr (y0r.drop 27) sMid.basis s.basis (fun q hq => hMid_out q (hdisj_yg q (Or.inl (List.mem_of_mem_drop hq)))),
          regValue_congr (y2.drop 26) sMid.basis s.basis (fun q hq => hMid_out q (hdisj_yg q (Or.inr (Or.inr (Or.inl (List.mem_of_mem_drop hq))))))]
      have hu0_d1 : regValue (u0_hi.drop 1) s.basis = (regValue (y0r.drop 1) s.basis + regValue y2 s.basis) % 2 ^ (u0_hi.drop 1).length := by
        rw [regValue_drop_eq, regValue_drop_eq, hu0_v, List.length_drop, hu0, Nat.pow_one]
        have hlt1 : regValue y0r s.basis < 2 ^ 63 := by simpa [hy0r] using regValue_lt y0r s.basis
        have hlt2 : regValue y2 s.basis < 2 ^ 64 := by simpa [hy2] using regValue_lt y2 s.basis
        rw [show (regValue y0r s.basis + 2 * regValue y2 s.basis) / 2 = regValue y0r s.basis / 2 + regValue y2 s.basis by omega,
            Nat.mod_eq_of_lt (by omega)]
      have h := ECDSAAdd.Entrant.OptSquare.regValue_drop_add_carry (y0r.drop 1) y2 (u0_hi.drop 1) 26 s.basis (by simp [hu0]) hu0_d1
      simpa only [List.drop_drop] using h.symm
    exact OptSquareK2.regValue_inj (u0_hi.drop 27) s1.basis s.basis hval_eq
  have hs_u00 : s.basis (u0_hi.headD 0) = s.basis (y0r.headD 0) := by
    have h1 := l_regValue_bit_at u0_hi s.basis 0 (by omega); have h2 := l_regValue_bit_at y0r s.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at h1 h2
    rw [h1, hu0_v, show (regValue y0r s.basis + 2 * regValue y2 s.basis) % 2 = regValue y0r s.basis % 2 by omega, ← h2]
  have hs_u01 : s.basis ((u0_hi.drop 1).headD 0) = (s.basis ((y0r.drop 1).headD 0) ^^ s.basis (y2.headD 0)) := by
    have h1 := l_regValue_bit_at u0_hi s.basis 1 (by omega); have h2 := l_regValue_bit_at y0r s.basis 1 (by omega)
    have h3 := l_regValue_bit_at y2 s.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one, Nat.pow_one] at h1 h2 h3
    rw [h1, h2, h3, hu0_v, show (regValue y0r s.basis + 2 * regValue y2 s.basis) / 2 = regValue y0r s.basis / 2 + regValue y2 s.basis by omega, l_decide_add_mod2]
  have hs_u10 : s.basis (u1.headD 0) = s.basis (y1.headD 0) := by
    have h1 := l_regValue_bit_at u1 s.basis 0 (by omega); have h2 := l_regValue_bit_at y1 s.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at h1 h2
    rw [h1, hu1_v, show (regValue y1 s.basis + 4 * regValue y3 s.basis) % 2 = regValue y1 s.basis % 2 by omega, ← h2]
  have hs_u11 : s.basis ((u1.drop 1).headD 0) = s.basis ((y1.drop 1).headD 0) := by
    have h1 := l_regValue_bit_at u1 s.basis 1 (by omega); have h2 := l_regValue_bit_at y1 s.basis 1 (by omega)
    simp only [Nat.pow_one] at h1 h2
    rw [h1, hu1_v, show ((regValue y1 s.basis + 4 * regValue y3 s.basis) / 2) % 2 = (regValue y1 s.basis / 2) % 2 by omega, ← h2]
  have hs_u12 : s.basis ((u1.drop 2).headD 0) = (s.basis ((y1.drop 2).headD 0) ^^ s.basis (y3.headD 0)) := by
    have h1 := l_regValue_bit_at u1 s.basis 2 (by omega); have h2 := l_regValue_bit_at y1 s.basis 2 (by omega)
    have h3 := l_regValue_bit_at y3 s.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at h1 h2 h3
    rw [h1, h2, h3, hu1_v, show (2 : Nat) ^ 2 = 4 from rfl, show (regValue y1 s.basis + 4 * regValue y3 s.basis) / 4 = regValue y1 s.basis / 4 + regValue y3 s.basis by omega, l_decide_add_mod2]
  have hs1_t0 : ∀ q ∈ tgts, s1.basis q = false := fun q hq =>
    (hpr.2.2 q (hdisj_tgts_d27 q hq)).trans (hMid_tgts q hq)
  refine ⟨hp2.trans hpr.1, fun q hq => by
    rw [hfr2 q (hdisj_r4 q hq).1, hpr.2.2 q (hdisj_r4 q hq).2], fun q hq => ?_⟩
  by_cases ht : q ∈ tgts
  · simp only [tgts, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hb_u00, hs1_t0 _ (by simp [tgts]), hs1_yg _ (Or.inl (headD_mem_of_pos y0r (by omega))), hs_u00, Bool.false_xor]
    · rw [hb_u01, hs1_t0 _ (by simp [tgts]), hs1_yg _ (Or.inl (headD_drop_mem y0r 1 (by omega))),
          hs1_yg _ (Or.inr (Or.inr (Or.inl (headD_mem_of_pos y2 (by omega))))), hs_u01, Bool.false_xor]
    · rw [hb_u10, hs1_t0 _ (by simp [tgts]), hs1_yg _ (Or.inr (Or.inl (headD_mem_of_pos y1 (by omega)))), hs_u10, Bool.false_xor]
    · rw [hb_u11, hs1_t0 _ (by simp [tgts]), hs1_yg _ (Or.inr (Or.inl (headD_drop_mem y1 1 (by omega)))), hs_u11, Bool.false_xor]
    · rw [hb_u12, hs1_t0 _ (by simp [tgts]), hs1_yg _ (Or.inr (Or.inl (headD_drop_mem y1 2 (by omega)))),
          hs1_yg _ (Or.inr (Or.inr (Or.inr (Or.inl (headD_mem_of_pos y3 (by omega)))))), hs_u12, Bool.false_xor]
    · rw [hb_r33, hs1_t0 _ (by simp [tgts]),
          hs1_yg _ (Or.inr (Or.inr (Or.inr (Or.inr (headD_drop_mem g2 1 (by omega)))))),
          hs1_yg _ (Or.inr (Or.inr (Or.inr (Or.inr (headD_mem_of_pos g2 (by omega)))))),
          hs1_yg _ (Or.inr (Or.inl (headD_mem_of_pos y1 (by omega)))), hr3_3, Bool.false_xor]
    · rw [hb_sgn, hs1_t0 _ (by simp [tgts]),
          hs1_yg _ (Or.inr (Or.inr (Or.inr (Or.inr (headD_mem_of_pos g2 (by omega)))))),
          hs1_yg _ (Or.inl (headD_mem_of_pos y0r (by omega))),
          hs1_yg _ (Or.inr (Or.inl (headD_mem_of_pos y1 (by omega)))), hsgn, Bool.false_xor]
    · rw [hb_r50, hs1_t0 _ (by simp [tgts]), hs1_yg _ (Or.inr (Or.inr (Or.inr (Or.inl (headD_mem_of_pos y3 (by omega)))))), hr5_0, Bool.false_xor]
    · rw [hb_r10, hs1_t0 _ (by simp [tgts]), hs1_yg _ (Or.inr (Or.inl (headD_mem_of_pos y1 (by omega)))),
          hs1_yg _ (Or.inr (Or.inr (Or.inl (headD_mem_of_pos y2 (by omega))))),
          hs1_yg _ (Or.inr (Or.inr (Or.inr (Or.inl (headD_mem_of_pos y3 (by omega)))))), hr1_0]
      cases s.basis (y1.headD 0) <;> cases s.basis (y2.headD 0) <;> cases s.basis (y3.headD 0) <;> rfl
    · rw [hb_r20, hs1_t0 _ (by simp [tgts]), hs1_yg _ (Or.inr (Or.inl (headD_mem_of_pos y1 (by omega)))),
          hs1_yg _ (Or.inr (Or.inr (Or.inl (headD_mem_of_pos y2 (by omega))))),
          hs1_yg _ (Or.inr (Or.inr (Or.inr (Or.inl (headD_mem_of_pos y3 (by omega)))))), hr2_0]
      cases s.basis (y1.headD 0) <;> cases s.basis (y2.headD 0) <;> cases s.basis (y3.headD 0) <;> rfl
  · rw [hfr2 q ht]
    by_cases hd27 : q ∈ u0_hi.drop 27
    · exact hs1_d27 q hd27
    · rw [hpr.2.2 q hd27]; exact hMid_out q (by simp [hq, ht, hd27])

private theorem r4SqWrapMakeR34_spec (y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra : List Wire)
    (sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire)
    (hnd : (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ r4 ++ scExtra ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]).Nodup)
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hu0 : u0_hi.length = 66) (hu1 : u1.length = 67) (hg2 : g2.length = 67)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hse : scExtra.length = 9)
    (s : State) (m : List Bool)
    (hQlt : (regValue g2 s.basis * regValue g2 s.basis + regValue g2 s.basis) / 2 < 2 ^ 132)
    (hr4_0 : AllZero r4 s.basis) (hse0 : AllZero scExtra s.basis)
    (hu0_v : regValue u0_hi s.basis = regValue y0r s.basis + 2 * regValue y2 s.basis)
    (hu1_v : regValue u1 s.basis = regValue y1 s.basis + 4 * regValue y3 s.basis)
    (hr3_0 : s.basis (r3.headD 0) = false) (hr3_1 : s.basis ((r3.drop 1).headD 0) = false) (hr3_2 : s.basis ((r3.drop 2).headD 0) = false)
    (hr3_3 : s.basis ((r3.drop 3).headD 0) = (s.basis ((g2.drop 1).headD 0) ^^ s.basis (g2.headD 0) ^^ s.basis (y1.headD 0)))
    (hsgn : s.basis sgnM2 = (s.basis (g2.headD 0) ^^ s.basis (y0r.headD 0) ^^ s.basis (y1.headD 0)))
    (hr5_0 : s.basis r5_0 = s.basis (y3.headD 0)) (hr5_1 : s.basis r5_1 = false)
    (hr1_0 : s.basis r1_0 = !(s.basis (y1.headD 0) ^^ s.basis (y2.headD 0) ^^ s.basis (y3.headD 0))) (hr1_1 : s.basis r1_1 = false)
    (hr2_0 : s.basis r2_0 = !(s.basis (y1.headD 0) ^^ s.basis (y2.headD 0) ^^ s.basis (y3.headD 0))) (hr2_1 : s.basis r2_1 = false) :
    let out := run (r4SqWrapMakeR34 y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1) m s
    let q := (regValue g2 s.basis * regValue g2 s.basis + regValue g2 s.basis) / 2
    out.phase = s.phase ∧
    out.basis (r4.headD 0) = false ∧
    out.basis ((r4.drop 2).headD 0) = false ∧
    (regValue (r4.drop 3) out.basis : Int) - (OptSquareCore.b2n (out.basis ((r4.drop 1).headD 0)) : Int) * (2 ^ 132 : Int) = -(q : Int) ∧
    ∀ q', q' ∉ r4 → out.basis q' = s.basis q' := by
  dsimp only; unfold r4SqWrapMakeR34; dsimp only
  set poolR4 := r4PoolOf27 u0_hi u1 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1
  set s4 := (r4.drop 1).headD 0
  obtain ⟨m12, m3, hr⟩ := run_append2 _ _ m s; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := run_append2 _ (negR4BodyMake g2 (r4.drop 3) s4 poolR4) m12 s; rw [hr]; clear hr
  set tgts := [u0_hi.headD 0, (u0_hi.drop 1).headD 0, u1.headD 0, (u1.drop 1).headD 0,
    (u1.drop 2).headD 0, (r3.drop 3).headD 0, sgnM2, r5_0, r1_0, r2_0]
  have hf := r4FreeProg27_spec y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1
    hnd hy0r hy1 hy2 hy3 hu0 hu1 hg2 hr3 hr4 hse s m1 hu0_v hu1_v hr3_0 hr3_1 hr3_2 hr3_3 hsgn hr5_0 hr5_1 hr1_0 hr1_1 hr2_0 hr2_1 hse0
  set s1 := run (r4FreeProg27 y0r y1 y2 y3 u0_hi u1 g2 r3 sgnM2 r5_0 r1_0 r2_0) m1 s
  have htgts_cnt : ∀ w, tgts.count w ≤ (u0_hi.take 2).count w + (u1.take 3).count w +
      (r3.take 4).count w + ([sgnM2, r5_0, r1_0, r2_0] : List Wire).count w := by
    intro w
    have hu0_2 : u0_hi.take 2 = [u0_hi.headD 0, (u0_hi.drop 1).headD 0] := by
      rcases u0_hi with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> try (simp at hu0)
      rfl
    have hu1_3 : u1.take 3 = [u1.headD 0, (u1.drop 1).headD 0, (u1.drop 2).headD 0] := by
      rcases u1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hu1)
      rfl
    have hr3_4 : r3.take 4 = [r3.headD 0, (r3.drop 1).headD 0, (r3.drop 2).headD 0, (r3.drop 3).headD 0] := by
      rcases r3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> try (simp at hr3)
      rfl
    rw [hu0_2, hu1_3, hr3_4]; simp only [tgts, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega
  have hnd_body : (g2 ++ r4.drop 3 ++ [s4] ++ poolR4).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have h1 := l_count_r4_02_d3 r4 hr4 w; have h2 := l_count_u0_hi_pool27 u0_hi hu0 w
      have h3 := W4_Toom4_Square.count_take_le u1 3 w; have h4 := W4_Toom4_Square.count_take_le r3 4 w
      simp only [poolR4, r4PoolOf27, s4, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at h1 h2 h3 h4 ⊢; omega)
  have hdisj_gr4 : ∀ q, (q ∈ g2 ∨ q ∈ r4) → q ∉ tgts ++ u0_hi.drop 27 := fun q hq hm => by
    have hc := List.nodup_iff_count.mp hnd q; have ht := htgts_cnt q
    have hu0t := W4_Toom4_Square.count_take_le u0_hi 2 q; have hu0d := W4_Toom4_Square.count_drop_le u0_hi 27 q
    have hu1t := W4_Toom4_Square.count_take_le u1 3 q; have hr3t := W4_Toom4_Square.count_take_le r3 4 q
    have hp2' := List.count_pos_iff.mpr hm
    simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at hc ht hu0t hu0d hu1t hr3t hp2'
    rcases hq with hq|hq <;> (have hpos1 := List.count_pos_iff.mpr hq; omega)
  have hs1_g2 : regValue g2 s1.basis = regValue g2 s.basis :=
    regValue_congr g2 _ _ (fun q hq => hf.2.2.2 q (hdisj_gr4 q (Or.inl hq)))
  have hs1_r4_0 : AllZero r4 s1.basis := fun q hq => (hf.2.2.2 q (hdisj_gr4 q (Or.inr hq))).trans (hr4_0 q hq)
  have hs1_pool0 : AllZero poolR4 s1.basis := fun q hq => by
    simp only [poolR4, r4PoolOf27, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with ((((((h | (h | h)) | h) | h) | h) | h) | h)
    · exact hf.2.1 q (by simp [h])
    · rw [h]; exact hs1_r4_0 _ (headD_mem_of_pos r4 (by omega))
    · rw [h]; exact hs1_r4_0 _ (headD_drop_mem r4 2 (by omega))
    · exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
    · exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
    · exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
    · exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
    · exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
  have hbd := negR4BodyMake_spec g2 (r4.drop 3) s4 poolR4 hnd_body hg2 (by simp [hr4])
    (by simp [poolR4, r4PoolOf27, hse, hu0, hu1, hr3]) s1 m2 (by rwa [hs1_g2])
    (fun q hq => hs1_r4_0 q (List.mem_of_mem_drop hq)) (hs1_r4_0 s4 (headD_drop_mem r4 1 (by omega))) hs1_pool0
  set s2 := run (negR4BodyMake g2 (r4.drop 3) s4 poolR4) m2 s1
  have hnot_r4 : ∀ q, (q ∈ tgts ∨ q ∈ u0_hi.drop 27) → q ∉ r4 := fun q hq hm =>
    hdisj_gr4 q (Or.inr hm) (by rcases hq with h | h <;> simp [h])
  have hds_sub : ∀ q ∈ r4.drop 3 ++ [s4], q ∈ r4 := fun q hq => by
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with h | rfl
    · exact List.mem_of_mem_drop h
    · exact headD_drop_mem r4 1 (by omega)
  have hres := r4RestoreProg27_spec y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1
    hnd hy0r hy1 hy2 hy3 hu0 hu1 hg2 hr3 hr4 hse s s2 m3 hu0_v hu1_v hr3_3 hsgn hr5_0 hr1_0 hr2_0
    (by rw [hbd.2.2 _ (fun hm => hnot_r4 _ (Or.inr (headD_mem_of_pos (u0_hi.drop 27) (by simp [hu0]))) (hds_sub _ hm)), hf.2.2.1])
    (fun q hq => by
      have hqd27 : q ∈ u0_hi.drop 27 := by rw [show (28 : Nat) = 27 + 1 by omega, ← List.drop_drop] at hq; exact List.mem_of_mem_drop hq
      rw [hbd.2.2 q (fun hm => hnot_r4 q (Or.inr hqd27) (hds_sub q hm)), hf.2.1 q (by simp [hq])])
    (fun q hq => by
      rw [hbd.2.2 q (fun hm => hnot_r4 q (Or.inl hq) (hds_sub q hm))]
      have hq_sub : q ∈ u0_hi.take 2 ++ u1.take 3 ++ r3.take 4 ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] :=
        l_count_mem_of_le (fun w => by
          have htc := htgts_cnt w
          have hsub : ([sgnM2, r5_0, r1_0, r2_0] : List Wire).count w ≤
              ([sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire).count w :=
            (List.Sublist.cons₂ sgnM2 (List.Sublist.cons₂ r5_0 (List.Sublist.cons r5_1
              (List.Sublist.cons₂ r1_0 (List.Sublist.cons r1_1 (List.Sublist.cons₂ r2_0
                (List.Sublist.cons r2_1 List.Sublist.slnil))))))).count_le w
          exact le_trans htc (by simp only [List.count_append]; omega)) hq
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq_sub
      exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto))
    (fun q hq => by
      simp only [List.mem_append, not_or] at hq
      rw [hbd.2.2 q (fun hm => hq.1.1 (hds_sub q hm)),
          hf.2.2.2 q (by simp only [List.mem_append, not_or]; exact ⟨hq.1.2, hq.2⟩)])
  have hr4_sp : r4 = r4.headD 0 :: (r4.drop 1).headD 0 :: (r4.drop 2).headD 0 :: r4.drop 3 := by
    rcases r4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hr4)
    rfl
  have hr4_nd : r4.Nodup := nodup_of_count_le_local hnd (fun w => by simp only [List.count_append]; omega)
  have hr4_nd3 : (r4.headD 0 :: (r4.drop 1).headD 0 :: (r4.drop 2).headD 0 :: r4.drop 3).Nodup := hr4_sp ▸ hr4_nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hr4_nd3
  refine ⟨hres.1.trans (hbd.1.trans hf.1), ?_, ?_, ?_, hres.2.2⟩
  · rw [hres.2.1 _ (headD_mem_of_pos r4 (by omega)),
        hbd.2.2 _ (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hr4_nd3.1.2.2, hr4_nd3.1.1⟩),
        hs1_r4_0 _ (headD_mem_of_pos r4 (by omega))]
  · rw [hres.2.1 _ (headD_drop_mem r4 2 (by omega)),
        hbd.2.2 _ (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hr4_nd3.2.2.1, Ne.symm hr4_nd3.2.1.1⟩),
        hs1_r4_0 _ (headD_drop_mem r4 2 (by omega))]
  · rw [regValue_congr (r4.drop 3) _ s2.basis (fun q hq => hres.2.1 q (List.mem_of_mem_drop hq)),
        hres.2.1 s4 (headD_drop_mem r4 1 (by omega))]
    simpa only [hs1_g2] using hbd.2.1

private theorem r4SqWrapClearR34_spec (y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra : List Wire)
    (sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire)
    (hnd : (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ r4 ++ scExtra ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]).Nodup)
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hu0 : u0_hi.length = 66) (hu1 : u1.length = 67) (hg2 : g2.length = 67)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hse : scExtra.length = 9)
    (s : State) (m : List Bool)
    (hQlt : (regValue g2 s.basis * regValue g2 s.basis + regValue g2 s.basis) / 2 < 2 ^ 132)
    (hr4_b0 : s.basis (r4.headD 0) = false) (hr4_b2 : s.basis ((r4.drop 2).headD 0) = false)
    (hr4_v : (regValue (r4.drop 3) s.basis : Int) - (OptSquareCore.b2n (s.basis ((r4.drop 1).headD 0)) : Int) * (2 ^ 132 : Int) =
      -(((regValue g2 s.basis * regValue g2 s.basis + regValue g2 s.basis) / 2 : Nat) : Int))
    (hse0 : AllZero scExtra s.basis)
    (hu0_v : regValue u0_hi s.basis = regValue y0r s.basis + 2 * regValue y2 s.basis)
    (hu1_v : regValue u1 s.basis = regValue y1 s.basis + 4 * regValue y3 s.basis)
    (hr3_0 : s.basis (r3.headD 0) = false) (hr3_1 : s.basis ((r3.drop 1).headD 0) = false) (hr3_2 : s.basis ((r3.drop 2).headD 0) = false)
    (hr3_3 : s.basis ((r3.drop 3).headD 0) = (s.basis ((g2.drop 1).headD 0) ^^ s.basis (g2.headD 0) ^^ s.basis (y1.headD 0)))
    (hsgn : s.basis sgnM2 = (s.basis (g2.headD 0) ^^ s.basis (y0r.headD 0) ^^ s.basis (y1.headD 0)))
    (hr5_0 : s.basis r5_0 = s.basis (y3.headD 0)) (hr5_1 : s.basis r5_1 = false)
    (hr1_0 : s.basis r1_0 = !(s.basis (y1.headD 0) ^^ s.basis (y2.headD 0) ^^ s.basis (y3.headD 0))) (hr1_1 : s.basis r1_1 = false)
    (hr2_0 : s.basis r2_0 = !(s.basis (y1.headD 0) ^^ s.basis (y2.headD 0) ^^ s.basis (y3.headD 0))) (hr2_1 : s.basis r2_1 = false) :
    let out := run (r4SqWrapClearR34 y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1) m s
    out.phase = s.phase ∧ AllZero r4 out.basis ∧ ∀ q, q ∉ r4 → out.basis q = s.basis q := by
  dsimp only; unfold r4SqWrapClearR34; dsimp only
  set poolR4 := r4PoolOf27 u0_hi u1 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1
  set s4 := (r4.drop 1).headD 0
  obtain ⟨m12, m3, hr⟩ := run_append2 _ _ m s; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := run_append2 _ (negR4BodyClear g2 (r4.drop 3) s4 poolR4) m12 s; rw [hr]; clear hr
  set tgts := [u0_hi.headD 0, (u0_hi.drop 1).headD 0, u1.headD 0, (u1.drop 1).headD 0,
    (u1.drop 2).headD 0, (r3.drop 3).headD 0, sgnM2, r5_0, r1_0, r2_0]
  have hf := r4FreeProg27_spec y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1
    hnd hy0r hy1 hy2 hy3 hu0 hu1 hg2 hr3 hr4 hse s m1 hu0_v hu1_v hr3_0 hr3_1 hr3_2 hr3_3 hsgn hr5_0 hr5_1 hr1_0 hr1_1 hr2_0 hr2_1 hse0
  set s1 := run (r4FreeProg27 y0r y1 y2 y3 u0_hi u1 g2 r3 sgnM2 r5_0 r1_0 r2_0) m1 s
  have htgts_cnt : ∀ w, tgts.count w ≤ (u0_hi.take 2).count w + (u1.take 3).count w +
      (r3.take 4).count w + ([sgnM2, r5_0, r1_0, r2_0] : List Wire).count w := by
    intro w
    have hu0_2 : u0_hi.take 2 = [u0_hi.headD 0, (u0_hi.drop 1).headD 0] := by
      rcases u0_hi with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> try (simp at hu0)
      rfl
    have hu1_3 : u1.take 3 = [u1.headD 0, (u1.drop 1).headD 0, (u1.drop 2).headD 0] := by
      rcases u1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hu1)
      rfl
    have hr3_4 : r3.take 4 = [r3.headD 0, (r3.drop 1).headD 0, (r3.drop 2).headD 0, (r3.drop 3).headD 0] := by
      rcases r3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> try (simp at hr3)
      rfl
    rw [hu0_2, hu1_3, hr3_4]; simp only [tgts, W4_Toom4_Square.count_cons_eq, List.count_nil]; omega
  have hnd_body : (g2 ++ r4.drop 3 ++ [s4] ++ poolR4).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have h1 := l_count_r4_02_d3 r4 hr4 w; have h2 := l_count_u0_hi_pool27 u0_hi hu0 w
      have h3 := W4_Toom4_Square.count_take_le u1 3 w; have h4 := W4_Toom4_Square.count_take_le r3 4 w
      simp only [poolR4, r4PoolOf27, s4, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at h1 h2 h3 h4 ⊢; omega)
  have hdisj_gr4 : ∀ q, (q ∈ g2 ∨ q ∈ r4) → q ∉ tgts ++ u0_hi.drop 27 := fun q hq hm => by
    have hc := List.nodup_iff_count.mp hnd q; have ht := htgts_cnt q
    have hu0t := W4_Toom4_Square.count_take_le u0_hi 2 q; have hu0d := W4_Toom4_Square.count_drop_le u0_hi 27 q
    have hu1t := W4_Toom4_Square.count_take_le u1 3 q; have hr3t := W4_Toom4_Square.count_take_le r3 4 q
    have hp2' := List.count_pos_iff.mpr hm
    simp only [List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at hc ht hu0t hu0d hu1t hr3t hp2'
    rcases hq with hq|hq <;> (have hpos1 := List.count_pos_iff.mpr hq; omega)
  have hs1_g2 : regValue g2 s1.basis = regValue g2 s.basis :=
    regValue_congr g2 _ _ (fun q hq => hf.2.2.2 q (hdisj_gr4 q (Or.inl hq)))
  have hs1_r4 : ∀ q ∈ r4, s1.basis q = s.basis q := fun q hq => hf.2.2.2 q (hdisj_gr4 q (Or.inr hq))
  have hs1_pool0 : AllZero poolR4 s1.basis := fun q hq => by
    simp only [poolR4, r4PoolOf27, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with ((((((h | (h | h)) | h) | h) | h) | h) | h)
    · exact hf.2.1 q (by simp [h])
    · rw [h, hs1_r4 _ (headD_mem_of_pos r4 (by omega)), hr4_b0]
    · rw [h, hs1_r4 _ (headD_drop_mem r4 2 (by omega)), hr4_b2]
    · exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
    · exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
    · exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
    · exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
    · exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
  have hbd := negR4BodyClear_spec g2 (r4.drop 3) s4 poolR4 hnd_body hg2 (by simp [hr4])
    (by simp [poolR4, r4PoolOf27, hse, hu0, hu1, hr3]) s1 m2 (by rwa [hs1_g2])
    (by rw [regValue_congr (r4.drop 3) _ s.basis (fun q hq => hs1_r4 q (List.mem_of_mem_drop hq)),
            hs1_r4 s4 (headD_drop_mem r4 1 (by omega)), hs1_g2]; exact hr4_v)
    hs1_pool0
  set s2 := run (negR4BodyClear g2 (r4.drop 3) s4 poolR4) m2 s1
  have hnot_r4 : ∀ q, (q ∈ tgts ∨ q ∈ u0_hi.drop 27) → q ∉ r4 := fun q hq hm =>
    hdisj_gr4 q (Or.inr hm) (by rcases hq with h | h <;> simp [h])
  have hds_sub : ∀ q ∈ r4.drop 3 ++ [s4], q ∈ r4 := fun q hq => by
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with h | rfl
    · exact List.mem_of_mem_drop h
    · exact headD_drop_mem r4 1 (by omega)
  have hres := r4RestoreProg27_spec y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1
    hnd hy0r hy1 hy2 hy3 hu0 hu1 hg2 hr3 hr4 hse s s2 m3 hu0_v hu1_v hr3_3 hsgn hr5_0 hr1_0 hr2_0
    (by rw [hbd.2.2.2 _ (fun hm => hnot_r4 _ (Or.inr (headD_mem_of_pos (u0_hi.drop 27) (by simp [hu0]))) (hds_sub _ hm)), hf.2.2.1])
    (fun q hq => by
      have hqd27 : q ∈ u0_hi.drop 27 := by rw [show (28 : Nat) = 27 + 1 by omega, ← List.drop_drop] at hq; exact List.mem_of_mem_drop hq
      rw [hbd.2.2.2 q (fun hm => hnot_r4 q (Or.inr hqd27) (hds_sub q hm)), hf.2.1 q (by simp [hq])])
    (fun q hq => by
      rw [hbd.2.2.2 q (fun hm => hnot_r4 q (Or.inl hq) (hds_sub q hm))]
      have hq_sub : q ∈ u0_hi.take 2 ++ u1.take 3 ++ r3.take 4 ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] :=
        l_count_mem_of_le (fun w => by
          have htc := htgts_cnt w
          have hsub : ([sgnM2, r5_0, r1_0, r2_0] : List Wire).count w ≤
              ([sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire).count w :=
            (List.Sublist.cons₂ sgnM2 (List.Sublist.cons₂ r5_0 (List.Sublist.cons r5_1
              (List.Sublist.cons₂ r1_0 (List.Sublist.cons r1_1 (List.Sublist.cons₂ r2_0
                (List.Sublist.cons r2_1 List.Sublist.slnil))))))).count_le w
          exact le_trans htc (by simp only [List.count_append]; omega)) hq
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq_sub
      exact hf.2.1 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto))
    (fun q hq => by
      simp only [List.mem_append, not_or] at hq
      rw [hbd.2.2.2 q (fun hm => hq.1.1 (hds_sub q hm)),
          hf.2.2.2 q (by simp only [List.mem_append, not_or]; exact ⟨hq.1.2, hq.2⟩)])
  have hr4_sp : r4 = r4.headD 0 :: (r4.drop 1).headD 0 :: (r4.drop 2).headD 0 :: r4.drop 3 := by
    rcases r4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hr4)
    rfl
  have hr4_nd : r4.Nodup := nodup_of_count_le_local hnd (fun w => by simp only [List.count_append]; omega)
  have hr4_nd3 : (r4.headD 0 :: (r4.drop 1).headD 0 :: (r4.drop 2).headD 0 :: r4.drop 3).Nodup := hr4_sp ▸ hr4_nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hr4_nd3
  refine ⟨hres.1.trans (hbd.1.trans hf.1), fun q hq => ?_, hres.2.2⟩
  rw [hres.2.1 q hq]
  rw [hr4_sp] at hq; simp only [List.mem_cons] at hq
  rcases hq with rfl | rfl | rfl | hq
  · rw [hbd.2.2.2 _ (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hr4_nd3.1.2.2, hr4_nd3.1.1⟩),
        hs1_r4 _ (headD_mem_of_pos r4 (by omega)), hr4_b0]
  · exact hbd.2.2.1
  · rw [hbd.2.2.2 _ (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨hr4_nd3.2.2.1, Ne.symm hr4_nd3.2.1.1⟩),
        hs1_r4 _ (headD_drop_mem r4 2 (by omega)), hr4_b2]
  · exact hbd.2.1 q hq

theorem makeR34R34_stat {U : List Wire} (y0r y1 y2 y3 r3 r4 sc34 : List Wire)
    (r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire)
    (hctx : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34 ++ [r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]))
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hsc : 210 ≤ sc34.length) :
    ProgStat U (makeR34R34 y0r y1 y2 y3 r3 r4 sc34 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1) makeR34R34Cnt := by
  unfold makeR34R34 makeR34R34Cnt; dsimp only
  set u0_hi := sc34.take 66; set s1 := sc34.drop 66; set u1 := s1.take 67
  set s2 := s1.drop 67; set g2 := s2.take 67; set s3 := s2.drop 67
  set sgnM2 := s3.headD 0; set scExtra := s3.tail.take 9
  have hcnt : ∀ w, u0_hi.count w + u1.count w + g2.count w +
      ([sgnM2] : List Wire).count w + scExtra.count w ≤ sc34.count w := by
    intro w
    have h1 := l_count_take_drop sc34 66 w; have h2 := l_count_take_drop s1 67 w
    have h3 := l_count_take_drop s2 67 w
    have hs3_l : 10 ≤ s3.length := by simp [s3, s2, s1]; omega
    have h4 := l_count_headD_tail s3 (by omega) w
    have h5 := W4_Toom4_Square.count_take_le s3.tail 9 w
    dsimp only [u0_hi, s1, u1, s2, g2, s3, sgnM2, scExtra] at h1 h2 h3 h4 h5 ⊢; omega
  have hu0_l : u0_hi.length = 66 := by simp [u0_hi]; omega
  have hu1_l : u1.length = 67 := by simp [u1, s1]; omega
  have hg2_l : g2.length = 67 := by simp [g2, s2, s1]; omega
  have hse_l : scExtra.length = 9 := by simp [scExtra, s3, s2, s1]; omega
  have hc_u0 : CtxOK U (y0r ++ y2 ++ u0_hi) := CtxOK.of_count_le hctx (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  have hc_u1 : CtxOK U (y1 ++ y3 ++ u1) := CtxOK.of_count_le hctx (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  have hc_g2 : CtxOK U (u0_hi ++ u1 ++ g2) := CtxOK.of_count_le hctx (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  have hc_r3 : CtxOK U (g2 ++ r3.drop 3 ++ r4) := CtxOK.of_count_le hctx (fun w => by
    have := hcnt w; have := W4_Toom4_Square.count_drop_le r3 3 w; simp only [List.count_append]; omega)
  have hc_oad : CtxOK U (u0_hi ++ u1 ++ g2 ++ [sgnM2]) := CtxOK.of_count_le hctx (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  have hc_r4w : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ r4 ++ scExtra ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]) :=
    CtxOK.of_count_le hctx (fun w => by
      have h := hcnt w
      have hsgn : ([sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire).count w =
          ([sgnM2] : List Wire).count w + ([r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire).count w := by
        rw [← List.count_append]; rfl
      simp only [List.count_append]; omega)
  have h_u0 := addShiftedOop_stat y0r y2 1 u0_hi hc_u0
  have h_u1 := addShiftedOop_stat y1 y3 2 u1 hc_u1
  have h_g2 := addOutOfPlace_stat u0_hi u1 g2 hc_g2
  have h_r3 := negR3BodyMake_stat g2 (r3.drop 3) r4 hc_r3 hg2_l (by simp [hr3]) (by omega)
  have h_ug2 := uncomputeAddOop0T_stat u0_hi u1 g2 hc_g2
  have h_om := oddAbsDiffHalfMake_stat u0_hi u1 g2 sgnM2 hc_oad
  have h_r4 := r4SqWrapMakeR34_stat y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1
    hc_r4w hy0r hy1 hy2 hy3 hu0_l hu1_l hg2_l hr3 hr4 hse_l
  have h_oc := oddAbsDiffHalfClear_stat u0_hi u1 g2 sgnM2 hc_oad
  have h_uu1 := uncomputeAddShiftedOop0T_stat y1 y3 2 u1 hc_u1
  have h_uu0 := uncomputeAddShiftedOop0T_stat y0r y2 1 u0_hi hc_u0
  simp only [hy0r, hy1, hy2, hy3, hu0_l, hu1_l, hg2_l] at h_u0 h_u1 h_g2 h_ug2 h_om h_oc h_uu1 h_uu0
  exact (((((((((h_u0.append h_u1).append h_g2).append h_r3).append h_ug2).append
    h_om).append h_r4).append h_oc).append h_uu1).append h_uu0)

theorem clearR43R34_stat {U : List Wire} (y0r y1 y2 y3 r3 r4 sc34 : List Wire)
    (r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire)
    (hctx : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34 ++ [r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]))
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hsc : 210 ≤ sc34.length) :
    ProgStat U (clearR43R34 y0r y1 y2 y3 r3 r4 sc34 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1) clearR43R34Cnt := by
  unfold clearR43R34 clearR43R34Cnt; dsimp only
  set u0_hi := sc34.take 66; set s1 := sc34.drop 66; set u1 := s1.take 67
  set s2 := s1.drop 67; set g2 := s2.take 67; set s3 := s2.drop 67
  set sgnM2 := s3.headD 0; set scExtra := s3.tail.take 9
  have hcnt : ∀ w, u0_hi.count w + u1.count w + g2.count w +
      ([sgnM2] : List Wire).count w + scExtra.count w ≤ sc34.count w := by
    intro w
    have h1 := l_count_take_drop sc34 66 w; have h2 := l_count_take_drop s1 67 w
    have h3 := l_count_take_drop s2 67 w
    have hs3_l : 10 ≤ s3.length := by simp [s3, s2, s1]; omega
    have h4 := l_count_headD_tail s3 (by omega) w
    have h5 := W4_Toom4_Square.count_take_le s3.tail 9 w
    dsimp only [u0_hi, s1, u1, s2, g2, s3, sgnM2, scExtra] at h1 h2 h3 h4 h5 ⊢; omega
  have hu0_l : u0_hi.length = 66 := by simp [u0_hi]; omega
  have hu1_l : u1.length = 67 := by simp [u1, s1]; omega
  have hg2_l : g2.length = 67 := by simp [g2, s2, s1]; omega
  have hse_l : scExtra.length = 9 := by simp [scExtra, s3, s2, s1]; omega
  have hc_u0 : CtxOK U (y0r ++ y2 ++ u0_hi) := CtxOK.of_count_le hctx (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  have hc_u1 : CtxOK U (y1 ++ y3 ++ u1) := CtxOK.of_count_le hctx (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  have hc_g2 : CtxOK U (u0_hi ++ u1 ++ g2) := CtxOK.of_count_le hctx (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  have hc_r3 : CtxOK U (g2 ++ r3.drop 3 ++ r4) := CtxOK.of_count_le hctx (fun w => by
    have := hcnt w; have := W4_Toom4_Square.count_drop_le r3 3 w; simp only [List.count_append]; omega)
  have hc_oad : CtxOK U (u0_hi ++ u1 ++ g2 ++ [sgnM2]) := CtxOK.of_count_le hctx (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  have hc_r4w : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ r4 ++ scExtra ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]) :=
    CtxOK.of_count_le hctx (fun w => by
      have h := hcnt w
      have hsgn : ([sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire).count w =
          ([sgnM2] : List Wire).count w + ([r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire).count w := by
        rw [← List.count_append]; rfl
      simp only [List.count_append]; omega)
  have h_u0 := addShiftedOop_stat y0r y2 1 u0_hi hc_u0
  have h_u1 := addShiftedOop_stat y1 y3 2 u1 hc_u1
  have h_om := oddAbsDiffHalfMake_stat u0_hi u1 g2 sgnM2 hc_oad
  have h_r4 := r4SqWrapClearR34_stat y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1
    hc_r4w hy0r hy1 hy2 hy3 hu0_l hu1_l hg2_l hr3 hr4 hse_l
  have h_oc := oddAbsDiffHalfClear_stat u0_hi u1 g2 sgnM2 hc_oad
  have h_g2 := addOutOfPlace_stat u0_hi u1 g2 hc_g2
  have h_r3 := negR3BodyClear_stat g2 (r3.drop 3) r4 hc_r3 hg2_l (by simp [hr3]) (by omega)
  have h_ug2 := uncomputeAddOop0T_stat u0_hi u1 g2 hc_g2
  have h_uu1 := uncomputeAddShiftedOop0T_stat y1 y3 2 u1 hc_u1
  have h_uu0 := uncomputeAddShiftedOop0T_stat y0r y2 1 u0_hi hc_u0
  simp only [hy0r, hy1, hy2, hy3, hu0_l, hu1_l, hg2_l] at h_u0 h_u1 h_om h_oc h_g2 h_ug2 h_uu1 h_uu0
  exact (((((((((h_u0.append h_u1).append h_om).append h_r4).append h_oc).append
    h_g2).append h_r3).append h_ug2).append h_uu1).append h_uu0)

/-- Negated `(R3, R4)` leaf values matching `negR3BodyMake` & `negR4BodyMake`. -/
def NegR3Val (y0r y1 y2 y3 : Nat) (r3 : List Wire) (b : BasisState) : Prop :=
  b (r3.headD 0) = false ∧ b ((r3.drop 1).headD 0) = false ∧ b ((r3.drop 2).headD 0) = false ∧
  regValue (r3.drop 3) b = (2 ^ 133 - (iv_r3 y0r y1 y2 y3) / 8) % 2 ^ 133

def NegR4Val (y0r y1 y2 y3 : Nat) (r4 : List Wire) (b : BasisState) : Prop :=
  b (r4.headD 0) = false ∧ b ((r4.drop 2).headD 0) = false ∧
  (regValue (r4.drop 3) b : Int) - (OptSquareCore.b2n (b ((r4.drop 1).headD 0)) : Int) * (2 ^ 132 : Int) =
    -(((iv_r4 y0r y1 y2 y3) / 8 : Nat) : Int)

def LeafValuesR34 (y0r y1 y2 y3 : Nat) (L : LeafRegs) (b : BasisState) : Prop :=
  regValue L.r0Hi b = (y0r * y0r + y0r) / 2 ∧
  regValue L.r1 b = iv_r1 y0r y1 y2 y3 ∧
  regValue L.r2 b = iv_r2 y0r y1 y2 y3 ∧
  NegR3Val y0r y1 y2 y3 L.r3 b ∧
  NegR4Val y0r y1 y2 y3 L.r4 b ∧
  regValue L.r5 b = iv_r5 y0r y1 y2 y3 ∧
  regValue L.r6Hi b = y3 * y3 / 4

private theorem makeR34R34_spec (y0r y1 y2 y3 r3 r4 sc34 : List Wire)
    (r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire)
    (hnd : (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34 ++ [r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]).Nodup)
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hsc : 210 ≤ sc34.length)
    (s0 : State) (m : List Bool)
    (hr3_0 : AllZero r3 s0.basis) (hr4_0 : AllZero r4 s0.basis) (hsc_0 : AllZero sc34 s0.basis)
    (hr5_0 : s0.basis r5_0 = s0.basis (y3.headD 0)) (hr5_1 : s0.basis r5_1 = false)
    (hr1_0 : s0.basis r1_0 = !(s0.basis (y1.headD 0) ^^ s0.basis (y2.headD 0) ^^ s0.basis (y3.headD 0))) (hr1_1 : s0.basis r1_1 = false)
    (hr2_0 : s0.basis r2_0 = !(s0.basis (y1.headD 0) ^^ s0.basis (y2.headD 0) ^^ s0.basis (y3.headD 0))) (hr2_1 : s0.basis r2_1 = false) :
    let out := run (makeR34R34 y0r y1 y2 y3 r3 r4 sc34 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1) m s0
    out.phase = s0.phase ∧
    NegR3Val (regValue y0r s0.basis) (regValue y1 s0.basis) (regValue y2 s0.basis) (regValue y3 s0.basis) r3 out.basis ∧
    NegR4Val (regValue y0r s0.basis) (regValue y1 s0.basis) (regValue y2 s0.basis) (regValue y3 s0.basis) r4 out.basis ∧
    AllZero sc34 out.basis ∧
    ∀ q, q ∉ r3 ++ r4 ++ sc34 → out.basis q = s0.basis q := by
  unfold makeR34R34; dsimp only
  set u0_hi := sc34.take 66; set l1 := sc34.drop 66; set u1 := l1.take 67
  set l2 := l1.drop 67; set g2 := l2.take 67; set l3 := l2.drop 67
  set sgnM2 := l3.headD 0; set scExtra := l3.tail.take 9; set rem34 := l3.tail.drop 9
  set y0rV := regValue y0r s0.basis; set y1V := regValue y1 s0.basis
  set y2V := regValue y2 s0.basis; set y3V := regValue y3 s0.basis
  have hcnt : ∀ w, u0_hi.count w + u1.count w + g2.count w +
      ([sgnM2] : List Wire).count w + scExtra.count w + rem34.count w = sc34.count w := by
    intro w
    have h1 := l_count_take_drop sc34 66 w; have h2 := l_count_take_drop l1 67 w
    have h3 := l_count_take_drop l2 67 w
    have hl3 : 10 ≤ l3.length := by simp [l3, l2, l1]; omega
    have h4 := l_count_headD_tail l3 (by omega) w
    have h5 := l_count_take_drop l3.tail 9 w
    dsimp only [u0_hi, l1, u1, l2, g2, l3, sgnM2, scExtra, rem34] at h1 h2 h3 h4 h5 ⊢; omega
  have hu0_l : u0_hi.length = 66 := by simp [u0_hi]; omega
  have hu1_l : u1.length = 67 := by simp [u1, l1]; omega
  have hg2_l : g2.length = 67 := by simp [g2, l2, l1]; omega
  have hse_l : scExtra.length = 9 := by simp [scExtra, l3, l2, l1]; omega
  have hy0r_lt : y0rV < 2 ^ 63 := by simpa [hy0r] using regValue_lt y0r s0.basis
  have hy1_lt : y1V < 2 ^ 64 := by simpa [hy1] using regValue_lt y1 s0.basis
  have hy2_lt : y2V < 2 ^ 64 := by simpa [hy2] using regValue_lt y2 s0.basis
  have hy3_lt : y3V < 2 ^ 64 := by simpa [hy3] using regValue_lt y3 s0.basis
  obtain ⟨m_pre8, m10, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨m_pre7, m9, hr⟩ := run_append2 _ _ m_pre8 s0; rw [hr]; clear hr
  obtain ⟨m_pre6, m8, hr⟩ := run_append2 _ _ m_pre7 s0; rw [hr]; clear hr
  obtain ⟨m_pre5, m7, hr⟩ := run_append2 _ _ m_pre6 s0; rw [hr]; clear hr
  obtain ⟨m_pre4, m6, hr⟩ := run_append2 _ _ m_pre5 s0; rw [hr]; clear hr
  obtain ⟨m_pre3, m5, hr⟩ := run_append2 _ _ m_pre4 s0; rw [hr]; clear hr
  obtain ⟨m_pre2, m4, hr⟩ := run_append2 _ _ m_pre3 s0; rw [hr]; clear hr
  obtain ⟨m_pre1, m3, hr⟩ := run_append2 _ _ m_pre2 s0; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := run_append2 _ _ m_pre1 s0; rw [hr]; clear hr
  let allW := y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34 ++ [r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]
  have hnd_u0 : (y0r ++ y2 ++ u0_hi).Nodup := nodup_of_count_le_local hnd (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  obtain ⟨hp1, h1_u0, h1_fr⟩ := addShiftedOop_spec y0r y2 1 u0_hi hnd_u0 (by omega) (by omega) (by omega) s0 m1
    (fun q hq => hsc_0 q (l_count_mem_of_le (fun w => by have := hcnt w; omega) hq))
  set st1 := run (addShiftedOop y0r y2 1 u0_hi) m1 s0
  have hst1_u0 : regValue u0_hi st1.basis = y0rV + 2 * y2V := by rw [h1_u0, hu0_l, Nat.mod_eq_of_lt (by omega)]; dsimp only [y0rV, y2V]; omega
  have h1_disj : ∀ (sub : List Wire), (∀ w, u0_hi.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st1.basis q = s0.basis q :=
    fun sub hle q hq => h1_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  have hnd_u1 : (y1 ++ y3 ++ u1).Nodup := nodup_of_count_le_local hnd (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  obtain ⟨hp2, h2_u1, h2_fr⟩ := addShiftedOop_spec y1 y3 2 u1 hnd_u1 (by omega) (by omega) (by omega) st1 m2
    (fun q hq => (h1_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (hsc_0 q (l_count_mem_of_le (fun w => by have := hcnt w; omega) hq)))
  set st2 := run (addShiftedOop y1 y3 2 u1) m2 st1
  have hst2_u1 : regValue u1 st2.basis = y1V + 4 * y3V := by
    rw [h2_u1, regValue_congr y1 _ _ (h1_disj y1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
        regValue_congr y3 _ _ (h1_disj y3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
        hu1_l, Nat.mod_eq_of_lt (by omega)]; dsimp only [y1V, y3V]; omega
  have h2_disj : ∀ (sub : List Wire), (∀ w, u1.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st2.basis q = st1.basis q :=
    fun sub hle q hq => h2_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  have hst2_u0 : regValue u0_hi st2.basis = y0rV + 2 * y2V :=
    (regValue_congr u0_hi _ _ (h2_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega))).trans hst1_u0
  have hnd_g2 : (u0_hi ++ u1 ++ g2).Nodup := nodup_of_count_le_local hnd (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  obtain ⟨hp3, h3_g2, h3_fr⟩ := addOutOfPlace_spec u0_hi u1 g2 hnd_g2 (by omega) (by omega) st2 m3
    (fun q hq => ((h2_disj g2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (h1_disj g2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
      (hsc_0 q (l_count_mem_of_le (fun w => by have := hcnt w; omega) hq)))
  set st3 := run (addOutOfPlace u0_hi u1 g2) m3 st2
  have hst3_g2 : regValue g2 st3.basis = y0rV + 2 * y2V + (y1V + 4 * y3V) := by rw [h3_g2, hst2_u0, hst2_u1, hg2_l, Nat.mod_eq_of_lt (by omega)]
  have h3_disj : ∀ (sub : List Wire), (∀ w, g2.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st3.basis q = st2.basis q :=
    fun sub hle q hq => h3_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  have hnd_r3 : (g2 ++ r3.drop 3 ++ r4).Nodup := nodup_of_count_le_local hnd (fun w => by
    have := hcnt w; have := W4_Toom4_Square.count_drop_le r3 3 w; simp only [List.count_append]; omega)
  have hr3_pres : ∀ q ∈ r3, st3.basis q = s0.basis q := fun q hq =>
    ((h3_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
     (h2_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
     (h1_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)
  have hr4_pres : ∀ q ∈ r4, st3.basis q = s0.basis q := fun q hq =>
    ((h3_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
     (h2_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
     (h1_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)
  obtain ⟨hp4, h4_r3, h4_fr⟩ := negR3BodyMake_spec g2 (r3.drop 3) r4 hnd_r3 hg2_l (by simp [hr3]) (by omega) st3 m4
    (fun q hq => (hr3_pres q (List.mem_of_mem_drop hq)).trans (hr3_0 q (List.mem_of_mem_drop hq)))
    (fun q hq => (hr4_pres q hq).trans (hr4_0 q hq))
  set st4 := run (negR3BodyMake g2 (r3.drop 3) r4) m4 st3
  have h4_disj : ∀ (sub : List Wire), (∀ w, r3.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st4.basis q = st3.basis q :=
    fun sub hle q hq => h4_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have h1 := hle w; have h2 := W4_Toom4_Square.count_drop_le r3 3 w; simp only [allW, List.count_append] at h1 h2 ⊢; omega) hq)
  have hst4_g2 : regValue g2 st4.basis = (regValue u0_hi st4.basis + regValue u1 st4.basis) % 2 ^ g2.length := by
    rw [regValue_congr g2 _ _ (h4_disj g2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
        regValue_congr u0_hi _ _ (fun q hq => (h4_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
          (h3_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)),
        regValue_congr u1 _ _ (fun q hq => (h4_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
          (h3_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq))]
    exact h3_g2
  obtain ⟨hp5, h5_g20, h5_fr⟩ := uncomputeAddOop0T_spec u0_hi u1 g2 hnd_g2 (by omega) (by omega) st4 m5 hst4_g2
  set st5 := run (uncomputeAddOop0T u0_hi u1 g2) m5 st4
  have h5_disj : ∀ (sub : List Wire), (∀ w, g2.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st5.basis q = st4.basis q :=
    fun sub hle q hq => h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  have hnd_oad : (u0_hi ++ u1 ++ g2 ++ [sgnM2]).Nodup := nodup_of_count_le_local hnd (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  have hst5_sgn0 : st5.basis sgnM2 = false :=
    (((((h5_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp)).trans
      (h4_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp))).trans
      (h3_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp))).trans
      (h2_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp))).trans
      (h1_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp))).trans
      (hsc_0 sgnM2 (l_count_mem_of_le (fun w => by have := hcnt w; omega) (by simp : sgnM2 ∈ [sgnM2])))
  obtain ⟨hp6, h6_sgn, h6_g2, h6_fr⟩ := oddAbsDiffHalfMake_spec u0_hi u1 g2 sgnM2 hnd_oad (by omega) (by omega) st5 m6 h5_g20 hst5_sgn0
  set st6 := run (oddAbsDiffHalfMake u0_hi u1 g2 sgnM2) m6 st5
  have hst5_u0 : regValue u0_hi st5.basis = y0rV + 2 * y2V :=
    (regValue_congr u0_hi _ _ (fun q hq => ((h5_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (h4_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
      (h3_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq))).trans hst2_u0
  have hst5_u1 : regValue u1 st5.basis = y1V + 4 * y3V :=
    (regValue_congr u1 _ _ (fun q hq => ((h5_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (h4_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
      (h3_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq))).trans hst2_u1
  have h6_disj : ∀ (sub : List Wire), (∀ w, (g2.count w + ([sgnM2] : List Wire).count w) + sub.count w ≤ allW.count w) →
      ∀ q ∈ sub, st6.basis q = st5.basis q := fun sub hle q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; simp only [List.count_append] at this ⊢; omega) hq)
  have hst6_pres : ∀ (sub : List Wire), (∀ w, (u0_hi.count w + u1.count w + g2.count w + ([sgnM2] : List Wire).count w + r3.count w) + sub.count w ≤ allW.count w) →
      ∀ q ∈ sub, st6.basis q = s0.basis q := fun sub hle q hq =>
    (((((h6_disj sub (fun w => by have := hle w; omega) q hq).trans (h5_disj sub (fun w => by have := hle w; omega) q hq)).trans
      (h4_disj sub (fun w => by have := hle w; omega) q hq)).trans (h3_disj sub (fun w => by have := hle w; omega) q hq)).trans
      (h2_disj sub (fun w => by have := hle w; omega) q hq)).trans (h1_disj sub (fun w => by have := hle w; omega) q hq)
  have hst6_g2_val : regValue g2 st6.basis =
      if y0rV + 2 * y2V < y1V + 4 * y3V then (y1V + 4 * y3V) - (y0rV + 2 * y2V) - 1 else (y0rV + 2 * y2V) - (y1V + 4 * y3V) := by
    rw [h6_g2, hst5_u0, hst5_u1]
  have hQlt : (regValue g2 st6.basis * regValue g2 st6.basis + regValue g2 st6.basis) / 2 < 2 ^ 132 := by
    have hlt_base : 2 * regValue g2 st6.basis + 1 < 10 * 2 ^ 64 := by rw [hst6_g2_val]; split_ifs <;> omega
    have hlt_sq : (2 * regValue g2 st6.basis + 1) ^ 2 < 2 ^ 135 := by
      calc (2 * regValue g2 st6.basis + 1) ^ 2 < (10 * 2 ^ 64) ^ 2 := Nat.pow_lt_pow_left hlt_base (by decide)
        _ = 100 * 2 ^ 128 := by ring
        _ < 128 * 2 ^ 128 := by omega
        _ = 2 ^ 135 := by norm_num
    obtain ⟨q, hq⟩ := oddLeaf_even_sq_add (regValue g2 st6.basis)
    have hdiv : (regValue g2 st6.basis * regValue g2 st6.basis + regValue g2 st6.basis) / 2 = q := by
      have : regValue g2 st6.basis * regValue g2 st6.basis + regValue g2 st6.basis = regValue g2 st6.basis ^ 2 + regValue g2 st6.basis := by ring
      rw [this, hq, Nat.mul_div_cancel_left _ (by omega)]
    rw [hdiv]; nlinarith
  have hr3_nd : r3.Nodup := nodup_of_count_le_local hnd (fun w => by simp only [List.count_append]; omega)
  have hr3_sp : r3 = r3.headD 0 :: (r3.drop 1).headD 0 :: (r3.drop 2).headD 0 :: r3.drop 3 := by
    rcases r3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hr3)
    rfl
  have hr3_nd3 : (r3.headD 0 :: (r3.drop 1).headD 0 :: (r3.drop 2).headD 0 :: r3.drop 3).Nodup := hr3_sp ▸ hr3_nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hr3_nd3
  have hr3_65 : ∀ q ∈ r3, st6.basis q = st4.basis q := fun q hq =>
    (h6_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
    (h5_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)
  have hst6_r30 : st6.basis (r3.headD 0) = false := by
    rw [hr3_65 _ (headD_mem_of_pos r3 (by omega)), h4_fr _ hr3_nd3.1.2.2, hr3_pres _ (headD_mem_of_pos r3 (by omega)), hr3_0 _ (headD_mem_of_pos r3 (by omega))]
  have hst6_r31 : st6.basis ((r3.drop 1).headD 0) = false := by
    rw [hr3_65 _ (headD_drop_mem r3 1 (by omega)), h4_fr _ hr3_nd3.2.1.2, hr3_pres _ (headD_drop_mem r3 1 (by omega)), hr3_0 _ (headD_drop_mem r3 1 (by omega))]
  have hst6_r32 : st6.basis ((r3.drop 2).headD 0) = false := by
    rw [hr3_65 _ (headD_drop_mem r3 2 (by omega)), h4_fr _ hr3_nd3.2.2.1, hr3_pres _ (headD_drop_mem r3 2 (by omega)), hr3_0 _ (headD_drop_mem r3 2 (by omega))]
  have hst6_r3d3 : regValue (r3.drop 3) st6.basis = (2 ^ 133 - (regValue g2 st3.basis * regValue g2 st3.basis + regValue g2 st3.basis) / 2) % 2 ^ 133 := by
    rw [regValue_congr (r3.drop 3) _ st4.basis (fun q hq => hr3_65 q (List.mem_of_mem_drop hq)), h4_r3]
  have hst6_y00 : st6.basis (y0r.headD 0) = s0.basis (y0r.headD 0) :=
    hst6_pres y0r (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) _ (headD_mem_of_pos y0r (by omega))
  have hst6_y10 : st6.basis (y1.headD 0) = s0.basis (y1.headD 0) :=
    hst6_pres y1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) _ (headD_mem_of_pos y1 (by omega))
  have hst6_y20 : st6.basis (y2.headD 0) = s0.basis (y2.headD 0) :=
    hst6_pres y2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) _ (headD_mem_of_pos y2 (by omega))
  have hst6_y30 : st6.basis (y3.headD 0) = s0.basis (y3.headD 0) :=
    hst6_pres y3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) _ (headD_mem_of_pos y3 (by omega))
  have hst6_r33 : st6.basis ((r3.drop 3).headD 0) =
      (st6.basis ((g2.drop 1).headD 0) ^^ st6.basis (g2.headD 0) ^^ st6.basis (y1.headD 0)) := by
    have hb_g21 := l_regValue_bit_at g2 st6.basis 1 (by omega)
    have hb_g20 := l_regValue_bit_at g2 st6.basis 0 (by omega)
    have hb_y10 := l_regValue_bit_at y1 s0.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one, Nat.pow_one] at hb_g21 hb_g20 hb_y10
    rw [l_regValue_neg_r3_bit0 r3 st6.basis (regValue g2 st3.basis) hr3
        (by have hlt := regValue_lt g2 st3.basis; rw [hg2_l] at hlt
            have h67 : 2 ^ 67 = 147573952589676412928 := by norm_num
            have h133 : 2 ^ 133 = 10889035741470030830827987437816582766592 := by norm_num
            have hle : regValue g2 st3.basis * regValue g2 st3.basis + regValue g2 st3.basis < 2 ^ 134 := by nlinarith
            omega) hst6_r3d3,
        hb_g21, hb_g20, hst6_y10, hb_y10, hst3_g2, hst6_g2_val,
        show regValue y1 s0.basis % 2 = (y1V + 4 * y3V) % 2 by dsimp only [y1V]; omega]
    exact ECDSAAdd.Entrant.OptSquare.odd_sq_sum_bit3 (y0rV + 2 * y2V) (y1V + 4 * y3V)
  have hst6_sgn : st6.basis sgnM2 = (st6.basis (g2.headD 0) ^^ st6.basis (y0r.headD 0) ^^ st6.basis (y1.headD 0)) := by
    have hb_g20 := l_regValue_bit_at g2 st6.basis 0 (by omega)
    have hb_y00 := l_regValue_bit_at y0r s0.basis 0 (by omega)
    have hb_y10 := l_regValue_bit_at y1 s0.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at hb_g20 hb_y00 hb_y10
    rw [h6_sgn, hst5_u0, hst5_u1, hb_g20, hst6_g2_val, hst6_y00, hst6_y10, hb_y00, hb_y10,
        show regValue y0r s0.basis % 2 = (y0rV + 2 * y2V) % 2 by dsimp only [y0rV]; omega,
        show regValue y1 s0.basis % 2 = (y1V + 4 * y3V) % 2 by dsimp only [y1V]; omega]
    exact ECDSAAdd.Entrant.OptSquare.odd_abs_diff_sgn_bit0 (y0rV + 2 * y2V) (y1V + 4 * y3V)
  have hst6_6 : ∀ q ∈ ([r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire), st6.basis q = s0.basis q :=
    hst6_pres [r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)
  have hnd_r4w : (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ r4 ++ scExtra ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have h := hcnt w
      have hsgn : ([sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire).count w =
          ([sgnM2] : List Wire).count w + ([r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire).count w := by
        rw [← List.count_append]; rfl
      simp only [List.count_append]; omega)
  obtain ⟨hp7, h7_r4b0, h7_r4b2, h7_r4v, h7_fr⟩ := r4SqWrapMakeR34_spec y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1
    hnd_r4w hy0r hy1 hy2 hy3 hu0_l hu1_l hg2_l hr3 hr4 hse_l st6 m7 hQlt
    (fun q hq => (hst6_pres r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans (hr4_0 q hq))
    (fun q hq => (hst6_pres scExtra (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (hsc_0 q (l_count_mem_of_le (fun w => by have := hcnt w; omega) hq)))
    (by rw [regValue_congr u0_hi _ st5.basis (h6_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            regValue_congr y0r _ s0.basis (hst6_pres y0r (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            regValue_congr y2 _ s0.basis (hst6_pres y2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)), hst5_u0])
    (by rw [regValue_congr u1 _ st5.basis (h6_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            regValue_congr y1 _ s0.basis (hst6_pres y1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            regValue_congr y3 _ s0.basis (hst6_pres y3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)), hst5_u1])
    hst6_r30 hst6_r31 hst6_r32 hst6_r33 hst6_sgn
    (by rw [hst6_6 r5_0 (by simp), hst6_y30, hr5_0]) (by rw [hst6_6 r5_1 (by simp), hr5_1])
    (by rw [hst6_6 r1_0 (by simp), hst6_y10, hst6_y20, hst6_y30, hr1_0]) (by rw [hst6_6 r1_1 (by simp), hr1_1])
    (by rw [hst6_6 r2_0 (by simp), hst6_y10, hst6_y20, hst6_y30, hr2_0]) (by rw [hst6_6 r2_1 (by simp), hr2_1])
  set st7 := run (r4SqWrapMakeR34 y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1) m7 st6
  have h7_disj : ∀ (sub : List Wire), (∀ w, r4.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st7.basis q = st6.basis q :=
    fun sub hle q hq => h7_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  have hst7_u0 : regValue u0_hi st7.basis = y0rV + 2 * y2V :=
    (regValue_congr u0_hi _ st5.basis (fun q hq => (h7_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (h6_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq))).trans hst5_u0
  have hst7_u1 : regValue u1 st7.basis = y1V + 4 * y3V :=
    (regValue_congr u1 _ st5.basis (fun q hq => (h7_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (h6_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq))).trans hst5_u1
  obtain ⟨hp8, h8_g20, h8_sgn0, h8_fr⟩ := oddAbsDiffHalfClear_spec u0_hi u1 g2 sgnM2 hnd_oad (by omega) (by omega) st7 m8
    (by rw [h7_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp),
            h6_sgn, hst5_u0, hst5_u1, hst7_u0, hst7_u1])
    (by rw [regValue_congr g2 _ st6.basis (h7_disj g2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            hst6_g2_val, hst7_u0, hst7_u1])
  set st8 := run (oddAbsDiffHalfClear u0_hi u1 g2 sgnM2) m8 st7
  have h8_disj : ∀ (sub : List Wire), (∀ w, (g2.count w + ([sgnM2] : List Wire).count w) + sub.count w ≤ allW.count w) →
      ∀ q ∈ sub, st8.basis q = st7.basis q := fun sub hle q hq =>
    h8_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; simp only [List.count_append] at this ⊢; omega) hq)
  obtain ⟨hp9, h9_u10, h9_fr⟩ := uncomputeAddShiftedOop0T_spec y1 y3 2 u1 hnd_u1 (by omega) (by omega) (by omega) st8 m9
    (by rw [regValue_congr u1 _ st7.basis (h8_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)), hst7_u1,
            regValue_congr y1 _ s0.basis (fun q hq => ((h8_disj y1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
              (h7_disj y1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
              (hst6_pres y1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)),
            regValue_congr y3 _ s0.basis (fun q hq => ((h8_disj y3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
              (h7_disj y3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
              (hst6_pres y3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)),
            hu1_l, Nat.mod_eq_of_lt (by omega)]; dsimp only [y1V, y3V]; omega)
  set st9 := run (uncomputeAddShiftedOop0T y1 y3 2 u1) m9 st8
  have h9_disj : ∀ (sub : List Wire), (∀ w, u1.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st9.basis q = st8.basis q :=
    fun sub hle q hq => h9_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  obtain ⟨hp10, h10_u00, h10_fr⟩ := uncomputeAddShiftedOop0T_spec y0r y2 1 u0_hi hnd_u0 (by omega) (by omega) (by omega) st9 m10
    (by rw [regValue_congr u0_hi _ st7.basis (fun q hq => (h9_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
              (h8_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)), hst7_u0,
            regValue_congr y0r _ s0.basis (fun q hq => (((h9_disj y0r (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
              (h8_disj y0r (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
              (h7_disj y0r (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
              (hst6_pres y0r (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)),
            regValue_congr y2 _ s0.basis (fun q hq => (((h9_disj y2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
              (h8_disj y2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
              (h7_disj y2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
              (hst6_pres y2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)),
            hu0_l, Nat.mod_eq_of_lt (by omega)]; dsimp only [y0rV, y2V]; omega)
  set st10 := run (uncomputeAddShiftedOop0T y0r y2 1 u0_hi) m10 st9
  have h10_disj : ∀ (sub : List Wire), (∀ w, u0_hi.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st10.basis q = st9.basis q :=
    fun sub hle q hq => h10_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  have hr3_eq : ∀ q ∈ r3, st10.basis q = st6.basis q := fun q hq =>
    ((h10_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
     (h9_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
     ((h8_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (h7_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq))
  have hr4_eq : ∀ q ∈ r4, st10.basis q = st7.basis q := fun q hq =>
    ((h10_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
     (h9_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
     (h8_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)
  refine ⟨by rw [hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1], ?_, ?_, ?_, ?_⟩
  · refine ⟨by rw [hr3_eq _ (headD_mem_of_pos r3 (by omega)), hst6_r30],
            by rw [hr3_eq _ (headD_drop_mem r3 1 (by omega)), hst6_r31],
            by rw [hr3_eq _ (headD_drop_mem r3 2 (by omega)), hst6_r32], ?_⟩
    rw [regValue_congr (r3.drop 3) _ st6.basis (fun q hq => hr3_eq q (List.mem_of_mem_drop hq)), hst6_r3d3, hst3_g2]
    congr 2; unfold iv_r3 iv_y0
    obtain ⟨q, hq⟩ := oddLeaf_even_sq_add (y0rV + 2 * y2V + (y1V + 4 * y3V))
    have hlin : 2 * y0rV + 1 + 2 * y1V + 4 * y2V + 8 * y3V = 2 * (y0rV + 2 * y2V + (y1V + 4 * y3V)) + 1 := by omega
    rw [hlin]
    have hs1 : (y0rV + 2 * y2V + (y1V + 4 * y3V)) * (y0rV + 2 * y2V + (y1V + 4 * y3V)) + (y0rV + 2 * y2V + (y1V + 4 * y3V)) =
        (y0rV + 2 * y2V + (y1V + 4 * y3V)) ^ 2 + (y0rV + 2 * y2V + (y1V + 4 * y3V)) := by ring
    rw [hs1, hq, Nat.mul_div_cancel_left _ (by omega)]
    have hs2 : (2 * (y0rV + 2 * y2V + (y1V + 4 * y3V)) + 1) ^ 2 = 1 + 8 * q := by nlinarith
    rw [← pow_two, hs2]; omega
  · refine ⟨by rw [hr4_eq _ (headD_mem_of_pos r4 (by omega)), h7_r4b0],
            by rw [hr4_eq _ (headD_drop_mem r4 2 (by omega)), h7_r4b2], ?_⟩
    rw [regValue_congr (r4.drop 3) _ st7.basis (fun q hq => hr4_eq q (List.mem_of_mem_drop hq)),
        hr4_eq _ (headD_drop_mem r4 1 (by omega)), h7_r4v, hst6_g2_val]
    congr 2
    have hid := ECDSAAdd.Entrant.OptSquare.odd_abs_diff_sq_identity (y0rV + 2 * y2V) (y1V + 4 * y3V)
    have ha : 2 * (y0rV + 2 * y2V) + 1 = 2 * y0rV + 1 + 4 * y2V := by omega
    rw [ha] at hid
    set g := if y0rV + 2 * y2V < y1V + 4 * y3V then y1V + 4 * y3V - (y0rV + 2 * y2V) - 1 else y0rV + 2 * y2V - (y1V + 4 * y3V)
    obtain ⟨q, hq⟩ := oddLeaf_even_sq_add g
    have hs1 : g * g + g = g ^ 2 + g := by ring
    rw [hs1, hq, Nat.mul_div_cancel_left _ (by omega)]
    unfold iv_r4 iv_y0; rw [← hid]
    have hs2 : (2 * g + 1) ^ 2 = 1 + 8 * q := by
      calc (2 * g + 1) ^ 2 = 4 * (g ^ 2 + g) + 1 := by ring
        _ = 4 * (2 * q) + 1 := by rw [hq]
        _ = 1 + 8 * q := by ring
    rw [hs2]; omega
  · intro q hq
    have hqm : q ∈ u0_hi ++ u1 ++ g2 ++ [sgnM2] ++ scExtra ++ rem34 :=
      l_count_mem_of_le (fun w => by have := hcnt w; simp only [List.count_append]; omega) hq
    simp only [List.mem_append, List.mem_singleton] at hqm
    rcases hqm with ((((hu0m | hu1m) | hg2m) | rfl) | hsem) | hremm
    · exact h10_u00 q hu0m
    · rw [h10_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hu1m, h9_u10 q hu1m]
    · rw [h10_disj g2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hg2m,
          h9_disj g2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hg2m, h8_g20 q hg2m]
    · rw [h10_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp),
          h9_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp), h8_sgn0]
    · rw [h10_disj scExtra (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hsem,
          h9_disj scExtra (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hsem,
          h8_disj scExtra (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hsem,
          h7_disj scExtra (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hsem,
          hst6_pres scExtra (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hsem, hsc_0 q hq]
    · rw [h10_disj rem34 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hremm,
          h9_disj rem34 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hremm,
          h8_disj rem34 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hremm,
          h7_disj rem34 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hremm,
          hst6_pres rem34 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hremm, hsc_0 q hq]
  · intro q hq
    simp only [List.mem_append, not_or] at hq
    have hq_sc : ∀ sub : List Wire, (∀ w, sub.count w ≤ sc34.count w) → q ∉ sub := fun sub hle hm =>
      hq.2 (l_count_mem_of_le hle hm)
    rw [h10_fr q (hq_sc u0_hi (fun w => by have := hcnt w; omega)),
        h9_fr q (hq_sc u1 (fun w => by have := hcnt w; omega)),
        h8_fr q (hq_sc (g2 ++ [sgnM2]) (fun w => by have := hcnt w; simp only [List.count_append]; omega)),
        h7_fr q hq.1.2,
        h6_fr q (hq_sc (g2 ++ [sgnM2]) (fun w => by have := hcnt w; simp only [List.count_append]; omega)),
        h5_fr q (hq_sc g2 (fun w => by have := hcnt w; omega)),
        h4_fr q (fun hm => hq.1.1 (List.mem_of_mem_drop hm)),
        h3_fr q (hq_sc g2 (fun w => by have := hcnt w; omega)),
        h2_fr q (hq_sc u1 (fun w => by have := hcnt w; omega)),
        h1_fr q (hq_sc u0_hi (fun w => by have := hcnt w; omega))]

private theorem clearR43R34_spec (y0r y1 y2 y3 r3 r4 sc34 : List Wire)
    (r5_0 r5_1 r1_0 r1_1 r2_0 r2_1 : Wire)
    (hnd : (y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34 ++ [r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]).Nodup)
    (hy0r : y0r.length = 63) (hy1 : y1.length = 64) (hy2 : y2.length = 64) (hy3 : y3.length = 64)
    (hr3 : r3.length = 136) (hr4 : r4.length = 135) (hsc : 210 ≤ sc34.length)
    (s0 : State) (m : List Bool)
    (hr3_v : NegR3Val (regValue y0r s0.basis) (regValue y1 s0.basis) (regValue y2 s0.basis) (regValue y3 s0.basis) r3 s0.basis)
    (hr4_v : NegR4Val (regValue y0r s0.basis) (regValue y1 s0.basis) (regValue y2 s0.basis) (regValue y3 s0.basis) r4 s0.basis)
    (hsc_0 : AllZero sc34 s0.basis)
    (hr5_0 : s0.basis r5_0 = s0.basis (y3.headD 0)) (hr5_1 : s0.basis r5_1 = false)
    (hr1_0 : s0.basis r1_0 = !(s0.basis (y1.headD 0) ^^ s0.basis (y2.headD 0) ^^ s0.basis (y3.headD 0))) (hr1_1 : s0.basis r1_1 = false)
    (hr2_0 : s0.basis r2_0 = !(s0.basis (y1.headD 0) ^^ s0.basis (y2.headD 0) ^^ s0.basis (y3.headD 0))) (hr2_1 : s0.basis r2_1 = false) :
    let out := run (clearR43R34 y0r y1 y2 y3 r3 r4 sc34 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1) m s0
    out.phase = s0.phase ∧ AllZero r3 out.basis ∧ AllZero r4 out.basis ∧ AllZero sc34 out.basis ∧
    ∀ q, q ∉ r3 ++ r4 ++ sc34 → out.basis q = s0.basis q := by
  unfold clearR43R34; dsimp only
  set u0_hi := sc34.take 66; set l1 := sc34.drop 66; set u1 := l1.take 67
  set l2 := l1.drop 67; set g2 := l2.take 67; set l3 := l2.drop 67
  set sgnM2 := l3.headD 0; set scExtra := l3.tail.take 9; set rem34 := l3.tail.drop 9
  set y0rV := regValue y0r s0.basis; set y1V := regValue y1 s0.basis
  set y2V := regValue y2 s0.basis; set y3V := regValue y3 s0.basis
  have hcnt : ∀ w, u0_hi.count w + u1.count w + g2.count w +
      ([sgnM2] : List Wire).count w + scExtra.count w + rem34.count w = sc34.count w := by
    intro w
    have h1 := l_count_take_drop sc34 66 w; have h2 := l_count_take_drop l1 67 w
    have h3 := l_count_take_drop l2 67 w
    have hl3 : 10 ≤ l3.length := by simp [l3, l2, l1]; omega
    have h4 := l_count_headD_tail l3 (by omega) w
    have h5 := l_count_take_drop l3.tail 9 w
    dsimp only [u0_hi, l1, u1, l2, g2, l3, sgnM2, scExtra, rem34] at h1 h2 h3 h4 h5 ⊢; omega
  have hu0_l : u0_hi.length = 66 := by simp [u0_hi]; omega
  have hu1_l : u1.length = 67 := by simp [u1, l1]; omega
  have hg2_l : g2.length = 67 := by simp [g2, l2, l1]; omega
  have hse_l : scExtra.length = 9 := by simp [scExtra, l3, l2, l1]; omega
  have hy0r_lt : y0rV < 2 ^ 63 := by simpa [hy0r] using regValue_lt y0r s0.basis
  have hy1_lt : y1V < 2 ^ 64 := by simpa [hy1] using regValue_lt y1 s0.basis
  have hy2_lt : y2V < 2 ^ 64 := by simpa [hy2] using regValue_lt y2 s0.basis
  have hy3_lt : y3V < 2 ^ 64 := by simpa [hy3] using regValue_lt y3 s0.basis
  obtain ⟨m_pre8, m10, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨m_pre7, m9, hr⟩ := run_append2 _ _ m_pre8 s0; rw [hr]; clear hr
  obtain ⟨m_pre6, m8, hr⟩ := run_append2 _ _ m_pre7 s0; rw [hr]; clear hr
  obtain ⟨m_pre5, m7, hr⟩ := run_append2 _ _ m_pre6 s0; rw [hr]; clear hr
  obtain ⟨m_pre4, m6, hr⟩ := run_append2 _ _ m_pre5 s0; rw [hr]; clear hr
  obtain ⟨m_pre3, m5, hr⟩ := run_append2 _ _ m_pre4 s0; rw [hr]; clear hr
  obtain ⟨m_pre2, m4, hr⟩ := run_append2 _ _ m_pre3 s0; rw [hr]; clear hr
  obtain ⟨m_pre1, m3, hr⟩ := run_append2 _ _ m_pre2 s0; rw [hr]; clear hr
  obtain ⟨m1, m2, hr⟩ := run_append2 _ _ m_pre1 s0; rw [hr]; clear hr
  let allW := y0r ++ y1 ++ y2 ++ y3 ++ r3 ++ r4 ++ sc34 ++ [r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]
  have hnd_u0 : (y0r ++ y2 ++ u0_hi).Nodup := nodup_of_count_le_local hnd (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  obtain ⟨hp1, h1_u0, h1_fr⟩ := addShiftedOop_spec y0r y2 1 u0_hi hnd_u0 (by omega) (by omega) (by omega) s0 m1
    (fun q hq => hsc_0 q (l_count_mem_of_le (fun w => by have := hcnt w; omega) hq))
  set st1 := run (addShiftedOop y0r y2 1 u0_hi) m1 s0
  have hst1_u0 : regValue u0_hi st1.basis = y0rV + 2 * y2V := by rw [h1_u0, hu0_l, Nat.mod_eq_of_lt (by omega)]; dsimp only [y0rV, y2V]; omega
  have h1_disj : ∀ (sub : List Wire), (∀ w, u0_hi.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st1.basis q = s0.basis q :=
    fun sub hle q hq => h1_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  have hnd_u1 : (y1 ++ y3 ++ u1).Nodup := nodup_of_count_le_local hnd (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  obtain ⟨hp2, h2_u1, h2_fr⟩ := addShiftedOop_spec y1 y3 2 u1 hnd_u1 (by omega) (by omega) (by omega) st1 m2
    (fun q hq => (h1_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (hsc_0 q (l_count_mem_of_le (fun w => by have := hcnt w; omega) hq)))
  set st2 := run (addShiftedOop y1 y3 2 u1) m2 st1
  have hst2_u1 : regValue u1 st2.basis = y1V + 4 * y3V := by
    rw [h2_u1, regValue_congr y1 _ _ (h1_disj y1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
        regValue_congr y3 _ _ (h1_disj y3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
        hu1_l, Nat.mod_eq_of_lt (by omega)]; dsimp only [y1V, y3V]; omega
  have h2_disj : ∀ (sub : List Wire), (∀ w, u1.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st2.basis q = st1.basis q :=
    fun sub hle q hq => h2_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  have hst2_u0 : regValue u0_hi st2.basis = y0rV + 2 * y2V :=
    (regValue_congr u0_hi _ _ (h2_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega))).trans hst1_u0
  have hnd_oad : (u0_hi ++ u1 ++ g2 ++ [sgnM2]).Nodup := nodup_of_count_le_local hnd (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  have hst2_pres : ∀ (sub : List Wire), (∀ w, (u0_hi.count w + u1.count w) + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st2.basis q = s0.basis q :=
    fun sub hle q hq => (h2_disj sub (fun w => by have := hle w; omega) q hq).trans (h1_disj sub (fun w => by have := hle w; omega) q hq)
  obtain ⟨hp3, h3_sgn, h3_g2, h3_fr⟩ := oddAbsDiffHalfMake_spec u0_hi u1 g2 sgnM2 hnd_oad (by omega) (by omega) st2 m3
    (fun q hq => (hst2_pres g2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (hsc_0 q (l_count_mem_of_le (fun w => by have := hcnt w; omega) hq)))
    ((hst2_pres [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp)).trans
      (hsc_0 sgnM2 (l_count_mem_of_le (fun w => by have := hcnt w; omega) (by simp : sgnM2 ∈ [sgnM2]))))
  set st3 := run (oddAbsDiffHalfMake u0_hi u1 g2 sgnM2) m3 st2
  have h3_disj : ∀ (sub : List Wire), (∀ w, (g2.count w + ([sgnM2] : List Wire).count w) + sub.count w ≤ allW.count w) →
      ∀ q ∈ sub, st3.basis q = st2.basis q := fun sub hle q hq =>
    h3_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; simp only [List.count_append] at this ⊢; omega) hq)
  have hst3_pres : ∀ (sub : List Wire), (∀ w, (u0_hi.count w + u1.count w + g2.count w + ([sgnM2] : List Wire).count w) + sub.count w ≤ allW.count w) →
      ∀ q ∈ sub, st3.basis q = s0.basis q := fun sub hle q hq =>
    (h3_disj sub (fun w => by have := hle w; omega) q hq).trans (hst2_pres sub (fun w => by have := hle w; omega) q hq)
  have hst3_g2_val : regValue g2 st3.basis =
      if y0rV + 2 * y2V < y1V + 4 * y3V then (y1V + 4 * y3V) - (y0rV + 2 * y2V) - 1 else (y0rV + 2 * y2V) - (y1V + 4 * y3V) := by
    rw [h3_g2, hst2_u0, hst2_u1]
  have hQlt : (regValue g2 st3.basis * regValue g2 st3.basis + regValue g2 st3.basis) / 2 < 2 ^ 132 := by
    have hlt_base : 2 * regValue g2 st3.basis + 1 < 10 * 2 ^ 64 := by rw [hst3_g2_val]; split_ifs <;> omega
    have hlt_sq : (2 * regValue g2 st3.basis + 1) ^ 2 < 2 ^ 135 := by
      calc (2 * regValue g2 st3.basis + 1) ^ 2 < (10 * 2 ^ 64) ^ 2 := Nat.pow_lt_pow_left hlt_base (by decide)
        _ = 100 * 2 ^ 128 := by ring
        _ < 128 * 2 ^ 128 := by omega
        _ = 2 ^ 135 := by norm_num
    obtain ⟨q, hq⟩ := oddLeaf_even_sq_add (regValue g2 st3.basis)
    have hdiv : (regValue g2 st3.basis * regValue g2 st3.basis + regValue g2 st3.basis) / 2 = q := by
      have : regValue g2 st3.basis * regValue g2 st3.basis + regValue g2 st3.basis = regValue g2 st3.basis ^ 2 + regValue g2 st3.basis := by ring
      rw [this, hq, Nat.mul_div_cancel_left _ (by omega)]
    rw [hdiv]; nlinarith
  have hr3_pres3 : ∀ q ∈ r3, st3.basis q = s0.basis q :=
    hst3_pres r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)
  have hr4_pres3 : ∀ q ∈ r4, st3.basis q = s0.basis q :=
    hst3_pres r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)
  have hst3_y00 : st3.basis (y0r.headD 0) = s0.basis (y0r.headD 0) :=
    hst3_pres y0r (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) _ (headD_mem_of_pos y0r (by omega))
  have hst3_y10 : st3.basis (y1.headD 0) = s0.basis (y1.headD 0) :=
    hst3_pres y1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) _ (headD_mem_of_pos y1 (by omega))
  have hst3_y20 : st3.basis (y2.headD 0) = s0.basis (y2.headD 0) :=
    hst3_pres y2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) _ (headD_mem_of_pos y2 (by omega))
  have hst3_y30 : st3.basis (y3.headD 0) = s0.basis (y3.headD 0) :=
    hst3_pres y3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) _ (headD_mem_of_pos y3 (by omega))
  have hr3_sq_eq : (y0rV + 2 * y2V + (y1V + 4 * y3V)) * (y0rV + 2 * y2V + (y1V + 4 * y3V)) +
      (y0rV + 2 * y2V + (y1V + 4 * y3V)) = 2 * (iv_r3 y0rV y1V y2V y3V / 8) := by
    obtain ⟨q, hq⟩ := oddLeaf_even_sq_add (y0rV + 2 * y2V + (y1V + 4 * y3V))
    have hlin : 2 * y0rV + 1 + 2 * y1V + 4 * y2V + 8 * y3V = 2 * (y0rV + 2 * y2V + (y1V + 4 * y3V)) + 1 := by omega
    unfold iv_r3 iv_y0; rw [hlin]
    have hs1 : (y0rV + 2 * y2V + (y1V + 4 * y3V)) * (y0rV + 2 * y2V + (y1V + 4 * y3V)) + (y0rV + 2 * y2V + (y1V + 4 * y3V)) =
        (y0rV + 2 * y2V + (y1V + 4 * y3V)) ^ 2 + (y0rV + 2 * y2V + (y1V + 4 * y3V)) := by ring
    have hs2 : (2 * (y0rV + 2 * y2V + (y1V + 4 * y3V)) + 1) ^ 2 = 1 + 8 * q := by nlinarith
    rw [hs1, hq, ← pow_two, hs2]; omega
  have hr4_sq_eq : (regValue g2 st3.basis * regValue g2 st3.basis + regValue g2 st3.basis) / 2 = iv_r4 y0rV y1V y2V y3V / 8 := by
    rw [hst3_g2_val]
    have hid := ECDSAAdd.Entrant.OptSquare.odd_abs_diff_sq_identity (y0rV + 2 * y2V) (y1V + 4 * y3V)
    have ha : 2 * (y0rV + 2 * y2V) + 1 = 2 * y0rV + 1 + 4 * y2V := by omega
    rw [ha] at hid
    set g := if y0rV + 2 * y2V < y1V + 4 * y3V then y1V + 4 * y3V - (y0rV + 2 * y2V) - 1 else y0rV + 2 * y2V - (y1V + 4 * y3V)
    obtain ⟨q, hq⟩ := oddLeaf_even_sq_add g
    have hs1 : g * g + g = g ^ 2 + g := by ring
    rw [hs1, hq, Nat.mul_div_cancel_left _ (by omega)]
    unfold iv_r4 iv_y0; rw [← hid]
    have hs2 : (2 * g + 1) ^ 2 = 1 + 8 * q := by
      calc (2 * g + 1) ^ 2 = 4 * (g ^ 2 + g) + 1 := by ring
        _ = 4 * (2 * q) + 1 := by rw [hq]
        _ = 1 + 8 * q := by ring
    rw [hs2]; omega
  have hst3_r33 : st3.basis ((r3.drop 3).headD 0) =
      (st3.basis ((g2.drop 1).headD 0) ^^ st3.basis (g2.headD 0) ^^ st3.basis (y1.headD 0)) := by
    have hb_g21 := l_regValue_bit_at g2 st3.basis 1 (by omega)
    have hb_g20 := l_regValue_bit_at g2 st3.basis 0 (by omega)
    have hb_y10 := l_regValue_bit_at y1 s0.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one, Nat.pow_one] at hb_g21 hb_g20 hb_y10
    have hdiv_eq : iv_r3 y0rV y1V y2V y3V / 8 =
        ((y0rV + 2 * y2V + (y1V + 4 * y3V)) * (y0rV + 2 * y2V + (y1V + 4 * y3V)) +
          (y0rV + 2 * y2V + (y1V + 4 * y3V))) / 2 := by omega
    have hst3_r3_lt : ((y0rV + 2 * y2V + (y1V + 4 * y3V)) * (y0rV + 2 * y2V + (y1V + 4 * y3V)) +
        (y0rV + 2 * y2V + (y1V + 4 * y3V))) / 2 ≤ 2 ^ 133 := by
      have : y0rV + 2 * y2V + (y1V + 4 * y3V) < 2 ^ 67 := by omega
      nlinarith
    rw [hr3_pres3 _ (headD_drop_mem r3 3 (by omega)),
        l_regValue_neg_r3_bit0 r3 s0.basis (y0rV + 2 * y2V + (y1V + 4 * y3V)) hr3
      hst3_r3_lt (by rw [← hdiv_eq]; exact hr3_v.2.2.2),
        hb_g21, hb_g20, hst3_y10, hb_y10, hst3_g2_val,
        show regValue y1 s0.basis % 2 = (y1V + 4 * y3V) % 2 by dsimp only [y1V]; omega]
    exact ECDSAAdd.Entrant.OptSquare.odd_sq_sum_bit3 (y0rV + 2 * y2V) (y1V + 4 * y3V)
  have hst3_sgn : st3.basis sgnM2 = (st3.basis (g2.headD 0) ^^ st3.basis (y0r.headD 0) ^^ st3.basis (y1.headD 0)) := by
    have hb_g20 := l_regValue_bit_at g2 st3.basis 0 (by omega)
    have hb_y00 := l_regValue_bit_at y0r s0.basis 0 (by omega)
    have hb_y10 := l_regValue_bit_at y1 s0.basis 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at hb_g20 hb_y00 hb_y10
    rw [h3_sgn, hst2_u0, hst2_u1, hb_g20, hst3_g2_val, hst3_y00, hst3_y10, hb_y00, hb_y10,
        show regValue y0r s0.basis % 2 = (y0rV + 2 * y2V) % 2 by dsimp only [y0rV]; omega,
        show regValue y1 s0.basis % 2 = (y1V + 4 * y3V) % 2 by dsimp only [y1V]; omega]
    exact ECDSAAdd.Entrant.OptSquare.odd_abs_diff_sgn_bit0 (y0rV + 2 * y2V) (y1V + 4 * y3V)
  have hst3_6 : ∀ q ∈ ([r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire), st3.basis q = s0.basis q :=
    hst3_pres [r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)
  have hnd_r4w : (y0r ++ y1 ++ y2 ++ y3 ++ u0_hi ++ u1 ++ g2 ++ r3 ++ r4 ++ scExtra ++ [sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1]).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have h := hcnt w
      have hsgn : ([sgnM2, r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire).count w =
          ([sgnM2] : List Wire).count w + ([r5_0, r5_1, r1_0, r1_1, r2_0, r2_1] : List Wire).count w := by
        rw [← List.count_append]; rfl
      simp only [List.count_append]; omega)
  obtain ⟨hp4, h4_r40, h4_fr⟩ := r4SqWrapClearR34_spec y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1
    hnd_r4w hy0r hy1 hy2 hy3 hu0_l hu1_l hg2_l hr3 hr4 hse_l st3 m4 hQlt
    (by rw [hr4_pres3 _ (headD_mem_of_pos r4 (by omega))]; exact hr4_v.1)
    (by rw [hr4_pres3 _ (headD_drop_mem r4 2 (by omega))]; exact hr4_v.2.1)
    (by rw [regValue_congr (r4.drop 3) _ s0.basis (fun q hq => hr4_pres3 q (List.mem_of_mem_drop hq)),
            hr4_pres3 _ (headD_drop_mem r4 1 (by omega)), hr4_sq_eq]; exact hr4_v.2.2)
    (fun q hq => (hst3_pres scExtra (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (hsc_0 q (l_count_mem_of_le (fun w => by have := hcnt w; omega) hq)))
    (by rw [regValue_congr u0_hi _ st2.basis (h3_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            regValue_congr y0r _ s0.basis (hst3_pres y0r (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            regValue_congr y2 _ s0.basis (hst3_pres y2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)), hst2_u0])
    (by rw [regValue_congr u1 _ st2.basis (h3_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            regValue_congr y1 _ s0.basis (hst3_pres y1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            regValue_congr y3 _ s0.basis (hst3_pres y3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)), hst2_u1])
    (by rw [hr3_pres3 _ (headD_mem_of_pos r3 (by omega))]; exact hr3_v.1)
    (by rw [hr3_pres3 _ (headD_drop_mem r3 1 (by omega))]; exact hr3_v.2.1)
    (by rw [hr3_pres3 _ (headD_drop_mem r3 2 (by omega))]; exact hr3_v.2.2.1)
    hst3_r33 hst3_sgn
    (by rw [hst3_6 r5_0 (by simp), hst3_y30, hr5_0]) (by rw [hst3_6 r5_1 (by simp), hr5_1])
    (by rw [hst3_6 r1_0 (by simp), hst3_y10, hst3_y20, hst3_y30, hr1_0]) (by rw [hst3_6 r1_1 (by simp), hr1_1])
    (by rw [hst3_6 r2_0 (by simp), hst3_y10, hst3_y20, hst3_y30, hr2_0]) (by rw [hst3_6 r2_1 (by simp), hr2_1])
  set st4 := run (r4SqWrapClearR34 y0r y1 y2 y3 u0_hi u1 g2 r3 r4 scExtra sgnM2 r5_0 r5_1 r1_0 r1_1 r2_0 r2_1) m4 st3
  have h4_disj : ∀ (sub : List Wire), (∀ w, r4.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st4.basis q = st3.basis q :=
    fun sub hle q hq => h4_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  have hst4_u0 : regValue u0_hi st4.basis = y0rV + 2 * y2V :=
    (regValue_congr u0_hi _ st2.basis (fun q hq => (h4_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (h3_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq))).trans hst2_u0
  have hst4_u1 : regValue u1 st4.basis = y1V + 4 * y3V :=
    (regValue_congr u1 _ st2.basis (fun q hq => (h4_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (h3_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq))).trans hst2_u1
  obtain ⟨hp5, h5_g20, h5_sgn0, h5_fr⟩ := oddAbsDiffHalfClear_spec u0_hi u1 g2 sgnM2 hnd_oad (by omega) (by omega) st4 m5
    (by rw [h4_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp),
            h3_sgn, hst2_u0, hst2_u1, hst4_u0, hst4_u1])
    (by rw [regValue_congr g2 _ st3.basis (h4_disj g2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            hst3_g2_val, hst4_u0, hst4_u1])
  set st5 := run (oddAbsDiffHalfClear u0_hi u1 g2 sgnM2) m5 st4
  have h5_disj : ∀ (sub : List Wire), (∀ w, (g2.count w + ([sgnM2] : List Wire).count w) + sub.count w ≤ allW.count w) →
      ∀ q ∈ sub, st5.basis q = st4.basis q := fun sub hle q hq =>
    h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; simp only [List.count_append] at this ⊢; omega) hq)
  have hnd_g2 : (u0_hi ++ u1 ++ g2).Nodup := nodup_of_count_le_local hnd (fun w => by have := hcnt w; simp only [List.count_append]; omega)
  obtain ⟨hp6, h6_g2, h6_fr⟩ := addOutOfPlace_spec u0_hi u1 g2 hnd_g2 (by omega) (by omega) st5 m6 h5_g20
  set st6 := run (addOutOfPlace u0_hi u1 g2) m6 st5
  have h6_disj : ∀ (sub : List Wire), (∀ w, g2.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st6.basis q = st5.basis q :=
    fun sub hle q hq => h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  have hst5_u0 : regValue u0_hi st5.basis = y0rV + 2 * y2V :=
    (regValue_congr u0_hi _ st4.basis (h5_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega))).trans hst4_u0
  have hst5_u1 : regValue u1 st5.basis = y1V + 4 * y3V :=
    (regValue_congr u1 _ st4.basis (h5_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega))).trans hst4_u1
  have hst6_g2 : regValue g2 st6.basis = y0rV + 2 * y2V + (y1V + 4 * y3V) := by
    rw [h6_g2, hst5_u0, hst5_u1, hg2_l, Nat.mod_eq_of_lt (by omega)]
  have hnd_r3 : (g2 ++ r3.drop 3 ++ r4).Nodup := nodup_of_count_le_local hnd (fun w => by
    have := hcnt w; have := W4_Toom4_Square.count_drop_le r3 3 w; simp only [List.count_append]; omega)
  have hr3_60 : ∀ q ∈ r3, st6.basis q = s0.basis q := fun q hq =>
    (((h6_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (h5_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
      (h4_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans (hr3_pres3 q hq)
  have hr4_60 : AllZero r4 st6.basis := fun q hq =>
    ((h6_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
     (h5_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans (h4_r40 q hq)
  obtain ⟨hp7, h7_r3d3, h7_fr⟩ := negR3BodyClear_spec g2 (r3.drop 3) r4 hnd_r3 hg2_l (by simp [hr3]) (by omega) st6 m7
    (by rw [regValue_congr (r3.drop 3) _ s0.basis (fun q hq => hr3_60 q (List.mem_of_mem_drop hq)), hst6_g2, hr3_sq_eq, Nat.mul_div_cancel_left _ (by omega)]; exact hr3_v.2.2.2)
    hr4_60
  set st7 := run (negR3BodyClear g2 (r3.drop 3) r4) m7 st6
  have h7_disj : ∀ (sub : List Wire), (∀ w, r3.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st7.basis q = st6.basis q :=
    fun sub hle q hq => h7_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have h1 := hle w; have h2 := W4_Toom4_Square.count_drop_le r3 3 w; simp only [allW, List.count_append] at h1 h2 ⊢; omega) hq)
  have hst7_g2 : regValue g2 st7.basis = (regValue u0_hi st7.basis + regValue u1 st7.basis) % 2 ^ g2.length := by
    rw [regValue_congr g2 _ _ (h7_disj g2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
        regValue_congr u0_hi _ _ (fun q hq => (h7_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
          (h6_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)),
        regValue_congr u1 _ _ (fun q hq => (h7_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
          (h6_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq))]
    exact h6_g2
  obtain ⟨hp8, h8_g20, h8_fr⟩ := uncomputeAddOop0T_spec u0_hi u1 g2 hnd_g2 (by omega) (by omega) st7 m8 hst7_g2
  set st8 := run (uncomputeAddOop0T u0_hi u1 g2) m8 st7
  have h8_disj : ∀ (sub : List Wire), (∀ w, g2.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st8.basis q = st7.basis q :=
    fun sub hle q hq => h8_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  have hst8_u1 : regValue u1 st8.basis = y1V + 4 * y3V :=
    (regValue_congr u1 _ st5.basis (fun q hq => ((h8_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (h7_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
      (h6_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq))).trans hst5_u1
  have hst8_u0 : regValue u0_hi st8.basis = y0rV + 2 * y2V :=
    (regValue_congr u0_hi _ st5.basis (fun q hq => ((h8_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
      (h7_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)).trans
      (h6_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq))).trans hst5_u0
  have hst8_pres : ∀ (sub : List Wire), (∀ w, (u0_hi.count w + u1.count w + g2.count w + ([sgnM2] : List Wire).count w + r3.count w + r4.count w) + sub.count w ≤ allW.count w) →
      ∀ q ∈ sub, st8.basis q = s0.basis q := fun sub hle q hq =>
    (((((h8_disj sub (fun w => by have := hle w; omega) q hq).trans (h7_disj sub (fun w => by have := hle w; omega) q hq)).trans
      (h6_disj sub (fun w => by have := hle w; omega) q hq)).trans (h5_disj sub (fun w => by have := hle w; omega) q hq)).trans
      (h4_disj sub (fun w => by have := hle w; omega) q hq)).trans (hst3_pres sub (fun w => by have := hle w; omega) q hq)
  obtain ⟨hp9, h9_u10, h9_fr⟩ := uncomputeAddShiftedOop0T_spec y1 y3 2 u1 hnd_u1 (by omega) (by omega) (by omega) st8 m9
    (by rw [hst8_u1,
            regValue_congr y1 _ s0.basis (hst8_pres y1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            regValue_congr y3 _ s0.basis (hst8_pres y3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)),
            hu1_l, Nat.mod_eq_of_lt (by omega)]; dsimp only [y1V, y3V]; omega)
  set st9 := run (uncomputeAddShiftedOop0T y1 y3 2 u1) m9 st8
  have h9_disj : ∀ (sub : List Wire), (∀ w, u1.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st9.basis q = st8.basis q :=
    fun sub hle q hq => h9_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  obtain ⟨hp10, h10_u00, h10_fr⟩ := uncomputeAddShiftedOop0T_spec y0r y2 1 u0_hi hnd_u0 (by omega) (by omega) (by omega) st9 m10
    (by rw [regValue_congr u0_hi _ st8.basis (h9_disj u0_hi (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega)), hst8_u0,
            regValue_congr y0r _ s0.basis (fun q hq => (h9_disj y0r (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
              (hst8_pres y0r (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)),
            regValue_congr y2 _ s0.basis (fun q hq => (h9_disj y2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq).trans
              (hst8_pres y2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq)),
            hu0_l, Nat.mod_eq_of_lt (by omega)]; dsimp only [y0rV, y2V]; omega)
  set st10 := run (uncomputeAddShiftedOop0T y0r y2 1 u0_hi) m10 st9
  have h10_disj : ∀ (sub : List Wire), (∀ w, u0_hi.count w + sub.count w ≤ allW.count w) → ∀ q ∈ sub, st10.basis q = st9.basis q :=
    fun sub hle q hq => h10_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hle w; dsimp only [allW] at this; omega) hq)
  refine ⟨by rw [hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1], ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [h10_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq,
        h9_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq,
        h8_disj r3 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq]
    have hr3_sp : r3 = r3.headD 0 :: (r3.drop 1).headD 0 :: (r3.drop 2).headD 0 :: r3.drop 3 := by
      rcases r3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hr3)
      rfl
    have hr3_nd : r3.Nodup := nodup_of_count_le_local hnd (fun w => by simp only [List.count_append]; omega)
    have hr3_nd3 : (r3.headD 0 :: (r3.drop 1).headD 0 :: (r3.drop 2).headD 0 :: r3.drop 3).Nodup := hr3_sp ▸ hr3_nd
    simp only [List.nodup_cons, List.mem_cons, not_or] at hr3_nd3
    rw [hr3_sp] at hq; simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | rfl | hq
    · rw [h7_fr _ hr3_nd3.1.2.2, hr3_60 _ (headD_mem_of_pos r3 (by omega)), hr3_v.1]
    · rw [h7_fr _ hr3_nd3.2.1.2, hr3_60 _ (headD_drop_mem r3 1 (by omega)), hr3_v.2.1]
    · rw [h7_fr _ hr3_nd3.2.2.1, hr3_60 _ (headD_drop_mem r3 2 (by omega)), hr3_v.2.2.1]
    · exact h7_r3d3 q hq
  · intro q hq
    rw [h10_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq,
        h9_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq,
        h8_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq,
        h7_disj r4 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hq, hr4_60 q hq]
  · intro q hq
    have hqm : q ∈ u0_hi ++ u1 ++ g2 ++ [sgnM2] ++ scExtra ++ rem34 :=
      l_count_mem_of_le (fun w => by have := hcnt w; simp only [List.count_append]; omega) hq
    simp only [List.mem_append, List.mem_singleton] at hqm
    rcases hqm with ((((hu0m | hu1m) | hg2m) | rfl) | hsem) | hremm
    · exact h10_u00 q hu0m
    · rw [h10_disj u1 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hu1m, h9_u10 q hu1m]
    · rw [h10_disj g2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hg2m,
          h9_disj g2 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hg2m, h8_g20 q hg2m]
    · rw [h10_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp),
          h9_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp),
          h8_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp),
          h7_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp),
          h6_disj [sgnM2] (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) sgnM2 (by simp), h5_sgn0]
    · rw [h10_disj scExtra (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hsem,
          h9_disj scExtra (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hsem,
          hst8_pres scExtra (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hsem, hsc_0 q hq]
    · rw [h10_disj rem34 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hremm,
          h9_disj rem34 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hremm,
          hst8_pres rem34 (fun w => by have := hcnt w; simp only [allW, List.count_append]; omega) q hremm, hsc_0 q hq]
  · intro q hq
    simp only [List.mem_append, not_or] at hq
    have hq_sc : ∀ sub : List Wire, (∀ w, sub.count w ≤ sc34.count w) → q ∉ sub := fun sub hle hm =>
      hq.2 (l_count_mem_of_le hle hm)
    rw [h10_fr q (hq_sc u0_hi (fun w => by have := hcnt w; omega)),
        h9_fr q (hq_sc u1 (fun w => by have := hcnt w; omega)),
        h8_fr q (hq_sc g2 (fun w => by have := hcnt w; omega)),
        h7_fr q (fun hm => hq.1.1 (List.mem_of_mem_drop hm)),
        h6_fr q (hq_sc g2 (fun w => by have := hcnt w; omega)),
        h5_fr q (hq_sc (g2 ++ [sgnM2]) (fun w => by have := hcnt w; simp only [List.count_append]; omega)),
        h4_fr q hq.1.2,
        h3_fr q (hq_sc (g2 ++ [sgnM2]) (fun w => by have := hcnt w; simp only [List.count_append]; omega)),
        h2_fr q (hq_sc u1 (fun w => by have := hcnt w; omega)),
        h1_fr q (hq_sc u0_hi (fun w => by have := hcnt w; omega))]

theorem toom4LeavesMakeR34_stat {U : List Wire} (M : List Wire) (L : LeafRegs) (pFree : Pool)
    (hctx : CtxOK U (M ++ W4_Toom4_Sem7a.leafRegsWires L ++ pFree))
    (hM : M.length = 255) (hL : W4_Toom4_Sem7a.LeafRegsLen L) (hp : 85 ≤ pFree.length) :
    ProgStat U (toom4LeavesMakeR34 M L pFree) (toom4LeavesMakeR34Cnt pFree.length) := by
  unfold toom4LeavesMakeR34 toom4LeavesMakeR34Cnt; dsimp only
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6⟩ := hL
  obtain ⟨hy0r, hy1, hy2, hy3, hMcnt, _, _, _, _, _, _⟩ := W4_Toom4_Sem7a.M_limbs_spec M hM (fun _ => false)
  set y0r := slice M 0 63; set y1 := slice M 63 127; set y2 := slice M 127 191; set y3 := slice M 191 255
  set sc21 := L.r0Hi ++ L.r3 ++ L.r4 ++ L.r5 ++ L.r6Hi ++ pFree
  set sc5 := L.r0Hi ++ L.r3 ++ L.r4 ++ L.r6Hi ++ pFree
  set sc6 := L.r0Hi ++ L.r3 ++ L.r4 ++ pFree
  set sc34 := L.r0Hi ++ pFree
  have hLw : ∀ w, (W4_Toom4_Sem7a.leafRegsWires L).count w =
      L.r0Hi.count w + L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w + L.r5.count w + L.r6Hi.count w := by
    intro w; simp only [W4_Toom4_Sem7a.leafRegsWires, List.count_append]
  have hc21 : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ L.r1 ++ L.r2 ++ sc21) := CtxOK.of_count_le hctx (fun w => by
    have h1 := hMcnt w; have h2 := hLw w; simp only [sc21, List.count_append] at h1 h2 ⊢; omega)
  have hc5 : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ L.r5 ++ sc5 ++ [L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hMcnt w; have h2 := hLw w; have h1f := l_count_first2_le L.r1 (by omega) w; have h2f := l_count_first2_le L.r2 (by omega) w
      simp only [sc5, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at h1 h2 h1f h2f ⊢; omega)
  have hc6 : CtxOK U (y1 ++ y2 ++ y3 ++ L.r6Hi ++ sc6 ++
      [L.r5.headD 0, (L.r5.drop 1).headD 0, L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hMcnt w; have h2 := hLw w; have h5f := l_count_first2_le L.r5 (by omega) w
      have h1f := l_count_first2_le L.r1 (by omega) w; have h2f := l_count_first2_le L.r2 (by omega) w
      simp only [sc6, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at h1 h2 h5f h1f h2f ⊢; omega)
  have hc34 : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ L.r3 ++ L.r4 ++ sc34 ++
      [L.r5.headD 0, (L.r5.drop 1).headD 0, L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hMcnt w; have h2 := hLw w; have h5f := l_count_first2_le L.r5 (by omega) w
      have h1f := l_count_first2_le L.r1 (by omega) w; have h2f := l_count_first2_le L.r2 (by omega) w
      simp only [sc34, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at h1 h2 h5f h1f h2f ⊢; omega)
  have hc0 : CtxOK U (y0r ++ L.r0Hi ++ pFree) := CtxOK.of_count_le hctx (fun w => by
    have h1 := hMcnt w; have h2 := hLw w; simp only [List.count_append] at h1 h2 ⊢; omega)
  have h21 := ECDSAAdd.Entrant.OptSquare.makeR21Opt_stat y0r y1 y2 y3 L.r1 L.r2 sc21 hc21 hy0r hy1 hy2 hy3 hr1 hr2
    (by simp only [sc21, List.length_append, hr0, hr3, hr4, hr5, hr6]; omega)
  rw [show sc21.length - 64 = 594 + pFree.length by simp only [sc21, List.length_append, hr0, hr3, hr4, hr5, hr6]; omega] at h21
  have h5 := ECDSAAdd.Entrant.OptSquare.makeR5Opt_stat y0r y1 y2 y3 L.r5 sc5 (L.r1.headD 0) ((L.r1.drop 1).headD 0) (L.r2.headD 0) ((L.r2.drop 1).headD 0)
    hc5 hy0r hy1 hy2 hy3 hr5 (by simp only [sc5, List.length_append, hr0, hr3, hr4, hr6]; omega)
  have h6 := ECDSAAdd.Entrant.OptSquare.makeR6Opt_stat y1 y2 y3 L.r6Hi sc6 (L.r5.headD 0) ((L.r5.drop 1).headD 0) (L.r1.headD 0) ((L.r1.drop 1).headD 0)
    (L.r2.headD 0) ((L.r2.drop 1).headD 0) hc6 hy1 hy2 hy3 hr6 (by simp only [sc6, List.length_append, hr0, hr3, hr4]; omega)
  have h34 := makeR34R34_stat y0r y1 y2 y3 L.r3 L.r4 sc34 (L.r5.headD 0) ((L.r5.drop 1).headD 0) (L.r1.headD 0) ((L.r1.drop 1).headD 0)
    (L.r2.headD 0) ((L.r2.drop 1).headD 0) hc34 hy0r hy1 hy2 hy3 hr3 hr4 (by simp only [sc34, List.length_append, hr0]; omega)
  have h0 := (directSquareMake_stat y0r L.r0Hi true pFree hc0 (by omega) (by simp [hy0r, hr0]) (by simp [hy0r]; omega)).1
  simp only [hy0r, hr0] at h0
  exact (((h21.append h5).append h6).append h34).append h0

theorem toom4LeavesClearR34_stat {U : List Wire} (M : List Wire) (L : LeafRegs) (pFree : Pool)
    (hctx : CtxOK U (M ++ W4_Toom4_Sem7a.leafRegsWires L ++ pFree))
    (hM : M.length = 255) (hL : W4_Toom4_Sem7a.LeafRegsLen L) (hp : 85 ≤ pFree.length) :
    ProgStat U (toom4LeavesClearR34 M L pFree) (toom4LeavesClearR34Cnt pFree.length) := by
  unfold toom4LeavesClearR34 toom4LeavesClearR34Cnt; dsimp only
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6⟩ := hL
  obtain ⟨hy0r, hy1, hy2, hy3, hMcnt, _, _, _, _, _, _⟩ := W4_Toom4_Sem7a.M_limbs_spec M hM (fun _ => false)
  set y0r := slice M 0 63; set y1 := slice M 63 127; set y2 := slice M 127 191; set y3 := slice M 191 255
  set sc34 := L.r0Hi ++ pFree; set sc6 := L.r0Hi ++ L.r3 ++ L.r4 ++ pFree
  set sc5 := L.r0Hi ++ L.r3 ++ L.r4 ++ L.r6Hi ++ pFree
  set sc21 := L.r0Hi ++ L.r3 ++ L.r4 ++ L.r5 ++ L.r6Hi ++ pFree
  have hLw : ∀ w, (W4_Toom4_Sem7a.leafRegsWires L).count w =
      L.r0Hi.count w + L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w + L.r5.count w + L.r6Hi.count w := by
    intro w; simp only [W4_Toom4_Sem7a.leafRegsWires, List.count_append]
  have hc0 : CtxOK U (y0r ++ L.r0Hi ++ pFree) := CtxOK.of_count_le hctx (fun w => by
    have h1 := hMcnt w; have h2 := hLw w; simp only [List.count_append] at h1 h2 ⊢; omega)
  have hc34 : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ L.r3 ++ L.r4 ++ sc34 ++
      [L.r5.headD 0, (L.r5.drop 1).headD 0, L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hMcnt w; have h2 := hLw w; have h5f := l_count_first2_le L.r5 (by omega) w
      have h1f := l_count_first2_le L.r1 (by omega) w; have h2f := l_count_first2_le L.r2 (by omega) w
      simp only [sc34, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at h1 h2 h5f h1f h2f ⊢; omega)
  have hc6 : CtxOK U (y1 ++ y2 ++ y3 ++ L.r6Hi ++ sc6 ++
      [L.r5.headD 0, (L.r5.drop 1).headD 0, L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hMcnt w; have h2 := hLw w; have h5f := l_count_first2_le L.r5 (by omega) w
      have h1f := l_count_first2_le L.r1 (by omega) w; have h2f := l_count_first2_le L.r2 (by omega) w
      simp only [sc6, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at h1 h2 h5f h1f h2f ⊢; omega)
  have hc5 : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ L.r5 ++ sc5 ++ [L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]) :=
    CtxOK.of_count_le hctx (fun w => by
      have h1 := hMcnt w; have h2 := hLw w; have h1f := l_count_first2_le L.r1 (by omega) w; have h2f := l_count_first2_le L.r2 (by omega) w
      simp only [sc5, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at h1 h2 h1f h2f ⊢; omega)
  have hc21 : CtxOK U (y0r ++ y1 ++ y2 ++ y3 ++ L.r1 ++ L.r2 ++ sc21) := CtxOK.of_count_le hctx (fun w => by
    have h1 := hMcnt w; have h2 := hLw w; simp only [sc21, List.count_append] at h1 h2 ⊢; omega)
  have h0 := (pairedClear_stat y0r L.r0Hi true pFree hc0 (by omega) (by simp [hy0r, hr0]) (by simp [hy0r]; omega)).1
  simp only [hy0r, hr0] at h0
  have h43 := clearR43R34_stat y0r y1 y2 y3 L.r3 L.r4 sc34 (L.r5.headD 0) ((L.r5.drop 1).headD 0) (L.r1.headD 0) ((L.r1.drop 1).headD 0)
    (L.r2.headD 0) ((L.r2.drop 1).headD 0) hc34 hy0r hy1 hy2 hy3 hr3 hr4 (by simp only [sc34, List.length_append, hr0]; omega)
  have h6 := ECDSAAdd.Entrant.OptSquare.clearR6Opt_stat y1 y2 y3 L.r6Hi sc6 (L.r5.headD 0) ((L.r5.drop 1).headD 0) (L.r1.headD 0) ((L.r1.drop 1).headD 0)
    (L.r2.headD 0) ((L.r2.drop 1).headD 0) hc6 hy1 hy2 hy3 hr6 (by simp only [sc6, List.length_append, hr0, hr3, hr4]; omega)
  have h5 := ECDSAAdd.Entrant.OptSquare.clearR5Opt_stat y0r y1 y2 y3 L.r5 sc5 (L.r1.headD 0) ((L.r1.drop 1).headD 0) (L.r2.headD 0) ((L.r2.drop 1).headD 0)
    hc5 hy0r hy1 hy2 hy3 hr5 (by simp only [sc5, List.length_append, hr0, hr3, hr4, hr6]; omega)
  have h12 := ECDSAAdd.Entrant.OptSquare.clearR12Opt_stat y0r y1 y2 y3 L.r1 L.r2 sc21 hc21 hy0r hy1 hy2 hy3 hr1 hr2
    (by simp only [sc21, List.length_append, hr0, hr3, hr4, hr5, hr6]; omega)
  rw [show sc21.length - 64 = 594 + pFree.length by simp only [sc21, List.length_append, hr0, hr3, hr4, hr5, hr6]; omega] at h12
  exact (((h0.append h43).append h6).append h5).append h12

theorem toom4LeavesMakeR34_spec (M : List Wire) (L : LeafRegs) (pFree : Pool)
    (hnd : (M ++ W4_Toom4_Sem7a.leafRegsWires L ++ pFree).Nodup)
    (hM : M.length = 255) (hL : W4_Toom4_Sem7a.LeafRegsLen L) (hp : 85 ≤ pFree.length)
    (s0 : State) (m : List Bool)
    (hL0 : AllZero (W4_Toom4_Sem7a.leafRegsWires L) s0.basis)
    (hp0 : AllZero pFree s0.basis) :
    let out := run (toom4LeavesMakeR34 M L pFree) m s0
    let mVal := regValue M s0.basis
    out.phase = s0.phase ∧
    LeafValuesR34 (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal)
      (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal) L out.basis ∧
    AllZero pFree out.basis ∧
    ∀ q, q ∉ W4_Toom4_Sem7a.leafRegsWires L ++ pFree → out.basis q = s0.basis q := by
  unfold toom4LeavesMakeR34; dsimp only
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6⟩ := hL
  obtain ⟨hy0r, hy1, hy2, hy3, hMcnt, hv0, hv1, hv2, hv3, _, _⟩ := W4_Toom4_Sem7a.M_limbs_spec M hM s0.basis
  set y0r := slice M 0 63; set y1 := slice M 63 127; set y2 := slice M 127 191; set y3 := slice M 191 255
  set sc21 := L.r0Hi ++ L.r3 ++ L.r4 ++ L.r5 ++ L.r6Hi ++ pFree
  set sc5 := L.r0Hi ++ L.r3 ++ L.r4 ++ L.r6Hi ++ pFree
  set sc6 := L.r0Hi ++ L.r3 ++ L.r4 ++ pFree
  set sc34 := L.r0Hi ++ pFree
  have hLw : ∀ w, (W4_Toom4_Sem7a.leafRegsWires L).count w =
      L.r0Hi.count w + L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w + L.r5.count w + L.r6Hi.count w := by
    intro w; simp only [W4_Toom4_Sem7a.leafRegsWires, List.count_append]
  have hAll0 : AllZero (W4_Toom4_Sem7a.leafRegsWires L ++ pFree) s0.basis := fun q hq =>
    (List.mem_append.mp hq).elim (hL0 q) (hp0 q)
  have hy10_cnt : ∀ w, ([y1.headD 0] : List Wire).count w ≤ M.count w := fun w => by
    have h1 := l_count_headD_tail y1 (by omega) w; have h2 := hMcnt w; omega
  have hy20_cnt : ∀ w, ([y2.headD 0] : List Wire).count w ≤ M.count w := fun w => by
    have h1 := l_count_headD_tail y2 (by omega) w; have h2 := hMcnt w; omega
  have hy30_cnt : ∀ w, ([y3.headD 0] : List Wire).count w ≤ M.count w := fun w => by
    have h1 := l_count_headD_tail y3 (by omega) w; have h2 := hMcnt w; omega
  have hr1_0m := headD_mem_of_pos L.r1 (by omega); have hr1_1m := headD_drop_mem L.r1 1 (by omega)
  have hr2_0m := headD_mem_of_pos L.r2 (by omega); have hr2_1m := headD_drop_mem L.r2 1 (by omega)
  have hr5_0m := headD_mem_of_pos L.r5 (by omega); have hr5_1m := headD_drop_mem L.r5 1 (by omega)
  obtain ⟨m_pre3, m0, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨m_pre2, m34, hr⟩ := run_append2 _ _ m_pre3 s0; rw [hr]; clear hr
  obtain ⟨m_pre1, m6, hr⟩ := run_append2 _ _ m_pre2 s0; rw [hr]; clear hr
  obtain ⟨m21, m5, hr⟩ := run_append2 _ _ m_pre1 s0; rw [hr]; clear hr
  have hnd21 : (y0r ++ y1 ++ y2 ++ y3 ++ L.r1 ++ L.r2 ++ sc21).Nodup := nodup_of_count_le_local hnd (fun w => by
    have _c0 := hMcnt w; have _c1 := hLw w; simp only [sc21, List.count_append] at _c0 _c1 ⊢; omega)
  obtain ⟨hp21, h21_r1, h21_r2, h21_sc0, h21_fr⟩ := ECDSAAdd.Entrant.OptSquare.makeR21Opt_spec y0r y1 y2 y3 L.r1 L.r2 sc21 hnd21 hy0r hy1 hy2 hy3 hr1 hr2
    (by simp only [sc21, List.length_append, hr0, hr3, hr4, hr5, hr6]; omega) s0 m21
    (l_allZero_of_count_le (fun w => by have _c0 := hLw w; simp only [List.count_append]; omega) hAll0)
    (l_allZero_of_count_le (fun w => by have _c0 := hLw w; simp only [List.count_append]; omega) hAll0)
    (l_allZero_of_count_le (fun w => by have _c0 := hLw w; simp only [sc21, List.count_append]; omega) hAll0)
  set s1 := run (OptSquare.makeR21Opt y0r y1 y2 y3 L.r1 L.r2 sc21) m21 s0
  have hs1_M : ∀ q ∈ M, s1.basis q = s0.basis q := fun q hq =>
    h21_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have h_c1 := hLw w; simp only [sc21, List.count_append] at h_c1 ⊢; omega) hq)
  have hy_s1 : regValue y0r s1.basis = W4_Toom4_Sem7a.y0rOf (regValue M s0.basis) ∧
      regValue y1 s1.basis = W4_Toom4_Sem7a.y1Of (regValue M s0.basis) ∧
      regValue y2 s1.basis = W4_Toom4_Sem7a.y2Of (regValue M s0.basis) ∧
      regValue y3 s1.basis = W4_Toom4_Sem7a.y3Of (regValue M s0.basis) :=
    ⟨(regValue_congr y0r _ _ (fun q hq => hs1_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv0,
     (regValue_congr y1 _ _ (fun q hq => hs1_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv1,
     (regValue_congr y2 _ _ (fun q hq => hs1_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv2,
     (regValue_congr y3 _ _ (fun q hq => hs1_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv3⟩
  have hs1_y10 : s1.basis (y1.headD 0) = decide (regValue y1 s0.basis % 2 = 1) := by
    rw [hs1_M _ (l_count_mem_of_le hy10_cnt (by simp))]; simpa using l_regValue_bit_at y1 s0.basis 0 (by omega)
  have hs1_y20 : s1.basis (y2.headD 0) = decide (regValue y2 s0.basis % 2 = 1) := by
    rw [hs1_M _ (l_count_mem_of_le hy20_cnt (by simp))]; simpa using l_regValue_bit_at y2 s0.basis 0 (by omega)
  have hs1_y30 : s1.basis (y3.headD 0) = decide (regValue y3 s0.basis % 2 = 1) := by
    rw [hs1_M _ (l_count_mem_of_le hy30_cnt (by simp))]; simpa using l_regValue_bit_at y3 s0.basis 0 (by omega)
  have hs1_r1_bits := ECDSAAdd.Entrant.OptSquare.sq_low2_bits L.r1 s1.basis _ (by omega) h21_r1
  have hs1_r2_bits := ECDSAAdd.Entrant.OptSquare.sq_low2_bits L.r2 s1.basis _ (by omega) h21_r2
  have hs1_r10 : s1.basis (L.r1.headD 0) = !(s1.basis (y1.headD 0) ^^ s1.basis (y2.headD 0) ^^ s1.basis (y3.headD 0)) := by
    rw [hs1_r1_bits.1, hs1_y10, hs1_y20, hs1_y30]; exact ECDSAAdd.Entrant.OptSquare.decide_mod2_odd_sum3 _ _ _ _
  have hs1_r20 : s1.basis (L.r2.headD 0) = !(s1.basis (y1.headD 0) ^^ s1.basis (y2.headD 0) ^^ s1.basis (y3.headD 0)) := by
    rw [hs1_r2_bits.1, hs1_y10, hs1_y20, hs1_y30]; exact ECDSAAdd.Entrant.OptSquare.decide_mod2_natAbs_sub _ _ _ _
  have hnd5 : (y0r ++ y1 ++ y2 ++ y3 ++ L.r5 ++ sc5 ++
      [L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have _c0 := hMcnt w; have _c1 := hLw w; have _c1' := l_count_first2_le L.r1 (by omega) w; have _c2 := l_count_first2_le L.r2 (by omega) w
      simp only [sc5, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at _c0 _c1 _c1' _c2 ⊢; omega)
  obtain ⟨hp5, h5_r5, h5_sc0, h5_fr⟩ := ECDSAAdd.Entrant.OptSquare.makeR5Opt_spec y0r y1 y2 y3 L.r5 sc5
    (L.r1.headD 0) ((L.r1.drop 1).headD 0) (L.r2.headD 0) ((L.r2.drop 1).headD 0) hnd5 hy0r hy1 hy2 hy3 hr5
    (by simp only [sc5, List.length_append, hr0, hr3, hr4, hr6]; omega) s1 m5
    (l_allZero_of_count_le (fun w => by simp only [sc21, List.count_append]; omega) h21_sc0)
    (l_allZero_of_count_le (fun w => by simp only [sc21, sc5, List.count_append]; omega) h21_sc0)
    hs1_r10 hs1_r1_bits.2 hs1_r20 hs1_r2_bits.2
  set s2 := run (OptSquare.makeR5Opt y0r y1 y2 y3 L.r5 sc5 (L.r1.headD 0) ((L.r1.drop 1).headD 0) (L.r2.headD 0) ((L.r2.drop 1).headD 0)) m5 s1
  have h5_pres_M : ∀ q ∈ M, s2.basis q = s1.basis q := fun q hq =>
    h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have h_c1 := hLw w; simp only [sc5, List.count_append] at h_c1 ⊢; omega) hq)
  have hs2_M : ∀ q ∈ M, s2.basis q = s0.basis q := fun q hq => (h5_pres_M q hq).trans (hs1_M q hq)
  have hy_s2 : regValue y0r s2.basis = W4_Toom4_Sem7a.y0rOf (regValue M s0.basis) ∧
      regValue y1 s2.basis = W4_Toom4_Sem7a.y1Of (regValue M s0.basis) ∧
      regValue y2 s2.basis = W4_Toom4_Sem7a.y2Of (regValue M s0.basis) ∧
      regValue y3 s2.basis = W4_Toom4_Sem7a.y3Of (regValue M s0.basis) :=
    ⟨(regValue_congr y0r _ _ (fun q hq => hs2_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv0,
     (regValue_congr y1 _ _ (fun q hq => hs2_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv1,
     (regValue_congr y2 _ _ (fun q hq => hs2_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv2,
     (regValue_congr y3 _ _ (fun q hq => hs2_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv3⟩
  have h5_pres_r1 : ∀ q ∈ L.r1, s2.basis q = s1.basis q := fun q hq =>
    h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc5, List.count_append]; omega) hq)
  have h5_pres_r2 : ∀ q ∈ L.r2, s2.basis q = s1.basis q := fun q hq =>
    h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc5, List.count_append]; omega) hq)
  have hs2_r5_bits := ECDSAAdd.Entrant.OptSquare.sq_low2_bits L.r5 s2.basis _ (by omega) h5_r5
  have hs2_r50 : s2.basis (L.r5.headD 0) = s2.basis (y3.headD 0) := by
    rw [hs2_r5_bits.1, h5_pres_M _ (l_count_mem_of_le hy30_cnt (by simp)), hs1_y30,
        regValue_congr y3 s1.basis s0.basis (fun q hq => hs1_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))]
    exact ECDSAAdd.Entrant.OptSquare.decide_mod2_r5 _ _ _ _
  have hs2_r10 : s2.basis (L.r1.headD 0) = !(s2.basis (y1.headD 0) ^^ s2.basis (y2.headD 0) ^^ s2.basis (y3.headD 0)) := by
    rw [h5_pres_r1 _ hr1_0m, h5_pres_M _ (l_count_mem_of_le hy10_cnt (by simp)),
        h5_pres_M _ (l_count_mem_of_le hy20_cnt (by simp)), h5_pres_M _ (l_count_mem_of_le hy30_cnt (by simp))]; exact hs1_r10
  have hs2_r11 : s2.basis ((L.r1.drop 1).headD 0) = false := (h5_pres_r1 _ hr1_1m).trans hs1_r1_bits.2
  have hs2_r20 : s2.basis (L.r2.headD 0) = !(s2.basis (y1.headD 0) ^^ s2.basis (y2.headD 0) ^^ s2.basis (y3.headD 0)) := by
    rw [h5_pres_r2 _ hr2_0m, h5_pres_M _ (l_count_mem_of_le hy10_cnt (by simp)),
        h5_pres_M _ (l_count_mem_of_le hy20_cnt (by simp)), h5_pres_M _ (l_count_mem_of_le hy30_cnt (by simp))]; exact hs1_r20
  have hs2_r21 : s2.basis ((L.r2.drop 1).headD 0) = false := (h5_pres_r2 _ hr2_1m).trans hs1_r2_bits.2
  have hnd6 : (y1 ++ y2 ++ y3 ++ L.r6Hi ++ sc6 ++
      [L.r5.headD 0, (L.r5.drop 1).headD 0, L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have _c0 := hMcnt w; have _c1 := hLw w; have _c5 := l_count_first2_le L.r5 (by omega) w
      have _c1' := l_count_first2_le L.r1 (by omega) w; have _c2 := l_count_first2_le L.r2 (by omega) w
      simp only [sc6, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at _c0 _c1 _c5 _c1' _c2 ⊢; omega)
  obtain ⟨hp6, h6_r6, h6_sc0, h6_fr⟩ := ECDSAAdd.Entrant.OptSquare.makeR6Opt_spec y1 y2 y3 L.r6Hi sc6
    (L.r5.headD 0) ((L.r5.drop 1).headD 0) (L.r1.headD 0) ((L.r1.drop 1).headD 0)
    (L.r2.headD 0) ((L.r2.drop 1).headD 0) hnd6 hy1 hy2 hy3 hr6
    (by simp only [sc6, List.length_append, hr0, hr3, hr4]; omega) s2 m6
    (l_allZero_of_count_le (fun w => by simp only [sc5, List.count_append]; omega) h5_sc0)
    (l_allZero_of_count_le (fun w => by simp only [sc5, sc6, List.count_append]; omega) h5_sc0)
    hs2_r50 hs2_r5_bits.2 hs2_r10 hs2_r11 hs2_r20 hs2_r21
  set s3 := run (OptSquare.makeR6Opt y1 y2 y3 L.r6Hi sc6 (L.r5.headD 0) ((L.r5.drop 1).headD 0)
    (L.r1.headD 0) ((L.r1.drop 1).headD 0) (L.r2.headD 0) ((L.r2.drop 1).headD 0)) m6 s2
  have h6_pres_M : ∀ q ∈ M, s3.basis q = s2.basis q := fun q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have h_c1 := hLw w; simp only [sc6, List.count_append] at h_c1 ⊢; omega) hq)
  have hs3_M : ∀ q ∈ M, s3.basis q = s0.basis q := fun q hq => (h6_pres_M q hq).trans (hs2_M q hq)
  have hy_s3 : regValue y0r s3.basis = W4_Toom4_Sem7a.y0rOf (regValue M s0.basis) ∧
      regValue y1 s3.basis = W4_Toom4_Sem7a.y1Of (regValue M s0.basis) ∧
      regValue y2 s3.basis = W4_Toom4_Sem7a.y2Of (regValue M s0.basis) ∧
      regValue y3 s3.basis = W4_Toom4_Sem7a.y3Of (regValue M s0.basis) :=
    ⟨(regValue_congr y0r _ _ (fun q hq => hs3_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv0,
     (regValue_congr y1 _ _ (fun q hq => hs3_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv1,
     (regValue_congr y2 _ _ (fun q hq => hs3_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv2,
     (regValue_congr y3 _ _ (fun q hq => hs3_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv3⟩
  have h6_pres_r5 : ∀ q ∈ L.r5, s3.basis q = s2.basis q := fun q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc6, List.count_append]; omega) hq)
  have h6_pres_r1 : ∀ q ∈ L.r1, s3.basis q = s2.basis q := fun q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc6, List.count_append]; omega) hq)
  have h6_pres_r2 : ∀ q ∈ L.r2, s3.basis q = s2.basis q := fun q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc6, List.count_append]; omega) hq)
  have hs3_r50 : s3.basis (L.r5.headD 0) = s3.basis (y3.headD 0) := by
    rw [h6_pres_r5 _ hr5_0m, h6_pres_M _ (l_count_mem_of_le hy30_cnt (by simp))]; exact hs2_r50
  have hs3_r51 : s3.basis ((L.r5.drop 1).headD 0) = false := (h6_pres_r5 _ hr5_1m).trans hs2_r5_bits.2
  have hs3_r10 : s3.basis (L.r1.headD 0) = !(s3.basis (y1.headD 0) ^^ s3.basis (y2.headD 0) ^^ s3.basis (y3.headD 0)) := by
    rw [h6_pres_r1 _ hr1_0m, h6_pres_M _ (l_count_mem_of_le hy10_cnt (by simp)),
        h6_pres_M _ (l_count_mem_of_le hy20_cnt (by simp)), h6_pres_M _ (l_count_mem_of_le hy30_cnt (by simp))]; exact hs2_r10
  have hs3_r11 : s3.basis ((L.r1.drop 1).headD 0) = false := (h6_pres_r1 _ hr1_1m).trans hs2_r11
  have hs3_r20 : s3.basis (L.r2.headD 0) = !(s3.basis (y1.headD 0) ^^ s3.basis (y2.headD 0) ^^ s3.basis (y3.headD 0)) := by
    rw [h6_pres_r2 _ hr2_0m, h6_pres_M _ (l_count_mem_of_le hy10_cnt (by simp)),
        h6_pres_M _ (l_count_mem_of_le hy20_cnt (by simp)), h6_pres_M _ (l_count_mem_of_le hy30_cnt (by simp))]; exact hs2_r20
  have hs3_r21 : s3.basis ((L.r2.drop 1).headD 0) = false := (h6_pres_r2 _ hr2_1m).trans hs2_r21
  have hnd34 : (y0r ++ y1 ++ y2 ++ y3 ++ L.r3 ++ L.r4 ++ sc34 ++
      [L.r5.headD 0, (L.r5.drop 1).headD 0, L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have _c0 := hMcnt w; have _c1 := hLw w; have _c5 := l_count_first2_le L.r5 (by omega) w
      have _c1' := l_count_first2_le L.r1 (by omega) w; have _c2 := l_count_first2_le L.r2 (by omega) w
      simp only [sc34, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at _c0 _c1 _c5 _c1' _c2 ⊢; omega)
  obtain ⟨hp34, h34_r3, h34_r4, h34_sc0, h34_fr⟩ := makeR34R34_spec y0r y1 y2 y3 L.r3 L.r4 sc34
    (L.r5.headD 0) ((L.r5.drop 1).headD 0) (L.r1.headD 0) ((L.r1.drop 1).headD 0)
    (L.r2.headD 0) ((L.r2.drop 1).headD 0) hnd34 hy0r hy1 hy2 hy3 hr3 hr4
    (by simp only [sc34, List.length_append, hr0]; omega) s3 m34
    (l_allZero_of_count_le (fun w => by simp only [sc6, List.count_append]; omega) h6_sc0)
    (l_allZero_of_count_le (fun w => by simp only [sc6, List.count_append]; omega) h6_sc0)
    (l_allZero_of_count_le (fun w => by simp only [sc6, sc34, List.count_append]; omega) h6_sc0)
    hs3_r50 hs3_r51 hs3_r10 hs3_r11 hs3_r20 hs3_r21
  set s4 := run (makeR34R34 y0r y1 y2 y3 L.r3 L.r4 sc34 (L.r5.headD 0) ((L.r5.drop 1).headD 0)
    (L.r1.headD 0) ((L.r1.drop 1).headD 0) (L.r2.headD 0) ((L.r2.drop 1).headD 0)) m34 s3
  have hs4_M : ∀ q ∈ M, s4.basis q = s0.basis q := fun q hq =>
    (h34_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have h_c1 := hLw w; simp only [sc34, List.count_append] at h_c1 ⊢; omega) hq)).trans (hs3_M q hq)
  have hy_s4 : regValue y0r s4.basis = W4_Toom4_Sem7a.y0rOf (regValue M s0.basis) :=
    (regValue_congr y0r _ _ (fun q hq => hs4_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv0
  have hnd0 : (y0r ++ L.r0Hi ++ pFree).Nodup := nodup_of_count_le_local hnd (fun w => by
    have _c0 := hMcnt w; have _c1 := hLw w; simp only [List.count_append] at _c0 _c1 ⊢; omega)
  obtain ⟨hp0s, h0_r0, _, h0_fr⟩ := directSquareMake_oddStripped_spec y0r L.r0Hi pFree hnd0 (by omega) (by omega) (by omega) s4 m0
    (l_allZero_of_count_le (fun w => by simp only [sc34, List.count_append]; omega) h34_sc0)
    (l_allZero_of_count_le (fun w => by simp only [sc34, List.count_append]; omega) h34_sc0)
  set s5 := run (directSquareMake y0r L.r0Hi true pFree).1 m0 s4
  have h0_pres_L : ∀ (sub : List Wire), (∀ w, sub.count w ≤ L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w + L.r5.count w + L.r6Hi.count w) →
      ∀ q ∈ sub, s5.basis q = s4.basis q := fun sub hle q hq =>
    h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hMcnt w; have := hLw w; have := hle w; simp only [List.count_append] at this ⊢; omega) hq)
  refine ⟨by rw [hp0s, hp34, hp6, hp5, hp21], ?_, ?_, ?_⟩
  · refine ⟨by rw [h0_r0, hy_s4, sq], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [regValue_congr L.r1 _ _ (fun q hq =>
        (((h0_pres_L L.r1 (fun w => by omega) q hq).trans
          (h34_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc34, List.count_append]; omega) hq))).trans
          (h6_pres_r1 q hq)).trans (h5_pres_r1 q hq)), h21_r1, hv0, hv1, hv2, hv3]; dsimp only [iv_r1, iv_y0]
    · rw [regValue_congr L.r2 _ _ (fun q hq =>
        (((h0_pres_L L.r2 (fun w => by omega) q hq).trans
          (h34_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc34, List.count_append]; omega) hq))).trans
          (h6_pres_r2 q hq)).trans (h5_pres_r2 q hq)), h21_r2, hv0, hv1, hv2, hv3]; dsimp only [iv_r2, iv_y0]
    · rw [hy_s3.1, hy_s3.2.1, hy_s3.2.2.1, hy_s3.2.2.2] at h34_r3
      exact ⟨by rw [h0_pres_L L.r3 (fun w => by omega) _ (headD_mem_of_pos L.r3 (by omega))]; exact h34_r3.1,
             by rw [h0_pres_L L.r3 (fun w => by omega) _ (headD_drop_mem L.r3 1 (by omega))]; exact h34_r3.2.1,
             by rw [h0_pres_L L.r3 (fun w => by omega) _ (headD_drop_mem L.r3 2 (by omega))]; exact h34_r3.2.2.1,
             by rw [regValue_congr (L.r3.drop 3) _ _ (fun q hq => h0_pres_L L.r3 (fun w => by omega) q (List.mem_of_mem_drop hq))]; exact h34_r3.2.2.2⟩
    · rw [hy_s3.1, hy_s3.2.1, hy_s3.2.2.1, hy_s3.2.2.2] at h34_r4
      exact ⟨by rw [h0_pres_L L.r4 (fun w => by omega) _ (headD_mem_of_pos L.r4 (by omega))]; exact h34_r4.1,
             by rw [h0_pres_L L.r4 (fun w => by omega) _ (headD_drop_mem L.r4 2 (by omega))]; exact h34_r4.2.1,
             by rw [regValue_congr (L.r4.drop 3) _ _ (fun q hq => h0_pres_L L.r4 (fun w => by omega) q (List.mem_of_mem_drop hq)),
                    h0_pres_L L.r4 (fun w => by omega) _ (headD_drop_mem L.r4 1 (by omega))]; exact h34_r4.2.2⟩
    · rw [regValue_congr L.r5 _ _ (fun q hq =>
        ((h0_pres_L L.r5 (fun w => by omega) q hq).trans
          (h34_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc34, List.count_append]; omega) hq))).trans
          (h6_pres_r5 q hq)), h5_r5, hy_s1.1, hy_s1.2.1, hy_s1.2.2.1, hy_s1.2.2.2]; dsimp only [iv_r5, iv_y0]
    · rw [regValue_congr L.r6Hi _ _ (fun q hq =>
        (h0_pres_L L.r6Hi (fun w => by omega) q hq).trans
          (h34_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc34, List.count_append]; omega) hq))),
        h6_r6, hy_s2.2.2.2]
  · intro q hq
    rw [h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [List.count_append]; omega) hq)]
    exact h34_sc0 q (List.mem_append_right _ hq)
  · intro q hq
    have hq_sub : ∀ sub : List Wire, (∀ w, sub.count w ≤ (W4_Toom4_Sem7a.leafRegsWires L ++ pFree).count w) → q ∉ sub :=
      fun sub hle hm => hq (l_count_mem_of_le hle hm)
    rw [h0_fr q (hq_sub L.r0Hi (fun w => by have := hLw w; simp only [List.count_append]; omega)),
        h34_fr q (hq_sub (L.r3 ++ L.r4 ++ sc34) (fun w => by have := hLw w; simp only [sc34, List.count_append]; omega)),
        h6_fr q (hq_sub (L.r6Hi ++ sc6) (fun w => by have := hLw w; simp only [sc6, List.count_append]; omega)),
        h5_fr q (hq_sub (L.r5 ++ sc5) (fun w => by have := hLw w; simp only [sc5, List.count_append]; omega)),
        h21_fr q (hq_sub (L.r1 ++ L.r2 ++ sc21) (fun w => by have := hLw w; simp only [sc21, List.count_append]; omega))]

theorem toom4LeavesClearR34_spec (M : List Wire) (L : LeafRegs) (pFree : Pool)
    (hnd : (M ++ W4_Toom4_Sem7a.leafRegsWires L ++ pFree).Nodup)
    (hM : M.length = 255) (hL : W4_Toom4_Sem7a.LeafRegsLen L) (hp : 85 ≤ pFree.length)
    (s0 : State) (m : List Bool)
    (hLv : LeafValuesR34 (W4_Toom4_Sem7a.y0rOf (regValue M s0.basis))
      (W4_Toom4_Sem7a.y1Of (regValue M s0.basis))
      (W4_Toom4_Sem7a.y2Of (regValue M s0.basis))
      (W4_Toom4_Sem7a.y3Of (regValue M s0.basis)) L s0.basis)
    (hp0 : AllZero pFree s0.basis) :
    let out := run (toom4LeavesClearR34 M L pFree) m s0
    out.phase = s0.phase ∧
    AllZero (W4_Toom4_Sem7a.leafRegsWires L ++ pFree) out.basis ∧
    ∀ q, q ∉ W4_Toom4_Sem7a.leafRegsWires L ++ pFree → out.basis q = s0.basis q := by
  unfold toom4LeavesClearR34; dsimp only
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6⟩ := hL
  obtain ⟨hLv0, hLv1, hLv2, hLv3, hLv4, hLv5, hLv6⟩ := hLv
  obtain ⟨hy0r, hy1, hy2, hy3, hMcnt, hv0, hv1, hv2, hv3, _, _⟩ := W4_Toom4_Sem7a.M_limbs_spec M hM s0.basis
  set y0r := slice M 0 63; set y1 := slice M 63 127; set y2 := slice M 127 191; set y3 := slice M 191 255
  set sc34 := L.r0Hi ++ pFree; set sc6 := L.r0Hi ++ L.r3 ++ L.r4 ++ pFree
  set sc5 := L.r0Hi ++ L.r3 ++ L.r4 ++ L.r6Hi ++ pFree
  set sc21 := L.r0Hi ++ L.r3 ++ L.r4 ++ L.r5 ++ L.r6Hi ++ pFree
  have hLw : ∀ w, (W4_Toom4_Sem7a.leafRegsWires L).count w =
      L.r0Hi.count w + L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w + L.r5.count w + L.r6Hi.count w := by
    intro w; simp only [W4_Toom4_Sem7a.leafRegsWires, List.count_append]
  have hy10_cnt : ∀ w, ([y1.headD 0] : List Wire).count w ≤ M.count w := fun w => by
    have h1 := l_count_headD_tail y1 (by omega) w; have h2 := hMcnt w; omega
  have hy20_cnt : ∀ w, ([y2.headD 0] : List Wire).count w ≤ M.count w := fun w => by
    have h1 := l_count_headD_tail y2 (by omega) w; have h2 := hMcnt w; omega
  have hy30_cnt : ∀ w, ([y3.headD 0] : List Wire).count w ≤ M.count w := fun w => by
    have h1 := l_count_headD_tail y3 (by omega) w; have h2 := hMcnt w; omega
  have hr1_0m := headD_mem_of_pos L.r1 (by omega); have hr1_1m := headD_drop_mem L.r1 1 (by omega)
  have hr2_0m := headD_mem_of_pos L.r2 (by omega); have hr2_1m := headD_drop_mem L.r2 1 (by omega)
  have hr5_0m := headD_mem_of_pos L.r5 (by omega); have hr5_1m := headD_drop_mem L.r5 1 (by omega)
  obtain ⟨m_pre3, m12, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨m_pre2, m5, hr⟩ := run_append2 _ _ m_pre3 s0; rw [hr]; clear hr
  obtain ⟨m_pre1, m6, hr⟩ := run_append2 _ _ m_pre2 s0; rw [hr]; clear hr
  obtain ⟨m0, m43, hr⟩ := run_append2 _ _ m_pre1 s0; rw [hr]; clear hr
  have hnd0 : (y0r ++ L.r0Hi ++ pFree).Nodup := nodup_of_count_le_local hnd (fun w => by
    have _c0 := hMcnt w; have _c1 := hLw w; simp only [List.count_append] at _c0 _c1 ⊢; omega)
  obtain ⟨hp0s, h0_r00, _, h0_fr⟩ := pairedClear_oddStripped_spec y0r L.r0Hi pFree hnd0 (by omega) (by omega) (by omega) s0 m0
    (by rw [hv0, sq]; exact hLv0) hp0
  set s1 := run (pairedClear y0r L.r0Hi true pFree).1 m0 s0
  have hs1_sc340 : AllZero sc34 s1.basis := fun q hq => by
    simp only [sc34, List.mem_append] at hq
    rcases hq with h | h
    · exact h0_r00 q h
    · rw [h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [List.count_append]; omega) h)]
      exact hp0 q h
  have hs1_M : ∀ q ∈ M, s1.basis q = s0.basis q := fun q hq =>
    h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [List.count_append]; omega) hq)
  have hy_s1 : regValue y0r s1.basis = W4_Toom4_Sem7a.y0rOf (regValue M s0.basis) ∧
      regValue y1 s1.basis = W4_Toom4_Sem7a.y1Of (regValue M s0.basis) ∧
      regValue y2 s1.basis = W4_Toom4_Sem7a.y2Of (regValue M s0.basis) ∧
      regValue y3 s1.basis = W4_Toom4_Sem7a.y3Of (regValue M s0.basis) :=
    ⟨(regValue_congr y0r _ _ (fun q hq => hs1_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv0,
     (regValue_congr y1 _ _ (fun q hq => hs1_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv1,
     (regValue_congr y2 _ _ (fun q hq => hs1_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv2,
     (regValue_congr y3 _ _ (fun q hq => hs1_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv3⟩
  have h0_pres_L : ∀ (sub : List Wire), (∀ w, sub.count w ≤ L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w + L.r5.count w + L.r6Hi.count w) →
      ∀ q ∈ sub, s1.basis q = s0.basis q := fun sub hle q hq =>
    h0_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hMcnt w; have := hLw w; have := hle w; simp only [List.count_append] at this ⊢; omega) hq)
  have hs1_y10 : s1.basis (y1.headD 0) = decide (regValue y1 s1.basis % 2 = 1) := by simpa using l_regValue_bit_at y1 s1.basis 0 (by omega)
  have hs1_y20 : s1.basis (y2.headD 0) = decide (regValue y2 s1.basis % 2 = 1) := by simpa using l_regValue_bit_at y2 s1.basis 0 (by omega)
  have hs1_y30 : s1.basis (y3.headD 0) = decide (regValue y3 s1.basis % 2 = 1) := by simpa using l_regValue_bit_at y3 s1.basis 0 (by omega)
  have hs1_r5_bits := ECDSAAdd.Entrant.OptSquare.sq_low2_bits L.r5 s1.basis _ (by omega) (by rw [regValue_congr L.r5 _ s0.basis (h0_pres_L L.r5 (fun w => by omega))]; exact hLv5)
  have hs1_r1_bits := ECDSAAdd.Entrant.OptSquare.sq_low2_bits L.r1 s1.basis _ (by omega) (by rw [regValue_congr L.r1 _ s0.basis (h0_pres_L L.r1 (fun w => by omega))]; exact hLv1)
  have hs1_r2_bits := ECDSAAdd.Entrant.OptSquare.sq_low2_bits L.r2 s1.basis _ (by omega) (by rw [regValue_congr L.r2 _ s0.basis (h0_pres_L L.r2 (fun w => by omega))]; exact hLv2)
  have hs1_r50 : s1.basis (L.r5.headD 0) = s1.basis (y3.headD 0) := by
    rw [hs1_r5_bits.1, hs1_y30, hy_s1.2.2.2]; exact ECDSAAdd.Entrant.OptSquare.decide_mod2_r5 _ _ _ _
  have hs1_r10 : s1.basis (L.r1.headD 0) = !(s1.basis (y1.headD 0) ^^ s1.basis (y2.headD 0) ^^ s1.basis (y3.headD 0)) := by
    rw [hs1_r1_bits.1, hs1_y10, hs1_y20, hs1_y30, hy_s1.2.1, hy_s1.2.2.1, hy_s1.2.2.2]; exact ECDSAAdd.Entrant.OptSquare.decide_mod2_odd_sum3 _ _ _ _
  have hs1_r20 : s1.basis (L.r2.headD 0) = !(s1.basis (y1.headD 0) ^^ s1.basis (y2.headD 0) ^^ s1.basis (y3.headD 0)) := by
    rw [hs1_r2_bits.1, hs1_y10, hs1_y20, hs1_y30, hy_s1.2.1, hy_s1.2.2.1, hy_s1.2.2.2]; exact ECDSAAdd.Entrant.OptSquare.decide_mod2_natAbs_sub _ _ _ _
  have hnd34 : (y0r ++ y1 ++ y2 ++ y3 ++ L.r3 ++ L.r4 ++ sc34 ++
      [L.r5.headD 0, (L.r5.drop 1).headD 0, L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have _c0 := hMcnt w; have _c1 := hLw w; have _c5 := l_count_first2_le L.r5 (by omega) w
      have _c1' := l_count_first2_le L.r1 (by omega) w; have _c2 := l_count_first2_le L.r2 (by omega) w
      simp only [sc34, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at _c0 _c1 _c5 _c1' _c2 ⊢; omega)
  obtain ⟨hp43, h43_r30, h43_r40, h43_sc0, h43_fr⟩ := clearR43R34_spec y0r y1 y2 y3 L.r3 L.r4 sc34
    (L.r5.headD 0) ((L.r5.drop 1).headD 0) (L.r1.headD 0) ((L.r1.drop 1).headD 0)
    (L.r2.headD 0) ((L.r2.drop 1).headD 0) hnd34 hy0r hy1 hy2 hy3 hr3 hr4
    (by simp only [sc34, List.length_append, hr0]; omega) s1 m43
    ⟨by rw [h0_pres_L L.r3 (fun w => by omega) _ (headD_mem_of_pos L.r3 (by omega))]; exact hLv3.1,
     by rw [h0_pres_L L.r3 (fun w => by omega) _ (headD_drop_mem L.r3 1 (by omega))]; exact hLv3.2.1,
     by rw [h0_pres_L L.r3 (fun w => by omega) _ (headD_drop_mem L.r3 2 (by omega))]; exact hLv3.2.2.1,
     by rw [regValue_congr (L.r3.drop 3) _ s0.basis (fun q hq => h0_pres_L L.r3 (fun w => by omega) q (List.mem_of_mem_drop hq)),
            hy_s1.1, hy_s1.2.1, hy_s1.2.2.1, hy_s1.2.2.2]; exact hLv3.2.2.2⟩
    ⟨by rw [h0_pres_L L.r4 (fun w => by omega) _ (headD_mem_of_pos L.r4 (by omega))]; exact hLv4.1,
     by rw [h0_pres_L L.r4 (fun w => by omega) _ (headD_drop_mem L.r4 2 (by omega))]; exact hLv4.2.1,
     by rw [regValue_congr (L.r4.drop 3) _ s0.basis (fun q hq => h0_pres_L L.r4 (fun w => by omega) q (List.mem_of_mem_drop hq)),
            h0_pres_L L.r4 (fun w => by omega) _ (headD_drop_mem L.r4 1 (by omega)),
            hy_s1.1, hy_s1.2.1, hy_s1.2.2.1, hy_s1.2.2.2]; exact hLv4.2.2⟩
    hs1_sc340 hs1_r50 hs1_r5_bits.2 hs1_r10 hs1_r1_bits.2 hs1_r20 hs1_r2_bits.2
  set s2 := run (clearR43R34 y0r y1 y2 y3 L.r3 L.r4 sc34 (L.r5.headD 0) ((L.r5.drop 1).headD 0)
    (L.r1.headD 0) ((L.r1.drop 1).headD 0) (L.r2.headD 0) ((L.r2.drop 1).headD 0)) m43 s1
  have hs2_sc60 : AllZero sc6 s2.basis := fun q hq => by
    simp only [sc6, List.mem_append] at hq
    rcases hq with ((h | h) | h) | h
    · exact h43_sc0 q (List.mem_append_left _ h)
    · exact h43_r30 q h
    · exact h43_r40 q h
    · exact h43_sc0 q (List.mem_append_right _ h)
  have h43_pres_M : ∀ q ∈ M, s2.basis q = s1.basis q := fun q hq =>
    h43_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc34, List.count_append]; omega) hq)
  have hs2_M : ∀ q ∈ M, s2.basis q = s0.basis q := fun q hq => (h43_pres_M q hq).trans (hs1_M q hq)
  have hy_s2 : regValue y0r s2.basis = W4_Toom4_Sem7a.y0rOf (regValue M s0.basis) ∧
      regValue y1 s2.basis = W4_Toom4_Sem7a.y1Of (regValue M s0.basis) ∧
      regValue y2 s2.basis = W4_Toom4_Sem7a.y2Of (regValue M s0.basis) ∧
      regValue y3 s2.basis = W4_Toom4_Sem7a.y3Of (regValue M s0.basis) :=
    ⟨(regValue_congr y0r _ _ (fun q hq => hs2_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv0,
     (regValue_congr y1 _ _ (fun q hq => hs2_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv1,
     (regValue_congr y2 _ _ (fun q hq => hs2_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv2,
     (regValue_congr y3 _ _ (fun q hq => hs2_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv3⟩
  have h43_pres_r5 : ∀ q ∈ L.r5, s2.basis q = s1.basis q := fun q hq =>
    h43_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc34, List.count_append]; omega) hq)
  have h43_pres_r1 : ∀ q ∈ L.r1, s2.basis q = s1.basis q := fun q hq =>
    h43_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc34, List.count_append]; omega) hq)
  have h43_pres_r2 : ∀ q ∈ L.r2, s2.basis q = s1.basis q := fun q hq =>
    h43_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc34, List.count_append]; omega) hq)
  have hs2_r50 : s2.basis (L.r5.headD 0) = s2.basis (y3.headD 0) := by
    rw [h43_pres_r5 _ hr5_0m, h43_pres_M _ (l_count_mem_of_le hy30_cnt (by simp))]; exact hs1_r50
  have hs2_r51 : s2.basis ((L.r5.drop 1).headD 0) = false := (h43_pres_r5 _ hr5_1m).trans hs1_r5_bits.2
  have hs2_r10 : s2.basis (L.r1.headD 0) = !(s2.basis (y1.headD 0) ^^ s2.basis (y2.headD 0) ^^ s2.basis (y3.headD 0)) := by
    rw [h43_pres_r1 _ hr1_0m, h43_pres_M _ (l_count_mem_of_le hy10_cnt (by simp)),
        h43_pres_M _ (l_count_mem_of_le hy20_cnt (by simp)), h43_pres_M _ (l_count_mem_of_le hy30_cnt (by simp))]; exact hs1_r10
  have hs2_r11 : s2.basis ((L.r1.drop 1).headD 0) = false := (h43_pres_r1 _ hr1_1m).trans hs1_r1_bits.2
  have hs2_r20 : s2.basis (L.r2.headD 0) = !(s2.basis (y1.headD 0) ^^ s2.basis (y2.headD 0) ^^ s2.basis (y3.headD 0)) := by
    rw [h43_pres_r2 _ hr2_0m, h43_pres_M _ (l_count_mem_of_le hy10_cnt (by simp)),
        h43_pres_M _ (l_count_mem_of_le hy20_cnt (by simp)), h43_pres_M _ (l_count_mem_of_le hy30_cnt (by simp))]; exact hs1_r20
  have hs2_r21 : s2.basis ((L.r2.drop 1).headD 0) = false := (h43_pres_r2 _ hr2_1m).trans hs1_r2_bits.2
  have hnd6 : (y1 ++ y2 ++ y3 ++ L.r6Hi ++ sc6 ++
      [L.r5.headD 0, (L.r5.drop 1).headD 0, L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have _c0 := hMcnt w; have _c1 := hLw w; have _c5 := l_count_first2_le L.r5 (by omega) w
      have _c1' := l_count_first2_le L.r1 (by omega) w; have _c2 := l_count_first2_le L.r2 (by omega) w
      simp only [sc6, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at _c0 _c1 _c5 _c1' _c2 ⊢; omega)
  obtain ⟨hp6, h6_r60, h6_sc0, h6_fr⟩ := ECDSAAdd.Entrant.OptSquare.clearR6Opt_spec y1 y2 y3 L.r6Hi sc6
    (L.r5.headD 0) ((L.r5.drop 1).headD 0) (L.r1.headD 0) ((L.r1.drop 1).headD 0)
    (L.r2.headD 0) ((L.r2.drop 1).headD 0) hnd6 hy1 hy2 hy3 hr6
    (by simp only [sc6, List.length_append, hr0, hr3, hr4]; omega) s2 m6
    (by rw [regValue_congr L.r6Hi _ s0.basis (fun q hq =>
          (h43_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc34, List.count_append]; omega) hq)).trans
          (h0_pres_L L.r6Hi (fun w => by omega) q hq)), hy_s2.2.2.2]; exact hLv6)
    hs2_sc60 hs2_r50 hs2_r51 hs2_r10 hs2_r11 hs2_r20 hs2_r21
  set s3 := run (OptSquare.clearR6Opt y1 y2 y3 L.r6Hi sc6 (L.r5.headD 0) ((L.r5.drop 1).headD 0)
    (L.r1.headD 0) ((L.r1.drop 1).headD 0) (L.r2.headD 0) ((L.r2.drop 1).headD 0)) m6 s2
  have hs3_sc50 : AllZero sc5 s3.basis := fun q hq => by
    simp only [sc5, List.mem_append] at hq
    rcases hq with (((h | h) | h) | h) | h
    · exact h6_sc0 q (by simp [sc6, h])
    · exact h6_sc0 q (by simp [sc6, h])
    · exact h6_sc0 q (by simp [sc6, h])
    · exact h6_r60 q h
    · exact h6_sc0 q (by simp [sc6, h])
  have h6_pres_M : ∀ q ∈ M, s3.basis q = s2.basis q := fun q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc6, List.count_append]; omega) hq)
  have hs3_M : ∀ q ∈ M, s3.basis q = s0.basis q := fun q hq => (h6_pres_M q hq).trans (hs2_M q hq)
  have hy_s3 : regValue y0r s3.basis = W4_Toom4_Sem7a.y0rOf (regValue M s0.basis) ∧
      regValue y1 s3.basis = W4_Toom4_Sem7a.y1Of (regValue M s0.basis) ∧
      regValue y2 s3.basis = W4_Toom4_Sem7a.y2Of (regValue M s0.basis) ∧
      regValue y3 s3.basis = W4_Toom4_Sem7a.y3Of (regValue M s0.basis) :=
    ⟨(regValue_congr y0r _ _ (fun q hq => hs3_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv0,
     (regValue_congr y1 _ _ (fun q hq => hs3_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv1,
     (regValue_congr y2 _ _ (fun q hq => hs3_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv2,
     (regValue_congr y3 _ _ (fun q hq => hs3_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv3⟩
  have h6_pres_r5 : ∀ q ∈ L.r5, s3.basis q = s2.basis q := fun q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc6, List.count_append]; omega) hq)
  have h6_pres_r1 : ∀ q ∈ L.r1, s3.basis q = s2.basis q := fun q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc6, List.count_append]; omega) hq)
  have h6_pres_r2 : ∀ q ∈ L.r2, s3.basis q = s2.basis q := fun q hq =>
    h6_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc6, List.count_append]; omega) hq)
  have hs3_r10 : s3.basis (L.r1.headD 0) = !(s3.basis (y1.headD 0) ^^ s3.basis (y2.headD 0) ^^ s3.basis (y3.headD 0)) := by
    rw [h6_pres_r1 _ hr1_0m, h6_pres_M _ (l_count_mem_of_le hy10_cnt (by simp)),
        h6_pres_M _ (l_count_mem_of_le hy20_cnt (by simp)), h6_pres_M _ (l_count_mem_of_le hy30_cnt (by simp))]; exact hs2_r10
  have hs3_r11 : s3.basis ((L.r1.drop 1).headD 0) = false := (h6_pres_r1 _ hr1_1m).trans hs2_r11
  have hs3_r20 : s3.basis (L.r2.headD 0) = !(s3.basis (y1.headD 0) ^^ s3.basis (y2.headD 0) ^^ s3.basis (y3.headD 0)) := by
    rw [h6_pres_r2 _ hr2_0m, h6_pres_M _ (l_count_mem_of_le hy10_cnt (by simp)),
        h6_pres_M _ (l_count_mem_of_le hy20_cnt (by simp)), h6_pres_M _ (l_count_mem_of_le hy30_cnt (by simp))]; exact hs2_r20
  have hs3_r21 : s3.basis ((L.r2.drop 1).headD 0) = false := (h6_pres_r2 _ hr2_1m).trans hs2_r21
  have hnd5 : (y0r ++ y1 ++ y2 ++ y3 ++ L.r5 ++ sc5 ++
      [L.r1.headD 0, (L.r1.drop 1).headD 0, L.r2.headD 0, (L.r2.drop 1).headD 0]).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have _c0 := hMcnt w; have _c1 := hLw w; have _c1' := l_count_first2_le L.r1 (by omega) w; have _c2 := l_count_first2_le L.r2 (by omega) w
      simp only [sc5, List.count_append, W4_Toom4_Square.count_cons_eq, List.count_nil] at _c0 _c1 _c1' _c2 ⊢; omega)
  obtain ⟨hp5, h5_r50, h5_sc0, h5_fr⟩ := ECDSAAdd.Entrant.OptSquare.clearR5Opt_spec y0r y1 y2 y3 L.r5 sc5
    (L.r1.headD 0) ((L.r1.drop 1).headD 0) (L.r2.headD 0) ((L.r2.drop 1).headD 0) hnd5 hy0r hy1 hy2 hy3 hr5
    (by simp only [sc5, List.length_append, hr0, hr3, hr4, hr6]; omega) s3 m5
    (by rw [regValue_congr L.r5 _ s0.basis (fun q hq => ((h6_pres_r5 q hq).trans (h43_pres_r5 q hq)).trans (h0_pres_L L.r5 (fun w => by omega) q hq)),
            hy_s3.1, hy_s3.2.1, hy_s3.2.2.1, hy_s3.2.2.2]; exact hLv5)
    hs3_sc50 hs3_r10 hs3_r11 hs3_r20 hs3_r21
  set s4 := run (OptSquare.clearR5Opt y0r y1 y2 y3 L.r5 sc5 (L.r1.headD 0) ((L.r1.drop 1).headD 0) (L.r2.headD 0) ((L.r2.drop 1).headD 0)) m5 s3
  have hs4_sc210 : AllZero sc21 s4.basis := fun q hq => by
    simp only [sc21, List.mem_append] at hq
    rcases hq with ((((h | h) | h) | h) | h) | h
    · exact h5_sc0 q (by simp [sc5, h])
    · exact h5_sc0 q (by simp [sc5, h])
    · exact h5_sc0 q (by simp [sc5, h])
    · exact h5_r50 q h
    · exact h5_sc0 q (by simp [sc5, h])
    · exact h5_sc0 q (by simp [sc5, h])
  have hs4_M : ∀ q ∈ M, s4.basis q = s0.basis q := fun q hq =>
    (h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc5, List.count_append]; omega) hq)).trans (hs3_M q hq)
  have hy_s4 : regValue y0r s4.basis = W4_Toom4_Sem7a.y0rOf (regValue M s0.basis) ∧
      regValue y1 s4.basis = W4_Toom4_Sem7a.y1Of (regValue M s0.basis) ∧
      regValue y2 s4.basis = W4_Toom4_Sem7a.y2Of (regValue M s0.basis) ∧
      regValue y3 s4.basis = W4_Toom4_Sem7a.y3Of (regValue M s0.basis) :=
    ⟨(regValue_congr y0r _ _ (fun q hq => hs4_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv0,
     (regValue_congr y1 _ _ (fun q hq => hs4_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv1,
     (regValue_congr y2 _ _ (fun q hq => hs4_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv2,
     (regValue_congr y3 _ _ (fun q hq => hs4_M q (l_count_mem_of_le (fun w => by have := hMcnt w; omega) hq))).trans hv3⟩
  have hnd21 : (y0r ++ y1 ++ y2 ++ y3 ++ L.r1 ++ L.r2 ++ sc21).Nodup := nodup_of_count_le_local hnd (fun w => by
    have _c0 := hMcnt w; have _c1 := hLw w; simp only [sc21, List.count_append] at _c0 _c1 ⊢; omega)
  have h5_pres_r1 : ∀ q ∈ L.r1, s4.basis q = s0.basis q := fun q hq =>
    (((h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc5, List.count_append]; omega) hq)).trans
      (h6_pres_r1 q hq)).trans (h43_pres_r1 q hq)).trans (h0_pres_L L.r1 (fun w => by omega) q hq)
  have h5_pres_r2 : ∀ q ∈ L.r2, s4.basis q = s0.basis q := fun q hq =>
    (((h5_fr q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have := hLw w; simp only [sc5, List.count_append]; omega) hq)).trans
      (h6_pres_r2 q hq)).trans (h43_pres_r2 q hq)).trans (h0_pres_L L.r2 (fun w => by omega) q hq)
  obtain ⟨hp12, h12_r10, h12_r20, h12_sc0, h12_fr⟩ := ECDSAAdd.Entrant.OptSquare.clearR12Opt_spec y0r y1 y2 y3 L.r1 L.r2 sc21 hnd21 hy0r hy1 hy2 hy3 hr1 hr2
    (by simp only [sc21, List.length_append, hr0, hr3, hr4, hr5, hr6]; omega) s4 m12
    (by rw [regValue_congr L.r1 _ s0.basis h5_pres_r1, hy_s4.1, hy_s4.2.1, hy_s4.2.2.1, hy_s4.2.2.2]; exact hLv1)
    (by rw [regValue_congr L.r2 _ s0.basis h5_pres_r2, hy_s4.1, hy_s4.2.1, hy_s4.2.2.1, hy_s4.2.2.2]; exact hLv2)
    hs4_sc210
  refine ⟨by rw [hp12, hp5, hp6, hp43, hp0s], fun q hq => ?_, fun q hq => ?_⟩
  · have hqm : q ∈ L.r1 ++ L.r2 ++ sc21 :=
      l_count_mem_of_le (fun w => by have := hLw w; simp only [sc21, List.count_append]; omega) hq
    simp only [List.mem_append] at hqm
    rcases hqm with (h | h) | h
    · exact h12_r10 q h
    · exact h12_r20 q h
    · exact h12_sc0 q h
  · have hq_sub : ∀ sub : List Wire, (∀ w, sub.count w ≤ (W4_Toom4_Sem7a.leafRegsWires L ++ pFree).count w) → q ∉ sub :=
      fun sub hle hm => hq (l_count_mem_of_le hle hm)
    rw [h12_fr q (hq_sub (L.r1 ++ L.r2 ++ sc21) (fun w => by have := hLw w; simp only [sc21, List.count_append]; omega)),
        h5_fr q (hq_sub (L.r5 ++ sc5) (fun w => by have := hLw w; simp only [sc5, List.count_append]; omega)),
        h6_fr q (hq_sub (L.r6Hi ++ sc6) (fun w => by have := hLw w; simp only [sc6, List.count_append]; omega)),
        h43_fr q (hq_sub (L.r3 ++ L.r4 ++ sc34) (fun w => by have := hLw w; simp only [sc34, List.count_append]; omega)),
        h0_fr q (hq_sub L.r0Hi (fun w => by have := hLw w; simp only [List.count_append]; omega))]

end LeavesProofs

end ECDSAAdd.Entrant.OptSquareR34
