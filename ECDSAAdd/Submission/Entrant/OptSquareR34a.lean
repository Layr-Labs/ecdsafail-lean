import ECDSAAdd.Submission.Entrant.MainT4

-- ===== Consolidated OptSquareR34Part4 =====
section Consolidated_OptSquareR34Part4

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OptSquareR34

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic ECDSAAdd.Entrant
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7 W4_Toom4_Sem7a


/-! ## 2d. Interpolation R34 Semantic Proofs (`toom4InterpFwdR34_spec`, `toom4InterpRevR34_spec`) -/

section InterpR34Sem

attribute [local irreducible]
  alloc alloc1 alloc2 alloc3 release release1
  grow shrinkTop rshiftRelease lshiftAlloc
  addKBC addKBCRev subKBC subKBCRev rsubKBC rsubKBCRev
  exactDiv3KBC exactMul3KBC exactDiv9KBC exactMul9KBC exactDiv15KBC exactMul15KBC
  ECDSAAdd.run

theorem regValue_drop_take_split (r : List Wire) (k : Nat) (b : BasisState) :
    regValue r b = regValue (r.take k) b + 2 ^ k * regValue (r.drop k) b := by
  by_cases h : k ≤ r.length
  · conv_lhs => rw [← List.take_append_drop k r]
    rw [regValue_append_eq, List.length_take, Nat.min_eq_left h]
  · rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega), regValue_nil_eq, Nat.mul_zero, Nat.add_zero]

private theorem top_bit_eq (r : List Wire) (n : Nat) (hl : r.length = n + 1) (b : BasisState) :
    (b ((r.drop n).headD 0)).toNat = regValue r b / 2 ^ n := by
  rw [regValue_drop_take_split r n b,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos n),
      Nat.div_eq_of_lt (by have := regValue_lt (r.take n) b; rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this),
      Nat.zero_add]
  have hd : (r.drop n).length = 1 := by simp [hl]
  rcases he : r.drop n with _ | ⟨a, _ | ⟨c, t⟩⟩ <;> simp [he] at hd ⊢
  cases b a <;> rfl

private theorem top2_bits_eq (r : List Wire) (n : Nat) (hl : r.length = n + 2) (b : BasisState) :
    (b ((r.drop n).headD 0)).toNat = (regValue r b / 2 ^ n) % 2 ∧
    (b ((r.drop (n + 1)).headD 0)).toNat = regValue r b / 2 ^ (n + 1) := by
  have hd : (r.drop n).length = 2 := by simp [hl]
  rcases he : r.drop n with _ | ⟨a, _ | ⟨c, _ | ⟨d, t⟩⟩⟩ <;> simp [he] at hd
  have hdrop1 : r.drop (n + 1) = [c] := by
    have : r.drop (n + 1) = (r.drop n).drop 1 := by rw [List.drop_drop]
    rw [this, he]; rfl
  rw [hdrop1]; dsimp only [List.headD_cons]
  have hv : regValue (r.drop n) b = (b a).toNat + 2 * (b c).toNat := by
    rw [he, regValue_cons_eq, regValue_cons_eq, regValue_nil_eq]; simp
  rw [regValue_drop_eq] at hv
  have h1 : (b a).toNat < 2 := by cases b a <;> decide
  have h2 : (b c).toNat < 2 := by cases b c <;> decide
  constructor
  · omega
  · rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hv]; omega

private theorem perm_len_k_r34 {ks : List BankEntry} {p1 p0 : Pool}
    (hp : List.Perm (keptWires ks ++ p1) p0) : ks.length + p1.length = p0.length := by
  have h := hp.length_eq; rw [List.length_append, keptWires, List.length_map] at h; exact h

theorem perm_len_kr_r34 {p1 p0 : Pool} {ks : List BankEntry}
    (hp : List.Perm p1 (keptWires ks ++ p0)) : p1.length = ks.length + p0.length := by
  have h := hp.length_eq; rw [List.length_append, keptWires, List.length_map] at h; exact h

private theorem run_X_spec_r34 (w : Wire) (s : State) (m : List Bool) :
    (run [.X w] m s).phase = s.phase ∧
    (run [.X w] m s).basis w = !s.basis w ∧
    ∀ q, q ≠ w → (run [.X w] m s).basis q = s.basis q := by
  simp only [run, List.take_nil, List.drop_nil, writeBit_self]
  exact ⟨trivial, trivial, fun q hq => writeBit_of_ne _ _ hq⟩

private theorem run_X_sandwich_spec (w : Wire) (p : Program) (s : State) (m : List Bool) :
    let m0 := m.take (measurementCount p)
    let s1 := run [.X w] [] s
    let s2 := run p m0 s1
    let s3 := run [.X w] [] s2
    run ([.X w] ++ p ++ [.X w]) m s = s3 := by
  intro m0 s1 s2 s3
  have hm : measurementCount [.X w] = 0 := rfl
  rw [List.append_assoc, run_append, run_append]
  simp only [hm, List.take_zero, List.drop_zero]
  rw [← run_take [.X w] (m.drop (measurementCount p))]
  simp only [hm, List.take_zero]
  rfl

private theorem neg_r4_133_val {y0r y1 y2 y3 : Nat} {r4 : List Wire} {b : BasisState}
    (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (hr4 : r4.length = 135) (h : NegR4Val y0r y1 y2 y3 r4 b) :
    regValue (r4.drop 3 ++ [(r4.drop 1).headD 0]) b = ivR34_nr4 y0r y1 y2 y3 := by
  have hdl : (r4.drop 3).length = 132 := by simp [hr4]
  have hr4_lt : iv_r4 y0r y1 y2 y3 / 8 < 2 ^ 132 := by
    have h1 : (iv_y0 y0r : Int) + 4 * y2 < 5 * 2 ^ 64 := by unfold iv_y0; omega
    have h2 : 2 * (y1 : Int) + 8 * y3 < 10 * 2 ^ 64 := by omega
    have hab : |(iv_y0 y0r : Int) + 4 * y2 - 2 * (y1 + 4 * y3)| < 10 * 2 ^ 64 := abs_lt.mpr ⟨by omega, by omega⟩
    have h3 : iv_r4 y0r y1 y2 y3 < 2 ^ 135 := by
      unfold iv_r4; zify; nlinarith [abs_nonneg ((iv_y0 y0r : Int) + 4 * y2 - 2 * (y1 + 4 * y3))]
    omega
  have hlt3 : regValue (r4.drop 3) b < 2 ^ 132 := by
    have := regValue_lt (r4.drop 3) b; rw [hdl] at this; exact this
  rw [regValue_append_eq, hdl, regValue_cons_eq, regValue_nil_eq, Nat.mul_zero, Nat.add_zero]
  have hs := h.2.2
  unfold ivR34_nr4
  generalize hq : iv_r4 y0r y1 y2 y3 / 8 = q at hr4_lt hs ⊢
  by_cases h0 : q = 0
  · rw [h0] at hs ⊢; simp only [Nat.sub_zero, Nat.mod_self]
    cases hb : b ((r4.drop 1).headD 0) <;> (rw [hb] at hs; simp [OptSquareCore.b2n] at hs ⊢; omega)
  · rw [Nat.mod_eq_of_lt (by omega)]
    cases hb : b ((r4.drop 1).headD 0) <;> (rw [hb] at hs; simp [OptSquareCore.b2n] at hs ⊢; omega)

private theorem regValue_r0_full_r34 {w1 z1 z2 : Wire} {r0Hi : List Wire} {b : BasisState} {y0r : Nat}
    (hy0r : y0r < 2 ^ 63) (hw1 : b w1 = true) (hz1 : b z1 = false) (hz2 : b z2 = false)
    (hr0 : regValue r0Hi b = (y0r * y0r + y0r) / 2) :
    regValue (w1 :: z1 :: z2 :: r0Hi) b = iv_c0 y0r := by
  rw [regValue_cons_eq, regValue_cons_eq, regValue_cons_eq, hw1, hz1, hz2, hr0]
  have hc0e := (W4_Toom4_L2.interpL2_arith y0r 0 0 0 hy0r (by decide) (by decide) (by decide)).c0e
  simp only [Bool.toNat_true, Bool.toNat_false] at *; omega

private theorem subKBC_r0_wrap_spec (w1 z1 z2 : Wire) (r0Hi B : List Wire) (pool : Pool)
    (hnd : (w1 :: z1 :: z2 :: r0Hi ++ B ++ pool).Nodup)
    (hB : 1 ≤ B.length) (hAB : r0Hi.length + 3 ≤ B.length) (hcap : B.length ≤ kbcCap pool.length)
    (y0r : Nat) (hy0r : y0r < 2 ^ 63) (s : State) (m : List Bool)
    (hw1 : s.basis w1 = false) (hz1 : s.basis z1 = false) (hz2 : s.basis z2 = false)
    (hr0 : regValue r0Hi s.basis = (y0r * y0r + y0r) / 2) (hp0 : AllZero pool s.basis) :
    let res := subKBC (w1 :: z1 :: z2 :: r0Hi) B none none pool
    let out := run ([.X w1] ++ res.1 ++ [.X w1]) m s
    out.phase = s.phase ∧
    regValue B out.basis = (regValue B s.basis + 2 ^ B.length - iv_c0 y0r) % 2 ^ B.length ∧
    SubKbcKept (iv_c0 y0r) (regValue B s.basis) false res.2.1 out.basis ∧
    KbcLayout 0 B.length res.2.2.length res.2.1 ∧
    List.Perm (keptWires res.2.1 ++ res.2.2) pool ∧
    ∀ q, q ∉ B ++ keptWires res.2.1 → out.basis q = s.basis q := by
  dsimp only
  have h1 := run_X_spec_r34 w1 s []
  set s1 := run [.X w1] [] s
  have hnd' : ((w1 :: z1 :: z2 :: r0Hi) ++ B ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ pool).Nodup := by
    simpa [W4_Toom4_Sem.optL, List.append_assoc] using hnd
  have hw1_not : w1 ∉ B ++ keptWires (subKBC (w1 :: z1 :: z2 :: r0Hi) B none none pool).2.1 := by
    have hp := subKBC_pool_perm (w1 :: z1 :: z2 :: r0Hi) B none none pool hnd' hB (by simp; omega) hcap
    intro hm
    exact W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hp.2.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) (by simp : w1 ∈ [w1]) hm
  have hBv1 : regValue B s1.basis = regValue B s.basis :=
    regValue_congr B _ _ fun w hw => h1.2.2 w (fun he => hw1_not (by subst he; exact List.mem_append_left _ hw))
  have hA1 : regValue (w1 :: z1 :: z2 :: r0Hi) s1.basis = iv_c0 y0r := by
    have hnd_s : (w1 :: z1 :: z2 :: r0Hi).Nodup := nodup_of_count_le_local hnd fun u => by simp only [List.count_append, List.count_cons]; clear * -; omega
    rw [List.nodup_cons] at hnd_s
    have hz1' : s1.basis z1 = false := by rw [h1.2.2 z1 (fun he => hnd_s.1 (by subst he; simp)), hz1]
    have hz2' : s1.basis z2 = false := by rw [h1.2.2 z2 (fun he => hnd_s.1 (by subst he; simp)), hz2]
    have hr0' : regValue r0Hi s1.basis = (y0r * y0r + y0r) / 2 :=
      (regValue_congr r0Hi _ _ fun w hw => h1.2.2 w (fun he => hnd_s.1 (by subst he; simp [hw]))).trans hr0
    exact regValue_r0_full_r34 hy0r (by rw [h1.2.1, hw1]; rfl) hz1' hz2' hr0'
  have hp1_0 : AllZero pool s1.basis := fun w hw => by
    rw [h1.2.2 w (fun he => by rw [he] at hw; exact W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) (by simp : w1 ∈ [w1]) hw)]
    exact hp0 w hw
  have hm := run_X_sandwich_spec w1 (subKBC (w1 :: z1 :: z2 :: r0Hi) B none none pool).1 s m
  set m0 := m.take (measurementCount (subKBC (w1 :: z1 :: z2 :: r0Hi) B none none pool).1)
  have ho := subKBC_spec (w1 :: z1 :: z2 :: r0Hi) B none none pool hnd' hB (by simp; omega) hcap s1 m0 hp1_0
  set s2 := run (subKBC (w1 :: z1 :: z2 :: r0Hi) B none none pool).1 m0 s1
  have h3 := run_X_spec_r34 w1 s2 []
  rw [hm]
  refine ⟨by rw [h3.1, ho.1, h1.1], ?_, ?_, ho.2.2.2.2.1, ho.2.2.2.2.2.1, ?_⟩
  · rw [regValue_congr B _ _ (fun w hw => h3.2.2 w (fun he => hw1_not (by subst he; exact List.mem_append_left _ hw))), ho.2.1, hBv1, hA1, optBit_none, Bool.toNat_false, Nat.add_zero]
  · simpa only [hBv1, hA1, optBit_none] using ho.2.2.2.1.congr (fun w hw => h3.2.2 w (fun he => hw1_not (by subst he; exact List.mem_append_right _ hw)))
  · intro q hq
    by_cases hqw : q = w1
    · subst hqw; rw [h3.2.1, ho.2.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL] using hq), h1.2.1, Bool.not_not]
    · rw [h3.2.2 q hqw, ho.2.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL] using hq), h1.2.2 q hqw]

theorem subKBCRev_r0_wrap_spec (w1 z1 z2 : Wire) (r0Hi B : List Wire) (kept : List BankEntry) (pool : Pool)
    (hnd : (w1 :: z1 :: z2 :: r0Hi ++ B ++ keptWires kept ++ pool).Nodup)
    (hB : 1 ≤ B.length) (hAB : r0Hi.length + 3 ≤ B.length)
    (avMin : Nat) (hlay : KbcLayout 0 B.length avMin kept) (hav : avMin ≤ pool.length)
    (y0r b0 : Nat) (hy0r : y0r < 2 ^ 63) (hb0 : b0 < 2 ^ B.length) (s : State) (m : List Bool)
    (hw1 : s.basis w1 = false) (hz1 : s.basis z1 = false) (hz2 : s.basis z2 = false)
    (hr0 : regValue r0Hi s.basis = (y0r * y0r + y0r) / 2)
    (hBv : regValue B s.basis = (b0 + 2 ^ B.length - iv_c0 y0r) % 2 ^ B.length)
    (hKept : SubKbcKept (iv_c0 y0r) b0 false kept s.basis) (hp0 : AllZero pool s.basis) :
    let res := subKBCRev (w1 :: z1 :: z2 :: r0Hi) B kept none none pool
    let out := run ([.X w1] ++ res.1 ++ [.X w1]) m s
    out.phase = s.phase ∧
    regValue B out.basis = b0 ∧
    AllZero (keptWires kept) out.basis ∧
    List.Perm res.2 (keptWires kept ++ pool) ∧
    ∀ q, q ∉ B ++ keptWires kept → out.basis q = s.basis q := by
  dsimp only
  have h1 := run_X_spec_r34 w1 s []
  set s1 := run [.X w1] [] s
  have hnd' : ((w1 :: z1 :: z2 :: r0Hi) ++ B ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires kept ++ pool).Nodup := by
    simpa [W4_Toom4_Sem.optL, List.append_assoc] using hnd
  have hw1_not : w1 ∉ B ++ keptWires kept := fun hm =>
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) (by simp : w1 ∈ [w1]) hm
  have hBv1 : regValue B s1.basis = regValue B s.basis :=
    regValue_congr B _ _ fun w hw => h1.2.2 w (fun he => hw1_not (by subst he; exact List.mem_append_left _ hw))
  have hA1 : regValue (w1 :: z1 :: z2 :: r0Hi) s1.basis = iv_c0 y0r := by
    have hnd_s : (w1 :: z1 :: z2 :: r0Hi).Nodup := nodup_of_count_le_local hnd fun u => by simp only [List.count_append, List.count_cons]; clear * -; omega
    rw [List.nodup_cons] at hnd_s
    exact regValue_r0_full_r34 hy0r (by rw [h1.2.1, hw1]; rfl)
      (by rw [h1.2.2 z1 (fun he => hnd_s.1 (by subst he; simp)), hz1])
      (by rw [h1.2.2 z2 (fun he => hnd_s.1 (by subst he; simp)), hz2])
      ((regValue_congr r0Hi _ _ fun w hw => h1.2.2 w (fun he => hnd_s.1 (by subst he; simp [hw]))).trans hr0)
  have hp1_0 : AllZero pool s1.basis := fun w hw => by
    rw [h1.2.2 w (fun he => by rw [he] at hw; exact W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) (by simp : w1 ∈ [w1]) hw)]; exact hp0 w hw
  have hm := run_X_sandwich_spec w1 (subKBCRev (w1 :: z1 :: z2 :: r0Hi) B kept none none pool).1 s m
  set m0 := m.take (measurementCount (subKBCRev (w1 :: z1 :: z2 :: r0Hi) B kept none none pool).1)
  have ho := subKBCRev_spec (w1 :: z1 :: z2 :: r0Hi) B kept none none pool hnd' hB (by simp; omega) avMin hlay hav (iv_c0 y0r) b0 false hb0 s1 m0 hp1_0 hA1 (by rw [hBv1, hBv]; rfl) rfl
    (hKept.congr fun w hw => h1.2.2 w (fun he => hw1_not (by subst he; exact List.mem_append_right _ hw)))
  set s2 := run (subKBCRev (w1 :: z1 :: z2 :: r0Hi) B kept none none pool).1 m0 s1
  have h3 := run_X_spec_r34 w1 s2 []
  rw [hm]
  refine ⟨by rw [h3.1, ho.1, h1.1], ?_, ?_, ho.2.2.2.2.1, ?_⟩
  · rw [regValue_congr B _ _ (fun w hw => h3.2.2 w (fun he => hw1_not (by subst he; exact List.mem_append_left _ hw))), ho.2.1]
  · intro w hw; rw [h3.2.2 w (fun he => hw1_not (by subst he; exact List.mem_append_right _ hw))]; exact ho.2.2.2.1 w hw
  · intro q hq
    by_cases hqw : q = w1
    · subst hqw; rw [h3.2.1, ho.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL] using hq), h1.2.1, Bool.not_not]
    · rw [h3.2.2 q hqw, ho.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL] using hq), h1.2.2 q hqw]

theorem allZero_sub_r34 {l1 l2 : List Wire} {b : BasisState}
    (hle : ∀ w, l1.count w ≤ l2.count w) (h : AllZero l2 b) : AllZero l1 b :=
  fun w hw => h w (by
    have hpos : 0 < l1.count w := List.count_pos_iff.mpr hw
    have := hle w; exact List.count_pos_iff.mp (by omega))

private theorem allZero_frame_r34 {l S : List Wire} {b1 b2 : BasisState}
    (hfr : ∀ q, q ∉ S → b2 q = b1 q) (hdisj : ∀ w ∈ l, w ∉ S) (h : AllZero l b1) :
    AllZero l b2 :=
  fun w hw => (hfr w (hdisj w hw)).trans (h w hw)

theorem allZero_release1_r34 {x : Wire} {p p' : Pool} {b : BasisState}
    (hrel : release1 x p = p') (hx : b x = false) (hp : AllZero p b) : AllZero p' b := by
  have hperm := release1_perm x p; rw [hrel] at hperm
  intro w hw
  have hm := hperm.2.subset hw
  simp only [List.mem_cons] at hm
  rcases hm with rfl | hmp
  · exact hx
  · exact hp w hmp

theorem allZero_release_r34 {xs : List Wire} {p p' : Pool} {b : BasisState}
    (hrel : release xs p = p') (hxs : AllZero xs b) (hp : AllZero p b) : AllZero p' b := by
  have hperm := release_perm xs p; rw [hrel] at hperm
  intro w hw
  have hm := hperm.2.subset hw
  simp only [List.mem_append] at hm
  rcases hm with h1 | h2
  · exact hxs w h1
  · exact hp w h2

private theorem count_r4_split3 (r4 : List Wire) (hr4 : 3 ≤ r4.length) (w : Wire) :
    [r4.headD 0].count w + [(r4.drop 1).headD 0].count w + [(r4.drop 2).headD 0].count w +
      (r4.drop 3).count w = r4.count w := by
  rcases r4 with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp only [List.length_nil, List.length_cons] at hr4
  · omega
  · omega
  · omega
  · simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero, List.count_cons, List.count_nil]; omega

theorem count_take_drop_eq (l : List Wire) (k : Nat) (w : Wire) :
    (l.take k).count w + (l.drop k).count w = l.count w := by
  rw [← List.count_append, List.take_append_drop]

private theorem count_top2_eq (l : List Wire) (n : Nat) (hl : l.length = n + 2) (w : Wire) :
    (l.take n).count w + [(l.drop n).headD 0].count w + [(l.drop (n + 1)).headD 0].count w = l.count w := by
  have hd : (l.drop n).length = 2 := by simp [hl]
  rcases he : l.drop n with _ | ⟨a, _ | ⟨c, _ | ⟨d, t⟩⟩⟩ <;> simp [he] at hd
  have hd1 : l.drop (n + 1) = [c] := by rw [show n + 1 = n + 1 from rfl, ← List.drop_drop, he]; rfl
  have hc := count_take_drop_eq l n w
  rw [he] at hc; rw [hd1]; simp only [List.headD_cons, List.count_cons, List.count_nil] at hc ⊢; omega

theorem count_top1_eq (l : List Wire) (n : Nat) (hl : l.length = n + 1) (w : Wire) :
    (l.take n).count w + [(l.drop n).headD 0].count w = l.count w := by
  have hd : (l.drop n).length = 1 := by simp [hl]
  rcases he : l.drop n with _ | ⟨a, _ | ⟨c, t⟩⟩ <;> simp [he] at hd
  have hc := count_take_drop_eq l n w
  rw [he] at hc; simp only [List.headD_cons, List.count_cons, List.count_nil] at hc ⊢; omega

private theorem headD_take_eq (l : List Wire) (n : Nat) (hl : n + 1 ≤ l.length) :
    ((l.take (n + 1)).drop n).headD 0 = (l.drop n).headD 0 := by
  rw [List.drop_take]
  have hd : (l.drop n).length ≥ 1 := by simp; omega
  rcases he : l.drop n with _ | ⟨a, t⟩ <;> simp [he] at hd ⊢

private theorem headD_drop_not_mem_drop (r : List Wire) (j k : Nat) (hnd : r.Nodup) (hjk : j < k) :
    (r.drop j).headD 0 ∉ r.drop k := by
  induction r generalizing j k with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    cases j with
    | zero =>
      cases k with
      | zero => omega
      | succ k' =>
        simp only [List.drop_zero, List.headD_cons, List.drop_succ_cons]
        exact fun hm => hnd.1 (List.mem_of_mem_drop hm)
    | succ j' =>
      cases k with
      | zero => omega
      | succ k' =>
        simp only [List.drop_succ_cons]
        exact ih j' k' hnd.2 (by omega)

theorem r34_run_CX (c t : Wire) (s : State) (m : List Bool) :
    (run [.CX c t] m s).phase = s.phase ∧
    (run [.CX c t] m s).basis t = (s.basis t ^^ s.basis c) ∧
    ∀ q, q ≠ t → (run [.CX c t] m s).basis q = s.basis q := by
  simp only [run, List.take_nil, List.drop_nil, writeBit_self]
  exact ⟨trivial, trivial, fun q hq => writeBit_of_ne _ _ hq⟩

theorem r34_r4_133_inv {y0r y1 y2 y3 : Nat} {r4_133 : List Wire} {s4 : Wire} {b : BasisState}
    (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (hl : r4_133.length = 133) (hs4 : s4 = (r4_133.drop 132).headD 0)
    (hv : regValue r4_133 b = ivR34_nr4 y0r y1 y2 y3) :
    (regValue (r4_133.take 132) b : Int) - (OptSquareCore.b2n (b s4) : Int) * (2 ^ 132 : Int) =
      -(((iv_r4 y0r y1 y2 y3) / 8 : Nat) : Int) := by
  have hr4_lt : iv_r4 y0r y1 y2 y3 / 8 < 2 ^ 132 := by
    have h1 : (iv_y0 y0r : Int) + 4 * y2 < 5 * 2 ^ 64 := by unfold iv_y0; omega
    have h2 : 2 * (y1 : Int) + 8 * y3 < 10 * 2 ^ 64 := by omega
    have hab : |(iv_y0 y0r : Int) + 4 * y2 - 2 * (y1 + 4 * y3)| < 10 * 2 ^ 64 := abs_lt.mpr ⟨by omega, by omega⟩
    have h3 : iv_r4 y0r y1 y2 y3 < 2 ^ 135 := by
      unfold iv_r4; zify; nlinarith [abs_nonneg ((iv_y0 y0r : Int) + 4 * y2 - 2 * (y1 + 4 * y3))]
    omega
  have hsp := regValue_drop_take_split r4_133 132 b
  have htb := top_bit_eq r4_133 132 (by omega) b
  rw [regValue_drop_eq, hv] at hsp
  rw [hv] at htb; rw [hs4]
  have hlo_lt : regValue (r4_133.take 132) b < 2 ^ 132 := by
    have := regValue_lt (r4_133.take 132) b
    rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
  unfold ivR34_nr4 at hsp htb
  generalize hq : iv_r4 y0r y1 y2 y3 / 8 = q at hr4_lt hsp htb ⊢
  by_cases h0 : q = 0
  · rw [h0] at hsp htb ⊢; simp only [Nat.sub_zero, Nat.mod_self] at hsp htb
    cases hb : b ((r4_133.drop 132).headD 0) <;> (rw [hb] at htb; simp [OptSquareCore.b2n] at htb ⊢; try omega)
  · rw [Nat.mod_eq_of_lt (by omega)] at hsp htb
    cases hb : b ((r4_133.drop 132).headD 0) <;> (rw [hb] at htb; simp [OptSquareCore.b2n] at htb ⊢; try omega)

theorem c6_val_eq (y3 : Nat) : y3 % 2 + 2 * (2 * (y3 * y3 / 4)) = iv_c6 y3 := by
  unfold iv_c6 c6Of
  have h1 : y3 * y3 = 4 * (y3 * y3 / 4) + y3 * y3 % 4 := (Nat.div_add_mod (y3 * y3) 4).symm
  have h2 : y3 * y3 % 4 = y3 % 2 := by
    rw [Nat.mul_mod]
    have h4 : y3 % 4 = 0 ∨ y3 % 4 = 1 ∨ y3 % 4 = 2 ∨ y3 % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp [h] <;> omega
  omega

/-- Forward Block 1 (Ops 01–06) of `toom4InterpFwdR34`. -/
private theorem interpFwdR34_B1
    (y3_0 : Wire) (r0Hi r6Hi r1 r2 r3 r4 r5 : List Wire) (p0 : Pool)
    (r2_1 r2_2 r1_1 : List Wire)
    (w1 z1 z2 z3 : Wire)
    (p1 p2 p3 p4 p5 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Pool)
    (q01 q02 q03b q04 q05 q06 : Program) (k01 k02 k03 k04 k05 k06 : List BankEntry)
    (hnd : ([y3_0] ++ r6Hi ++ r0Hi ++ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ p0).Nodup)
    (hr0 : r0Hi.length = 125) (hr6 : r6Hi.length = 126)
    (hr1 : r1.length = 132) (hr2 : r2.length = 130) (hr3 : r3.length = 136)
    (hr4 : r4.length = 135) (hr5 : r5.length = 136)
    (hlb_p0 : 78 ≤ p0.length)
    (he_r2_1 : grow r2 2 p0 = (r2_1, p1))
    (h01 : rsubKBC r1 r2_1 p1 = (q01, k01, p2))
    (he_r2_2 : rshiftRelease r2_1 1 p2 = (r2_2, p3))
    (hrp4 : release1 ((r4.drop 2).headD 0) p3 = p4)
    (h02 : subKBC (r3.drop 3) (r4.drop 3 ++ [(r4.drop 1).headD 0]) none none p4 = (q02, k02, p5))
    (ha03 : alloc3 p5 = (w1, z1, z2, p7))
    (h03 : subKBC (w1 :: z1 :: z2 :: r0Hi) r1 none none p7 = (q03b, k03, p8))
    (hrp9 : release [w1, z1, z2] p8 = p9)
    (ha04 : alloc1 p9 = (z3, p10))
    (h04 : subKBC (y3_0 :: z3 :: r6Hi) r1 none none p10 = (q04, k04, p11))
    (hrp12 : release1 z3 p11 = p12)
    (h05 : subKBC r1 (r5.drop 4) none none p12 = (q05, k05, p13))
    (h06 : subKBC r2_2 r1 none none p13 = (q06, k06, p14))
    (he_r1_1 : shrinkTop r1 1 p14 = (r1_1, p15))
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (F : W4_Toom4_L2.InterpL2Arith y0r y1 y2 y3)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hv0 : regValue r0Hi s0.basis = (y0r * y0r + y0r) / 2)
    (hv1 : regValue r1 s0.basis = iv_r1 y0r y1 y2 y3)
    (hv2 : regValue r2 s0.basis = iv_r2 y0r y1 y2 y3)
    (hv3 : NegR3Val y0r y1 y2 y3 r3 s0.basis)
    (hv4 : NegR4Val y0r y1 y2 y3 r4 s0.basis)
    (hv5 : regValue r5 s0.basis = iv_r5 y0r y1 y2 y3)
    (hv6 : regValue r6Hi s0.basis = (y3 * y3) / 4)
    (hp0_0 : AllZero p0 s0.basis) :
    let r4_2s := r4.headD 0 :: (r4.drop 3 ++ [(r4.drop 1).headD 0])
    (∃ out : State,
      run (q01 ++ q02 ++ ([.X w1] ++ q03b ++ [.X w1]) ++ q04 ++ q05 ++ q06) m s0 = out ∧
      out.phase = s0.phase ∧
      regValue r1_1 out.basis = W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3 ∧
      regValue r2_2 out.basis = iv_S1 y0r y1 y2 y3 ∧
      NegR3Val y0r y1 y2 y3 r3 out.basis ∧
      regValue r4_2s out.basis = iv_S2 y0r y1 y2 y3 ∧
      regValue r5 out.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 ∧
      RsubKbcKept (iv_r1 y0r y1 y2 y3) (iv_r2 y0r y1 y2 y3) k01 out.basis ∧
      SubKbcKept (ivR34_nr3 y0r y1 y2 y3) (ivR34_nr4 y0r y1 y2 y3) false k02 out.basis ∧
      SubKbcKept (iv_c0 y0r) (iv_r1 y0r y1 y2 y3) false k03 out.basis ∧
      SubKbcKept (iv_c6 y3) (W4_Toom4_L2.ivL2_a3 y0r y1 y2 y3) false k04 out.basis ∧
      SubKbcKept (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) (iv_r5 y0r y1 y2 y3 / 2 ^ 4) false k05 out.basis ∧
      SubKbcKept (iv_S1 y0r y1 y2 y3) (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) false k06 out.basis ∧
      AllZero p15 out.basis ∧
      ∀ q, q ∉ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ p0 → out.basis q = s0.basis q) ∧
    (1 ≤ p2.length ∧ p2.length + k01.length + 2 = p0.length ∧ KbcLayout 0 132 (p2.length - 1) k01 ∧ k01.length ≤ 1) ∧
    (p5.length + k02.length = p2.length + 2 ∧ KbcLayout 0 133 p5.length k02 ∧ k02.length ≤ 1) ∧
    (p8.length + k03.length + 3 = p5.length ∧ KbcLayout 0 132 p8.length k03 ∧ k03.length ≤ 1) ∧
    (p11.length + k04.length = p8.length + 2 ∧ KbcLayout 0 132 p11.length k04 ∧ k04.length ≤ 1) ∧
    (p13.length + k05.length = p11.length + 1 ∧ KbcLayout 0 132 p13.length k05 ∧ k05.length ≤ 1) ∧
    (p14.length + k06.length = p13.length ∧ KbcLayout 0 132 p14.length k06 ∧ k06.length ≤ 1) ∧
    (p15.length = p14.length + 1 ∧ r1_1.length = 131 ∧ r2_2.length = 131 ∧ r4_2s.length = 134) ∧
    (∀ w, r1_1.count w + r2_2.count w + r3.count w + r4_2s.count w + r5.count w +
      (keptWires k01).count w + (keptWires k02).count w + (keptWires k03).count w +
      (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w + p15.count w =
      r1.count w + r2.count w + r3.count w + r4.count w + r5.count w + p0.count w) := by
  intro r4_2s
  have R34 := r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3
  obtain ⟨mx5, m06, hrun⟩ := run_append2 _ _ m s0; rw [hrun]; clear hrun
  obtain ⟨mx4, m05, hrun⟩ := run_append2 _ _ mx5 s0; rw [hrun]; clear hrun
  obtain ⟨mx3, m04, hrun⟩ := run_append2 _ _ mx4 s0; rw [hrun]; clear hrun
  obtain ⟨mx2, m03, hrun⟩ := run_append2 _ _ mx3 s0; rw [hrun]; clear hrun
  obtain ⟨m01, m02, hrun⟩ := run_append2 _ _ mx2 s0; rw [hrun]; clear hrun
  -- Op 01
  have hg1 := grow_perm r2 2 p0 (by omega); rw [he_r2_1] at hg1; dsimp only at hg1
  have hl_r2_1 : r2_1.length = 132 := by omega
  have hpl_p1 : p1.length = p0.length - 2 := by omega
  have hC_p1 : ∀ w, r2_1.count w + p1.count w = r2.count w + p0.count w := fun w => by
    have _o1 := hg1.2.2.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega
  obtain ⟨hv_r2_1, hp1_0⟩ := grow_val_allZero he_r2_1 (by omega) hp0_0
  have hk1_01 : k01.length ≤ 1 := by
    have := rsubKBC_kept_le_one r1 r2_1 p1 (by omega) (by omega) (by omega)
    rw [h01] at this; exact this
  have ho01 := rsubKBC_spec r1 r2_1 p1
    (nodup_of_count_le_local hnd fun w => by have _o1 := hC_p1 w; simp only [List.count_append]; clear * - _o1; omega)
    (by omega) (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega)) s0 m01 hp1_0
  rw [h01] at ho01; dsimp only at ho01
  generalize hs1e : run q01 m01 s0 = s1 at *
  have hpl_p2 : p2.length + k01.length + 2 = p0.length := by
    have := perm_len_k_r34 ho01.2.2.2.2.2.1; omega
  have hC_p2 : ∀ w, r2_1.count w + (keptWires k01).count w + p2.count w = r2.count w + p0.count w := fun w => by
    have _o1 := hC_p1 w; have _o2 := ho01.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  clear hC_p1
  have hs1_r2_1 : regValue r2_1 s1.basis = 2 ^ 1 * iv_S1 y0r y1 y2 y3 := by
    rw [ho01.2.1, hl_r2_1, regValue_congr r1 _ _ (fun _ _ => rfl), hv1, hv_r2_1, hv2]; exact F.f01
  have hrs1 := rshiftRelease_perm r2_1 1 p2 (by omega); rw [he_r2_2] at hrs1; dsimp only at hrs1
  have hl_r2_2 : r2_2.length = 131 := by omega
  have hpl_p3 : p3.length = p2.length + 1 := by omega
  have hC_p3 : ∀ w, r2_2.count w + (keptWires k01).count w + p3.count w = r2.count w + p0.count w := fun w => by
    have _o1 := hC_p2 w; have _o2 := hrs1.2.2.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  obtain ⟨hvr_r2_2, hs1_p3_0⟩ := rshiftRelease_val_allZero he_r2_2
    (by rw [hs1_r2_1]; exact (W4_Toom4_L2.l2_rsh 1 _).1)
    (allZero_sub_r34 (fun w => by have _o1 := ho01.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hp1_0
      |> fun h => allZero_frame_r34 ho01.2.2.2.2.2.2 (fun w hw hm =>
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have _o1 := ho01.2.2.2.2.2.1.count_eq (a := u); have _o2 := hC_p2 u; simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hw hm) h)
  have hs1_r2_2 : regValue r2_2 s1.basis = iv_S1 y0r y1 y2 y3 := by
    rw [hvr_r2_2, hs1_r2_1]; exact (W4_Toom4_L2.l2_rsh 1 _).2
  have hdisj1 : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r1 ++ r3 ++ r4 ++ r5 ++ r0Hi ++ r6Hi ++ [y3_0]).count w) →
      ∀ q ∈ sub, s1.basis q = s0.basis q := fun sub hle q hq =>
    ho01.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := ho01.2.2.2.2.2.1.count_eq (a := u); have _o3 := hC_p2 u
      ; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hq)
  clear hC_p2
  have hs1_k01 : RsubKbcKept (iv_r1 y0r y1 y2 y3) (iv_r2 y0r y1 y2 y3) k01 s1.basis := by
    simpa [hv1, hv_r2_1, hv2] using ho01.2.2.1
  -- Op 02
  set r4_0 := r4.headD 0; set s4w := (r4.drop 1).headD 0; set r4_2 := (r4.drop 2).headD 0
  set r4_133 := r4.drop 3 ++ [s4w]; set r3_133 := r3.drop 3
  have hl_r4_133 : r4_133.length = 133 := by simp [r4_133, hr4]
  have hl_r3_133 : r3_133.length = 133 := by simp [r3_133, hr3]
  have hr4_cnt : ∀ w, [r4_0].count w + [s4w].count w + [r4_2].count w + (r4.drop 3).count w = r4.count w :=
    count_r4_split3 r4 (by omega)
  have hr4_2s_cnt : ∀ w, r4_2s.count w = [r4_0].count w + r4_133.count w := fun w => by
    simp only [r4_2s, r4_133, r4_0, s4w, List.count_cons, List.count_append, List.count_nil]; clear * -; omega
  have hrel4 := release1_perm r4_2 p3; rw [hrp4] at hrel4
  have hpl_p4 : p4.length = p3.length + 1 := by omega
  have hC_p4 : ∀ w, r2_2.count w + (keptWires k01).count w + p4.count w =
      [r4_2].count w + r2.count w + p0.count w := fun w => by
    have _o1 := hC_p3 w; have _o2 := hrel4.2.count_eq (a := w); simp only [List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  clear hC_p3
  have hs1_r4_2 : s1.basis r4_2 = false := by
    rw [hdisj1 r4 (fun u => by simp only [List.count_append]; clear * -; omega) r4_2 (headD_drop_mem r4 2 (by omega))]
    exact hv4.2.1
  have hs1_p4_0 : AllZero p4 s1.basis := allZero_release1_r34 hrp4 hs1_r4_2 hs1_p3_0
  have hk1_02 : k02.length ≤ 1 := by
    have := subKBC_kept_le_one r3_133 r4_133 none none p4 (by omega) (by omega) (by omega)
    rw [h02] at this; exact this
  have hnd02 : (r3_133 ++ r4_133 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p4).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC_p4 w; have _o2 := hr4_cnt w; have _o3 := W4_Toom4_Square.count_drop_le r3 3 w
      ; simp only [W4_Toom4_Sem.optL, r4_133, r3_133, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega
  have ho02 := subKBC_spec r3_133 r4_133 none none p4 hnd02 (by omega) (by omega)
    (le_kbcCap_of_le_two_mul (by omega)) s1 m02 hs1_p4_0
  rw [h02] at ho02; dsimp only at ho02
  generalize hs2e : run q02 m02 s1 = s2 at *
  have hpl_p5 : p5.length + k02.length = p2.length + 2 := by
    have := perm_len_k_r34 ho02.2.2.2.2.2.1; omega
  have hC_p5 : ∀ w, r2_2.count w + r4_2s.count w + (keptWires k01).count w + (keptWires k02).count w + p5.count w =
      r2.count w + r4.count w + p0.count w := fun w => by
    have _o1 := hC_p4 w; have _o2 := hr4_cnt w; have _o3 := hr4_2s_cnt w; have _o4 := ho02.2.2.2.2.2.1.count_eq (a := w)
    ; simp only [r4_133, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 ⊢; clear * - _o1 _o2 _o3 _o4; omega
  clear hC_p4
  have hs1_r3_val : regValue r3_133 s1.basis = ivR34_nr3 y0r y1 y2 y3 :=
    (regValue_congr r3_133 _ _ fun q hq => hdisj1 r3 (fun u => by simp only [List.count_append]; clear * -; omega) q (List.mem_of_mem_drop hq)).trans hv3.2.2.2
  have hs1_r4_val : regValue r4_133 s1.basis = ivR34_nr4 y0r y1 y2 y3 := by
    have hv4_s1 : NegR4Val y0r y1 y2 y3 r4 s1.basis :=
      ⟨(hdisj1 r4 (fun u => by simp only [List.count_append]; clear * -; omega) _ (headD_drop_mem r4 0 (by omega))).trans hv4.1,
       hs1_r4_2,
       by rw [regValue_congr (r4.drop 3) _ _ (fun q hq => hdisj1 r4 (fun u => by simp only [List.count_append]; clear * -; omega) q (List.mem_of_mem_drop hq)),
              hdisj1 r4 (fun u => by simp only [List.count_append]; clear * -; omega) _ (headD_drop_mem r4 1 (by omega))]; exact hv4.2.2⟩
    exact neg_r4_133_val hy0r hy1 hy2 hy3 hr4 hv4_s1
  have hfr2_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r1 ++ r2_2 ++ r3 ++ [r4_0] ++ r5 ++ keptWires k01).count w) →
      ∀ q ∈ sub, s2.basis q = s1.basis q := fun sub hle q hq =>
    ho02.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC_p5 u; have _o3 := ho02.2.2.2.2.2.1.count_eq (a := u); have _o4 := hr4_2s_cnt u
      ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 ⊢; clear * - _o1 _o2 _o3 _o4; omega) hq)
  have hs2_r4_0 : s2.basis r4_0 = false := by
    rw [hfr2_not [r4_0] (fun u => by simp only [List.count_append]; clear * -; omega) r4_0 (by simp),
        hdisj1 r4 (fun u => by simp only [List.count_append]; clear * -; omega) r4_0 (headD_drop_mem r4 0 (by omega))]
    exact hv4.1
  have hs2_r4_2s : regValue r4_2s s2.basis = iv_S2 y0r y1 y2 y3 := by
    show regValue (r4_0 :: r4_133) s2.basis = _
    rw [regValue_cons_eq, hs2_r4_0, Bool.toNat_false, Nat.zero_add,
        ho02.2.1, hl_r4_133, hs1_r4_val, hs1_r3_val, optBit_none, Bool.toNat_false, Nat.add_zero, R34.1.1]
    exact R34.1.2.1
  have hs2_k02 : SubKbcKept (ivR34_nr3 y0r y1 y2 y3) (ivR34_nr4 y0r y1 y2 y3) false k02 s2.basis := by
    simpa [hs1_r3_val, hs1_r4_val, optBit_none] using ho02.2.2.2.1
  have hs2_p5_0 : AllZero p5 s2.basis :=
    allZero_frame_r34 ho02.2.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC_p5 u; have _o2 := hr4_2s_cnt u; have _o3 := ho02.2.2.2.2.2.1.count_eq (a := u)
        ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hw hm)
      (allZero_sub_r34 (fun w => by have _o1 := ho02.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hs1_p4_0)
  have hfr2_r1 : ∀ q ∈ r1, s2.basis q = s0.basis q := fun q hq =>
    (hfr2_not r1 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
      (hdisj1 r1 (fun u => by simp only [List.count_append]; clear * -; omega) q hq)
  have hfr2_r0 : ∀ q ∈ r0Hi, s2.basis q = s0.basis q := fun q hq =>
    (hfr2_not r0Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
      (hdisj1 r0Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq)
  have hfr2_r3 : ∀ q ∈ r3, s2.basis q = s0.basis q := fun q hq =>
    (hfr2_not r3 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
      (hdisj1 r3 (fun u => by simp only [List.count_append]; clear * -; omega) q hq)
  have hfr2_r5 : ∀ q ∈ r5, s2.basis q = s0.basis q := fun q hq =>
    (hfr2_not r5 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
      (hdisj1 r5 (fun u => by simp only [List.count_append]; clear * -; omega) q hq)
  have hfr2_r6 : ∀ q ∈ r6Hi, s2.basis q = s0.basis q := fun q hq =>
    (hfr2_not r6Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
      (hdisj1 r6Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq)
  have hs2_y3 : (s2.basis y3_0).toNat = y3 % 2 := by
    rw [hfr2_not [y3_0] (fun u => by simp only [List.count_append]; clear * -; omega) y3_0 (by simp),
        hdisj1 [y3_0] (fun u => by simp only [List.count_append]; clear * -; omega) y3_0 (by simp), hy3_0]
  have hs2_r2_2 : regValue r2_2 s2.basis = iv_S1 y0r y1 y2 y3 :=
    (regValue_congr r2_2 _ _ (hfr2_not r2_2 (fun u => by simp only [List.count_append]; clear * -; omega))).trans hs1_r2_2
  have hs2_k01 : RsubKbcKept (iv_r1 y0r y1 y2 y3) (iv_r2 y0r y1 y2 y3) k01 s2.basis :=
    hs1_k01.congr (hfr2_not (keptWires k01) (fun u => by simp only [List.count_append]; clear * -; omega))
  -- Op 03
  have ha3p := alloc3_perm p5 (by omega); rw [ha03] at ha3p; dsimp only at ha3p
  have hC_p7 : ∀ w, r2_2.count w + r4_2s.count w + (keptWires k01).count w + (keptWires k02).count w +
      [w1, z1, z2].count w + p7.count w = r2.count w + r4.count w + p0.count w := fun w => by
    have _o1 := hC_p5 w; have _o2 := ha3p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  clear hC_p5
  have hs2_w1z : AllZero [w1, z1, z2] s2.basis :=
    allZero_sub_r34 (fun w => by have _o1 := ha3p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) hs2_p5_0
  have hs2_p7_0 : AllZero p7 s2.basis :=
    allZero_sub_r34 (fun w => by have _o1 := ha3p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) hs2_p5_0
  have hk1_03 : k03.length ≤ 1 := by
    have := subKBC_kept_le_one (w1 :: z1 :: z2 :: r0Hi) r1 none none p7 (by omega) (by omega) (by omega)
    rw [h03] at this; exact this
  have hnd03 : (w1 :: z1 :: z2 :: r0Hi ++ r1 ++ p7).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC_p7 w; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega
  have ho03 := subKBC_r0_wrap_spec w1 z1 z2 r0Hi r1 p7 hnd03 (by omega) (by omega)
    (le_kbcCap_of_le_two_mul (by omega)) y0r hy0r s2 m03
    (hs2_w1z w1 (by simp)) (hs2_w1z z1 (by simp)) (hs2_w1z z2 (by simp))
    ((regValue_congr r0Hi _ _ hfr2_r0).trans hv0) hs2_p7_0
  rw [h03] at ho03; dsimp only at ho03
  generalize hs3e : run ([.X w1] ++ q03b ++ [.X w1]) m03 s2 = s3 at *
  have hrel9 := release_perm [w1, z1, z2] p8; rw [hrp9] at hrel9
  have hpl_p8 : p8.length + k03.length + 3 = p5.length := by
    have := perm_len_k_r34 ho03.2.2.2.2.1; omega
  have hpl_p9 : p9.length = p8.length + 3 := by simp only [List.length_cons, List.length_nil] at hrel9; omega
  have hC_p9 : ∀ w, r2_2.count w + r4_2s.count w + (keptWires k01).count w + (keptWires k02).count w +
      (keptWires k03).count w + p9.count w = r2.count w + r4.count w + p0.count w := fun w => by
    have _o1 := hC_p7 w; have _o2 := ho03.2.2.2.2.1.count_eq (a := w); have _o3 := hrel9.2.count_eq (a := w)
    ; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega
  clear hC_p7
  have hs3_r1 : regValue r1 s3.basis = W4_Toom4_L2.ivL2_a3 y0r y1 y2 y3 := by
    rw [ho03.2.1, hr1, regValue_congr r1 _ _ hfr2_r1, hv1]; exact F.f03
  have hs3_k03 : SubKbcKept (iv_c0 y0r) (iv_r1 y0r y1 y2 y3) false k03 s3.basis := by
    simpa [regValue_congr r1 _ _ hfr2_r1, hv1] using ho03.2.2.1
  have hs3_p9_0 : AllZero p9 s3.basis :=
    allZero_release_r34 hrp9
      (fun w hw => (ho03.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC_p9 u; have _o2 := hrel9.2.count_eq (a := u); have _o3 := ho03.2.2.2.2.1.count_eq (a := u)
        ; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hw)).trans (hs2_w1z w hw))
      (allZero_frame_r34 ho03.2.2.2.2.2 (fun w hw hm =>
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have _o1 := hC_p9 u; have _o2 := hrel9.2.count_eq (a := u)
          ; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hw hm)
        (allZero_sub_r34 (fun w => by have _o1 := ho03.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hs2_p7_0))
  have hfr3_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r2_2 ++ r3 ++ r4_2s ++ r5 ++ keptWires k01 ++ keptWires k02).count w) →
      ∀ q ∈ sub, s3.basis q = s2.basis q := fun sub hle q hq =>
    ho03.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC_p9 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hq)
  -- Op 04
  have ha4p := alloc1_perm p9 (by omega); rw [ha04] at ha4p; dsimp only at ha4p
  have hs3_z3 : s3.basis z3 = false := hs3_p9_0 z3 (ha4p.2.subset (by simp))
  have hs3_p10_0 : AllZero p10 s3.basis := fun w hw => hs3_p9_0 w (ha4p.2.subset (by simp [hw]))
  have hC_p10 : ∀ w, r2_2.count w + r4_2s.count w + (keptWires k01).count w + (keptWires k02).count w +
      (keptWires k03).count w + [z3].count w + p10.count w = r2.count w + r4.count w + p0.count w := fun w => by
    have _o1 := hC_p9 w; have _o2 := ha4p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  clear hC_p9
  have hk1_04 : k04.length ≤ 1 := by
    have := subKBC_kept_le_one (y3_0 :: z3 :: r6Hi) r1 none none p10 (by omega) (by omega) (by omega)
    rw [h04] at this; exact this
  have hnd04 : (y3_0 :: z3 :: r6Hi ++ r1 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p10).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC_p10 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega
  have ho04 := subKBC_spec (y3_0 :: z3 :: r6Hi) r1 none none p10 hnd04 (by omega) (by simp; omega)
    (le_kbcCap_of_le_two_mul (by omega)) s3 m04 hs3_p10_0
  rw [h04] at ho04; dsimp only at ho04
  generalize hs4e : run q04 m04 s3 = s4 at *
  have hs3_c6 : regValue (y3_0 :: z3 :: r6Hi) s3.basis = iv_c6 y3 := by
    rw [regValue_cons_eq, regValue_cons_eq, hfr3_not [y3_0] (fun u => by simp only [List.count_append]; clear * -; omega) y3_0 (by simp), hs2_y3,
        hs3_z3, Bool.toNat_false, Nat.zero_add,
        regValue_congr r6Hi _ _ (fun q hq => (hfr3_not r6Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans (hfr2_r6 q hq)), hv6]
    exact c6_val_eq y3
  have hrel12 := release1_perm z3 p11; rw [hrp12] at hrel12
  have hpl_p11 : p11.length + k04.length = p8.length + 2 := by
    have := perm_len_k_r34 ho04.2.2.2.2.2.1; omega
  have hC_p12 : ∀ w, r2_2.count w + r4_2s.count w + (keptWires k01).count w + (keptWires k02).count w +
      (keptWires k03).count w + (keptWires k04).count w + p12.count w = r2.count w + r4.count w + p0.count w := fun w => by
    have _o1 := hC_p10 w; have _o2 := ho04.2.2.2.2.2.1.count_eq (a := w); have _o3 := hrel12.2.count_eq (a := w)
    ; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega
  clear hC_p10
  have hs4_r1 : regValue r1 s4.basis = W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3 := by
    rw [ho04.2.1, hr1, hs3_r1, hs3_c6, optBit_none, Bool.toNat_false, Nat.add_zero]; exact F.f04
  have hs4_k04 : SubKbcKept (iv_c6 y3) (W4_Toom4_L2.ivL2_a3 y0r y1 y2 y3) false k04 s4.basis := by
    simpa [hs3_c6, hs3_r1, optBit_none] using ho04.2.2.2.1
  have hs4_p12_0 : AllZero p12 s4.basis :=
    allZero_release1_r34 hrp12
      ((ho04.2.2.2.2.2.2 z3 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC_p12 u; have _o2 := hrel12.2.count_eq (a := u); have _o3 := ho04.2.2.2.2.2.1.count_eq (a := u)
        ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) (by simp : z3 ∈ [z3]))).trans hs3_z3)
      (allZero_frame_r34 ho04.2.2.2.2.2.2 (fun w hw hm =>
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have _o1 := hC_p12 u; have _o2 := hrel12.2.count_eq (a := u)
          ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hw hm)
        (allZero_sub_r34 (fun w => by have _o1 := ho04.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hs3_p10_0))
  have hfr4_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r2_2 ++ r3 ++ r4_2s ++ r5 ++ keptWires k01 ++ keptWires k02).count w) →
      ∀ q ∈ sub, s4.basis q = s2.basis q := fun sub hle q hq =>
    (ho04.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC_p12 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hq)).trans
      (hfr3_not sub hle q hq)
  -- Op 05
  have hk1_05 : k05.length ≤ 1 := by
    have := subKBC_kept_le_one r1 (r5.drop 4) none none p12 (by simp [hr5]) (by omega) (by simp [hr5]; omega)
    rw [h05] at this; exact this
  have hnd05 : (r1 ++ r5.drop 4 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p12).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC_p12 w; have _o2 := W4_Toom4_Square.count_drop_le r5 4 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have ho05 := subKBC_spec r1 (r5.drop 4) none none p12 hnd05 (by simp; omega) (by simp; omega)
    (le_kbcCap_of_le_two_mul (by simp; omega)) s4 m05 hs4_p12_0
  rw [h05] at ho05; dsimp only at ho05
  generalize hs5e : run q05 m05 s4 = s5 at *
  have hpl_p13 : p13.length + k05.length = p11.length + 1 := by
    have := perm_len_k_r34 ho05.2.2.2.2.2.1; omega
  have hC_p13 : ∀ w, r2_2.count w + r4_2s.count w + (keptWires k01).count w + (keptWires k02).count w +
      (keptWires k03).count w + (keptWires k04).count w + (keptWires k05).count w + p13.count w =
      r2.count w + r4.count w + p0.count w := fun w => by
    have _o1 := hC_p12 w; have _o2 := ho05.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  clear hC_p12
  have hs4_r5_v : regValue r5 s4.basis = iv_r5 y0r y1 y2 y3 :=
    (regValue_congr r5 _ _ (fun q hq => (hfr4_not r5 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans (hfr2_r5 q hq))).trans hv5
  have hs5_r5 : regValue r5 s5.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 := by
    rw [regValue_drop_take_split r5 4 s5.basis,
        regValue_congr (r5.take 4) _ _ (fun q hq => ho05.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have _o1 := hC_p13 u; have _o2 := count_take_drop_eq r5 4 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hq)),
        ho05.2.1, show (r5.drop 4).length = 132 by simp [hr5], regValue_drop_eq, hs4_r5_v, hs4_r1,
        optBit_none, Bool.toNat_false, Nat.add_zero]
    have hlo : regValue (r5.take 4) s4.basis = iv_r5 y0r y1 y2 y3 % 2 ^ 4 := by
      have hsp := regValue_drop_take_split r5 4 s4.basis
      have hlt : regValue (r5.take 4) s4.basis < 2 ^ 4 := by
        have := regValue_lt (r5.take 4) s4.basis
        rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
      rw [hs4_r5_v] at hsp; omega
    rw [hlo]; exact F.f05
  have hs5_k05 : SubKbcKept (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) (iv_r5 y0r y1 y2 y3 / 2 ^ 4) false k05 s5.basis := by
    simpa [hs4_r1, regValue_drop_eq, hs4_r5_v, optBit_none] using ho05.2.2.2.1
  have hs5_p13_0 : AllZero p13 s5.basis :=
    allZero_frame_r34 ho05.2.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC_p13 u; have _o2 := W4_Toom4_Square.count_drop_le r5 4 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hw hm)
      (allZero_sub_r34 (fun w => by have _o1 := ho05.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hs4_p12_0)
  have hfr5_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r1 ++ r2_2 ++ r3 ++ r4_2s ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04).count w) →
      ∀ q ∈ sub, s5.basis q = s4.basis q := fun sub hle q hq =>
    ho05.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC_p13 u; have _o3 := W4_Toom4_Square.count_drop_le r5 4 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hq)
  -- Op 06
  have hk1_06 : k06.length ≤ 1 := by
    have := subKBC_kept_le_one r2_2 r1 none none p13 (by omega) (by omega) (by omega)
    rw [h06] at this; exact this
  have hnd06 : (r2_2 ++ r1 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p13).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC_p13 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 ⊢; clear * - _o1; omega
  have ho06 := subKBC_spec r2_2 r1 none none p13 hnd06 (by omega) (by omega)
    (le_kbcCap_of_le_two_mul (by omega)) s5 m06 hs5_p13_0
  rw [h06] at ho06; dsimp only at ho06
  generalize hs6e : run q06 m06 s5 = s6 at *
  have hpl_p14 : p14.length + k06.length = p13.length := by have := perm_len_k_r34 ho06.2.2.2.2.2.1; omega
  have hC_p14 : ∀ w, r2_2.count w + r4_2s.count w + (keptWires k01).count w + (keptWires k02).count w +
      (keptWires k03).count w + (keptWires k04).count w + (keptWires k05).count w +
      (keptWires k06).count w + p14.count w = r2.count w + r4.count w + p0.count w := fun w => by
    have _o1 := hC_p13 w; have _o2 := ho06.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  clear hC_p13
  have hs5_r1 : regValue r1 s5.basis = W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3 :=
    (regValue_congr r1 _ _ (hfr5_not r1 (fun u => by simp only [List.count_append]; clear * -; omega))).trans hs4_r1
  have hs5_r2_2 : regValue r2_2 s5.basis = iv_S1 y0r y1 y2 y3 :=
    (regValue_congr r2_2 _ _ (fun q hq => (hfr5_not r2_2 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans (hfr4_not r2_2 (fun u => by simp only [List.count_append]; clear * -; omega) q hq))).trans hs2_r2_2
  have hs6_r1 : regValue r1 s6.basis = W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3 := by
    rw [ho06.2.1, hr1, hs5_r1, hs5_r2_2, optBit_none, Bool.toNat_false, Nat.add_zero]; exact F.f06
  have hs6_k06 : SubKbcKept (iv_S1 y0r y1 y2 y3) (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) false k06 s6.basis := by
    simpa [hs5_r2_2, hs5_r1, optBit_none] using ho06.2.2.2.1
  have hs6_p14_0 : AllZero p14 s6.basis :=
    allZero_frame_r34 ho06.2.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC_p14 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 ⊢; clear * - _o1; omega) hw hm)
      (allZero_sub_r34 (fun w => by have _o1 := ho06.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hs5_p13_0)
  have hsh := shrinkTop_perm r1 1 p14 (by omega); rw [he_r1_1] at hsh; dsimp only at hsh
  have hl_r1_1 : r1_1.length = 131 := by omega
  have hpl_p15 : p15.length = p14.length + 1 := by omega
  obtain ⟨hvr_r1_1, hs6_p15_0⟩ := shrinkTop_val_allZero he_r1_1 (by omega)
    (by rw [hs6_r1, hr1]; exact F.l06) hs6_p14_0
  have hC_p15 : ∀ w, r1_1.count w + r2_2.count w + r3.count w + r4_2s.count w + r5.count w +
      (keptWires k01).count w + (keptWires k02).count w + (keptWires k03).count w +
      (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w + p15.count w =
      r1.count w + r2.count w + r3.count w + r4.count w + r5.count w + p0.count w := fun w => by
    have _o1 := hC_p14 w; have _o2 := hsh.2.2.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hfr6_noR5 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r2_2 ++ r3 ++ r4_2s ++ keptWires k01 ++ keptWires k02).count w) →
      ∀ q ∈ sub, s6.basis q = s2.basis q := fun sub hle q hq =>
    (ho06.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC_p14 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hq)).trans
    ((hfr5_not sub (fun u => by have _o1 := hle u; simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) q hq).trans
    (hfr4_not sub (fun u => by have _o1 := hle u; simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) q hq))
  have hs6_r5 : regValue r5 s6.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 :=
    (regValue_congr r5 _ _ (fun q hq => ho06.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hC_p14 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 ⊢; clear * - _o1; omega) hq))).trans hs5_r5
  have hs6_k05 : SubKbcKept (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) (iv_r5 y0r y1 y2 y3 / 2 ^ 4) false k05 s6.basis :=
    hs5_k05.congr (fun q hq => ho06.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hC_p14 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 ⊢; clear * - _o1; omega) hq))
  have hfr6_all : ∀ q, q ∉ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ p0 → s6.basis q = s0.basis q := fun q hq => by
    have hq' : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ p0).count w) → q ∉ sub :=
      fun sub hle hm => hq (List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hm; have := hle q; omega))
    rw [ho06.2.2.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC_p14 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 ⊢; clear * - _o1; omega)),
        ho05.2.2.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC_p14 u; have _o2 := ho06.2.2.2.2.2.1.count_eq (a := u); have _o3 := W4_Toom4_Square.count_drop_le r5 4 u
          ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega)),
        ho04.2.2.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC_p14 u; have _o2 := ho06.2.2.2.2.2.1.count_eq (a := u); have _o3 := ho05.2.2.2.2.2.1.count_eq (a := u)
          have _o4 := ha4p.2.count_eq (a := u); have _o5 := hrel12.2.count_eq (a := u)
          ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 ⊢; clear * - _o1 _o2 _o3 _o4 _o5; omega)),
        ho03.2.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC_p14 u; have _o2 := ho06.2.2.2.2.2.1.count_eq (a := u); have _o3 := ho05.2.2.2.2.2.1.count_eq (a := u)
          have _o4 := ho04.2.2.2.2.2.1.count_eq (a := u); have _o5 := hrel12.2.count_eq (a := u); have _o6 := hrel9.2.count_eq (a := u)
          ; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6; omega)),
        ho02.2.2.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC_p14 u; have _o2 := ho06.2.2.2.2.2.1.count_eq (a := u); have _o3 := ho05.2.2.2.2.2.1.count_eq (a := u)
          have _o4 := ho04.2.2.2.2.2.1.count_eq (a := u); have _o5 := hrel12.2.count_eq (a := u); have _o6 := hrel9.2.count_eq (a := u)
          have _o7 := ho03.2.2.2.2.1.count_eq (a := u); have _o8 := hr4_cnt u; have _o9 := W4_Toom4_Square.count_drop_le r3 3 u
          have _o10 := hr4_2s_cnt u
          ; simp only [W4_Toom4_Sem.optL, r4_133, r3_133, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10; omega)),
        ho01.2.2.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC_p14 u; have _o2 := ho06.2.2.2.2.2.1.count_eq (a := u); have _o3 := ho05.2.2.2.2.2.1.count_eq (a := u)
          have _o4 := ho04.2.2.2.2.2.1.count_eq (a := u); have _o5 := ha4p.2.count_eq (a := u); have _o6 := hrel12.2.count_eq (a := u); have _o7 := hrel9.2.count_eq (a := u)
          have _o8 := ho03.2.2.2.2.1.count_eq (a := u); have _o9 := ha3p.2.count_eq (a := u); have _o10 := ho02.2.2.2.2.2.1.count_eq (a := u); have _o11 := hrel4.2.count_eq (a := u)
          have _o12 := hrs1.2.2.count_eq (a := u); have _o13 := hg1.2.2.count_eq (a := u); have _o14 := hr4_cnt u; have _o15 := hr4_2s_cnt u
          ; simp only [r4_133, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 _o12 _o13 _o14 _o15 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 _o12 _o13 _o14 _o15; omega))]
  have hs6_r3 : NegR3Val y0r y1 y2 y3 r3 s6.basis :=
    ⟨(hfr6_noR5 r3 (fun u => by simp only [List.count_append]; clear * -; omega) _ (headD_drop_mem r3 0 (by omega))).trans
       ((hfr2_r3 _ (headD_drop_mem r3 0 (by omega))).trans hv3.1),
     (hfr6_noR5 r3 (fun u => by simp only [List.count_append]; clear * -; omega) _ (headD_drop_mem r3 1 (by omega))).trans
       ((hfr2_r3 _ (headD_drop_mem r3 1 (by omega))).trans hv3.2.1),
     (hfr6_noR5 r3 (fun u => by simp only [List.count_append]; clear * -; omega) _ (headD_drop_mem r3 2 (by omega))).trans
       ((hfr2_r3 _ (headD_drop_mem r3 2 (by omega))).trans hv3.2.2.1),
     (regValue_congr (r3.drop 3) _ _ (fun q hq =>
       (hfr6_noR5 r3 (fun u => by simp only [List.count_append]; clear * -; omega) q (List.mem_of_mem_drop hq)).trans
         (hfr2_r3 q (List.mem_of_mem_drop hq)))).trans hv3.2.2.2⟩
  refine ⟨⟨s6, rfl, by rw [ho06.1, ho05.1, ho04.1, ho03.1, ho02.1, ho01.1],
    hvr_r1_1.trans hs6_r1,
    (regValue_congr r2_2 _ _ (hfr6_noR5 r2_2 (fun u => by simp only [List.count_append]; clear * -; omega))).trans hs2_r2_2,
    hs6_r3,
    (regValue_congr r4_2s _ _ (hfr6_noR5 r4_2s (fun u => by simp only [List.count_append]; clear * -; omega))).trans hs2_r4_2s,
    hs6_r5,
    hs2_k01.congr (hfr6_noR5 _ (fun u => by simp only [List.count_append]; clear * -; omega)),
    hs2_k02.congr (hfr6_noR5 _ (fun u => by simp only [List.count_append]; clear * -; omega)),
    hs3_k03.congr (fun q hq => (ho06.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC_p14 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 ⊢; clear * - _o1; omega) hq)).trans
      ((hfr5_not _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
      (ho04.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC_p14 u; have _o2 := ho06.2.2.2.2.2.1.count_eq (a := u); have _o3 := ho05.2.2.2.2.2.1.count_eq (a := u)
        ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hq)))),
    hs4_k04.congr (fun q hq => (ho06.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC_p14 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 ⊢; clear * - _o1; omega) hq)).trans
      (hfr5_not _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq)),
    hs6_k05, hs6_k06, hs6_p15_0, hfr6_all⟩,
    ⟨ho01.2.2.2.1, hpl_p2, by rw [← hl_r2_1]; exact ho01.2.2.2.2.1, hk1_01⟩,
    ⟨hpl_p5, by rw [← hl_r4_133]; exact ho02.2.2.2.2.1, hk1_02⟩,
    ⟨hpl_p8, by rw [← hr1]; exact ho03.2.2.2.1, hk1_03⟩,
    ⟨hpl_p11, by rw [← hr1]; exact ho04.2.2.2.2.1, hk1_04⟩,
    ⟨hpl_p13, by rw [← show (r5.drop 4).length = 132 by simp [hr5]]; exact ho05.2.2.2.2.1, hk1_05⟩,
    ⟨hpl_p14, by rw [← hr1]; exact ho06.2.2.2.2.1, hk1_06⟩,
    ⟨hpl_p15, hl_r1_1, hl_r2_2, by simp [r4_2s, hr4]⟩,
    hC_p15⟩

/-- Forward Block 2 (Ops 07–11 + `q11s`) of `toom4InterpFwdR34`. -/
private theorem interpFwdR34_B2
    (y3_0 : Wire) (r0Hi r6Hi r3 r1_1 r4_2 r5 : List Wire) (p0 : Pool)
    (r3_1 r3_2 r3_3 : List Wire) (z4 : Wire)
    (p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Pool)
    (q07 q08 q09 q10 q11 : Program) (k07 k08 k09 k10 k11 : List BankEntry)
    (hnd : ([y3_0] ++ r6Hi ++ r0Hi ++ r3 ++ r1_1 ++ r4_2 ++ r5 ++ p0).Nodup)
    (hr0 : r0Hi.length = 125) (hr6 : r6Hi.length = 126)
    (hr3 : r3.length = 136) (hr1_1 : r1_1.length = 131) (hr4_2 : r4_2.length = 134) (hr5 : r5.length = 136)
    (hlb_p0 : 73 ≤ p0.length)
    (h07 : addKBC r1_1 (r3.drop 2) none none p0 = (q07, k07, p1))
    (ha08 : alloc1 p1 = (z4, p2))
    (h08 : addKBC (y3_0 :: z4 :: r6Hi) (r3.drop 6) none none p2 = (q08, k08, p3))
    (hrp4 : release1 z4 p3 = p4)
    (h09 : addKBC r0Hi (r3.drop 3) none none p4 = (q09, k09, p5))
    (he_r3_1 : rshiftRelease r3 2 p5 = (r3_1, p6))
    (h10 : subKBC r3_1 (r5.drop 2) none none p6 = (q10, k10, p7))
    (he_r3_2 : lshiftAlloc r3_1 1 p7 = (r3_2, p8))
    (h11 : addKBC r4_2 r3_2 none none p8 = (q11, k11, p9))
    (he_r3_3 : rshiftRelease r3_2 1 p9 = (r3_3, p10))
    (hrp11 : release1 ((r3_3.drop 133).headD 0) p10 = p11)
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hv0 : regValue r0Hi s0.basis = (y0r * y0r + y0r) / 2)
    (hv6 : regValue r6Hi s0.basis = (y3 * y3) / 4)
    (hv3 : NegR3Val y0r y1 y2 y3 r3 s0.basis)
    (hv1_1 : regValue r1_1 s0.basis = W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3)
    (hv4_2 : regValue r4_2 s0.basis = iv_S2 y0r y1 y2 y3)
    (hv5 : regValue r5 s0.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3)
    (hp0_0 : AllZero p0 s0.basis) :
    let b132 := (r3_3.drop 132).headD 0
    let b133 := (r3_3.drop 133).headD 0
    let r3_132 := r3_3.take 132
    (∃ out : State,
      run (q07 ++ q08 ++ q09 ++ q10 ++ q11 ++ [.CX b132 b133]) m s0 = out ∧
      out.phase = s0.phase ∧
      regValue r3_132 out.basis = ivR34_n3c4 y1 y2 y3 % 2 ^ 132 ∧
      out.basis b132 = decide (0 < iv_c4 y1 y2 y3) ∧
      regValue r5 out.basis = W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3 ∧
      AddKbcKept (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) (2 * ivR34_nr3 y0r y1 y2 y3) false k07 out.basis ∧
      AddKbcKept (iv_c6 y3) (ivR34_nb7 y0r y1 y2 y3 / 2 ^ 4) false k08 out.basis ∧
      AddKbcKept ((y0r * y0r + y0r) / 2) (ivR34_nb8 y0r y1 y2 y3 / 2) false k09 out.basis ∧
      SubKbcKept (ivR34_nb9 y0r y1 y2 y3) (W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 / 2 ^ 2) false k10 out.basis ∧
      AddKbcKept (iv_S2 y0r y1 y2 y3) ((2 * ivR34_nb9 y0r y1 y2 y3) % 2 ^ 135) false k11 out.basis ∧
      AllZero p11 out.basis ∧
      ∀ q, q ∉ r3 ++ r5 ++ p0 → out.basis q = s0.basis q) ∧
    (p1.length + k07.length = p0.length ∧ KbcLayout 0 134 p1.length k07 ∧ k07.length ≤ 1) ∧
    (p3.length + k08.length + 1 = p1.length ∧ KbcLayout 0 130 p3.length k08 ∧ k08.length ≤ 1) ∧
    (p5.length + k09.length = p3.length + 1 ∧ KbcLayout 0 133 p5.length k09 ∧ k09.length ≤ 1) ∧
    (p7.length + k10.length = p5.length + 2 ∧ KbcLayout 0 134 p7.length k10 ∧ k10.length ≤ 1) ∧
    (p9.length + k11.length + 1 = p7.length ∧ KbcLayout 0 135 p9.length k11 ∧ k11.length ≤ 1) ∧
    (p11.length = p9.length + 2 ∧ r3_132.length = 132) ∧
    (∀ w, r3_132.count w + [b132].count w + r5.count w +
      (keptWires k07).count w + (keptWires k08).count w + (keptWires k09).count w +
      (keptWires k10).count w + (keptWires k11).count w + p11.count w =
      r3.count w + r5.count w + p0.count w) := by
  intro b132 b133 r3_132
  have F := W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3
  have R34 := r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3
  obtain ⟨mx5, mcx, hrun⟩ := run_append2 _ _ m s0; rw [hrun]; clear hrun
  obtain ⟨mx4, m11, hrun⟩ := run_append2 _ _ mx5 s0; rw [hrun]; clear hrun
  obtain ⟨mx3, m10, hrun⟩ := run_append2 _ _ mx4 s0; rw [hrun]; clear hrun
  obtain ⟨mx2, m09, hrun⟩ := run_append2 _ _ mx3 s0; rw [hrun]; clear hrun
  obtain ⟨m07, m08, hrun⟩ := run_append2 _ _ mx2 s0; rw [hrun]; clear hrun
  -- Op 07: addKBC r1_1 (r3.drop 2)
  have hk1_07 : k07.length ≤ 1 := by
    have := addKBC_kept_le_one r1_1 (r3.drop 2) none none p0 (by simp [hr3]) (by omega) (by simp [hr3]; omega)
    rw [h07] at this; exact this
  have hnd07 : (r1_1 ++ r3.drop 2 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p0).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := W4_Toom4_Square.count_drop_le r3 2 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 ⊢; clear * - _o1; omega
  have ho07 := addKBC_spec r1_1 (r3.drop 2) none none p0 hnd07 (by simp [hr3]) (by simp [hr3]; omega)
    (le_kbcCap_of_le_two_mul (by simp [hr3]; omega)) s0 m07 hp0_0
  rw [h07] at ho07; dsimp only at ho07
  generalize hs1e : run q07 m07 s0 = s1 at *
  have hpl_p1 : p1.length + k07.length = p0.length := by
    have := perm_len_k_r34 ho07.2.2.2.2.2.1; omega
  have hC_p1 : ∀ w, (keptWires k07).count w + p1.count w = p0.count w := fun w => by
    have _o1 := ho07.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega
  have hs0_r3d2 : regValue (r3.drop 2) s0.basis = 2 * ivR34_nr3 y0r y1 y2 y3 := by
    have hd : r3.drop 2 = (r3.drop 2).headD 0 :: r3.drop 3 := by
      rcases r3 with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp at hr3 ⊢
    rw [hd, regValue_cons_eq, hv3.2.2.1, Bool.toNat_false, Nat.zero_add, hv3.2.2.2]; rfl
  have hs1_r3d2 : regValue (r3.drop 2) s1.basis = ivR34_nb7 y0r y1 y2 y3 := by
    rw [ho07.2.1, show (r3.drop 2).length = 134 by simp [hr3], hs0_r3d2, hv1_1, optBit_none, Bool.toNat_false, Nat.add_zero]
    exact R34.2.2.1
  have hs1_k07 : AddKbcKept (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) (2 * ivR34_nr3 y0r y1 y2 y3) false k07 s1.basis := by
    simpa [hv1_1, hs0_r3d2, optBit_none] using ho07.2.2.2.1
  have hs1_p1_0 : AllZero p1 s1.basis :=
    allZero_frame_r34 ho07.2.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC_p1 u; have _o2 := W4_Toom4_Square.count_drop_le r3 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hw hm)
      (allZero_sub_r34 (fun w => by have _o1 := ho07.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hp0_0)
  have hfr1_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r1_1 ++ r4_2 ++ r5).count w) →
      ∀ q ∈ sub, s1.basis q = s0.basis q := fun sub hle q hq =>
    ho07.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC_p1 u; have _o3 := W4_Toom4_Square.count_drop_le r3 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hq)
  -- Op 08: addKBC (y3_0 :: z4 :: r6Hi) (r3.drop 6)
  have ha8p := alloc1_perm p1 (by omega); rw [ha08] at ha8p; dsimp only at ha8p
  have hs1_z4 : s1.basis z4 = false := hs1_p1_0 z4 (ha8p.2.subset (by simp))
  have hs1_p2_0 : AllZero p2 s1.basis := fun w hw => hs1_p1_0 w (ha8p.2.subset (by simp [hw]))
  have hC_p2 : ∀ w, (keptWires k07).count w + [z4].count w + p2.count w = p0.count w := fun w => by
    have _o1 := hC_p1 w; have _o2 := ha8p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  clear hC_p1
  have hk1_08 : k08.length ≤ 1 := by
    have := addKBC_kept_le_one (y3_0 :: z4 :: r6Hi) (r3.drop 6) none none p2 (by simp [hr3]) (by omega) (by simp [hr3]; omega)
    rw [h08] at this; exact this
  have hnd08 : (y3_0 :: z4 :: r6Hi ++ r3.drop 6 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p2).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC_p2 w; have _o2 := W4_Toom4_Square.count_drop_le r3 6 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have ho08 := addKBC_spec (y3_0 :: z4 :: r6Hi) (r3.drop 6) none none p2 hnd08 (by simp [hr3]) (by simp [hr3]; omega)
    (le_kbcCap_of_le_two_mul (by simp [hr3]; omega)) s1 m08 hs1_p2_0
  rw [h08] at ho08; dsimp only at ho08
  generalize hs2e : run q08 m08 s1 = s2 at *
  have hrel4 := release1_perm z4 p3; rw [hrp4] at hrel4
  have hpl_p3 : p3.length + k08.length + 1 = p1.length := by
    have := perm_len_k_r34 ho08.2.2.2.2.2.1; omega
  have hpl_p4 : p4.length = p3.length + 1 := by omega
  have hC_p4 : ∀ w, (keptWires k07).count w + (keptWires k08).count w + p4.count w = p0.count w := fun w => by
    have _o1 := hC_p2 w; have _o2 := ho08.2.2.2.2.2.1.count_eq (a := w); have _o3 := hrel4.2.count_eq (a := w)
    ; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega
  clear hC_p2
  have hs1_c6 : regValue (y3_0 :: z4 :: r6Hi) s1.basis = iv_c6 y3 := by
    rw [regValue_cons_eq, regValue_cons_eq, hfr1_not [y3_0] (fun u => by simp only [List.count_append]; clear * -; omega) y3_0 (by simp), hy3_0,
        hs1_z4, Bool.toNat_false, Nat.zero_add,
        regValue_congr r6Hi _ _ (hfr1_not r6Hi (fun u => by simp only [List.count_append]; clear * -; omega)), hv6]
    exact c6_val_eq y3
  have hd24 : (r3.drop 2).drop 4 = r3.drop 6 := by rw [List.drop_drop]
  have hs1_r3d6 : regValue (r3.drop 6) s1.basis = ivR34_nb7 y0r y1 y2 y3 / 2 ^ 4 := by
    rw [← hd24, regValue_drop_eq, hs1_r3d2]
  have hs2_r3d2 : regValue (r3.drop 2) s2.basis = ivR34_nb8 y0r y1 y2 y3 := by
    rw [regValue_drop_take_split (r3.drop 2) 4 s2.basis,
        regValue_congr ((r3.drop 2).take 4) _ _ (fun q hq => ho08.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p4 u; have := count_take_drop_eq (r3.drop 2) 4 u; rw [hd24] at this
          have := W4_Toom4_Square.count_drop_le r3 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)),
        hd24, ho08.2.1, show (r3.drop 6).length = 130 by simp [hr3], hs1_r3d6, hs1_c6, optBit_none, Bool.toNat_false, Nat.add_zero]
    have hlo : regValue ((r3.drop 2).take 4) s1.basis = ivR34_nb7 y0r y1 y2 y3 % 2 ^ 4 := by
      have hsp := regValue_drop_take_split (r3.drop 2) 4 s1.basis
      have hlt : regValue ((r3.drop 2).take 4) s1.basis < 2 ^ 4 := by
        have := regValue_lt ((r3.drop 2).take 4) s1.basis
        rw [List.length_take, Nat.min_eq_left (by simp [hr3])] at this; exact this
      rw [hs1_r3d2] at hsp; omega
    rw [hlo]; exact R34.2.2.2.1
  have hs2_k08 : AddKbcKept (iv_c6 y3) (ivR34_nb7 y0r y1 y2 y3 / 2 ^ 4) false k08 s2.basis := by
    simpa [hs1_c6, hs1_r3d6, optBit_none] using ho08.2.2.2.1
  have hs2_p4_0 : AllZero p4 s2.basis :=
    allZero_release1_r34 hrp4
      ((ho08.2.2.2.2.2.2 z4 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC_p4 u; have _o2 := hrel4.2.count_eq (a := u); have _o3 := ho08.2.2.2.2.2.1.count_eq (a := u)
        have _o4 := W4_Toom4_Square.count_drop_le r3 6 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 ⊢; clear * - _o1 _o2 _o3 _o4; omega) (by simp : z4 ∈ [z4]))).trans hs1_z4)
      (allZero_frame_r34 ho08.2.2.2.2.2.2 (fun w hw hm =>
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have _o1 := hC_p4 u; have _o2 := hrel4.2.count_eq (a := u); have _o3 := W4_Toom4_Square.count_drop_le r3 6 u
          ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hw hm)
        (allZero_sub_r34 (fun w => by have _o1 := ho08.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hs1_p2_0))
  have hfr2_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r1_1 ++ r4_2 ++ r5 ++ keptWires k07).count w) →
      ∀ q ∈ sub, s2.basis q = s1.basis q := fun sub hle q hq =>
    ho08.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC_p4 u; have _o3 := W4_Toom4_Square.count_drop_le r3 6 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hq)
  -- Op 09: addKBC r0Hi (r3.drop 3)
  have hk1_09 : k09.length ≤ 1 := by
    have := addKBC_kept_le_one r0Hi (r3.drop 3) none none p4 (by simp [hr3]) (by omega) (by simp [hr3]; omega)
    rw [h09] at this; exact this
  have hnd09 : (r0Hi ++ r3.drop 3 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p4).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC_p4 w; have _o2 := W4_Toom4_Square.count_drop_le r3 3 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have ho09 := addKBC_spec r0Hi (r3.drop 3) none none p4 hnd09 (by simp; omega) (by simp; omega)
    (le_kbcCap_of_le_two_mul (by simp; omega)) s2 m09 hs2_p4_0
  rw [h09] at ho09; dsimp only at ho09
  generalize hs3e : run q09 m09 s2 = s3 at *
  have hpl_p5 : p5.length + k09.length = p3.length + 1 := by
    have := perm_len_k_r34 ho09.2.2.2.2.2.1; omega
  have hC_p5 : ∀ w, (keptWires k07).count w + (keptWires k08).count w + (keptWires k09).count w + p5.count w = p0.count w := fun w => by
    have _o1 := hC_p4 w; have _o2 := ho09.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  clear hC_p4
  have hd21 : (r3.drop 2).drop 1 = r3.drop 3 := by rw [List.drop_drop]
  have hs2_r3d3 : regValue (r3.drop 3) s2.basis = ivR34_nb8 y0r y1 y2 y3 / 2 := by
    rw [← hd21, regValue_drop_eq, hs2_r3d2]; rfl
  have hs2_r0 : regValue r0Hi s2.basis = (y0r * y0r + y0r) / 2 :=
    (regValue_congr r0Hi _ _ (fun q hq => (hfr2_not r0Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans (hfr1_not r0Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq))).trans hv0
  have hs3_r3d2 : regValue (r3.drop 2) s3.basis = ivR34_nb9 y0r y1 y2 y3 := by
    rw [regValue_drop_take_split (r3.drop 2) 1 s3.basis,
        regValue_congr ((r3.drop 2).take 1) _ _ (fun q hq => ho09.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p5 u; have := count_take_drop_eq (r3.drop 2) 1 u; rw [hd21] at this
          have := W4_Toom4_Square.count_drop_le r3 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)),
        hd21, ho09.2.1, show (r3.drop 3).length = 133 by simp [hr3], hs2_r3d3, hs2_r0, optBit_none, Bool.toNat_false, Nat.add_zero]
    have hlo : regValue ((r3.drop 2).take 1) s2.basis = ivR34_nb8 y0r y1 y2 y3 % 2 := by
      have hsp := regValue_drop_take_split (r3.drop 2) 1 s2.basis
      have hlt : regValue ((r3.drop 2).take 1) s2.basis < 2 ^ 1 := by
        have := regValue_lt ((r3.drop 2).take 1) s2.basis
        rw [List.length_take, Nat.min_eq_left (by simp [hr3])] at this; exact this
      rw [hs2_r3d2] at hsp; omega
    rw [hlo, Nat.pow_one]; exact R34.2.2.2.2.1.1
  have hs3_k09 : AddKbcKept ((y0r * y0r + y0r) / 2) (ivR34_nb8 y0r y1 y2 y3 / 2) false k09 s3.basis := by
    simpa [hs2_r0, hs2_r3d3, optBit_none] using ho09.2.2.2.1
  have hs3_p5_0 : AllZero p5 s3.basis :=
    allZero_frame_r34 ho09.2.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC_p5 u; have _o2 := W4_Toom4_Square.count_drop_le r3 3 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hw hm)
      (allZero_sub_r34 (fun w => by have _o1 := ho09.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hs2_p4_0)
  have hfr3_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r1_1 ++ r4_2 ++ r5 ++ keptWires k07 ++ keptWires k08).count w) →
      ∀ q ∈ sub, s3.basis q = s2.basis q := fun sub hle q hq =>
    ho09.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC_p5 u; have _o3 := W4_Toom4_Square.count_drop_le r3 3 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hq)
  -- rshiftRelease r3 2 p5 -> (r3_1, p6)
  have hs3_r3_low : ∀ j, j < 2 → s3.basis ((r3.drop j).headD 0) = false := fun j hj => by
    have hnd3 : r3.Nodup := nodup_of_count_le_local hnd fun u => by simp only [List.count_append]; clear * -; omega
    have hm := headD_drop_mem r3 j (by omega)
    have hdj : (r3.drop j).headD 0 ∉ r3.drop 2 ∧ (r3.drop j).headD 0 ∉ r3.drop 3 ∧ (r3.drop j).headD 0 ∉ r3.drop 6 :=
      ⟨headD_drop_not_mem_drop r3 j 2 hnd3 (by omega), headD_drop_not_mem_drop r3 j 3 hnd3 (by omega), headD_drop_not_mem_drop r3 j 6 hnd3 (by omega)⟩
    have h32 : s3.basis ((r3.drop j).headD 0) = s2.basis ((r3.drop j).headD 0) :=
      ho09.2.2.2.2.2.2 _ (by simp only [W4_Toom4_Sem.optL, List.append_nil, List.mem_append, not_or]; exact ⟨hdj.2.1,
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have _o1 := hC_p5 u; simp only [List.count_append]; clear * - _o1; omega) hm⟩)
    have h21 : s2.basis ((r3.drop j).headD 0) = s1.basis ((r3.drop j).headD 0) :=
      ho08.2.2.2.2.2.2 _ (by simp only [W4_Toom4_Sem.optL, List.append_nil, List.mem_append, not_or]; exact ⟨hdj.2.2,
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have _o1 := hC_p5 u; have _o2 := ho09.2.2.2.2.2.1.count_eq (a := u); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hm⟩)
    have h10 : s1.basis ((r3.drop j).headD 0) = s0.basis ((r3.drop j).headD 0) :=
      ho07.2.2.2.2.2.2 _ (by simp only [W4_Toom4_Sem.optL, List.append_nil, List.mem_append, not_or]; exact ⟨hdj.1,
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have _o1 := hC_p5 u; have _o2 := ho09.2.2.2.2.2.1.count_eq (a := u); have _o3 := ho08.2.2.2.2.2.1.count_eq (a := u)
          have _o4 := hrel4.2.count_eq (a := u); have _o5 := ha8p.2.count_eq (a := u)
          ; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 ⊢; clear * - _o1 _o2 _o3 _o4 _o5; omega) hm⟩)
    rw [h32, h21, h10]
    interval_cases j
    · exact hv3.1
    · exact hv3.2.1
  have hs3_r3_full : regValue r3 s3.basis = 2 ^ 2 * ivR34_nb9 y0r y1 y2 y3 := by
    rw [regValue_drop_take_split r3 2 s3.basis, hs3_r3d2]
    have htk : regValue (r3.take 2) s3.basis = 0 := by
      rcases r3 with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp at hr3 ⊢
      have h0 := hs3_r3_low 0 (by decide); have h1 := hs3_r3_low 1 (by decide)
      simp at h0 h1; exact ⟨h0, h1⟩
    rw [htk, Nat.zero_add]
  have hrs1 := rshiftRelease_perm r3 2 p5 (by omega); rw [he_r3_1] at hrs1; dsimp only at hrs1
  have hl_r3_1 : r3_1.length = 134 := by omega
  have hpl_p6 : p6.length = p5.length + 2 := by omega
  obtain ⟨hvr_r3_1, hs3_p6_0⟩ := rshiftRelease_val_allZero he_r3_1
    (by rw [hs3_r3_full]; exact (W4_Toom4_L2.l2_rsh 2 _).1) hs3_p5_0
  have hs3_r3_1 : regValue r3_1 s3.basis = ivR34_nb9 y0r y1 y2 y3 := by
    rw [hvr_r3_1, hs3_r3_full]; exact (W4_Toom4_L2.l2_rsh 2 _).2
  have hC_p6 : ∀ w, r3_1.count w + (keptWires k07).count w + (keptWires k08).count w +
      (keptWires k09).count w + p6.count w = r3.count w + p0.count w := fun w => by
    have _o1 := hC_p5 w; have _o2 := hrs1.2.2.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  clear hC_p5
  -- Op 10: subKBC r3_1 (r5.drop 2)
  have hk1_10 : k10.length ≤ 1 := by
    have := subKBC_kept_le_one r3_1 (r5.drop 2) none none p6 (by simp [hr5]) (by omega) (by simp [hr5]; omega)
    rw [h10] at this; exact this
  have hnd10 : (r3_1 ++ r5.drop 2 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p6).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC_p6 w; have _o2 := W4_Toom4_Square.count_drop_le r5 2 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have ho10 := subKBC_spec r3_1 (r5.drop 2) none none p6 hnd10 (by simp; omega) (by simp; omega)
    (le_kbcCap_of_le_two_mul (by simp; omega)) s3 m10 hs3_p6_0
  rw [h10] at ho10; dsimp only at ho10
  generalize hs4e : run q10 m10 s3 = s4 at *
  have hpl_p7 : p7.length + k10.length = p5.length + 2 := by
    have := perm_len_k_r34 ho10.2.2.2.2.2.1; omega
  have hC_p7 : ∀ w, r3_1.count w + (keptWires k07).count w + (keptWires k08).count w +
      (keptWires k09).count w + (keptWires k10).count w + p7.count w = r3.count w + p0.count w := fun w => by
    have _o1 := hC_p6 w; have _o2 := ho10.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  clear hC_p6
  have hs3_r5_v : regValue r5 s3.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 :=
    (regValue_congr r5 _ _ (fun q hq =>
      (hfr3_not r5 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
      ((hfr2_not r5 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
       (hfr1_not r5 (fun u => by simp only [List.count_append]; clear * -; omega) q hq)))).trans hv5
  have hs4_r5 : regValue r5 s4.basis = W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3 := by
    rw [regValue_drop_take_split r5 2 s4.basis,
        regValue_congr (r5.take 2) _ _ (fun q hq => ho10.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have _o1 := hC_p7 u; have _o2 := count_take_drop_eq r5 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hq)),
        ho10.2.1, show (r5.drop 2).length = 134 by simp [hr5], regValue_drop_eq, hs3_r5_v, hs3_r3_1,
        optBit_none, Bool.toNat_false, Nat.add_zero]
    have hlo : regValue (r5.take 2) s3.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 % 2 ^ 2 := by
      have hsp := regValue_drop_take_split r5 2 s3.basis
      have hlt : regValue (r5.take 2) s3.basis < 2 ^ 2 := by
        have := regValue_lt (r5.take 2) s3.basis
        rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
      rw [hs3_r5_v] at hsp; omega
    rw [hlo]; exact R34.2.2.2.2.2.1
  have hs4_k10 : SubKbcKept (ivR34_nb9 y0r y1 y2 y3) (W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 / 2 ^ 2) false k10 s4.basis := by
    simpa [hs3_r3_1, regValue_drop_eq, hs3_r5_v, optBit_none] using ho10.2.2.2.1
  have hs4_p7_0 : AllZero p7 s4.basis :=
    allZero_frame_r34 ho10.2.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC_p7 u; have _o2 := W4_Toom4_Square.count_drop_le r5 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hw hm)
      (allZero_sub_r34 (fun w => by have _o1 := ho10.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hs3_p6_0)
  have hfr4_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r1_1 ++ r3_1 ++ r4_2 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09).count w) →
      ∀ q ∈ sub, s4.basis q = s3.basis q := fun sub hle q hq =>
    ho10.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC_p7 u; have _o3 := W4_Toom4_Square.count_drop_le r5 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hq)
  -- lshiftAlloc r3_1 1 p7 -> (r3_2, p8)
  have hlsh := lshiftAlloc_perm r3_1 1 p7 (by omega); rw [he_r3_2] at hlsh; dsimp only at hlsh
  have hl_r3_2 : r3_2.length = 135 := by omega
  have hpl_p8 : p8.length = p7.length - 1 := by omega
  obtain ⟨hvl_r3_2, hs4_p8_0⟩ := lshiftAlloc_val_allZero he_r3_2 (by omega) hs4_p7_0
  have hs4_r3_2 : regValue r3_2 s4.basis = (2 * ivR34_nb9 y0r y1 y2 y3) % 2 ^ 135 := by
    rw [hvl_r3_2, regValue_congr r3_1 _ _ (hfr4_not r3_1 (fun u => by simp only [List.count_append]; clear * -; omega)), hs3_r3_1]
    have hlt := R34.2.2.2.2.1.2
    rw [Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
  have hC_p8 : ∀ w, r3_2.count w + (keptWires k07).count w + (keptWires k08).count w +
      (keptWires k09).count w + (keptWires k10).count w + p8.count w = r3.count w + p0.count w := fun w => by
    have _o1 := hC_p7 w; have _o2 := hlsh.2.2.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  clear hC_p7
  -- Op 11: addKBC r4_2 r3_2
  have hk1_11 : k11.length ≤ 1 := by
    have := addKBC_kept_le_one r4_2 r3_2 none none p8 (by omega) (by omega) (by omega)
    rw [h11] at this; exact this
  have hnd11 : (r4_2 ++ r3_2 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p8).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC_p8 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 ⊢; clear * - _o1; omega
  have ho11 := addKBC_spec r4_2 r3_2 none none p8 hnd11 (by omega) (by omega)
    (le_kbcCap_of_le_two_mul (by omega)) s4 m11 hs4_p8_0
  rw [h11] at ho11; dsimp only at ho11
  generalize hs5e : run q11 m11 s4 = s5 at *
  have hpl_p9 : p9.length + k11.length + 1 = p7.length := by
    have := perm_len_k_r34 ho11.2.2.2.2.2.1; omega
  have hC_p9 : ∀ w, r3_2.count w + (keptWires k07).count w + (keptWires k08).count w +
      (keptWires k09).count w + (keptWires k10).count w + (keptWires k11).count w + p9.count w =
      r3.count w + p0.count w := fun w => by
    have _o1 := hC_p8 w; have _o2 := ho11.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  clear hC_p8
  have hs4_r4_2 : regValue r4_2 s4.basis = iv_S2 y0r y1 y2 y3 :=
    (regValue_congr r4_2 _ _ (fun q hq =>
      (hfr4_not r4_2 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
      ((hfr3_not r4_2 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
      ((hfr2_not r4_2 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
       (hfr1_not r4_2 (fun u => by simp only [List.count_append]; clear * -; omega) q hq))))).trans hv4_2
  have hs5_r3_2 : regValue r3_2 s5.basis = 2 * ivR34_n3c4 y1 y2 y3 % 2 ^ 135 := by
    rw [ho11.2.1, hl_r3_2, hs4_r3_2, hs4_r4_2, optBit_none, Bool.toNat_false, Nat.add_zero]
    rw [Nat.add_comm]; exact R34.2.2.2.2.2.2.1.1
  have hs5_k11 : AddKbcKept (iv_S2 y0r y1 y2 y3) ((2 * ivR34_nb9 y0r y1 y2 y3) % 2 ^ 135) false k11 s5.basis := by
    simpa [hs4_r4_2, hs4_r3_2, optBit_none] using ho11.2.2.2.1
  have hs5_p9_0 : AllZero p9 s5.basis :=
    allZero_frame_r34 ho11.2.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC_p9 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 ⊢; clear * - _o1; omega) hw hm)
      (allZero_sub_r34 (fun w => by have _o1 := ho11.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hs4_p8_0)
  -- rshiftRelease r3_2 1 p9 -> (r3_3, p10)
  have hrs2 := rshiftRelease_perm r3_2 1 p9 (by omega); rw [he_r3_3] at hrs2; dsimp only at hrs2
  have hl_r3_3 : r3_3.length = 134 := by omega
  have hpl_p10 : p10.length = p9.length + 1 := by omega
  have h_n3c4_lt : ivR34_n3c4 y1 y2 y3 < 2 ^ 134 := by unfold ivR34_n3c4; omega
  have hs5_r3_2_ev : regValue r3_2 s5.basis = 2 * ivR34_n3c4 y1 y2 y3 := by
    rw [hs5_r3_2, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hvr_r3_3, hs5_p10_0⟩ := rshiftRelease_val_allZero he_r3_3
    (by rw [hs5_r3_2_ev]; exact (W4_Toom4_L2.l2_rsh 1 _).1) hs5_p9_0
  have hs5_r3_3 : regValue r3_3 s5.basis = ivR34_n3c4 y1 y2 y3 := by
    rw [hvr_r3_3, hs5_r3_2_ev]; exact (W4_Toom4_L2.l2_rsh 1 _).2
  have hC_p10 : ∀ w, r3_3.count w + (keptWires k07).count w + (keptWires k08).count w +
      (keptWires k09).count w + (keptWires k10).count w + (keptWires k11).count w + p10.count w =
      r3.count w + p0.count w := fun w => by
    have _o1 := hC_p9 w; have _o2 := hrs2.2.2.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  clear hC_p9
  -- CX b132 b133 and release1 b133
  have ht2 := top2_bits_eq r3_3 132 (by omega) s5.basis
  rw [hs5_r3_3] at ht2
  have hc4_lt : iv_c4 y1 y2 y3 < 2 ^ 130 := F.l12
  have hb132_val : s5.basis b132 = decide (0 < iv_c4 y1 y2 y3) := by
    have h1 : (s5.basis b132).toNat = ivR34_n3c4 y1 y2 y3 / 2 ^ 132 % 2 := ht2.1
    unfold ivR34_n3c4 at h1
    generalize hc : iv_c4 y1 y2 y3 = c at hc4_lt h1 ⊢
    by_cases h0 : c = 0
    · rw [h0] at h1 ⊢; cases hb : s5.basis b132 <;> simp [hb] at h1 ⊢
    · have hpos : 0 < c := by omega
      have hmod : (2 ^ 134 - 3 * c) % 2 ^ 134 = 2 ^ 134 - 3 * c := Nat.mod_eq_of_lt (by omega)
      have hdiv : (2 ^ 134 - 3 * c) / 2 ^ 132 = 3 := by omega
      rw [decide_eq_true hpos]; rw [hmod, hdiv] at h1
      cases hb : s5.basis b132 <;> simp [hb] at h1 ⊢
  have hb133_val : s5.basis b133 = decide (0 < iv_c4 y1 y2 y3) := by
    have h2 : (s5.basis b133).toNat = ivR34_n3c4 y1 y2 y3 / 2 ^ 133 := ht2.2
    unfold ivR34_n3c4 at h2
    generalize hc : iv_c4 y1 y2 y3 = c at hc4_lt h2 ⊢
    by_cases h0 : c = 0
    · rw [h0] at h2 ⊢; cases hb : s5.basis b133 <;> simp [hb] at h2 ⊢
    · have hpos : 0 < c := by omega
      have hmod : (2 ^ 134 - 3 * c) % 2 ^ 134 = 2 ^ 134 - 3 * c := Nat.mod_eq_of_lt (by omega)
      rw [decide_eq_true hpos]; rw [hmod] at h2
      cases hb : s5.basis b133 <;> simp [hb] at h2 ⊢; omega
  have hcx := r34_run_CX b132 b133 s5 mcx
  generalize hs6e : run [.CX b132 b133] mcx s5 = s6 at *
  have hs6_b133 : s6.basis b133 = false := by rw [hcx.2.1, hb132_val, hb133_val]; simp
  have hct2 : ∀ w, r3_132.count w + [b132].count w + [b133].count w = r3_3.count w :=
    count_top2_eq r3_3 132 (by omega)
  have hrel11 := release1_perm b133 p10; rw [hrp11] at hrel11
  have hpl_p11 : p11.length = p9.length + 2 := by omega
  have hC_p11 : ∀ w, r3_132.count w + [b132].count w + r5.count w +
      (keptWires k07).count w + (keptWires k08).count w + (keptWires k09).count w +
      (keptWires k10).count w + (keptWires k11).count w + p11.count w =
      r3.count w + r5.count w + p0.count w := fun w => by
    have _o1 := hC_p10 w; have _o2 := hct2 w; have _o3 := hrel11.2.count_eq (a := w)
    ; simp only [List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega
  have hb133_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r1_1 ++ r4_2 ++ r5 ++ r3_132 ++ [b132] ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11 ++ p10).count w) →
      ∀ q ∈ sub, q ≠ b133 := fun sub hle q hq he => by
    rw [he] at hq
    exact W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC_p10 u; have _o3 := hct2 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hq (by simp : b133 ∈ [b133])
  have hs6_p11_0 : AllZero p11 s6.basis :=
    allZero_release1_r34 hrp11 hs6_b133 (fun w hw => (hcx.2.2 w (fun he => by
      rw [he] at hw; exact W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC_p10 u; have _o2 := hct2 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hw (by simp : b133 ∈ [b133]))).trans (hs5_p10_0 w hw))
  have hs6_r3_132 : regValue r3_132 s6.basis = ivR34_n3c4 y1 y2 y3 % 2 ^ 132 := by
    rw [regValue_congr r3_132 _ _ (fun q hq => hcx.2.2 q (hb133_not r3_132 (fun u => by simp only [List.count_append]; clear * -; omega) q hq))]
    have hsp := regValue_drop_take_split r3_3 132 s5.basis
    change regValue r3_3 s5.basis = regValue r3_132 s5.basis + 2 ^ 132 * regValue (r3_3.drop 132) s5.basis at hsp
    have hlt : regValue r3_132 s5.basis < 2 ^ 132 := by
      have := regValue_lt r3_132 s5.basis; rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
    rw [regValue_drop_eq, hs5_r3_3] at hsp; omega
  have hfr11_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r5 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10).count w) →
      ∀ q ∈ sub, s5.basis q = s4.basis q := fun sub hle q hq =>
    ho11.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC_p10 u; have _o3 := hrs2.2.2.count_eq (a := u); have _o4 := ho11.2.2.2.2.2.1.count_eq (a := u)
      ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 ⊢; clear * - _o1 _o2 _o3 _o4; omega) hq)
  have hfr_all : ∀ q, q ∉ r3 ++ r5 ++ p0 → s6.basis q = s0.basis q := fun q hq => by
    have hq' : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r3 ++ r5 ++ p0).count w) → q ∉ sub :=
      fun sub hle hm => hq (List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hm; have := hle q; omega))
    rw [hcx.2.2 q (fun he => hq' [b133] (fun u => by
            have _o1 := hC_p10 u; have _o2 := hct2 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) (by simp [he])),
        ho11.2.2.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC_p10 u; have _o2 := hrs2.2.2.count_eq (a := u); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega)),
        ho10.2.2.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC_p10 u; have _o2 := hrs2.2.2.count_eq (a := u); have _o3 := ho11.2.2.2.2.2.1.count_eq (a := u)
          have _o4 := hlsh.2.2.count_eq (a := u); have _o5 := W4_Toom4_Square.count_drop_le r5 2 u
          ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 _o3 _o4 _o5 ⊢; clear * - _o1 _o2 _o3 _o4 _o5; omega)),
        ho09.2.2.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC_p10 u; have _o2 := hrs2.2.2.count_eq (a := u); have _o3 := ho11.2.2.2.2.2.1.count_eq (a := u)
          have _o4 := hlsh.2.2.count_eq (a := u); have _o5 := ho10.2.2.2.2.2.1.count_eq (a := u)
          have _o6 := hrs1.2.2.count_eq (a := u); have _o7 := W4_Toom4_Square.count_drop_le r3 3 u
          ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7; omega)),
        ho08.2.2.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC_p10 u; have _o2 := hrs2.2.2.count_eq (a := u); have _o3 := ho11.2.2.2.2.2.1.count_eq (a := u)
          have _o4 := hlsh.2.2.count_eq (a := u); have _o5 := ho10.2.2.2.2.2.1.count_eq (a := u)
          have _o6 := hrs1.2.2.count_eq (a := u); have _o7 := ho09.2.2.2.2.2.1.count_eq (a := u)
          have _o8 := hrel4.2.count_eq (a := u); have _o9 := W4_Toom4_Square.count_drop_le r3 6 u
          ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9; omega)),
        ho07.2.2.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC_p10 u; have _o2 := hrs2.2.2.count_eq (a := u); have _o3 := ho11.2.2.2.2.2.1.count_eq (a := u)
          have _o4 := hlsh.2.2.count_eq (a := u); have _o5 := ho10.2.2.2.2.2.1.count_eq (a := u)
          have _o6 := hrs1.2.2.count_eq (a := u); have _o7 := ho09.2.2.2.2.2.1.count_eq (a := u)
          have _o8 := hrel4.2.count_eq (a := u); have _o9 := ho08.2.2.2.2.2.1.count_eq (a := u)
          have _o10 := ha8p.2.count_eq (a := u); have _o11 := W4_Toom4_Square.count_drop_le r3 2 u
          ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11; omega))]
  have hk_keep : ∀ (ks : List BankEntry), (∀ w, (keptWires ks).count w ≤ (keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11).count w) →
      ∀ q ∈ keptWires ks, q ≠ b133 := fun ks hle q hq he =>
    hb133_not (keptWires ks) (fun u => by have _o1 := hle u; simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) q hq he
  refine ⟨⟨s6, rfl, by rw [hcx.1, ho11.1, ho10.1, ho09.1, ho08.1, ho07.1],
    hs6_r3_132,
    by rw [hcx.2.2 b132 (hb133_not [b132] (fun u => by simp only [List.count_append]; clear * -; omega) b132 (by simp)), hb132_val],
    (regValue_congr r5 _ _ (fun q hq =>
      (hcx.2.2 q (hb133_not r5 (fun u => by simp only [List.count_append]; clear * -; omega) q hq)).trans
      (hfr11_not r5 (fun u => by simp only [List.count_append]; clear * -; omega) q hq))).trans hs4_r5,
    hs1_k07.congr (fun q hq =>
      (hcx.2.2 q (hk_keep k07 (fun u => by simp only [List.count_append]; clear * -; omega) q hq)).trans
      ((hfr11_not _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
      ((hfr4_not _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
      ((hfr3_not _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
       (hfr2_not _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq))))),
    hs2_k08.congr (fun q hq =>
      (hcx.2.2 q (hk_keep k08 (fun u => by simp only [List.count_append]; clear * -; omega) q hq)).trans
      ((hfr11_not _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
      ((hfr4_not _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
       (hfr3_not _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq)))),
    hs3_k09.congr (fun q hq =>
      (hcx.2.2 q (hk_keep k09 (fun u => by simp only [List.count_append]; clear * -; omega) q hq)).trans
      ((hfr11_not _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
       (hfr4_not _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq))),
    hs4_k10.congr (fun q hq =>
      (hcx.2.2 q (hk_keep k10 (fun u => by simp only [List.count_append]; clear * -; omega) q hq)).trans
       (hfr11_not _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq)),
    hs5_k11.congr (fun q hq => hcx.2.2 q (hk_keep k11 (fun u => by simp only [List.count_append]; clear * -; omega) q hq)),
    hs6_p11_0, hfr_all⟩,
    ⟨hpl_p1, by rw [← show (r3.drop 2).length = 134 by simp [hr3]]; exact ho07.2.2.2.2.1, hk1_07⟩,
    ⟨hpl_p3, by rw [← show (r3.drop 6).length = 130 by simp [hr3]]; exact ho08.2.2.2.2.1, hk1_08⟩,
    ⟨hpl_p5, by rw [← show (r3.drop 3).length = 133 by simp [hr3]]; exact ho09.2.2.2.2.1, hk1_09⟩,
    ⟨hpl_p7, by rw [← show (r5.drop 2).length = 134 by simp [hr5]]; exact ho10.2.2.2.2.1, hk1_10⟩,
    ⟨hpl_p9, by rw [← hl_r3_2]; exact ho11.2.2.2.2.1, hk1_11⟩,
    ⟨hpl_p11, by simp [r3_132, hl_r3_3]⟩,
    hC_p11⟩

/-- Forward Block 3 (Ops 12 + `q12s` + 13–16) of `toom4InterpFwdR34`. -/
private theorem interpFwdR34_B3
    (y3_0 : Wire) (r0Hi r6Hi r3_132 : List Wire) (b132 : Wire) (r1_1 r5 : List Wire) (p0 : Pool)
    (r1_2 r5_1 r5_2 r5_3 : List Wire) (z7 w1c z8 z9 : Wire)
    (p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Pool)
    (q12a q13 q14 q15b q16 : Program) (k12 k13 k14 k15 k16 : List BankEntry)
    (hnd : ([y3_0] ++ r6Hi ++ r0Hi ++ r3_132 ++ [b132] ++ r1_1 ++ r5 ++ p0).Nodup)
    (hr0 : r0Hi.length = 125) (hr6 : r6Hi.length = 126)
    (hr3_132 : r3_132.length = 132) (hr1_1 : r1_1.length = 131) (hr5 : r5.length = 136)
    (hlb_p0 : 71 ≤ p0.length)
    (h12 : exactDiv3KBC r3_132 p0 = (q12a, k12, p1))
    (hrp2 : release [b132, (r3_132.drop 131).headD 0] p1 = p2)
    (h13 : addKBC (r3_132.take 131) r1_1 none none p2 = (q13, k13, p3))
    (he_r1_2 : shrinkTop r1_1 1 p3 = (r1_2, p4))
    (ha14 : alloc1 p4 = (z7, p5))
    (h14 : subKBC (y3_0 :: z7 :: r6Hi) r5 none none p5 = (q14, k14, p6))
    (hrp7 : release1 z7 p6 = p7)
    (ha15 : alloc3 p7 = (w1c, z8, z9, p8))
    (h15 : subKBC (w1c :: z8 :: z9 :: r0Hi) (r5.drop 6) none none p8 = (q15b, k15, p9))
    (hrp10 : release [w1c, z8, z9] p9 = p10)
    (he_r5_1 : rshiftRelease r5 2 p10 = (r5_1, p11))
    (he_r5_2 : shrinkTop r5_1 1 p11 = (r5_2, p12))
    (h16 : exactDiv9KBC r5_2 p12 = (q16, k16, p13))
    (he_r5_3 : shrinkTop r5_2 4 p13 = (r5_3, p14))
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hv0 : regValue r0Hi s0.basis = (y0r * y0r + y0r) / 2)
    (hv6 : regValue r6Hi s0.basis = (y3 * y3) / 4)
    (hv3_132 : regValue r3_132 s0.basis = ivR34_n3c4 y1 y2 y3 % 2 ^ 132)
    (hb132 : s0.basis b132 = decide (0 < iv_c4 y1 y2 y3))
    (hv1_1 : regValue r1_1 s0.basis = W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3)
    (hv5 : regValue r5 s0.basis = W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3)
    (hp0_0 : AllZero p0 s0.basis) :
    let b130 := (r3_132.drop 130).headD 0
    let b131 := (r3_132.drop 131).headD 0
    let r3_131 := r3_132.take 131
    (∃ out : State,
      run (q12a ++ [.CX b131 b132, .CX b130 b131] ++ q13 ++ q14 ++ ([.X w1c] ++ q15b ++ [.X w1c]) ++ q16) m s0 = out ∧
      out.phase = s0.phase ∧
      regValue r3_131 out.basis = ivR34_nc4_131 y1 y2 y3 ∧
      out.basis ((r3_131.drop 130).headD 0) = decide (0 < iv_c4 y1 y2 y3) ∧
      regValue r1_2 out.basis = iv_c2 y0r y1 y2 ∧
      regValue r5_3 out.basis = W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2 ∧
      Div2kp1Kept 1 (ivR34_nc4_132 y1 y2 y3) k12 out.basis ∧
      AddKbcKept (ivR34_nc4_131 y1 y2 y3) (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) false k13 out.basis ∧
      SubKbcKept (iv_c6 y3) (W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3) false k14 out.basis ∧
      SubKbcKept (iv_c0 y0r) (W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 / 2 ^ 6) false k15 out.basis ∧
      Div2kp1Kept 3 (W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2) k16 out.basis ∧
      AllZero p14 out.basis ∧
      ∀ q, q ∉ r3_132 ++ [b132] ++ r1_1 ++ r5 ++ p0 → out.basis q = s0.basis q) ∧
    (p1.length + k12.length = p0.length ∧ KbcLayout 1 132 p1.length k12 ∧ k12.length ≤ 1) ∧
    (p3.length + k13.length = p1.length + 2 ∧ KbcLayout 0 131 p3.length k13 ∧ k13.length ≤ 1) ∧
    (p6.length + k14.length = p3.length ∧ KbcLayout 0 136 p6.length k14 ∧ k14.length ≤ 1) ∧
    (p9.length + k15.length + 2 = p6.length ∧ KbcLayout 0 130 p9.length k15 ∧ k15.length ≤ 1) ∧
    (p13.length + k16.length = p9.length + 6 ∧ KbcLayout 3 133 p13.length k16 ∧ k16.length ≤ 1) ∧
    (p14.length = p13.length + 4 ∧ r3_131.length = 131 ∧ r1_2.length = 130 ∧ r5_3.length = 129) ∧
    (∀ w, r3_131.count w + r1_2.count w + r5_3.count w +
      (keptWires k12).count w + (keptWires k13).count w + (keptWires k14).count w +
      (keptWires k15).count w + (keptWires k16).count w + p14.count w =
      r3_132.count w + [b132].count w + r1_1.count w + r5.count w + p0.count w) := by
  intro b130 b131 r3_131
  have F := W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3
  have R34 := r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3
  obtain ⟨mx5, m16, hrun⟩ := run_append2 _ _ m s0; rw [hrun]; clear hrun
  obtain ⟨mx4, m15, hrun⟩ := run_append2 _ _ mx5 s0; rw [hrun]; clear hrun
  obtain ⟨mx3, m14, hrun⟩ := run_append2 _ _ mx4 s0; rw [hrun]; clear hrun
  obtain ⟨mx2, m13, hrun⟩ := run_append2 _ _ mx3 s0; rw [hrun]; clear hrun
  obtain ⟨m12, mcx, hrun⟩ := run_append2 _ _ mx2 s0; rw [hrun]; clear hrun
  -- Op 12: exactDiv3KBC r3_132
  have hk1_12 : k12.length ≤ 1 := by
    have := exactDiv3KBC_kept_le_one r3_132 p0 (by omega) (by omega) (by omega)
    rw [h12] at this; exact this
  have ho12 := exactDiv3KBC_spec r3_132 p0
    (nodup_of_count_le_local hnd fun w => by simp only [List.count_append]; clear * -; omega)
    (by omega) (le_kbcCap_of_le_two_mul (by omega)) s0 m12 hp0_0
  rw [h12] at ho12; dsimp only at ho12
  generalize hs1e : run q12a m12 s0 = s1 at *
  have hpl_p1 : p1.length + k12.length = p0.length := by
    have := perm_len_k_r34 ho12.2.2.2.2.1; omega
  have hC_p1 : ∀ w, (keptWires k12).count w + p1.count w = p0.count w := fun w => by
    have _o1 := ho12.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega
  have hs1_r3_132 : regValue r3_132 s1.basis = ivR34_nc4_132 y1 y2 y3 :=
    R34.2.2.2.2.2.2.2.1.2.2 _ (by rw [← hr3_132]; exact regValue_lt r3_132 s1.basis)
      (by rw [← hr3_132, ho12.2.1, hv3_132, hr3_132])
  have hs1_k12 : Div2kp1Kept 1 (ivR34_nc4_132 y1 y2 y3) k12 s1.basis := by
    simpa [hs1_r3_132] using ho12.2.2.1
  have hs1_p1_0 : AllZero p1 s1.basis :=
    allZero_frame_r34 ho12.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have _o1 := hC_p1 u; simp only [List.count_append]; clear * - _o1; omega) hw hm)
      (allZero_sub_r34 (fun w => by have _o1 := ho12.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hp0_0)
  have hfr1_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ [b132] ++ r1_1 ++ r5).count w) →
      ∀ q ∈ sub, s1.basis q = s0.basis q := fun sub hle q hq =>
    ho12.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC_p1 u; simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hq)
  -- CX b131 b132; CX b130 b131
  have ht2 := top2_bits_eq r3_132 130 (by omega) s1.basis
  rw [hs1_r3_132] at ht2
  have hc4_lt : iv_c4 y1 y2 y3 < 2 ^ 130 := F.l12
  have hb130_val : s1.basis b130 = decide (0 < iv_c4 y1 y2 y3) := by
    have h1 : (s1.basis b130).toNat = ivR34_nc4_132 y1 y2 y3 / 2 ^ 130 % 2 := ht2.1
    unfold ivR34_nc4_132 at h1
    generalize hc : iv_c4 y1 y2 y3 = c at hc4_lt h1 ⊢
    by_cases h0 : c = 0
    · rw [h0] at h1 ⊢; cases hb : s1.basis b130 <;> simp [hb] at h1 ⊢
    · have hpos : 0 < c := by omega
      have hmod : (2 ^ 132 - c) % 2 ^ 132 = 2 ^ 132 - c := Nat.mod_eq_of_lt (by omega)
      rw [decide_eq_true hpos]; rw [hmod] at h1
      cases hb : s1.basis b130 <;> simp [hb] at h1 ⊢; omega
  have hb131_val : s1.basis b131 = decide (0 < iv_c4 y1 y2 y3) := by
    have h2 : (s1.basis b131).toNat = ivR34_nc4_132 y1 y2 y3 / 2 ^ 131 := ht2.2
    unfold ivR34_nc4_132 at h2
    generalize hc : iv_c4 y1 y2 y3 = c at hc4_lt h2 ⊢
    by_cases h0 : c = 0
    · rw [h0] at h2 ⊢; cases hb : s1.basis b131 <;> simp [hb] at h2 ⊢
    · have hpos : 0 < c := by omega
      rw [decide_eq_true hpos]; rw [Nat.mod_eq_of_lt (by omega)] at h2
      cases hb : s1.basis b131 <;> simp [hb] at h2 ⊢; omega
  have hb132_s1 : s1.basis b132 = decide (0 < iv_c4 y1 y2 y3) :=
    (hfr1_not [b132] (fun u => by simp only [List.count_append]; clear * -; omega) b132 (by simp)).trans hb132
  have hcx1 := r34_run_CX b131 b132 s1 []
  have hcx2 := r34_run_CX b130 b131 (run [.CX b131 b132] [] s1) []
  have hrun_cx : run [.CX b131 b132, .CX b130 b131] mcx s1 =
      run [.CX b130 b131] [] (run [.CX b131 b132] [] s1) := by
    show run ([.CX b131 b132] ++ [.CX b130 b131]) mcx s1 = _
    rw [run_append]; simp only [measurementCount, List.take_zero, List.drop_zero]
    rw [← run_take [.CX b130 b131] mcx]; simp [measurementCount]
  rw [hrun_cx]
  generalize hs1ae : run [.CX b131 b132] [] s1 = s1a at *
  generalize hs2e : run [.CX b130 b131] [] s1a = s2 at *
  have hct2 : ∀ w, (r3_132.take 130).count w + [b130].count w + [b131].count w = r3_132.count w :=
    count_top2_eq r3_132 130 (by omega)
  have hct1 : ∀ w, r3_131.count w + [b131].count w = r3_132.count w :=
    count_top1_eq r3_132 131 (by omega)
  have hne_131_132 : b131 ≠ b132 := fun he =>
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hct2 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) (by simp [he] : b132 ∈ [b131]) (by simp : b132 ∈ [b132])
  have hne_130_131 : b130 ≠ b131 := fun he =>
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hct2 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) (by simp [he] : b131 ∈ [b130]) (by simp : b131 ∈ [b131])
  have hne_130_132 : b130 ≠ b132 := fun he =>
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hct2 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) (by simp [he] : b132 ∈ [b130]) (by simp : b132 ∈ [b132])
  have hs2_b132 : s2.basis b132 = false := by
    rw [hcx2.2.2 b132 hne_131_132.symm, hcx1.2.1, hb132_s1, hb131_val]; simp
  have hs2_b131 : s2.basis b131 = false := by
    rw [hcx2.2.1, hcx1.2.2 b131 hne_131_132, hcx1.2.2 b130 hne_130_132, hb131_val, hb130_val]; simp
  have hs2_b130 : s2.basis b130 = decide (0 < iv_c4 y1 y2 y3) := by
    rw [hcx2.2.2 b130 hne_130_131, hcx1.2.2 b130 hne_130_132, hb130_val]
  have hfr2_not : ∀ q, q ≠ b132 → q ≠ b131 → s2.basis q = s1.basis q := fun q h1 h2 =>
    (hcx2.2.2 q h2).trans (hcx1.2.2 q h1)
  have hne_pair : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r3_131 ++ r1_1 ++ r5 ++ keptWires k12 ++ p1).count w) →
      ∀ q ∈ sub, q ≠ b132 ∧ q ≠ b131 := fun sub hle q hq =>
    ⟨fun he => by rw [he] at hq; exact W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hle u; have _o2 := hC_p1 u; have _o3 := hct1 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hq (by simp : b132 ∈ [b132]),
     fun he => by rw [he] at hq; exact W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hle u; have _o2 := hC_p1 u; have _o3 := hct1 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hq (by simp : b131 ∈ [b131])⟩
  have hrel2 := release_perm [b132, b131] p1; rw [hrp2] at hrel2
  have hpl_p2 : p2.length = p1.length + 2 := by simp only [List.length_cons, List.length_nil] at hrel2; omega
  have hC_p2 : ∀ w, r3_131.count w + (keptWires k12).count w + p2.count w =
      r3_132.count w + [b132].count w + p0.count w := fun w => by
    have _o1 := hC_p1 w; have _o2 := hct1 w; have _o3 := hrel2.2.count_eq (a := w)
    ; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega
  clear hC_p1
  have hs2_p2_0 : AllZero p2 s2.basis :=
    allZero_release_r34 hrp2
      (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl; exact hs2_b132; exact hs2_b131)
      (fun w hw => (hfr2_not w (hne_pair p1 (fun u => by simp only [List.count_append]; clear * -; omega) w hw).1
        (hne_pair p1 (fun u => by simp only [List.count_append]; clear * -; omega) w hw).2).trans (hs1_p1_0 w hw))
  have hs2_r3_131 : regValue r3_131 s2.basis = ivR34_nc4_131 y1 y2 y3 := by
    rw [regValue_congr r3_131 _ _ (fun q hq => hfr2_not q
      (hne_pair r3_131 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).1
      (hne_pair r3_131 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).2)]
    have hsp := regValue_drop_take_split r3_132 131 s1.basis
    change regValue r3_132 s1.basis = regValue r3_131 s1.basis + 2 ^ 131 * regValue (r3_132.drop 131) s1.basis at hsp
    have hlt : regValue r3_131 s1.basis < 2 ^ 131 := by
      have := regValue_lt r3_131 s1.basis; rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
    rw [regValue_drop_eq, hs1_r3_132] at hsp; unfold ivR34_nc4_132 at hsp; unfold ivR34_nc4_131
    generalize hc : iv_c4 y1 y2 y3 = c at hc4_lt hsp ⊢
    by_cases h0 : c = 0
    · rw [h0] at hsp ⊢; simp only [Nat.sub_zero, Nat.mod_self, Nat.zero_div, Nat.mul_zero, Nat.add_zero] at hsp ⊢; omega
    · have hmod1 : (2 ^ 132 - c) % 2 ^ 132 = 2 ^ 132 - c := Nat.mod_eq_of_lt (by omega)
      have hmod2 : (2 ^ 131 - c) % 2 ^ 131 = 2 ^ 131 - c := Nat.mod_eq_of_lt (by omega)
      rw [hmod1] at hsp; rw [hmod2]; omega
  -- Op 13: addKBC r3_131 r1_1
  have hk1_13 : k13.length ≤ 1 := by
    have := addKBC_kept_le_one r3_131 r1_1 none none p2 (by omega) (by omega) (by omega)
    rw [h13] at this; exact this
  have hnd13 : (r3_131 ++ r1_1 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p2).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC_p2 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 ⊢; clear * - _o1; omega
  have ho13 := addKBC_spec r3_131 r1_1 none none p2 hnd13 (by omega) (by simp [r3_131, hr3_132]; omega)
    (le_kbcCap_of_le_two_mul (by omega)) s2 m13 hs2_p2_0
  rw [h13] at ho13; dsimp only at ho13
  generalize hs3e : run q13 m13 s2 = s3 at *
  have hpl_p3 : p3.length + k13.length = p1.length + 2 := by
    have := perm_len_k_r34 ho13.2.2.2.2.2.1; omega
  have hC_p3 : ∀ w, r3_131.count w + (keptWires k12).count w + (keptWires k13).count w + p3.count w =
      r3_132.count w + [b132].count w + p0.count w := fun w => by
    have _o1 := hC_p2 w; have _o2 := ho13.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  clear hC_p2
  have hs2_r1_1 : regValue r1_1 s2.basis = W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3 :=
    (regValue_congr r1_1 _ _ (fun q hq =>
      (hfr2_not q (hne_pair r1_1 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).1
        (hne_pair r1_1 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).2).trans
      (hfr1_not r1_1 (fun u => by simp only [List.count_append]; clear * -; omega) q hq))).trans hv1_1
  have hs3_r1_1 : regValue r1_1 s3.basis = iv_c2 y0r y1 y2 := by
    rw [ho13.2.1, hr1_1, hs2_r1_1, hs2_r3_131, optBit_none, Bool.toNat_false, Nat.add_zero, Nat.add_comm]
    exact R34.2.2.2.2.2.2.2.2
  have hs3_k13 : AddKbcKept (ivR34_nc4_131 y1 y2 y3) (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) false k13 s3.basis := by
    simpa [hs2_r3_131, hs2_r1_1, optBit_none] using ho13.2.2.2.1
  have hs3_p3_0 : AllZero p3 s3.basis :=
    allZero_frame_r34 ho13.2.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC_p3 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 ⊢; clear * - _o1; omega) hw hm)
      (allZero_sub_r34 (fun w => by have _o1 := ho13.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hs2_p2_0)
  have hsh1 := shrinkTop_perm r1_1 1 p3 (by omega); rw [he_r1_2] at hsh1; dsimp only at hsh1
  have hl_r1_2 : r1_2.length = 130 := by omega
  have hpl_p4 : p4.length = p3.length + 1 := by omega
  obtain ⟨hvr_r1_2, hs3_p4_0⟩ := shrinkTop_val_allZero he_r1_2 (by omega)
    (by rw [hs3_r1_1, hr1_1]; exact F.l13) hs3_p3_0
  have hs3_r1_2 : regValue r1_2 s3.basis = iv_c2 y0r y1 y2 := hvr_r1_2.trans hs3_r1_1
  have hC_p4 : ∀ w, r3_131.count w + r1_2.count w + (keptWires k12).count w + (keptWires k13).count w + p4.count w =
      r3_132.count w + [b132].count w + r1_1.count w + p0.count w := fun w => by
    have _o1 := hC_p3 w; have _o2 := hsh1.2.2.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  clear hC_p3
  have hfr3_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r3_131 ++ r5 ++ keptWires k12).count w) →
      ∀ q ∈ sub, s3.basis q = s2.basis q := fun sub hle q hq =>
    ho13.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC_p4 u; have _o3 := hsh1.2.2.count_eq (a := u)
      ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hq)
  -- Op 14: subKBC (y3_0 :: z7 :: r6Hi) r5
  have ha14p := alloc1_perm p4 (by omega); rw [ha14] at ha14p; dsimp only at ha14p
  have hs3_z7 : s3.basis z7 = false := hs3_p4_0 z7 (ha14p.2.subset (by simp))
  have hs3_p5_0 : AllZero p5 s3.basis := fun w hw => hs3_p4_0 w (ha14p.2.subset (by simp [hw]))
  have hC_p5 : ∀ w, r3_131.count w + r1_2.count w + (keptWires k12).count w + (keptWires k13).count w +
      [z7].count w + p5.count w = r3_132.count w + [b132].count w + r1_1.count w + p0.count w := fun w => by
    have _o1 := hC_p4 w; have _o2 := ha14p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  clear hC_p4
  have hk1_14 : k14.length ≤ 1 := by
    have := subKBC_kept_le_one (y3_0 :: z7 :: r6Hi) r5 none none p5 (by omega) (by omega) (by omega)
    rw [h14] at this; exact this
  have hnd14 : (y3_0 :: z7 :: r6Hi ++ r5 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p5).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC_p5 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega
  have ho14 := subKBC_spec (y3_0 :: z7 :: r6Hi) r5 none none p5 hnd14 (by omega) (by simp; omega)
    (le_kbcCap_of_le_two_mul (by omega)) s3 m14 hs3_p5_0
  rw [h14] at ho14; dsimp only at ho14
  generalize hs4e : run q14 m14 s3 = s4 at *
  have hrel7 := release1_perm z7 p6; rw [hrp7] at hrel7
  have hpl_p6 : p6.length + k14.length = p3.length := by
    have := perm_len_k_r34 ho14.2.2.2.2.2.1; omega
  have hpl_p7 : p7.length = p6.length + 1 := by omega
  have hC_p7 : ∀ w, r3_131.count w + r1_2.count w + (keptWires k12).count w + (keptWires k13).count w +
      (keptWires k14).count w + p7.count w = r3_132.count w + [b132].count w + r1_1.count w + p0.count w := fun w => by
    have _o1 := hC_p5 w; have _o2 := ho14.2.2.2.2.2.1.count_eq (a := w); have _o3 := hrel7.2.count_eq (a := w)
    ; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega
  clear hC_p5
  have hs3_c6 : regValue (y3_0 :: z7 :: r6Hi) s3.basis = iv_c6 y3 := by
    have hq_s3_s0 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi).count w) →
        ∀ q ∈ sub, s3.basis q = s0.basis q := fun sub hle q hq =>
      (hfr3_not sub (fun u => by have _o1 := hle u; simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) q hq).trans
      ((hfr2_not q (hne_pair sub (fun u => by have _o1 := hle u; simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) q hq).1
        (hne_pair sub (fun u => by have _o1 := hle u; simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) q hq).2).trans
       (hfr1_not sub (fun u => by have _o1 := hle u; simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) q hq))
    rw [regValue_cons_eq, regValue_cons_eq, hq_s3_s0 [y3_0] (fun u => by simp only [List.count_append]; clear * -; omega) y3_0 (by simp), hy3_0,
        hs3_z7, Bool.toNat_false, Nat.zero_add,
        regValue_congr r6Hi _ _ (hq_s3_s0 r6Hi (fun u => by simp only [List.count_append]; clear * -; omega)), hv6]
    exact c6_val_eq y3
  have hs3_r5 : regValue r5 s3.basis = W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3 :=
    (regValue_congr r5 _ _ (fun q hq =>
      (hfr3_not r5 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
      ((hfr2_not q (hne_pair r5 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).1
        (hne_pair r5 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).2).trans
       (hfr1_not r5 (fun u => by simp only [List.count_append]; clear * -; omega) q hq)))).trans hv5
  have hs4_r5 : regValue r5 s4.basis = W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 := by
    rw [ho14.2.1, hr5, hs3_r5, hs3_c6, optBit_none, Bool.toNat_false, Nat.add_zero]; exact F.f14
  have hs4_k14 : SubKbcKept (iv_c6 y3) (W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3) false k14 s4.basis := by
    simpa [hs3_c6, hs3_r5, optBit_none] using ho14.2.2.2.1
  have hs4_p7_0 : AllZero p7 s4.basis :=
    allZero_release1_r34 hrp7
      ((ho14.2.2.2.2.2.2 z7 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC_p7 u; have _o2 := hrel7.2.count_eq (a := u); have _o3 := ho14.2.2.2.2.2.1.count_eq (a := u)
        ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) (by simp : z7 ∈ [z7]))).trans hs3_z7)
      (allZero_frame_r34 ho14.2.2.2.2.2.2 (fun w hw hm =>
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have _o1 := hC_p7 u; have _o2 := hrel7.2.count_eq (a := u)
          ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hw hm)
        (allZero_sub_r34 (fun w => by have _o1 := ho14.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hs3_p5_0))
  have hfr4_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r3_131 ++ r1_2 ++ keptWires k12 ++ keptWires k13).count w) →
      ∀ q ∈ sub, s4.basis q = s3.basis q := fun sub hle q hq =>
    ho14.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC_p7 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hq)
  -- Op 15: subKBC_r0_wrap_spec on (r5.drop 6)
  have ha15p := alloc3_perm p7 (by omega); rw [ha15] at ha15p; dsimp only at ha15p
  have hs4_w : AllZero [w1c, z8, z9] s4.basis :=
    allZero_sub_r34 (fun w => by have _o1 := ha15p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) hs4_p7_0
  have hs4_p8_0 : AllZero p8 s4.basis :=
    allZero_sub_r34 (fun w => by have _o1 := ha15p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) hs4_p7_0
  have hC_p8 : ∀ w, r3_131.count w + r1_2.count w + (keptWires k12).count w + (keptWires k13).count w +
      (keptWires k14).count w + [w1c, z8, z9].count w + p8.count w =
      r3_132.count w + [b132].count w + r1_1.count w + p0.count w := fun w => by
    have _o1 := hC_p7 w; have _o2 := ha15p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  clear hC_p7
  have hk1_15 : k15.length ≤ 1 := by
    have := subKBC_kept_le_one (w1c :: z8 :: z9 :: r0Hi) (r5.drop 6) none none p8 (by simp [hr5]) (by omega) (by simp [hr5]; omega)
    rw [h15] at this; exact this
  have hnd15 : (w1c :: z8 :: z9 :: r0Hi ++ r5.drop 6 ++ p8).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC_p8 w; have _o2 := W4_Toom4_Square.count_drop_le r5 6 w; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hs4_r0 : regValue r0Hi s4.basis = (y0r * y0r + y0r) / 2 :=
    (regValue_congr r0Hi _ _ (fun q hq =>
      (hfr4_not r0Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
      ((hfr3_not r0Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
      ((hfr2_not q (hne_pair r0Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).1
        (hne_pair r0Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).2).trans
       (hfr1_not r0Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq))))).trans hv0
  have ho15 := subKBC_r0_wrap_spec w1c z8 z9 r0Hi (r5.drop 6) p8 hnd15 (by simp; omega) (by simp; omega)
    (le_kbcCap_of_le_two_mul (by simp; omega)) y0r hy0r s4 m15
    (hs4_w w1c (by simp)) (hs4_w z8 (by simp)) (hs4_w z9 (by simp)) hs4_r0 hs4_p8_0
  rw [h15] at ho15; dsimp only at ho15
  generalize hs5e : run ([.X w1c] ++ q15b ++ [.X w1c]) m15 s4 = s5 at *
  have hrel10 := release_perm [w1c, z8, z9] p9; rw [hrp10] at hrel10
  have hpl_p9 : p9.length + k15.length + 2 = p6.length := by
    have := perm_len_k_r34 ho15.2.2.2.2.1; omega
  have hpl_p10 : p10.length = p9.length + 3 := by simp only [List.length_cons, List.length_nil] at hrel10; omega
  have hC_p10 : ∀ w, r3_131.count w + r1_2.count w + (keptWires k12).count w + (keptWires k13).count w +
      (keptWires k14).count w + (keptWires k15).count w + p10.count w =
      r3_132.count w + [b132].count w + r1_1.count w + p0.count w := fun w => by
    have _o1 := hC_p8 w; have _o2 := ho15.2.2.2.2.1.count_eq (a := w); have _o3 := hrel10.2.count_eq (a := w)
    ; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega
  clear hC_p8
  have hs5_r5 : regValue r5 s5.basis = 2 ^ 2 * (9 * (W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2)) := by
    rw [regValue_drop_take_split r5 6 s5.basis,
        regValue_congr (r5.take 6) _ _ (fun q hq => ho15.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have _o1 := hC_p10 u; have _o2 := count_take_drop_eq r5 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hq)),
        ho15.2.1, show (r5.drop 6).length = 130 by simp [hr5], regValue_drop_eq, hs4_r5]
    have hlo : regValue (r5.take 6) s4.basis = W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 % 2 ^ 6 := by
      have hsp := regValue_drop_take_split r5 6 s4.basis
      have hlt : regValue (r5.take 6) s4.basis < 2 ^ 6 := by
        have := regValue_lt (r5.take 6) s4.basis
        rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
      rw [hs4_r5] at hsp; omega
    rw [hlo]; exact F.f15
  have hs5_k15 : SubKbcKept (iv_c0 y0r) (W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 / 2 ^ 6) false k15 s5.basis := by
    simpa [regValue_drop_eq, hs4_r5] using ho15.2.2.1
  have hs5_p10_0 : AllZero p10 s5.basis :=
    allZero_release_r34 hrp10
      (fun w hw => (ho15.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC_p10 u; have _o2 := hrel10.2.count_eq (a := u); have _o3 := ho15.2.2.2.2.1.count_eq (a := u)
        have _o4 := W4_Toom4_Square.count_drop_le r5 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 ⊢; clear * - _o1 _o2 _o3 _o4; omega) hw)).trans (hs4_w w hw))
      (allZero_frame_r34 ho15.2.2.2.2.2 (fun w hw hm =>
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have _o1 := hC_p10 u; have _o2 := hrel10.2.count_eq (a := u); have _o3 := W4_Toom4_Square.count_drop_le r5 6 u
          ; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hw hm)
        (allZero_sub_r34 (fun w => by have _o1 := ho15.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hs4_p8_0))
  have hfr5_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r3_131 ++ r1_2 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14).count w) →
      ∀ q ∈ sub, s5.basis q = s4.basis q := fun sub hle q hq =>
    ho15.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC_p10 u; have _o3 := W4_Toom4_Square.count_drop_le r5 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hq)
  -- rshiftRelease r5 2; shrinkTop r5_1 1; exactDiv9KBC r5_2; shrinkTop r5_2 4
  have hrs1 := rshiftRelease_perm r5 2 p10 (by omega); rw [he_r5_1] at hrs1; dsimp only at hrs1
  have hl_r5_1 : r5_1.length = 134 := by omega
  have hpl_p11 : p11.length = p10.length + 2 := by omega
  obtain ⟨hvr_r5_1, hs5_p11_0⟩ := rshiftRelease_val_allZero he_r5_1
    (by rw [hs5_r5]; exact (W4_Toom4_L2.l2_rsh 2 _).1) hs5_p10_0
  have hs5_r5_1 : regValue r5_1 s5.basis = 9 * (W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2) := by
    rw [hvr_r5_1, hs5_r5]; exact (W4_Toom4_L2.l2_rsh 2 _).2
  have hsh2 := shrinkTop_perm r5_1 1 p11 (by omega); rw [he_r5_2] at hsh2; dsimp only at hsh2
  have hl_r5_2 : r5_2.length = 133 := by omega
  have hpl_p12 : p12.length = p11.length + 1 := by omega
  obtain ⟨hvr_r5_2, hs5_p12_0⟩ := shrinkTop_val_allZero he_r5_2 (by omega)
    (by rw [hs5_r5_1, hl_r5_1]; have := F.l16; omega) hs5_p11_0
  have hs5_r5_2 : regValue r5_2 s5.basis = 9 * (W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2) := hvr_r5_2.trans hs5_r5_1
  have hC_p12 : ∀ w, r3_131.count w + r1_2.count w + r5_2.count w + (keptWires k12).count w +
      (keptWires k13).count w + (keptWires k14).count w + (keptWires k15).count w + p12.count w =
      r3_132.count w + [b132].count w + r1_1.count w + r5.count w + p0.count w := fun w => by
    have _o1 := hC_p10 w; have _o2 := hrs1.2.2.count_eq (a := w); have _o3 := hsh2.2.2.count_eq (a := w)
    ; simp only [List.count_append] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega
  clear hC_p10
  have hk1_16 : k16.length ≤ 1 := by
    have := exactDiv9KBC_kept_le_one r5_2 p12 (by omega) (by omega) (by omega)
    rw [h16] at this; exact this
  have ho16 := exactDiv9KBC_spec r5_2 p12
    (nodup_of_count_le_local hnd fun w => by have _o1 := hC_p12 w; simp only [List.count_append]; clear * - _o1; omega)
    (by omega) (le_kbcCap_of_le_two_mul (by omega)) s5 m16 hs5_p12_0
  rw [h16] at ho16; dsimp only at ho16
  generalize hs6e : run q16 m16 s5 = s6 at *
  have hpl_p13 : p13.length + k16.length = p9.length + 6 := by
    have := perm_len_k_r34 ho16.2.2.2.2.1; omega
  have hC_p13 : ∀ w, r3_131.count w + r1_2.count w + r5_2.count w + (keptWires k12).count w +
      (keptWires k13).count w + (keptWires k14).count w + (keptWires k15).count w +
      (keptWires k16).count w + p13.count w =
      r3_132.count w + [b132].count w + r1_1.count w + r5.count w + p0.count w := fun w => by
    have _o1 := hC_p12 w; have _o2 := ho16.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  clear hC_p12
  have hs6_r5_2 : regValue r5_2 s6.basis = W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2 :=
    W4_Toom4_L2.l2_mul_mod_unique 9 133 _ _ (by decide)
      (by rw [← hl_r5_2]; exact regValue_lt r5_2 s6.basis) (by have := F.l16; omega)
      (by rw [← hl_r5_2, ho16.2.1, hs5_r5_2])
  have hs6_k16 : Div2kp1Kept 3 (W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2) k16 s6.basis := by
    simpa [hs6_r5_2] using ho16.2.2.1
  have hs6_p13_0 : AllZero p13 s6.basis :=
    allZero_frame_r34 ho16.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have _o1 := hC_p13 u; simp only [List.count_append]; clear * - _o1; omega) hw hm)
      (allZero_sub_r34 (fun w => by have _o1 := ho16.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hs5_p12_0)
  have hsh3 := shrinkTop_perm r5_2 4 p13 (by omega); rw [he_r5_3] at hsh3; dsimp only at hsh3
  have hl_r5_3 : r5_3.length = 129 := by omega
  have hpl_p14 : p14.length = p13.length + 4 := by omega
  obtain ⟨hvr_r5_3, hs6_p14_0⟩ := shrinkTop_val_allZero he_r5_3 (by omega)
    (by rw [hs6_r5_2, hl_r5_2]; have := F.l16; omega) hs6_p13_0
  have hC_p14 : ∀ w, r3_131.count w + r1_2.count w + r5_3.count w +
      (keptWires k12).count w + (keptWires k13).count w + (keptWires k14).count w +
      (keptWires k15).count w + (keptWires k16).count w + p14.count w =
      r3_132.count w + [b132].count w + r1_1.count w + r5.count w + p0.count w := fun w => by
    have _o1 := hC_p13 w; have _o2 := hsh3.2.2.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  clear hC_p13
  have hfr6_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r3_131 ++ r1_2 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14 ++ keptWires k15).count w) →
      ∀ q ∈ sub, s6.basis q = s5.basis q := fun sub hle q hq =>
    ho16.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC_p14 u; have _o3 := hsh3.2.2.count_eq (a := u); simp only [List.count_append] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hq)
  have hfr_all : ∀ q, q ∉ r3_132 ++ [b132] ++ r1_1 ++ r5 ++ p0 → s6.basis q = s0.basis q := fun q hq => by
    have hq' : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r3_132 ++ [b132] ++ r1_1 ++ r5 ++ p0).count w) → q ∉ sub :=
      fun sub hle hm => hq (List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hm; have := hle q; omega))
    rw [ho16.2.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC_p14 u; have _o2 := hsh3.2.2.count_eq (a := u); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega)),
        ho15.2.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC_p14 u; have _o2 := hsh3.2.2.count_eq (a := u); have _o3 := ho16.2.2.2.2.1.count_eq (a := u)
          have _o4 := hsh2.2.2.count_eq (a := u); have _o5 := hrs1.2.2.count_eq (a := u); have _o6 := hrel10.2.count_eq (a := u)
          have _o7 := W4_Toom4_Square.count_drop_le r5 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7; omega)),
        ho14.2.2.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC_p14 u; have _o2 := hsh3.2.2.count_eq (a := u); have _o3 := ho16.2.2.2.2.1.count_eq (a := u)
          have _o4 := hsh2.2.2.count_eq (a := u); have _o5 := hrs1.2.2.count_eq (a := u); have _o6 := hrel10.2.count_eq (a := u)
          have _o7 := ho15.2.2.2.2.1.count_eq (a := u); have _o8 := ha15p.2.count_eq (a := u); have _o9 := hrel7.2.count_eq (a := u)
          ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9; omega)),
        ho13.2.2.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC_p14 u; have _o2 := hsh3.2.2.count_eq (a := u); have _o3 := ho16.2.2.2.2.1.count_eq (a := u)
          have _o4 := hsh2.2.2.count_eq (a := u); have _o5 := hrs1.2.2.count_eq (a := u); have _o6 := hrel10.2.count_eq (a := u)
          have _o7 := ho15.2.2.2.2.1.count_eq (a := u); have _o8 := ha15p.2.count_eq (a := u); have _o9 := hrel7.2.count_eq (a := u)
          have _o10 := ho14.2.2.2.2.2.1.count_eq (a := u); have _o11 := ha14p.2.count_eq (a := u); have _o12 := hsh1.2.2.count_eq (a := u)
          ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 _o12 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 _o12; omega)),
        hfr2_not q (fun he => hq' [b132] (fun u => by simp only [List.count_append]; clear * -; omega) (by simp [he]))
          (fun he => hq' r3_132 (fun u => by simp only [List.count_append]; clear * -; omega)
            (he ▸ headD_drop_mem r3_132 131 (by omega))),
        ho12.2.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC_p14 u; have _o2 := hsh3.2.2.count_eq (a := u); have _o3 := ho16.2.2.2.2.1.count_eq (a := u)
          have _o4 := hsh2.2.2.count_eq (a := u); have _o5 := hrs1.2.2.count_eq (a := u); have _o6 := hrel10.2.count_eq (a := u)
          have _o7 := ho15.2.2.2.2.1.count_eq (a := u); have _o8 := ha15p.2.count_eq (a := u); have _o9 := hrel7.2.count_eq (a := u)
          have _o10 := ho14.2.2.2.2.2.1.count_eq (a := u); have _o11 := ha14p.2.count_eq (a := u); have _o12 := hsh1.2.2.count_eq (a := u)
          have _o13 := ho13.2.2.2.2.2.1.count_eq (a := u); have _o14 := hrel2.2.count_eq (a := u); have _o15 := hct1 u
          ; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 _o12 _o13 _o14 _o15 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 _o12 _o13 _o14 _o15; omega))]
  have hfr62_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r3_131 ++ keptWires k12).count w) →
      ∀ q ∈ sub, s6.basis q = s2.basis q := fun sub hle q hq =>
    (hfr6_not sub (fun u => by have _o1 := hle u; simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) q hq).trans
    ((hfr5_not sub (fun u => by have _o1 := hle u; simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) q hq).trans
    ((hfr4_not sub (fun u => by have _o1 := hle u; simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) q hq).trans
     (hfr3_not sub (fun u => by have _o1 := hle u; simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) q hq)))
  have h_b130_mem : (r3_131.drop 130).headD 0 = b130 := headD_take_eq r3_132 130 (by omega)
  refine ⟨⟨s6, rfl, by rw [ho16.1, ho15.1, ho14.1, ho13.1, hcx2.1, hcx1.1, ho12.1],
    (regValue_congr r3_131 _ _ (hfr62_not r3_131 (fun u => by simp only [List.count_append]; clear * -; omega))).trans hs2_r3_131,
    by rw [h_b130_mem, hfr62_not [b130] (fun u => by
        have _o1 := hct1 u; have _o2 := hct2 u; simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) b130 (by simp), hs2_b130],
    (regValue_congr r1_2 _ _ (fun q hq =>
      (hfr6_not r1_2 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
      ((hfr5_not r1_2 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
       (hfr4_not r1_2 (fun u => by simp only [List.count_append]; clear * -; omega) q hq)))).trans hs3_r1_2,
    hvr_r5_3.trans hs6_r5_2,
    hs1_k12.congr (fun q hq =>
      ((hfr62_not _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
       (hfr2_not q (hne_pair _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).1
         (hne_pair _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).2)).symm),
    hs3_k13.congr (fun q hq =>
      (hfr6_not _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
      ((hfr5_not _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
       (hfr4_not _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq))),
    hs4_k14.congr (fun q hq =>
      (hfr6_not _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
       (hfr5_not _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq)),
    hs5_k15.congr (hfr6_not _ (fun u => by simp only [List.count_append]; clear * -; omega)),
    hs6_k16, hs6_p14_0, hfr_all⟩,
    ⟨hpl_p1, by rw [← hr3_132]; exact ho12.2.2.2.1, hk1_12⟩,
    ⟨hpl_p3, by rw [← hr1_1]; exact ho13.2.2.2.2.1, hk1_13⟩,
    ⟨hpl_p6, by rw [← hr5]; exact ho14.2.2.2.2.1, hk1_14⟩,
    ⟨hpl_p9, by rw [← show (r5.drop 6).length = 130 by simp [hr5]]; exact ho15.2.2.2.1, hk1_15⟩,
    ⟨hpl_p13, by rw [← hl_r5_2]; exact ho16.2.2.2.1, hk1_16⟩,
    ⟨hpl_p14, by simp [r3_131, hr3_132], hl_r1_2, hl_r5_3⟩,
    hC_p14⟩

/-- Complete forward 21-op interpolation spec for `toom4InterpFwdR34`,
    directly reusing `W4_Toom4_L2.interpFwdL2_B4` for Ops 17–21! -/
theorem toom4InterpFwdR34_spec (y3_0 : Wire) (L : LeafRegs) (pool : Pool)
    (hnd : ([y3_0] ++ W4_Toom4_Sem7a.leafRegsWires L ++ pool).Nodup)
    (hL : W4_Toom4_Sem7a.LeafRegsLen L) (hpoolLen : 79 ≤ pool.length)
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hLv : LeafValuesR34 y0r y1 y2 y3 L s0.basis)
    (hpool0 : AllZero pool s0.basis) :
    let res := toom4InterpFwdR34 y3_0 L pool
    let I := res.2.1
    let K := res.2.2.1
    let p38 := res.2.2.2
    let out := run res.1 m s0
    InterpRegsLenR34 I ∧
    pool.length ≤ p38.length ∧
    List.Perm (W4_Toom4_Sem7a.interpRegsWires I ++ interpKeptWiresR34 K ++ p38)
      (W4_Toom4_Sem7a.leafRegsWires L ++ pool) ∧
    out.phase = s0.phase ∧
    InterpValuesR34 y0r y1 y2 y3 I out.basis ∧
    AllZero p38 out.basis ∧
    (∃ av : InterpAvR34,
      InterpAvRelR34 K p38.length av ∧
      InterpKeptLayoutsR34 K av ∧
      InterpKeptBitsR34 y0r y1 y2 y3 K out.basis) ∧
    ∀ q, q ∉ W4_Toom4_Sem7a.leafRegsWires L ++ pool → out.basis q = s0.basis q := by
  obtain ⟨hr0_l, hr1_l, hr2_l, hr3_l, hr4_l, hr5_l, hr6_l⟩ := hL
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hv5, hv6⟩ := hLv
  have F := W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3
  have hLw : ∀ w, (W4_Toom4_Sem7a.leafRegsWires L).count w =
      L.r0Hi.count w + L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w + L.r5.count w + L.r6Hi.count w := fun w => by
    simp only [W4_Toom4_Sem7a.leafRegsWires, List.count_append]
  unfold toom4InterpFwdR34
  dsimp (config := { etaStruct := .none }) only
  rcases he_r2_1 : grow L.r2 2 pool with ⟨r2_1, p1⟩; dsimp (config := { etaStruct := .none }) only
  rcases h01 : rsubKBC L.r1 r2_1 p1 with ⟨q01, k01, p2⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r2_2 : rshiftRelease r2_1 1 p2 with ⟨r2_2, p3⟩; dsimp (config := { etaStruct := .none }) only
  generalize hrp4 : release1 ((L.r4.drop 2).headD 0) p3 = p4
  rcases h02 : subKBC (L.r3.drop 3) (L.r4.drop 3 ++ [(L.r4.drop 1).headD 0]) none none p4 with ⟨q02, k02, p5⟩; dsimp (config := { etaStruct := .none }) only
  rcases ha03 : alloc3 p5 with ⟨w1, z1, z2, p7⟩; dsimp (config := { etaStruct := .none }) only
  rcases h03 : subKBC (w1 :: z1 :: z2 :: L.r0Hi) L.r1 none none p7 with ⟨q03b, k03, p8⟩; dsimp (config := { etaStruct := .none }) only
  generalize hrp9 : release [w1, z1, z2] p8 = p9
  rcases ha04 : alloc1 p9 with ⟨z3, p10⟩; dsimp (config := { etaStruct := .none }) only
  rcases h04 : subKBC (y3_0 :: z3 :: L.r6Hi) L.r1 none none p10 with ⟨q04, k04, p11⟩; dsimp (config := { etaStruct := .none }) only
  generalize hrp12 : release1 z3 p11 = p12
  rcases h05 : subKBC L.r1 (L.r5.drop 4) none none p12 with ⟨q05, k05, p13⟩; dsimp (config := { etaStruct := .none }) only
  rcases h06 : subKBC r2_2 L.r1 none none p13 with ⟨q06, k06, p14⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r1_1 : shrinkTop L.r1 1 p14 with ⟨r1_1, p15⟩; dsimp (config := { etaStruct := .none }) only
  rcases h07 : addKBC r1_1 (L.r3.drop 2) none none p15 with ⟨q07, k07, p16⟩; dsimp (config := { etaStruct := .none }) only
  rcases ha08 : alloc1 p16 with ⟨z4, p17⟩; dsimp (config := { etaStruct := .none }) only
  rcases h08 : addKBC (y3_0 :: z4 :: L.r6Hi) (L.r3.drop 6) none none p17 with ⟨q08, k08, p18⟩; dsimp (config := { etaStruct := .none }) only
  generalize hrp19 : release1 z4 p18 = p19
  rcases h09 : addKBC L.r0Hi (L.r3.drop 3) none none p19 with ⟨q09, k09, p22⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r3_1 : rshiftRelease L.r3 2 p22 with ⟨r3_1, p23⟩; dsimp (config := { etaStruct := .none }) only
  rcases h10 : subKBC r3_1 (L.r5.drop 2) none none p23 with ⟨q10, k10, p24⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r3_2 : lshiftAlloc r3_1 1 p24 with ⟨r3_2, p25⟩; dsimp (config := { etaStruct := .none }) only
  rcases h11 : addKBC (L.r4.headD 0 :: (L.r4.drop 3 ++ [(L.r4.drop 1).headD 0])) r3_2 none none p25 with ⟨q11, k11, p26⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r3_3 : rshiftRelease r3_2 1 p26 with ⟨r3_3, p27⟩; dsimp (config := { etaStruct := .none }) only
  generalize hrp28 : release1 ((r3_3.drop 133).headD 0) p27 = p28
  rcases h12 : exactDiv3KBC (r3_3.take 132) p28 with ⟨q12a, k12, p29⟩; dsimp (config := { etaStruct := .none }) only
  generalize hrp30 : release [(r3_3.drop 132).headD 0, ((r3_3.take 132).drop 131).headD 0] p29 = p30
  rcases h13 : addKBC ((r3_3.take 132).take 131) r1_1 none none p30 with ⟨q13, k13, p31⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r1_2 : shrinkTop r1_1 1 p31 with ⟨r1_2, p32⟩; dsimp (config := { etaStruct := .none }) only
  rcases ha14 : alloc1 p32 with ⟨z7, p33⟩; dsimp (config := { etaStruct := .none }) only
  rcases h14 : subKBC (y3_0 :: z7 :: L.r6Hi) L.r5 none none p33 with ⟨q14, k14, p34⟩; dsimp (config := { etaStruct := .none }) only
  generalize hrp35 : release1 z7 p34 = p35
  rcases ha15 : alloc3 p35 with ⟨w1c, z8, z9, p36⟩; dsimp (config := { etaStruct := .none }) only
  rcases h15 : subKBC (w1c :: z8 :: z9 :: L.r0Hi) (L.r5.drop 6) none none p36 with ⟨q15b, k15, p37⟩; dsimp (config := { etaStruct := .none }) only
  generalize hrp38 : release [w1c, z8, z9] p37 = p38
  rcases he_r5_1 : rshiftRelease L.r5 2 p38 with ⟨r5_1, p39⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r5_2 : shrinkTop r5_1 1 p39 with ⟨r5_2, p40⟩; dsimp (config := { etaStruct := .none }) only
  rcases h16 : exactDiv9KBC r5_2 p40 with ⟨q16, k16, p41⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r5_3 : shrinkTop r5_2 4 p41 with ⟨r5_3, p42⟩; dsimp (config := { etaStruct := .none }) only
  rcases h17 : subKBC r5_3 (r2_2.drop 1) none none p42 with ⟨q17, k17, p43⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r2_3 : shrinkTop r2_2 1 p43 with ⟨r2_3, p44⟩; dsimp (config := { etaStruct := .none }) only
  rcases h18 : subKBC r2_3 ((L.r4.headD 0 :: (L.r4.drop 3 ++ [(L.r4.drop 1).headD 0])).drop 2) none none p44 with ⟨q18, k18, p45⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r5_4 : lshiftAlloc r5_3 1 p45 with ⟨r5_4, p46⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r5_5 : grow r5_4 4 p46 with ⟨r5_5, p47⟩; dsimp (config := { etaStruct := .none }) only
  rcases h19 : rsubKBC (L.r4.headD 0 :: (L.r4.drop 3 ++ [(L.r4.drop 1).headD 0])) r5_5 p47 with ⟨q19, k19, p48⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r5_6 : rshiftRelease r5_5 1 p48 with ⟨r5_6, p49⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r5_7 : shrinkTop r5_6 1 p49 with ⟨r5_7, p50⟩; dsimp (config := { etaStruct := .none }) only
  rcases h20 : exactDiv15KBC r5_7 p50 with ⟨q20, k20, p51⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r5_8 : shrinkTop r5_7 4 p51 with ⟨r5_8, p52⟩; dsimp (config := { etaStruct := .none }) only
  rcases h21 : subKBC r5_8 ((L.r4.headD 0 :: (L.r4.drop 3 ++ [(L.r4.drop 1).headD 0])).drop 5) none none p52 with ⟨q21, k21, p53⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r4_3 : shrinkTop (L.r4.headD 0 :: (L.r4.drop 3 ++ [(L.r4.drop 1).headD 0])) 5 p53 with ⟨r4_3, p54⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_r4_4 : rshiftRelease r4_3 1 p54 with ⟨r4_4, p55⟩; dsimp (config := { etaStruct := .none }) only
  set r4_2 := L.r4.headD 0 :: (L.r4.drop 3 ++ [(L.r4.drop 1).headD 0])
  set b132 := (r3_3.drop 132).headD 0; set b133 := (r3_3.drop 133).headD 0
  set r3_132 := r3_3.take 132
  set b130 := (r3_132.drop 130).headD 0; set b131 := (r3_132.drop 131).headD 0
  set r3_131 := r3_132.take 131
  set pB1 := q01 ++ q02 ++ ([.X w1] ++ q03b ++ [.X w1]) ++ q04 ++ q05 ++ q06
  set pB2 := q07 ++ q08 ++ q09 ++ q10 ++ q11 ++ [.CX b132 b133]
  set pB3 := q12a ++ [.CX b131 b132, .CX b130 b131] ++ q13 ++ q14 ++ ([.X w1c] ++ q15b ++ [.X w1c]) ++ q16
  set pB4 := q17 ++ q18 ++ q19 ++ q20 ++ q21
  have hprog_eq : q01 ++ q02 ++ ([.X w1] ++ q03b ++ [.X w1]) ++ q04 ++ q05 ++ q06 ++
      q07 ++ q08 ++ q09 ++ q10 ++ q11 ++ [.CX b132 b133] ++ q12a ++ [.CX b131 b132, .CX b130 b131] ++
      q13 ++ q14 ++ ([.X w1c] ++ q15b ++ [.X w1c]) ++ q16 ++ q17 ++ q18 ++ q19 ++ q20 ++ q21 =
      pB1 ++ pB2 ++ pB3 ++ pB4 := by
    simp only [pB1, pB2, pB3, pB4, List.append_assoc]
  rw [hprog_eq]
  obtain ⟨mx3, mB4, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨mx2, mB3, hr⟩ := run_append2 _ _ mx3 s0; rw [hr]; clear hr
  obtain ⟨mB1, mB2, hr⟩ := run_append2 _ _ mx2 s0; rw [hr]; clear hr
  -- B1
  obtain ⟨⟨sB1, hrB1, hphB1, hvB1_r1, hvB1_r2, hvB1_r3, hvB1_r4, hvB1_r5, hkB1_01, hkB1_02, hkB1_03, hkB1_04, hkB1_05, hkB1_06, hzB1, hfrB1⟩,
    ⟨h01_pos, hp2_l, hl01, hk1_01⟩, ⟨hp5_l, hl02, hk1_02⟩, ⟨hp8_l, hl03, hk1_03⟩,
    ⟨hp11_l, hl04, hk1_04⟩, ⟨hp13_l, hl05, hk1_05⟩, ⟨hp14_l, hl06, hk1_06⟩,
    ⟨hp15_l, hl_r1_1, hl_r2_2, hl_r4_2⟩, hCB1⟩ :=
    interpFwdR34_B1 y3_0 L.r0Hi L.r6Hi L.r1 L.r2 L.r3 L.r4 L.r5 pool
      r2_1 r2_2 r1_1 w1 z1 z2 z3 p1 p2 p3 p4 p5 p7 p8 p9 p10 p11 p12 p13 p14 p15
      q01 q02 q03b q04 q05 q06 k01 k02 k03 k04 k05 k06
      (nodup_of_count_le_local hnd fun w => by have _o1 := hLw w; simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega)
      hr0_l hr6_l hr1_l hr2_l hr3_l hr4_l hr5_l (by omega)
      he_r2_1 h01 he_r2_2 hrp4 h02 ha03 h03 hrp9 ha04 h04 hrp12 h05 h06 he_r1_1
      y0r y1 y2 y3 hy0r hy1 hy2 hy3 F s0 mB1 hy3_0 hv0 hv1 hv2 hv3 hv4 hv5 hv6 hpool0
  rw [hrB1]
  change ∀ w, r1_1.count w + r2_2.count w + L.r3.count w + r4_2.count w + L.r5.count w + (keptWires k01).count w + (keptWires k02).count w +
    (keptWires k03).count w + (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w +
    p15.count w = L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w + L.r5.count w + pool.count w at hCB1
  have hfrB1_in : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ L.r0Hi ++ L.r6Hi).count w) →
      ∀ q ∈ sub, sB1.basis q = s0.basis q := fun sub hle q hq =>
    hfrB1 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hLw u; simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hq)
  -- B2
  obtain ⟨⟨sB2, hrB2, hphB2, hvB2_r3, hbB2_132, hvB2_r5, hkB2_07, hkB2_08, hkB2_09, hkB2_10, hkB2_11, hzB2, hfrB2⟩,
    ⟨hp16_l, hl07, hk1_07⟩, ⟨hp18_l, hl08, hk1_08⟩, ⟨hp22_l, hl09, hk1_09⟩,
    ⟨hp24_l, hl10, hk1_10⟩, ⟨hp26_l, hl11, hk1_11⟩, ⟨hp28_l, hl_r3_132⟩, hCB2⟩ :=
    interpFwdR34_B2 y3_0 L.r0Hi L.r6Hi L.r3 r1_1 r4_2 L.r5 p15
      r3_1 r3_2 r3_3 z4 p16 p17 p18 p19 p22 p23 p24 p25 p26 p27 p28
      q07 q08 q09 q10 q11 k07 k08 k09 k10 k11
      (nodup_of_count_le_local hnd fun w => by have _o1 := hLw w; have _o2 := hCB1 w; simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega)
      hr0_l hr6_l hr3_l hl_r1_1 hl_r4_2 hr5_l (by omega)
      h07 ha08 h08 hrp19 h09 he_r3_1 h10 he_r3_2 h11 he_r3_3 hrp28
      y0r y1 y2 y3 hy0r hy1 hy2 hy3 sB1 mB2
      (by rw [hfrB1_in [y3_0] (fun u => by simp only [List.count_append]; clear * -; omega) y3_0 (by simp), hy3_0])
      ((regValue_congr L.r0Hi _ _ (hfrB1_in L.r0Hi (fun u => by simp only [List.count_append]; clear * -; omega))).trans hv0)
      ((regValue_congr L.r6Hi _ _ (hfrB1_in L.r6Hi (fun u => by simp only [List.count_append]; clear * -; omega))).trans hv6)
      hvB1_r3 hvB1_r1 hvB1_r4 hvB1_r5 hzB1
  rw [hrB2]
  change r3_132.length = 132 at hl_r3_132
  change ∀ w, r3_132.count w + [b132].count w + L.r5.count w +
    (keptWires k07).count w + (keptWires k08).count w + (keptWires k09).count w +
    (keptWires k10).count w + (keptWires k11).count w + p28.count w =
    L.r3.count w + L.r5.count w + p15.count w at hCB2
  have hfrB2_in : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ L.r0Hi ++ L.r6Hi ++ r1_1 ++ r2_2 ++ r4_2 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04 ++ keptWires k05 ++ keptWires k06).count w) →
      ∀ q ∈ sub, sB2.basis q = sB1.basis q := fun sub hle q hq =>
    hfrB2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hLw u; have _o3 := hCB1 u; simp only [List.count_append] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hq)
  -- B3
  obtain ⟨⟨sB3, hrB3, hphB3, hvB3_r3, hbB3_130, hvB3_r1, hvB3_r5, hkB3_12, hkB3_13, hkB3_14, hkB3_15, hkB3_16, hzB3, hfrB3⟩,
    ⟨hp29_l, hl12, hk1_12⟩, ⟨hp31_l, hl13, hk1_13⟩, ⟨hp34_l, hl14, hk1_14⟩,
    ⟨hp37_l, hl15, hk1_15⟩, ⟨hp41_l, hl16, hk1_16⟩, ⟨hp42_l, hl_r3_131, hl_r1_2, hl_r5_3⟩, hCB3⟩ :=
    interpFwdR34_B3 y3_0 L.r0Hi L.r6Hi r3_132 b132 r1_1 L.r5 p28
      r1_2 r5_1 r5_2 r5_3 z7 w1c z8 z9 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42
      q12a q13 q14 q15b q16 k12 k13 k14 k15 k16
      (nodup_of_count_le_local hnd fun w => by have _o1 := hLw w; have _o2 := hCB1 w; have _o3 := hCB2 w; simp only [List.count_append] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega)
      hr0_l hr6_l hl_r3_132 hl_r1_1 hr5_l (by omega)
      h12 hrp30 h13 he_r1_2 ha14 h14 hrp35 ha15 h15 hrp38 he_r5_1 he_r5_2 h16 he_r5_3
      y0r y1 y2 y3 hy0r hy1 hy2 hy3 sB2 mB3
      (by rw [hfrB2_in [y3_0] (fun u => by simp only [List.count_append]; clear * -; omega) y3_0 (by simp),
              hfrB1_in [y3_0] (fun u => by simp only [List.count_append]; clear * -; omega) y3_0 (by simp), hy3_0])
      ((regValue_congr L.r0Hi _ _ (fun q hq =>
        (hfrB2_in L.r0Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
        (hfrB1_in L.r0Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq))).trans hv0)
      ((regValue_congr L.r6Hi _ _ (fun q hq =>
        (hfrB2_in L.r6Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
        (hfrB1_in L.r6Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq))).trans hv6)
      hvB2_r3 hbB2_132
      ((regValue_congr r1_1 _ _ (hfrB2_in r1_1 (fun u => by simp only [List.count_append]; clear * -; omega))).trans hvB1_r1)
      hvB2_r5 hzB2
  rw [hrB3]
  change r3_131.length = 131 at hl_r3_131
  change ∀ w, r3_131.count w + r1_2.count w + r5_3.count w +
    (keptWires k12).count w + (keptWires k13).count w + (keptWires k14).count w +
    (keptWires k15).count w + (keptWires k16).count w + p42.count w =
    r3_132.count w + [b132].count w + r1_1.count w + L.r5.count w + p28.count w at hCB3
  have hfrB3_in : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ L.r0Hi ++ L.r6Hi ++ r2_2 ++ r4_2 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04 ++ keptWires k05 ++ keptWires k06 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11).count w) →
      ∀ q ∈ sub, sB3.basis q = sB2.basis q := fun sub hle q hq =>
    hfrB3 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hLw u; have _o3 := hCB1 u; have _o4 := hCB2 u; simp only [List.count_append] at _o1 _o2 _o3 _o4 ⊢; clear * - _o1 _o2 _o3 _o4; omega) hq)
  -- B4: REUSE public W4_Toom4_L2.interpFwdL2_B4 VERBATIM!
  obtain ⟨⟨sB4, hrB4, hphB4, hvB4_r2, hvB4_r5, hvB4_r4, hkB4_17, hkB4_18, hkB4_19, hkB4_20, hkB4_21, hzB4, hfrB4⟩,
    hp43_l, hl17, hk1_17, hp45_l, hl18, hk1_18, h19_pos, hp48_l, hl19, hk1_19,
    hp51_l, hl20, hk1_20, hp53_l, hl21, hk1_21, hp55_l, hl_r2_3, hl_r5_8, hl_r4_4, hCB4⟩ :=
    W4_Toom4_L2.interpFwdL2_B4 y3_0 L.r0Hi L.r6Hi r5_3 r2_2 r4_2 p42
      r2_3 r5_4 r5_5 r5_6 r5_7 r5_8 r4_3 r4_4 p43 p44 p45 p46 p47 p48 p49 p50 p51 p52 p53 p54 p55
      q17 q18 q19 q20 q21 k17 k18 k19 k20 k21
      (nodup_of_count_le_local hnd fun w => by have _o1 := hLw w; have _o2 := hCB1 w; have _o3 := hCB2 w; have _o4 := hCB3 w; simp only [List.count_append] at _o1 _o2 _o3 _o4 ⊢; clear * - _o1 _o2 _o3 _o4; omega)
      hr0_l hr6_l hl_r5_3 hl_r2_2 hl_r4_2 (by omega)
      h17 he_r2_3 h18 he_r5_4 he_r5_5 h19 he_r5_6 he_r5_7 h20 he_r5_8 h21 he_r4_3 he_r4_4
      y0r y1 y2 y3 hy3 F sB3 mB4
      (by rw [hfrB3_in [y3_0] (fun u => by simp only [List.count_append]; clear * -; omega) y3_0 (by simp),
              hfrB2_in [y3_0] (fun u => by simp only [List.count_append]; clear * -; omega) y3_0 (by simp),
              hfrB1_in [y3_0] (fun u => by simp only [List.count_append]; clear * -; omega) y3_0 (by simp), hy3_0])
      ((regValue_congr L.r0Hi _ _ (fun q hq =>
        (hfrB3_in L.r0Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
        ((hfrB2_in L.r0Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
         (hfrB1_in L.r0Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq)))).trans hv0)
      ((regValue_congr L.r6Hi _ _ (fun q hq =>
        (hfrB3_in L.r6Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
        ((hfrB2_in L.r6Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
         (hfrB1_in L.r6Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq)))).trans hv6)
      hvB3_r5
      ((regValue_congr r2_2 _ _ (fun q hq =>
        (hfrB3_in r2_2 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
        (hfrB2_in r2_2 (fun u => by simp only [List.count_append]; clear * -; omega) q hq))).trans hvB1_r2)
      ((regValue_congr r4_2 _ _ (fun q hq =>
        (hfrB3_in r4_2 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
        (hfrB2_in r4_2 (fun u => by simp only [List.count_append]; clear * -; omega) q hq))).trans hvB1_r4)
      hzB3
  rw [hrB4]
  have hfrB4_in : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ L.r0Hi ++ L.r6Hi ++ r3_131 ++ r1_2 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04 ++ keptWires k05 ++ keptWires k06 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14 ++ keptWires k15 ++ keptWires k16).count w) →
      ∀ q ∈ sub, sB4.basis q = sB3.basis q := fun sub hle q hq =>
    hfrB4 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hLw u; have _o3 := hCB1 u; have _o4 := hCB2 u; have _o5 := hCB3 u; simp only [List.count_append] at _o1 _o2 _o3 _o4 _o5 ⊢; clear * - _o1 _o2 _o3 _o4 _o5; omega) hq)
  have hfr432 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ L.r0Hi ++ L.r6Hi ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04 ++ keptWires k05 ++ keptWires k06 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11).count w) →
      ∀ q ∈ sub, sB4.basis q = sB2.basis q := fun sub hle q hq =>
    (hfrB4_in sub (fun u => by have _o1 := hle u; simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) q hq).trans
    (hfrB3_in sub (fun u => by have _o1 := hle u; simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) q hq)
  refine ⟨⟨hr0_l, hl_r4_4, hl_r1_2, hl_r2_3, hl_r3_131, hl_r5_8, hr6_l⟩,
    by omega,
    List.perm_iff_count.mpr (fun w => by
      have _o1 := hCB1 w; have _o2 := hCB2 w; have _o3 := hCB3 w; have _o4 := hCB4 w
      ; simp only [W4_Toom4_Sem7a.interpRegsWires, interpKeptWiresR34, W4_Toom4_Sem7a.leafRegsWires, List.count_append] at _o1 _o2 _o3 _o4 ⊢; clear * - _o1 _o2 _o3 _o4; omega),
    by rw [hphB4, hphB3, hphB2, hphB1],
    ⟨(regValue_congr L.r0Hi _ _ (fun q hq =>
       (hfr432 L.r0Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
       ((hfrB2_in L.r0Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
        (hfrB1_in L.r0Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq)))).trans hv0,
     hvB4_r4,
     (regValue_congr r1_2 _ _ (hfrB4_in r1_2 (fun u => by simp only [List.count_append]; clear * -; omega))).trans hvB3_r1,
     hvB4_r2,
     (regValue_congr r3_131 _ _ (hfrB4_in r3_131 (fun u => by simp only [List.count_append]; clear * -; omega))).trans hvB3_r3,
     by rw [hfrB4_in [(r3_131.drop 130).headD 0] (fun u => by
            have := List.count_pos_iff.mpr (headD_drop_mem r3_131 130 (by omega))
            simp only [List.count_append, List.count_cons, List.count_nil]
            by_cases he : u = (r3_131.drop 130).headD 0
            · subst he; simp only [beq_self_eq_true, ↓reduceIte]; omega
            · rw [beq_false_of_ne (Ne.symm he)]; simp) _ (by simp), hbB3_130],
     hvB4_r5,
     (regValue_congr L.r6Hi _ _ (fun q hq =>
       (hfr432 L.r6Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
       ((hfrB2_in L.r6Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
        (hfrB1_in L.r6Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq)))).trans hv6⟩,
    hzB4,
    ⟨⟨p2.length, p5.length, p8.length, p11.length, p13.length, p14.length, p16.length, p18.length,
      p22.length, p24.length, p26.length, p29.length, p31.length, p34.length, p37.length, p41.length,
      p43.length, p45.length, p48.length, p51.length, p53.length⟩,
     ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩,
     ⟨hl01, hl02, hl03, hl04, hl05, hl06, hl07, hl08, hl09, hl10, hl11,
      hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩,
     ⟨hkB1_01.congr (fun q hq => (hfr432 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans (hfrB2_in _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq)),
      hkB1_02.congr (fun q hq => (hfr432 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans (hfrB2_in _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq)),
      hkB1_03.congr (fun q hq => (hfr432 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans (hfrB2_in _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq)),
      hkB1_04.congr (fun q hq => (hfr432 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans (hfrB2_in _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq)),
      hkB1_05.congr (fun q hq => (hfr432 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans (hfrB2_in _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq)),
      hkB1_06.congr (fun q hq => (hfr432 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans (hfrB2_in _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq)),
      hkB2_07.congr (hfr432 _ (fun u => by simp only [List.count_append]; clear * -; omega)),
      hkB2_08.congr (hfr432 _ (fun u => by simp only [List.count_append]; clear * -; omega)),
      hkB2_09.congr (hfr432 _ (fun u => by simp only [List.count_append]; clear * -; omega)),
      hkB2_10.congr (hfr432 _ (fun u => by simp only [List.count_append]; clear * -; omega)),
      hkB2_11.congr (hfr432 _ (fun u => by simp only [List.count_append]; clear * -; omega)),
      hkB3_12.congr (fun q hq => (hfrB4_in _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).symm),
      hkB3_13.congr (hfrB4_in _ (fun u => by simp only [List.count_append]; clear * -; omega)),
      hkB3_14.congr (hfrB4_in _ (fun u => by simp only [List.count_append]; clear * -; omega)),
      hkB3_15.congr (hfrB4_in _ (fun u => by simp only [List.count_append]; clear * -; omega)),
      hkB3_16.congr (fun q hq => (hfrB4_in _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).symm),
      hkB4_17, hkB4_18, hkB4_19, hkB4_20, hkB4_21⟩⟩,
    fun q hq => by
      have hq1 : q ∉ L.r1 ++ L.r2 ++ L.r3 ++ L.r4 ++ L.r5 ++ pool :=
        fun hm => hq (List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hm; have := hLw q; simp only [List.count_append] at *; omega))
      have hq2 : q ∉ L.r3 ++ L.r5 ++ p15 :=
        fun hm => hq (List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hm; have := hLw q; have := hCB1 q; simp only [List.count_append] at *; omega))
      have hq3 : q ∉ r3_132 ++ [b132] ++ r1_1 ++ L.r5 ++ p28 :=
        fun hm => hq (List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hm; have := hLw q; have := hCB1 q; have := hCB2 q; simp only [List.count_append] at *; omega))
      have hq4 : q ∉ r5_3 ++ r2_2 ++ r4_2 ++ p42 :=
        fun hm => hq (List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hm; have := hLw q; have := hCB1 q; have := hCB2 q; have := hCB3 q; simp only [List.count_append] at *; omega))
      rw [hfrB4 q hq4, hfrB3 q hq3, hfrB2 q hq2, hfrB1 q hq1]⟩

end InterpR34Sem

end ECDSAAdd.Entrant.OptSquareR34

end Consolidated_OptSquareR34Part4

-- ===== Consolidated OptSquareR34Part5 =====
section Consolidated_OptSquareR34Part5

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OptSquareR34

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic ECDSAAdd.Entrant
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7 W4_Toom4_Sem7a

theorem count_mem_of_le {α : Type} [DecidableEq α] {l₁ l₂ : List α} {x : α}
    (hle : ∀ u, l₁.count u ≤ l₂.count u) (hm : x ∈ l₁) : x ∈ l₂ :=
  List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hm; have := hle x; omega)

section InterpR34Sem

attribute [local irreducible]
  alloc alloc1 alloc2 alloc3 release release1
  grow shrinkTop rshiftRelease lshiftAlloc
  addKBC addKBCRev subKBC subKBCRev rsubKBC rsubKBCRev
  exactDiv3KBC exactMul3KBC exactDiv9KBC exactMul9KBC exactDiv15KBC exactMul15KBC
  ECDSAAdd.run

theorem revR34_B3
    (y3_0 : Wire) (r0Hi r6Hi r3_131 r1 r5_5 : List Wire) (k12 k13 k14 k15 k16 : List BankEntry) (p13 : Pool)
    (r5_6 r5_7 r5_8 r1_1 : List Wire) (w1 z1 z2 z3 b131 b132 : Wire)
    (p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Pool)
    (q16 q15b q14 q13 q12a : Program)
    (hnd : ([y3_0] ++ r0Hi ++ r6Hi ++ r3_131 ++ r1 ++ r5_5 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14 ++ keptWires k15 ++ keptWires k16 ++ p13).Nodup)
    (hr0 : r0Hi.length = 125) (hr6 : r6Hi.length = 126)
    (hr3_131 : r3_131.length = 131) (hr1 : r1.length = 130) (hr5_5 : r5_5.length = 129)
    (a11 a12 a13 a14 a15 a16 : Nat)
    (hl12 : KbcLayout 1 132 a12 k12) (hl13 : KbcLayout 0 131 a13 k13)
    (hl14 : KbcLayout 0 136 a14 k14) (hl15 : KbcLayout 0 130 a15 k15) (hl16 : KbcLayout 3 133 a16 k16)
    (hp13_l : p13.length = a16 + 4) (hp15_l : p15.length = a15 + 6)
    (hp20_l : p20.length = a14 + 1) (hp23_l : p23.length = a13 + 1)
    (hp25_l : p25.length = a12 + 2) (hp27_l : p27.length = a11 + 2)
    (he_p14 : grow r5_5 4 p13 = (r5_6, p14))
    (he_p15 : exactMul9KBC r5_6 k16 p14 = (q16, p15))
    (he_p16 : grow r5_6 1 p15 = (r5_7, p16))
    (he_p17 : lshiftAlloc r5_7 2 p16 = (r5_8, p17))
    (he_p18 : alloc3 p17 = (w1, z1, z2, p18))
    (he_p19 : subKBCRev (w1 :: z1 :: z2 :: r0Hi) (r5_8.drop 6) k15 none none p18 = (q15b, p19))
    (he_p20 : release [w1, z1, z2] p19 = p20)
    (he_p21 : alloc1 p20 = (z3, p21))
    (he_p22 : subKBCRev (y3_0 :: z3 :: r6Hi) r5_8 k14 none none p21 = (q14, p22))
    (he_p23 : release1 z3 p22 = p23)
    (he_p24 : grow r1 1 p23 = (r1_1, p24))
    (he_p25 : addKBCRev r3_131 r1_1 k13 none none p24 = (q13, p25))
    (he_p26 : alloc2 p25 = (b131, b132, p26))
    (he_p27 : exactMul3KBC (r3_131 ++ [b131]) k12 p26 = (q12a, p27))
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hv0 : regValue r0Hi s0.basis = (y0r * y0r + y0r) / 2)
    (hv6 : regValue r6Hi s0.basis = (y3 * y3) / 4)
    (hv3_131 : regValue r3_131 s0.basis = ivR34_nc4_131 y1 y2 y3)
    (hb130 : s0.basis ((r3_131.drop 130).headD 0) = decide (0 < iv_c4 y1 y2 y3))
    (hv1 : regValue r1 s0.basis = iv_c2 y0r y1 y2)
    (hv5 : regValue r5_5 s0.basis = W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2)
    (hk12 : Div2kp1Kept 1 (ivR34_nc4_132 y1 y2 y3) k12 s0.basis)
    (hk13 : AddKbcKept (ivR34_nc4_131 y1 y2 y3) (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) false k13 s0.basis)
    (hk14 : SubKbcKept (iv_c6 y3) (W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3) false k14 s0.basis)
    (hk15 : SubKbcKept (iv_c0 y0r) (W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 / 2 ^ 6) false k15 s0.basis)
    (hk16 : Div2kp1Kept 3 (W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2) k16 s0.basis)
    (hz_p13 : AllZero p13 s0.basis) :
    let b130 := (r3_131.drop 130).headD 0
    let r3_132 := r3_131 ++ [b131]
    ∃ out : State,
      run (q16 ++ ([.X w1] ++ q15b ++ [.X w1]) ++ q14 ++ q13 ++ [.CX b130 b131, .CX b131 b132] ++ q12a) m s0 = out ∧
      out.phase = s0.phase ∧
      regValue r3_132 out.basis = ivR34_n3c4 y1 y2 y3 % 2 ^ 132 ∧
      out.basis b132 = decide (0 < iv_c4 y1 y2 y3) ∧
      regValue r1_1 out.basis = W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3 ∧
      regValue r5_8 out.basis = W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3 ∧
      AllZero p27 out.basis ∧
      r3_132.length = 132 ∧ r1_1.length = 131 ∧ r5_8.length = 136 ∧
      (∀ w, r3_132.count w + [b132].count w + r1_1.count w + r5_8.count w + p27.count w =
        r3_131.count w + r1.count w + r5_5.count w + (keptWires k12).count w +
        (keptWires k13).count w + (keptWires k14).count w + (keptWires k15).count w +
        (keptWires k16).count w + p13.count w) ∧
      ∀ q, q ∉ r3_131 ++ r1 ++ r5_5 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14 ++ keptWires k15 ++ keptWires k16 ++ p13 →
        out.basis q = s0.basis q := by
  intro b130 r3_132
  -- Pull arithmetic facts lazily so `omega` never scans large conjunctive facts (F, R34, revL2_ops).
  obtain ⟨mx5, m12, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨mx4, mcx, hr⟩ := run_append2 _ _ mx5 s0; rw [hr]; clear hr
  obtain ⟨mx3, m13, hr⟩ := run_append2 _ _ mx4 s0; rw [hr]; clear hr
  obtain ⟨mx2, m14, hr⟩ := run_append2 _ _ mx3 s0; rw [hr]; clear hr
  obtain ⟨m16, m15, hr⟩ := run_append2 _ _ mx2 s0; rw [hr]; clear hr
  -- rev16: grow 4; exactMul9KBC
  have hP14 := grow_perm r5_5 4 p13 (by omega); rw [he_p14] at hP14; dsimp only at hP14
  have hl_r5_6 : r5_6.length = 133 := by omega
  have hpl_p14 : p14.length = a16 := by omega
  obtain ⟨hv_r5_6, hz_p14⟩ := grow_val_allZero he_p14 (by omega) hz_p13
  have hC14 : ∀ w, r5_6.count w + p14.count w = r5_5.count w + p13.count w := fun w => by
    have _o1 := hP14.2.2.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega
  have ho16 := exactMul9KBC_spec r5_6 k16 p14
    (nodup_of_count_le_local hnd fun w => by have _o1 := hC14 w; simp only [List.count_append]; clear * - _o1; omega)
    (by omega) a16 (by rw [hl_r5_6]; exact hl16) (by omega) s0 m16 hz_p14 (by rw [hv_r5_6, hv5]; exact hk16)
  rw [he_p15] at ho16; dsimp only at ho16
  generalize hs1e : run q16 m16 s0 = s1 at *
  have hs1_r5_6 : regValue r5_6 s1.basis = 9 * (W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2) := by
    have F16a := (W4_Toom4_L2.revL2_ops y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.1.2.2.2.2.2.2
    rw [ho16.2.1, hl_r5_6, hv_r5_6, hv5, Nat.mod_eq_of_lt F16a]
  have hC15 : ∀ w, r5_6.count w + p15.count w = r5_5.count w + (keptWires k16).count w + p13.count w := fun w => by
    have _o1 := hC14 w; have _o2 := ho16.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hs1_p15_0 : AllZero p15 s1.basis := fun w hw => by
    have hm := ho16.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho16.2.2.1 w h1
    · rw [ho16.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC15 u; have _o2 := ho16.2.2.2.1.count_eq (a := u); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) h2)]
      exact hz_p14 w h2
  have hfr1_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r3_131 ++ r1 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14 ++ keptWires k15).count w) →
      ∀ q ∈ sub, s1.basis q = s0.basis q := fun sub hle q hq =>
    ho16.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC15 u; have _o3 := ho16.2.2.2.1.count_eq (a := u); simp only [List.count_append] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hq)
  -- rev15: grow 1; lshiftAlloc 2; alloc3; subKBCRev_r0_wrap_spec; release
  have hP16 := grow_perm r5_6 1 p15 (by omega); rw [he_p16] at hP16; dsimp only at hP16
  have hl_r5_7 : r5_7.length = 134 := by omega
  have hpl_p16 : p16.length = a15 + 5 := by omega
  obtain ⟨hv_r5_7, hs1_p16_0⟩ := grow_val_allZero he_p16 (by omega) hs1_p15_0
  have hP17 := lshiftAlloc_perm r5_7 2 p16 (by omega); rw [he_p17] at hP17; dsimp only at hP17
  have hl_r5_8 : r5_8.length = 136 := by omega
  have hpl_p17 : p17.length = a15 + 3 := by omega
  obtain ⟨hv_r5_8, hs1_p17_0⟩ := lshiftAlloc_val_allZero he_p17 (by omega) hs1_p16_0
  have hs1_r5_8 : regValue r5_8 s1.basis = W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 - 2 ^ 6 * iv_c0 y0r := by
    have F15c := (W4_Toom4_L2.revL2_ops y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1.2.2.1
    rw [hv_r5_8, hv_r5_7, hs1_r5_6]; exact F15c.symm
  have hC17 : ∀ w, r5_8.count w + p17.count w = r5_5.count w + (keptWires k16).count w + p13.count w := fun w => by
    have _o1 := hC15 w; have _o2 := hP16.2.2.count_eq (a := w); have _o3 := hP17.2.2.count_eq (a := w)
    ; simp only [List.count_append] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega
  clear hC15
  have ha18p := alloc3_perm p17 (by omega); rw [he_p18] at ha18p; dsimp only at ha18p
  have hpl_p18 : p18.length = a15 := by omega
  have hs1_w : AllZero [w1, z1, z2] s1.basis :=
    allZero_sub_r34 (fun w => by have _o1 := ha18p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) hs1_p17_0
  have hs1_p18_0 : AllZero p18 s1.basis :=
    allZero_sub_r34 (fun w => by have _o1 := ha18p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) hs1_p17_0
  have hC18 : ∀ w, r5_8.count w + [w1, z1, z2].count w + p18.count w =
      r5_5.count w + (keptWires k16).count w + p13.count w := fun w => by
    have _o1 := hC17 w; have _o2 := ha18p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  clear hC17
  have hs1_r5d6 : regValue (r5_8.drop 6) s1.basis = (W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 / 2 ^ 6 + 2 ^ 130 - iv_c0 y0r) % 2 ^ 130 := by
    rw [regValue_drop_eq, hs1_r5_8]
    have haux : ∀ a b : Nat, a < 2 ^ 136 → 2 ^ 6 * b ≤ a → (a - 2 ^ 6 * b) / 2 ^ 6 = (a / 2 ^ 6 + 2 ^ 130 - b) % 2 ^ 130 := fun a b ha hb => by omega
    have hO := (W4_Toom4_L2.revL2_ops y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1
    exact haux _ _ hO.1 hO.2.1
  have hnd15 : (w1 :: z1 :: z2 :: r0Hi ++ r5_8.drop 6 ++ keptWires k15 ++ p18).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC18 w; have _o2 := W4_Toom4_Sem.count_drop_le r5_8 6 w; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hs1_r0 : regValue r0Hi s1.basis = (y0r * y0r + y0r) / 2 :=
    (regValue_congr r0Hi _ _ (hfr1_not r0Hi (fun u => by simp only [List.count_append]; clear * -; omega))).trans hv0
  have ho15 := subKBCRev_r0_wrap_spec w1 z1 z2 r0Hi (r5_8.drop 6) k15 p18 hnd15 (by simp; omega) (by simp; omega)
    a15 (by simp [hl_r5_8]; exact hl15) (by omega) y0r (W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 / 2 ^ 6) hy0r
    (by have hr14 := (W4_Toom4_L2.revL2_ops y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1.1; simp only [List.length_drop, hl_r5_8]; omega) s1 m15
    (hs1_w w1 (by simp)) (hs1_w z1 (by simp)) (hs1_w z2 (by simp)) hs1_r0
    (by simpa [show (r5_8.drop 6).length = 130 by simp [hl_r5_8]] using hs1_r5d6)
    (hk15.congr (hfr1_not _ (fun u => by simp only [List.count_append]; clear * -; omega))) hs1_p18_0
  rw [he_p19] at ho15; dsimp only at ho15
  generalize hs2e : run ([.X w1] ++ q15b ++ [.X w1]) m15 s1 = s2 at *
  have hrel20 := release_perm [w1, z1, z2] p19; rw [he_p20] at hrel20
  have hC20 : ∀ w, r5_8.count w + p20.count w =
      r5_5.count w + (keptWires k15).count w + (keptWires k16).count w + p13.count w := fun w => by
    have _o1 := hC18 w; have _o2 := ho15.2.2.2.1.count_eq (a := w); have _o3 := hrel20.2.count_eq (a := w)
    ; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega
  have hs2_r5_8 : regValue r5_8 s2.basis = W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 := by
    rw [regValue_drop_take_split r5_8 6 s2.basis,
        regValue_congr (r5_8.take 6) _ _ (fun q hq => ho15.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have _o1 := hC18 u; have _o2 := count_take_drop_eq r5_8 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hq)),
        ho15.2.1]
    have hlo : regValue (r5_8.take 6) s1.basis = W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 % 2 ^ 6 := by
      have hsp := regValue_drop_take_split r5_8 6 s1.basis
      have hlt : regValue (r5_8.take 6) s1.basis < 2 ^ 6 := by
        have := regValue_lt (r5_8.take 6) s1.basis; rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
      rw [hs1_r5_8] at hsp; have := (W4_Toom4_L2.revL2_ops y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1.2.1; omega
    rw [hlo]; omega
  have hs2_p20_0 : AllZero p20 s2.basis :=
    allZero_release_r34 he_p20
      (fun w hw => (ho15.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC20 u; have _o2 := hrel20.2.count_eq (a := u); have _o3 := ho15.2.2.2.1.count_eq (a := u)
        have _o4 := W4_Toom4_Sem.count_drop_le r5_8 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 ⊢; clear * - _o1 _o2 _o3 _o4; omega) hw)).trans (hs1_w w hw))
      (fun w hw => by
        have hm := ho15.2.2.2.1.subset hw
        simp only [List.mem_append] at hm
        rcases hm with h1 | h2
        · exact ho15.2.2.1 w h1
        · rw [ho15.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
            have _o1 := hC20 u; have _o2 := hrel20.2.count_eq (a := u); have _o3 := ho15.2.2.2.1.count_eq (a := u)
            have _o4 := W4_Toom4_Sem.count_drop_le r5_8 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 ⊢; clear * - _o1 _o2 _o3 _o4; omega) h2)]
          exact hs1_p18_0 w h2)
  have hfr2_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r3_131 ++ r1 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14).count w) →
      ∀ q ∈ sub, s2.basis q = s1.basis q := fun sub hle q hq =>
    ho15.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC18 u; have _o3 := W4_Toom4_Sem.count_drop_le r5_8 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hq)
  -- rev14: alloc1; subKBCRev; release1
  have ha21p := alloc1_perm p20 (by omega); rw [he_p21] at ha21p; dsimp only at ha21p
  have hpl_p21 : p21.length = a14 := by omega
  have hs2_z3 : s2.basis z3 = false := hs2_p20_0 z3 (ha21p.2.subset (by simp))
  have hs2_p21_0 : AllZero p21 s2.basis := fun w hw => hs2_p20_0 w (ha21p.2.subset (by simp [hw]))
  have hC21 : ∀ w, r5_8.count w + [z3].count w + p21.count w =
      r5_5.count w + (keptWires k15).count w + (keptWires k16).count w + p13.count w := fun w => by
    have _o1 := hC20 w; have _o2 := ha21p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  clear hC20
  have hs2_c6 : regValue (y3_0 :: z3 :: r6Hi) s2.basis = iv_c6 y3 := by
    rw [regValue_cons_eq, regValue_cons_eq,
        hfr2_not [y3_0] (fun u => by simp only [List.count_append]; clear * -; omega) y3_0 (by simp),
        hfr1_not [y3_0] (fun u => by simp only [List.count_append]; clear * -; omega) y3_0 (by simp), hy3_0,
        hs2_z3, Bool.toNat_false, Nat.zero_add,
        regValue_congr r6Hi _ _ (fun q hq =>
          (hfr2_not r6Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
          (hfr1_not r6Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq)), hv6]
    exact c6_val_eq y3
  have hnd14 : (y3_0 :: z3 :: r6Hi ++ r5_8 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k14 ++ p21).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC21 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega
  have ho14 := subKBCRev_spec (y3_0 :: z3 :: r6Hi) r5_8 k14 none none p21 hnd14 (by omega) (by simp; omega)
    a14 (by rw [hl_r5_8]; exact hl14) (by omega) (iv_c6 y3) (W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3) false
    (by rw [hl_r5_8]; exact (W4_Toom4_L2.revL2_ops y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1.2.2.2.2.1) s2 m14 hs2_p21_0 hs2_c6
    (by rw [hl_r5_8, hs2_r5_8, Bool.toNat_false, Nat.add_zero]; have hO := (W4_Toom4_L2.revL2_ops y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1.2.2.2; have := hO.1; have := hO.2.1; have := hO.2.2.1; omega)
    rfl (hk14.congr (fun q hq => (hfr2_not _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
      (hfr1_not _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq)))
  rw [he_p22] at ho14; dsimp only at ho14
  generalize hs3e : run q14 m14 s2 = s3 at *
  have hrel23 := release1_perm z3 p22; rw [he_p23] at hrel23
  have hC23 : ∀ w, r5_8.count w + p23.count w =
      r5_5.count w + (keptWires k14).count w + (keptWires k15).count w + (keptWires k16).count w + p13.count w := fun w => by
    have _o1 := hC21 w; have _o2 := ho14.2.2.2.2.1.count_eq (a := w); have _o3 := hrel23.2.count_eq (a := w)
    ; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega
  have hs3_p23_0 : AllZero p23 s3.basis :=
    allZero_release1_r34 he_p23
      ((ho14.2.2.2.2.2 z3 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := [z3]) hnd (fun u => by
        have _o1 := hC21 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) (List.mem_cons_self))).trans hs2_z3)
      (fun w hw => by
        have hm := ho14.2.2.2.2.1.subset hw
        simp only [List.mem_append] at hm
        rcases hm with h1 | h2
        · exact ho14.2.2.2.1 w h1
        · rw [ho14.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
            have _o1 := hC21 u; have _o2 := hrel23.2.count_eq (a := u); have _o3 := ho14.2.2.2.2.1.count_eq (a := u)
            ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) h2)]
          exact hs2_p21_0 w h2)
  have hfr3_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r3_131 ++ r1 ++ keptWires k12 ++ keptWires k13).count w) →
      ∀ q ∈ sub, s3.basis q = s2.basis q := fun sub hle q hq =>
    ho14.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC21 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hq)
  -- rev13: grow r1 1; addKBCRev r3_131 r1_1 k13
  have hP24 := grow_perm r1 1 p23 (by omega); rw [he_p24] at hP24; dsimp only at hP24
  have hl_r1_1 : r1_1.length = 131 := by omega
  have hpl_p24 : p24.length = a13 := by omega
  obtain ⟨hv_r1_1, hs3_p24_0⟩ := grow_val_allZero he_p24 (by omega) hs3_p23_0
  have hC24 : ∀ w, r1_1.count w + r5_8.count w + p24.count w =
      r1.count w + r5_5.count w + (keptWires k14).count w + (keptWires k15).count w + (keptWires k16).count w + p13.count w := fun w => by
    have _o1 := hC23 w; have _o2 := hP24.2.2.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  clear hC23
  have hfr31 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r3_131 ++ r1 ++ keptWires k12 ++ keptWires k13).count w) →
      ∀ q ∈ sub, s3.basis q = s0.basis q := fun sub hle q hq =>
    (hfr3_not sub hle q hq).trans ((hfr2_not sub (fun u => by have _o1 := hle u; simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) q hq).trans
      (hfr1_not sub (fun u => by have _o1 := hle u; simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) q hq))
  have hs3_r3 : regValue r3_131 s3.basis = ivR34_nc4_131 y1 y2 y3 :=
    (regValue_congr r3_131 _ _ (hfr31 r3_131 (fun u => by simp only [List.count_append]; clear * -; omega))).trans hv3_131
  have hs3_r1_1 : regValue r1_1 s3.basis = (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3 + ivR34_nc4_131 y1 y2 y3) % 2 ^ 131 := by
    rw [hv_r1_1, regValue_congr r1 _ _ (hfr31 r1 (fun u => by simp only [List.count_append]; clear * -; omega)), hv1]
    rw [Nat.add_comm]; exact (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.2.2.2.2.2.symm
  have hnd13 : (r3_131 ++ r1_1 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k13 ++ p24).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC24 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 ⊢; clear * - _o1; omega
  have ho13 := addKBCRev_spec r3_131 r1_1 k13 none none p24 hnd13 (by omega) (by omega)
    a13 (by rw [hl_r1_1]; exact hl13) (by omega) (ivR34_nc4_131 y1 y2 y3) (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) false
    (by rw [hl_r1_1]; exact (W4_Toom4_L2.revL2_ops y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1.2.2.2.2.2.2.2.1) s3 m13 hs3_p24_0 hs3_r3
    (by rw [hl_r1_1, hs3_r1_1, Bool.toNat_false, Nat.add_zero])
    rfl (hk13.congr (hfr31 _ (fun u => by simp only [List.count_append]; clear * -; omega)))
  rw [he_p25] at ho13; dsimp only at ho13
  generalize hs4e : run q13 m13 s3 = s4 at *
  have hC25 : ∀ w, r1_1.count w + r5_8.count w + p25.count w =
      r1.count w + r5_5.count w + (keptWires k13).count w + (keptWires k14).count w + (keptWires k15).count w + (keptWires k16).count w + p13.count w := fun w => by
    have _o1 := hC24 w; have _o2 := ho13.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hs4_p25_0 : AllZero p25 s4.basis := fun w hw => by
    have hm := ho13.2.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho13.2.2.2.1 w h1
    · rw [ho13.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC24 u; have _o2 := ho13.2.2.2.2.1.count_eq (a := u); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) h2)]
      exact hs3_p24_0 w h2
  have hfr4_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r3_131 ++ r5_8 ++ keptWires k12).count w) →
      ∀ q ∈ sub, s4.basis q = s3.basis q := fun sub hle q hq =>
    ho13.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC24 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hq)
  -- rev12s: alloc2; CX b130 b131; CX b131 b132
  have ha26p := alloc2_perm p25 (by omega); rw [he_p26] at ha26p; dsimp only at ha26p
  have hpl_p26 : p26.length = a12 := by omega
  have hs4_b131 : s4.basis b131 = false := hs4_p25_0 b131 (ha26p.2.2.subset (by simp))
  have hs4_b132 : s4.basis b132 = false := hs4_p25_0 b132 (ha26p.2.2.subset (by simp))
  have hs4_p26_0 : AllZero p26 s4.basis := fun w hw => hs4_p25_0 w (ha26p.2.2.subset (by simp [hw]))
  have hC26 : ∀ w, r1_1.count w + r5_8.count w + [b131, b132].count w + p26.count w =
      r1.count w + r5_5.count w + (keptWires k13).count w + (keptWires k14).count w + (keptWires k15).count w + (keptWires k16).count w + p13.count w := fun w => by
    have _o1 := hC25 w; have _o2 := ha26p.2.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  clear hC25
  have hcx1 := r34_run_CX b130 b131 s4 []
  have hcx2 := r34_run_CX b131 b132 (run [.CX b130 b131] [] s4) mcx
  have hrun_cx : run [.CX b130 b131, .CX b131 b132] mcx s4 =
      run [.CX b131 b132] mcx (run [.CX b130 b131] [] s4) := by
    show run ([.CX b130 b131] ++ [.CX b131 b132]) mcx s4 = _
    rw [run_append]; simp [measurementCount]
  rw [hrun_cx]
  generalize hs4ae : run [.CX b130 b131] [] s4 = s4a at *
  generalize hs5e : run [.CX b131 b132] mcx s4a = s5 at *
  have hnd26 : (r3_131 ++ [b131, b132] ++ r1_1 ++ r5_8 ++ keptWires k12 ++ p26).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC26 w; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega
  have hne_131_132 : b131 ≠ b132 := by
    have := nodup_of_count_le_local (l₁ := [b131, b132]) hnd26 fun u => by simp only [List.count_append]; clear * -; omega
    exact (List.nodup_cons.mp this).1 ∘ fun h => by rw [h]; simp
  have hne_130_131 : b130 ≠ b131 := fun he =>
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := r3_131) (sub2 := [b131, b132]) hnd26
      (fun u => by simp only [List.count_append]; clear * -; omega)
      (headD_drop_mem r3_131 130 (by omega)) (by change b130 ∈ _; rw [he]; simp)
  have hne_130_132 : b130 ≠ b132 := fun he =>
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := r3_131) (sub2 := [b131, b132]) hnd26
      (fun u => by simp only [List.count_append]; clear * -; omega)
      (headD_drop_mem r3_131 130 (by omega)) (by change b130 ∈ _; rw [he]; simp)
  have hs4_b130 : s4.basis b130 = decide (0 < iv_c4 y1 y2 y3) := by
    have hb_mem : b130 ∈ r3_131 := headD_drop_mem r3_131 130 (by omega)
    rw [hfr4_not r3_131 (fun u => by simp only [List.count_append]; clear * -; omega) b130 hb_mem,
        hfr31 r3_131 (fun u => by simp only [List.count_append]; clear * -; omega) b130 hb_mem, hb130]
  have hs5_b131 : s5.basis b131 = decide (0 < iv_c4 y1 y2 y3) := by
    rw [hcx2.2.2 b131 hne_131_132, hcx1.2.1, hs4_b131, hs4_b130]; simp
  have hs5_b132 : s5.basis b132 = decide (0 < iv_c4 y1 y2 y3) := by
    rw [hcx2.2.1, hcx1.2.2 b132 hne_131_132.symm, hs4_b132, hcx1.2.1, hs4_b131, hs4_b130]; simp
  have hfr5_not : ∀ q, q ≠ b131 → q ≠ b132 → s5.basis q = s4.basis q := fun q h1 h2 =>
    (hcx2.2.2 q h2).trans (hcx1.2.2 q h1)
  have hne_pair : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r3_131 ++ r1_1 ++ r5_8 ++ keptWires k12 ++ p26).count w) →
      ∀ q ∈ sub, q ≠ b131 ∧ q ≠ b132 := fun sub hle q hq =>
    ⟨fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub2 := [b131, b132]) hnd26 (fun u => by have _o1 := hle u; simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hq (by rw [he]; simp),
     fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub2 := [b131, b132]) hnd26 (fun u => by have _o1 := hle u; simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hq (by rw [he]; simp)⟩
  have hs5_r3_132 : regValue r3_132 s5.basis = ivR34_nc4_132 y1 y2 y3 := by
    show regValue (r3_131 ++ [b131]) s5.basis = _
    rw [regValue_append_eq, hr3_131, regValue_cons_eq, regValue_nil_eq, Nat.mul_zero, Nat.add_zero, hs5_b131,
        regValue_congr r3_131 _ _ (fun q hq =>
          (hfr5_not q (hne_pair r3_131 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).1
            (hne_pair r3_131 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).2).trans
          ((hfr4_not r3_131 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
           (hfr31 r3_131 (fun u => by simp only [List.count_append]; clear * -; omega) q hq))), hv3_131]
    have hc4_lt := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).l12
    unfold ivR34_nc4_131 ivR34_nc4_132
    by_cases h0 : iv_c4 y1 y2 y3 = 0
    · rw [h0]; simp
    · have : decide (0 < iv_c4 y1 y2 y3) = true := decide_eq_true (by omega)
      rw [this]; simp only [Bool.toNat_true, Nat.mul_one]; omega
  -- rev12a: exactMul3KBC r3_132 k12 p26
  have hl_r3_132 : r3_132.length = 132 := by simp [r3_132, hr3_131]
  have hs5_p26_0 : AllZero p26 s5.basis := fun w hw =>
    (hfr5_not w (hne_pair p26 (fun u => by simp only [List.count_append]; clear * -; omega) w hw).1
      (hne_pair p26 (fun u => by simp only [List.count_append]; clear * -; omega) w hw).2).trans (hs4_p26_0 w hw)
  have hs5_k12 : Div2kp1Kept 1 (regValue r3_132 s5.basis) k12 s5.basis := by
    rw [hs5_r3_132]
    exact hk12.congr (fun q hq =>
      ((hfr5_not q (hne_pair _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).1
        (hne_pair _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).2).trans
       ((hfr4_not _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
        (hfr31 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq))).symm)
  have ho12 := exactMul3KBC_spec r3_132 k12 p26
    (nodup_of_count_le_local hnd26 fun w => by simp only [r3_132, List.count_append, List.count_cons, List.count_nil]; clear * -; omega)
    (by omega) a12 (by rw [hl_r3_132]; exact hl12) (by omega) s5 m12 hs5_p26_0 hs5_k12
  rw [he_p27] at ho12; dsimp only at ho12
  generalize hs6e : run q12a m12 s5 = s6 at *
  have hC27 : ∀ w, r3_132.count w + [b132].count w + r1_1.count w + r5_8.count w + p27.count w =
      r3_131.count w + r1.count w + r5_5.count w + (keptWires k12).count w +
      (keptWires k13).count w + (keptWires k14).count w + (keptWires k15).count w +
      (keptWires k16).count w + p13.count w := fun w => by
    have _o1 := hC26 w; have _o2 := ho12.2.2.2.1.count_eq (a := w)
    ; simp only [r3_132, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hs6_r3_132 : regValue r3_132 s6.basis = ivR34_n3c4 y1 y2 y3 % 2 ^ 132 := by
    rw [ho12.2.1, hl_r3_132, hs5_r3_132, (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.2.2.2.2.1.1]
    unfold ivR34_nc4_132; have := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).l12; omega
  have hs6_p27_0 : AllZero p27 s6.basis := fun w hw => by
    have hm := ho12.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho12.2.2.1 w h1
    · rw [ho12.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd26 (fun u => by
        simp only [r3_132, List.count_append, List.count_cons, List.count_nil]; clear * -; omega) h2)]
      exact hs5_p26_0 w h2
  have hfr6_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([b132] ++ r1_1 ++ r5_8).count w) →
      ∀ q ∈ sub, s6.basis q = s5.basis q := fun sub hle q hq =>
    ho12.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd26 (fun u => by
      have _o1 := hle u; simp only [r3_132, List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) hq)
  have hfr_all : ∀ q, q ∉ r3_131 ++ r1 ++ r5_5 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14 ++ keptWires k15 ++ keptWires k16 ++ p13 →
      s6.basis q = s0.basis q := fun q hq => by
    have hq' : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r3_131 ++ r1 ++ r5_5 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14 ++ keptWires k15 ++ keptWires k16 ++ p13).count w) → q ∉ sub :=
      fun sub hle hm => hq (count_mem_of_le hle hm)
    rw [ho12.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC26 u; simp only [r3_132, List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega)),
        hfr5_not q (fun he => hq' [b131, b132] (fun u => by
          have _o1 := hC26 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) (by rw [he]; simp))
          (fun he => hq' [b131, b132] (fun u => by
          have _o1 := hC26 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) (by rw [he]; simp)),
        ho13.2.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC24 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega)),
        ho14.2.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC21 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega)),
        ho15.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC18 u; have _o2 := W4_Toom4_Sem.count_drop_le r5_8 6 u; simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega)),
        ho16.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC14 u; simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega))]
  exact ⟨s6, rfl, by rw [ho12.1, hcx2.1, hcx1.1, ho13.1, ho14.1, ho15.1, ho16.1],
    hs6_r3_132,
    by rw [hfr6_not [b132] (fun u => by simp only [List.count_append]; clear * -; omega) b132 (by simp), hs5_b132],
    (regValue_congr r1_1 _ _ (fun q hq =>
      (hfr6_not r1_1 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
      (hfr5_not q (hne_pair r1_1 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).1
        (hne_pair r1_1 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).2))).trans ho13.2.1,
    (regValue_congr r5_8 _ _ (fun q hq =>
      (hfr6_not r5_8 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
      ((hfr5_not q (hne_pair r5_8 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).1
        (hne_pair r5_8 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).2).trans
       (hfr4_not r5_8 (fun u => by simp only [List.count_append]; clear * -; omega) q hq)))).trans ho14.2.1,
    hs6_p27_0, hl_r3_132, hl_r1_1, hl_r5_8, hC27, hfr_all⟩


end InterpR34Sem

end ECDSAAdd.Entrant.OptSquareR34

end Consolidated_OptSquareR34Part5

-- ===== Consolidated OptSquareR34Part6 =====
section Consolidated_OptSquareR34Part6

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OptSquareR34

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic ECDSAAdd.Entrant
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7 W4_Toom4_Sem7a

section InterpR34Sem

attribute [local irreducible]
  alloc alloc1 alloc2 alloc3 release release1
  grow shrinkTop rshiftRelease lshiftAlloc
  addKBC addKBCRev subKBC subKBCRev rsubKBC rsubKBCRev
  exactDiv3KBC exactMul3KBC exactDiv9KBC exactMul9KBC exactDiv15KBC exactMul15KBC
  ECDSAAdd.run

/-- Reverse Block 2 (Ops 11s, 11..07 rev) of `toom4InterpRevR34`. -/
theorem revR34_B2
    (y3_0 : Wire) (r0Hi r6Hi r3_132 : List Wire) (b132 : Wire) (r1_1 r4_2 r5_8 : List Wire)
    (k07 k08 k09 k10 k11 : List BankEntry) (p27 : Pool)
    (b133 z6 : Wire) (r3_135 r3_134b r3_136 : List Wire)
    (p28 p29 p30 p31 p32 p33 p36 p37 p38 p39 p40 : Pool)
    (q11 q10 q09 q08 q07 : Program)
    (hnd : ([y3_0] ++ r0Hi ++ r6Hi ++ r3_132 ++ [b132] ++ r1_1 ++ r4_2 ++ r5_8 ++
      keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11 ++ p27).Nodup)
    (hr0 : r0Hi.length = 125) (hr6 : r6Hi.length = 126)
    (hr3_132 : r3_132.length = 132) (hr1_1 : r1_1.length = 131) (hr4_2 : r4_2.length = 134) (hr5_8 : r5_8.length = 136)
    (a06 a07 a08 a09 a10 a11 : Nat)
    (hl07 : KbcLayout 0 134 a07 k07) (hl08 : KbcLayout 0 130 a08 k08)
    (hl09 : KbcLayout 0 133 a09 k09) (hl10 : KbcLayout 0 134 a10 k10) (hl11 : KbcLayout 0 135 a11 k11)
    (hp27_l : p27.length = a11 + 2) (hp31_l : p31.length = a10)
    (hp32_l : p32.length = a09 + 2) (hp36_l : p36.length = a08 + 1)
    (hp39_l : p39.length = a07) (hp40_l : p40.length = a06 + 1)
    (he_p28 : alloc1 p27 = (b133, p28))
    (he_p29 : lshiftAlloc (r3_132 ++ [b132, b133]) 1 p28 = (r3_135, p29))
    (he_p30 : addKBCRev r4_2 r3_135 k11 none none p29 = (q11, p30))
    (he_p31 : rshiftRelease r3_135 1 p30 = (r3_134b, p31))
    (he_p32 : subKBCRev r3_134b (r5_8.drop 2) k10 none none p31 = (q10, p32))
    (he_p33 : lshiftAlloc r3_134b 2 p32 = (r3_136, p33))
    (he_p36 : addKBCRev r0Hi (r3_136.drop 3) k09 none none p33 = (q09, p36))
    (he_p37 : alloc1 p36 = (z6, p37))
    (he_p38 : addKBCRev (y3_0 :: z6 :: r6Hi) (r3_136.drop 6) k08 none none p37 = (q08, p38))
    (he_p39 : release1 z6 p38 = p39)
    (he_p40 : addKBCRev r1_1 (r3_136.drop 2) k07 none none p39 = (q07, p40))
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hv0 : regValue r0Hi s0.basis = (y0r * y0r + y0r) / 2)
    (hv6 : regValue r6Hi s0.basis = (y3 * y3) / 4)
    (hv3_132 : regValue r3_132 s0.basis = ivR34_n3c4 y1 y2 y3 % 2 ^ 132)
    (hb132 : s0.basis b132 = decide (0 < iv_c4 y1 y2 y3))
    (hv1_1 : regValue r1_1 s0.basis = W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3)
    (hv4_2 : regValue r4_2 s0.basis = iv_S2 y0r y1 y2 y3)
    (hv5_8 : regValue r5_8 s0.basis = W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3)
    (hk07 : AddKbcKept (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) (2 * ivR34_nr3 y0r y1 y2 y3) false k07 s0.basis)
    (hk08 : AddKbcKept (iv_c6 y3) (ivR34_nb7 y0r y1 y2 y3 / 2 ^ 4) false k08 s0.basis)
    (hk09 : AddKbcKept ((y0r * y0r + y0r) / 2) (ivR34_nb8 y0r y1 y2 y3 / 2) false k09 s0.basis)
    (hk10 : SubKbcKept (ivR34_nb9 y0r y1 y2 y3) (W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 / 2 ^ 2) false k10 s0.basis)
    (hk11 : AddKbcKept (iv_S2 y0r y1 y2 y3) ((2 * ivR34_nb9 y0r y1 y2 y3) % 2 ^ 135) false k11 s0.basis)
    (hz_p27 : AllZero p27 s0.basis) :
    ∃ out : State,
      run ([.CX b132 b133] ++ q11 ++ q10 ++ q09 ++ q08 ++ q07) m s0 = out ∧
      out.phase = s0.phase ∧
      NegR3Val y0r y1 y2 y3 r3_136 out.basis ∧
      regValue r5_8 out.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 ∧
      AllZero p40 out.basis ∧
      r3_136.length = 136 ∧
      (∀ w, r3_136.count w + r5_8.count w + p40.count w =
        r3_132.count w + [b132].count w + r5_8.count w + (keptWires k07).count w +
        (keptWires k08).count w + (keptWires k09).count w + (keptWires k10).count w +
        (keptWires k11).count w + p27.count w) ∧
      ∀ q, q ∉ r3_132 ++ [b132] ++ r5_8 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11 ++ p27 →
        out.basis q = s0.basis q := by
  obtain ⟨mx5, m07, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨mx4, m08, hr⟩ := run_append2 _ _ mx5 s0; rw [hr]; clear hr
  obtain ⟨mx3, m09, hr⟩ := run_append2 _ _ mx4 s0; rw [hr]; clear hr
  obtain ⟨mx2, m10, hr⟩ := run_append2 _ _ mx3 s0; rw [hr]; clear hr
  obtain ⟨mcx, m11, hr⟩ := run_append2 _ _ mx2 s0; rw [hr]; clear hr
  -- rev11s + rev11
  have ha28p := alloc1_perm p27 (by omega); rw [he_p28] at ha28p; dsimp only at ha28p
  have hs0_b133 : s0.basis b133 = false := hz_p27 b133 (ha28p.2.subset (by simp))
  have hs0_p28_0 : AllZero p28 s0.basis := fun w hw => hz_p27 w (ha28p.2.subset (by simp [hw]))
  have hcx := r34_run_CX b132 b133 s0 mcx
  generalize hs1e : run [.CX b132 b133] mcx s0 = s1 at *
  have hne_132_133 : b132 ≠ b133 := fun he =>
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := [b132]) (sub2 := [b133]) hnd (fun u => by
      have _o1 := ha28p.2.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) (q := b132) (by simp) (by rw [he]; simp)
  have hs1_b133 : s1.basis b133 = decide (0 < iv_c4 y1 y2 y3) := by rw [hcx.2.1, hs0_b133, hb132]; simp
  have hs1_r3_134 : regValue (r3_132 ++ [b132, b133]) s1.basis = ivR34_n3c4 y1 y2 y3 := by
    rw [regValue_append_eq, hr3_132, regValue_cons_eq, regValue_cons_eq, regValue_nil_eq, Nat.mul_zero, Nat.add_zero,
        hs1_b133, hcx.2.2 b132 hne_132_133, hb132,
        regValue_congr r3_132 _ _ (fun q hq => hcx.2.2 q (fun he => by
          exact W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := r3_132) (sub2 := [b133]) hnd (fun u => by
            have _o1 := ha28p.2.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) hq (by rw [he]; simp))),
        hv3_132]
    have h3c4_lt : 3 * iv_c4 y1 y2 y3 < 2 ^ 132 := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).l11
    unfold ivR34_n3c4
    by_cases h0 : iv_c4 y1 y2 y3 = 0
    · rw [h0]; simp
    · have : decide (0 < iv_c4 y1 y2 y3) = true := decide_eq_true (by omega)
      rw [this]; simp only [Bool.toNat_true, Nat.mul_one]
      have hmod : (2 ^ 134 - 3 * iv_c4 y1 y2 y3) % 2 ^ 134 = 2 ^ 134 - 3 * iv_c4 y1 y2 y3 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hq : (2 ^ 134 - 3 * iv_c4 y1 y2 y3) / 2 ^ 132 = 3 := by omega
      have hdm := Nat.div_add_mod (2 ^ 134 - 3 * iv_c4 y1 y2 y3) (2 ^ 132)
      omega
  have hs1_p28_0 : AllZero p28 s1.basis := fun w hw =>
    (hcx.2.2 w (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := p28) (sub2 := [b133])
      (nodup_of_count_le_local (l₁ := p28 ++ [b133]) hnd fun u => by
        have _o1 := ha28p.2.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega)
      (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) hw (by rw [he]; simp))).trans (hs0_p28_0 w hw)
  have hP29 := lshiftAlloc_perm (r3_132 ++ [b132, b133]) 1 p28 (by omega); rw [he_p29] at hP29; dsimp only at hP29
  have hl_r3_135 : r3_135.length = 135 := by simp at hP29; omega
  have hpl_p29 : p29.length = a11 := by omega
  obtain ⟨hv_r3_135, hs1_p29_0⟩ := lshiftAlloc_val_allZero he_p29 (by omega) hs1_p28_0
  have hC29 : ∀ w, r3_135.count w + p29.count w = r3_132.count w + [b132].count w + p27.count w := fun w => by
    have _o1 := ha28p.2.count_eq (a := w); have _o2 := hP29.2.2.count_eq (a := w)
    ; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hfr1_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r1_1 ++ r4_2 ++ r5_8 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11).count w) →
      ∀ q ∈ sub, s1.basis q = s0.basis q := fun sub hle q hq =>
    hcx.2.2 q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := sub) (sub2 := [b133]) hnd (fun u => by
      have _o1 := hle u; have _o2 := ha28p.2.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hq (by rw [he]; simp))
  have hs1_r4_2 : regValue r4_2 s1.basis = iv_S2 y0r y1 y2 y3 :=
    (regValue_congr r4_2 _ _ (hfr1_not r4_2 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega))).trans hv4_2
  have hnd11 : (r4_2 ++ r3_135 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k11 ++ p29).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC29 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega
  have ho11 := addKBCRev_spec r4_2 r3_135 k11 none none p29 hnd11 (by omega) (by omega)
    a11 (by rw [hl_r3_135]; exact hl11) (by omega) (iv_S2 y0r y1 y2 y3) ((2 * ivR34_nb9 y0r y1 y2 y3) % 2 ^ 135) false
    (by rw [hl_r3_135]; exact Nat.mod_lt _ (by decide)) s1 m11 hs1_p29_0 hs1_r4_2
    (by rw [hl_r3_135, hv_r3_135, hs1_r3_134, Bool.toNat_false, Nat.add_zero, Nat.add_comm]
        rw [Nat.pow_one, (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.2.2.2.1.1]; exact (Nat.mod_eq_of_lt (by unfold ivR34_n3c4; omega)).symm)
    rfl (hk11.congr (hfr1_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega)))
  rw [he_p30] at ho11; dsimp only at ho11
  generalize hs2e : run q11 m11 s1 = s2 at *
  have hC30 : ∀ w, r3_135.count w + p30.count w = r3_132.count w + [b132].count w + (keptWires k11).count w + p27.count w := fun w => by
    have _o1 := hC29 w; have _o2 := ho11.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hs2_p30_0 : AllZero p30 s2.basis := fun w hw => by
    have hm := ho11.2.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho11.2.2.2.1 w h1
    · rw [ho11.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC30 u; have _o2 := ho11.2.2.2.2.1.count_eq (a := u); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) h2)]
      exact hs1_p29_0 w h2
  have hP31 := rshiftRelease_perm r3_135 1 p30 (by omega); rw [he_p31] at hP31; dsimp only at hP31
  have hl_r3_134b : r3_134b.length = 134 := by omega
  have hnb9_lt := (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.2.1.2
  have hs2_r3_135 : regValue r3_135 s2.basis = 2 ^ 1 * ivR34_nb9 y0r y1 y2 y3 := by
    rw [ho11.2.1, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hv_r3_134b, hs2_p31_0⟩ := rshiftRelease_val_allZero he_p31
    (by rw [hs2_r3_135]; exact (W4_Toom4_L2.l2_rsh 1 _).1) hs2_p30_0
  have hs2_r3_134b : regValue r3_134b s2.basis = ivR34_nb9 y0r y1 y2 y3 := by
    rw [hv_r3_134b, hs2_r3_135]; exact (W4_Toom4_L2.l2_rsh 1 _).2
  have hC31 : ∀ w, r3_134b.count w + p31.count w = r3_132.count w + [b132].count w + (keptWires k11).count w + p27.count w := fun w => by
    have _o1 := hC30 w; have _o2 := hP31.2.2.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hfr2_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r1_1 ++ r5_8 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10).count w) →
      ∀ q ∈ sub, s2.basis q = s0.basis q := fun sub hle q hq =>
    (ho11.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC30 u; have _o3 := ho11.2.2.2.2.1.count_eq (a := u); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hq)).trans
    (hfr1_not sub (fun u => by have _o1 := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) q hq)
  -- rev10: subKBCRev r3_134b (r5_8.drop 2) k10
  have hs2_r5_8 : regValue r5_8 s2.basis = W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3 :=
    (regValue_congr r5_8 _ _ (hfr2_not r5_8 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega))).trans hv5_8
  have hnd10 : (r3_134b ++ r5_8.drop 2 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k10 ++ p31).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC31 w; have _o2 := W4_Toom4_Sem.count_drop_le r5_8 2 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have ho10 := subKBCRev_spec r3_134b (r5_8.drop 2) k10 none none p31 hnd10 (by simp; omega) (by simp; omega)
    a10 (by simp [hr5_8]; exact hl10) (by omega) (ivR34_nb9 y0r y1 y2 y3) (W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 / 2 ^ 2) false
    (by have hlt : W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 < 2 ^ 136 := by
          have := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).f05; unfold W4_Toom4_L2.ivL2_r5s; omega
        simp [hr5_8]; omega)
    s2 m10 hs2_p31_0 hs2_r3_134b
    (by rw [regValue_drop_eq, hs2_r5_8, show (r5_8.drop 2).length = 134 by simp [hr5_8], Bool.toNat_false, Nat.add_zero]
        have h := (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.2.2.1; omega)
    rfl (hk10.congr (hfr2_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega)))
  rw [he_p32] at ho10; dsimp only at ho10
  generalize hs3e : run q10 m10 s2 = s3 at *
  have hC32 : ∀ w, r3_134b.count w + p32.count w =
      r3_132.count w + [b132].count w + (keptWires k10).count w + (keptWires k11).count w + p27.count w := fun w => by
    have _o1 := hC31 w; have _o2 := ho10.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hs3_r5_8 : regValue r5_8 s3.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 := by
    rw [regValue_drop_take_split r5_8 2 s3.basis,
        regValue_congr (r5_8.take 2) _ _ (fun q hq => ho10.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have _o1 := hC32 u; have _o2 := count_take_drop_eq r5_8 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hq)),
        ho10.2.1]
    have hlo : regValue (r5_8.take 2) s2.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 % 2 ^ 2 := by
      have hsp := regValue_drop_take_split r5_8 2 s2.basis
      have hlt : regValue (r5_8.take 2) s2.basis < 2 ^ 2 := by
        have := regValue_lt (r5_8.take 2) s2.basis; rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
      rw [hs2_r5_8] at hsp; have := (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.2.2.1; omega
    rw [hlo]; omega
  have hs3_p32_0 : AllZero p32 s3.basis := fun w hw => by
    have hm := ho10.2.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho10.2.2.2.1 w h1
    · rw [ho10.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC32 u; have _o2 := ho10.2.2.2.2.1.count_eq (a := u); have _o3 := W4_Toom4_Sem.count_drop_le r5_8 2 u
        ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) h2)]
      exact hs2_p31_0 w h2
  have hfr3_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r3_134b ++ r1_1 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09).count w) →
      ∀ q ∈ sub, s3.basis q = s2.basis q := fun sub hle q hq =>
    ho10.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC32 u; have _o3 := ho10.2.2.2.2.1.count_eq (a := u); have _o4 := W4_Toom4_Sem.count_drop_le r5_8 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 ⊢; clear * - _o1 _o2 _o3 _o4; omega) hq)
  -- rev09: lshiftAlloc 2; addKBCRev r0Hi (r3_136.drop 3) k09
  have hP33 := lshiftAlloc_perm r3_134b 2 p32 (by omega); rw [he_p33] at hP33; dsimp only at hP33
  have hl_r3_136 : r3_136.length = 136 := by omega
  have hpl_p33 : p33.length = a09 := by omega
  obtain ⟨hv_r3_136, hs3_p33_0⟩ := lshiftAlloc_val_allZero he_p33 (by omega) hs3_p32_0
  have hC33 : ∀ w, r3_136.count w + p33.count w =
      r3_132.count w + [b132].count w + (keptWires k10).count w + (keptWires k11).count w + p27.count w := fun w => by
    have _o1 := hC32 w; have _o2 := hP33.2.2.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hs3_r3_136 : regValue r3_136 s3.basis = 2 ^ 2 * ivR34_nb9 y0r y1 y2 y3 := by
    rw [hv_r3_136, regValue_congr r3_134b _ _ (hfr3_not r3_134b (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega)), hs2_r3_134b]
  have hs3_r3_low : ∀ j, j < 2 → s3.basis ((r3_136.drop j).headD 0) = false := fun j hj => by
    have hsp := regValue_drop_take_split r3_136 2 s3.basis
    rw [hs3_r3_136] at hsp
    have hlt : regValue (r3_136.take 2) s3.basis < 4 := by
      have := regValue_lt (r3_136.take 2) s3.basis; rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
    have hz2 : regValue (r3_136.take 2) s3.basis = 0 := by omega
    rcases r3_136 with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> (simp only [List.length_cons, List.length_nil] at hl_r3_136; try omega)
    simp only [List.take_succ_cons, List.take_zero, regValue_cons_eq, regValue_nil_eq] at hz2
    simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons] at *
    have ha : s3.basis a = false := by cases h : s3.basis a <;> simp [h] at hz2 ⊢
    have hb : s3.basis b = false := by cases h : s3.basis b <;> simp [h] at hz2 ⊢
    interval_cases j <;> first | exact ha | exact hb
  have hs3_r3d2 : regValue (r3_136.drop 2) s3.basis = ivR34_nb9 y0r y1 y2 y3 := by
    rw [regValue_drop_eq, hs3_r3_136]; exact (W4_Toom4_L2.l2_rsh 2 _).2
  have hd21 : (r3_136.drop 2).drop 1 = r3_136.drop 3 := by rw [List.drop_drop]
  have hs3_r3d3 : regValue (r3_136.drop 3) s3.basis = ((ivR34_nb8 y0r y1 y2 y3 / 2) + (y0r * y0r + y0r) / 2) % 2 ^ 133 := by
    rw [← hd21, regValue_drop_eq, hs3_r3d2]
    have h := (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.2.1.1; omega
  have hfr30 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r1_1 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09).count w) →
      ∀ q ∈ sub, s3.basis q = s0.basis q := fun sub hle q hq =>
    (hfr3_not sub (fun u => by have _o1 := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) q hq).trans
    (hfr2_not sub (fun u => by have _o1 := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) q hq)
  have hnd09 : (r0Hi ++ r3_136.drop 3 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k09 ++ p33).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC33 w; have _o2 := W4_Toom4_Sem.count_drop_le r3_136 3 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have ho09 := addKBCRev_spec r0Hi (r3_136.drop 3) k09 none none p33 hnd09 (by simp; omega) (by simp; omega)
    a09 (by simp [hl_r3_136]; exact hl09) (by omega) ((y0r * y0r + y0r) / 2) (ivR34_nb8 y0r y1 y2 y3 / 2) false
    (by unfold ivR34_nb8; simp [hl_r3_136]; omega) s3 m09 hs3_p33_0
    ((regValue_congr r0Hi _ _ (hfr30 r0Hi (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega))).trans hv0)
    (by simpa [show (r3_136.drop 3).length = 133 by simp [hl_r3_136]] using hs3_r3d3)
    rfl (hk09.congr (hfr30 _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega)))
  rw [he_p36] at ho09; dsimp only at ho09
  generalize hs4e : run q09 m09 s3 = s4 at *
  have hC36 : ∀ w, r3_136.count w + p36.count w =
      r3_132.count w + [b132].count w + (keptWires k09).count w + (keptWires k10).count w + (keptWires k11).count w + p27.count w := fun w => by
    have _o1 := hC33 w; have _o2 := ho09.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hs4_r3d2 : regValue (r3_136.drop 2) s4.basis = ivR34_nb8 y0r y1 y2 y3 := by
    rw [regValue_drop_take_split (r3_136.drop 2) 1 s4.basis,
        regValue_congr ((r3_136.drop 2).take 1) _ _ (fun q hq => ho09.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC36 u; have := ho09.2.2.2.2.1.count_eq (a := u); have := count_take_drop_eq (r3_136.drop 2) 1 u; rw [hd21] at this
          have := W4_Toom4_Sem.count_drop_le r3_136 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)),
        hd21, ho09.2.1, Nat.pow_one]
    have hlo : regValue ((r3_136.drop 2).take 1) s3.basis = ivR34_nb8 y0r y1 y2 y3 % 2 := by
      have hsp := regValue_drop_take_split (r3_136.drop 2) 1 s3.basis
      have hlt : regValue ((r3_136.drop 2).take 1) s3.basis < 2 := by
        have := regValue_lt ((r3_136.drop 2).take 1) s3.basis; rw [List.length_take, Nat.min_eq_left (by simp [hl_r3_136])] at this; exact this
      rw [hs3_r3d2] at hsp; have := (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.2.1.1; omega
    rw [hlo]; omega
  have hs4_p36_0 : AllZero p36 s4.basis := fun w hw => by
    have hm := ho09.2.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho09.2.2.2.1 w h1
    · rw [ho09.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC36 u; have _o2 := ho09.2.2.2.2.1.count_eq (a := u); have _o3 := W4_Toom4_Sem.count_drop_le r3_136 3 u
        ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) h2)]
      exact hs3_p33_0 w h2
  have hfr4_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r1_1 ++ r5_8 ++ keptWires k07 ++ keptWires k08).count w) →
      ∀ q ∈ sub, s4.basis q = s3.basis q := fun sub hle q hq =>
    ho09.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC36 u; have _o3 := ho09.2.2.2.2.1.count_eq (a := u); have _o4 := W4_Toom4_Sem.count_drop_le r3_136 3 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 ⊢; clear * - _o1 _o2 _o3 _o4; omega) hq)
  -- rev08: alloc1; addKBCRev (y3_0 :: z6 :: r6Hi) (r3_136.drop 6) k08; release1
  have ha37p := alloc1_perm p36 (by omega); rw [he_p37] at ha37p; dsimp only at ha37p
  have hpl_p37 : p37.length = a08 := by omega
  have hs4_z6 : s4.basis z6 = false := hs4_p36_0 z6 (ha37p.2.subset (by simp))
  have hs4_p37_0 : AllZero p37 s4.basis := fun w hw => hs4_p36_0 w (ha37p.2.subset (by simp [hw]))
  have hC37 : ∀ w, r3_136.count w + [z6].count w + p37.count w =
      r3_132.count w + [b132].count w + (keptWires k09).count w + (keptWires k10).count w + (keptWires k11).count w + p27.count w := fun w => by
    have _o1 := hC36 w; have _o2 := ha37p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hs4_c6 : regValue (y3_0 :: z6 :: r6Hi) s4.basis = iv_c6 y3 := by
    rw [regValue_cons_eq, regValue_cons_eq,
        hfr4_not [y3_0] (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) y3_0 (by simp),
        hfr30 [y3_0] (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) y3_0 (by simp), hy3_0,
        hs4_z6, Bool.toNat_false, Nat.zero_add,
        regValue_congr r6Hi _ _ (fun q hq =>
          (hfr4_not r6Hi (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) q hq).trans
          (hfr30 r6Hi (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) q hq)), hv6]
    exact c6_val_eq y3
  have hd24 : (r3_136.drop 2).drop 4 = r3_136.drop 6 := by rw [List.drop_drop]
  have hnd08 : (y3_0 :: z6 :: r6Hi ++ r3_136.drop 6 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k08 ++ p37).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC37 w; have _o2 := W4_Toom4_Sem.count_drop_le r3_136 6 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have ho08 := addKBCRev_spec (y3_0 :: z6 :: r6Hi) (r3_136.drop 6) k08 none none p37 hnd08 (by simp; omega) (by simp; omega)
    a08 (by simp [hl_r3_136]; exact hl08) (by omega) (iv_c6 y3) (ivR34_nb7 y0r y1 y2 y3 / 2 ^ 4) false
    (by unfold ivR34_nb7; simp [hl_r3_136]; omega) s4 m08 hs4_p37_0 hs4_c6
    (by rw [← hd24, regValue_drop_eq, hs4_r3d2, show ((r3_136.drop 2).drop 4).length = 130 by simp [hl_r3_136], Bool.toNat_false, Nat.add_zero]
        have h := (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1; omega)
    rfl (hk08.congr (fun q hq => (hfr4_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) q hq).trans
      (hfr30 _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) q hq)))
  rw [he_p38] at ho08; dsimp only at ho08
  generalize hs5e : run q08 m08 s4 = s5 at *
  have hrel39 := release1_perm z6 p38; rw [he_p39] at hrel39
  have hC39 : ∀ w, r3_136.count w + p39.count w =
      r3_132.count w + [b132].count w + (keptWires k08).count w + (keptWires k09).count w + (keptWires k10).count w + (keptWires k11).count w + p27.count w := fun w => by
    have _o1 := hC37 w; have _o2 := ho08.2.2.2.2.1.count_eq (a := w); have _o3 := hrel39.2.count_eq (a := w)
    ; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega
  have hs5_r3d2 : regValue (r3_136.drop 2) s5.basis = ivR34_nb7 y0r y1 y2 y3 := by
    rw [regValue_drop_take_split (r3_136.drop 2) 4 s5.basis,
        regValue_congr ((r3_136.drop 2).take 4) _ _ (fun q hq => ho08.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC39 u; have := hrel39.2.count_eq (a := u); have := ho08.2.2.2.2.1.count_eq (a := u); have := count_take_drop_eq (r3_136.drop 2) 4 u; rw [hd24] at this
          have := W4_Toom4_Sem.count_drop_le r3_136 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)),
        hd24, ho08.2.1]
    have hlo : regValue ((r3_136.drop 2).take 4) s4.basis = ivR34_nb7 y0r y1 y2 y3 % 2 ^ 4 := by
      have hsp := regValue_drop_take_split (r3_136.drop 2) 4 s4.basis
      have hlt : regValue ((r3_136.drop 2).take 4) s4.basis < 2 ^ 4 := by
        have := regValue_lt ((r3_136.drop 2).take 4) s4.basis; rw [List.length_take, Nat.min_eq_left (by simp [hl_r3_136])] at this; exact this
      rw [hs4_r3d2] at hsp; have := (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1; omega
    rw [hlo]; omega
  have hs5_p39_0 : AllZero p39 s5.basis :=
    allZero_release1_r34 he_p39
      ((ho08.2.2.2.2.2 z6 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := [z6]) hnd (fun u => by
        have _o1 := hC39 u; have _o2 := hrel39.2.count_eq (a := u); have _o3 := ho08.2.2.2.2.1.count_eq (a := u)
        have _o4 := W4_Toom4_Sem.count_drop_le r3_136 6 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 ⊢; clear * - _o1 _o2 _o3 _o4; omega) (q := z6) (by simp))).trans hs4_z6)
      (fun w hw => by
        have hm := ho08.2.2.2.2.1.subset hw
        simp only [List.mem_append] at hm
        rcases hm with h1 | h2
        · exact ho08.2.2.2.1 w h1
        · rw [ho08.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
            have _o1 := hC39 u; have _o2 := hrel39.2.count_eq (a := u); have _o3 := ho08.2.2.2.2.1.count_eq (a := u)
            have _o4 := W4_Toom4_Sem.count_drop_le r3_136 6 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 ⊢; clear * - _o1 _o2 _o3 _o4; omega) h2)]
          exact hs4_p37_0 w h2)
  have hfr5_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r1_1 ++ keptWires k07).count w) →
      ∀ q ∈ sub, s5.basis q = s0.basis q := fun sub hle q hq =>
    (ho08.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC39 u; have _o3 := hrel39.2.count_eq (a := u); have _o4 := ho08.2.2.2.2.1.count_eq (a := u); have _o5 := W4_Toom4_Sem.count_drop_le r3_136 6 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 ⊢; clear * - _o1 _o2 _o3 _o4 _o5; omega) hq)).trans
    ((hfr4_not sub (fun u => by have _o1 := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) q hq).trans
     (hfr30 sub (fun u => by have _o1 := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) q hq))
  -- rev07: addKBCRev r1_1 (r3_136.drop 2) k07
  have hnd07 : (r1_1 ++ r3_136.drop 2 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k07 ++ p39).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC39 w; have _o2 := W4_Toom4_Sem.count_drop_le r3_136 2 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have ho07 := addKBCRev_spec r1_1 (r3_136.drop 2) k07 none none p39 hnd07 (by simp; omega) (by simp; omega)
    a07 (by simp [hl_r3_136]; exact hl07) (by omega) (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) (2 * ivR34_nr3 y0r y1 y2 y3) false
    (by have := (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.1; simp [hl_r3_136]; omega) s5 m07 hs5_p39_0
    ((regValue_congr r1_1 _ _ (hfr5_not r1_1 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega))).trans hv1_1)
    (by rw [hs5_r3d2, show (r3_136.drop 2).length = 134 by simp [hl_r3_136], Bool.toNat_false, Nat.add_zero]
        exact (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.1.symm)
    rfl (hk07.congr (hfr5_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega)))
  rw [he_p40] at ho07; dsimp only at ho07
  generalize hs6e : run q07 m07 s5 = s6 at *
  have hC40 : ∀ w, r3_136.count w + r5_8.count w + p40.count w =
      r3_132.count w + [b132].count w + r5_8.count w + (keptWires k07).count w +
      (keptWires k08).count w + (keptWires k09).count w + (keptWires k10).count w +
      (keptWires k11).count w + p27.count w := fun w => by
    have _o1 := hC39 w; have _o2 := ho07.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hs6_p40_0 : AllZero p40 s6.basis := fun w hw => by
    have hm := ho07.2.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho07.2.2.2.1 w h1
    · rw [ho07.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC40 u; have _o2 := ho07.2.2.2.2.1.count_eq (a := u); have _o3 := W4_Toom4_Sem.count_drop_le r3_136 2 u
        ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) h2)]
      exact hs5_p39_0 w h2
  have hs6_r3_low : ∀ j, j < 2 → s6.basis ((r3_136.drop j).headD 0) = false := fun j hj => by
    have hdisj : ∀ q, q = (r3_136.drop j).headD 0 → q ∉ r3_136.drop 2 ∧ q ∉ r3_136.drop 3 ∧ q ∉ r3_136.drop 6 := fun q hq => by
      rcases r3_136 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, t⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl_r3_136 <;> try omega
      have hnd3 : (a :: b :: c :: d :: e :: f :: t).Nodup :=
        nodup_of_count_le_local hnd fun u => by have _o1 := hC40 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega
      interval_cases j <;> (simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons, List.mem_cons, not_or] at hq ⊢; subst hq; simp only [List.nodup_cons, List.mem_cons, not_or] at hnd3)
      · exact ⟨hnd3.1.2, hnd3.1.2.2, hnd3.1.2.2.2.2.2⟩
      · exact ⟨hnd3.2.1, hnd3.2.1.2, hnd3.2.1.2.2.2.2⟩
    have hm := headD_drop_mem r3_136 j (by omega); have hd := hdisj _ rfl
    rw [ho07.2.2.2.2.2 _ (by simp only [W4_Toom4_Sem.optL, List.append_nil, List.mem_append, not_or]; exact ⟨hd.1,
          W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have _o1 := hC39 u; have _o2 := ho07.2.2.2.2.1.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hm⟩),
        ho08.2.2.2.2.2 _ (by simp only [W4_Toom4_Sem.optL, List.append_nil, List.mem_append, not_or]; exact ⟨hd.2.2,
          W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
            have _o1 := hC39 u; have _o2 := hrel39.2.count_eq (a := u); have _o3 := ho08.2.2.2.2.1.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hm⟩),
        ho09.2.2.2.2.2 _ (by simp only [W4_Toom4_Sem.optL, List.append_nil, List.mem_append, not_or]; exact ⟨hd.2.1,
          W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
            have _o1 := hC39 u; have _o2 := hrel39.2.count_eq (a := u); have _o3 := ho08.2.2.2.2.1.count_eq (a := u)
            have _o4 := ha37p.2.count_eq (a := u); have _o5 := ho09.2.2.2.2.1.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 ⊢; clear * - _o1 _o2 _o3 _o4 _o5; omega) hm⟩)]
    exact hs3_r3_low j hj
  have hs6_r3 : NegR3Val y0r y1 y2 y3 r3_136 s6.basis := by
    have hd2 : r3_136.drop 2 = (r3_136.drop 2).headD 0 :: r3_136.drop 3 := by
      rcases r3_136 with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> (simp only [List.length_cons, List.length_nil] at hl_r3_136; try omega)
      simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons]
    have hv := ho07.2.1
    rw [hd2, regValue_cons_eq] at hv
    have hb2_lt : (s6.basis ((r3_136.drop 2).headD 0)).toNat < 2 := by cases s6.basis _ <;> decide
    have hb2 : s6.basis ((r3_136.drop 2).headD 0) = false := by
      cases hb : s6.basis ((r3_136.drop 2).headD 0) <;> simp only [hb, Bool.toNat_true, Bool.toNat_false, Nat.zero_add] at hv <;> first | rfl | omega
    refine ⟨hs6_r3_low 0 (by decide), hs6_r3_low 1 (by decide), hb2, ?_⟩
    unfold ivR34_nr3 at hv; rw [hb2, Bool.toNat_false, Nat.zero_add] at hv; omega
  have hfr_all : ∀ q, q ∉ r3_132 ++ [b132] ++ r5_8 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11 ++ p27 →
      s6.basis q = s0.basis q := fun q hq => by
    have hq' : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r3_132 ++ [b132] ++ r5_8 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11 ++ p27).count w) → q ∉ sub :=
      fun sub hle hm => hq (count_mem_of_le hle hm)
    rw [ho07.2.2.2.2.2 q (hq' _ (fun u => by have _o1 := hC39 u; have _o2 := W4_Toom4_Sem.count_drop_le r3_136 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega)),
        ho08.2.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC39 u; have _o2 := hrel39.2.count_eq (a := u); have _o3 := ho08.2.2.2.2.1.count_eq (a := u); have _o4 := W4_Toom4_Sem.count_drop_le r3_136 6 u
          ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 ⊢; clear * - _o1 _o2 _o3 _o4; omega)),
        ho09.2.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC39 u; have _o2 := hrel39.2.count_eq (a := u); have _o3 := ho08.2.2.2.2.1.count_eq (a := u); have _o4 := ha37p.2.count_eq (a := u)
          have _o5 := ho09.2.2.2.2.1.count_eq (a := u); have _o6 := W4_Toom4_Sem.count_drop_le r3_136 3 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6; omega)),
        ho10.2.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC39 u; have _o2 := hrel39.2.count_eq (a := u); have _o3 := ho08.2.2.2.2.1.count_eq (a := u); have _o4 := ha37p.2.count_eq (a := u)
          have _o5 := ho09.2.2.2.2.1.count_eq (a := u); have _o6 := hP33.2.2.count_eq (a := u); have _o7 := W4_Toom4_Sem.count_drop_le r5_8 2 u
          ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7; omega)),
        ho11.2.2.2.2.2 q (hq' _ (fun u => by
          have _o1 := hC30 u; have _o2 := ho11.2.2.2.2.1.count_eq (a := u)
          ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega)),
        hcx.2.2 q (fun he => hq' [b133] (fun u => by
          have _o1 := ha28p.2.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) (by rw [he]; simp))]
  exact ⟨s6, rfl, by rw [ho07.1, ho08.1, ho09.1, ho10.1, ho11.1, hcx.1],
    hs6_r3,
    (regValue_congr r5_8 _ _ (fun q hq =>
      (ho07.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := r5_8) hnd (fun u => by
        have _o1 := hC39 u; have _o2 := ho07.2.2.2.2.1.count_eq (a := u); have _o3 := W4_Toom4_Sem.count_drop_le r3_136 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hq)).trans
      ((ho08.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := r5_8) hnd (fun u => by
        have _o1 := hC39 u; have _o2 := hrel39.2.count_eq (a := u); have _o3 := ho08.2.2.2.2.1.count_eq (a := u); have _o4 := W4_Toom4_Sem.count_drop_le r3_136 6 u
        ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 ⊢; clear * - _o1 _o2 _o3 _o4; omega) hq)).trans
       (ho09.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := r5_8) hnd (fun u => by
        have _o1 := hC39 u; have _o2 := hrel39.2.count_eq (a := u); have _o3 := ho08.2.2.2.2.1.count_eq (a := u); have _o4 := ha37p.2.count_eq (a := u)
        have _o5 := ho09.2.2.2.2.1.count_eq (a := u); have _o6 := W4_Toom4_Sem.count_drop_le r3_136 3 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6; omega) hq))))).trans hs3_r5_8,
    hs6_p40_0, hl_r3_136, hC40, hfr_all⟩


end InterpR34Sem

end ECDSAAdd.Entrant.OptSquareR34

end Consolidated_OptSquareR34Part6

-- ===== Consolidated OptSquareR34Part7 =====
section Consolidated_OptSquareR34Part7

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OptSquareR34

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic ECDSAAdd.Entrant
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7 W4_Toom4_Sem7a

section InterpR34Sem

attribute [local irreducible]
  alloc alloc1 alloc2 alloc3 release release1
  grow shrinkTop rshiftRelease lshiftAlloc
  addKBC addKBCRev subKBC subKBCRev rsubKBC rsubKBCRev
  exactDiv3KBC exactMul3KBC exactDiv9KBC exactMul9KBC exactDiv15KBC exactMul15KBC
  ECDSAAdd.run

/-- Reverse Block 1 (Ops 06..01 rev) of `toom4InterpRevR34`. -/
theorem revR34_B1
    (y3_0 : Wire) (r0Hi r6Hi r1_1 r2_1 r3_136 r4_2 r5_8 : List Wire)
    (k01 k02 k03 k04 k05 k06 : List BankEntry) (p40 : Pool)
    (r1 r2_2 r2_orig : List Wire) (z7 w1c z8 z9 r4_2w : Wire)
    (p41 p42 p43 p44 p45 p46 p47 p48 p49 p51 p52 p53 p54 p55 : Pool)
    (q06 q05 q04 q03b q02 q01 : Program)
    (hnd : ([y3_0] ++ r0Hi ++ r6Hi ++ r1_1 ++ r2_1 ++ r3_136 ++ r4_2 ++ r5_8 ++
      keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04 ++ keptWires k05 ++ keptWires k06 ++ p40).Nodup)
    (hr0 : r0Hi.length = 125) (hr6 : r6Hi.length = 126)
    (hr1_1 : r1_1.length = 131) (hr2_1 : r2_1.length = 131) (hr3_136 : r3_136.length = 136)
    (hr4_2 : r4_2.length = 134) (hr5_8 : r5_8.length = 136)
    (av0 a01 a02 a03 a04 a05 a06 : Nat)
    (hl01 : KbcLayout 0 132 (a01 - 1) k01) (h01_pos : 1 ≤ a01)
    (hl02 : KbcLayout 0 133 a02 k02) (hl03 : KbcLayout 0 132 a03 k03)
    (hl04 : KbcLayout 0 132 a04 k04) (hl05 : KbcLayout 0 132 a05 k05) (hl06 : KbcLayout 0 132 a06 k06)
    (hp40_l : p40.length = a06 + 1) (hp42_l : p42.length = a05) (hp43_l : p43.length = a04 + 1)
    (hp46_l : p46.length = a03 + 3) (hp49_l : p49.length = a02) (hp51_l : p51.length = a01 + 2)
    (hp54_l : p54.length = av0 - 2) (hav0_ge : 2 ≤ av0)
    (he_p41 : grow r1_1 1 p40 = (r1, p41))
    (he_p42 : subKBCRev r2_1 r1 k06 none none p41 = (q06, p42))
    (he_p43 : subKBCRev r1 (r5_8.drop 4) k05 none none p42 = (q05, p43))
    (he_p44 : alloc1 p43 = (z7, p44))
    (he_p45 : subKBCRev (y3_0 :: z7 :: r6Hi) r1 k04 none none p44 = (q04, p45))
    (he_p46 : release1 z7 p45 = p46)
    (he_p47 : alloc3 p46 = (w1c, z8, z9, p47))
    (he_p48 : subKBCRev (w1c :: z8 :: z9 :: r0Hi) r1 k03 none none p47 = (q03b, p48))
    (he_p49 : release [w1c, z8, z9] p48 = p49)
    (he_p51 : subKBCRev (r3_136.drop 3) r4_2.tail k02 none none p49 = (q02, p51))
    (he_p52 : alloc1 p51 = (r4_2w, p52))
    (he_p53 : lshiftAlloc r2_1 1 p52 = (r2_2, p53))
    (he_p54 : rsubKBCRev r1 r2_2 k01 p53 = (q01, p54))
    (he_p55 : shrinkTop r2_2 2 p54 = (r2_orig, p55))
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hv0 : regValue r0Hi s0.basis = (y0r * y0r + y0r) / 2)
    (hv6 : regValue r6Hi s0.basis = (y3 * y3) / 4)
    (hv1_1 : regValue r1_1 s0.basis = W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3)
    (hv2_1 : regValue r2_1 s0.basis = iv_S1 y0r y1 y2 y3)
    (hv3_136 : NegR3Val y0r y1 y2 y3 r3_136 s0.basis)
    (hv4_2 : regValue r4_2 s0.basis = iv_S2 y0r y1 y2 y3)
    (hv5_8 : regValue r5_8 s0.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3)
    (hk01 : RsubKbcKept (iv_r1 y0r y1 y2 y3) (iv_r2 y0r y1 y2 y3) k01 s0.basis)
    (hk02 : SubKbcKept (ivR34_nr3 y0r y1 y2 y3) (ivR34_nr4 y0r y1 y2 y3) false k02 s0.basis)
    (hk03 : SubKbcKept (iv_c0 y0r) (iv_r1 y0r y1 y2 y3) false k03 s0.basis)
    (hk04 : SubKbcKept (iv_c6 y3) (W4_Toom4_L2.ivL2_a3 y0r y1 y2 y3) false k04 s0.basis)
    (hk05 : SubKbcKept (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) (iv_r5 y0r y1 y2 y3 / 2 ^ 4) false k05 s0.basis)
    (hk06 : SubKbcKept (iv_S1 y0r y1 y2 y3) (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) false k06 s0.basis)
    (hz_p40 : AllZero p40 s0.basis) :
    let r4_orig := r4_2.headD 0 :: (r4_2.tail.drop 132).headD 0 :: r4_2w :: r4_2.tail.take 132
    ∃ out : State,
      run (q06 ++ q05 ++ q04 ++ ([.X w1c] ++ q03b ++ [.X w1c]) ++ q02 ++ q01) m s0 = out ∧
      out.phase = s0.phase ∧
      regValue r1 out.basis = iv_r1 y0r y1 y2 y3 ∧
      regValue r2_orig out.basis = iv_r2 y0r y1 y2 y3 ∧
      NegR3Val y0r y1 y2 y3 r3_136 out.basis ∧
      NegR4Val y0r y1 y2 y3 r4_orig out.basis ∧
      regValue r5_8 out.basis = iv_r5 y0r y1 y2 y3 ∧
      AllZero p55 out.basis ∧
      r1.length = 132 ∧ r2_orig.length = 130 ∧ r4_orig.length = 135 ∧
      (∀ w, r1.count w + r2_orig.count w + r4_orig.count w + p55.count w =
        r1_1.count w + r2_1.count w + r4_2.count w + (keptWires k01).count w +
        (keptWires k02).count w + (keptWires k03).count w + (keptWires k04).count w +
        (keptWires k05).count w + (keptWires k06).count w + p40.count w) ∧
      ∀ q, q ∉ r1_1 ++ r2_1 ++ r4_2 ++ r5_8 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04 ++ keptWires k05 ++ keptWires k06 ++ p40 →
        out.basis q = s0.basis q := by
  intro r4_orig
  have hy0 : iv_y0 y0r < 2 ^ 64 := by unfold iv_y0; omega
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6⟩ := coeff_bounds (iv_y0 y0r) y1 y2 y3 hy0 hy1 hy2 hy3
  have hr1_lt : iv_r1 y0r y1 y2 y3 < 2 ^ 132 := by
    have h : iv_y0 y0r + y1 + y2 + y3 < 4 * 2 ^ 64 := by omega
    unfold iv_r1
    calc (iv_y0 y0r + y1 + y2 + y3) * (iv_y0 y0r + y1 + y2 + y3)
        < (4 * 2 ^ 64) * (4 * 2 ^ 64) := Nat.mul_lt_mul_of_lt_of_lt h h
      _ = 2 ^ 132 := by norm_num
  have hr2_lt : iv_r2 y0r y1 y2 y3 < 2 ^ 130 := by
    have hdiff : ((iv_y0 y0r + y2 : Nat) - (y1 + y3 : Nat) : Int).natAbs < 2 * 2 ^ 64 := by omega
    unfold iv_r2
    calc ((iv_y0 y0r + y2 : Nat) - (y1 + y3 : Nat) : Int).natAbs * ((iv_y0 y0r + y2 : Nat) - (y1 + y3 : Nat) : Int).natAbs
        < (2 * 2 ^ 64) * (2 * 2 ^ 64) := Nat.mul_lt_mul_of_lt_of_lt hdiff hdiff
      _ = 2 ^ 130 := by norm_num
  have hr5_lt : iv_r5 y0r y1 y2 y3 < 2 ^ 136 := by
    have h : 8 * iv_y0 y0r + 4 * y1 + 2 * y2 + y3 < 15 * 2 ^ 64 := by omega
    unfold iv_r5
    calc (8 * iv_y0 y0r + 4 * y1 + 2 * y2 + y3) * (8 * iv_y0 y0r + 4 * y1 + 2 * y2 + y3)
        < (15 * 2 ^ 64) * (15 * 2 ^ 64) := Nat.mul_lt_mul_of_lt_of_lt h h
      _ ≤ 2 ^ 136 := by norm_num
  have ha3_lt : W4_Toom4_L2.ivL2_a3 y0r y1 y2 y3 < 2 ^ 132 := by unfold W4_Toom4_L2.ivL2_a3; omega
  have ha4_lt : W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3 < 2 ^ 132 := by unfold W4_Toom4_L2.ivL2_a4; omega
  obtain ⟨mx5, m01, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨mx4, m02, hr⟩ := run_append2 _ _ mx5 s0; rw [hr]; clear hr
  obtain ⟨mx3, m03, hr⟩ := run_append2 _ _ mx4 s0; rw [hr]; clear hr
  obtain ⟨mx2, m04, hr⟩ := run_append2 _ _ mx3 s0; rw [hr]; clear hr
  obtain ⟨m06, m05, hr⟩ := run_append2 _ _ mx2 s0; rw [hr]; clear hr
  -- rev06: grow r1_1 1; subKBCRev r2_1 r1 k06
  have hP41 := grow_perm r1_1 1 p40 (by omega); rw [he_p41] at hP41; dsimp only at hP41
  have hl_r1 : r1.length = 132 := by omega
  have hpl_p41 : p41.length = a06 := by omega
  obtain ⟨hv_r1, hz_p41⟩ := grow_val_allZero he_p41 (by omega) hz_p40
  have hC41 : ∀ w, r1.count w + p41.count w = r1_1.count w + p40.count w := fun w => by
    have _o1 := hP41.2.2.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega
  have hnd06 : (r2_1 ++ r1 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k06 ++ p41).Nodup :=
    nodup_of_count_le_local hnd fun w => by have _o1 := hC41 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega
  have ho06 := subKBCRev_spec r2_1 r1 k06 none none p41 hnd06 (by omega) (by omega)
    a06 (by rw [hl_r1]; exact hl06) (by omega) (iv_S1 y0r y1 y2 y3) (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) false
    (by rw [hl_r1]; exact ha4_lt) s0 m06 hz_p41 hv2_1
    (by rw [hl_r1, hv_r1, hv1_1, Bool.toNat_false, Nat.add_zero]; exact (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).f06.symm)
    rfl hk06
  rw [he_p42] at ho06; dsimp only at ho06
  generalize hs1e : run q06 m06 s0 = s1 at *
  have hC42 : ∀ w, r1.count w + p42.count w = r1_1.count w + (keptWires k06).count w + p40.count w := fun w => by
    have _o1 := hC41 w; have _o2 := ho06.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hs1_p42_0 : AllZero p42 s1.basis := fun w hw => by
    have hm := ho06.2.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho06.2.2.2.1 w h1
    · rw [ho06.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC42 u; have _o2 := ho06.2.2.2.2.1.count_eq (a := u); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) h2)]
      exact hz_p41 w h2
  have hfr1_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r2_1 ++ r3_136 ++ r4_2 ++ r5_8 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04 ++ keptWires k05).count w) →
      ∀ q ∈ sub, s1.basis q = s0.basis q := fun sub hle q hq =>
    ho06.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC42 u; have _o3 := ho06.2.2.2.2.1.count_eq (a := u); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hq)
  -- rev05: subKBCRev r1 (r5_8.drop 4) k05
  have hs1_r5_8 : regValue r5_8 s1.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 :=
    (regValue_congr r5_8 _ _ (hfr1_not r5_8 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega))).trans hv5_8
  have hnd05 : (r1 ++ r5_8.drop 4 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k05 ++ p42).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC42 w; have _o2 := W4_Toom4_Sem.count_drop_le r5_8 4 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have ho05 := subKBCRev_spec r1 (r5_8.drop 4) k05 none none p42 hnd05 (by simp; omega) (by simp; omega)
    a05 (by simp [hr5_8]; exact hl05) (by omega) (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) (iv_r5 y0r y1 y2 y3 / 2 ^ 4) false
    (by simp [hr5_8]; omega) s1 m05 hs1_p42_0 ho06.2.1
    (by rw [regValue_drop_eq, hs1_r5_8, show (r5_8.drop 4).length = 132 by simp [hr5_8], Bool.toNat_false, Nat.add_zero]
        have := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).f05; omega)
    rfl (hk05.congr (hfr1_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega)))
  rw [he_p43] at ho05; dsimp only at ho05
  generalize hs2e : run q05 m05 s1 = s2 at *
  have hC43 : ∀ w, r1.count w + p43.count w = r1_1.count w + (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have _o1 := hC42 w; have _o2 := ho05.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hs2_r5_8 : regValue r5_8 s2.basis = iv_r5 y0r y1 y2 y3 := by
    rw [regValue_drop_take_split r5_8 4 s2.basis,
        regValue_congr (r5_8.take 4) _ _ (fun q hq => ho05.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have _o1 := hC43 u; have _o2 := count_take_drop_eq r5_8 4 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hq)),
        ho05.2.1]
    have hlo : regValue (r5_8.take 4) s1.basis = iv_r5 y0r y1 y2 y3 % 2 ^ 4 := by
      have hsp := regValue_drop_take_split r5_8 4 s1.basis
      have hlt : regValue (r5_8.take 4) s1.basis < 2 ^ 4 := by
        have := regValue_lt (r5_8.take 4) s1.basis; rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
      rw [hs1_r5_8] at hsp; have := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).f05; omega
    rw [hlo]; omega
  have hs2_p43_0 : AllZero p43 s2.basis := fun w hw => by
    have hm := ho05.2.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho05.2.2.2.1 w h1
    · rw [ho05.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC43 u; have _o2 := ho05.2.2.2.2.1.count_eq (a := u); have _o3 := W4_Toom4_Sem.count_drop_le r5_8 4 u
        ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) h2)]
      exact hs1_p42_0 w h2
  have hfr2_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r1 ++ r2_1 ++ r3_136 ++ r4_2 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04).count w) →
      ∀ q ∈ sub, s2.basis q = s1.basis q := fun sub hle q hq =>
    ho05.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC43 u; have _o3 := ho05.2.2.2.2.1.count_eq (a := u); have _o4 := W4_Toom4_Sem.count_drop_le r5_8 4 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 ⊢; clear * - _o1 _o2 _o3 _o4; omega) hq)
  -- rev04: alloc1; subKBCRev (y3_0 :: z7 :: r6Hi) r1 k04; release1
  have ha44p := alloc1_perm p43 (by omega); rw [he_p44] at ha44p; dsimp only at ha44p
  have hpl_p44 : p44.length = a04 := by omega
  have hs2_z7 : s2.basis z7 = false := hs2_p43_0 z7 (ha44p.2.subset (by simp))
  have hs2_p44_0 : AllZero p44 s2.basis := fun w hw => hs2_p43_0 w (ha44p.2.subset (by simp [hw]))
  have hC44 : ∀ w, r1.count w + [z7].count w + p44.count w =
      r1_1.count w + (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have _o1 := hC43 w; have _o2 := ha44p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hs2_c6 : regValue (y3_0 :: z7 :: r6Hi) s2.basis = iv_c6 y3 := by
    rw [regValue_cons_eq, regValue_cons_eq,
        hfr2_not [y3_0] (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) y3_0 (by simp),
        hfr1_not [y3_0] (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) y3_0 (by simp), hy3_0,
        hs2_z7, Bool.toNat_false, Nat.zero_add,
        regValue_congr r6Hi _ _ (fun q hq =>
          (hfr2_not r6Hi (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) q hq).trans
          (hfr1_not r6Hi (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) q hq)), hv6]
    exact c6_val_eq y3
  have hnd04 : (y3_0 :: z7 :: r6Hi ++ r1 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k04 ++ p44).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC44 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega
  have ho04 := subKBCRev_spec (y3_0 :: z7 :: r6Hi) r1 k04 none none p44 hnd04 (by omega) (by simp; omega)
    a04 (by rw [hl_r1]; exact hl04) (by omega) (iv_c6 y3) (W4_Toom4_L2.ivL2_a3 y0r y1 y2 y3) false
    (by rw [hl_r1]; exact ha3_lt) s2 m04 hs2_p44_0 hs2_c6
    (by rw [hl_r1, regValue_congr r1 _ _ (hfr2_not r1 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega)), ho06.2.1, Bool.toNat_false, Nat.add_zero]; exact (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).f04.symm)
    rfl (hk04.congr (fun q hq =>
      (hfr2_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) q hq).trans
      (hfr1_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) q hq)))
  rw [he_p45] at ho04; dsimp only at ho04
  generalize hs3e : run q04 m04 s2 = s3 at *
  have hrel46 := release1_perm z7 p45; rw [he_p46] at hrel46
  have hC46 : ∀ w, r1.count w + p46.count w =
      r1_1.count w + (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have _o1 := hC44 w; have _o2 := ho04.2.2.2.2.1.count_eq (a := w); have _o3 := hrel46.2.count_eq (a := w)
    ; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega
  have hs3_p46_0 : AllZero p46 s3.basis :=
    allZero_release1_r34 he_p46
      ((ho04.2.2.2.2.2 z7 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := [z7]) hnd (fun u => by
        have _o1 := hC46 u; have _o2 := hrel46.2.count_eq (a := u); have _o3 := ho04.2.2.2.2.1.count_eq (a := u)
        ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) (q := z7) (by simp))).trans hs2_z7)
      (fun w hw => by
        have hm := ho04.2.2.2.2.1.subset hw
        simp only [List.mem_append] at hm
        rcases hm with h1 | h2
        · exact ho04.2.2.2.1 w h1
        · rw [ho04.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
            have _o1 := hC46 u; have _o2 := hrel46.2.count_eq (a := u); have _o3 := ho04.2.2.2.2.1.count_eq (a := u)
            ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) h2)]
          exact hs2_p44_0 w h2)
  have hfr3_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r2_1 ++ r3_136 ++ r4_2 ++ r5_8 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03).count w) →
      ∀ q ∈ sub, s3.basis q = s2.basis q := fun sub hle q hq =>
    ho04.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC46 u; have _o3 := hrel46.2.count_eq (a := u); have _o4 := ho04.2.2.2.2.1.count_eq (a := u); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 ⊢; clear * - _o1 _o2 _o3 _o4; omega) hq)
  -- rev03: alloc3; subKBCRev_r0_wrap_spec; release
  have ha47p := alloc3_perm p46 (by omega); rw [he_p47] at ha47p; dsimp only at ha47p
  have hpl_p47 : p47.length = a03 := by omega
  have hs3_w : AllZero [w1c, z8, z9] s3.basis :=
    allZero_sub_r34 (fun w => by have _o1 := ha47p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) hs3_p46_0
  have hs3_p47_0 : AllZero p47 s3.basis :=
    allZero_sub_r34 (fun w => by have _o1 := ha47p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) hs3_p46_0
  have hC47 : ∀ w, r1.count w + [w1c, z8, z9].count w + p47.count w =
      r1_1.count w + (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have _o1 := hC46 w; have _o2 := ha47p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hfr30_noR5 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r2_1 ++ r3_136 ++ r4_2 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03).count w) →
      ∀ q ∈ sub, s3.basis q = s0.basis q := fun sub hle q hq =>
    (hfr3_not sub (fun u => by have _o1 := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) q hq).trans
    ((hfr2_not sub (fun u => by have _o1 := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) q hq).trans
     (hfr1_not sub (fun u => by have _o1 := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) q hq))
  have hnd03 : (w1c :: z8 :: z9 :: r0Hi ++ r1 ++ keptWires k03 ++ p47).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC47 w; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega
  have ho03 := subKBCRev_r0_wrap_spec w1c z8 z9 r0Hi r1 k03 p47 hnd03 (by omega) (by omega)
    a03 (by rw [hl_r1]; exact hl03) (by omega) y0r (iv_r1 y0r y1 y2 y3) hy0r (by rw [hl_r1]; exact hr1_lt)
    s3 m03 (hs3_w w1c (by simp)) (hs3_w z8 (by simp)) (hs3_w z9 (by simp))
    ((regValue_congr r0Hi _ _ (hfr30_noR5 r0Hi (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega))).trans hv0)
    (by rw [hl_r1, ho04.2.1]; exact (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).f03.symm)
    (hk03.congr (hfr30_noR5 _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega))) hs3_p47_0
  rw [he_p48] at ho03; dsimp only at ho03
  generalize hs4e : run ([.X w1c] ++ q03b ++ [.X w1c]) m03 s3 = s4 at *
  have hrel49 := release_perm [w1c, z8, z9] p48; rw [he_p49] at hrel49
  have hC49 : ∀ w, r1.count w + p49.count w =
      r1_1.count w + (keptWires k03).count w + (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have _o1 := hC47 w; have _o2 := ho03.2.2.2.1.count_eq (a := w); have _o3 := hrel49.2.count_eq (a := w)
    ; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega
  have hs4_p49_0 : AllZero p49 s4.basis :=
    allZero_release_r34 he_p49
      (fun w hw => (ho03.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC49 u; have _o2 := hrel49.2.count_eq (a := u); have _o3 := ho03.2.2.2.1.count_eq (a := u)
        ; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hw)).trans (hs3_w w hw))
      (fun w hw => by
        have hm := ho03.2.2.2.1.subset hw
        simp only [List.mem_append] at hm
        rcases hm with h1 | h2
        · exact ho03.2.2.1 w h1
        · rw [ho03.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
            have _o1 := hC49 u; have _o2 := hrel49.2.count_eq (a := u); have _o3 := ho03.2.2.2.1.count_eq (a := u)
            ; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) h2)]
          exact hs3_p47_0 w h2)
  have hfr40_noR5 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r2_1 ++ r3_136 ++ r4_2 ++ keptWires k01 ++ keptWires k02).count w) →
      ∀ q ∈ sub, s4.basis q = s0.basis q := fun sub hle q hq =>
    (ho03.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC47 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hq)).trans
    (hfr30_noR5 sub (fun u => by have _o1 := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) q hq)
  -- rev02: subKBCRev (r3_136.drop 3) r4_2.tail k02
  rcases hr4_cons : r4_2 with _ | ⟨r4_0, r4_133⟩
  · simp [hr4_cons] at hr4_2
  simp only [hr4_cons, List.length_cons] at hr4_2
  have hr4_orig_eq : r4_orig = r4_0 :: (r4_133.drop 132).headD 0 :: r4_2w :: r4_133.take 132 := by
    dsimp only [r4_orig]; rw [hr4_cons]; simp only [List.headD_cons, List.tail_cons]
  simp only [hr4_cons, List.headD_cons, List.tail_cons] at *
  have hs4_r4_v : regValue (r4_0 :: r4_133) s4.basis = iv_S2 y0r y1 y2 y3 :=
    (regValue_congr (r4_0 :: r4_133) _ _ (hfr40_noR5 (r4_0 :: r4_133) (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega))).trans hv4_2
  have hs4_r4_0 : s4.basis r4_0 = false := by
    rw [regValue_cons_eq] at hs4_r4_v
    have hev := (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).1.2.1
    cases hb : s4.basis r4_0 <;> (simp [hb] at hs4_r4_v ⊢; try omega)
  have hs4_r4_133 : regValue r4_133 s4.basis = iv_S2 y0r y1 y2 y3 / 2 := by
    rw [regValue_cons_eq, hs4_r4_0, Bool.toNat_false, Nat.zero_add] at hs4_r4_v; omega
  have hs4_r3d3 : regValue (r3_136.drop 3) s4.basis = ivR34_nr3 y0r y1 y2 y3 :=
    (regValue_congr (r3_136.drop 3) _ _ (fun q hq => hfr40_noR5 r3_136 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) q (List.mem_of_mem_drop hq))).trans hv3_136.2.2.2
  have hnd02 : (r3_136.drop 3 ++ r4_133 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k02 ++ p49).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have _o1 := hC49 w; have _o2 := W4_Toom4_Sem.count_drop_le r3_136 3 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have ho02 := subKBCRev_spec (r3_136.drop 3) r4_133 k02 none none p49 hnd02 (by omega) (by simp; omega)
    a02 (by rw [show r4_133.length = 133 by omega]; exact hl02) (by omega) (ivR34_nr3 y0r y1 y2 y3) (ivR34_nr4 y0r y1 y2 y3) false
    (by rw [show r4_133.length = 133 by omega]; unfold ivR34_nr4; exact Nat.mod_lt _ (by decide)) s4 m02 hs4_p49_0 hs4_r3d3
    (by rw [show r4_133.length = 133 by omega, hs4_r4_133, Bool.toNat_false, Nat.add_zero]; exact (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).1.1.symm)
    rfl (hk02.congr (hfr40_noR5 _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega)))
  rw [he_p51] at ho02; dsimp only at ho02
  generalize hs5e : run q02 m02 s4 = s5 at *
  have hC51 : ∀ w, r1.count w + p51.count w =
      r1_1.count w + (keptWires k02).count w + (keptWires k03).count w + (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have _o1 := hC49 w; have _o2 := ho02.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hs5_p51_0 : AllZero p51 s5.basis := fun w hw => by
    have hm := ho02.2.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho02.2.2.2.1 w h1
    · rw [ho02.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC51 u; have _o2 := ho02.2.2.2.2.1.count_eq (a := u); have _o3 := W4_Toom4_Sem.count_drop_le r3_136 3 u
        ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) h2)]
      exact hs4_p49_0 w h2
  have hfr5_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r1 ++ r2_1 ++ r3_136 ++ [r4_0] ++ keptWires k01).count w) →
      ∀ q ∈ sub, s5.basis q = s4.basis q := fun sub hle q hq =>
    ho02.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC49 u; have _o3 := W4_Toom4_Sem.count_drop_le r3_136 3 u
      ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hq)
  -- rev01: alloc1 r4_2w; lshiftAlloc r2_1 1; rsubKBCRev r1 r2_2 k01; shrinkTop r2_2 2
  have ha52p := alloc1_perm p51 (by omega); rw [he_p52] at ha52p; dsimp only at ha52p
  have hpl_p52 : p52.length = a01 + 1 := by omega
  have hs5_r4_2w : s5.basis r4_2w = false := hs5_p51_0 r4_2w (ha52p.2.subset (by simp))
  have hs5_p52_0 : AllZero p52 s5.basis := fun w hw => hs5_p51_0 w (ha52p.2.subset (by simp [hw]))
  have hP53 := lshiftAlloc_perm r2_1 1 p52 (by omega); rw [he_p53] at hP53; dsimp only at hP53
  have hl_r2_2 : r2_2.length = 132 := by omega
  have hpl_p53 : p53.length = a01 := by omega
  obtain ⟨hv_r2_2, hs5_p53_0⟩ := lshiftAlloc_val_allZero he_p53 (by omega) hs5_p52_0
  have hC53 : ∀ w, r1.count w + r2_2.count w + [r4_2w].count w + p53.count w =
      r1_1.count w + r2_1.count w + (keptWires k02).count w + (keptWires k03).count w + (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have _o1 := hC51 w; have _o2 := ha52p.2.count_eq (a := w); have _o3 := hP53.2.2.count_eq (a := w)
    ; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega
  have hs5_r1 : regValue r1 s5.basis = iv_r1 y0r y1 y2 y3 :=
    (regValue_congr r1 _ _ (hfr5_not r1 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega))).trans ho03.2.1
  have hs5_r2_2 : regValue r2_2 s5.basis = (iv_r1 y0r y1 y2 y3 + 2 ^ 132 - iv_r2 y0r y1 y2 y3) % 2 ^ 132 := by
    rw [hv_r2_2, regValue_congr r2_1 _ _ (fun q hq =>
      (hfr5_not r2_1 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) q hq).trans
      (hfr40_noR5 r2_1 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) q hq)), hv2_1]
    exact (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).f01.symm
  have hnd01 : (r1 ++ r2_2 ++ keptWires k01 ++ p53).Nodup :=
    nodup_of_count_le_local hnd fun w => by have _o1 := hC53 w; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega
  have ho01 := rsubKBCRev_spec r1 r2_2 k01 p53 hnd01 (by omega) (by omega)
    (a01 - 1) (by rw [hl_r2_2]; exact hl01) (by omega) (iv_r1 y0r y1 y2 y3) (iv_r2 y0r y1 y2 y3)
    (by rw [hl_r2_2]; omega) s5 m01 hs5_p53_0 hs5_r1 (by rw [hl_r2_2]; exact hs5_r2_2)
    (hk01.congr (fun q hq =>
      (hfr5_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) q hq).trans
      (hfr40_noR5 _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) q hq)))
  rw [he_p54] at ho01; dsimp only at ho01
  generalize hs6e : run q01 m01 s5 = s6 at *
  have hC54 : ∀ w, r1.count w + r2_2.count w + [r4_2w].count w + p54.count w =
      r1_1.count w + r2_1.count w + (keptWires k01).count w + (keptWires k02).count w + (keptWires k03).count w + (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have _o1 := hC53 w; have _o2 := ho01.2.2.2.1.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hs6_p54_0 : AllZero p54 s6.basis := fun w hw => by
    have hm := ho01.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho01.2.2.1 w h1
    · rw [ho01.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC54 u; have _o2 := ho01.2.2.2.1.count_eq (a := u); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) h2)]
      exact hs5_p53_0 w h2
  have hsh := shrinkTop_perm r2_2 2 p54 (by omega); rw [he_p55] at hsh; dsimp only at hsh
  have hl_r2_orig : r2_orig.length = 130 := by omega
  obtain ⟨hvr_r2_orig, hs6_p55_0⟩ := shrinkTop_val_allZero he_p55 (by omega)
    (by rw [ho01.2.1, hl_r2_2]; exact hr2_lt) hs6_p54_0
  have hC55 : ∀ w, r1.count w + r2_orig.count w + r4_orig.count w + p55.count w =
      r1_1.count w + r2_1.count w + (r4_0 :: r4_133).count w + (keptWires k01).count w +
      (keptWires k02).count w + (keptWires k03).count w + (keptWires k04).count w +
      (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have := hC54 w; have := hsh.2.2.count_eq (a := w); have := count_top1_eq r4_133 132 (by omega) w
    simp only [hr4_orig_eq, List.count_append, List.count_cons, List.count_nil] at *; omega
  have hfr6_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r1 ++ r3_136 ++ (r4_0 :: r4_133) ++ [r4_2w]).count w) →
      ∀ q ∈ sub, s6.basis q = s5.basis q := fun sub hle q hq =>
    ho01.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hC53 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hq)
  have hs6_r4 : NegR4Val y0r y1 y2 y3 r4_orig s6.basis := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [hr4_orig_eq, List.headD_cons]
      rw [hfr6_not [r4_0] (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) r4_0 (by simp),
          hfr5_not [r4_0] (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) r4_0 (by simp), hs4_r4_0]
    · simp only [hr4_orig_eq, List.drop_succ_cons, List.drop_zero, List.headD_cons]
      rw [hfr6_not [r4_2w] (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) r4_2w (by simp), hs5_r4_2w]
    · simp only [hr4_orig_eq, List.drop_succ_cons, List.drop_zero, List.headD_cons]
      have h_inv := r34_r4_133_inv hy0r hy1 hy2 hy3 (by omega : r4_133.length = 133) rfl ho02.2.1
      rw [regValue_congr (r4_133.take 132) _ _ (fun q hq => hfr6_not r4_133 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) q (List.mem_of_mem_take hq)),
          hfr6_not r4_133 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) _ (headD_drop_mem r4_133 132 (by omega))]
      exact h_inv
  have hs6_r3 : NegR3Val y0r y1 y2 y3 r3_136 s6.basis := by
    have hr3_eq : ∀ q ∈ r3_136, s6.basis q = s0.basis q := fun q hq =>
      (hfr6_not r3_136 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) q hq).trans
      ((hfr5_not r3_136 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) q hq).trans
       (hfr40_noR5 r3_136 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega) q hq))
    exact ⟨(hr3_eq _ (headD_drop_mem r3_136 0 (by omega))).trans hv3_136.1,
           (hr3_eq _ (headD_drop_mem r3_136 1 (by omega))).trans hv3_136.2.1,
           (hr3_eq _ (headD_drop_mem r3_136 2 (by omega))).trans hv3_136.2.2.1,
           (regValue_congr (r3_136.drop 3) _ _ (fun q hq => hr3_eq q (List.mem_of_mem_drop hq))).trans hv3_136.2.2.2⟩
  have hfr_all : ∀ q, q ∉ r1_1 ++ r2_1 ++ (r4_0 :: r4_133) ++ r5_8 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04 ++ keptWires k05 ++ keptWires k06 ++ p40 →
      s6.basis q = s0.basis q := fun q hq => by
    have hq' : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r1_1 ++ r2_1 ++ (r4_0 :: r4_133) ++ r5_8 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04 ++ keptWires k05 ++ keptWires k06 ++ p40).count w) → q ∉ sub :=
      fun sub hle hm => hq (count_mem_of_le hle hm)
    rw [ho01.2.2.2.2 q (hq' _ (fun u => by have _o1 := hC53 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega)),
        ho02.2.2.2.2.2 q (hq' _ (fun u => by have _o1 := hC49 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega)),
        ho03.2.2.2.2 q (hq' _ (fun u => by have _o1 := hC47 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega)),
        ho04.2.2.2.2.2 q (hq' _ (fun u => by have _o1 := hC44 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega)),
        ho05.2.2.2.2.2 q (hq' _ (fun u => by have _o1 := hC42 u; have _o2 := W4_Toom4_Sem.count_drop_le r5_8 4 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega)),
        ho06.2.2.2.2.2 q (hq' _ (fun u => by have _o1 := hC41 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega))]
  exact ⟨s6, rfl, by rw [ho01.1, ho02.1, ho03.1, ho04.1, ho05.1, ho06.1],
    (regValue_congr r1 _ _ (hfr6_not r1 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; clear * -; omega))).trans hs5_r1,
    hvr_r2_orig.trans ho01.2.1, hs6_r3, hs6_r4,
    (regValue_congr r5_8 _ _ (fun q hq =>
      (ho01.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC53 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) hq)).trans
      ((ho02.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC49 u; have _o2 := W4_Toom4_Sem.count_drop_le r3_136 3 u
        ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hq)).trans
       ((ho03.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC47 u; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) hq)).trans
        (ho04.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have _o1 := hC44 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega) hq)))))).trans hs2_r5_8,
    hs6_p55_0, hl_r1, hl_r2_orig,
    by simp only [hr4_orig_eq, List.length_append, List.length_cons, List.length_take, List.length_nil]; omega,
    hC55, hfr_all⟩


end InterpR34Sem

end ECDSAAdd.Entrant.OptSquareR34

end Consolidated_OptSquareR34Part7

-- ===== Consolidated OptSquareR34Part8 =====
section Consolidated_OptSquareR34Part8

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OptSquareR34

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic ECDSAAdd.Entrant
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7 W4_Toom4_Sem7a

section InterpR34Sem

attribute [local irreducible]
  alloc alloc1 alloc2 alloc3 release release1
  grow shrinkTop rshiftRelease lshiftAlloc
  addKBC addKBCRev subKBC subKBCRev rsubKBC rsubKBCRev
  exactDiv3KBC exactMul3KBC exactDiv9KBC exactMul9KBC exactDiv15KBC exactMul15KBC
  ECDSAAdd.run

/-- Complete reverse 21-op interpolation spec for `toom4InterpRevR34`,
    directly reusing `W4_Toom4_L2.revL2_B4` for Ops 21..17 rev! -/
theorem toom4InterpRevR34_spec (y3_0 : Wire) (I : InterpRegs) (K : InterpKeptR34) (pool : Pool)
    (hnd : ([y3_0] ++ W4_Toom4_Sem7a.interpRegsWires I ++ interpKeptWiresR34 K ++ pool).Nodup)
    (hI : InterpRegsLenR34 I)
    (av : InterpAvR34) (havRel : InterpAvRelR34 K pool.length av) (hLay : InterpKeptLayoutsR34 K av)
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hIv : InterpValuesR34 y0r y1 y2 y3 I s0.basis)
    (hKb : InterpKeptBitsR34 y0r y1 y2 y3 K s0.basis)
    (hpool0 : AllZero pool s0.basis) :
    let res := toom4InterpRevR34 y3_0 I K pool
    let L := res.2.1
    let p44 := res.2.2
    let out := run res.1 m s0
    W4_Toom4_Sem7a.LeafRegsLen L ∧
    List.Perm (W4_Toom4_Sem7a.leafRegsWires L ++ p44)
      (W4_Toom4_Sem7a.interpRegsWires I ++ interpKeptWiresR34 K ++ pool) ∧
    out.phase = s0.phase ∧
    LeafValuesR34 y0r y1 y2 y3 L out.basis ∧
    AllZero p44 out.basis ∧
    ∀ q, q ∉ W4_Toom4_Sem7a.interpRegsWires I ++ interpKeptWiresR34 K ++ pool → out.basis q = s0.basis q := by
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  obtain ⟨hv0, hv_c1, hv_c2, hv_c3, hv_c4, hb130, hv_c5, hv6⟩ := hIv
  have hIw : ∀ w, (W4_Toom4_Sem7a.interpRegsWires I).count w =
      I.r0Hi.count w + I.c1Hi.count w + I.c2.count w + I.c3.count w + I.c4.count w + I.c5Hi.count w + I.r6Hi.count w := fun w => by
    simp only [W4_Toom4_Sem7a.interpRegsWires, List.count_append]
  have hKw : ∀ w, (interpKeptWiresR34 K).count w =
      (keptWires K.k01).count w + (keptWires K.k02).count w + (keptWires K.k03).count w + (keptWires K.k04).count w +
      (keptWires K.k05).count w + (keptWires K.k06).count w + (keptWires K.k07).count w + (keptWires K.k08).count w +
      (keptWires K.k09).count w + (keptWires K.k10).count w + (keptWires K.k11).count w + (keptWires K.k12).count w +
      (keptWires K.k13).count w + (keptWires K.k14).count w + (keptWires K.k15).count w + (keptWires K.k16).count w +
      (keptWires K.k17).count w + (keptWires K.k18).count w + (keptWires K.k19).count w + (keptWires K.k20).count w +
      (keptWires K.k21).count w := fun w => by
    simp only [interpKeptWiresR34, List.count_append]
  have hp0_l : pool.length = av.a21 + 6 := havRel.hEnd
  have hF_c1 : regValue I.c1Hi s0.basis = (2 * y0r + 1) * y1 := by
    have h := (W4_Toom4_L2.revL2_inputs y0r y1 y2 y3).1; rw [hv_c1]; omega
  have hF_c5 : regValue I.c5Hi s0.basis = y2 * y3 := by
    rw [hv_c5]; exact (W4_Toom4_L2.revL2_inputs y0r y1 y2 y3).2.symm
  unfold toom4InterpRevR34
  dsimp (config := { etaStruct := .none }) only
  -- Peel all let-bindings cleanly
  rcases he_p1 : lshiftAlloc I.c1Hi 1 pool with ⟨r4_1, p1⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p2 : grow r4_1 5 p1 with ⟨r4_2, p2⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p3 : subKBCRev I.c5Hi (r4_2.drop 5) K.k21 none none p2 with ⟨q21, p3⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p4 : grow I.c5Hi 4 p3 with ⟨r5_1, p4⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p5 : exactMul15KBC r5_1 K.k20 p4 with ⟨q20, p5⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p6 : grow r5_1 1 p5 with ⟨r5_2, p6⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p7 : lshiftAlloc r5_2 1 p6 with ⟨r5_3, p7⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p8 : rsubKBCRev r4_2 r5_3 K.k19 p7 with ⟨q19, p8⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p9 : shrinkTop r5_3 4 p8 with ⟨r5_4, p9⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p10 : rshiftRelease r5_4 1 p9 with ⟨r5_5, p10⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p11 : subKBCRev I.c3 (r4_2.drop 2) K.k18 none none p10 with ⟨q18, p11⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p12 : grow I.c3 1 p11 with ⟨r2_1, p12⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p13 : subKBCRev r5_5 (r2_1.drop 1) K.k17 none none p12 with ⟨q17, p13⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p14 : grow r5_5 4 p13 with ⟨r5_6, p14⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p15 : exactMul9KBC r5_6 K.k16 p14 with ⟨q16, p15⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p16 : grow r5_6 1 p15 with ⟨r5_7, p16⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p17 : lshiftAlloc r5_7 2 p16 with ⟨r5_8, p17⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p18 : alloc3 p17 with ⟨w1, z1, z2, p18⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p19 : subKBCRev (w1 :: z1 :: z2 :: I.r0Hi) (r5_8.drop 6) K.k15 none none p18 with ⟨q15b, p19⟩; dsimp (config := { etaStruct := .none }) only
  generalize he_p20 : release [w1, z1, z2] p19 = p20
  rcases he_p21 : alloc1 p20 with ⟨z3, p21⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p22 : subKBCRev (y3_0 :: z3 :: I.r6Hi) r5_8 K.k14 none none p21 with ⟨q14, p22⟩; dsimp (config := { etaStruct := .none }) only
  generalize he_p23 : release1 z3 p22 = p23
  rcases he_p24 : grow I.c2 1 p23 with ⟨r1_1, p24⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p25 : addKBCRev I.c4 r1_1 K.k13 none none p24 with ⟨q13, p25⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p26 : alloc2 p25 with ⟨b131, b132, p26⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p27 : exactMul3KBC (I.c4 ++ [b131]) K.k12 p26 with ⟨q12a, p27⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p28 : alloc1 p27 with ⟨b133, p28⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p29 : lshiftAlloc (I.c4 ++ [b131] ++ [b132, b133]) 1 p28 with ⟨r3_135, p29⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p30 : addKBCRev r4_2 r3_135 K.k11 none none p29 with ⟨q11, p30⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p31 : rshiftRelease r3_135 1 p30 with ⟨r3_134b, p31⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p32 : subKBCRev r3_134b (r5_8.drop 2) K.k10 none none p31 with ⟨q10, p32⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p33 : lshiftAlloc r3_134b 2 p32 with ⟨r3_136, p33⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p36 : addKBCRev I.r0Hi (r3_136.drop 3) K.k09 none none p33 with ⟨q09, p36⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p37 : alloc1 p36 with ⟨z6, p37⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p38 : addKBCRev (y3_0 :: z6 :: I.r6Hi) (r3_136.drop 6) K.k08 none none p37 with ⟨q08, p38⟩; dsimp (config := { etaStruct := .none }) only
  generalize he_p39 : release1 z6 p38 = p39
  rcases he_p40 : addKBCRev r1_1 (r3_136.drop 2) K.k07 none none p39 with ⟨q07, p40⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p41 : grow r1_1 1 p40 with ⟨r1, p41⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p42 : subKBCRev r2_1 r1 K.k06 none none p41 with ⟨q06, p42⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p43 : subKBCRev r1 (r5_8.drop 4) K.k05 none none p42 with ⟨q05, p43⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p44 : alloc1 p43 with ⟨z7, p44⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p45 : subKBCRev (y3_0 :: z7 :: I.r6Hi) r1 K.k04 none none p44 with ⟨q04, p45⟩; dsimp (config := { etaStruct := .none }) only
  generalize he_p46 : release1 z7 p45 = p46
  rcases he_p47 : alloc3 p46 with ⟨w1c, z8, z9, p47⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p48 : subKBCRev (w1c :: z8 :: z9 :: I.r0Hi) r1 K.k03 none none p47 with ⟨q03b, p48⟩; dsimp (config := { etaStruct := .none }) only
  generalize he_p49 : release [w1c, z8, z9] p48 = p49
  rcases he_p51 : subKBCRev (r3_136.drop 3) r4_2.tail K.k02 none none p49 with ⟨q02, p51⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p52 : alloc1 p51 with ⟨r4_2w, p52⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p53 : lshiftAlloc r2_1 1 p52 with ⟨r2_2, p53⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p54 : rsubKBCRev r1 r2_2 K.k01 p53 with ⟨q01, p54⟩; dsimp (config := { etaStruct := .none }) only
  rcases he_p55 : shrinkTop r2_2 2 p54 with ⟨r2_orig, p55⟩; dsimp (config := { etaStruct := .none }) only
  -- Compute exact pool lengths using `havRel` and `perm` lemmas
  have hl_p1 := lshiftAlloc_perm I.c1Hi 1 pool (by omega); rw [he_p1] at hl_p1; dsimp only at hl_p1
  have hl_p2 := grow_perm r4_1 5 p1 (by omega); rw [he_p2] at hl_p2; dsimp only at hl_p2
  have hQ3 := subKBCRev_pool_perm I.c5Hi (r4_2.drop 5) K.k21 none none p2
    (nodup_of_count_le_local hnd fun w => by
      have _o1 := hIw w; have _o2 := hKw w; have _o3 := hl_p1.2.2.count_eq (a := w); have _o4 := hl_p2.2.2.count_eq (a := w)
      have _o5 := W4_Toom4_Sem.count_drop_le r4_2 5 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 _o3 _o4 _o5 ⊢; clear * - _o1 _o2 _o3 _o4 _o5; omega)
    (by simp; omega) (by simp; omega) av.a21 (by rw [show (r4_2.drop 5).length = 129 by simp [hl_p2.1, hl_p1.1, hc1_l]]; exact hLay.l21) (by omega)
  rw [he_p3] at hQ3; dsimp only at hQ3
  have hpl_p3 : p3.length = av.a20 + 4 := by have := perm_len_kr_r34 hQ3; have := havRel.h21; omega
  have hl_p4 := grow_perm I.c5Hi 4 p3 (by omega); rw [he_p4] at hl_p4; dsimp only at hl_p4
  have hQ5 := exactMul15KBC_pool_perm r5_1 K.k20 p4
    (nodup_of_count_le_local hnd fun w => by
      have _o1 := hIw w; have _o2 := hKw w; have _o3 := hl_p1.2.2.count_eq (a := w); have _o4 := hl_p2.2.2.count_eq (a := w)
      have _o5 := hQ3.count_eq (a := w); have _o6 := hl_p4.2.2.count_eq (a := w); simp only [List.count_append] at _o1 _o2 _o3 _o4 _o5 _o6 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6; omega)
    (by omega) av.a20 (by rw [show r5_1.length = 132 by omega]; exact hLay.l20) (by omega)
  rw [he_p5] at hQ5; dsimp only at hQ5
  have hpl_p5 : p5.length = av.a19 + 2 := by have := perm_len_kr_r34 hQ5; have := havRel.h20; omega
  have hl_p6 := grow_perm r5_1 1 p5 (by omega); rw [he_p6] at hl_p6; dsimp only at hl_p6
  have hl_p7 := lshiftAlloc_perm r5_2 1 p6 (by omega); rw [he_p7] at hl_p7; dsimp only at hl_p7
  have hQ8 := rsubKBCRev_pool_perm r4_2 r5_3 K.k19 p7
    (nodup_of_count_le_local hnd fun w => by
      have _o1 := hIw w; have _o2 := hKw w; have _o3 := hl_p1.2.2.count_eq (a := w); have _o4 := hl_p2.2.2.count_eq (a := w)
      have _o5 := hQ3.count_eq (a := w); have _o6 := hl_p4.2.2.count_eq (a := w); have _o7 := hQ5.count_eq (a := w)
      have _o8 := hl_p6.2.2.count_eq (a := w); have _o9 := hl_p7.2.2.count_eq (a := w); simp only [List.count_append] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9; omega)
    (by omega) (by omega) (av.a19 - 1) (by rw [show r5_3.length = 134 by omega]; exact hLay.l19) (by have := havRel.h19_pos; omega)
  rw [he_p8] at hQ8; dsimp only at hQ8
  have hpl_p8 : p8.length = av.a18 - 5 := by have := perm_len_kr_r34 hQ8; have := havRel.h19; omega
  have hl_p9 := shrinkTop_perm r5_3 4 p8 (by omega); rw [he_p9] at hl_p9; dsimp only at hl_p9
  have hl_p10 := rshiftRelease_perm r5_4 1 p9 (by omega); rw [he_p10] at hl_p10; dsimp only at hl_p10
  have hpl_p10 : p10.length = av.a18 := by have := havRel.h19; omega
  have hQ11 := subKBCRev_pool_perm I.c3 (r4_2.drop 2) K.k18 none none p10
    (nodup_of_count_le_local hnd fun w => by
      have _o1 := hIw w; have _o2 := hKw w; have _o3 := hl_p1.2.2.count_eq (a := w); have _o4 := hl_p2.2.2.count_eq (a := w)
      have _o5 := hQ3.count_eq (a := w); have _o6 := hl_p4.2.2.count_eq (a := w); have _o7 := hQ5.count_eq (a := w)
      have _o8 := hl_p6.2.2.count_eq (a := w); have _o9 := hl_p7.2.2.count_eq (a := w); have _o10 := hQ8.count_eq (a := w)
      have _o11 := hl_p9.2.2.count_eq (a := w); have _o12 := hl_p10.2.2.count_eq (a := w); have _o13 := W4_Toom4_Sem.count_drop_le r4_2 2 w
      ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 _o12 _o13 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 _o12 _o13; omega)
    (by simp; omega) (by simp; omega) av.a18 (by rw [show (r4_2.drop 2).length = 132 by simp [hl_p2.1, hl_p1.1, hc1_l]]; exact hLay.l18) (by omega)
  rw [he_p11] at hQ11; dsimp only at hQ11
  have hpl_p11 : p11.length = av.a17 + 1 := by have := perm_len_kr_r34 hQ11; have := havRel.h18; omega
  have hl_p12 := grow_perm I.c3 1 p11 (by omega); rw [he_p12] at hl_p12; dsimp only at hl_p12
  have hQ13 := subKBCRev_pool_perm r5_5 (r2_1.drop 1) K.k17 none none p12
    (nodup_of_count_le_local hnd fun w => by
      have _o1 := hIw w; have _o2 := hKw w; have _o3 := hl_p1.2.2.count_eq (a := w); have _o4 := hl_p2.2.2.count_eq (a := w)
      have _o5 := hQ3.count_eq (a := w); have _o6 := hl_p4.2.2.count_eq (a := w); have _o7 := hQ5.count_eq (a := w)
      have _o8 := hl_p6.2.2.count_eq (a := w); have _o9 := hl_p7.2.2.count_eq (a := w); have _o10 := hQ8.count_eq (a := w)
      have _o11 := hl_p9.2.2.count_eq (a := w); have _o12 := hl_p10.2.2.count_eq (a := w); have _o13 := hQ11.count_eq (a := w)
      have _o14 := hl_p12.2.2.count_eq (a := w); have _o15 := W4_Toom4_Sem.count_drop_le r2_1 1 w
      ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 _o12 _o13 _o14 _o15 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 _o12 _o13 _o14 _o15; omega)
    (by simp; omega) (by simp; omega) av.a17 (by rw [show (r2_1.drop 1).length = 130 by simp [hl_p12.1, hc3_l]]; exact hLay.l17) (by omega)
  rw [he_p13] at hQ13; dsimp only at hQ13
  have hpl_p13 : p13.length = av.a16 + 4 := by have := perm_len_kr_r34 hQ13; have := havRel.h17; omega
  have hCB4 : ∀ w, r4_2.count w + r2_1.count w + r5_5.count w + p13.count w =
      I.c1Hi.count w + I.c3.count w + I.c5Hi.count w + (keptWires K.k17).count w + (keptWires K.k18).count w +
      (keptWires K.k19).count w + (keptWires K.k20).count w + (keptWires K.k21).count w + pool.count w := fun w => by
    have _o1 := hl_p1.2.2.count_eq (a := w); have _o2 := hl_p2.2.2.count_eq (a := w)
    have _o3 := hQ3.count_eq (a := w); have _o4 := hl_p4.2.2.count_eq (a := w); have _o5 := hQ5.count_eq (a := w)
    have _o6 := hl_p6.2.2.count_eq (a := w); have _o7 := hl_p7.2.2.count_eq (a := w); have _o8 := hQ8.count_eq (a := w)
    have _o9 := hl_p9.2.2.count_eq (a := w); have _o10 := hl_p10.2.2.count_eq (a := w); have _o11 := hQ11.count_eq (a := w)
    have _o12 := hl_p12.2.2.count_eq (a := w); have _o13 := hQ13.count_eq (a := w); simp only [List.count_append] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 _o12 _o13 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 _o12 _o13; omega
  -- Run B4 (reuse W4_Toom4_L2.revL2_B4!)
  have hprog_eq :
      q21 ++ q20 ++ q19 ++ q18 ++ q17 ++ q16 ++ ([.X w1] ++ q15b ++ [.X w1]) ++ q14 ++ q13 ++
      [.CX (I.c4.drop 130 |>.headD 0) b131, .CX b131 b132] ++ q12a ++
      [.CX b132 b133] ++ q11 ++ q10 ++ q09 ++ q08 ++ q07 ++
      q06 ++ q05 ++ q04 ++ ([.X w1c] ++ q03b ++ [.X w1c]) ++ q02 ++ q01 =
      (q21 ++ q20 ++ q19 ++ q18 ++ q17) ++
      (q16 ++ ([.X w1] ++ q15b ++ [.X w1]) ++ q14 ++ q13 ++ [.CX (I.c4.drop 130 |>.headD 0) b131, .CX b131 b132] ++ q12a) ++
      ([.CX b132 b133] ++ q11 ++ q10 ++ q09 ++ q08 ++ q07) ++
      (q06 ++ q05 ++ q04 ++ ([.X w1c] ++ q03b ++ [.X w1c]) ++ q02 ++ q01) := by
    simp only [List.append_assoc]
  rw [hprog_eq]
  obtain ⟨mx3, mB1, hr⟩ := run_append2 _ _ m s0; rw [hr]; clear hr
  obtain ⟨mx2, mB2, hr⟩ := run_append2 _ _ mx3 s0; rw [hr]; clear hr
  obtain ⟨mB4, mB3, hr⟩ := run_append2 _ _ mx2 s0; rw [hr]; clear hr
  obtain ⟨sB4, hrB4, hphB4, hvB4_r4, hvB4_r5, hvB4_r2, hzB4, hfrB4⟩ :=
    W4_Toom4_L2.revL2_B4 I.c1Hi I.c3 I.c5Hi K.k17 K.k18 K.k19 K.k20 K.k21 pool
      r4_1 r4_2 r5_1 r5_2 r5_3 r5_4 r5_5 r2_1
      p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 q21 q20 q19 q18 q17
      (nodup_of_count_le_local hnd fun w => by have _o1 := hIw w; have _o2 := hKw w; simp only [List.count_append]; clear * - _o1 _o2; omega)
      hc1_l hc3_l hc5_l av.a17 av.a18 av.a19 av.a20 av.a21
      hLay.l17 hLay.l18 hLay.l19 hLay.l20 hLay.l21 havRel.h19_pos
      hp0_l hpl_p3 hpl_p5 hpl_p10 hpl_p11
      he_p1 he_p2 he_p3 he_p4 he_p5 he_p6 he_p7 he_p8 he_p9 he_p10 he_p11 he_p12 he_p13
      y0r y1 y2 y3 hy0r hy1 hy2 hy3 s0 mB4
      hF_c1 hv_c3 hF_c5 hKb.b17 hKb.b18 hKb.b19 hKb.b20 hKb.b21 hpool0
  rw [hrB4]
  have hfrB4_in : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ I.r0Hi ++ I.r6Hi ++ I.c2 ++ I.c4 ++
      keptWires K.k01 ++ keptWires K.k02 ++ keptWires K.k03 ++ keptWires K.k04 ++ keptWires K.k05 ++ keptWires K.k06 ++
      keptWires K.k07 ++ keptWires K.k08 ++ keptWires K.k09 ++ keptWires K.k10 ++ keptWires K.k11 ++
      keptWires K.k12 ++ keptWires K.k13 ++ keptWires K.k14 ++ keptWires K.k15 ++ keptWires K.k16).count w) →
      ∀ q ∈ sub, sB4.basis q = s0.basis q := fun sub hle q hq =>
    hfrB4 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hIw u; have _o3 := hKw u; simp only [List.count_append] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hq)
  -- Peel pool lengths for B3
  have hl_p14 := grow_perm r5_5 4 p13 (by omega); rw [he_p14] at hl_p14; dsimp only at hl_p14
  have hQ15 := exactMul9KBC_pool_perm r5_6 K.k16 p14
    (nodup_of_count_le_local hnd fun w => by
      have _o1 := hIw w; have _o2 := hKw w; have _o3 := hCB4 w; have _o4 := hl_p14.2.2.count_eq (a := w); simp only [List.count_append] at _o1 _o2 _o3 _o4 ⊢; clear * - _o1 _o2 _o3 _o4; omega)
    (by omega) av.a16 (by rw [show r5_6.length = 133 by omega]; exact hLay.l16) (by omega)
  rw [he_p15] at hQ15; dsimp only at hQ15
  have hpl_p15 : p15.length = av.a15 + 6 := by have := perm_len_kr_r34 hQ15; have := havRel.h16; omega
  have hl_p16 := grow_perm r5_6 1 p15 (by omega); rw [he_p16] at hl_p16; dsimp only at hl_p16
  have hl_p17 := lshiftAlloc_perm r5_7 2 p16 (by omega); rw [he_p17] at hl_p17; dsimp only at hl_p17
  have ha18p := alloc3_perm p17 (by omega); rw [he_p18] at ha18p; dsimp only at ha18p
  have hQ19 := subKBCRev_pool_perm (w1 :: z1 :: z2 :: I.r0Hi) (r5_8.drop 6) K.k15 none none p18
    (nodup_of_count_le_local hnd fun w => by
      have _o1 := hIw w; have _o2 := hKw w; have _o3 := hCB4 w; have _o4 := hl_p14.2.2.count_eq (a := w)
      have _o5 := hQ15.count_eq (a := w); have _o6 := hl_p16.2.2.count_eq (a := w); have _o7 := hl_p17.2.2.count_eq (a := w)
      have _o8 := ha18p.2.count_eq (a := w); have _o9 := W4_Toom4_Sem.count_drop_le r5_8 6 w
      ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9; omega)
    (by simp; omega) (by simp; omega) av.a15 (by rw [show (r5_8.drop 6).length = 130 by simp [hl_p17.1, hl_p16.1, hl_p14.1, hl_p10.1, hl_p9.1, hl_p7.1, hl_p6.1, hl_p4.1, hc5_l]]; exact hLay.l15) (by omega)
  rw [he_p19] at hQ19; dsimp only at hQ19
  have hrel20 := release_perm [w1, z1, z2] p19; rw [he_p20] at hrel20
  have hpl_p20 : p20.length = av.a14 + 1 := by have := perm_len_kr_r34 hQ19; have := havRel.h15; have := hrel20.1; have := ha18p.1; simp only [List.length_cons, List.length_nil] at *; omega
  have ha21p := alloc1_perm p20 (by omega); rw [he_p21] at ha21p; dsimp only at ha21p
  have hQ22 := subKBCRev_pool_perm (y3_0 :: z3 :: I.r6Hi) r5_8 K.k14 none none p21
    (nodup_of_count_le_local hnd fun w => by
      have _o1 := hIw w; have _o2 := hKw w; have _o3 := hCB4 w; have _o4 := hl_p14.2.2.count_eq (a := w)
      have _o5 := hQ15.count_eq (a := w); have _o6 := hl_p16.2.2.count_eq (a := w); have _o7 := hl_p17.2.2.count_eq (a := w)
      have _o8 := ha18p.2.count_eq (a := w); have _o9 := hQ19.count_eq (a := w); have _o10 := hrel20.2.count_eq (a := w)
      have _o11 := ha21p.2.count_eq (a := w); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11; omega)
    (by omega) (by simp; omega) av.a14 (by rw [show r5_8.length = 136 by omega]; exact hLay.l14) (by omega)
  rw [he_p22] at hQ22; dsimp only at hQ22
  have hrel23 := release1_perm z3 p22; rw [he_p23] at hrel23
  have hpl_p23 : p23.length = av.a13 + 1 := by have := perm_len_kr_r34 hQ22; have := havRel.h14; have := hrel23.1; have := ha21p.1; omega
  have hl_p24 := grow_perm I.c2 1 p23 (by omega); rw [he_p24] at hl_p24; dsimp only at hl_p24
  have hQ25 := addKBCRev_pool_perm I.c4 r1_1 K.k13 none none p24
    (nodup_of_count_le_local hnd fun w => by
      have _o1 := hIw w; have _o2 := hKw w; have _o3 := hCB4 w; have _o4 := hl_p14.2.2.count_eq (a := w)
      have _o5 := hQ15.count_eq (a := w); have _o6 := hl_p16.2.2.count_eq (a := w); have _o7 := hl_p17.2.2.count_eq (a := w)
      have _o8 := ha18p.2.count_eq (a := w); have _o9 := hQ19.count_eq (a := w); have _o10 := hrel20.2.count_eq (a := w)
      have _o11 := ha21p.2.count_eq (a := w); have _o12 := hQ22.count_eq (a := w); have _o13 := hrel23.2.count_eq (a := w)
      have _o14 := hl_p24.2.2.count_eq (a := w); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 _o12 _o13 _o14 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 _o12 _o13 _o14; omega)
    (by omega) (by omega) av.a13 (by rw [show r1_1.length = 131 by omega]; exact hLay.l13) (by omega)
  rw [he_p25] at hQ25; dsimp only at hQ25
  have hpl_p25 : p25.length = av.a12 + 2 := by have := perm_len_kr_r34 hQ25; have := havRel.h13; omega
  have ha26p := alloc2_perm p25 (by omega); rw [he_p26] at ha26p; dsimp only at ha26p
  have hQ27 := exactMul3KBC_pool_perm (I.c4 ++ [b131]) K.k12 p26
    (nodup_of_count_le_local hnd fun w => by
      have _o1 := hIw w; have _o2 := hKw w; have _o3 := hCB4 w; have _o4 := hl_p14.2.2.count_eq (a := w)
      have _o5 := hQ15.count_eq (a := w); have _o6 := hl_p16.2.2.count_eq (a := w); have _o7 := hl_p17.2.2.count_eq (a := w)
      have _o8 := ha18p.2.count_eq (a := w); have _o9 := hQ19.count_eq (a := w); have _o10 := hrel20.2.count_eq (a := w)
      have _o11 := ha21p.2.count_eq (a := w); have _o12 := hQ22.count_eq (a := w); have _o13 := hrel23.2.count_eq (a := w)
      have _o14 := hl_p24.2.2.count_eq (a := w); have _o15 := hQ25.count_eq (a := w); have _o16 := ha26p.2.2.count_eq (a := w)
      ; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 _o12 _o13 _o14 _o15 _o16 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 _o12 _o13 _o14 _o15 _o16; omega)
    (by simp; omega) av.a12 (by rw [show (I.c4 ++ [b131]).length = 132 by simp [hc4_l]]; exact hLay.l12) (by omega)
  rw [he_p27] at hQ27; dsimp only at hQ27
  have hpl_p27 : p27.length = av.a11 + 2 := by have := perm_len_kr_r34 hQ27; have := havRel.h12; omega
  -- Run B3
  obtain ⟨sB3, hrB3, hphB3, hvB3_r3, hbB3_132, hvB3_r1, hvB3_r5, hzB3, hl_r3_132, hl_r1_1, hl_r5_8, hCB3, hfrB3⟩ :=
    revR34_B3 y3_0 I.r0Hi I.r6Hi I.c4 I.c2 r5_5 K.k12 K.k13 K.k14 K.k15 K.k16 p13
      r5_6 r5_7 r5_8 r1_1 w1 z1 z2 z3 b131 b132
      p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27
      q16 q15b q14 q13 q12a
      (nodup_of_count_le_local hnd fun w => by have _o1 := hIw w; have _o2 := hKw w; have _o3 := hCB4 w; simp only [List.count_append]; clear * - _o1 _o2 _o3; omega)
      hr0_l hr6_l hc4_l hc2_l (by omega)
      av.a11 av.a12 av.a13 av.a14 av.a15 av.a16
      hLay.l12 hLay.l13 hLay.l14 hLay.l15 hLay.l16
      hpl_p13 hpl_p15 hpl_p20 hpl_p23 hpl_p25 hpl_p27
      he_p14 he_p15 he_p16 he_p17 he_p18 he_p19 he_p20 he_p21 he_p22 he_p23 he_p24 he_p25 he_p26 he_p27
      y0r y1 y2 y3 hy0r hy1 hy2 hy3 sB4 mB3
      (by rw [hfrB4_in [y3_0] (fun u => by simp only [List.count_append]; clear * -; omega) y3_0 (by simp), hy3_0])
      ((regValue_congr I.r0Hi _ _ (hfrB4_in I.r0Hi (fun u => by simp only [List.count_append]; clear * -; omega))).trans hv0)
      ((regValue_congr I.r6Hi _ _ (hfrB4_in I.r6Hi (fun u => by simp only [List.count_append]; clear * -; omega))).trans hv6)
      ((regValue_congr I.c4 _ _ (hfrB4_in I.c4 (fun u => by simp only [List.count_append]; clear * -; omega))).trans hv_c4)
      (by rw [hfrB4_in I.c4 (fun u => by simp only [List.count_append]; clear * -; omega) _ (headD_drop_mem I.c4 130 (by omega)), hb130])
      ((regValue_congr I.c2 _ _ (hfrB4_in I.c2 (fun u => by simp only [List.count_append]; clear * -; omega))).trans hv_c2)
      hvB4_r5
      (hKb.b12.congr (fun q hq => (hfrB4_in _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).symm))
      (hKb.b13.congr (hfrB4_in _ (fun u => by simp only [List.count_append]; clear * -; omega)))
      (hKb.b14.congr (hfrB4_in _ (fun u => by simp only [List.count_append]; clear * -; omega)))
      (hKb.b15.congr (hfrB4_in _ (fun u => by simp only [List.count_append]; clear * -; omega)))
      (hKb.b16.congr (fun q hq => (hfrB4_in _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).symm))
      hzB4
  rw [hrB3]
  have hfrB30 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ I.r0Hi ++ I.r6Hi ++ r4_2 ++ r2_1 ++
      keptWires K.k01 ++ keptWires K.k02 ++ keptWires K.k03 ++ keptWires K.k04 ++ keptWires K.k05 ++ keptWires K.k06 ++
      keptWires K.k07 ++ keptWires K.k08 ++ keptWires K.k09 ++ keptWires K.k10 ++ keptWires K.k11).count w) →
      ∀ q ∈ sub, sB3.basis q = sB4.basis q := fun sub hle q hq =>
    hfrB3 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hIw u; have _o3 := hKw u; have _o4 := hCB4 u; simp only [List.count_append] at _o1 _o2 _o3 _o4 ⊢; clear * - _o1 _o2 _o3 _o4; omega) hq)
  -- Peel pool lengths for B2
  have ha28p := alloc1_perm p27 (by omega); rw [he_p28] at ha28p; dsimp only at ha28p
  have hl_p29 := lshiftAlloc_perm (I.c4 ++ [b131] ++ [b132, b133]) 1 p28 (by omega); rw [he_p29] at hl_p29; dsimp only at hl_p29
  have hl_r3_135 : r3_135.length = 135 := by simp [hl_p29.1, hc4_l]
  have hQ30 := addKBCRev_pool_perm r4_2 r3_135 K.k11 none none p29
    (nodup_of_count_le_local hnd fun w => by
      have _o1 := hIw w; have _o2 := hKw w; have _o3 := hCB4 w; have _o4 := hCB3 w
      have _o5 := ha28p.2.count_eq (a := w); have _o6 := hl_p29.2.2.count_eq (a := w)
      ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6; omega)
    (by omega) (by omega) av.a11 (by rw [show r3_135.length = 135 by simp [hl_p29.1, hc4_l]]; exact hLay.l11) (by omega)
  rw [he_p30] at hQ30; dsimp only at hQ30
  have hl_p31 := rshiftRelease_perm r3_135 1 p30 (by omega); rw [he_p31] at hl_p31; dsimp only at hl_p31
  have hl_r3_134b : r3_134b.length = 134 := by omega
  have hpl_p31 : p31.length = av.a10 := by have := perm_len_kr_r34 hQ30; have := havRel.h11; have := hl_p31.2.1; have := hl_p29.2.1; have := ha28p.1; omega
  have hQ32 := subKBCRev_pool_perm r3_134b (r5_8.drop 2) K.k10 none none p31
    (nodup_of_count_le_local hnd fun w => by
      have _o1 := hIw w; have _o2 := hKw w; have _o3 := hCB4 w; have _o4 := hCB3 w
      have _o5 := ha28p.2.count_eq (a := w); have _o6 := hl_p29.2.2.count_eq (a := w); have _o7 := hQ30.count_eq (a := w)
      have _o8 := hl_p31.2.2.count_eq (a := w); have _o9 := W4_Toom4_Sem.count_drop_le r5_8 2 w
      ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9; omega)
    (by simp; omega) (by simp; omega) av.a10 (by rw [show (r5_8.drop 2).length = 134 by simp [hl_r5_8]]; exact hLay.l10) (by omega)
  rw [he_p32] at hQ32; dsimp only at hQ32
  have hpl_p32 : p32.length = av.a09 + 2 := by have := perm_len_kr_r34 hQ32; have := havRel.h10; omega
  have hl_p33 := lshiftAlloc_perm r3_134b 2 p32 (by omega); rw [he_p33] at hl_p33; dsimp only at hl_p33
  have hl_r3_136_l : r3_136.length = 136 := by omega
  have hQ36 := addKBCRev_pool_perm I.r0Hi (r3_136.drop 3) K.k09 none none p33
    (nodup_of_count_le_local hnd fun w => by
      have _o1 := hIw w; have _o2 := hKw w; have _o3 := hCB4 w; have _o4 := hCB3 w
      have _o5 := ha28p.2.count_eq (a := w); have _o6 := hl_p29.2.2.count_eq (a := w); have _o7 := hQ30.count_eq (a := w)
      have _o8 := hl_p31.2.2.count_eq (a := w); have _o9 := hQ32.count_eq (a := w); have _o10 := hl_p33.2.2.count_eq (a := w)
      have _o11 := W4_Toom4_Sem.count_drop_le r3_136 3 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11; omega)
    (by simp; omega) (by simp; omega) av.a09 (by rw [show (r3_136.drop 3).length = 133 by simp [hl_p33.1, hl_p31.1, hl_p29.1, hc4_l]]; exact hLay.l09) (by omega)
  rw [he_p36] at hQ36; dsimp only at hQ36
  have hpl_p36 : p36.length = av.a08 + 1 := by have := perm_len_kr_r34 hQ36; have := havRel.h09; omega
  have ha37p := alloc1_perm p36 (by omega); rw [he_p37] at ha37p; dsimp only at ha37p
  have hQ38 := addKBCRev_pool_perm (y3_0 :: z6 :: I.r6Hi) (r3_136.drop 6) K.k08 none none p37
    (nodup_of_count_le_local hnd fun w => by
      have _o1 := hIw w; have _o2 := hKw w; have _o3 := hCB4 w; have _o4 := hCB3 w
      have _o5 := ha28p.2.count_eq (a := w); have _o6 := hl_p29.2.2.count_eq (a := w); have _o7 := hQ30.count_eq (a := w)
      have _o8 := hl_p31.2.2.count_eq (a := w); have _o9 := hQ32.count_eq (a := w); have _o10 := hl_p33.2.2.count_eq (a := w)
      have _o11 := hQ36.count_eq (a := w); have _o12 := ha37p.2.count_eq (a := w); have _o13 := W4_Toom4_Sem.count_drop_le r3_136 6 w
      ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 _o12 _o13 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 _o12 _o13; omega)
    (by simp; omega) (by simp; omega) av.a08 (by rw [show (r3_136.drop 6).length = 130 by simp [hl_p33.1, hl_p31.1, hl_p29.1, hc4_l]]; exact hLay.l08) (by omega)
  rw [he_p38] at hQ38; dsimp only at hQ38
  have hrel39 := release1_perm z6 p38; rw [he_p39] at hrel39
  have hpl_p39 : p39.length = av.a07 := by have := perm_len_kr_r34 hQ38; have := havRel.h08; have := hrel39.1; have := ha37p.1; omega
  have hQ40 := addKBCRev_pool_perm r1_1 (r3_136.drop 2) K.k07 none none p39
    (nodup_of_count_le_local hnd fun w => by
      have _o1 := hIw w; have _o2 := hKw w; have _o3 := hCB4 w; have _o4 := hCB3 w
      have _o5 := ha28p.2.count_eq (a := w); have _o6 := hl_p29.2.2.count_eq (a := w); have _o7 := hQ30.count_eq (a := w)
      have _o8 := hl_p31.2.2.count_eq (a := w); have _o9 := hQ32.count_eq (a := w); have _o10 := hl_p33.2.2.count_eq (a := w)
      have _o11 := hQ36.count_eq (a := w); have _o12 := ha37p.2.count_eq (a := w); have _o13 := hQ38.count_eq (a := w)
      have _o14 := hrel39.2.count_eq (a := w); have _o15 := W4_Toom4_Sem.count_drop_le r3_136 2 w
      ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 _o12 _o13 _o14 _o15 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 _o12 _o13 _o14 _o15; omega)
    (by simp; omega) (by simp; omega) av.a07 (by rw [show (r3_136.drop 2).length = 134 by simp [hl_p33.1, hl_p31.1, hl_p29.1, hc4_l]]; exact hLay.l07) (by omega)
  rw [he_p40] at hQ40; dsimp only at hQ40
  have hpl_p40 : p40.length = av.a06 + 1 := by have := perm_len_kr_r34 hQ40; have := havRel.h07; omega
  -- Run B2
  obtain ⟨sB2, hrB2, hphB2, hvB2_r3, hvB2_r5, hzB2, hl_r3_136, hCB2, hfrB2⟩ :=
    revR34_B2 y3_0 I.r0Hi I.r6Hi (I.c4 ++ [b131]) b132 r1_1 r4_2 r5_8
      K.k07 K.k08 K.k09 K.k10 K.k11 p27 b133 z6 r3_135 r3_134b r3_136
      p28 p29 p30 p31 p32 p33 p36 p37 p38 p39 p40 q11 q10 q09 q08 q07
      (nodup_of_count_le_local hnd fun w => by have _o1 := hIw w; have _o2 := hKw w; have _o3 := hCB4 w; have _o4 := hCB3 w; simp only [List.count_append] at _o1 _o2 _o3 _o4 ⊢; clear * - _o1 _o2 _o3 _o4; omega)
      hr0_l hr6_l hl_r3_132 hl_r1_1 (by omega) hl_r5_8
      av.a06 av.a07 av.a08 av.a09 av.a10 av.a11
      hLay.l07 hLay.l08 hLay.l09 hLay.l10 hLay.l11
      hpl_p27 hpl_p31 hpl_p32 hpl_p36 hpl_p39 hpl_p40
      he_p28 he_p29 he_p30 he_p31 he_p32 he_p33 he_p36 he_p37 he_p38 he_p39 he_p40
      y0r y1 y2 y3 hy0r hy1 hy2 hy3 sB3 mB2
      (by rw [hfrB30 [y3_0] (fun u => by simp only [List.count_append]; clear * -; omega) y3_0 (by simp),
              hfrB4_in [y3_0] (fun u => by simp only [List.count_append]; clear * -; omega) y3_0 (by simp), hy3_0])
      ((regValue_congr I.r0Hi _ _ (fun q hq =>
        (hfrB30 I.r0Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
        (hfrB4_in I.r0Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq))).trans hv0)
      ((regValue_congr I.r6Hi _ _ (fun q hq =>
        (hfrB30 I.r6Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
        (hfrB4_in I.r6Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq))).trans hv6)
      hvB3_r3 hbB3_132 hvB3_r1
      ((regValue_congr r4_2 _ _ (hfrB30 r4_2 (fun u => by simp only [List.count_append]; clear * -; omega))).trans hvB4_r4)
      hvB3_r5
      (hKb.b07.congr (fun q hq => (hfrB30 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq)))
      (hKb.b08.congr (fun q hq => (hfrB30 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq)))
      (hKb.b09.congr (fun q hq => (hfrB30 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq)))
      (hKb.b10.congr (fun q hq => (hfrB30 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq)))
      (hKb.b11.congr (fun q hq => (hfrB30 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq)))
      hzB3
  rw [hrB2]
  have hfrB20 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ I.r0Hi ++ I.r6Hi ++ r1_1 ++ r2_1 ++ r4_2 ++
      keptWires K.k01 ++ keptWires K.k02 ++ keptWires K.k03 ++ keptWires K.k04 ++ keptWires K.k05 ++ keptWires K.k06).count w) →
      ∀ q ∈ sub, sB2.basis q = sB3.basis q := fun sub hle q hq =>
    hfrB2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hIw u; have _o3 := hKw u; have _o4 := hCB4 u; have _o5 := hCB3 u; simp only [List.count_append] at _o1 _o2 _o3 _o4 _o5 ⊢; clear * - _o1 _o2 _o3 _o4 _o5; omega) hq)
  -- Peel pool lengths for B1
  have hl_p41 := grow_perm r1_1 1 p40 (by omega); rw [he_p41] at hl_p41; dsimp only at hl_p41
  have hQ42 := subKBCRev_pool_perm r2_1 r1 K.k06 none none p41
    (nodup_of_count_le_local hnd fun w => by
      have _o1 := hIw w; have _o2 := hKw w; have _o3 := hCB4 w; have _o4 := hCB3 w; have _o5 := hCB2 w
      have _o6 := hl_p41.2.2.count_eq (a := w); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6; omega)
    (by omega) (by omega) av.a06 (by rw [show r1.length = 132 by omega]; exact hLay.l06) (by omega)
  rw [he_p42] at hQ42; dsimp only at hQ42
  have hpl_p42 : p42.length = av.a05 := by have := perm_len_kr_r34 hQ42; have := havRel.h06; have := hl_p41.2.1; omega
  have hQ43 := subKBCRev_pool_perm r1 (r5_8.drop 4) K.k05 none none p42
    (nodup_of_count_le_local hnd fun w => by
      have _o1 := hIw w; have _o2 := hKw w; have _o3 := hCB4 w; have _o4 := hCB3 w; have _o5 := hCB2 w
      have _o6 := hl_p41.2.2.count_eq (a := w); have _o7 := hQ42.count_eq (a := w); have _o8 := W4_Toom4_Sem.count_drop_le r5_8 4 w
      ; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8; omega)
    (by simp; omega) (by simp; omega) av.a05 (by rw [show (r5_8.drop 4).length = 132 by simp [hl_r5_8]]; exact hLay.l05) (by omega)
  rw [he_p43] at hQ43; dsimp only at hQ43
  have hpl_p43 : p43.length = av.a04 + 1 := by have := perm_len_kr_r34 hQ43; have := havRel.h05; omega
  have ha44p := alloc1_perm p43 (by omega); rw [he_p44] at ha44p; dsimp only at ha44p
  have hQ45 := subKBCRev_pool_perm (y3_0 :: z7 :: I.r6Hi) r1 K.k04 none none p44
    (nodup_of_count_le_local hnd fun w => by
      have _o1 := hIw w; have _o2 := hKw w; have _o3 := hCB4 w; have _o4 := hCB3 w; have _o5 := hCB2 w
      have _o6 := hl_p41.2.2.count_eq (a := w); have _o7 := hQ42.count_eq (a := w); have _o8 := hQ43.count_eq (a := w)
      have _o9 := ha44p.2.count_eq (a := w); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9; omega)
    (by omega) (by simp; omega) av.a04 (by rw [show r1.length = 132 by omega]; exact hLay.l04) (by omega)
  rw [he_p45] at hQ45; dsimp only at hQ45
  have hrel46 := release1_perm z7 p45; rw [he_p46] at hrel46
  have hpl_p46 : p46.length = av.a03 + 3 := by have := perm_len_kr_r34 hQ45; have := havRel.h04; have := hrel46.1; have := ha44p.1; omega
  have ha47p := alloc3_perm p46 (by omega); rw [he_p47] at ha47p; dsimp only at ha47p
  have hQ48 := subKBCRev_pool_perm (w1c :: z8 :: z9 :: I.r0Hi) r1 K.k03 none none p47
    (nodup_of_count_le_local hnd fun w => by
      have _o1 := hIw w; have _o2 := hKw w; have _o3 := hCB4 w; have _o4 := hCB3 w; have _o5 := hCB2 w
      have _o6 := hl_p41.2.2.count_eq (a := w); have _o7 := hQ42.count_eq (a := w); have _o8 := hQ43.count_eq (a := w)
      have _o9 := ha44p.2.count_eq (a := w); have _o10 := hQ45.count_eq (a := w); have _o11 := hrel46.2.count_eq (a := w)
      have _o12 := ha47p.2.count_eq (a := w); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 _o12 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9 _o10 _o11 _o12; omega)
    (by omega) (by simp; omega) av.a03 (by rw [show r1.length = 132 by omega]; exact hLay.l03) (by omega)
  rw [he_p48] at hQ48; dsimp only at hQ48
  have hrel49 := release_perm [w1c, z8, z9] p48; rw [he_p49] at hrel49
  have hpl_p49 : p49.length = av.a02 := by have := perm_len_kr_r34 hQ48; have := havRel.h03; have := hrel49.1; have := ha47p.1; simp only [List.length_cons, List.length_nil] at *; omega
  have hQ51 := subKBCRev_pool_perm (r3_136.drop 3) r4_2.tail K.k02 none none p49
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w; have := hCB2 w
      have := hl_p41.2.2.count_eq (a := w); have := hQ42.count_eq (a := w); have := hQ43.count_eq (a := w)
      have := ha44p.2.count_eq (a := w); have := hQ45.count_eq (a := w); have := hrel46.2.count_eq (a := w)
      have := ha47p.2.count_eq (a := w); have := hQ48.count_eq (a := w); have := hrel49.2.count_eq (a := w)
      have := W4_Toom4_Sem.count_drop_le r3_136 3 w; have htail : ∀ u, r4_2.tail.count u ≤ r4_2.count u := fun u => by
        rcases r4_2 with _ | ⟨a, t⟩ <;> (simp only [List.tail_nil, List.tail_cons, List.count_cons]; omega)
      have := htail w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by simp; omega) (by simp; omega) av.a02 (by rw [show r4_2.tail.length = 133 by simp [List.length_tail]; omega]; exact hLay.l02) (by omega)
  rw [he_p51] at hQ51; dsimp only at hQ51
  have hpl_p51 : p51.length = av.a01 + 2 := by have := perm_len_kr_r34 hQ51; have := havRel.h02; omega
  have ha52p := alloc1_perm p51 (by omega); rw [he_p52] at ha52p; dsimp only at ha52p
  have hl_p53 := lshiftAlloc_perm r2_1 1 p52 (by omega); rw [he_p53] at hl_p53; dsimp only at hl_p53
  have hQ54 := rsubKBCRev_pool_perm r1 r2_2 K.k01 p53
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w; have := hCB2 w
      have := hl_p41.2.2.count_eq (a := w); have := hQ42.count_eq (a := w); have := hQ43.count_eq (a := w)
      have := ha44p.2.count_eq (a := w); have := hQ45.count_eq (a := w); have := hrel46.2.count_eq (a := w)
      have := ha47p.2.count_eq (a := w); have := hQ48.count_eq (a := w); have := hrel49.2.count_eq (a := w)
      have := hQ51.count_eq (a := w); have := ha52p.2.count_eq (a := w); have := hl_p53.2.2.count_eq (a := w)
      have htail : ∀ u, r4_2.tail.count u ≤ r4_2.count u := fun u => by
        rcases r4_2 with _ | ⟨a, t⟩ <;> (simp only [List.tail_nil, List.tail_cons, List.count_cons]; omega)
      have := htail w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) (av.a01 - 1) (by rw [show r2_2.length = 132 by omega]; exact hLay.l01) (by have := havRel.h01_pos; omega)
  rw [he_p54] at hQ54; dsimp only at hQ54
  have hpl_p54 : p54.length = (av.a01 + K.k01.length + 2) - 2 := by
    have := perm_len_kr_r34 hQ54; have := hl_p53.2.1; have := ha52p.1; omega
  have h_hav0_ge : 2 ≤ av.a01 + K.k01.length + 2 := Nat.le_add_left 2 _
  -- Run B1
  obtain ⟨sB1, hrB1, hphB1, hvB1_r1, hvB1_r2, hvB1_r3, hvB1_r4, hvB1_r5, hzB1, hl_r1, hl_r2_orig, hl_r4_orig, hCB1, hfrB1⟩ :=
    revR34_B1 y3_0 I.r0Hi I.r6Hi r1_1 r2_1 r3_136 r4_2 r5_8
      K.k01 K.k02 K.k03 K.k04 K.k05 K.k06 p40 r1 r2_2 r2_orig z7 w1c z8 z9 r4_2w
      p41 p42 p43 p44 p45 p46 p47 p48 p49 p51 p52 p53 p54 p55 q06 q05 q04 q03b q02 q01
      (nodup_of_count_le_local hnd fun w => by have _o1 := hIw w; have _o2 := hKw w; have _o3 := hCB4 w; have _o4 := hCB3 w; have _o5 := hCB2 w; simp only [List.count_append] at _o1 _o2 _o3 _o4 _o5 ⊢; clear * - _o1 _o2 _o3 _o4 _o5; omega)
      hr0_l hr6_l hl_r1_1 (by omega) hl_r3_136 (by omega) hl_r5_8
      (av.a01 + K.k01.length + 2) av.a01 av.a02 av.a03 av.a04 av.a05 av.a06
      hLay.l01 havRel.h01_pos hLay.l02 hLay.l03 hLay.l04 hLay.l05 hLay.l06
      hpl_p40 hpl_p42 hpl_p43 hpl_p46 hpl_p49 hpl_p51 hpl_p54 h_hav0_ge
      he_p41 he_p42 he_p43 he_p44 he_p45 he_p46 he_p47 he_p48 he_p49 he_p51 he_p52 he_p53 he_p54 he_p55
      y0r y1 y2 y3 hy0r hy1 hy2 hy3 sB2 mB1
      (by rw [hfrB20 [y3_0] (fun u => by simp only [List.count_append]; clear * -; omega) y3_0 (by simp),
              hfrB30 [y3_0] (fun u => by simp only [List.count_append]; clear * -; omega) y3_0 (by simp),
              hfrB4_in [y3_0] (fun u => by simp only [List.count_append]; clear * -; omega) y3_0 (by simp), hy3_0])
      ((regValue_congr I.r0Hi _ _ (fun q hq =>
        (hfrB20 I.r0Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
        ((hfrB30 I.r0Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
         (hfrB4_in I.r0Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq)))).trans hv0)
      ((regValue_congr I.r6Hi _ _ (fun q hq =>
        (hfrB20 I.r6Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
        ((hfrB30 I.r6Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
         (hfrB4_in I.r6Hi (fun u => by simp only [List.count_append]; clear * -; omega) q hq)))).trans hv6)
      ((regValue_congr r1_1 _ _ (hfrB20 r1_1 (fun u => by simp only [List.count_append]; clear * -; omega))).trans hvB3_r1)
      ((regValue_congr r2_1 _ _ (fun q hq =>
        (hfrB20 r2_1 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
        (hfrB30 r2_1 (fun u => by simp only [List.count_append]; clear * -; omega) q hq))).trans hvB4_r2)
      hvB2_r3
      ((regValue_congr r4_2 _ _ (fun q hq =>
        (hfrB20 r4_2 (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans
        (hfrB30 r4_2 (fun u => by simp only [List.count_append]; clear * -; omega) q hq))).trans hvB4_r4)
      hvB2_r5
      (hKb.b01.congr (fun q hq => (hfrB20 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans ((hfrB30 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq))))
      (hKb.b02.congr (fun q hq => (hfrB20 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans ((hfrB30 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq))))
      (hKb.b03.congr (fun q hq => (hfrB20 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans ((hfrB30 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq))))
      (hKb.b04.congr (fun q hq => (hfrB20 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans ((hfrB30 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq))))
      (hKb.b05.congr (fun q hq => (hfrB20 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans ((hfrB30 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq))))
      (hKb.b06.congr (fun q hq => (hfrB20 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans ((hfrB30 _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; clear * -; omega) q hq))))
      hzB2
  rw [hrB1]
  have hfrB10 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ I.r0Hi ++ I.r6Hi).count w) →
      ∀ q ∈ sub, sB1.basis q = s0.basis q := fun sub hle q hq =>
    (hfrB1 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hle u; have _o2 := hIw u; have _o3 := hKw u; have _o4 := hCB4 u; have _o5 := hCB3 u; have _o6 := hCB2 u; simp only [List.count_append] at _o1 _o2 _o3 _o4 _o5 _o6 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6; omega) hq)).trans
    ((hfrB20 sub (fun u => by have _o1 := hle u; simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) q hq).trans
    ((hfrB30 sub (fun u => by have _o1 := hle u; simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) q hq).trans
     (hfrB4_in sub (fun u => by have _o1 := hle u; simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) q hq)))
  refine ⟨⟨hr0_l, hl_r1, hl_r2_orig, hl_r3_136, hl_r4_orig, hl_r5_8, hr6_l⟩,
    List.perm_iff_count.mpr (fun w => by
      simp only [W4_Toom4_Sem7a.leafRegsWires, W4_Toom4_Sem7a.interpRegsWires, interpKeptWiresR34, List.count_append]
      have _o1 := hCB4 w; have _o2 := hCB3 w; have _o3 := hCB2 w; have _o4 := hCB1 w; clear * - _o1 _o2 _o3 _o4; omega),
    by rw [hphB1, hphB2, hphB3, hphB4],
    ⟨(regValue_congr I.r0Hi _ _ (hfrB10 I.r0Hi (fun u => by simp only [List.count_append]; clear * -; omega))).trans hv0,
     hvB1_r1, hvB1_r2, hvB1_r3, hvB1_r4, hvB1_r5,
     (regValue_congr I.r6Hi _ _ (hfrB10 I.r6Hi (fun u => by simp only [List.count_append]; clear * -; omega))).trans hv6⟩,
    hzB1,
    fun q hq => by
      have hq4 : q ∉ I.c1Hi ++ I.c3 ++ I.c5Hi ++ keptWires K.k17 ++ keptWires K.k18 ++ keptWires K.k19 ++ keptWires K.k20 ++ keptWires K.k21 ++ pool :=
        fun hm => hq (count_mem_of_le (fun u => by have _o1 := hIw u; have _o2 := hKw u; simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hm)
      have hq3 : q ∉ I.c4 ++ I.c2 ++ r5_5 ++ keptWires K.k12 ++ keptWires K.k13 ++ keptWires K.k14 ++ keptWires K.k15 ++ keptWires K.k16 ++ p13 :=
        fun hm => hq (count_mem_of_le (fun u => by have _o1 := hIw u; have _o2 := hKw u; have _o3 := hCB4 u; simp only [List.count_append] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega) hm)
      have hq2 : q ∉ (I.c4 ++ [b131]) ++ [b132] ++ r5_8 ++ keptWires K.k07 ++ keptWires K.k08 ++ keptWires K.k09 ++ keptWires K.k10 ++ keptWires K.k11 ++ p27 :=
        fun hm => hq (count_mem_of_le (fun u => by have _o1 := hIw u; have _o2 := hKw u; have _o3 := hCB4 u; have _o4 := hCB3 u; simp only [List.count_append] at _o1 _o2 _o3 _o4 ⊢; clear * - _o1 _o2 _o3 _o4; omega) hm)
      have hq1 : q ∉ r1_1 ++ r2_1 ++ r4_2 ++ r5_8 ++ keptWires K.k01 ++ keptWires K.k02 ++ keptWires K.k03 ++ keptWires K.k04 ++ keptWires K.k05 ++ keptWires K.k06 ++ p40 :=
        fun hm => hq (count_mem_of_le (fun u => by have _o1 := hIw u; have _o2 := hKw u; have _o3 := hCB4 u; have _o4 := hCB3 u; have _o5 := hCB2 u; simp only [List.count_append] at _o1 _o2 _o3 _o4 _o5 ⊢; clear * - _o1 _o2 _o3 _o4 _o5; omega) hm)
      rw [hfrB1 q hq1, hfrB2 q hq2, hfrB3 q hq3, hfrB4 q hq4]⟩

end InterpR34Sem

end ECDSAAdd.Entrant.OptSquareR34

end Consolidated_OptSquareR34Part8

-- ===== Consolidated OptSquareR34 =====


/-!
# `OptSquareCFull`: Standalone Lever `C-Full` (`routed0` + Fused `W_lo += C` Cascade + Reordered F1 + `ov512`-Fused F2)

Pure algebraic/structural proofs with ZERO new `decide +kernel`, keeping `Entrant/` at 20 modules
and `leanchecker` replay strictly faster than `HEAD`.
-/

-- ===== Section 1: `routed0` (`k = 0` specialized entry reflection, 509 T, 513 M) =====
section Consolidated_OptSquareCFull_Routed0

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000
set_option exponentiation.threshold 512
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OptSquareCFull

open ECDSAAdd Challenge ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic
open NativeFirstDirect RecordedQuantum
open MappedCompressed CompressedAllocation DirectSkywalk
open E1QubitPlacement E1Reflected E1ReflectedPlacement
open StairSquareHolesCore StairSiteAvoidance

def par0 (w : Nat → Wire) : Program :=
  [.CX (w 770) (w 1028), .CX (w 1028) (w 770)]

def loadK0 (w : Nat → Wire) : Program :=
  xorConstant (hR w) (c1 0) ++ maskedConstant (w 1028) (hR w) (cp 0)

def merged0 (w : Nat → Wire) : Program :=
  (par0 w ++ rotateRight (kR w) ++ notRegister (kR w)) ++
  loadK0 w ++ E1WholeKAdd52Research.flagKAdd52 w ++ loadK0 w ++
  copyRegister none (wireBlock w 770 257) (hpR w) ++
  hAddT w ++ [.CX (w 1028) (w 0), .X (w 0)]

def mS0 (w : Nat → Wire) : List Wire :=
  wireBlock w 0 258 ++ wireBlock w 770 259 ++ wireBlock w 1540 258

set_option exponentiation.threshold 512 in
theorem tk0_eq (G par : Bool) :
    tk 0 G false par = c1 0 ^^^ (if par then cp 0 else 0) := by
  cases G <;> cases par <;> decide

theorem x0_zero_eq (G par : Bool) : E1Reflected.x0 0 G false par = par := by
  cases G <;> cases par <;> decide

theorem stepPar0 (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup) (b0 : BasisState) (X : Nat) :
    Triple (MF w b0 0 X 0 false false false false) (par0 w)
      (MF w b0 0 (2 * (X / 2)) 0 (decide (X % 2 = 1)) false false false) := by
  have e1 : w 770 ≠ w 1028 := w_ne w hn _ _ (by omega) (by omega) (by omega)
  have e3 : w 1028 ≠ w 770 := e1.symm
  have xs : X = 2 * (X / 2) + (decide (X % 2 = 1)).toNat := by
    rcases Nat.mod_two_eq_zero_or_one X with hx | hx <;> simp [hx] <;> omega
  apply Triple.conseq (fun s h => by rw [xs] at h; exact h) ?_ (fun s h => h)
  have t := (stepParCX w hn b0 0 _ 0 false false false false (w 770) (decide (X % 2 = 1)) e1
    (fun s h => by have := low_bit w hn b0 _ _ _ _ _ _ _ s h; rw [this]; simp; omega)).seq
    (stepLowCX w hn b0 0 (X / 2) 0 (decide (X % 2 = 1)) _ false false false (w 1028) _ e3
      (fun s h => h.2.2.2.1))
  unfold par0
  rw [show ([.CX (w 770) (w 1028), .CX (w 1028) (w 770)] : Program) =
    [.CX (w 770) (w 1028)] ++ [.CX (w 1028) (w 770)] from rfl]
  apply Triple.conseq (fun _ h => h) t
  intro s h
  have hc : (decide (X % 2 = 1) ^^ (false ^^ decide (X % 2 = 1))) = false := by
    cases decide (X % 2 = 1) <;> rfl
  rw [hc, Bool.false_xor] at h
  exact h

theorem stepLoadK0 (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (b0 : BasisState) (H X T : Nat) (par : Bool) :
    Triple (MF w b0 H X T par false false false) (loadK0 w)
      (MF w b0 (H ^^^ (c1 0 ^^^ (if par then cp 0 else 0))) X T par false false false) := by
  have h1028 : w 1028 ∉ hR w := nb w hn 1028 0 258 (by omega) (by omega) (by omega)
  have t := (stepXorH w hn b0 H X T par false false false (c1 0) (c1_lt 0)).seq
    (stepMaskH w hn b0 _ X T par false false false (w 1028) par h1028
      (fun s h => h.2.2.2.1) (cp 0) (cp_lt 0))
  unfold loadK0
  apply Triple.conseq (fun _ h => h) t
  intro s h
  simpa only [Nat.xor_assoc] using h

theorem merged0_triple (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup)
    (b0 : BasisState) (X : Nat) (hX : X < p)
    (hac : ∀ q ∈ aC w, b0 q = false) (h1797 : b0 (w 1797) = false) :
    let dx := (p - 1 - X) % p
    let par := decide (dx % 2 = 1)
    let K := (dx / 2 + kConstant false par) % 2 ^ 258
    let H := (K % 2 ^ 257 + delta par) % 2 ^ 257
    Triple (MF w b0 0 X 0 false false false false) (merged0 w)
      (MF w b0 (2 * H + (!par).toNat) K 0 par false false false) := by
  intro dx par K H
  have h0lt : 0 < p := by rw [E1Reflected.p_val]; decide
  obtain ⟨a1, a2, a3, _, _⟩ := arith 0 X h0lt hX false
  have hf : decide (X < (if false then (0 : Nat) else 0)) = false := by simp
  have hdx_eq : (p - 1 - X + (if false then (0 : Nat) else 0)) % p = dx := by simp [dx]
  simp only [hf, hdx_eq] at a1 a2 a3
  have hpar : decide (X % 2 = 1) = par := a1.trans (x0_zero_eq false par)
  have htk : c1 0 ^^^ (if par then cp 0 else 0) = tk 0 false false par := (tk0_eq false par).symm
  have s2 := stepPar0 w hn b0 X
  rw [hpar] at s2
  have s3 := stepRot w hn b0 X par false false false
  have s3n := stepNotK w hn b0 0 (X / 2) 0 par false false false
  have s5 := stepLoadK0 w hn b0 0 (2 ^ 258 - 1 - X / 2) 0 par
  rw [Nat.zero_xor, htk] at s5
  have hdx : dx < p := Nat.mod_lt _ h0lt
  have hK : (tk 0 false false par + (2 ^ 258 - 1 - X / 2)) % 2 ^ 258 = K := by
    rw [Nat.add_comm]; exact a2
  have hWord : (tk 0 false false par + (2 ^ 258 - 1 - X / 2)) % 2 ^ 258 =
      E1CallerValueFactsResearch.Kword dx par := by
    simpa only [K, E1CallerValueFactsResearch.Kword] using hK
  have s6 := Tail52.stepKAddFlag52 w hn b0 (tk 0 false false par) (2 ^ 258 - 1 - X / 2) 0
    par false false false hac h1797 dx hdx rfl hWord
  rw [hK] at s6
  have s7 := stepLoadK0 w hn b0 (tk 0 false false par) K 0 par
  rw [htk, Nat.xor_self] at s7
  have s9 := stepCopy w hn b0 K 0 par false false false
  have hHlt : 2 * H + (!par).toNat < 2 ^ 257 := by
    dsimp only [H]; rw [a3]; rw [E1Reflected.p_val] at hdx
    dsimp only [par]
    have h257 : (2 : Nat) ^ 257 = 231584178474632390847141970017375815706539969331281128078915168015826259279872 := by
      have : (2 : Nat) ^ 257 = 2 * 2 ^ 256 := Nat.pow_succ'
      rw [this]; decide
    rw [h257]
    by_cases hodd : dx % 2 = 1 <;> simp [hodd, hC_val] <;> omega
  have hH10 : (delta par + K % 2 ^ 257) % 2 ^ 257 < 2 ^ 256 := by
    rw [show (delta par + K % 2 ^ 257) % 2 ^ 257 = H by simp only [H]; rw [Nat.add_comm]]
    have h3 := Bool.toNat_le (!par)
    rw [Nat.pow_succ'] at hHlt
    omega
  have s10 := stepHAddT w hn b0 (K % 2 ^ 257) K 0 par false false false
    (Nat.mod_lt _ (by positivity)) hac h1797 hH10
  rw [show (delta par + K % 2 ^ 257) % 2 ^ 257 = H by simp only [H]; rw [Nat.add_comm]] at s10
  have s11 := stepW0 w hn b0 H K 0 par false false false
  have t := ((s2.seq s3).seq s3n).seq (s5.seq (s6.seq (s7.seq (s9.seq (s10.seq s11)))))
  unfold merged0
  simp only [List.append_assoc] at t ⊢
  exact t

theorem merged0_eq_merged_zero (w : Nat → Wire) (g : Wire)
    (hn : (skywalkPoolWires w).Nodup) (hg : g ∉ skywalkPoolWires w)
    (X : Nat) (hX : X < p) (t : State) (m1 m2 : List Bool)
    (tk0 : regValue (kR w) t.basis = X) (th0 : regValue (hR w) t.basis = 0)
    (tt0 : regValue (tR w) t.basis = 0)
    (t1028 : t.basis (w 1028) = false) (t514 : t.basis (w 514) = false)
    (t515 : t.basis (w 721) = false) (t516 : t.basis (w 722) = false)
    (hc : ∀ i, 258 ≤ i → i < 512 → t.basis (w i) = false) (hcin : t.basis (w 513) = false)
    (hac : ∀ q ∈ aC w, t.basis q = false) (h1797 : t.basis (w 1797) = false) :
    run (merged0 w) m1 t = run (E1Reflected.merged w g 0) m2 t := by
  have mf0 : MF w t.basis 0 X 0 false false false false t.basis :=
    ⟨th0, tk0, tt0, t1028, t514, t515, t516, fun _ _ => rfl⟩
  have h0lt : 0 < p := by rw [E1Reflected.p_val]; decide
  have t1 := merged0_triple w hn t.basis X hX hac h1797 t m1 mf0
  have t2 := E1Reflected.merged_triple w g hn hg 0 h0lt t.basis X hX hc hcin hac h1797 t m2 mf0
  have hdx_eq : (p - 1 - X + (if t.basis g then (0 : Nat) else 0)) % p = (p - 1 - X) % p := by
    cases t.basis g <;> simp
  simp only [hdx_eq] at t2
  obtain ⟨p1, h1, k1, r1, c1028_1, c514_1, c721_1, c722_1, fr1⟩ := t1
  obtain ⟨p2, h2, k2, r2, c1028_2, c514_2, c721_2, c722_2, fr2⟩ := t2
  apply State.extensionality
  · rw [p1, p2]
  · funext q
    by_cases qh : q ∈ hR w
    · exact (regValue_eq_iff (hR w) _ _).mp (h1.trans h2.symm) q qh
    by_cases qk : q ∈ kR w
    · exact (regValue_eq_iff (kR w) _ _).mp (k1.trans k2.symm) q qk
    by_cases qt : q ∈ tR w
    · exact (regValue_eq_iff (tR w) _ _).mp (r1.trans r2.symm) q qt
    by_cases q1 : q = w 1028
    · rw [q1, c1028_1, c1028_2]
    by_cases q4 : q = w 514
    · rw [q4, c514_1, c514_2]
    by_cases q5 : q = w 721
    · rw [q5, c721_1, c721_2]
    by_cases q6 : q = w 722
    · rw [q6, c722_1, c722_2]
    have hnm : q ∉ mutL w := by
      simp only [mutL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨⟨qh, qk⟩, qt⟩, q1, q4, q5, q6⟩
    rw [fr1 q hnm, fr2 q hnm]

private theorem in_mS0 (w : Nat → Wire) (i : Nat)
    (hi : i < 258 ∨ (770 ≤ i ∧ i < 1029) ∨ (1540 ≤ i ∧ i < 1798)) : w i ∈ mS0 w := by
  simp only [mS0, List.mem_append]
  rcases hi with h | h | h
  · exact Or.inl (Or.inl (List.mem_map.mpr ⟨i, by simp only [List.mem_range'_1]; omega, rfl⟩))
  · exact Or.inl (Or.inr (List.mem_map.mpr ⟨i, by simp only [List.mem_range'_1]; omega, rfl⟩))
  · exact Or.inr (List.mem_map.mpr ⟨i, by simp only [List.mem_range'_1]; omega, rfl⟩)

private theorem blk_mS0 (w : Nat → Wire) (a n : Nat)
    (h : a + n ≤ 258 ∨ (770 ≤ a ∧ a + n ≤ 1029) ∨ (1540 ≤ a ∧ a + n ≤ 1798)) :
    ∀ q ∈ wireBlock w a n, q ∈ mS0 w := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  simp only [List.mem_range'_1] at hi
  exact in_mS0 w i (by omega)

theorem merged0_support (w : Nat → Wire) : wires (merged0 w) ⊆ (mS0 w).toFinset := by
  have B := blk_mS0 w
  have I := in_mS0 w
  have lsub0 : ∀ l : List Wire, (∀ q ∈ l, q ∈ mS0 w) → l.toFinset ⊆ (mS0 w).toFinset :=
    fun l hl q hq => List.mem_toFinset.mpr (hl q (List.mem_toFinset.mp hq))
  have gsub : ∀ i : Instr, (∀ q ∈ i.wires, q ∈ mS0 w) → wires [i] ⊆ (mS0 w).toFinset := by
    intro i hi q hq; simp only [wires, Finset.union_empty] at hq
    exact List.mem_toFinset.mpr (hi q hq)
  have cx0 (a b : Nat)
      (ha : a < 258 ∨ (770 ≤ a ∧ a < 1029) ∨ (1540 ≤ a ∧ a < 1798))
      (hb : b < 258 ∨ (770 ≤ b ∧ b < 1029) ∨ (1540 ≤ b ∧ b < 1798)) :
      wires [.CX (w a) (w b)] ⊆ (mS0 w).toFinset :=
    gsub _ (fun q hq => by
      simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact I a ha
      · exact I b hb)
  have hP0 : wires (par0 w) ⊆ (mS0 w).toFinset := by
    rw [par0, show ([.CX (w 770) (w 1028), .CX (w 1028) (w 770)] : Program) =
      [.CX (w 770) (w 1028)] ++ [.CX (w 1028) (w 770)] from rfl,
      wires_append, Finset.union_subset_iff]
    exact ⟨cx0 770 1028 (by omega) (by omega), cx0 1028 770 (by omega) (by omega)⟩
  have hR' : wires (rotateRight (kR w)) ⊆ (mS0 w).toFinset := by
    rw [(rotate_wires (kR w)).1]
    simp only [kR, wireBlock_length, show ¬(258 < 2) by omega, if_false]
    exact lsub0 _ (B 770 258 (by omega))
  have hNot : wires (notRegister (kR w)) ⊆ (mS0 w).toFinset := by
    rw [notRegister_wires]; exact lsub0 _ (B 770 258 (by omega))
  have hL0 : wires (loadK0 w) ⊆ (mS0 w).toFinset := by
    simp only [loadK0, wires_append, Finset.union_subset_iff]
    refine ⟨(xorConstant_wires_subset (hR w) _).trans (lsub0 _ (B 0 258 (by omega))),
      (maskedConstant_wires_subset (w 1028) (hR w) _).trans (lsub0 _ (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq
        · exact I 1028 (by omega)
        · exact B 0 258 (by omega) q hq))⟩
  have hKOld : wires (kAddM w) ⊆ (mS0 w).toFinset := by
    apply (mappedAdd_wires_subset _ _ _ _).trans
    apply lsub0; intro q hq
    simp only [mappedRead_wires, List.mem_append, List.mem_singleton] at hq
    rcases hq with ((hq | hq) | hq) | rfl
    · exact B 0 258 (by omega) q hq
    · exact B 770 258 (by omega) q hq
    · exact B 1540 257 (by omega) q hq
    · exact I 1797 (by omega)
  have hK : wires (E1WholeKAdd52Research.flagKAdd52 w) ⊆ (mS0 w).toFinset := by
    have sub := E1ResourceBridge52Research.flag_support52 w
    rw [← kAdd_literal w] at sub
    exact sub.trans (Finset.union_subset hKOld
      (Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr (I 1028 (by omega)))))
  have hCp : wires (copyRegister none (wireBlock w 770 257) (hpR w)) ⊆ (mS0 w).toFinset := by
    rw [copyRegister_wires none _ _ (by simp [hpR, wireBlock_length])]
    split
    · exact Finset.empty_subset _
    · apply lsub0; intro q hq
      simp only [Option.toList_none, List.nil_append, List.mem_append] at hq
      rcases hq with hq | hq
      · exact B 770 257 (by omega) q hq
      · exact B 1 257 (by omega) q hq
  have hH : wires (hAddM w) ⊆ (mS0 w).toFinset := by
    apply (mappedAdd_wires_subset _ _ _ _).trans
    apply lsub0; intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with ((hq | hq) | hq) | rfl
    · rw [dBits_wire w q hq]; exact I 1028 (by omega)
    · exact B 1 257 (by omega) q hq
    · exact B 1540 256 (by omega) q hq
    · exact I 1797 (by omega)
  have hHT : wires (hAddT w) ⊆ (mS0 w).toFinset := (hAddT_wires w).trans hH
  have hW : wires [.CX (w 1028) (w 0), .X (w 0)] ⊆ (mS0 w).toFinset := by
    rw [show ([.CX (w 1028) (w 0), .X (w 0)] : Program) = [.CX (w 1028) (w 0)] ++ [.X (w 0)] from rfl,
      wires_append, Finset.union_subset_iff]
    exact ⟨cx0 1028 0 (by omega) (by omega), gsub _ (fun q hq => by
      simp only [Instr.wires, Finset.mem_singleton] at hq; rw [hq]; exact I 0 (by omega))⟩
  simp only [merged0, wires_append, Finset.union_subset_iff]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hP0, hR'⟩, hNot⟩, hL0⟩, hK⟩, hL0⟩, hCp⟩, hHT⟩, hW⟩

theorem mS0_sub_S : (mS0 base).toFinset ⊆ S := by
  intro q hq
  have hm := List.mem_toFinset.mp hq
  simp only [mS0, List.mem_append] at hm
  apply List.mem_toFinset.mpr
  rcases hm with (h | h) | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    simp only [List.mem_range'_1] at hi
    exact in_mSites base (base 2400) i (by omega)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    simp only [List.mem_range'_1] at hi
    exact in_mSites base (base 2400) i (by omega)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    simp only [List.mem_range'_1] at hi
    exact in_mSites base (base 2400) i (by omega)

theorem merged0_counts (w : Nat → Wire) :
    toffoliCount (merged0 w) = 509 ∧ measurementCount (merged0 w) = 513 := by
  have m1 (c : Wire) (r : List Wire) (v : Nat) := maskedConstant_counts c r v
  have x1 (r : List Wire) (v : Nat) := xorConstant_counts r v
  have n1 := notRegister_counts (kR w)
  have r1 := rotate_counts (kR w)
  have k1 := mappedAdd_counts (mappedRead (hR w) false) (kR w) (aC w) (w 1797)
    (by simp [mappedRead_length, hR, kR, wireBlock_length]) (by simp [aC, kR, wireBlock_length])
  have h1 := mappedAdd_counts (dBits w) (hpR w) (hC2 w) (w 1797)
    (by simp [dBits_length, hpR, wireBlock_length]) (by simp [hC2, hpR, wireBlock_length])
  have cp1 := copyRegister_counts none (wireBlock w 770 257) (hpR w) (by simp [hpR, wireBlock_length])
  have lk : (kR w).length = 258 := by simp [kR, wireBlock_length]
  have lh : (hpR w).length = 257 := by simp [hpR, wireBlock_length]
  rw [lk] at k1
  have kc := E1WholeKAdd52Research.flag_counts52 w
  have kT : toffoliCount (E1WholeKAdd52Research.flagKAdd52 w) = 255 := by
    have oldT := k1.1; change toffoliCount (KAddCallerBridgeResearch.literalKAdd w) = 257 at oldT; omega
  have kM : measurementCount (E1WholeKAdd52Research.flagKAdd52 w) = 257 := by
    have oldM := k1.2; change measurementCount (KAddCallerBridgeResearch.literalKAdd w) = 257 at oldM; omega
  rw [lh] at h1
  have hT := hAddT_counts w
  rw [hAddM, h1.1, h1.2] at hT
  have hT' : toffoliCount (hAddT w) = 254 ∧ measurementCount (hAddT w) = 256 := by omega
  simp only [merged0, par0, loadK0, hT'.1, hT'.2, toffoliCount_append, measurementCount_append,
    (m1 _ _ _).1, (m1 _ _ _).2, (x1 _ _).1, (x1 _ _).2, n1.1, n1.2, r1.1, r1.2.1, kT, kM, cp1.1, cp1.2]
  simp [toffoliCount, measurementCount]

theorem merged0_physical (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup) :
    GatePhysical (merged0 w) := by
  have ne (i j : Nat) (hi : i < 1798) (hj : j < 1798) (h : i ≠ j) : w i ≠ w j := w_ne w hn i j hi hj h
  have h1028 : w 1028 ∉ hR w := nb w hn 1028 0 258 (by omega) (by omega) (by omega)
  have parP : GatePhysical (par0 w) := by
    simp [par0, GatePhysical, PhysicalInstr, ProperGate,
      ne 770 1028 (by omega) (by omega) (by omega), ne 1028 770 (by omega) (by omega) (by omega)]
  have rotP := (rotate_physical (kR w) (kR_nd w hn)).1
  have lkP : GatePhysical (loadK0 w) := by
    simp only [loadK0, gatePhysical_append]
    exact ⟨xorConstant_physical _ _, maskedConstant_physical _ _ _ h1028⟩
  have kOldP : GatePhysical (kAddM w) := by
    apply mappedAdd_physical
    · rw [List.cons_append]
      have d := blk_dis w hn 770 258 1540 257 (by omega) (by omega) (by omega)
      refine List.nodup_cons.mpr ⟨?_, List.nodup_append'.mpr ⟨kR_nd w hn, blk_nd w hn 1540 257 (by omega), d⟩⟩
      simp only [List.mem_append, not_or]
      exact ⟨nb w hn 1797 770 258 (by omega) (by omega) (by omega),
        nb w hn 1797 1540 257 (by omega) (by omega) (by omega)⟩
    · intro b hb q hq
      simp only [mappedRead, List.mem_map] at hb
      obtain ⟨q', hq', rfl⟩ := hb
      simp only [Option.mem_def, Option.some.injEq] at hq; subst hq
      rw [List.cons_append]; simp only [List.mem_cons, List.mem_append, not_or]
      exact ⟨fun e => nb w hn 1797 0 258 (by omega) (by omega) (by omega) (e ▸ hq'),
        fun h' => hR_kR w hn _ h' hq',
        fun h' => List.disjoint_left.mp (blk_dis w hn 0 258 1540 257 (by omega) (by omega) (by omega)) hq' h'⟩
  have kP : GatePhysical (E1WholeKAdd52Research.flagKAdd52 w) := by
    apply E1ResourceBridge52Research.flag_gatePhysical_pool52 w hn
    simpa only [← kAdd_literal w] using kOldP
  have cpP : GatePhysical (copyRegister none (wireBlock w 770 257) (hpR w)) :=
    copyRegister_physical none _ _ (List.nodup_append'.mpr ⟨blk_nd w hn 770 257 (by omega),
      blk_nd w hn 1 257 (by omega), blk_dis w hn 770 257 1 257 (by omega) (by omega) (by omega)⟩) (by simp)
  have hP : GatePhysical (hAddM w) := by
    apply mappedAdd_physical
    · rw [List.cons_append]
      have d := blk_dis w hn 1 257 1540 256 (by omega) (by omega) (by omega)
      refine List.nodup_cons.mpr ⟨?_, List.nodup_append'.mpr ⟨blk_nd w hn 1 257 (by omega), blk_nd w hn 1540 256 (by omega), d⟩⟩
      simp only [List.mem_append, not_or]
      exact ⟨nb w hn 1797 1 257 (by omega) (by omega) (by omega),
        nb w hn 1797 1540 256 (by omega) (by omega) (by omega)⟩
    · intro b hb q hq
      have : q ∈ mappedWires (dBits w) := List.mem_flatMap.mpr ⟨b, hb, by simpa using hq⟩
      rw [dBits_wire w q this, List.cons_append]; simp only [List.mem_cons, List.mem_append, not_or]
      exact ⟨ne 1028 1797 (by omega) (by omega) (by omega),
        nb w hn 1028 1 257 (by omega) (by omega) (by omega),
        nb w hn 1028 1540 256 (by omega) (by omega) (by omega)⟩
  have hPT : GatePhysical (hAddT w) := hAddT_physical w hn hP
  have w0P : GatePhysical [.CX (w 1028) (w 0), .X (w 0)] := by
    simp [GatePhysical, PhysicalInstr, ProperGate, ne 1028 0 (by omega) (by omega) (by omega)]
  simp only [merged0, gatePhysical_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨parP, rotP⟩, notRegister_physical _⟩, lkP⟩, kP⟩, lkP⟩, cpP⟩, hPT⟩, w0P⟩

theorem merged0_slots (w : Nat → Wire) : Challenge.gateSlots (merged0 w) ≤ 14000 := by
  have m1 (c : Wire) (r : List Wire) (v : Nat) := Baselines.maskedConstant_gateSlots_le c r v
  have x1 (r : List Wire) (v : Nat) := Baselines.xorConstant_gateSlots_le r v
  have r1 := (Baselines.rotate_gateSlots_le (kR w)).1
  have k1 := Baselines.mappedAdd_gateSlots_le (mappedRead (hR w) false) (kR w) (aC w) (w 1797)
  have h1 := Baselines.mappedAdd_gateSlots_le (dBits w) (hpR w) (hC2 w) (w 1797)
  have pg : Challenge.gateSlots (par0 w) = 2 := by
    simp [par0, Challenge.gateSlots, Challenge.instructionSlots]
  have w0 : Challenge.gateSlots [.CX (w 1028) (w 0), .X (w 0)] = 2 := by
    simp [Challenge.gateSlots, Challenge.instructionSlots]
  have lK : Challenge.gateSlots (loadK0 w) ≤ 2 * 258 := by
    simp only [loadK0, Challenge.gateSlots_append]
    have := x1 (hR w) (c1 0); have := m1 (w 1028) (hR w) (cp 0)
    simp only [hR, wireBlock_length] at *; omega
  have cp : Challenge.gateSlots (copyRegister none (wireBlock w 770 257) (hpR w)) = 257 := by
    simp [hpR, wireBlock_length]
  have lk : (kR w).length = 258 := by simp [kR, wireBlock_length]
  have lhR : (hR w).length = 258 := by simp [hR, wireBlock_length]
  rw [lk] at r1
  rw [mappedRead_length, lhR] at k1
  have kOld : Challenge.gateSlots (KAddCallerBridgeResearch.literalKAdd w) ≤ 17 * 258 := k1
  have kNew : Challenge.gateSlots (E1WholeKAdd52Research.flagKAdd52 w) + 2 ≤ 17 * 258 := by
    rw [(E1WholeKAdd52Research.flag_counts52 w).2.2]; exact kOld
  rw [dBits_length] at h1
  have nk : Challenge.gateSlots (notRegister (kR w)) = 258 := by
    simp [Baselines.notRegister_gateSlots, kR, wireBlock_length]
  have hS := hAddT_slots w
  rw [hAddM] at hS
  simp only [merged0, Challenge.gateSlots_append, pg, w0, cp, nk]
  omega

/-- Zero-constant routed square tail (`k = 0`): deletes `comparePart`, `prodPart`, `loadT`,
    `eraseLtChain`, `measureX w722`, `measureX w721`, `entryPairs`, and `tailSwap24`. -/
def routed0 : Program :=
  hostRename StairEntryRehost.moves
    (renameProgram (pmapR StairSquareContract.L0) (merged0 base)) ++
  swapBits 4374 4629

theorem routed0_counts :
    toffoliCount routed0 = 509 ∧
    measurementCount routed0 = 513 ∧
    Challenge.gateSlots routed0 ≤ 14003 := by
  have hm := merged0_counts base
  have hs := merged0_slots base
  have hsw : toffoliCount (swapBits 4374 4629) = 0 ∧
      measurementCount (swapBits 4374 4629) = 0 ∧
      Challenge.gateSlots (swapBits 4374 4629) = 3 := by
    simp [swapBits, toffoliCount, measurementCount, Challenge.gateSlots, Challenge.instructionSlots]
  simp only [routed0, toffoliCount_append, measurementCount_append, Challenge.gateSlots_append,
    (hostRename_counts _ _).1, (hostRename_counts _ _).2, hostRename_slots,
    (renameProgram_counts _ _).1, (renameProgram_counts _ _).2, Baselines.rename_gateSlots,
    hm.1, hm.2, hsw.1, hsw.2.1, hsw.2.2]
  exact ⟨trivial, trivial, by omega⟩

theorem gatePhysical_rename_on (f : Wire → Wire) (S0 : Finset Wire)
    (hinj : ∀ a ∈ S0, ∀ b ∈ S0, f a = f b → a = b)
    (p : Program) (hsub : wires p ⊆ S0) (hp : GatePhysical p) :
    GatePhysical (renameProgram f p) := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  have hjp : PhysicalInstr (.gate j) := hp j hj
  have hjw : j.wires ⊆ S0 := by
    intro w hw
    apply hsub
    clear hinj hp hi hjp
    induction p with
    | nil => cases hj
    | cons x xs ih =>
      simp only [wires, List.foldr_cons, Finset.mem_union]
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact Or.inl hw
      · exact Or.inr (ih (fun u hu => hsub (by simp [wires, hu])) hj')
  cases j with
  | X _ => exact trivial
  | measureX _ _ _ => exact trivial
  | CX a b =>
    change ProperGate (.CX (f a) (f b))
    change ProperGate (.CX a b) at hjp
    intro heq
    exact hjp (hinj a (hjw (by simp [Instr.wires])) b (hjw (by simp [Instr.wires])) heq)
  | CCX a b c =>
    change ProperGate (.CCX (f a) (f b) (f c))
    change ProperGate (.CCX a b c) at hjp
    refine ⟨fun heq => hjp.1 (hinj a (hjw (by simp [Instr.wires])) c (hjw (by simp [Instr.wires])) heq),
      fun heq => hjp.2 (hinj b (hjw (by simp [Instr.wires])) c (hjw (by simp [Instr.wires])) heq)⟩

theorem routed0_physical : GatePhysical routed0 := by
  rw [routed0, gatePhysical_append]
  refine ⟨hostRename_physical _ _ (gatePhysical_rename_on (pmapR StairSquareContract.L0) S
      (pmap_inj StairSquareContract.L0 Baselines.layout_widths Baselines.layout_nodup)
      (merged0 base) ((merged0_support base).trans mS0_sub_S)
      (merged0_physical base base_pool_nodup)), ?_⟩
  simp [swapBits, GatePhysical, PhysicalInstr, ProperGate]

private def e1B0 (q : Nat) : Nat :=
  StairPlaceFast.swB 1558 736 (StairPlaceFast.swB 1557 738 (StairPlaceFast.swB 1042 737
    (StairPlaceFast.swB 1813 527 (StairPlaceFast.swB 738 740 (StairPlaceFast.swB 737 739
      (StairPlaceFast.swB 527 741 q))))))

private theorem e1B0_eq (q : Wire) : E1QubitPlacement.sig (E1QubitPlacement.rho q) = e1B0 q := by
  unfold E1QubitPlacement.sig E1QubitPlacement.phaseHost E1QubitPlacement.nativeSwap
    E1QubitPlacement.rho e1B0
  simp only [Equiv.trans_apply, StairPlaceFast.swap_eq_sw, StairPlaceFast.swB_eq]
  rfl

private def pmB0 (q : Nat) : Nat :=
  StairPlaceFast.pwB (StairPlaceFast.swB 785 1813 (e1B0 q) - 16)

private theorem pmapR_eq0 (q : Wire) : pmapR StairSquareContract.L0 q = pmB0 q := by
  show wireFn2 Baselines.layout (E1QubitPlacement.sig (E1QubitPlacement.rho q)) = _
  rw [StairPlaceFast.wireFn2_eqB, e1B0_eq]
  rfl

private def fastSuffix0 (x : Wire) : Nat :=
  StairPlaceFast.swB 4835 4373 (StairPlaceFast.swB 4836 4374
    (StairPlaceFast.swB 4837 4375 (StairPlaceFast.swB 4838 4376
      (StairPlaceFast.swB 4839 4377 (pmB0 x)))))

private theorem suffix0_eq (x : Wire) :
    permutation StairEntryRehost.moves (pmapR StairSquareContract.L0 x) = fastSuffix0 x := by
  simp only [StairEntryRehost.moves_eq, StairEntryRehost.physicalMoves,
    permutation, Equiv.trans_apply, Equiv.refl_apply, fastSuffix0,
    StairPlaceFast.swB_eq, StairPlaceFast.swap_eq_sw, pmapR_eq0]

private theorem mS0_good_and_no_y :
    ∀ x ∈ mS0 base,
      W4_Q1518_SquareB.good1518B (StairPlaceFast.ugB (fastSuffix0 x)) = true ∧
      fastSuffix0 x ∉ StairSquareContract.L0.point.y := by
  have hsw : ∀ {a b q : Nat}, q ≠ a → q ≠ b → StairPlaceFast.swB a b q = q := fun h1 h2 => by
    simp only [StairPlaceFast.swB, cond_eq_ite, Nat.beq_eq, if_neg h1, if_neg h2]
  have hug : ∀ {w : Nat}, ((2 ≤ w ∧ w < 4112) ∨ (4114 ≤ w ∧ w < 4799) ∨
      (4833 ≤ w ∧ w < 5515) ∨ (5516 ≤ w ∧ w < 5655)) → StairPlaceFast.ugB w = w := fun {w} h => by
    unfold StairPlaceFast.ugB StairPlaceFast.rhoB
    rw [hsw (show w ≠ 1 by omega) (show w ≠ 5515 by omega),
      hsw (show w ≠ 4799 by omega) (show w ≠ 4832 by omega),
      hsw (show w ≠ 4113 by omega) (show w ≠ 9814 by omega),
      hsw (show w ≠ 4112 by omega) (show w ≠ 4799 by omega),
      hsw (show w ≠ 9815 by omega) (show w ≠ 5655 by omega),
      hsw (show w ≠ 9815 by omega) (show w ≠ 0 by omega),
      hsw (show w ≠ 4799 by omega) (show w ≠ 4832 by omega)]
  have he1 : ∀ {x : Nat}, (x < 527 ∨ (786 ≤ x ∧ x < 1042) ∨ (1559 ≤ x ∧ x < 1813)) →
      e1B0 x = x := fun {x} h => by
    unfold e1B0
    rw [hsw (show x ≠ 527 by omega) (show x ≠ 741 by omega),
      hsw (show x ≠ 737 by omega) (show x ≠ 739 by omega),
      hsw (show x ≠ 738 by omega) (show x ≠ 740 by omega),
      hsw (show x ≠ 1813 by omega) (show x ≠ 527 by omega),
      hsw (show x ≠ 1042 by omega) (show x ≠ 737 by omega),
      hsw (show x ≠ 1557 by omega) (show x ≠ 738 by omega),
      hsw (show x ≠ 1558 by omega) (show x ≠ 736 by omega)]
  have hpw_lo : ∀ {i : Nat}, i < 770 → StairPlaceFast.pwB i = 4115 + i := fun h => by
    unfold StairPlaceFast.pwB; simp only [cond_eq_ite, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; split_ifs <;> omega
  have hpw_x : ∀ {i : Nat}, 770 ≤ i → i < 1026 → StairPlaceFast.pwB i = i - 768 := fun h1 h2 => by
    unfold StairPlaceFast.pwB; simp only [cond_eq_ite, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; split_ifs <;> omega
  have hpw_mid : ∀ {i : Nat}, 1026 ≤ i → i < 2056 → StairPlaceFast.pwB i = 4115 + (i - 256) := fun h1 h2 => by
    unfold StairPlaceFast.pwB; simp only [cond_eq_ite, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]; split_ifs <;> omega
  have hfs_fix : ∀ {q : Nat}, (¬(4373 ≤ q ∧ q < 4378) ∧ ¬(4835 ≤ q ∧ q < 4840)) →
      StairPlaceFast.swB 4835 4373 (StairPlaceFast.swB 4836 4374
        (StairPlaceFast.swB 4837 4375 (StairPlaceFast.swB 4838 4376
          (StairPlaceFast.swB 4839 4377 q)))) = q := fun {q} h => by
    rw [hsw (show q ≠ 4839 by omega) (show q ≠ 4377 by omega),
      hsw (show q ≠ 4838 by omega) (show q ≠ 4376 by omega),
      hsw (show q ≠ 4837 by omega) (show q ≠ 4375 by omega),
      hsw (show q ≠ 4836 by omega) (show q ≠ 4374 by omega),
      hsw (show q ≠ 4835 by omega) (show q ≠ 4373 by omega)]
  have hnoY : ∀ {y : Nat}, ¬(258 ≤ y ∧ y < 514) → y ∉ StairSquareContract.L0.point.y := fun {y} h hm => by
    rw [SquareOdd.y_eq, List.mem_range'_1] at hm; omega
  have hgood : ∀ {y : Nat},
      ((2 ≤ y ∧ y < 258) ∨ (4115 ≤ y ∧ y < 4373) ∨
       (5402 ≤ y ∧ y < 5515) ∨ (5516 ≤ y ∧ y < 5655)) →
      W4_Q1518_SquareB.good1518B (StairPlaceFast.ugB (StairPlaceFast.swB 4835 4373
        (StairPlaceFast.swB 4836 4374 (StairPlaceFast.swB 4837 4375
          (StairPlaceFast.swB 4838 4376 (StairPlaceFast.swB 4839 4377 y)))))) = true ∧
      StairPlaceFast.swB 4835 4373 (StairPlaceFast.swB 4836 4374
        (StairPlaceFast.swB 4837 4375 (StairPlaceFast.swB 4838 4376
          (StairPlaceFast.swB 4839 4377 y)))) ∉ StairSquareContract.L0.point.y := fun {y} h => by
    rw [hfs_fix (by omega)]
    refine ⟨?_, hnoY (by omega)⟩
    rw [hug (by omega)]
    simp only [W4_Q1518_SquareB.good1518B, StairPhysicalLayout.arenaB, W4_Q1518_SquareB.oldB,
      StairPhysicalLayout.newB, W4_Q1518_SquareB.omit24B,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne]
    omega
  intro q hq
  simp only [mS0, wireBlock, List.mem_append] at hq
  rcases hq with (h | h) | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have hi' := List.mem_range'_1.mp hi
    have hp : pmB0 (base i) = 4115 + i := by
      show StairPlaceFast.pwB (StairPlaceFast.swB 785 1813 (e1B0 (i + 16)) - 16) = _
      rw [he1 (Or.inl (by omega)), hsw (show i + 16 ≠ 785 by omega) (show i + 16 ≠ 1813 by omega),
        show i + 16 - 16 = i by omega, hpw_lo (by omega)]
    rw [fastSuffix0, hp]; exact hgood (Or.inr (Or.inl (by omega)))
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have hi' := List.mem_range'_1.mp hi
    rcases Nat.lt_or_ge i 1026 with h1 | h1
    · have hp : pmB0 (base i) = i - 768 := by
        show StairPlaceFast.pwB (StairPlaceFast.swB 785 1813 (e1B0 (i + 16)) - 16) = _
        rw [he1 (Or.inr (Or.inl (by omega))), hsw (show i + 16 ≠ 785 by omega) (show i + 16 ≠ 1813 by omega),
          show i + 16 - 16 = i by omega, hpw_x (by omega) (by omega)]
      rw [fastSuffix0, hp]; exact hgood (Or.inl (by omega))
    · have : i = 1026 ∨ i = 1027 ∨ i = 1028 := by omega
      rcases this with rfl | rfl | rfl
      · exact ⟨by decide, hnoY (by decide)⟩
      · exact ⟨by decide, hnoY (by decide)⟩
      · exact ⟨by decide, hnoY (by decide)⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have hi' := List.mem_range'_1.mp hi
    rcases Nat.lt_or_ge i 1543 with h1 | h1
    · have : i = 1540 ∨ i = 1541 ∨ i = 1542 := by omega
      rcases this with rfl | rfl | rfl
      · exact ⟨by decide, hnoY (by decide)⟩
      · exact ⟨by decide, hnoY (by decide)⟩
      · exact ⟨by decide, hnoY (by decide)⟩
    · rcases Nat.lt_or_ge i 1656 with h2 | h2
      · have hp : pmB0 (base i) = 4115 + (i - 256) := by
          show StairPlaceFast.pwB (StairPlaceFast.swB 785 1813 (e1B0 (i + 16)) - 16) = _
          rw [he1 (Or.inr (Or.inr (by omega))), hsw (show i + 16 ≠ 785 by omega) (show i + 16 ≠ 1813 by omega),
            show i + 16 - 16 = i by omega, hpw_mid (by omega) (by omega)]
        rw [fastSuffix0, hp]; exact hgood (Or.inr (Or.inr (Or.inl (by omega))))
      · rcases Nat.lt_or_ge i 1657 with h3 | h3
        · obtain rfl : i = 1656 := by omega
          exact ⟨by decide, hnoY (by decide)⟩
        · rcases Nat.lt_or_ge i 1796 with h4 | h4
          · have hp : pmB0 (base i) = 4115 + (i - 256) := by
              show StairPlaceFast.pwB (StairPlaceFast.swB 785 1813 (e1B0 (i + 16)) - 16) = _
              rw [he1 (Or.inr (Or.inr (by omega))), hsw (show i + 16 ≠ 785 by omega) (show i + 16 ≠ 1813 by omega),
                show i + 16 - 16 = i by omega, hpw_mid (by omega) (by omega)]
            rw [fastSuffix0, hp]; exact hgood (Or.inr (Or.inr (Or.inr (by omega))))
          · have : i = 1796 ∨ i = 1797 := by omega
            rcases this with rfl | rfl
            · exact ⟨by decide, hnoY (by decide)⟩
            · exact ⟨by decide, hnoY (by decide)⟩

attribute [local irreducible] merged0 pmapR Baselines.layout in
private theorem routed0_wires_mem {q : Wire} (hq : q ∈ wires routed0) :
    (∃ y ∈ wires (merged0 base), permutation StairEntryRehost.moves (pmapR StairSquareContract.L0 y) = q) ∨
    (q = 4374 ∨ q = 4629) := by
  rw [routed0, wires_append, fused, renameProgram_support, renameProgram_support, Finset.mem_union] at hq
  rcases hq with h | h
  · rw [Finset.mem_image] at h
    rcases h with ⟨x, hx, rfl⟩
    rw [Finset.mem_image] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact Or.inl ⟨y, hy, rfl⟩
  · right
    simpa [swapBits, wires, Instr.wires, or_comm, or_left_comm, or_assoc] using h

private theorem ug_eq_ugB0 (q : Wire) : UG q = StairPlaceFast.ugB q :=
  StairPlaceFast.ug_eqB q

attribute [local irreducible] ECDSAAdd.wires merged0 pmapR Baselines.layout routed0 in
theorem routed0_pieceOK : PieceOK W4_Q1518_SquareB.holes68 UG routed0 := by
  apply W4_Q1518_SquareB.pieceOK_of_good1518
  intro q hq
  rw [ug_eq_ugB0]
  rcases routed0_wires_mem hq with ⟨y, hy, rfl⟩ | hsw
  · rw [suffix0_eq]
    exact (mS0_good_and_no_y y (List.mem_toFinset.mp (merged0_support base hy))).1
  · rcases hsw with rfl | rfl <;> decide

attribute [local irreducible] ECDSAAdd.wires merged0 pmapR Baselines.layout routed0 in
theorem routed0_avoids_y : ∀ q ∈ wires routed0, q ∉ StairSquareContract.L0.point.y := by
  intro q hq
  rcases routed0_wires_mem hq with ⟨y, hy, rfl⟩ | hsw
  · rw [suffix0_eq]
    exact (mS0_good_and_no_y y (List.mem_toFinset.mp (merged0_support base hy))).2
  · rcases hsw with rfl | rfl <;> (intro hm; rw [SquareOdd.y_eq, List.mem_range'_1] at hm; omega)

private theorem pullState_basis0 (f : Wire → Wire) (s : State) (q : Wire) :
    (pullState f s).basis q = s.basis (f q) := rfl

private theorem pullState_phase0 (f : Wire → Wire) (s : State) :
    (pullState f s).phase = s.phase := rfl

private theorem finish_rehost (Q R : State)
    (d : pullState (permutation StairEntryRehost.moves) Q = R)
    (hzeros : ∀ q ∈ StairEntryRehost.zeroSites, R.basis q = false) :
    pullState (Equiv.swap 4374 4629) Q = pullState StairEntryRehost.landing R := by
  rw [StairEntryRehost.moves_eq] at d
  apply State.extensionality
  · rw [pullState_phase0, pullState_phase0]
    have eq := congrArg State.phase d
    rw [pullState_phase0] at eq
    exact eq
  · funext q
    rw [pullState_basis0, pullState_basis0]
    have val := congrArg (fun t : State => t.basis (StairEntryRehost.beforeTransfer q)) d
    dsimp only at val
    rw [pullState_basis0] at val
    have hbt : permutation StairEntryRehost.physicalMoves (StairEntryRehost.beforeTransfer q) =
        Equiv.swap 4374 4629 q := Equiv.apply_symm_apply _ _
    rw [hbt] at val
    rw [val]
    by_cases hq : q ∈ StairEntryRehost.touchedSites
    · have h := List.all_eq_true.mp StairEntryRehost.finiteCheck q hq
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.contains_iff_mem] at h
      rcases h with eq | ⟨ha, hb⟩
      · rw [eq]
      · rw [hzeros _ ha, hzeros _ hb]
    · rw [StairEntryRehost.offSites q hq]

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires E1Reflected.merged merged0 pmapR Baselines.layout in
theorem routed0_run (s : State) (m m' : List Bool) (X : Nat)
    (hx : regValue StairSquareContract.L0.point.x s.basis = X) (hX : X < p)
    (hc : regValue StairSquareContract.L0.dialogPool s.basis = 0) :
    run routed0 m s = run (StairEntryRehost.routed 0) m' s := by
  have hfull := StairEntryRehost.fullRun 0 s m' X hx hX hc
  rw [hfull]
  have hpull_s : pullState (permutation StairEntryRehost.moves) s = s := by
    apply StairEntryRehost.samePerm
    intro pair hp
    rw [StairEntryRehost.moves_eq] at hp
    have hcl : ∀ q ∈ ([4835, 4373, 4836, 4374, 4837, 4375, 4838, 4376, 4839, 4377] : List Wire),
        s.basis q = false := by
      intro q hq
      have e : ∃ i, StairEntryRehost.cleanIndex i ∧
          (i, q) ∈ [(1542, 4835), (1026, 4836), (1541, 4837), (721, 4838), (722, 4839),
            (258, 4373), (259, 4374), (260, 4375), (261, 4376), (262, 4377), (514, 4629)] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1542, by unfold StairEntryRehost.cleanIndex; omega, by decide⟩
        · exact ⟨258, by unfold StairEntryRehost.cleanIndex; omega, by decide⟩
        · exact ⟨1026, by unfold StairEntryRehost.cleanIndex; omega, by decide⟩
        · exact ⟨259, by unfold StairEntryRehost.cleanIndex; omega, by decide⟩
        · exact ⟨1541, by unfold StairEntryRehost.cleanIndex; omega, by decide⟩
        · exact ⟨260, by unfold StairEntryRehost.cleanIndex; omega, by decide⟩
        · exact ⟨721, by unfold StairEntryRehost.cleanIndex; omega, by decide⟩
        · exact ⟨261, by unfold StairEntryRehost.cleanIndex; omega, by decide⟩
        · exact ⟨722, by unfold StairEntryRehost.cleanIndex; omega, by decide⟩
        · exact ⟨262, by unfold StairEntryRehost.cleanIndex; omega, by decide⟩
      obtain ⟨i, hi, helem⟩ := e
      have hpm : pmapR Baselines.layout (base i) = q :=
        eq_of_beq (List.all_eq_true.mp StairEntryRehost.placement _ helem)
      rw [← hpm]
      exact (regValue_zero _ _).mp hc _ (StairEntryRehost.atPool i hi)
    simp only [StairEntryRehost.physicalMoves, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      rw [hcl _ (by simp), hcl _ (by simp)]
  -- Step 1: `run (renameProgram (pmapR L0) (merged0 base)) m1 s = run (entryR L0 0) m' s`
  have hEntry0 : ∀ m1, run (renameProgram (pmapR StairSquareContract.L0) (merged0 base)) m1 s =
      run (entryR Baselines.layout 0) m' s := by
    intro m1
    rw [show StairSquareContract.L0 = Baselines.layout from rfl, entryR, ZMod.val_zero]
    let f := pmapR Baselines.layout
    let t := pullState f s
    have hinj := pmap_inj Baselines.layout Baselines.layout_widths Baselines.layout_nodup
    have hsup0 : wires (merged0 base) ⊆ S := (merged0_support base).trans mS0_sub_S
    have hsupM : wires (E1Reflected.merged base (base 2400) 0) ⊆ S := mergedR_S 0
    have h1 := run_rename_pool f S hinj (merged0 base) hsup0 m1 t s rfl (fun _ _ => rfl)
    have h2 := run_rename_pool f S hinj (E1Reflected.merged base (base 2400) 0) hsupM m' t s rfl (fun _ _ => rfl)
    have cl : ∀ j, StairEntryRehost.cleanIndex j → t.basis (base j) = false := fun j hj =>
      (regValue_zero _ _).mp hc _ (StairEntryRehost.atPool j hj)
    have blk : ∀ a n, (a + n ≤ 515 ∨ (1026 ≤ a ∧ a + n ≤ 1285) ∨ (1540 ≤ a ∧ a + n ≤ 1798)) →
        regValue (wireBlock base a n) t.basis = 0 := by
      intro a n h
      apply (regValue_zero _ _).mpr
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      simp only [List.mem_range'_1] at hj
      exact cl j (by unfold StairEntryRehost.cleanIndex; omega)
    have xv : regValue (xR base) t.basis = X := by
      change regValue (wireBlock base 770 256) (fun q => s.basis (f q)) = X
      rw [regValue_pull, pmap_x Baselines.layout Baselines.layout_widths Baselines.layout_nodup, hx]
    have kv : regValue (kR base) t.basis = X := by
      rw [E1Reflected.kR_x base base_pool_nodup, xv, blk 1026 2 (by decide)]; simp
    have hmEq : run (merged0 base) m1 t = run (E1Reflected.merged base (base 2400) 0) m' t :=
      merged0_eq_merged_zero base (base 2400) base_pool_nodup g2400 X hX t m1 m'
        kv (blk 0 258 (by decide)) (blk 1029 256 (by decide))
        (cl 1028 (by unfold StairEntryRehost.cleanIndex; omega))
        (cl 514 (by unfold StairEntryRehost.cleanIndex; omega))
        (cl 721 (by unfold StairEntryRehost.cleanIndex; omega))
        (cl 722 (by unfold StairEntryRehost.cleanIndex; omega))
        (fun j hlo hhi => cl j (Or.inl (by omega)))
        (cl 513 (Or.inl (by decide)))
        ((regValue_zero _ _).mp (blk 1540 257 (by decide)))
        (cl 1797 (by unfold StairEntryRehost.cleanIndex; omega))
    apply State.extensionality
    · exact h1.1.trans ((congrArg State.phase hmEq).trans h2.1.symm)
    · funext q
      by_cases hq : q ∈ S.image f
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
        exact (h1.2 a ha).trans ((congrArg (fun u : State => u.basis a) hmEq).trans (h2.2 a ha).symm)
      · exact (run_rename_pool_outside f S (merged0 base) hsup0 m1 s q hq).trans
          (run_rename_pool_outside f S (E1Reflected.merged base (base 2400) 0) hsupM m' s q hq).symm
  -- Step 2: Finish with `swapBits 4374 4629` via opaque `finish_rehost`!
  rw [routed0, run_append, StairEntryRehost.realSwap _ _ (by decide), run_take]
  have d := decode StairEntryRehost.moves (renameProgram (pmapR StairSquareContract.L0) (merged0 base)) m s
  rw [hpull_s, hEntry0] at d
  exact finish_rehost _ _ d (fun q hq => StairEntryRehost.stockZeros 0 s m' X hx hX hc q hq)

end ECDSAAdd.Entrant.OptSquareCFull
end Consolidated_OptSquareCFull_Routed0


-- ===== Section 2: `ProgStatLe` + Mapped-Bit (`MBit`) Gidney & KBC Library =====
section Consolidated_OptSquareCFull_MBit

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OptSquareCFull

open ECDSAAdd Challenge ECDSAAdd.Arithmetic
open W4_Toom4_Square hiding count_cons_eq count_drop_headD_split count_drop_le count_headD_add_tail count_slice_le count_take_le count_take_add_drop optL optL_none optL_some slice_length_of_le v33OptWires_mem
open W4_Toom4_Sem

local infixl:65 " ++ˢ " => ProgStat.append

theorem disj_of_count {l l1 l2 : List Wire} (hnd : l.Nodup)
    (hle : ∀ w, l1.count w + l2.count w ≤ l.count w) {x : Wire} (hx : x ∈ l1) : x ∉ l2 := fun hx2 => by
  have h1 := List.count_pos_iff.mpr hx
  have h2 := List.count_pos_iff.mpr hx2
  have h3 := List.nodup_iff_count.mp hnd x
  have h4 := hle x
  omega

private theorem optL_eq_sq (o : Option Wire) : optL o = W4_Toom4_Square.optL o := by
  cases o <;> rfl

/-! ### 2a. `ProgStatLe` (Exact `tc` & `mc`, Upper-Bounded `gateSlots`) -/

structure ProgStatLe (U : List Wire) (p : Program) (c : Counts) : Prop where
  sub  : ∀ w ∈ wires p, w ∈ U
  phys : ∀ i ∈ p, Challenge.instructionValid i
  tc   : toffoliCount p = c.tc
  mc   : measurementCount p = c.mc
  sl   : Challenge.gateSlots p ≤ c.sl

theorem _root_.ECDSAAdd.Entrant.W4_Toom4_Square.ProgStat.toLe {U : List Wire} {p : Program} {c : Counts}
    (h : ProgStat U p c) : ProgStatLe U p c :=
  ⟨h.sub, h.phys, h.tc, h.mc, le_of_eq h.sl⟩

theorem ProgStatLe.of_eq {U : List Wire} {p : Program} {c1 c2 : Counts}
    (h : ProgStatLe U p c1) (heq : c1 = c2) : ProgStatLe U p c2 :=
  heq ▸ h

theorem ProgStatLe.of_sl_le {U : List Wire} {p : Program} {c1 c2 : Counts}
    (h : ProgStatLe U p c1) (ht : c1.tc = c2.tc) (hm : c1.mc = c2.mc) (hs : c1.sl ≤ c2.sl) :
    ProgStatLe U p c2 :=
  ⟨h.sub, h.phys, h.tc.trans ht, h.mc.trans hm, le_trans h.sl hs⟩

theorem ProgStatLe.nil (U : List Wire) : ProgStatLe U [] Counts.zero :=
  (ProgStat.nil U).toLe

theorem ProgStatLe.append {U : List Wire} {p1 p2 : Program} {c1 c2 : Counts}
    (h1 : ProgStatLe U p1 c1) (h2 : ProgStatLe U p2 c2) :
    ProgStatLe U (p1 ++ p2) (c1.add c2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [wires_append, Finset.mem_union] at hw
    rcases hw with hw | hw
    · exact h1.sub w hw
    · exact h2.sub w hw
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact h1.phys i hi
    · exact h2.phys i hi
  · rw [toffoliCount_append, h1.tc, h2.tc]; rfl
  · rw [measurementCount_append, h1.mc, h2.mc]; rfl
  · rw [Challenge.gateSlots_append]
    exact Nat.add_le_add h1.sl h2.sl

/-! ### 2b. `MBit` Data Type, `regValueM`, `wireBits`, `constBits`, `affineBits` -/

structure MBit where
  wire : Option Wire
  flip : Bool
deriving DecidableEq, Repr

def mbitVal (mb : MBit) (b : BasisState) : Bool :=
  match mb.wire with
  | none => mb.flip
  | some w => if mb.flip then !b w else b w

def mbitWires : List MBit → List Wire
  | [] => []
  | mb :: ms =>
    match mb.wire with
    | none => mbitWires ms
    | some w => w :: mbitWires ms

def regValueM : List MBit → BasisState → Nat
  | [], _ => 0
  | mb :: ms, b => (mbitVal mb b).toNat + 2 * regValueM ms b

theorem regValueM_nil (b : BasisState) : regValueM [] b = 0 := rfl

theorem regValueM_cons (mb : MBit) (ms : List MBit) (b : BasisState) :
    regValueM (mb :: ms) b = (mbitVal mb b).toNat + 2 * regValueM ms b := rfl

theorem regValueM_lt (ms : List MBit) (b : BasisState) : regValueM ms b < 2 ^ ms.length := by
  induction ms with
  | nil => simp [regValueM]
  | cons mb ms ih =>
    simp only [regValueM, List.length_cons, Nat.pow_succ]
    have hb : (mbitVal mb b).toNat ≤ 1 := Bool.toNat_le _
    omega

theorem regValueM_congr (ms : List MBit) (b1 b2 : BasisState)
    (h : ∀ w ∈ mbitWires ms, b1 w = b2 w) : regValueM ms b1 = regValueM ms b2 := by
  induction ms with
  | nil => rfl
  | cons mb ms ih =>
    rcases mb with ⟨ow, fl⟩
    cases ow with
    | none =>
      simp only [regValueM, mbitVal]
      rw [ih (fun w hw => h w (by simpa [mbitWires] using hw))]
    | some w0 =>
      simp only [regValueM, mbitVal]
      have hw0 : b1 w0 = b2 w0 := h w0 (by simp [mbitWires])
      rw [hw0, ih (fun w hw => h w (by simp [mbitWires, hw]))]

theorem regValueM_append (m1 m2 : List MBit) (b : BasisState) :
    regValueM (m1 ++ m2) b = regValueM m1 b + 2 ^ m1.length * regValueM m2 b := by
  induction m1 with
  | nil => simp [regValueM]
  | cons mb ms ih =>
    simp only [List.cons_append, regValueM, List.length_cons, ih, Nat.pow_succ]
    ring

theorem mbitWires_append (m1 m2 : List MBit) :
    mbitWires (m1 ++ m2) = mbitWires m1 ++ mbitWires m2 := by
  induction m1 with
  | nil => rfl
  | cons mb ms ih =>
    rcases mb with ⟨ow, fl⟩
    cases ow <;> simp [mbitWires, ih]

theorem mbitWires_take_sub (ms : List MBit) (k : Nat) :
    ∀ w ∈ mbitWires (ms.take k), w ∈ mbitWires ms := by
  induction ms generalizing k with
  | nil => intro w hw; simp [mbitWires] at hw
  | cons mb ms ih =>
    cases k with
    | zero => intro w hw; simp [mbitWires] at hw
    | succ k' =>
      intro w hw
      cases h : mb.wire <;> simp only [List.take_succ_cons, mbitWires, h, List.mem_cons] at hw ⊢
      · exact ih k' w hw
      · rcases hw with rfl | hw
        · exact Or.inl rfl
        · exact Or.inr (ih k' w hw)

theorem mbitWires_drop_sub (ms : List MBit) (k : Nat) :
    ∀ w ∈ mbitWires (ms.drop k), w ∈ mbitWires ms := by
  induction ms generalizing k with
  | nil => intro w hw; simp [mbitWires] at hw
  | cons mb ms ih =>
    cases k with
    | zero => intro w hw; exact hw
    | succ k' =>
      intro w hw
      cases h : mb.wire <;> simp only [List.drop_succ_cons, mbitWires, h, List.mem_cons] at hw ⊢
      · exact ih k' w hw
      · exact Or.inr (ih k' w hw)

def sliceM (ms : List MBit) (lo hi : Nat) : List MBit := (ms.drop lo).take (hi - lo)

theorem sliceM_length (ms : List MBit) (lo hi : Nat) :
    (sliceM ms lo hi).length = min (ms.length - lo) (hi - lo) := by
  simp [sliceM, List.length_take, List.length_drop, Nat.min_comm]

theorem sliceM_sub (ms : List MBit) (lo hi : Nat) :
    ∀ w ∈ mbitWires (sliceM ms lo hi), w ∈ mbitWires ms := fun w hw =>
  mbitWires_drop_sub ms lo w (mbitWires_take_sub (ms.drop lo) (hi - lo) w hw)

theorem sliceM_split (ms : List MBit) (lo mid hi : Nat) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    sliceM ms lo hi = sliceM ms lo mid ++ sliceM ms mid hi := by
  unfold sliceM
  have hdrop : ms.drop mid = (ms.drop lo).drop (mid - lo) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hdrop, show hi - lo = (mid - lo) + (hi - mid) by omega, List.take_add]

theorem sliceM_lo_val (A : List MBit) (pos bsz hi : Nat) (h1 : pos + bsz ≤ hi) (b : BasisState) :
    regValueM (sliceM A pos (pos + bsz)) b = regValueM (sliceM A pos hi) b % 2 ^ bsz := by
  rw [sliceM_split A pos (pos + bsz) hi (by omega) h1, regValueM_append]
  have hlen : (sliceM A pos (pos + bsz)).length ≤ bsz := by rw [sliceM_length]; omega
  by_cases hlt : (sliceM A pos (pos + bsz)).length = bsz
  · have hlt' : regValueM (sliceM A pos (pos + bsz)) b < 2 ^ bsz := by
      have := regValueM_lt (sliceM A pos (pos + bsz)) b
      rwa [hlt] at this
    rw [hlt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
  · have hnil : sliceM A (pos + bsz) hi = [] := by
      have : A.length ≤ pos + bsz := by rw [sliceM_length] at hlt; omega
      simp [sliceM, List.drop_eq_nil_of_le this]
    rw [hnil, regValueM_nil, Nat.mul_zero, Nat.add_zero]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (regValueM_lt _ _) (Nat.pow_le_pow_right (by omega) hlen))).symm

theorem sliceM_hi_val (A : List MBit) (pos bsz hi : Nat) (h1 : pos + bsz ≤ hi) (b : BasisState) :
    regValueM (sliceM A (pos + bsz) hi) b = regValueM (sliceM A pos hi) b / 2 ^ bsz := by
  rw [sliceM_split A pos (pos + bsz) hi (by omega) h1, regValueM_append]
  have hlen : (sliceM A pos (pos + bsz)).length ≤ bsz := by rw [sliceM_length]; omega
  by_cases hlt : (sliceM A pos (pos + bsz)).length = bsz
  · have hlt' : regValueM (sliceM A pos (pos + bsz)) b < 2 ^ bsz := by
      have := regValueM_lt (sliceM A pos (pos + bsz)) b
      rwa [hlt] at this
    rw [hlt, Nat.add_mul_div_left _ _ (Nat.two_pow_pos bsz), Nat.div_eq_of_lt hlt', Nat.zero_add]
  · have hnil : sliceM A (pos + bsz) hi = [] := by
      have : A.length ≤ pos + bsz := by rw [sliceM_length] at hlt; omega
      simp [sliceM, List.drop_eq_nil_of_le this]
    rw [hnil, regValueM_nil, Nat.mul_zero, Nat.add_zero]
    exact (Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (regValueM_lt _ _) (Nat.pow_le_pow_right (by omega) hlen))).symm

def wireBits (ws : List Wire) : List MBit := ws.map fun w => ⟨some w, false⟩

theorem wireBits_length (ws : List Wire) : (wireBits ws).length = ws.length := by
  simp [wireBits]

theorem mbitWires_wireBits (ws : List Wire) : mbitWires (wireBits ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [wireBits, List.map_cons, mbitWires]
    exact congrArg (w :: ·) ih

private theorem b2n_eq_toNat (x : Bool) : OptSquareCore.b2n x = x.toNat := by
  cases x <;> rfl

theorem regValueM_wireBits (ws : List Wire) (b : BasisState) :
    regValueM (wireBits ws) b = regValue ws b := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [wireBits, List.map_cons, regValueM, mbitVal, Bool.false_eq_true, ↓reduceIte,
      regValue_cons_eq, b2n_eq_toNat]
    exact congrArg (fun t => (b w).toNat + 2 * t) ih

theorem regValueM_map_range (n x : Nat) (f : Nat → MBit) (b : BasisState)
    (hbit : ∀ j, j < n → mbitVal (f j) b = x.testBit j) :
    regValueM ((List.range n).map f) b = x % 2 ^ n := by
  induction n with
  | zero => simp [regValueM, Nat.mod_one]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, regValueM_append,
        List.length_map, List.length_range, ih (fun j hj => hbit j (by omega)),
        regValueM_cons, regValueM_nil, Nat.mul_zero, Nat.add_zero, hbit k (by omega)]
    have htb : (x.testBit k).toNat = (x / 2 ^ k) % 2 := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with h | h <;> simp [h]
    rw [htb, Nat.pow_succ]
    have h1 : x % (2 ^ k * 2) = (x % (2 ^ k * 2)) % 2 ^ k + 2 ^ k * ((x % (2 ^ k * 2)) / 2 ^ k) :=
      (Nat.mod_add_div (x % (2 ^ k * 2)) (2 ^ k)).symm
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at h1
    omega

def constBits (n d : Nat) : List MBit :=
  (List.range n).map fun j => ⟨none, d.testBit j⟩

theorem constBits_length (n d : Nat) : (constBits n d).length = n := by
  simp [constBits]

theorem mbitWires_constBits (n d : Nat) : mbitWires (constBits n d) = [] := by
  unfold constBits
  induction n with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.map_append, mbitWires_append, ih]; rfl

theorem regValueM_constBits (n d : Nat) (b : BasisState) :
    regValueM (constBits n d) b = d % 2 ^ n :=
  regValueM_map_range n d (fun j => ⟨none, d.testBit j⟩) b (fun _ _ => rfl)

def affineBits (n d : Nat) (c : Wire) : List MBit :=
  (List.range n).map fun j =>
    let b0 := d.testBit j
    let b1 := (d + 1).testBit j
    if b0 == b1 then ⟨none, b0⟩ else ⟨some c, b0⟩

theorem affineBits_length (n d : Nat) (c : Wire) : (affineBits n d c).length = n := by
  simp [affineBits]

theorem mbitWires_affineBits_sub (n d : Nat) (c : Wire) :
    ∀ w ∈ mbitWires (affineBits n d c), w = c := by
  unfold affineBits
  induction n with
  | zero => intro w hw; simp [mbitWires] at hw
  | succ k ih =>
    intro w hw
    rw [List.range_succ, List.map_append, mbitWires_append, List.mem_append] at hw
    rcases hw with hw | hw
    · exact ih w hw
    · simp only [List.map_singleton] at hw
      split at hw
      · simp [mbitWires] at hw
      · simp [mbitWires] at hw; exact hw

theorem regValueM_affineBits (n d : Nat) (c : Wire) (b : BasisState) :
    regValueM (affineBits n d c) b = (d + (b c).toNat) % 2 ^ n := by
  apply regValueM_map_range
  intro j _
  dsimp only
  cases hbc : b c
  · simp only [Bool.toNat_false, Nat.add_zero]
    cases h0 : d.testBit j <;> cases h1 : (d + 1).testBit j <;> simp [mbitVal, hbc]
  · simp only [Bool.toNat_true]
    cases h0 : d.testBit j <;> cases h1 : (d + 1).testBit j <;> simp [mbitVal, hbc]

/-! ### 2c. Mapped-Bit Gidney Adder Primitives (`mgFwd`, `mgBwd`, `mgTop`, `mgTop0T`) -/

def mgFwd (a : MBit) (cin : Option Wire) (b co : Wire) : Program :=
  match a.wire with
  | some aw =>
    let core := match cin with
      | none => [.CCX aw b co]
      | some ci => [.CX ci aw, .CX ci b, .CCX aw b co, .CX ci co, .CX ci aw]
    if a.flip then [.X aw] ++ core ++ [.X aw] else core
  | none =>
    if a.flip then
      match cin with
      | none => [.CX b co]
      | some ci => [.CX b co, .X b, .CCX ci b co, .X b]
    else
      match cin with
      | none => []
      | some ci => [.CCX ci b co]

def mgBwd (a : MBit) (cin : Option Wire) (b co : Wire) : Program :=
  match a.wire with
  | some aw =>
    let core := match cin with
      | none => [.measureX co [] [.CZ aw b], .CX aw b]
      | some ci => [.CX ci co, .measureX co [] [.CZ aw b, .CZ ci b], .CX aw b]
    if a.flip then [.X aw] ++ core ++ [.X aw] else core
  | none =>
    if a.flip then
      match cin with
      | none => [.CX b co, .X b]
      | some ci => [.measureX co [] [.Z ci, .Z b, .CZ ci b], .CX ci b, .X b]
    else
      match cin with
      | none => []
      | some ci => [.measureX co [] [.CZ ci b], .CX ci b]

def mgTop (a : MBit) (cin cout : Option Wire) (b : Wire) : Program :=
  match cout with
  | none =>
    (match a.wire with | none => [] | some aw => [.CX aw b]) ++
    (if a.flip then [.X b] else []) ++
    (match cin with | none => [] | some ci => [.CX ci b])
  | some co =>
    match a.wire with
    | some aw =>
      let core := match cin with
        | none => [.CCX aw b co, .CX aw b]
        | some ci => [.CX ci aw, .CX ci b, .CCX aw b co, .CX ci co, .CX ci aw, .CX aw b]
      if a.flip then [.X aw] ++ core ++ [.X aw] else core
    | none =>
      if a.flip then
        match cin with
        | none => [.CX b co, .X b]
        | some ci => [.CX b co, .X b, .CCX ci b co, .CX ci b]
      else
        match cin with
        | none => []
        | some ci => [.CCX ci b co, .CX ci b]

def mgTop0T (a : MBit) (cin : Option Wire) (co b : Wire) : Program :=
  match a.wire with
  | some aw =>
    let core := match cin with
      | none => [.measureX co [] [.CZ aw b], .CX aw b]
      | some ci => [.CX ci b, .CX ci co, .measureX co [] [.CZ aw b, .CZ ci b], .CX aw b]
    if a.flip then [.X aw] ++ core ++ [.X aw] else core
  | none =>
    if a.flip then
      match cin with
      | none => [.CX b co, .X b]
      | some ci => [.measureX co [] [.Z ci, .Z b, .CZ ci b], .CX ci b, .X b]
    else
      match cin with
      | none => []
      | some ci => [.measureX co [] [.CZ ci b], .CX ci b]

def addGidneyMapped (A : List MBit) (B carries : List Wire) (cin cout : Option Wire) : Program :=
  match B with
  | [] => []
  | [b] => mgTop (A.headD ⟨none, false⟩) cin cout b
  | b :: bs =>
    let a0 := A.headD ⟨none, false⟩
    let co := carries.headD 0
    mgFwd a0 cin b co ++ addGidneyMapped A.tail bs carries.tail (some co) cout ++ mgBwd a0 cin b co

def addGidneyMappedCout0T (A : List MBit) (B carries : List Wire) (cin : Option Wire) (co : Wire) : Program :=
  match B with
  | [] => []
  | [b] => mgTop0T (A.headD ⟨none, false⟩) cin co b
  | b :: bs =>
    let a0 := A.headD ⟨none, false⟩
    let c0 := carries.headD 0
    mgFwd a0 cin b c0 ++ addGidneyMappedCout0T A.tail bs carries.tail (some c0) co ++ mgBwd a0 cin b c0

def subGidneyMapped (A : List MBit) (B carries : List Wire) (cin cout : Option Wire) : Program :=
  notReg B ++ addGidneyMapped A B carries cin cout ++ notReg B

def subGidneyMappedCout0T (A : List MBit) (B carries : List Wire) (cin : Option Wire) (co : Wire) : Program :=
  notReg B ++ addGidneyMappedCout0T A B carries cin co ++ notReg B

/-! ### 2d. Cell-Level Semantic & Static Proofs -/

private def maj3M (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

private theorem mg_measureX_peel (co : Wire) (cs : List Correction) (s : State) (m : List Bool)
    (hco : s.basis co = corrEval cs (writeBit s.basis co false)) :
    run [.measureX co [] cs] m s = ⟨s.phase, writeBit s.basis co false⟩ :=
  W4_Toom4_Sem7b.measureX_peel' co cs s m hco

private theorem mgFwd_spec (a : MBit) (cin : Option Wire) (b co : Wire)
    (hbc : b ≠ co)
    (ha_disj : ∀ aw, a.wire = some aw → aw ≠ b ∧ aw ≠ co ∧ (∀ ci, cin = some ci → aw ≠ ci))
    (hci_disj : ∀ ci, cin = some ci → ci ≠ b ∧ ci ≠ co)
    (s : State) (m : List Bool) (hco0 : s.basis co = false) :
    let out := run (mgFwd a cin b co) m s
    let av := mbitVal a s.basis
    let cv := optBit cin s.basis
    out.phase = s.phase ∧
    out.basis co = maj3M av (s.basis b) cv ∧
    out.basis b = (if a.wire.isSome && cin.isSome then s.basis b ^^ cv else s.basis b) ∧
    ∀ q, q ≠ b → q ≠ co → out.basis q = s.basis q := by
  rcases a with ⟨aw_opt, fl⟩
  cases aw_opt with
  | none =>
    cases fl <;> cases cin with
    | none =>
      refine ⟨by simp [mgFwd, run], ?_, ?_, fun q hqb hqc => ?_⟩
      · simp only [mgFwd, mbitVal, optBit, maj3M, Bool.false_eq_true, ↓reduceIte, run,
          writeBit_self, writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hbc.symm, hco0]
        try (cases s.basis b <;> rfl)
      · simp only [mgFwd, mbitVal, optBit, Option.isSome_none, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, run, writeBit_self,
          writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hbc.symm, hco0]
      · simp only [mgFwd, Bool.false_eq_true, ↓reduceIte, run,
          writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqc]
    | some ci =>
      obtain ⟨hcib, hcic⟩ := hci_disj ci rfl
      refine ⟨by simp [mgFwd, run], ?_, ?_, fun q hqb hqc => ?_⟩
      · simp only [mgFwd, mbitVal, optBit, maj3M, Bool.false_eq_true, ↓reduceIte, run, writeBit_self,
          writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hbc.symm,
          writeBit_of_ne _ _ hcib, writeBit_of_ne _ _ hcib.symm,
          writeBit_of_ne _ _ hcic, writeBit_of_ne _ _ hcic.symm, hco0]
        try (cases s.basis b <;> cases s.basis ci <;> rfl)
      · simp only [mgFwd, mbitVal, optBit, Option.isSome_none, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, run, writeBit_self,
          writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hbc.symm,
          writeBit_of_ne _ _ hcib, writeBit_of_ne _ _ hcib.symm,
          writeBit_of_ne _ _ hcic, writeBit_of_ne _ _ hcic.symm, hco0]
        try (cases s.basis b <;> cases s.basis ci <;> rfl)
      · simp only [mgFwd, Bool.false_eq_true, ↓reduceIte, run,
          writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqc]
  | some aw =>
    obtain ⟨hawb, hawc, hawci⟩ := ha_disj aw rfl
    cases cin with
    | none =>
      cases fl <;> (
        refine ⟨by simp [mgFwd, run], ?_, ?_, fun q hqb hqc => ?_⟩
        · simp only [mgFwd, mbitVal, optBit, maj3M, Bool.false_eq_true, ↓reduceIte, run,
            List.cons_append, List.nil_append,
            writeBit_self, writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hbc.symm,
            writeBit_of_ne _ _ hawb, writeBit_of_ne _ _ hawb.symm,
            writeBit_of_ne _ _ hawc, writeBit_of_ne _ _ hawc.symm, hco0]
          try (cases s.basis aw <;> cases s.basis b <;> rfl)
        · simp only [mgFwd, mbitVal, optBit, Option.isSome_none, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, run, List.cons_append, List.nil_append,
            writeBit_self, writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hbc.symm,
            writeBit_of_ne _ _ hawb, writeBit_of_ne _ _ hawb.symm,
            writeBit_of_ne _ _ hawc, writeBit_of_ne _ _ hawc.symm, hco0]
        · by_cases hqaw : q = aw
          · subst hqaw
            simp only [mgFwd, Bool.false_eq_true, ↓reduceIte, run, List.cons_append, List.nil_append,
              writeBit_self, writeBit_of_ne _ _ hawc, Bool.not_not]
          · simp only [mgFwd, Bool.false_eq_true, ↓reduceIte, run, List.cons_append, List.nil_append,
              writeBit_of_ne _ _ hqaw, writeBit_of_ne _ _ hqc])
    | some ci =>
      obtain ⟨hcib, hcic⟩ := hci_disj ci rfl
      have hawa := hawci ci rfl
      cases fl <;> (
        refine ⟨by simp [mgFwd, run], ?_, ?_, fun q hqb hqc => ?_⟩
        · simp only [mgFwd, mbitVal, optBit, maj3M, Bool.false_eq_true, ↓reduceIte, run,
            List.cons_append, List.nil_append,
            writeBit_self, writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hbc.symm,
            writeBit_of_ne _ _ hawb, writeBit_of_ne _ _ hawb.symm,
            writeBit_of_ne _ _ hawc, writeBit_of_ne _ _ hawc.symm,
            writeBit_of_ne _ _ hawa, writeBit_of_ne _ _ hawa.symm,
            writeBit_of_ne _ _ hcib, writeBit_of_ne _ _ hcib.symm,
            writeBit_of_ne _ _ hcic, writeBit_of_ne _ _ hcic.symm, hco0]
          try (cases s.basis aw <;> cases s.basis b <;> cases s.basis ci <;> rfl)
        · simp only [mgFwd, mbitVal, optBit, Option.isSome_some, Bool.and_true,
            Bool.false_eq_true, ↓reduceIte, run, List.cons_append, List.nil_append,
            writeBit_self, writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hbc.symm,
            writeBit_of_ne _ _ hawb, writeBit_of_ne _ _ hawb.symm,
            writeBit_of_ne _ _ hawc, writeBit_of_ne _ _ hawc.symm,
            writeBit_of_ne _ _ hawa, writeBit_of_ne _ _ hawa.symm,
            writeBit_of_ne _ _ hcib, writeBit_of_ne _ _ hcib.symm,
            writeBit_of_ne _ _ hcic, writeBit_of_ne _ _ hcic.symm, hco0]
        · by_cases hqaw : q = aw
          · subst hqaw
            simp only [mgFwd, Bool.false_eq_true, ↓reduceIte, run, List.cons_append, List.nil_append,
              writeBit_self, writeBit_of_ne _ _ hawb, writeBit_of_ne _ _ hawc,
              writeBit_of_ne _ _ hawa.symm, writeBit_of_ne _ _ hcib, writeBit_of_ne _ _ hcic]
            try (cases s.basis q <;> cases s.basis ci <;> rfl)
          · simp only [mgFwd, Bool.false_eq_true, ↓reduceIte, run, List.cons_append, List.nil_append,
              writeBit_of_ne _ _ hqaw, writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqc])

private theorem mgBwd_spec (a : MBit) (cin : Option Wire) (b co : Wire)
    (hbc : b ≠ co)
    (ha_disj : ∀ aw, a.wire = some aw → aw ≠ b ∧ aw ≠ co ∧ (∀ ci, cin = some ci → aw ≠ ci))
    (hci_disj : ∀ ci, cin = some ci → ci ≠ b ∧ ci ≠ co)
    (s : State) (m : List Bool) (b0 : Bool)
    (hb_in : s.basis b = (if a.wire.isSome && cin.isSome then b0 ^^ optBit cin s.basis else b0))
    (hco_in : s.basis co = maj3M (mbitVal a s.basis) b0 (optBit cin s.basis)) :
    let out := run (mgBwd a cin b co) m s
    out.phase = s.phase ∧
    out.basis b = (mbitVal a s.basis ^^ b0 ^^ optBit cin s.basis) ∧
    out.basis co = false ∧
    ∀ q, q ≠ b → q ≠ co → out.basis q = s.basis q := by
  rcases a with ⟨aw_opt, fl⟩
  cases aw_opt with
  | none =>
    cases fl with
    | false =>
      cases cin with
      | none =>
        simp only [mgBwd, mbitVal, optBit, maj3M, Option.isSome_none, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, run] at hb_in hco_in ⊢
        refine ⟨trivial, ?_, hco_in.trans (by cases b0 <;> rfl), fun _ _ _ => trivial⟩
        rw [hb_in]; cases b0 <;> rfl
      | some ci =>
        obtain ⟨hcib, hcic⟩ := hci_disj ci rfl
        simp only [mgBwd, mbitVal, optBit, maj3M, Option.isSome_none, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte] at hb_in hco_in ⊢
        have hrun : run [.measureX co [] [.CZ ci b], .CX ci b] m s =
            run [.CX ci b] (m.drop 1) (run [.measureX co [] [.CZ ci b]] (m.take 1) s) := by
          rw [show ([.measureX co [] [.CZ ci b], .CX ci b] : Program) =
            [.measureX co [] [.CZ ci b]] ++ [.CX ci b] from rfl, run_append]; rfl
        rw [hrun, mg_measureX_peel co [.CZ ci b] s _ (by
          simp only [corrEval, writeBit_of_ne _ _ hcic, writeBit_of_ne _ _ hbc, hb_in, hco_in]
          cases b0 <;> cases s.basis ci <;> rfl)]
        refine ⟨by simp [run], ?_, ?_, fun q hqb hqc => ?_⟩
        · simp only [run, writeBit_self, writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hcic, hb_in]
          cases b0 <;> cases s.basis ci <;> rfl
        · simp only [run, writeBit_self, writeBit_of_ne _ _ hbc.symm]
        · simp only [run, writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqc]
    | true =>
      cases cin with
      | none =>
        simp only [mgBwd, mbitVal, optBit, maj3M, Option.isSome_none, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte] at hb_in hco_in ⊢
        refine ⟨by simp [run], ?_, ?_, fun q hqb hqc => ?_⟩
        · simp only [run, writeBit_self, writeBit_of_ne _ _ hbc, hb_in]
          cases b0 <;> rfl
        · simp only [run, writeBit_self, writeBit_of_ne _ _ hbc.symm, hb_in, hco_in]
          cases b0 <;> rfl
        · simp only [run, writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqc]
      | some ci =>
        obtain ⟨hcib, hcic⟩ := hci_disj ci rfl
        simp only [mgBwd, mbitVal, optBit, maj3M, Option.isSome_none, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte] at hb_in hco_in ⊢
        have hrun : run [.measureX co [] [.Z ci, .Z b, .CZ ci b], .CX ci b, .X b] m s =
            run [.CX ci b, .X b] (m.drop 1) (run [.measureX co [] [.Z ci, .Z b, .CZ ci b]] (m.take 1) s) := by
          rw [show ([.measureX co [] [.Z ci, .Z b, .CZ ci b], .CX ci b, .X b] : Program) =
            [.measureX co [] [.Z ci, .Z b, .CZ ci b]] ++ [.CX ci b, .X b] from rfl, run_append]; rfl
        rw [hrun, mg_measureX_peel co [.Z ci, .Z b, .CZ ci b] s _ (by
          simp only [corrEval, writeBit_of_ne _ _ hcic, writeBit_of_ne _ _ hbc, hb_in, hco_in]
          cases b0 <;> cases s.basis ci <;> rfl)]
        refine ⟨by simp [run], ?_, ?_, fun q hqb hqc => ?_⟩
        · simp only [run, writeBit_self, writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hcic, hb_in]
          cases b0 <;> cases s.basis ci <;> rfl
        · simp only [run, writeBit_self, writeBit_of_ne _ _ hbc.symm]
        · simp only [run, writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqc]
  | some aw =>
    obtain ⟨hawb, hawc, hawci⟩ := ha_disj aw rfl
    cases cin with
    | none =>
      simp only [mgBwd, mbitVal, optBit, maj3M, Option.isSome_none, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte] at hb_in hco_in ⊢
      cases fl with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hco_in ⊢
        have hrun : run [.measureX co [] [.CZ aw b], .CX aw b] m s =
            run [.CX aw b] (m.drop 1) (run [.measureX co [] [.CZ aw b]] (m.take 1) s) := by
          rw [show ([.measureX co [] [.CZ aw b], .CX aw b] : Program) =
            [.measureX co [] [.CZ aw b]] ++ [.CX aw b] from rfl, run_append]; rfl
        rw [hrun, mg_measureX_peel co [.CZ aw b] s _ (by
          simp only [corrEval, writeBit_of_ne _ _ hawc, writeBit_of_ne _ _ hbc, hb_in, hco_in]
          cases s.basis aw <;> cases b0 <;> rfl)]
        refine ⟨by simp [run], ?_, ?_, fun q hqb hqc => ?_⟩
        · simp only [run, writeBit_self, writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hawc, hb_in]
          cases s.basis aw <;> cases b0 <;> rfl
        · simp only [run, writeBit_self, writeBit_of_ne _ _ hbc.symm]
        · simp only [run, writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqc]
      | true =>
        simp only [↓reduceIte, List.cons_append, List.nil_append] at hco_in ⊢
        have hrun : run [.X aw, .measureX co [] [.CZ aw b], .CX aw b, .X aw] m s =
            run [.CX aw b, .X aw] (m.drop 1)
              (run [.measureX co [] [.CZ aw b]] (m.take 1) (run [.X aw] [] s)) := by
          rw [show ([.X aw, .measureX co [] [.CZ aw b], .CX aw b, .X aw] : Program) =
            [.X aw] ++ ([.measureX co [] [.CZ aw b]] ++ [.CX aw b, .X aw]) from rfl,
            run_append, run_append]; rfl
        rw [hrun, mg_measureX_peel co [.CZ aw b] (run [.X aw] [] s) _ (by
          simp only [run, corrEval, writeBit_self, writeBit_of_ne _ _ hawc, writeBit_of_ne _ _ hawc.symm,
            writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hawb.symm, hb_in, hco_in]
          cases s.basis aw <;> cases b0 <;> rfl)]
        refine ⟨by simp [run], ?_, ?_, fun q hqb hqc => ?_⟩
        · simp only [run, writeBit_self, writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hawc,
            writeBit_of_ne _ _ hawb, writeBit_of_ne _ _ hawb.symm, hb_in]
          cases s.basis aw <;> cases b0 <;> rfl
        · simp only [run, writeBit_self, writeBit_of_ne _ _ hbc.symm, writeBit_of_ne _ _ hawc.symm]
        · by_cases hqaw : q = aw
          · subst hqaw
            simp only [run, writeBit_self, writeBit_of_ne _ _ hawb, writeBit_of_ne _ _ hawc, Bool.not_not]
          · simp only [run, writeBit_of_ne _ _ hqaw, writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqc]
    | some ci =>
      obtain ⟨hcib, hcic⟩ := hci_disj ci rfl
      have hawa := hawci ci rfl
      simp only [mgBwd, mbitVal, optBit, maj3M, Option.isSome_some, Bool.and_true, ↓reduceIte] at hb_in hco_in ⊢
      cases fl with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hco_in ⊢
        have hrun : run [.CX ci co, .measureX co [] [.CZ aw b, .CZ ci b], .CX aw b] m s =
            run [.CX aw b] (m.drop 1)
              (run [.measureX co [] [.CZ aw b, .CZ ci b]] (m.take 1) (run [.CX ci co] [] s)) := by
          rw [show ([.CX ci co, .measureX co [] [.CZ aw b, .CZ ci b], .CX aw b] : Program) =
            [.CX ci co] ++ ([.measureX co [] [.CZ aw b, .CZ ci b]] ++ [.CX aw b]) from rfl,
            run_append, run_append]; rfl
        rw [hrun, mg_measureX_peel co [.CZ aw b, .CZ ci b] (run [.CX ci co] [] s) _ (by
          simp only [run, corrEval, writeBit_self, writeBit_of_ne _ _ hawc,
            writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hcic, hb_in, hco_in]
          cases s.basis aw <;> cases b0 <;> cases s.basis ci <;> rfl)]
        refine ⟨by simp [run], ?_, ?_, fun q hqb hqc => ?_⟩
        · simp only [run, writeBit_self, writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hawc, hb_in]
          cases s.basis aw <;> cases b0 <;> cases s.basis ci <;> rfl
        · simp only [run, writeBit_self, writeBit_of_ne _ _ hbc.symm]
        · simp only [run, writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqc]
      | true =>
        simp only [↓reduceIte, List.cons_append, List.nil_append] at hco_in ⊢
        have hrun : run [.X aw, .CX ci co, .measureX co [] [.CZ aw b, .CZ ci b], .CX aw b, .X aw] m s =
            run [.CX aw b, .X aw] (m.drop 1)
              (run [.measureX co [] [.CZ aw b, .CZ ci b]] (m.take 1) (run [.X aw, .CX ci co] [] s)) := by
          rw [show ([.X aw, .CX ci co, .measureX co [] [.CZ aw b, .CZ ci b], .CX aw b, .X aw] : Program) =
            [.X aw, .CX ci co] ++ ([.measureX co [] [.CZ aw b, .CZ ci b]] ++ [.CX aw b, .X aw]) from rfl,
            run_append, run_append]; rfl
        rw [hrun, mg_measureX_peel co [.CZ aw b, .CZ ci b] (run [.X aw, .CX ci co] [] s) _ (by
          simp only [run, corrEval, writeBit_self, writeBit_of_ne _ _ hawc, writeBit_of_ne _ _ hawc.symm,
            writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hawb.symm, writeBit_of_ne _ _ hawa.symm,
            writeBit_of_ne _ _ hcic, hb_in, hco_in]
          cases s.basis aw <;> cases b0 <;> cases s.basis ci <;> rfl)]
        refine ⟨by simp [run], ?_, ?_, fun q hqb hqc => ?_⟩
        · simp only [run, writeBit_self, writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hawc,
            writeBit_of_ne _ _ hawb, writeBit_of_ne _ _ hawb.symm, hb_in]
          cases s.basis aw <;> cases b0 <;> cases s.basis ci <;> rfl
        · simp only [run, writeBit_self, writeBit_of_ne _ _ hbc.symm, writeBit_of_ne _ _ hawc.symm]
        · by_cases hqaw : q = aw
          · subst hqaw
            simp only [run, writeBit_self, writeBit_of_ne _ _ hawb, writeBit_of_ne _ _ hawc, Bool.not_not]
          · simp only [run, writeBit_of_ne _ _ hqaw, writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqc]

private theorem mgTop_spec (a : MBit) (cin cout : Option Wire) (b : Wire)
    (hcout_b : ∀ co, cout = some co → b ≠ co)
    (ha_disj : ∀ aw, a.wire = some aw → aw ≠ b ∧ (∀ co, cout = some co → aw ≠ co) ∧ (∀ ci, cin = some ci → aw ≠ ci))
    (hci_disj : ∀ ci, cin = some ci → ci ≠ b ∧ (∀ co, cout = some co → ci ≠ co))
    (s : State) (m : List Bool) :
    let out := run (mgTop a cin cout b) m s
    let av := mbitVal a s.basis
    let cv := optBit cin s.basis
    out.phase = s.phase ∧
    out.basis b = (av ^^ s.basis b ^^ cv) ∧
    (∀ co, cout = some co → out.basis co = (s.basis co ^^ maj3M av (s.basis b) cv)) ∧
    ∀ q, q ≠ b → (∀ co, cout = some co → q ≠ co) → out.basis q = s.basis q := by
  rcases a with ⟨aw_opt, fl⟩
  cases cout with
  | none =>
    cases aw_opt with
    | none =>
      cases fl <;> cases cin with
      | none =>
        refine ⟨by simp [mgTop, run], ?_, (fun _ h => by cases h), fun q hqb _ => by simp [mgTop, run, writeBit_of_ne _ _ hqb]⟩
        simp only [mgTop, mbitVal, optBit, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil,
          run, writeBit_self]; cases s.basis b <;> rfl
      | some ci =>
        obtain ⟨hcib, _⟩ := hci_disj ci rfl
        refine ⟨by simp [mgTop, run], ?_, (fun _ h => by cases h), fun q hqb _ => by simp [mgTop, run, writeBit_of_ne _ _ hqb]⟩
        simp only [mgTop, mbitVal, optBit, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil,
          List.cons_append, run, writeBit_self, writeBit_of_ne _ _ hcib]
        cases s.basis b <;> cases s.basis ci <;> rfl
    | some aw =>
      obtain ⟨hawb, _, hawci⟩ := ha_disj aw rfl
      cases fl <;> cases cin with
      | none =>
        refine ⟨by simp [mgTop, run], ?_, (fun _ h => by cases h), fun q hqb _ => by simp [mgTop, run, writeBit_of_ne _ _ hqb]⟩
        simp only [mgTop, mbitVal, optBit, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil,
          List.cons_append, run, writeBit_self, writeBit_of_ne _ _ hawb]
        cases s.basis aw <;> cases s.basis b <;> rfl
      | some ci =>
        obtain ⟨hcib, _⟩ := hci_disj ci rfl
        refine ⟨by simp [mgTop, run], ?_, (fun _ h => by cases h), fun q hqb _ => by simp [mgTop, run, writeBit_of_ne _ _ hqb]⟩
        simp only [mgTop, mbitVal, optBit, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil,
          List.cons_append, run, writeBit_self, writeBit_of_ne _ _ hawb, writeBit_of_ne _ _ hcib]
        cases s.basis aw <;> cases s.basis b <;> cases s.basis ci <;> rfl
  | some co =>
    have hbc : b ≠ co := hcout_b co rfl
    cases aw_opt with
    | none =>
      cases fl <;> cases cin with
      | none =>
        refine ⟨by simp [mgTop, run], ?_, fun co' hco' => ?_, fun q hqb hqc => ?_⟩
        · simp only [mgTop, mbitVal, optBit, Bool.false_eq_true, ↓reduceIte, run, writeBit_self, writeBit_of_ne _ _ hbc]
          cases s.basis b <;> rfl
        · cases hco'
          simp only [mgTop, mbitVal, optBit, maj3M, Bool.false_eq_true, ↓reduceIte, run, writeBit_self, writeBit_of_ne _ _ hbc.symm]
          cases s.basis b <;> cases s.basis co <;> rfl
        · simp only [mgTop, Bool.false_eq_true, ↓reduceIte, run, writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ (hqc co rfl)]
      | some ci =>
        obtain ⟨hcib, hcic0⟩ := hci_disj ci rfl
        have hcic : ci ≠ co := hcic0 co rfl
        refine ⟨by simp [mgTop, run], ?_, fun co' hco' => ?_, fun q hqb hqc => ?_⟩
        · simp only [mgTop, mbitVal, optBit, Bool.false_eq_true, ↓reduceIte, run, writeBit_self, writeBit_of_ne _ _ hbc,
            writeBit_of_ne _ _ hcib, writeBit_of_ne _ _ hcic]
          cases s.basis b <;> cases s.basis ci <;> rfl
        · cases hco'
          simp only [mgTop, mbitVal, optBit, maj3M, Bool.false_eq_true, ↓reduceIte, run, writeBit_self, writeBit_of_ne _ _ hbc,
            writeBit_of_ne _ _ hbc.symm, writeBit_of_ne _ _ hcib, writeBit_of_ne _ _ hcic]
          cases s.basis b <;> cases s.basis ci <;> cases s.basis co <;> rfl
        · simp only [mgTop, Bool.false_eq_true, ↓reduceIte, run, writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ (hqc co rfl)]
    | some aw =>
      obtain ⟨hawb, hawc0, hawci⟩ := ha_disj aw rfl
      have hawc : aw ≠ co := hawc0 co rfl
      cases cin with
      | none =>
        cases fl <;> (
          refine ⟨by simp [mgTop, run], ?_, fun co' hco' => ?_, fun q hqb hqc => ?_⟩
          · simp only [mgTop, mbitVal, optBit, Bool.false_eq_true, ↓reduceIte, run, List.cons_append, List.nil_append, writeBit_self,
              writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hawb, writeBit_of_ne _ _ hawb.symm,
              writeBit_of_ne _ _ hawc]
            cases s.basis aw <;> cases s.basis b <;> rfl
          · cases hco'
            simp only [mgTop, mbitVal, optBit, maj3M, Bool.false_eq_true, ↓reduceIte, run, List.cons_append, List.nil_append, writeBit_self,
              writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hbc.symm, writeBit_of_ne _ _ hawb,
              writeBit_of_ne _ _ hawb.symm, writeBit_of_ne _ _ hawc, writeBit_of_ne _ _ hawc.symm]
            cases s.basis aw <;> cases s.basis b <;> cases s.basis co <;> rfl
          · have hqc' := hqc co rfl
            by_cases hqaw : q = aw
            · subst hqaw
              simp only [mgTop, Bool.false_eq_true, ↓reduceIte, run, List.cons_append, List.nil_append, writeBit_self,
                writeBit_of_ne _ _ hawb, writeBit_of_ne _ _ hawc, Bool.not_not]
            · simp only [mgTop, Bool.false_eq_true, ↓reduceIte, run, List.cons_append, List.nil_append,
                writeBit_of_ne _ _ hqaw, writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqc'])
      | some ci =>
        obtain ⟨hcib, hcic0⟩ := hci_disj ci rfl
        have hcic : ci ≠ co := hcic0 co rfl
        have hawa := hawci ci rfl
        cases fl <;> (
          refine ⟨by simp [mgTop, run], ?_, fun co' hco' => ?_, fun q hqb hqc => ?_⟩
          · simp only [mgTop, mbitVal, optBit, Bool.false_eq_true, ↓reduceIte, run, List.cons_append, List.nil_append, writeBit_self,
              writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hbc.symm,
              writeBit_of_ne _ _ hawb, writeBit_of_ne _ _ hawb.symm,
              writeBit_of_ne _ _ hawc, writeBit_of_ne _ _ hawc.symm,
              writeBit_of_ne _ _ hawa, writeBit_of_ne _ _ hawa.symm,
              writeBit_of_ne _ _ hcib, writeBit_of_ne _ _ hcib.symm,
              writeBit_of_ne _ _ hcic, writeBit_of_ne _ _ hcic.symm]
            cases s.basis aw <;> cases s.basis b <;> cases s.basis ci <;> rfl
          · cases hco'
            simp only [mgTop, mbitVal, optBit, maj3M, Bool.false_eq_true, ↓reduceIte, run, List.cons_append, List.nil_append, writeBit_self,
              writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hbc.symm,
              writeBit_of_ne _ _ hawb, writeBit_of_ne _ _ hawb.symm,
              writeBit_of_ne _ _ hawc, writeBit_of_ne _ _ hawc.symm,
              writeBit_of_ne _ _ hawa, writeBit_of_ne _ _ hawa.symm,
              writeBit_of_ne _ _ hcib, writeBit_of_ne _ _ hcib.symm,
              writeBit_of_ne _ _ hcic, writeBit_of_ne _ _ hcic.symm]
            cases s.basis aw <;> cases s.basis b <;> cases s.basis ci <;> cases s.basis co <;> rfl
          · have hqc' := hqc co rfl
            by_cases hqaw : q = aw
            · subst hqaw
              simp only [mgTop, Bool.false_eq_true, ↓reduceIte, run, List.cons_append, List.nil_append, writeBit_self,
                writeBit_of_ne _ _ hawb, writeBit_of_ne _ _ hawc, writeBit_of_ne _ _ hawa.symm,
                writeBit_of_ne _ _ hcib, writeBit_of_ne _ _ hcic]
              try (cases s.basis q <;> cases s.basis ci <;> rfl)
            · simp only [mgTop, Bool.false_eq_true, ↓reduceIte, run, List.cons_append, List.nil_append,
                writeBit_of_ne _ _ hqaw, writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqc'])

private theorem mgTop0T_spec (a : MBit) (cin : Option Wire) (co b : Wire)
    (hbc : b ≠ co)
    (ha_disj : ∀ aw, a.wire = some aw → aw ≠ b ∧ aw ≠ co ∧ (∀ ci, cin = some ci → aw ≠ ci))
    (hci_disj : ∀ ci, cin = some ci → ci ≠ b ∧ ci ≠ co)
    (s : State) (m : List Bool)
    (hco_in : s.basis co = maj3M (mbitVal a s.basis) (s.basis b) (optBit cin s.basis)) :
    let out := run (mgTop0T a cin co b) m s
    out.phase = s.phase ∧
    out.basis b = (mbitVal a s.basis ^^ s.basis b ^^ optBit cin s.basis) ∧
    out.basis co = false ∧
    ∀ q, q ≠ b → q ≠ co → out.basis q = s.basis q := by
  rcases a with ⟨aw_opt, fl⟩
  cases aw_opt with
  | none =>
    have h := mgBwd_spec ⟨none, fl⟩ cin b co hbc (fun _ h => by cases h) hci_disj s m (s.basis b) (by simp) hco_in
    simpa [mgTop0T, mgBwd] using h
  | some aw =>
    obtain ⟨hawb, hawc, hawci⟩ := ha_disj aw rfl
    cases cin with
    | none =>
      have h := mgBwd_spec ⟨some aw, fl⟩ none b co hbc ha_disj hci_disj s m (s.basis b) (by simp) hco_in
      simpa [mgTop0T, mgBwd] using h
    | some ci =>
      obtain ⟨hcib, hcic⟩ := hci_disj ci rfl
      have hawa := hawci ci rfl
      cases fl with
      | false =>
        simp only [mgTop0T, mbitVal, optBit, maj3M, Bool.false_eq_true, ↓reduceIte] at hco_in ⊢
        have hrun : run [.CX ci b, .CX ci co, .measureX co [] [.CZ aw b, .CZ ci b], .CX aw b] m s =
            run [.CX aw b] (m.drop 1)
              (run [.measureX co [] [.CZ aw b, .CZ ci b]] (m.take 1) (run [.CX ci b, .CX ci co] [] s)) := by
          rw [show ([.CX ci b, .CX ci co, .measureX co [] [.CZ aw b, .CZ ci b], .CX aw b] : Program) =
            [.CX ci b, .CX ci co] ++ ([.measureX co [] [.CZ aw b, .CZ ci b]] ++ [.CX aw b]) from rfl,
            run_append, run_append]; rfl
        rw [hrun, mg_measureX_peel co [.CZ aw b, .CZ ci b] (run [.CX ci b, .CX ci co] [] s) _ (by
          simp only [run, corrEval, writeBit_self, writeBit_of_ne _ _ hawc, writeBit_of_ne _ _ hawb,
            writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hbc.symm, writeBit_of_ne _ _ hcib,
            writeBit_of_ne _ _ hcic, hco_in]
          cases s.basis aw <;> cases s.basis b <;> cases s.basis ci <;> rfl)]
        refine ⟨by simp [run], ?_, ?_, fun q hqb hqc => ?_⟩
        · simp only [run, writeBit_self, writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hawc,
            writeBit_of_ne _ _ hawb, writeBit_of_ne _ _ hcib]
          cases s.basis aw <;> cases s.basis b <;> cases s.basis ci <;> rfl
        · simp only [run, writeBit_self, writeBit_of_ne _ _ hbc.symm]
        · simp only [run, writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqc]
      | true =>
        simp only [mgTop0T, mbitVal, optBit, maj3M, ↓reduceIte, List.cons_append, List.nil_append] at hco_in ⊢
        have hrun : run [.X aw, .CX ci b, .CX ci co, .measureX co [] [.CZ aw b, .CZ ci b], .CX aw b, .X aw] m s =
            run [.CX aw b, .X aw] (m.drop 1)
              (run [.measureX co [] [.CZ aw b, .CZ ci b]] (m.take 1) (run [.X aw, .CX ci b, .CX ci co] [] s)) := by
          rw [show ([.X aw, .CX ci b, .CX ci co, .measureX co [] [.CZ aw b, .CZ ci b], .CX aw b, .X aw] : Program) =
            [.X aw, .CX ci b, .CX ci co] ++ ([.measureX co [] [.CZ aw b, .CZ ci b]] ++ [.CX aw b, .X aw]) from rfl,
            run_append, run_append]; rfl
        rw [hrun, mg_measureX_peel co [.CZ aw b, .CZ ci b] (run [.X aw, .CX ci b, .CX ci co] [] s) _ (by
          simp only [run, corrEval, writeBit_self, writeBit_of_ne _ _ hawc, writeBit_of_ne _ _ hawc.symm,
            writeBit_of_ne _ _ hawb, writeBit_of_ne _ _ hawb.symm, writeBit_of_ne _ _ hawa.symm,
            writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hbc.symm, writeBit_of_ne _ _ hcib,
            writeBit_of_ne _ _ hcic, hco_in]
          cases s.basis aw <;> cases s.basis b <;> cases s.basis ci <;> rfl)]
        refine ⟨by simp [run], ?_, ?_, fun q hqb hqc => ?_⟩
        · simp only [run, writeBit_self, writeBit_of_ne _ _ hbc, writeBit_of_ne _ _ hawc,
            writeBit_of_ne _ _ hawb, writeBit_of_ne _ _ hawb.symm, writeBit_of_ne _ _ hawa.symm,
            writeBit_of_ne _ _ hcib]
          cases s.basis aw <;> cases s.basis b <;> cases s.basis ci <;> rfl
        · simp only [run, writeBit_self, writeBit_of_ne _ _ hbc.symm, writeBit_of_ne _ _ hawc.symm]
        · by_cases hqaw : q = aw
          · subst hqaw
            simp only [run, writeBit_self, writeBit_of_ne _ _ hawb, writeBit_of_ne _ _ hawc, Bool.not_not]
          · simp only [run, writeBit_of_ne _ _ hqaw, writeBit_of_ne _ _ hqb, writeBit_of_ne _ _ hqc]

/-! ### 2e. Cell-Level Uniform `ProgStatLe` Bounds -/

private theorem mgFwd_stat {U : List Wire} (a : MBit) (cin : Option Wire) (b co : Wire)
    (hact : cin.isSome ∨ a.wire.isSome)
    (hctx : CtxOK U ([b, co] ++ optL cin))
    (haU : ∀ aw, a.wire = some aw → aw ∈ U)
    (haDisj : ∀ aw, a.wire = some aw → aw ∉ ([b, co] ++ optL cin)) :
    ProgStatLe U (mgFwd a cin b co) ⟨1, 0, 7⟩ := by
  have hbU : b ∈ U := hctx.sub b (by simp)
  have hcoU : co ∈ U := hctx.sub co (by simp)
  have hbc : b ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
  rcases a with ⟨aw_opt, fl⟩
  cases aw_opt with
  | none =>
    simp only [Option.isSome_none, or_false] at hact
    cases cin with
    | none => simp at hact
    | some ci =>
      have hciU : ci ∈ U := hctx.sub ci (by simp)
      have hcib : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
      have hcic : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
      cases fl with
      | false =>
        exact (ProgStat.CCX hciU hbU hcoU hcib hcic hbc).toLe.of_sl_le rfl rfl (by decide)
      | true =>
        exact ((ProgStat.CX hbU hcoU hbc ++ˢ ProgStat.X hbU ++ˢ
          ProgStat.CCX hciU hbU hcoU hcib hcic hbc ++ˢ ProgStat.X hbU).toLe).of_sl_le rfl rfl (by decide)
  | some aw =>
    have hawU : aw ∈ U := haU aw rfl
    have hnd := haDisj aw rfl
    have hawb : aw ≠ b := fun h => hnd (by simp [h])
    have hawc : aw ≠ co := fun h => hnd (by simp [h])
    cases cin with
    | none =>
      have hcore : ProgStatLe U [.CCX aw b co] ⟨1, 0, 1⟩ :=
        (ProgStat.CCX hawU hbU hcoU hawb hawc hbc).toLe
      cases fl with
      | false => exact hcore.of_sl_le rfl rfl (by decide)
      | true =>
        exact (((ProgStat.X hawU).toLe.append hcore).append (ProgStat.X hawU).toLe).of_sl_le rfl rfl (by decide)
    | some ci =>
      have hciU : ci ∈ U := hctx.sub ci (by simp)
      have hcib : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
      have hcic : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
      have hcia : ci ≠ aw := fun h => hnd (by simp [h])
      have hcore : ProgStatLe U [.CX ci aw, .CX ci b, .CCX aw b co, .CX ci co, .CX ci aw] ⟨1, 0, 5⟩ :=
        ((ProgStat.CX hciU hawU hcia ++ˢ ProgStat.CX hciU hbU hcib ++ˢ
          ProgStat.CCX hawU hbU hcoU hawb hawc hbc ++ˢ ProgStat.CX hciU hcoU hcic ++ˢ
          ProgStat.CX hciU hawU hcia).of_eq rfl).toLe
      cases fl with
      | false => exact hcore.of_sl_le rfl rfl (by decide)
      | true =>
        exact (((ProgStat.X hawU).toLe.append hcore).append (ProgStat.X hawU).toLe).of_sl_le rfl rfl (by decide)

private theorem mgBwd_stat {U : List Wire} (a : MBit) (cin : Option Wire) (b co : Wire)
    (hact : cin.isSome ∨ a.wire.isSome)
    (hctx : CtxOK U ([b, co] ++ optL cin))
    (haU : ∀ aw, a.wire = some aw → aw ∈ U)
    (haDisj : ∀ aw, a.wire = some aw → aw ∉ ([b, co] ++ optL cin)) :
    ProgStatLe U (mgBwd a cin b co) ⟨0, 1, 7⟩ := by
  have hbU : b ∈ U := hctx.sub b (by simp)
  have hcoU : co ∈ U := hctx.sub co (by simp)
  have hbc : b ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
  rcases a with ⟨aw_opt, fl⟩
  cases aw_opt with
  | none =>
    simp only [Option.isSome_none, or_false] at hact
    cases cin with
    | none => simp at hact
    | some ci =>
      have hciU : ci ∈ U := hctx.sub ci (by simp)
      have hcib : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
      cases fl with
      | false =>
        exact ((ProgStat.measureX_CZ hcoU hciU hbU hcib ++ˢ
          ProgStat.CX hciU hbU hcib).toLe).of_sl_le rfl rfl (by decide)
      | true =>
        exact ((ProgStat.measureX_ZZ_CZ hcoU hciU hbU hcib ++ˢ
          ProgStat.CX hciU hbU hcib ++ˢ ProgStat.X hbU).toLe).of_sl_le rfl rfl (by decide)
  | some aw =>
    have hawU : aw ∈ U := haU aw rfl
    have hnd := haDisj aw rfl
    have hawb : aw ≠ b := fun h => hnd (by simp [h])
    cases cin with
    | none =>
      have hcore : ProgStatLe U [.measureX co [] [.CZ aw b], .CX aw b] ⟨0, 1, 3⟩ :=
        ((ProgStat.measureX_CZ hcoU hawU hbU hawb ++ˢ ProgStat.CX hawU hbU hawb).of_eq rfl).toLe
      cases fl with
      | false => exact hcore.of_sl_le rfl rfl (by decide)
      | true =>
        exact (((ProgStat.X hawU).toLe.append hcore).append (ProgStat.X hawU).toLe).of_sl_le rfl rfl (by decide)
    | some ci =>
      have hciU : ci ∈ U := hctx.sub ci (by simp)
      have hcib : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
      have hcic : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
      have hcore : ProgStatLe U [.CX ci co, .measureX co [] [.CZ aw b, .CZ ci b], .CX aw b] ⟨0, 1, 5⟩ :=
        ((ProgStat.CX hciU hcoU hcic ++ˢ ProgStat.measureX_CZ2 hcoU hawU hbU hciU hawb hcib ++ˢ
          ProgStat.CX hawU hbU hawb).of_eq rfl).toLe
      cases fl with
      | false => exact hcore.of_sl_le rfl rfl (by decide)
      | true =>
        exact (((ProgStat.X hawU).toLe.append hcore).append (ProgStat.X hawU).toLe).of_sl_le rfl rfl (by decide)

private theorem mgTop_stat {U : List Wire} (a : MBit) (cin cout : Option Wire) (b : Wire)
    (hact : cin.isSome ∨ a.wire.isSome)
    (hctx : CtxOK U ([b] ++ optL cin ++ optL cout))
    (haU : ∀ aw, a.wire = some aw → aw ∈ U)
    (haDisj : ∀ aw, a.wire = some aw → aw ∉ ([b] ++ optL cin ++ optL cout)) :
    ProgStatLe U (mgTop a cin cout b) ⟨if cout.isSome then 1 else 0, 0, 14⟩ := by
  have hbU : b ∈ U := hctx.sub b (by simp)
  rcases a with ⟨aw_opt, fl⟩
  cases cout with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, mgTop]
    clear hact
    have h2 : ProgStatLe U (if fl then [.X b] else []) ⟨0, 0, 1⟩ := by
      cases fl with
      | false => exact (ProgStatLe.nil U).of_sl_le rfl rfl (by decide)
      | true => exact (ProgStat.X hbU).toLe
    cases aw_opt with
    | none =>
      cases cin with
      | none =>
        exact ((((ProgStatLe.nil U).of_sl_le rfl rfl (by decide)).append h2).append
          ((ProgStatLe.nil U).of_sl_le rfl rfl (by decide))).of_sl_le rfl rfl (by decide)
      | some ci =>
        have hciU : ci ∈ U := hctx.sub ci (by simp)
        have hcib : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
        exact ((((ProgStatLe.nil U).of_sl_le rfl rfl (by decide)).append h2).append
          (ProgStat.CX hciU hbU hcib).toLe).of_sl_le rfl rfl (by decide)
    | some aw =>
      have hawb : aw ≠ b := fun h => haDisj aw rfl (by simp [h])
      cases cin with
      | none =>
        exact ((((ProgStat.CX (haU aw rfl) hbU hawb).toLe).append h2).append
          ((ProgStatLe.nil U).of_sl_le rfl rfl (by decide))).of_sl_le rfl rfl (by decide)
      | some ci =>
        have hciU : ci ∈ U := hctx.sub ci (by simp)
        have hcib : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
        exact ((((ProgStat.CX (haU aw rfl) hbU hawb).toLe).append h2).append
          (ProgStat.CX hciU hbU hcib).toLe).of_sl_le rfl rfl (by decide)
  | some co =>
    simp only [Option.isSome_some, ↓reduceIte, mgTop]
    have hcoU : co ∈ U := hctx.sub co (by simp)
    have hbc : b ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
    cases aw_opt with
    | none =>
      simp only [Option.isSome_none, or_false] at hact
      cases cin with
      | none => simp at hact
      | some ci =>
        have hciU : ci ∈ U := hctx.sub ci (by simp)
        have hcib : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
        have hcic : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
        cases fl with
        | false =>
          exact ((ProgStat.CCX hciU hbU hcoU hcib hcic hbc ++ˢ
            ProgStat.CX hciU hbU hcib).toLe).of_sl_le rfl rfl (by decide)
        | true =>
          exact ((ProgStat.CX hbU hcoU hbc ++ˢ ProgStat.X hbU ++ˢ
            ProgStat.CCX hciU hbU hcoU hcib hcic hbc ++ˢ
            ProgStat.CX hciU hbU hcib).toLe).of_sl_le rfl rfl (by decide)
    | some aw =>
      have hawU : aw ∈ U := haU aw rfl
      have hnd := haDisj aw rfl
      have hawb : aw ≠ b := fun h => hnd (by simp [h])
      have hawc : aw ≠ co := fun h => hnd (by simp [h])
      cases cin with
      | none =>
        have hcore : ProgStatLe U [.CCX aw b co, .CX aw b] ⟨1, 0, 2⟩ :=
          ((ProgStat.CCX hawU hbU hcoU hawb hawc hbc ++ˢ ProgStat.CX hawU hbU hawb).of_eq rfl).toLe
        cases fl with
        | false => exact hcore.of_sl_le rfl rfl (by decide)
        | true =>
          exact (((ProgStat.X hawU).toLe.append hcore).append (ProgStat.X hawU).toLe).of_sl_le rfl rfl (by decide)
      | some ci =>
        have hciU : ci ∈ U := hctx.sub ci (by simp)
        have hcib : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
        have hcic : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
        have hcia : ci ≠ aw := fun h => hnd (by simp [h])
        have hcore : ProgStatLe U [.CX ci aw, .CX ci b, .CCX aw b co, .CX ci co, .CX ci aw, .CX aw b] ⟨1, 0, 6⟩ :=
          ((ProgStat.CX hciU hawU hcia ++ˢ ProgStat.CX hciU hbU hcib ++ˢ
            ProgStat.CCX hawU hbU hcoU hawb hawc hbc ++ˢ ProgStat.CX hciU hcoU hcic ++ˢ
            ProgStat.CX hciU hawU hcia ++ˢ ProgStat.CX hawU hbU hawb).of_eq rfl).toLe
        cases fl with
        | false => exact hcore.of_sl_le rfl rfl (by decide)
        | true =>
          exact (((ProgStat.X hawU).toLe.append hcore).append (ProgStat.X hawU).toLe).of_sl_le rfl rfl (by decide)

private theorem mgTop0T_stat {U : List Wire} (a : MBit) (cin : Option Wire) (co b : Wire)
    (hact : cin.isSome ∨ a.wire.isSome)
    (hctx : CtxOK U ([b, co] ++ optL cin))
    (haU : ∀ aw, a.wire = some aw → aw ∈ U)
    (haDisj : ∀ aw, a.wire = some aw → aw ∉ ([b, co] ++ optL cin)) :
    ProgStatLe U (mgTop0T a cin co b) ⟨0, 1, 14⟩ := by
  have hbU : b ∈ U := hctx.sub b (by simp)
  have hcoU : co ∈ U := hctx.sub co (by simp)
  rcases a with ⟨aw_opt, fl⟩
  cases aw_opt with
  | none =>
    exact (mgBwd_stat ⟨none, fl⟩ cin b co hact hctx haU haDisj).of_sl_le rfl rfl (by decide)
  | some aw =>
    cases cin with
    | none =>
      exact (mgBwd_stat ⟨some aw, fl⟩ none b co hact hctx haU haDisj).of_sl_le rfl rfl (by decide)
    | some ci =>
      have hawU : aw ∈ U := haU aw rfl
      have hnd := haDisj aw rfl
      have hawb : aw ≠ b := fun h => hnd (by simp [h])
      have hciU : ci ∈ U := hctx.sub ci (by simp)
      have hcib : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
      have hcic : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; try omega)
      have hcore : ProgStatLe U [.CX ci b, .CX ci co, .measureX co [] [.CZ aw b, .CZ ci b], .CX aw b] ⟨0, 1, 6⟩ :=
        ((ProgStat.CX hciU hbU hcib ++ˢ ProgStat.CX hciU hcoU hcic ++ˢ
          ProgStat.measureX_CZ2 hcoU hawU hbU hciU hawb hcib ++ˢ
          ProgStat.CX hawU hbU hawb).of_eq rfl).toLe
      cases fl with
      | false => exact hcore.of_sl_le rfl rfl (by decide)
      | true =>
        exact (((ProgStat.X hawU).toLe.append hcore).append (ProgStat.X hawU).toLe).of_sl_le rfl rfl (by decide)

/-! ### 2f. Register-Level `addGidneyMapped` / `subGidneyMapped` Specs & `ProgStatLe` -/

private theorem full_adder_step_m (a0 b0 c0 : Bool) (aHi bHi k : Nat) :
    ((a0 ^^ b0 ^^ c0).toNat + 2 * ((bHi + aHi + (maj3M a0 b0 c0).toNat) % 2 ^ k)) =
      ((b0.toNat + 2 * bHi) + (a0.toNat + 2 * aHi) + c0.toNat) % 2 ^ (k + 1) ∧
    decide (2 ^ k ≤ bHi + aHi + (maj3M a0 b0 c0).toNat) =
      decide (2 ^ (k + 1) ≤ (b0.toNat + 2 * bHi) + (a0.toNat + 2 * aHi) + c0.toNat) := by
  have hfa : a0.toNat + b0.toNat + c0.toNat = (a0 ^^ b0 ^^ c0).toNat + 2 * (maj3M a0 b0 c0).toNat := by
    cases a0 <;> cases b0 <;> cases c0 <;> rfl
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hs0 : (a0 ^^ b0 ^^ c0).toNat < 2 := by cases (a0 ^^ b0 ^^ c0) <;> decide
  have hsum : (b0.toNat + 2 * bHi) + (a0.toNat + 2 * aHi) + c0.toNat =
      (a0 ^^ b0 ^^ c0).toNat + 2 * (bHi + aHi + (maj3M a0 b0 c0).toNat) := by omega
  rw [hsum, hpow]
  have hq := Nat.mod_add_div (bHi + aHi + (maj3M a0 b0 c0).toNat) (2 ^ k)
  have hrm := Nat.mod_lt (bHi + aHi + (maj3M a0 b0 c0).toNat) (Nat.two_pow_pos k)
  refine ⟨?_, ?_⟩
  · have hdecomp : (a0 ^^ b0 ^^ c0).toNat + 2 * (bHi + aHi + (maj3M a0 b0 c0).toNat) =
        ((a0 ^^ b0 ^^ c0).toNat + 2 * ((bHi + aHi + (maj3M a0 b0 c0).toNat) % 2 ^ k)) +
        (2 * 2 ^ k) * ((bHi + aHi + (maj3M a0 b0 c0).toNat) / 2 ^ k) := by
      have hmul := congrArg (2 * ·) hq; dsimp only at hmul; linarith
    have hlt_s : (a0 ^^ b0 ^^ c0).toNat + 2 * ((bHi + aHi + (maj3M a0 b0 c0).toNat) % 2 ^ k) < 2 * 2 ^ k := by omega
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_s]
  · by_cases hc : 2 ^ k ≤ bHi + aHi + (maj3M a0 b0 c0).toNat
    · rw [decide_eq_true hc, decide_eq_true (by omega)]
    · rw [decide_eq_false hc, decide_eq_false (by omega)]

private theorem regValueM_head_tail (A : List MBit) (b : BasisState) :
    regValueM A b = (mbitVal (A.headD ⟨none, false⟩) b).toNat + 2 * regValueM A.tail b := by
  cases A with
  | nil => simp [regValueM, mbitVal]
  | cons a as => rfl

private theorem headD_wire_mem (A : List MBit) (aw : Wire) (h : (A.headD ⟨none, false⟩).wire = some aw) :
    aw ∈ mbitWires A := by
  cases A with
  | nil => simp at h
  | cons a as =>
    rcases a with ⟨ow, fl⟩
    simp only [List.headD_cons] at h
    subst h; simp [mbitWires]

private theorem mbitWires_tail_sub (A : List MBit) :
    ∀ w ∈ mbitWires A.tail, w ∈ mbitWires A := by
  cases A with
  | nil => intro w hw; exact hw
  | cons a as =>
    rcases a with ⟨ow, fl⟩
    intro w hw
    simp only [List.tail_cons] at hw
    cases ow <;> simp [mbitWires, hw]

theorem addGidneyMapped_spec (A : List MBit) (B carries : List Wire) (cin cout : Option Wire)
    (hnd : (B ++ carries ++ optL cin ++ optL cout).Nodup)
    (hAdisj : ∀ w ∈ mbitWires A, w ∉ B ++ carries ++ optL cin ++ optL cout)
    (hB : 1 ≤ B.length) (hAB : A.length ≤ B.length) (hc : B.length - 1 ≤ carries.length)
    (s : State) (m : List Bool) (hc0 : AllZero carries s.basis) :
    let out := run (addGidneyMapped A B carries cin cout) m s
    let a := regValueM A s.basis
    let b := regValue B s.basis
    let c := optVal cin s.basis
    out.phase = s.phase ∧
    regValue B out.basis = (b + a + c) % 2 ^ B.length ∧
    (∀ co, cout = some co → out.basis co = (s.basis co ^^ decide (2 ^ B.length ≤ b + a + c))) ∧
    ∀ q, q ∉ B ++ optL cout → out.basis q = s.basis q := by
  induction B generalizing A carries cin s m with
  | nil => simp at hB
  | cons b bs ih =>
    cases bs with
    | nil =>
      have hAtail : A.tail = [] := by cases A with | nil => rfl | cons _ t => simp at hAB; exact hAB
      have hA_val : regValueM A s.basis = (mbitVal (A.headD ⟨none, false⟩) s.basis).toNat := by
        rw [regValueM_head_tail, hAtail, regValueM_nil, Nat.mul_zero, Nat.add_zero]
      have hT := mgTop_spec (A.headD ⟨none, false⟩) cin cout b
        (fun co hco => ne_of_nodup_count hnd (fun w => by simp [hco, count_cons_eq]; try omega))
        (fun aw haw =>
          have hmem := hAdisj aw (headD_wire_mem A aw haw)
          ⟨fun h => hmem (by simp [h]),
           fun co hco h => hmem (by simp [hco, h]),
           fun ci hci h => hmem (by simp [hci, h])⟩)
        (fun ci hci =>
          ⟨ne_of_nodup_count hnd (fun w => by simp [hci, count_cons_eq]; try omega),
           fun co hco => ne_of_nodup_count hnd (fun w => by simp [hci, hco, count_cons_eq]; try omega)⟩)
        s m
      simp only [addGidneyMapped, regValue_singleton_eq, List.length_singleton, Nat.pow_one,
        hA_val, optVal] at hT ⊢
      refine ⟨hT.1, ?_, fun co hco => ?_, fun q hq => hT.2.2.2 q (fun h => hq (by simp [h])) (fun co hco h => hq (by simp [hco, h]))⟩
      · rw [hT.2.1]; cases mbitVal (A.headD ⟨none, false⟩) s.basis <;> cases s.basis b <;> cases optBit cin s.basis <;> rfl
      · rw [hT.2.2.1 co hco]; cases mbitVal (A.headD ⟨none, false⟩) s.basis <;> cases s.basis b <;> cases optBit cin s.basis <;> rfl
    | cons b2 bs2 =>
      rcases carries with _ | ⟨c0, cs⟩
      · simp at hc
      simp only [addGidneyMapped, List.headD_cons, List.tail_cons]
      obtain ⟨m1, m2, m3, hrun3⟩ := run_append3 (mgFwd (A.headD ⟨none, false⟩) cin b c0)
        (addGidneyMapped A.tail (b2 :: bs2) cs (some c0) cout)
        (mgBwd (A.headD ⟨none, false⟩) cin b c0) m s
      rw [hrun3]
      have hbc0 : b ≠ c0 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have ha_d : ∀ aw, (A.headD ⟨none, false⟩).wire = some aw → aw ≠ b ∧ aw ≠ c0 ∧ (∀ ci, cin = some ci → aw ≠ ci) := fun aw haw =>
        have hmem := hAdisj aw (headD_wire_mem A aw haw)
        ⟨fun h => hmem (by simp [h]), fun h => hmem (by simp [h]), fun ci hci h => hmem (by simp [hci, h])⟩
      have hci_d : ∀ ci, cin = some ci → ci ≠ b ∧ ci ≠ c0 := fun ci hci =>
        ⟨ne_of_nodup_count hnd (fun w => by simp [hci, count_cons_eq]; try omega),
         ne_of_nodup_count hnd (fun w => by simp [hci, count_cons_eq]; try omega)⟩
      have hF := mgFwd_spec (A.headD ⟨none, false⟩) cin b c0 hbc0 ha_d hci_d s m1 (hc0 c0 (by simp))
      set s1 := run (mgFwd (A.headD ⟨none, false⟩) cin b c0) m1 s
      have hnd_rec : ((b2 :: bs2) ++ cs ++ optL (some c0) ++ optL cout).Nodup :=
        nodup_of_count_le hnd (fun w => by simp only [List.count_append, count_cons_eq, optL_some, W4_Toom4_Square.optL_some, List.count_nil]; clear * -; omega)
      have hA_rec : ∀ w ∈ mbitWires A.tail, w ∉ (b2 :: bs2) ++ cs ++ optL (some c0) ++ optL cout := fun w hw hm =>
        hAdisj w (mbitWires_tail_sub A w hw) (by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, optL_some, W4_Toom4_Square.optL_some] at hm ⊢
          rcases hm with ((h | h) | h) | h
          · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
          · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
          · subst h; exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
          · exact Or.inr h)
      have hcs0_s1 : AllZero cs s1.basis := fun w hw => by
        have hwb : w ≠ b := fun h => not_mem_of_nodup_count hnd (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (h ▸ hw)
        have hwc : w ≠ c0 := fun h => not_mem_of_nodup_count hnd (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (h ▸ hw)
        rw [hF.2.2.2 w hwb hwc]; exact hc0 w (by simp [hw])
      have hAB_tail : A.tail.length ≤ (b2 :: bs2).length := by
        cases A with | nil => simp | cons _ _ => simp at hAB ⊢; omega
      have hR := ih A.tail cs (some c0) hnd_rec hA_rec (by simp) hAB_tail (by simp at hc ⊢; omega) s1 m2 hcs0_s1
      set s2 := run (addGidneyMapped A.tail (b2 :: bs2) cs (some c0) cout) m2 s1
      have hNotRec : ∀ q, (q = b ∨ q = c0 ∨ q ∈ optL cin ∨ q ∈ mbitWires A) → q ∉ (b2 :: bs2) ++ optL cout := by
        intro q hq hm
        rcases hq with rfl | rfl | hq | hq
        · exact not_mem_of_nodup_count hnd (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hm
        · exact not_mem_of_nodup_count hnd (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hm
        · exact disj_of_count hnd (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hq hm
        · exact hAdisj q hq (by
            simp only [List.mem_append, List.mem_cons] at hm ⊢
            rcases hm with h | h
            · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
            · exact Or.inr h)
      have hB_s2 : s2.basis b = s1.basis b := hR.2.2.2 b (hNotRec b (Or.inl rfl))
      have hC0_s2 : s2.basis c0 = s1.basis c0 := hR.2.2.2 c0 (hNotRec c0 (Or.inr (Or.inl rfl)))
      have hCin_s2 : optBit cin s2.basis = optBit cin s.basis := by
        cases hci : cin with
        | none => rfl
        | some ci =>
          simp only [optBit]
          rw [hR.2.2.2 ci (hNotRec ci (Or.inr (Or.inr (Or.inl (by simp [hci]))))),
              hF.2.2.2 ci (hci_d ci hci).1 (hci_d ci hci).2]
      have hA0_s2 : mbitVal (A.headD ⟨none, false⟩) s2.basis = mbitVal (A.headD ⟨none, false⟩) s.basis := by
        unfold mbitVal
        cases haw : (A.headD ⟨none, false⟩).wire with
        | none => rfl
        | some aw =>
          dsimp only
          rw [hR.2.2.2 aw (hNotRec aw (Or.inr (Or.inr (Or.inr (headD_wire_mem A aw haw))))),
              hF.2.2.2 aw (ha_d aw haw).1 (ha_d aw haw).2.1]
      have hBwd := mgBwd_spec (A.headD ⟨none, false⟩) cin b c0 hbc0 ha_d hci_d s2 m3 (s.basis b)
        (by rw [hB_s2, hF.2.2.1, hCin_s2]) (by rw [hC0_s2, hF.2.1, hA0_s2, hCin_s2])
      set s3 := run (mgBwd (A.headD ⟨none, false⟩) cin b c0) m3 s2
      -- Arithmetic combine
      have hAt_s1 : regValueM A.tail s1.basis = regValueM A.tail s.basis :=
        regValueM_congr A.tail s1.basis s.basis (fun w hw =>
          have hm := hAdisj w (mbitWires_tail_sub A w hw)
          hF.2.2.2 w (fun h => hm (by simp [h])) (fun h => hm (by simp [h])))
      have hBs_s1 : regValue (b2 :: bs2) s1.basis = regValue (b2 :: bs2) s.basis :=
        regValue_congr (b2 :: bs2) s1.basis s.basis (fun w hw =>
          hF.2.2.2 w
            (fun h => not_mem_of_nodup_count hnd (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (h ▸ hw))
            (fun h => not_mem_of_nodup_count hnd (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (h ▸ hw)))
      have hBs_s3 : regValue (b2 :: bs2) s3.basis = regValue (b2 :: bs2) s2.basis :=
        regValue_congr (b2 :: bs2) s3.basis s2.basis (fun w hw =>
          hBwd.2.2.2 w
            (fun h => not_mem_of_nodup_count hnd (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (h ▸ hw))
            (fun h => not_mem_of_nodup_count hnd (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (h ▸ hw)))
      have hfa := full_adder_step_m (mbitVal (A.headD ⟨none, false⟩) s.basis) (s.basis b)
        (optBit cin s.basis) (regValueM A.tail s.basis) (regValue (b2 :: bs2) s.basis) (b2 :: bs2).length
      refine ⟨by rw [hBwd.1, hR.1, hF.1], ?_, fun co hco => ?_, fun q hq => ?_⟩
      · rw [regValue_cons_eq b (b2 :: bs2) s3.basis, hBwd.2.1, hA0_s2, hCin_s2, hBs_s3, hR.2.1, hAt_s1, hBs_s1,
            optVal_some, hF.2.1, regValue_cons_eq b (b2 :: bs2) s.basis, regValueM_head_tail A s.basis, optVal]
        simpa only [List.length_cons] using hfa.1
      · subst hco
        have hco_b : co ≠ b := ne_of_nodup_count hnd (fun u => by simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
        have hco_c0 : co ≠ c0 := ne_of_nodup_count hnd (fun u => by simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
        rw [hBwd.2.2.2 co hco_b hco_c0, hR.2.2.1 co rfl, hF.2.2.2 co hco_b hco_c0,
            hAt_s1, hBs_s1, optVal_some, hF.2.1, regValue_cons_eq b (b2 :: bs2) s.basis, regValueM_head_tail A s.basis, optVal]
        simpa only [List.length_cons] using congrArg (s.basis co ^^ ·) hfa.2
      · by_cases hqc0 : q = c0
        · subst hqc0; rw [hBwd.2.2.1, hc0 _ List.mem_cons_self]
        · have hqb : q ≠ b := fun h => hq (by simp [h])
          have hqrec : q ∉ (b2 :: bs2) ++ optL cout := fun hm => hq (by
            simp only [List.mem_append, List.mem_cons] at hm ⊢
            rcases hm with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h)
          rw [hBwd.2.2.2 q hqb hqc0, hR.2.2.2 q hqrec, hF.2.2.2 q hqb hqc0]

theorem addGidneyMappedCout0T_spec (A : List MBit) (B carries : List Wire) (cin : Option Wire) (co : Wire)
    (hnd : (B ++ carries ++ optL cin ++ [co]).Nodup)
    (hAdisj : ∀ w ∈ mbitWires A, w ∉ B ++ carries ++ optL cin ++ [co])
    (hB : 1 ≤ B.length) (hAB : A.length ≤ B.length) (hc : B.length - 1 ≤ carries.length)
    (s : State) (m : List Bool) (hc0 : AllZero carries s.basis)
    (hco_eq : s.basis co = decide (2 ^ B.length ≤ regValue B s.basis + regValueM A s.basis + optVal cin s.basis)) :
    let out := run (addGidneyMappedCout0T A B carries cin co) m s
    let a := regValueM A s.basis
    let b := regValue B s.basis
    let c := optVal cin s.basis
    out.phase = s.phase ∧
    regValue B out.basis = (b + a + c) % 2 ^ B.length ∧
    out.basis co = false ∧
    ∀ q, q ∉ B ++ [co] → out.basis q = s.basis q := by
  induction B generalizing A carries cin s m with
  | nil => simp at hB
  | cons b bs ih =>
    cases bs with
    | nil =>
      have hAtail : A.tail = [] := by cases A with | nil => rfl | cons _ t => simp at hAB; exact hAB
      have hA_val : regValueM A s.basis = (mbitVal (A.headD ⟨none, false⟩) s.basis).toNat := by
        rw [regValueM_head_tail, hAtail, regValueM_nil, Nat.mul_zero, Nat.add_zero]
      have hco_maj : s.basis co = maj3M (mbitVal (A.headD ⟨none, false⟩) s.basis) (s.basis b) (optBit cin s.basis) := by
        rw [hco_eq, regValue_singleton_eq, List.length_singleton, Nat.pow_one, hA_val, optVal]
        cases mbitVal (A.headD ⟨none, false⟩) s.basis <;> cases s.basis b <;> cases optBit cin s.basis <;> rfl
      have hT := mgTop0T_spec (A.headD ⟨none, false⟩) cin co b
        (ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega))
        (fun aw haw =>
          have hmem := hAdisj aw (headD_wire_mem A aw haw)
          ⟨fun h => hmem (by simp [h]), fun h => hmem (by simp [h]), fun ci hci h => hmem (by simp [hci, h])⟩)
        (fun ci hci =>
          ⟨ne_of_nodup_count hnd (fun w => by simp [hci, count_cons_eq]; try omega),
           ne_of_nodup_count hnd (fun w => by simp [hci, count_cons_eq]; try omega)⟩)
        s m hco_maj
      simp only [addGidneyMappedCout0T, regValue_singleton_eq, List.length_singleton, Nat.pow_one,
        hA_val, optVal] at hT ⊢
      refine ⟨hT.1, ?_, hT.2.2.1, fun q hq => hT.2.2.2 q (fun h => hq (by simp [h])) (fun h => hq (by simp [h]))⟩
      rw [hT.2.1]; cases mbitVal (A.headD ⟨none, false⟩) s.basis <;> cases s.basis b <;> cases optBit cin s.basis <;> rfl
    | cons b2 bs2 =>
      rcases carries with _ | ⟨c0, cs⟩
      · simp at hc
      simp only [addGidneyMappedCout0T, List.headD_cons, List.tail_cons]
      obtain ⟨m1, m2, m3, hrun3⟩ := run_append3 (mgFwd (A.headD ⟨none, false⟩) cin b c0)
        (addGidneyMappedCout0T A.tail (b2 :: bs2) cs (some c0) co)
        (mgBwd (A.headD ⟨none, false⟩) cin b c0) m s
      rw [hrun3]
      have hbc0 : b ≠ c0 := ne_of_nodup_count hnd (fun w => by simp [count_cons_eq]; try omega)
      have ha_d : ∀ aw, (A.headD ⟨none, false⟩).wire = some aw → aw ≠ b ∧ aw ≠ c0 ∧ (∀ ci, cin = some ci → aw ≠ ci) := fun aw haw =>
        have hmem := hAdisj aw (headD_wire_mem A aw haw)
        ⟨fun h => hmem (by simp [h]), fun h => hmem (by simp [h]), fun ci hci h => hmem (by simp [hci, h])⟩
      have hci_d : ∀ ci, cin = some ci → ci ≠ b ∧ ci ≠ c0 := fun ci hci =>
        ⟨ne_of_nodup_count hnd (fun w => by simp [hci, count_cons_eq]; try omega),
         ne_of_nodup_count hnd (fun w => by simp [hci, count_cons_eq]; try omega)⟩
      have hF := mgFwd_spec (A.headD ⟨none, false⟩) cin b c0 hbc0 ha_d hci_d s m1 (hc0 c0 (by simp))
      set s1 := run (mgFwd (A.headD ⟨none, false⟩) cin b c0) m1 s
      have hAt_s1 : regValueM A.tail s1.basis = regValueM A.tail s.basis :=
        regValueM_congr A.tail s1.basis s.basis (fun w hw =>
          have hm := hAdisj w (mbitWires_tail_sub A w hw)
          hF.2.2.2 w (fun h => hm (by simp [h])) (fun h => hm (by simp [h])))
      have hBs_s1 : regValue (b2 :: bs2) s1.basis = regValue (b2 :: bs2) s.basis :=
        regValue_congr (b2 :: bs2) s1.basis s.basis (fun w hw =>
          hF.2.2.2 w
            (fun h => not_mem_of_nodup_count hnd (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (h ▸ hw))
            (fun h => not_mem_of_nodup_count hnd (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (h ▸ hw)))
      have hfa := full_adder_step_m (mbitVal (A.headD ⟨none, false⟩) s.basis) (s.basis b)
        (optBit cin s.basis) (regValueM A.tail s.basis) (regValue (b2 :: bs2) s.basis) (b2 :: bs2).length
      have hco_b : co ≠ b := ne_of_nodup_count hnd (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
      have hco_c0 : co ≠ c0 := ne_of_nodup_count hnd (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
      have hco_s1 : s1.basis co = decide (2 ^ (b2 :: bs2).length ≤ regValue (b2 :: bs2) s1.basis + regValueM A.tail s1.basis + optVal (some c0) s1.basis) := by
        rw [hF.2.2.2 co hco_b hco_c0, hco_eq, hAt_s1, hBs_s1, optVal_some, hF.2.1,
            regValue_cons_eq b (b2 :: bs2) s.basis, regValueM_head_tail A s.basis, optVal, List.length_cons]
        exact hfa.2.symm
      have hnd_rec : ((b2 :: bs2) ++ cs ++ optL (some c0) ++ [co]).Nodup :=
        nodup_of_count_le hnd (fun w => by simp only [List.count_append, count_cons_eq, optL_some, W4_Toom4_Square.optL_some, List.count_nil]; clear * -; omega)
      have hA_rec : ∀ w ∈ mbitWires A.tail, w ∉ (b2 :: bs2) ++ cs ++ optL (some c0) ++ [co] := fun w hw hm =>
        hAdisj w (mbitWires_tail_sub A w hw) (by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, optL_some, W4_Toom4_Square.optL_some] at hm ⊢
          rcases hm with ((h | h) | h) | h
          · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
          · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
          · subst h; exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
          · exact Or.inr h)
      have hcs0_s1 : AllZero cs s1.basis := fun w hw => by
        have hwb : w ≠ b := fun h => not_mem_of_nodup_count hnd (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (h ▸ hw)
        have hwc : w ≠ c0 := fun h => not_mem_of_nodup_count hnd (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (h ▸ hw)
        rw [hF.2.2.2 w hwb hwc]; exact hc0 w (by simp [hw])
      have hAB_tail : A.tail.length ≤ (b2 :: bs2).length := by
        cases A with | nil => simp | cons _ _ => simp at hAB ⊢; omega
      have hR := ih A.tail cs (some c0) hnd_rec hA_rec (by simp) hAB_tail (by simp at hc ⊢; omega) s1 m2 hcs0_s1 hco_s1
      set s2 := run (addGidneyMappedCout0T A.tail (b2 :: bs2) cs (some c0) co) m2 s1
      have hNotRec : ∀ q, (q = b ∨ q = c0 ∨ q ∈ optL cin ∨ q ∈ mbitWires A) → q ∉ (b2 :: bs2) ++ [co] := by
        intro q hq hm
        rcases hq with rfl | rfl | hq | hq
        · exact not_mem_of_nodup_count hnd (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hm
        · exact not_mem_of_nodup_count hnd (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hm
        · exact disj_of_count hnd (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hq hm
        · exact hAdisj q hq (by
            simp only [List.mem_append, List.mem_cons] at hm ⊢
            rcases hm with h | h
            · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
            · exact Or.inr h)
      have hB_s2 : s2.basis b = s1.basis b := hR.2.2.2 b (hNotRec b (Or.inl rfl))
      have hC0_s2 : s2.basis c0 = s1.basis c0 := hR.2.2.2 c0 (hNotRec c0 (Or.inr (Or.inl rfl)))
      have hCin_s2 : optBit cin s2.basis = optBit cin s.basis := by
        cases hci : cin with
        | none => rfl
        | some ci =>
          simp only [optBit]
          rw [hR.2.2.2 ci (hNotRec ci (Or.inr (Or.inr (Or.inl (by simp [hci]))))),
              hF.2.2.2 ci (hci_d ci hci).1 (hci_d ci hci).2]
      have hA0_s2 : mbitVal (A.headD ⟨none, false⟩) s2.basis = mbitVal (A.headD ⟨none, false⟩) s.basis := by
        unfold mbitVal
        cases haw : (A.headD ⟨none, false⟩).wire with
        | none => rfl
        | some aw =>
          dsimp only
          rw [hR.2.2.2 aw (hNotRec aw (Or.inr (Or.inr (Or.inr (headD_wire_mem A aw haw))))),
              hF.2.2.2 aw (ha_d aw haw).1 (ha_d aw haw).2.1]
      have hBwd := mgBwd_spec (A.headD ⟨none, false⟩) cin b c0 hbc0 ha_d hci_d s2 m3 (s.basis b)
        (by rw [hB_s2, hF.2.2.1, hCin_s2]) (by rw [hC0_s2, hF.2.1, hA0_s2, hCin_s2])
      set s3 := run (mgBwd (A.headD ⟨none, false⟩) cin b c0) m3 s2
      have hBs_s3 : regValue (b2 :: bs2) s3.basis = regValue (b2 :: bs2) s2.basis :=
        regValue_congr (b2 :: bs2) s3.basis s2.basis (fun w hw =>
          hBwd.2.2.2 w
            (fun h => not_mem_of_nodup_count hnd (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (h ▸ hw))
            (fun h => not_mem_of_nodup_count hnd (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (h ▸ hw)))
      refine ⟨by rw [hBwd.1, hR.1, hF.1], ?_, ?_, fun q hq => ?_⟩
      · rw [regValue_cons_eq b (b2 :: bs2) s3.basis, hBwd.2.1, hA0_s2, hCin_s2, hBs_s3, hR.2.1, hAt_s1, hBs_s1,
            optVal_some, hF.2.1, regValue_cons_eq b (b2 :: bs2) s.basis, regValueM_head_tail A s.basis, optVal]
        simpa only [List.length_cons] using hfa.1
      · rw [hBwd.2.2.2 co hco_b hco_c0, hR.2.2.1]
      · by_cases hqc0 : q = c0
        · subst hqc0; rw [hBwd.2.2.1, hc0 _ List.mem_cons_self]
        · have hqb : q ≠ b := fun h => hq (by simp [h])
          have hqrec : q ∉ (b2 :: bs2) ++ [co] := fun hm => hq (by
            simp only [List.mem_append, List.mem_cons] at hm ⊢
            rcases hm with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h)
          rw [hBwd.2.2.2 q hqb hqc0, hR.2.2.2 q hqrec, hF.2.2.2 q hqb hqc0]

private theorem sub_compl_arith (b a c M : Nat) (hb : b < M) (ha : a < M) (hc : c ≤ 1) :
    M - 1 - (M - 1 - b + a + c) % M = (b + M - a - c) % M ∧
    decide (M ≤ M - 1 - b + a + c) = decide (b < a + c) := by
  by_cases hlt : b < a + c
  · refine ⟨?_, by rw [decide_eq_true hlt, decide_eq_true (by omega)]⟩
    have h1 : (M - 1 - b + a + c) % M = a + c - b - 1 := by
      have : M - 1 - b + a + c = (a + c - b - 1) + M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : b + M - a - c < M := by omega
    rw [h1, Nat.mod_eq_of_lt h2]; omega
  · refine ⟨?_, by rw [decide_eq_false hlt, decide_eq_false (by omega)]⟩
    have h1 : M - 1 - b + a + c < M := by omega
    have h2 : b + M - a - c = (b - a - c) + M := by omega
    have h3 : b - a - c < M := by omega
    rw [Nat.mod_eq_of_lt h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt h3]; omega

theorem subGidneyMapped_spec (A : List MBit) (B carries : List Wire) (cin cout : Option Wire)
    (hnd : (B ++ carries ++ optL cin ++ optL cout).Nodup)
    (hAdisj : ∀ w ∈ mbitWires A, w ∉ B ++ carries ++ optL cin ++ optL cout)
    (hB : 1 ≤ B.length) (hAB : A.length ≤ B.length) (hc : B.length - 1 ≤ carries.length)
    (s : State) (m : List Bool) (hc0 : AllZero carries s.basis) :
    let out := run (subGidneyMapped A B carries cin cout) m s
    let a := regValueM A s.basis
    let b := regValue B s.basis
    let c := optVal cin s.basis
    out.phase = s.phase ∧
    regValue B out.basis = (b + 2 ^ B.length - a - c) % 2 ^ B.length ∧
    (∀ co, cout = some co → out.basis co = (s.basis co ^^ decide (b < a + c))) ∧
    ∀ q, q ∉ B ++ optL cout → out.basis q = s.basis q := by
  unfold subGidneyMapped
  obtain ⟨m1, m2, m3, hrun3⟩ := run_append3 (notReg B) (addGidneyMapped A B carries cin cout) (notReg B) m s
  rw [hrun3]
  have hBnd : B.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; clear * -; omega)
  have hN1 := notReg_spec B hBnd s m1
  set s1 := run (notReg B) m1 s
  have hB_s1 : regValue B s1.basis = 2 ^ B.length - 1 - regValue B s.basis := hN1.2.1
  have hA_s1 : regValueM A s1.basis = regValueM A s.basis :=
    regValueM_congr A s1.basis s.basis (fun w hw => hN1.2.2 w (fun hm => hAdisj w hw (by simp [hm])))
  have hCin_s1 : optVal cin s1.basis = optVal cin s.basis := by
    cases cin with
    | none => rfl
    | some ci =>
      simp only [optVal, optBit]
      rw [hN1.2.2 ci (disj_of_count hnd (fun u => by simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : ci ∈ [ci]))]
  have hcs_s1 : AllZero carries s1.basis := fun w hw => by
    rw [hN1.2.2 w (disj_of_count hnd (fun u => by simp only [List.count_append]; clear * -; omega) hw)]; exact hc0 w hw
  have hAdd := addGidneyMapped_spec A B carries cin cout hnd hAdisj hB hAB hc s1 m2 hcs_s1
  set s2 := run (addGidneyMapped A B carries cin cout) m2 s1
  have hN2 := notReg_spec B hBnd s2 m3
  set s3 := run (notReg B) m3 s2
  have hB_s3 : regValue B s3.basis = 2 ^ B.length - 1 - regValue B s2.basis := hN2.2.1
  have ha_lt : regValueM A s.basis < 2 ^ B.length :=
    Nat.lt_of_lt_of_le (regValueM_lt A s.basis) (Nat.pow_le_pow_right (by omega) hAB)
  have hsc := sub_compl_arith (regValue B s.basis) (regValueM A s.basis) (optVal cin s.basis) (2 ^ B.length)
    (regValue_lt B s.basis) ha_lt (by cases cin <;> simp [optVal, optBit]; exact Bool.toNat_le _)
  refine ⟨by rw [hN2.1, hAdd.1, hN1.1], ?_, fun co hco => ?_, fun q hq => ?_⟩
  · rw [hB_s3, hAdd.2.1, hB_s1, hA_s1, hCin_s1]; exact hsc.1
  · subst hco
    have hcoB : co ∉ B := disj_of_count hnd (fun u => by simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : co ∈ [co])
    rw [hN2.2.2 co hcoB, hAdd.2.2.1 co rfl, hN1.2.2 co hcoB, hB_s1, hA_s1, hCin_s1, hsc.2]
  · have hqB : q ∉ B := fun hm => hq (List.mem_append_left _ hm)
    rw [hN2.2.2 q hqB, hAdd.2.2.2 q hq, hN1.2.2 q hqB]

theorem subGidneyMappedCout0T_spec (A : List MBit) (B carries : List Wire) (cin : Option Wire) (co : Wire)
    (hnd : (B ++ carries ++ optL cin ++ [co]).Nodup)
    (hAdisj : ∀ w ∈ mbitWires A, w ∉ B ++ carries ++ optL cin ++ [co])
    (hB : 1 ≤ B.length) (hAB : A.length ≤ B.length) (hc : B.length - 1 ≤ carries.length)
    (s : State) (m : List Bool) (hc0 : AllZero carries s.basis)
    (hco_eq : s.basis co = decide (regValue B s.basis < regValueM A s.basis + optVal cin s.basis)) :
    let out := run (subGidneyMappedCout0T A B carries cin co) m s
    let a := regValueM A s.basis
    let b := regValue B s.basis
    let c := optVal cin s.basis
    out.phase = s.phase ∧
    regValue B out.basis = (b + 2 ^ B.length - a - c) % 2 ^ B.length ∧
    out.basis co = false ∧
    ∀ q, q ∉ B ++ [co] → out.basis q = s.basis q := by
  unfold subGidneyMappedCout0T
  obtain ⟨m1, m2, m3, hrun3⟩ := run_append3 (notReg B) (addGidneyMappedCout0T A B carries cin co) (notReg B) m s
  rw [hrun3]
  have hBnd : B.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; clear * -; omega)
  have hN1 := notReg_spec B hBnd s m1
  set s1 := run (notReg B) m1 s
  have hB_s1 : regValue B s1.basis = 2 ^ B.length - 1 - regValue B s.basis := hN1.2.1
  have hA_s1 : regValueM A s1.basis = regValueM A s.basis :=
    regValueM_congr A s1.basis s.basis (fun w hw => hN1.2.2 w (fun hm => hAdisj w hw (by simp [hm])))
  have hCin_s1 : optVal cin s1.basis = optVal cin s.basis := by
    cases cin with
    | none => rfl
    | some ci =>
      simp only [optVal, optBit]
      rw [hN1.2.2 ci (disj_of_count hnd (fun u => by simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : ci ∈ [ci]))]
  have hcs_s1 : AllZero carries s1.basis := fun w hw => by
    rw [hN1.2.2 w (disj_of_count hnd (fun u => by simp only [List.count_append]; clear * -; omega) hw)]; exact hc0 w hw
  have ha_lt : regValueM A s.basis < 2 ^ B.length :=
    Nat.lt_of_lt_of_le (regValueM_lt A s.basis) (Nat.pow_le_pow_right (by omega) hAB)
  have hsc := sub_compl_arith (regValue B s.basis) (regValueM A s.basis) (optVal cin s.basis) (2 ^ B.length)
    (regValue_lt B s.basis) ha_lt (by cases cin <;> simp [optVal, optBit]; exact Bool.toNat_le _)
  have hcoB : co ∉ B := disj_of_count hnd (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : co ∈ [co])
  have hco_s1 : s1.basis co = decide (2 ^ B.length ≤ regValue B s1.basis + regValueM A s1.basis + optVal cin s1.basis) := by
    rw [hN1.2.2 co hcoB, hco_eq, hB_s1, hA_s1, hCin_s1, hsc.2]
  have hAdd := addGidneyMappedCout0T_spec A B carries cin co hnd hAdisj hB hAB hc s1 m2 hcs_s1 hco_s1
  set s2 := run (addGidneyMappedCout0T A B carries cin co) m2 s1
  have hN2 := notReg_spec B hBnd s2 m3
  set s3 := run (notReg B) m3 s2
  have hB_s3 : regValue B s3.basis = 2 ^ B.length - 1 - regValue B s2.basis := hN2.2.1
  refine ⟨by rw [hN2.1, hAdd.1, hN1.1], ?_, ?_, fun q hq => ?_⟩
  · rw [hB_s3, hAdd.2.1, hB_s1, hA_s1, hCin_s1]; exact hsc.1
  · rw [hN2.2.2 co hcoB, hAdd.2.2.1]
  · have hqB : q ∉ B := fun hm => hq (List.mem_append_left _ hm)
    rw [hN2.2.2 q hqB, hAdd.2.2.2 q hq, hN1.2.2 q hqB]

theorem addGidneyMapped_stat {U : List Wire} (A : List MBit) (B carries : List Wire)
    (cin cout : Option Wire)
    (hctx : CtxOK U (B ++ carries ++ optL cin ++ optL cout))
    (hAU : ∀ w ∈ mbitWires A, w ∈ U)
    (hAdisj : ∀ w ∈ mbitWires A, w ∉ B ++ carries ++ optL cin ++ optL cout)
    (hB : 1 ≤ B.length) (hc : B.length - 1 ≤ carries.length)
    (hact : cin.isSome ∨ (A.headD ⟨none, false⟩).wire.isSome) :
    ProgStatLe U (addGidneyMapped A B carries cin cout)
      ⟨B.length - (if cout.isSome then 0 else 1), B.length - 1, 14 * B.length⟩ := by
  induction B generalizing A carries cin with
  | nil => simp at hB
  | cons b bs ih =>
    cases bs with
    | nil =>
      simp only [addGidneyMapped, List.length_singleton, Nat.mul_one]
      have hT := mgTop_stat (A.headD ⟨none, false⟩) cin cout b hact
        (hctx.of_count_le fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
        (fun aw haw => hAU aw (headD_wire_mem A aw haw))
        (fun aw haw hm => hAdisj aw (headD_wire_mem A aw haw) (by
          simp only [List.mem_append, List.mem_cons] at hm ⊢
          rcases hm with (h | h) | h
          · exact Or.inl (Or.inl (Or.inl h))
          · exact Or.inl (Or.inr h)
          · exact Or.inr h))
      cases cout <;> exact hT.of_sl_le rfl rfl (by simp)
    | cons b2 bs2 =>
      rcases carries with _ | ⟨c0, cs⟩
      · simp at hc
      simp only [addGidneyMapped, List.headD_cons, List.tail_cons]
      have hF := mgFwd_stat (A.headD ⟨none, false⟩) cin b c0 hact
        (hctx.of_count_le fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
        (fun aw haw => hAU aw (headD_wire_mem A aw haw))
        (fun aw haw hm => hAdisj aw (headD_wire_mem A aw haw) (by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
          rcases hm with (rfl | rfl) | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
          · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr h)))
      have hBwd := mgBwd_stat (A.headD ⟨none, false⟩) cin b c0 hact
        (hctx.of_count_le fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
        (fun aw haw => hAU aw (headD_wire_mem A aw haw))
        (fun aw haw hm => hAdisj aw (headD_wire_mem A aw haw) (by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
          rcases hm with (rfl | rfl) | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
          · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr h)))
      have hR := ih A.tail cs (some c0)
        (hctx.of_count_le fun w => by simp only [List.count_append, count_cons_eq, optL_some, W4_Toom4_Square.optL_some, List.count_nil]; clear * -; omega)
        (fun w hw => hAU w (mbitWires_tail_sub A w hw))
        (fun w hw hm => hAdisj w (mbitWires_tail_sub A w hw) (by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, optL_some, W4_Toom4_Square.optL_some] at hm ⊢
          rcases hm with ((h | h) | h) | h
          · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
          · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
          · subst h; exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
          · exact Or.inr h))
        (by simp) (by simp at hc ⊢; omega) (Or.inl rfl)
      exact ((hF.append hR).append hBwd).of_sl_le
        (by simp only [Counts.add, List.length_cons]; cases cout <;> simp <;> omega)
        (by simp only [Counts.add, List.length_cons]; omega)
        (by simp only [Counts.add, List.length_cons]; omega)

theorem addGidneyMappedCout0T_stat {U : List Wire} (A : List MBit) (B carries : List Wire)
    (cin : Option Wire) (co : Wire)
    (hctx : CtxOK U (B ++ carries ++ optL cin ++ [co]))
    (hAU : ∀ w ∈ mbitWires A, w ∈ U)
    (hAdisj : ∀ w ∈ mbitWires A, w ∉ B ++ carries ++ optL cin ++ [co])
    (hB : 1 ≤ B.length) (hc : B.length - 1 ≤ carries.length)
    (hact : cin.isSome ∨ (A.headD ⟨none, false⟩).wire.isSome) :
    ProgStatLe U (addGidneyMappedCout0T A B carries cin co)
      ⟨B.length - 1, B.length, 14 * B.length⟩ := by
  induction B generalizing A carries cin with
  | nil => simp at hB
  | cons b bs ih =>
    cases bs with
    | nil =>
      simp only [addGidneyMappedCout0T, List.length_singleton, Nat.mul_one]
      exact (mgTop0T_stat (A.headD ⟨none, false⟩) cin co b hact
        (hctx.of_count_le fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
        (fun aw haw => hAU aw (headD_wire_mem A aw haw))
        (fun aw haw hm => hAdisj aw (headD_wire_mem A aw haw) (by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
          rcases hm with (rfl | rfl) | h
          · exact Or.inl (Or.inl (Or.inl rfl))
          · exact Or.inr rfl
          · exact Or.inl (Or.inr h)))).of_sl_le rfl rfl (by decide)
    | cons b2 bs2 =>
      rcases carries with _ | ⟨c0, cs⟩
      · simp at hc
      simp only [addGidneyMappedCout0T, List.headD_cons, List.tail_cons]
      have hF := mgFwd_stat (A.headD ⟨none, false⟩) cin b c0 hact
        (hctx.of_count_le fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
        (fun aw haw => hAU aw (headD_wire_mem A aw haw))
        (fun aw haw hm => hAdisj aw (headD_wire_mem A aw haw) (by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
          rcases hm with (rfl | rfl) | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
          · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr h)))
      have hBwd := mgBwd_stat (A.headD ⟨none, false⟩) cin b c0 hact
        (hctx.of_count_le fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
        (fun aw haw => hAU aw (headD_wire_mem A aw haw))
        (fun aw haw hm => hAdisj aw (headD_wire_mem A aw haw) (by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
          rcases hm with (rfl | rfl) | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
          · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
          · exact Or.inl (Or.inr h)))
      have hR := ih A.tail cs (some c0)
        (hctx.of_count_le fun w => by simp only [List.count_append, count_cons_eq, optL_some, W4_Toom4_Square.optL_some, List.count_nil]; clear * -; omega)
        (fun w hw => hAU w (mbitWires_tail_sub A w hw))
        (fun w hw hm => hAdisj w (mbitWires_tail_sub A w hw) (by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, optL_some, W4_Toom4_Square.optL_some] at hm ⊢
          rcases hm with ((h | h) | h) | h
          · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
          · exact Or.inl (Or.inl (Or.inr (Or.inr h)))
          · subst h; exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
          · exact Or.inr h))
        (by simp) (by simp at hc ⊢; omega) (Or.inl rfl)
      exact ((hF.append hR).append hBwd).of_sl_le
        (by simp only [Counts.add, List.length_cons]; omega)
        (by simp only [Counts.add, List.length_cons]; omega)
        (by simp only [Counts.add, List.length_cons]; omega)

theorem subGidneyMapped_stat {U : List Wire} (A : List MBit) (B carries : List Wire)
    (cin cout : Option Wire)
    (hctx : CtxOK U (B ++ carries ++ optL cin ++ optL cout))
    (hAU : ∀ w ∈ mbitWires A, w ∈ U)
    (hAdisj : ∀ w ∈ mbitWires A, w ∉ B ++ carries ++ optL cin ++ optL cout)
    (hB : 1 ≤ B.length) (hc : B.length - 1 ≤ carries.length)
    (hact : cin.isSome ∨ (A.headD ⟨none, false⟩).wire.isSome) :
    ProgStatLe U (subGidneyMapped A B carries cin cout)
      ⟨B.length - (if cout.isSome then 0 else 1), B.length - 1, 16 * B.length⟩ := by
  have hN := (notReg_stat B (fun w hw => hctx.sub w (by simp [hw]))).toLe
  have hA := addGidneyMapped_stat A B carries cin cout hctx hAU hAdisj hB hc hact
  exact ((hN.append hA).append hN).of_sl_le
    (by simp [Counts.add]) (by simp [Counts.add]) (by simp [Counts.add]; omega)

theorem subGidneyMappedCout0T_stat {U : List Wire} (A : List MBit) (B carries : List Wire)
    (cin : Option Wire) (co : Wire)
    (hctx : CtxOK U (B ++ carries ++ optL cin ++ [co]))
    (hAU : ∀ w ∈ mbitWires A, w ∈ U)
    (hAdisj : ∀ w ∈ mbitWires A, w ∉ B ++ carries ++ optL cin ++ [co])
    (hB : 1 ≤ B.length) (hc : B.length - 1 ≤ carries.length)
    (hact : cin.isSome ∨ (A.headD ⟨none, false⟩).wire.isSome) :
    ProgStatLe U (subGidneyMappedCout0T A B carries cin co)
      ⟨B.length - 1, B.length, 16 * B.length⟩ := by
  have hN := (notReg_stat B (fun w hw => hctx.sub w (by simp [hw]))).toLe
  have hA := addGidneyMappedCout0T_stat A B carries cin co hctx hAU hAdisj hB hc hact
  exact ((hN.append hA).append hN).of_sl_le
    (by simp [Counts.add]) (by simp [Counts.add]) (by simp [Counts.add]; omega)

/-! ### 2g. Banked `addKBCMapped` / `addKBCMappedRev` / `rsubKBCMapped` / `rsubKBCMappedRev` -/

def addKBCMappedAux (fuel : Nat) (A : List MBit) (B : List Wire) (pos : Nat)
    (curCin cout : Option Wire) (pool : Pool) : Program × List BankEntry × Pool :=
  match fuel with
  | 0 => ([], [], pool)
  | fuel' + 1 =>
    let n := B.length
    if pos ≥ n then ([], [], pool)
    else
      let rem := n - pos
      let av := pool.length
      if rem - 1 ≤ av then
        let (cs, p1) := alloc (rem - 1) pool
        let prg := addGidneyMapped (sliceM A pos n) (slice B pos n) cs curCin cout
        (prg, [], release cs p1)
      else
        let bsz := av
        let (kc, p1) := alloc1 pool
        let (cs, p2) := alloc (bsz - 1) p1
        let prg1 := addGidneyMapped (sliceM A pos (pos + bsz)) (slice B pos (pos + bsz)) cs curCin (some kc)
        let p3 := release cs p2
        let (prg2, kept2, p4) := addKBCMappedAux fuel' A B (pos + bsz) (some kc) cout p3
        (prg1 ++ prg2, ⟨pos, bsz, kc⟩ :: kept2, p4)

def addKBCMapped (A : List MBit) (B : List Wire) (cin cout : Option Wire) (pool : Pool) :
    Program × List BankEntry × Pool :=
  addKBCMappedAux B.length A B 0 cin cout pool

def addKBCMappedRevLoopGen (clearTop : Bool) (A : List MBit) (B : List Wire) :
    List RevBank → Pool → Program × Pool
  | [], pool => ([], pool)
  | bk :: bks, pool =>
    let (cs, p1) := alloc (bk.bsz - 1) pool
    let subA := sliceM A bk.pos (bk.pos + bk.bsz)
    let subB := slice B bk.pos (bk.pos + bk.bsz)
    let prg1 :=
      if bk.isKept || clearTop then
        match bk.bcout with
        | some co => subGidneyMappedCout0T subA subB cs bk.bcin co
        | none => subGidneyMapped subA subB cs bk.bcin none
      else
        subGidneyMapped subA subB cs bk.bcin bk.bcout
    let p2 := release cs p1
    let p3 := match bk.isKept, bk.bcout with
      | true, some kc => release1 kc p2
      | _, _ => p2
    let (prg2, p4) := addKBCMappedRevLoopGen clearTop A B bks p3
    (prg1 ++ prg2, p4)

def addKBCMappedRev (A : List MBit) (B : List Wire) (kept : List BankEntry)
    (cin cout : Option Wire) (pool : Pool) : Program × Pool :=
  addKBCMappedRevLoopGen false A B (buildRevBanks B.length 0 cin cout kept).reverse pool

def addKBCMappedRevCout0T (A : List MBit) (B : List Wire) (kept : List BankEntry)
    (cin : Option Wire) (co : Wire) (pool : Pool) : Program × Pool :=
  addKBCMappedRevLoopGen true A B (buildRevBanks B.length 0 cin (some co) kept).reverse pool

def rsubKBCMapped (A : List MBit) (dst : List Wire) (pool : Pool) :
    Program × List BankEntry × Pool :=
  let (w1, p1) := alloc1 pool
  let (prg, kept, p2) := addKBCMapped A dst (some w1) none p1
  let p3 := release1 w1 p2
  (notReg dst ++ [.X w1] ++ prg ++ [.X w1], kept, p3)

def rsubKBCMappedRev (A : List MBit) (dst : List Wire) (kept : List BankEntry) (pool : Pool) :
    Program × Pool :=
  let (w1, p1) := alloc1 pool
  let (prg, p2) := addKBCMappedRev A dst kept (some w1) none p1
  let p3 := release1 w1 p2
  ([.X w1] ++ prg ++ [.X w1] ++ notReg dst, p3)

/-! ### 2h. Semantic Specs for `addKBCMapped` / `addKBCMappedRev` / `rsubKBCMapped` -/

private theorem carry_split_iff_m (a b c0 : Nat) (hc : c0 ≤ 1) (k1 k2 : Nat) :
    let cMid := (decide (2 ^ k1 ≤ a % 2 ^ k1 + b % 2 ^ k1 + c0)).toNat
    (a % 2 ^ (k1 + k2) + b % 2 ^ (k1 + k2) + c0) % 2 ^ (k1 + k2) =
      (a % 2 ^ k1 + b % 2 ^ k1 + c0) % 2 ^ k1 +
      2 ^ k1 * (((a / 2 ^ k1) % 2 ^ k2 + (b / 2 ^ k1) % 2 ^ k2 + cMid) % 2 ^ k2) ∧
    decide (2 ^ (k1 + k2) ≤ a % 2 ^ (k1 + k2) + b % 2 ^ (k1 + k2) + c0) =
      decide (2 ^ k2 ≤ (a / 2 ^ k1) % 2 ^ k2 + (b / 2 ^ k1) % 2 ^ k2 + cMid) := by
  dsimp only
  have hda : a % 2 ^ (k1 + k2) = a % 2 ^ k1 + 2 ^ k1 * ((a / 2 ^ k1) % 2 ^ k2) := by
    rw [Nat.pow_add]
    have h1 := (Nat.mod_add_div (a % (2 ^ k1 * 2 ^ k2)) (2 ^ k1)).symm
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at h1
    exact h1
  have hdb : b % 2 ^ (k1 + k2) = b % 2 ^ k1 + 2 ^ k1 * ((b / 2 ^ k1) % 2 ^ k2) := by
    rw [Nat.pow_add]
    have h1 := (Nat.mod_add_div (b % (2 ^ k1 * 2 ^ k2)) (2 ^ k1)).symm
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at h1
    exact h1
  have hsum : a % 2 ^ (k1 + k2) + b % 2 ^ (k1 + k2) + c0 =
      (a % 2 ^ k1 + b % 2 ^ k1 + c0) + 2 ^ k1 * ((a / 2 ^ k1) % 2 ^ k2 + (b / 2 ^ k1) % 2 ^ k2) := by
    rw [hda, hdb]; ring
  set lo := a % 2 ^ k1 + b % 2 ^ k1 + c0
  set hi := (a / 2 ^ k1) % 2 ^ k2 + (b / 2 ^ k1) % 2 ^ k2
  have hlo_lt : lo < 2 * 2 ^ k1 := by
    have h1 := Nat.mod_lt a (Nat.two_pow_pos k1); have h2 := Nat.mod_lt b (Nat.two_pow_pos k1); omega
  have hdiv_lo : lo / 2 ^ k1 = (decide (2 ^ k1 ≤ lo)).toNat := by
    by_cases h : 2 ^ k1 ≤ lo
    · rw [decide_eq_true h, Bool.toNat_true]
      have hd := Nat.div_add_mod lo (2 ^ k1)
      have hm := Nat.mod_lt lo (Nat.two_pow_pos k1)
      have hge1 : 1 ≤ lo / 2 ^ k1 := by
        by_contra h0
        have hz : lo / 2 ^ k1 = 0 := Nat.eq_zero_of_not_pos h0
        rw [hz, Nat.mul_zero, Nat.zero_add] at hd; omega
      have hlt2 : lo / 2 ^ k1 < 2 := by
        by_contra h2
        have h2' : 2 ≤ lo / 2 ^ k1 := Nat.le_of_not_lt h2
        have hmul : 2 ^ k1 * 2 ≤ 2 ^ k1 * (lo / 2 ^ k1) := Nat.mul_le_mul_left (2 ^ k1) h2'
        omega
      omega
    · rw [decide_eq_false h, Bool.toNat_false]; exact Nat.div_eq_of_lt (by omega)
  have hlo_dec : lo = lo % 2 ^ k1 + 2 ^ k1 * (decide (2 ^ k1 ≤ lo)).toNat := by
    rw [← hdiv_lo, Nat.mod_add_div]
  have htot : lo + 2 ^ k1 * hi = lo % 2 ^ k1 + 2 ^ k1 * (hi + (decide (2 ^ k1 ≤ lo)).toNat) := by
    conv_lhs => rw [hlo_dec]
    ring
  rw [hsum, htot, Nat.pow_add]
  have hrm := Nat.mod_lt lo (Nat.two_pow_pos k1)
  refine ⟨?_, ?_⟩
  · have hq := Nat.mod_add_div (hi + (decide (2 ^ k1 ≤ lo)).toNat) (2 ^ k2)
    have hrew : lo % 2 ^ k1 + 2 ^ k1 * (hi + (decide (2 ^ k1 ≤ lo)).toNat) =
        (lo % 2 ^ k1 + 2 ^ k1 * ((hi + (decide (2 ^ k1 ≤ lo)).toNat) % 2 ^ k2)) +
        (2 ^ k1 * 2 ^ k2) * ((hi + (decide (2 ^ k1 ≤ lo)).toNat) / 2 ^ k2) := by
      calc lo % 2 ^ k1 + 2 ^ k1 * (hi + (decide (2 ^ k1 ≤ lo)).toNat)
          = lo % 2 ^ k1 + 2 ^ k1 * ((hi + (decide (2 ^ k1 ≤ lo)).toNat) % 2 ^ k2 +
              2 ^ k2 * ((hi + (decide (2 ^ k1 ≤ lo)).toNat) / 2 ^ k2)) := by rw [hq]
        _ = (lo % 2 ^ k1 + 2 ^ k1 * ((hi + (decide (2 ^ k1 ≤ lo)).toNat) % 2 ^ k2)) +
              (2 ^ k1 * 2 ^ k2) * ((hi + (decide (2 ^ k1 ≤ lo)).toNat) / 2 ^ k2) := by ring
    have hlt2 : lo % 2 ^ k1 + 2 ^ k1 * ((hi + (decide (2 ^ k1 ≤ lo)).toNat) % 2 ^ k2) < 2 ^ k1 * 2 ^ k2 := by
      have hm2 := Nat.mod_lt (hi + (decide (2 ^ k1 ≤ lo)).toNat) (Nat.two_pow_pos k2)
      have hstep : 2 ^ k1 * ((hi + (decide (2 ^ k1 ≤ lo)).toNat) % 2 ^ k2 + 1) ≤ 2 ^ k1 * 2 ^ k2 :=
        Nat.mul_le_mul_left (2 ^ k1) hm2
      linarith
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]
  · by_cases h2 : 2 ^ k2 ≤ hi + (decide (2 ^ k1 ≤ lo)).toNat
    · rw [decide_eq_true h2, decide_eq_true]
      have : 2 ^ k1 * 2 ^ k2 ≤ 2 ^ k1 * (hi + (decide (2 ^ k1 ≤ lo)).toNat) := Nat.mul_le_mul_left _ h2
      omega
    · rw [decide_eq_false h2, decide_eq_false]
      have hlt : hi + (decide (2 ^ k1 ≤ lo)).toNat + 1 ≤ 2 ^ k2 := by omega
      have : 2 ^ k1 * (hi + (decide (2 ^ k1 ≤ lo)).toNat + 1) ≤ 2 ^ k1 * 2 ^ k2 := Nat.mul_le_mul_left _ hlt
      linarith

private theorem sub_add_mod_cancel_m (a b c M : Nat) (ha : a < M) (hb : b < M) (hc : c ≤ 1) :
    ((b + a + c) % M + M - a - c) % M = b ∧
    decide ((b + a + c) % M < a + c) = decide (M ≤ b + a + c) := by
  by_cases h : M ≤ b + a + c
  · have hmod : (b + a + c) % M = b + a + c - M := by
      conv_lhs => rw [show b + a + c = (b + a + c - M) + M by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, decide_eq_true h, decide_eq_true (by omega)]
    have : b + a + c - M + M - a - c = b := by omega
    rw [this, Nat.mod_eq_of_lt hb]; exact ⟨rfl, rfl⟩
  · have hmod : (b + a + c) % M = b + a + c := Nat.mod_eq_of_lt (by omega)
    rw [hmod, decide_eq_false h, decide_eq_false (by omega)]
    have : b + a + c + M - a - c = b + M := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]; exact ⟨rfl, rfl⟩

private theorem addKBCMappedAux_spec (fuel : Nat) (A : List MBit) (B : List Wire) (pos : Nat)
    (curCin cout : Option Wire) (pool : Pool)
    (hnd : (B ++ optL curCin ++ optL cout ++ pool).Nodup)
    (hAdisj : ∀ w ∈ mbitWires A, w ∉ B ++ optL curCin ++ optL cout ++ pool)
    (hpos : pos < B.length) (hAB : A.length ≤ B.length) (hfuel : B.length - pos ≤ fuel)
    (hcap : B.length - pos ≤ kbcCap pool.length)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
    let res := addKBCMappedAux fuel A B pos curCin cout pool
    let out := run res.1 m s
    let a := regValueM (sliceM A pos B.length) s.basis
    let b := regValue (slice B pos B.length) s.basis
    let c := optBit curCin s.basis
    let rem := B.length - pos
    out.phase = s.phase ∧
    regValue (slice B pos B.length) out.basis = (b + a + c.toNat) % 2 ^ rem ∧
    (∀ co, cout = some co → out.basis co = (s.basis co ^^ decide (2 ^ rem ≤ b + a + c.toNat))) ∧
    (∀ e ∈ res.2.1, out.basis e.kc =
      decide (2 ^ (e.pos + e.bsz - pos) ≤
        a % 2 ^ (e.pos + e.bsz - pos) + b % 2 ^ (e.pos + e.bsz - pos) + c.toNat)) ∧
    KbcLayout pos B.length res.2.2.length res.2.1 ∧
    List.Perm (keptWires res.2.1 ++ res.2.2) pool ∧
    ∀ q, q ∉ slice B pos B.length ++ optL cout ++ keptWires res.2.1 → out.basis q = s.basis q := by
  induction fuel generalizing pos curCin pool s m with
  | zero => omega
  | succ fuel' ih =>
    have hnotge : ¬(pos ≥ B.length) := by omega
    dsimp only
    simp only [addKBCMappedAux, hnotge, ↓reduceIte]
    by_cases hrem : B.length - pos - 1 ≤ pool.length
    · simp only [hrem, ↓reduceIte]
      obtain ⟨hcsLen, hp1Len, hperm1⟩ := alloc_perm (B.length - pos - 1) pool hrem
      set cs := (alloc (B.length - pos - 1) pool).1
      set p1 := (alloc (B.length - pos - 1) pool).2
      have hrel := release_perm cs p1
      have hndG : (slice B pos B.length ++ cs ++ optL curCin ++ optL cout).Nodup :=
        nodup_of_count_le hnd (fun w => by
          have h1 := count_slice_le B pos B.length w
          have h2 := hperm1.count_eq w
          simp only [List.count_append] at h2 ⊢; omega)
      have hAdisjG : ∀ w ∈ mbitWires (sliceM A pos B.length),
          w ∉ slice B pos B.length ++ cs ++ optL curCin ++ optL cout := fun w hw hm =>
        hAdisj w (sliceM_sub A pos B.length w hw) (by
          simp only [List.mem_append] at hm ⊢
          rcases hm with ((h | h) | h) | h
          · exact Or.inl (Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h))))
          · exact Or.inr (hperm1.subset (List.mem_append_left _ h))
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inl (Or.inr h))
      have hBlen : (slice B pos B.length).length = B.length - pos := slice_length_of_le B pos B.length (le_refl _)
      have hAlen : (sliceM A pos B.length).length ≤ B.length - pos := by rw [sliceM_length]; omega
      have hcs0 : AllZero cs s.basis := AllZero.of_subset (fun w hw => hperm1.subset (List.mem_append_left _ hw)) hpool
      have hG := addGidneyMapped_spec (sliceM A pos B.length) (slice B pos B.length) cs curCin cout
        hndG hAdisjG (by omega) (by omega) (by omega) s m hcs0
      rw [hBlen] at hG
      refine ⟨hG.1, hG.2.1, hG.2.2.1, (fun _ h => by cases h),
        ⟨hpos, by rw [hrel.1, hcsLen, hp1Len]; omega⟩,
        (by simpa [keptWires] using hrel.2.trans hperm1),
        fun q hq => hG.2.2.2 q (by simpa [keptWires] using hq)⟩
    · simp only [hrem, ↓reduceIte]
      have hav2 : 2 ≤ pool.length := by
        by_contra hlt
        have hcap_le : kbcCap pool.length ≤ pool.length + 1 := by
          have : pool.length = 0 ∨ pool.length = 1 := by omega
          rcases this with h | h <;> simp [h, kbcCap]
        omega
      set bsz := pool.length
      have ha1 := alloc1_perm pool (by omega)
      set kc := (alloc1 pool).1; set p1 := (alloc1 pool).2
      have ha2 := alloc_perm (bsz - 1) p1 (by rw [ha1.1])
      set cs := (alloc (bsz - 1) p1).1; set p2 := (alloc (bsz - 1) p1).2
      have hrel := release_perm cs p2
      set p3 := release cs p2
      have hp3Len : p3.length = bsz - 1 := by rw [hrel.1, ha2.1, ha2.2.1, ha1.1]; omega
      have hp3Perm : List.Perm (kc :: p3) pool := ((hrel.2.trans ha2.2.2).cons kc).trans ha1.2
      have hnd1 : (slice B pos (pos + bsz) ++ cs ++ optL curCin ++ optL (some kc)).Nodup :=
        nodup_of_count_le hnd (fun w => by
          have h1 := count_slice_le B pos (pos + bsz) w
          have h2 := ((ha2.2.2.cons kc).trans ha1.2).count_eq w
          simp only [List.count_append, optL_some, W4_Toom4_Square.optL_some, count_cons_eq, List.count_nil] at h2 ⊢; omega)
      have hAdisj1 : ∀ w ∈ mbitWires (sliceM A pos (pos + bsz)),
          w ∉ slice B pos (pos + bsz) ++ cs ++ optL curCin ++ optL (some kc) := fun w hw hm =>
        hAdisj w (sliceM_sub A pos (pos + bsz) w hw) (by
          simp only [List.mem_append, optL_some, W4_Toom4_Square.optL_some, List.mem_singleton] at hm ⊢
          rcases hm with ((h | h) | h) | rfl
          · exact Or.inl (Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h))))
          · exact Or.inr (ha1.2.subset (List.mem_cons_of_mem _ (ha2.2.2.subset (List.mem_append_left _ h))))
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inr (ha1.2.subset List.mem_cons_self))
      have hB1len : (slice B pos (pos + bsz)).length = bsz := by rw [slice_length_of_le _ _ _ (by omega)]; omega
      have hA1len : (sliceM A pos (pos + bsz)).length ≤ bsz := by rw [sliceM_length]; omega
      have hcs0 : AllZero cs s.basis :=
        AllZero.of_subset (fun w hw => ha1.2.subset (List.mem_cons_of_mem _ (ha2.2.2.subset (List.mem_append_left _ hw)))) hpool
      have hkc0 : s.basis kc = false := hpool kc (ha1.2.subset List.mem_cons_self)
      rw [run_append]
      set prg1 := addGidneyMapped (sliceM A pos (pos + bsz)) (slice B pos (pos + bsz)) cs curCin (some kc)
      set m1 := m.take (measurementCount prg1)
      set m2 := m.drop (measurementCount prg1)
      set s1 := run prg1 m1 s
      have hG := addGidneyMapped_spec (sliceM A pos (pos + bsz)) (slice B pos (pos + bsz)) cs curCin (some kc)
        hnd1 hAdisj1 (by omega) (by omega) (by omega) s m1 hcs0
      have hkc_val : s1.basis kc = decide (2 ^ bsz ≤ regValue (slice B pos (pos + bsz)) s.basis +
          regValueM (sliceM A pos (pos + bsz)) s.basis + optVal curCin s.basis) := by
        have h := hG.2.2.1 kc rfl; rw [hkc0, Bool.false_xor, hB1len] at h; exact h
      have hnd2 : (B ++ optL (some kc) ++ optL cout ++ p3).Nodup :=
        nodup_of_count_le hnd (fun w => by
          have h1 := hp3Perm.count_eq w
          simp only [List.count_append, optL_some, W4_Toom4_Square.optL_some, count_cons_eq, List.count_nil] at h1 ⊢; omega)
      have hAdisj2 : ∀ w ∈ mbitWires A, w ∉ B ++ optL (some kc) ++ optL cout ++ p3 := fun w hw hm =>
        hAdisj w hw (by
          simp only [List.mem_append, optL_some, W4_Toom4_Square.optL_some, List.mem_singleton] at hm ⊢
          rcases hm with ((h | rfl) | h) | h
          · exact Or.inl (Or.inl (Or.inl h))
          · exact Or.inr (hp3Perm.subset List.mem_cons_self)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (hp3Perm.subset (List.mem_cons_of_mem _ h)))
      have hp3_0 : AllZero p3 s1.basis := fun w hw => by
        have hnot1 : w ∉ slice B pos (pos + bsz) ++ optL (some kc) := by
          intro hm
          have hcnt := List.nodup_iff_count.mp hnd w
          have hp := hp3Perm.count_eq w
          have hsb := count_slice_le B pos (pos + bsz) w
          have hw1 : 0 < p3.count w := List.count_pos_iff.mpr hw
          simp only [List.mem_append, optL_some, W4_Toom4_Square.optL_some, List.mem_singleton] at hm
          rcases hm with hm | rfl
          · have hw2 : 0 < (slice B pos (pos + bsz)).count w := List.count_pos_iff.mpr hm
            simp only [List.count_append, count_cons_eq] at hcnt hp; omega
          · simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt hp; omega
        rw [hG.2.2.2 w hnot1]; exact hpool w (hp3Perm.subset (List.mem_cons_of_mem _ hw))
      have hcap2 : B.length - (pos + bsz) ≤ kbcCap p3.length := by
        rw [hp3Len]; have hk := kbcCap_step bsz (by omega); omega
      have hrec := ih (pos + bsz) (some kc) p3 hnd2 hAdisj2 (by omega) (by omega) hcap2 s1 m2 hp3_0
      set res2 := addKBCMappedAux fuel' A B (pos + bsz) (some kc) cout p3
      set s2 := run res2.1 m2 s1
      have hpermAll : List.Perm (keptWires (⟨pos, bsz, kc⟩ :: res2.2.1) ++ res2.2.2) pool := by
        simp only [keptWires, List.map_cons, List.cons_append]
        exact (hrec.2.2.2.2.2.1.cons kc).trans hp3Perm
      have hlen_final : res2.2.1.length + res2.2.2.length = bsz - 1 := by
        have h1 := hrec.2.2.2.2.2.1.length_eq
        simp only [List.length_append, keptWires, List.length_map, hp3Len] at h1; exact h1
      -- Frame equalities between s, s1, s2
      have hAhi_eq : regValueM (sliceM A (pos + bsz) B.length) s1.basis =
          regValueM (sliceM A (pos + bsz) B.length) s.basis :=
        regValueM_congr _ _ _ (fun w hw =>
          have hm := hAdisj w (sliceM_sub A (pos + bsz) B.length w hw)
          hG.2.2.2 w (by
            simp only [List.mem_append, optL_some, W4_Toom4_Square.optL_some, List.mem_singleton, not_or]
            exact ⟨fun h => hm (by simp [List.mem_of_mem_drop (List.mem_of_mem_take h)]),
              fun h => hm (h ▸ List.mem_append_right _ (hp3Perm.subset List.mem_cons_self))⟩))
      have hBhi_eq : regValue (slice B (pos + bsz) B.length) s1.basis =
          regValue (slice B (pos + bsz) B.length) s.basis :=
        regValue_congr _ _ _ (fun w hw => hG.2.2.2 w (by
          intro hm
          have hcnt := List.nodup_iff_count.mp hnd w
          have hsp := count_slice_split B pos (pos + bsz) B.length (by omega) (by omega) w
          have hsb := count_slice_le B pos B.length w
          have hp := hp3Perm.count_eq w
          have hw1 : 0 < (slice B (pos + bsz) B.length).count w := List.count_pos_iff.mpr hw
          simp only [List.mem_append, optL_some, W4_Toom4_Square.optL_some, List.mem_singleton] at hm
          rcases hm with hm | rfl
          · have hw2 : 0 < (slice B pos (pos + bsz)).count w := List.count_pos_iff.mpr hm
            simp only [List.count_append] at hcnt; omega
          · simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt hp; omega))
      have hBlo_eq : regValue (slice B pos (pos + bsz)) s2.basis =
          regValue (slice B pos (pos + bsz)) s1.basis :=
        regValue_congr _ _ _ (fun w hw => hrec.2.2.2.2.2.2 w (by
          intro hm
          have hcnt := List.nodup_iff_count.mp hnd w
          have hsp := count_slice_split B pos (pos + bsz) B.length (by omega) (by omega) w
          have hsb := count_slice_le B pos B.length w
          have hp := hpermAll.count_eq w
          have hw1 : 0 < (slice B pos (pos + bsz)).count w := List.count_pos_iff.mpr hw
          simp only [List.mem_append, keptWires, List.map_cons, List.count_append, count_cons_eq] at hm hcnt hp
          rcases hm with (hm | hm) | hm
          · have hw2 : 0 < (slice B (pos + bsz) B.length).count w := List.count_pos_iff.mpr hm; omega
          · have hw2 : 0 < (optL cout).count w := List.count_pos_iff.mpr hm; omega
          · have hw2 : 0 < (res2.2.1.map BankEntry.kc).count w := List.count_pos_iff.mpr hm; omega))
      have hkc_not_rec : kc ∉ slice B (pos + bsz) B.length ++ optL cout ++ keptWires res2.2.1 := by
        intro hm
        have hcnt := List.nodup_iff_count.mp hnd kc
        have hp := hpermAll.count_eq kc
        have hsb := count_slice_le B (pos + bsz) B.length kc
        simp only [List.mem_append, keptWires, List.map_cons, List.count_append, count_cons_eq,
          beq_self_eq_true, ↓reduceIte] at hm hcnt hp
        rcases hm with (hm | hm) | hm
        · have hw2 : 0 < (slice B (pos + bsz) B.length).count kc := List.count_pos_iff.mpr hm; omega
        · have hw2 : 0 < (optL cout).count kc := List.count_pos_iff.mpr hm; omega
        · have hw2 : 0 < (res2.2.1.map BankEntry.kc).count kc := List.count_pos_iff.mpr hm; omega
      set aS := regValueM (sliceM A pos B.length) s.basis
      set bS := regValue (slice B pos B.length) s.basis
      set c0 := optBit curCin s.basis
      have hAlo_val : regValueM (sliceM A pos (pos + bsz)) s.basis = aS % 2 ^ bsz :=
        sliceM_lo_val A pos bsz B.length (by omega) s.basis
      have hAhi_val : regValueM (sliceM A (pos + bsz) B.length) s.basis = aS / 2 ^ bsz :=
        sliceM_hi_val A pos bsz B.length (by omega) s.basis
      have hBlo_val : regValue (slice B pos (pos + bsz)) s.basis = bS % 2 ^ bsz := by
        dsimp only [bS]
        have hlt1 : regValue (slice B pos (pos + bsz)) s.basis < 2 ^ bsz := by
          have := regValue_lt (slice B pos (pos + bsz)) s.basis; rwa [hB1len] at this
        rw [slice_split B pos (pos + bsz) B.length (by omega) (by omega), regValue_append_eq, hB1len,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt1]
      have hBhi_val : regValue (slice B (pos + bsz) B.length) s.basis = bS / 2 ^ bsz := by
        dsimp only [bS]
        have hlt1 : regValue (slice B pos (pos + bsz)) s.basis < 2 ^ bsz := by
          have := regValue_lt (slice B pos (pos + bsz)) s.basis; rwa [hB1len] at this
        rw [slice_split B pos (pos + bsz) B.length (by omega) (by omega), regValue_append_eq, hB1len,
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos bsz), Nat.div_eq_of_lt hlt1, Nat.zero_add]
      have hkc_val' : s1.basis kc = decide (2 ^ bsz ≤ aS % 2 ^ bsz + bS % 2 ^ bsz + c0.toNat) := by
        rw [hkc_val, hBlo_val, hAlo_val, optVal]; dsimp only [c0]; rw [Nat.add_comm (bS % 2 ^ bsz) (aS % 2 ^ bsz)]
      have hsum_rem : bsz + (B.length - (pos + bsz)) = B.length - pos := by omega
      have hsplit := carry_split_iff_m bS aS c0.toNat (Bool.toNat_le _) bsz (B.length - (pos + bsz))
      have haS_lt : aS < 2 ^ (B.length - pos) :=
        Nat.lt_of_lt_of_le (regValueM_lt _ _) (Nat.pow_le_pow_right (by omega) (by rw [sliceM_length]; omega))
      have hbS_lt : bS < 2 ^ (B.length - pos) := by
        have := regValue_lt (slice B pos B.length) s.basis
        rwa [slice_length_of_le B pos B.length (le_refl _)] at this
      have haS_mod : aS % 2 ^ (B.length - pos) = aS := Nat.mod_eq_of_lt haS_lt
      have hbS_mod : bS % 2 ^ (B.length - pos) = bS := Nat.mod_eq_of_lt hbS_lt
      have haHi_mod : (aS / 2 ^ bsz) % 2 ^ (B.length - (pos + bsz)) = aS / 2 ^ bsz := by
        apply Nat.mod_eq_of_lt; rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos bsz), ← Nat.pow_add, Nat.add_comm, hsum_rem]; exact haS_lt
      have hbHi_mod : (bS / 2 ^ bsz) % 2 ^ (B.length - (pos + bsz)) = bS / 2 ^ bsz := by
        apply Nat.mod_eq_of_lt; rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos bsz), ← Nat.pow_add, Nat.add_comm, hsum_rem]; exact hbS_lt
      rw [hsum_rem, haS_mod, hbS_mod, haHi_mod, hbHi_mod] at hsplit
      refine ⟨by rw [hrec.1, hG.1], ?_, fun co hco => ?_, fun e he => ?_, ?_, hpermAll, fun q hq => ?_⟩
      · rw [slice_split B pos (pos + bsz) B.length (by omega) (by omega), regValue_append_eq, hB1len,
            hBlo_eq, hG.2.1, hB1len, hBlo_val, hAlo_val, hrec.2.1, hAhi_eq, hBhi_eq,
            optBit_some, hkc_val', hAhi_val, hBhi_val, optVal]
        have hc_comm : aS % 2 ^ bsz + bS % 2 ^ bsz + c0.toNat = bS % 2 ^ bsz + aS % 2 ^ bsz + c0.toNat := by omega
        rw [hc_comm]; exact hsplit.1.symm
      · have hco_not1 : co ∉ slice B pos (pos + bsz) ++ optL (some kc) := by
          intro hm
          have hcnt := List.nodup_iff_count.mp hnd co
          have hp := hp3Perm.count_eq co
          have hsb := count_slice_le B pos (pos + bsz) co
          simp only [List.mem_append, optL_some, W4_Toom4_Square.optL_some, List.mem_singleton] at hm
          rcases hm with hm | rfl
          · have hw2 : 0 < (slice B pos (pos + bsz)).count co := List.count_pos_iff.mpr hm
            simp only [List.count_append, optL_some, W4_Toom4_Square.optL_some, hco, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt; omega
          · simp only [List.count_append, optL_some, W4_Toom4_Square.optL_some, hco, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt hp; omega
        rw [hrec.2.2.1 co hco, hG.2.2.2 co hco_not1, hAhi_eq, hBhi_eq, optBit_some, hkc_val',
            hAhi_val, hBhi_val]
        have hc_comm : aS % 2 ^ bsz + bS % 2 ^ bsz + c0.toNat = bS % 2 ^ bsz + aS % 2 ^ bsz + c0.toNat := by omega
        rw [hc_comm]; exact congrArg (s.basis co ^^ ·) hsplit.2.symm
      · rcases List.mem_cons.mp he with rfl | he
        · rw [hrec.2.2.2.2.2.2 kc hkc_not_rec, hkc_val']; simp only [Nat.add_sub_cancel_left]
        · have hbnd := hrec.2.2.2.2.1.bounds.2 e he
          have hre := hrec.2.2.2.1 e he
          rw [hAhi_eq, hBhi_eq, optBit_some, hkc_val', hAhi_val, hBhi_val] at hre
          rw [hre]
          set k2 := e.pos + e.bsz - (pos + bsz)
          have hsp2 := carry_split_iff_m aS bS c0.toNat (Bool.toNat_le _) bsz k2
          rw [show bsz + k2 = e.pos + e.bsz - pos by omega] at hsp2
          exact hsp2.2.symm
      · refine ⟨rfl, by dsimp only [bsz]; omega, by dsimp only [bsz]; omega, ?_, hrec.2.2.2.2.1⟩
        change bsz - 1 ≤ res2.2.2.length + res2.2.1.length; omega
      · simp only [List.mem_append, keptWires, List.map_cons, List.mem_cons, not_or] at hq
        have hq_not_lo : q ∉ slice B pos (pos + bsz) := fun hm =>
          hq.1.1 (by rw [slice_split B pos (pos + bsz) B.length (by omega) (by omega)]; exact List.mem_append_left _ hm)
        have hq_not_hi : q ∉ slice B (pos + bsz) B.length := fun hm =>
          hq.1.1 (by rw [slice_split B pos (pos + bsz) B.length (by omega) (by omega)]; exact List.mem_append_right _ hm)
        rw [hrec.2.2.2.2.2.2 q (by simp [keptWires, hq_not_hi, hq.1.2, hq.2.2]),
            hG.2.2.2 q (by simp [hq_not_lo, hq.2.1])]

theorem addKBCMapped_spec (A : List MBit) (B : List Wire) (cin cout : Option Wire) (pool : Pool)
    (hnd : (B ++ optL cin ++ optL cout ++ pool).Nodup)
    (hAdisj : ∀ w ∈ mbitWires A, w ∉ B ++ optL cin ++ optL cout ++ pool)
    (hB : 1 ≤ B.length) (hAB : A.length ≤ B.length) (hcap : B.length ≤ kbcCap pool.length)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
    let res := addKBCMapped A B cin cout pool
    let out := run res.1 m s
    let a := regValueM A s.basis
    let b := regValue B s.basis
    let c := optBit cin s.basis
    out.phase = s.phase ∧
    regValue B out.basis = (b + a + c.toNat) % 2 ^ B.length ∧
    (∀ co, cout = some co → out.basis co = (s.basis co ^^ decide (2 ^ B.length ≤ b + a + c.toNat))) ∧
    AddKbcKept a b c res.2.1 out.basis ∧
    KbcLayout 0 B.length res.2.2.length res.2.1 ∧
    List.Perm (keptWires res.2.1 ++ res.2.2) pool ∧
    ∀ q, q ∉ B ++ optL cout ++ keptWires res.2.1 → out.basis q = s.basis q := by
  have h := addKBCMappedAux_spec B.length A B 0 cin cout pool hnd hAdisj hB hAB (by omega) (by omega) s m hpool
  have hsliceA : sliceM A 0 B.length = A := by unfold sliceM; simp [List.take_of_length_le hAB]
  simpa only [addKBCMapped, slice_zero_length, hsliceA, Nat.sub_zero, AddKbcKept] using h

private theorem addKBCMappedRevLoopGen_append (clearTop : Bool) (A : List MBit) (B : List Wire)
    (l1 l2 : List RevBank) (pool : Pool) :
    addKBCMappedRevLoopGen clearTop A B (l1 ++ l2) pool =
      let r1 := addKBCMappedRevLoopGen clearTop A B l1 pool
      let r2 := addKBCMappedRevLoopGen clearTop A B l2 r1.2
      (r1.1 ++ r2.1, r2.2) := by
  induction l1 generalizing pool with
  | nil => simp [addKBCMappedRevLoopGen]
  | cons bk bks ih => simp only [List.cons_append, addKBCMappedRevLoopGen, ih, List.append_assoc]

private theorem addKBCMappedRev_aux (clearTop : Bool) (A : List MBit) (B : List Wire) (pos : Nat)
    (kept : List BankEntry) (curCin cout : Option Wire) (pool : Pool)
    (hnd : (B ++ optL curCin ++ optL cout ++ keptWires kept ++ pool).Nodup)
    (hAdisj : ∀ w ∈ mbitWires A, w ∉ B ++ optL curCin ++ optL cout ++ keptWires kept ++ pool)
    (hAB : A.length ≤ B.length)
    (avMin : Nat) (hlay : KbcLayout pos B.length avMin kept) (hav : avMin ≤ pool.length)
    (a0 b0 : Nat) (c0 : Bool) (hb0 : b0 < 2 ^ (B.length - pos))
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis)
    (hA : regValueM (sliceM A pos B.length) s.basis = a0)
    (hBv : regValue (slice B pos B.length) s.basis = (b0 + a0 + c0.toNat) % 2 ^ (B.length - pos))
    (hCin : optBit curCin s.basis = c0)
    (hKept : ∀ e ∈ kept, s.basis e.kc =
      decide (2 ^ (e.pos + e.bsz - pos) ≤
        a0 % 2 ^ (e.pos + e.bsz - pos) + b0 % 2 ^ (e.pos + e.bsz - pos) + c0.toNat))
    (hct : clearTop = true → ∀ co, cout = some co → s.basis co = decide (2 ^ (B.length - pos) ≤ b0 + a0 + c0.toNat)) :
    let res := addKBCMappedRevLoopGen clearTop A B (buildRevBanks B.length pos curCin cout kept).reverse pool
    let out := run res.1 m s
    let rem := B.length - pos
    out.phase = s.phase ∧
    regValue (slice B pos B.length) out.basis = b0 ∧
    (∀ co, cout = some co → out.basis co = (s.basis co ^^ decide (2 ^ rem ≤ b0 + a0 + c0.toNat))) ∧
    AllZero (keptWires kept) out.basis ∧
    List.Perm res.2 (keptWires kept ++ pool) ∧
    ∀ q, q ∉ slice B pos B.length ++ optL cout ++ keptWires kept → out.basis q = s.basis q := by
  induction kept generalizing pos curCin pool b0 a0 c0 s m with
  | nil =>
    obtain ⟨hpos, hrem⟩ := hlay
    dsimp only
    simp only [buildRevBanks, hpos, ↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append,
      addKBCMappedRevLoopGen, List.append_nil, Bool.false_or, show pos + (B.length - pos) = B.length by omega]
    obtain ⟨hcsLen, hp1Len, hperm1⟩ := alloc_perm (B.length - pos - 1) pool (by omega)
    set cs := (alloc (B.length - pos - 1) pool).1
    set p1 := (alloc (B.length - pos - 1) pool).2
    have hrel := release_perm cs p1
    have hndG : (slice B pos B.length ++ cs ++ optL curCin ++ optL cout).Nodup :=
      nodup_of_count_le hnd (fun w => by
        have h1 := count_slice_le B pos B.length w
        have h2 := hperm1.count_eq w
        simp only [List.count_append] at h2 ⊢; omega)
    have hAdisjG : ∀ w ∈ mbitWires (sliceM A pos B.length),
        w ∉ slice B pos B.length ++ cs ++ optL curCin ++ optL cout := fun w hw hm =>
      hAdisj w (sliceM_sub A pos B.length w hw) (by
        simp only [List.mem_append] at hm ⊢
        rcases hm with ((h | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h)))))
        · exact Or.inr (hperm1.subset (List.mem_append_left _ h))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inl (Or.inl (Or.inr h)))
    have hBlen : (slice B pos B.length).length = B.length - pos := slice_length_of_le B pos B.length (le_refl _)
    have hAlen : (sliceM A pos B.length).length ≤ B.length - pos := by rw [sliceM_length]; omega
    have hcs0 : AllZero cs s.basis := AllZero.of_subset (fun w hw => hperm1.subset (List.mem_append_left _ hw)) hpool
    have ha0_lt : a0 < 2 ^ (B.length - pos) := by
      rw [← hA]; exact Nat.lt_of_lt_of_le (regValueM_lt _ _) (Nat.pow_le_pow_right (by omega) hAlen)
    have hopt_eq : optVal curCin s.basis = c0.toNat := by simp [optVal, hCin]
    have hcancel := sub_add_mod_cancel_m a0 b0 c0.toNat (2 ^ (B.length - pos)) ha0_lt hb0 (Bool.toNat_le _)
    cases clearTop with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hG := subGidneyMapped_spec (sliceM A pos B.length) (slice B pos B.length) cs curCin cout
        hndG hAdisjG (by omega) (by omega) (by omega) s m hcs0
      rw [hBlen, hA, hBv, hopt_eq] at hG
      refine ⟨hG.1, hG.2.1.trans hcancel.1, fun co hco => by rw [hG.2.2.1 co hco, hcancel.2],
        AllZero.nil _, hrel.2.trans hperm1, fun q hq => hG.2.2.2 q (by simpa [keptWires] using hq)⟩
    | true =>
      cases cout with
      | none =>
        simp only [↓reduceIte]
        have hG := subGidneyMapped_spec (sliceM A pos B.length) (slice B pos B.length) cs curCin none
          hndG hAdisjG (by omega) (by omega) (by omega) s m hcs0
        rw [hBlen, hA, hBv, hopt_eq] at hG
        refine ⟨hG.1, hG.2.1.trans hcancel.1, (fun _ h => by cases h),
          AllZero.nil _, hrel.2.trans hperm1, fun q hq => hG.2.2.2 q (by simpa [keptWires] using hq)⟩
      | some co =>
        simp only [↓reduceIte]
        have hco_eq : s.basis co = decide (regValue (slice B pos B.length) s.basis <
            regValueM (sliceM A pos B.length) s.basis + optVal curCin s.basis) := by
          rw [hA, hBv, hopt_eq, hcancel.2]; exact hct rfl co rfl
        have hG := subGidneyMappedCout0T_spec (sliceM A pos B.length) (slice B pos B.length) cs curCin co
          (by simpa [optL_some, W4_Toom4_Square.optL_some] using hndG) (by simpa [optL_some, W4_Toom4_Square.optL_some] using hAdisjG)
          (by omega) (by omega) (by omega) s m hcs0 hco_eq
        rw [hBlen, hA, hBv, hopt_eq] at hG
        refine ⟨hG.1, hG.2.1.trans hcancel.1, fun co' hco' => by cases hco'; rw [hG.2.2.1, hct rfl co rfl, Bool.xor_self],
          AllZero.nil _, hrel.2.trans hperm1, fun q hq => hG.2.2.2 q (by simpa [keptWires, optL_some, W4_Toom4_Square.optL_some] using hq)⟩
  | cons e es ih =>
    obtain ⟨hpos_e, hbsz, hlt_e, hcap_e, hlay_es⟩ := hlay
    subst hpos_e
    set pos1 := e.pos + e.bsz
    dsimp only
    simp only [buildRevBanks, List.reverse_cons]
    rw [addKBCMappedRevLoopGen_append]
    set resHi := addKBCMappedRevLoopGen clearTop A B (buildRevBanks B.length pos1 (some e.kc) cout es).reverse pool
    have hkc_val : s.basis e.kc = decide (2 ^ e.bsz ≤ a0 % 2 ^ e.bsz + b0 % 2 ^ e.bsz + c0.toNat) := by
      simpa [Nat.add_sub_cancel_left] using hKept e (by simp)
    set cMid := decide (2 ^ e.bsz ≤ a0 % 2 ^ e.bsz + b0 % 2 ^ e.bsz + c0.toNat)
    set aLo := a0 % 2 ^ e.bsz; set bLo := b0 % 2 ^ e.bsz
    set aHi := a0 / 2 ^ e.bsz; set bHi := b0 / 2 ^ e.bsz
    have hrem_split : e.bsz + (B.length - pos1) = B.length - e.pos := by omega
    have hAlen : (sliceM A e.pos B.length).length ≤ B.length - e.pos := by rw [sliceM_length]; omega
    have ha0_lt : a0 < 2 ^ (B.length - e.pos) := by
      rw [← hA]; exact Nat.lt_of_lt_of_le (regValueM_lt _ _) (Nat.pow_le_pow_right (by omega) hAlen)
    have hAhi_lt : aHi < 2 ^ (B.length - pos1) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e.bsz), ← Nat.pow_add, Nat.add_comm, hrem_split]; exact ha0_lt
    have hBhi_lt : bHi < 2 ^ (B.length - pos1) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e.bsz), ← Nat.pow_add, Nat.add_comm, hrem_split]; exact hb0
    have hAhi_eq : regValueM (sliceM A pos1 B.length) s.basis = aHi := by
      dsimp only [aHi, pos1]; rw [← hA]; exact sliceM_hi_val A e.pos e.bsz B.length (by omega) s.basis
    have hsp := carry_split_iff_m b0 a0 c0.toNat (Bool.toNat_le _) e.bsz (B.length - pos1)
    rw [hrem_split, Nat.mod_eq_of_lt ha0_lt, Nat.mod_eq_of_lt hb0,
        Nat.mod_eq_of_lt hAhi_lt, Nat.mod_eq_of_lt hBhi_lt] at hsp
    have hc_comm : b0 % 2 ^ e.bsz + a0 % 2 ^ e.bsz + c0.toNat = a0 % 2 ^ e.bsz + b0 % 2 ^ e.bsz + c0.toNat := by omega
    rw [hc_comm] at hsp
    have hB1len : (slice B e.pos pos1).length = e.bsz := by rw [slice_length_of_le _ _ _ (by omega)]; omega
    have hB1lt : regValue (slice B e.pos pos1) s.basis < 2 ^ e.bsz := by
      have := regValue_lt (slice B e.pos pos1) s.basis; rwa [hB1len] at this
    have hBhi_s : regValue (slice B pos1 B.length) s.basis = (bHi + aHi + cMid.toNat) % 2 ^ (B.length - pos1) := by
      have hsplitB := congrArg (· / 2 ^ e.bsz) hBv
      dsimp only at hsplitB
      rw [slice_split B e.pos pos1 B.length (by omega) (by omega), regValue_append_eq, hB1len,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos e.bsz), Nat.div_eq_of_lt hB1lt, Nat.zero_add] at hsplitB
      rw [hsplitB, hsp.1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos e.bsz),
          Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos e.bsz)), Nat.zero_add]
    have hBlo_s : regValue (slice B e.pos pos1) s.basis = (bLo + aLo + c0.toNat) % 2 ^ e.bsz := by
      have hsplitB := congrArg (· % 2 ^ e.bsz) hBv
      dsimp only at hsplitB
      rw [slice_split B e.pos pos1 B.length (by omega) (by omega), regValue_append_eq, hB1len,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hB1lt] at hsplitB
      rw [hsplitB, hsp.1, Nat.add_mul_mod_self_left, Nat.mod_mod]
      congr 1; omega
    have hKept_es : ∀ e' ∈ es, s.basis e'.kc =
        decide (2 ^ (e'.pos + e'.bsz - pos1) ≤
          aHi % 2 ^ (e'.pos + e'.bsz - pos1) + bHi % 2 ^ (e'.pos + e'.bsz - pos1) + cMid.toNat) := by
      intro e' he'
      have hbnd' := hlay_es.bounds.2 e' he'
      have h1 := hKept e' (List.mem_cons_of_mem _ he')
      have hsp' := carry_split_iff_m a0 b0 c0.toNat (Bool.toNat_le _) e.bsz (e'.pos + e'.bsz - pos1)
      rw [show e.bsz + (e'.pos + e'.bsz - pos1) = e'.pos + e'.bsz - e.pos by omega] at hsp'
      rw [h1, hsp'.2]
    have hndHi : (B ++ optL (some e.kc) ++ optL cout ++ keptWires es ++ pool).Nodup :=
      nodup_of_count_le hnd (fun w => by
        simp only [List.count_append, optL_some, W4_Toom4_Square.optL_some, keptWires, List.map_cons, count_cons_eq, List.count_nil]; clear * -; omega)
    have hAdisjHi : ∀ w ∈ mbitWires A, w ∉ B ++ optL (some e.kc) ++ optL cout ++ keptWires es ++ pool := fun w hw hm =>
      hAdisj w hw (by
        simp only [List.mem_append, optL_some, W4_Toom4_Square.optL_some, List.mem_singleton, List.not_mem_nil, or_false, keptWires, List.map_cons, List.mem_cons] at hm ⊢
        rcases hm with (((h | rfl) | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr h)
    rw [run_append]
    set s1 := run resHi.1 (m.take (measurementCount resHi.1)) s
    have hHi := ih pos1 (some e.kc) pool hndHi hAdisjHi hlay_es hav aHi bHi cMid hBhi_lt
      s (m.take (measurementCount resHi.1)) hpool hAhi_eq hBhi_s (by simpa using hkc_val) hKept_es
      (fun htr co hco => by rw [hct htr co hco, hsp.2])
    set p1Pool := resHi.2
    have hp1Len : p1Pool.length = es.length + pool.length := by
      have := hHi.2.2.2.2.1.length_eq; simp only [List.length_append, keptWires, List.length_map] at this; exact this
    simp only [addKBCMappedRevLoopGen, Bool.true_or, ↓reduceIte, List.append_nil]
    obtain ⟨hcsLen, hp2Len, hpermCs⟩ := alloc_perm (e.bsz - 1) p1Pool (by omega)
    set cs := (alloc (e.bsz - 1) p1Pool).1; set p2 := (alloc (e.bsz - 1) p1Pool).2
    have hrel := release_perm cs p2
    have hrel1 := release1_perm e.kc (release cs p2)
    have hpermFin : List.Perm (release1 e.kc (release cs p2)) (keptWires (e :: es) ++ pool) := by
      have h1 : List.Perm (release cs p2) (keptWires es ++ pool) := (hrel.2.trans hpermCs).trans hHi.2.2.2.2.1
      simpa only [keptWires, List.map_cons, List.cons_append] using hrel1.2.trans (h1.cons e.kc)
    have hndLo : (slice B e.pos pos1 ++ cs ++ optL curCin ++ [e.kc]).Nodup :=
      nodup_of_count_le hnd (fun w => by
        have h1 := count_slice_le B e.pos pos1 w
        have h2 := (hpermCs.trans hHi.2.2.2.2.1).count_eq w
        simp only [List.count_append, keptWires, List.map_cons, count_cons_eq, List.count_nil] at h2 ⊢; omega)
    have hAdisjLo : ∀ w ∈ mbitWires (sliceM A e.pos pos1), w ∉ slice B e.pos pos1 ++ cs ++ optL curCin ++ [e.kc] := fun w hw hm =>
      hAdisj w (sliceM_sub A e.pos pos1 w hw) (by
        simp only [List.mem_append, List.mem_singleton] at hm ⊢
        rcases hm with ((h | h) | h) | rfl
        · exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h)))))
        · rcases List.mem_append.mp (hHi.2.2.2.2.1.subset (hpermCs.subset (List.mem_append_left _ h))) with h' | h'
          · exact Or.inl (Or.inr (by simp only [keptWires, List.map_cons, List.mem_cons] at h' ⊢; exact Or.inr h'))
          · exact Or.inr h'
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inl (Or.inr (by simp [keptWires])))
    have hp1Zero : AllZero p1Pool s1.basis := by
      apply AllZero.of_perm hHi.2.2.2.2.1
      apply AllZero.append hHi.2.2.2.1
      exact hpool.congr (fun w hw => hHi.2.2.2.2.2 w (fun hm => by
        have hcnt := List.nodup_iff_count.mp hnd w
        have hsb := count_slice_le B pos1 B.length w
        have hw1 : 0 < pool.count w := List.count_pos_iff.mpr hw
        simp only [List.mem_append, keptWires, List.map_cons, List.count_append, count_cons_eq] at hm hcnt
        rcases hm with (hm | hm) | hm
        · have := List.count_pos_iff.mpr hm; omega
        · have := List.count_pos_iff.mpr hm; omega
        · have := List.count_pos_iff.mpr hm; omega))
    have hcs0 : AllZero cs s1.basis := AllZero.of_subset (fun w hw => hpermCs.subset (List.mem_append_left _ hw)) hp1Zero
    have hA1len : (sliceM A e.pos pos1).length ≤ e.bsz := by rw [sliceM_length]; omega
    have hnotHi : ∀ w, (w ∈ mbitWires (sliceM A e.pos pos1) ∨ w ∈ slice B e.pos pos1 ∨ w ∈ optL curCin ∨ w = e.kc) →
        w ∉ slice B pos1 B.length ++ optL cout ++ keptWires es := by
      intro w hw hm
      rcases hw with hw | hw | hw | rfl
      · exact hAdisj w (sliceM_sub A e.pos pos1 w hw) (by
          simp only [List.mem_append] at hm ⊢
          rcases hm with (h | h) | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h)))))
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inl (Or.inr (by simp only [keptWires, List.map_cons, List.mem_cons] at h ⊢; exact Or.inr h)))
      · have hcnt := List.nodup_iff_count.mp hnd w
        have hsp := count_slice_split B e.pos pos1 B.length (by omega) (by omega) w
        have hsb := count_slice_le B e.pos B.length w
        have h1 := List.count_pos_iff.mpr hw
        simp only [List.mem_append, keptWires, List.map_cons, List.count_append, count_cons_eq] at hm hcnt
        rcases hm with (h | h) | h <;> (have := List.count_pos_iff.mpr h; omega)
      · have hcnt := List.nodup_iff_count.mp hnd w
        have hsb := count_slice_le B pos1 B.length w
        have h1 := List.count_pos_iff.mpr hw
        simp only [List.mem_append, keptWires, List.map_cons, List.count_append, count_cons_eq] at hm hcnt
        rcases hm with (h | h) | h <;> (have := List.count_pos_iff.mpr h; omega)
      · have hcnt := List.nodup_iff_count.mp hnd e.kc
        have hsb := count_slice_le B pos1 B.length e.kc
        simp only [List.mem_append, keptWires, List.map_cons, List.count_append, count_cons_eq,
          beq_self_eq_true, ↓reduceIte] at hm hcnt
        rcases hm with (h | h) | h <;> (have := List.count_pos_iff.mpr h; omega)
    have hAlo_s1 : regValueM (sliceM A e.pos pos1) s1.basis = aLo := by
      rw [regValueM_congr _ _ s.basis (fun w hw => hHi.2.2.2.2.2 w (hnotHi w (Or.inl hw)))]
      dsimp only [aLo, pos1]; rw [← hA]; exact sliceM_lo_val A e.pos e.bsz B.length (by omega) s.basis
    have hBlo_s1 : regValue (slice B e.pos pos1) s1.basis = (bLo + aLo + c0.toNat) % 2 ^ e.bsz :=
      (regValue_congr _ _ s.basis (fun w hw => hHi.2.2.2.2.2 w (hnotHi w (Or.inr (Or.inl hw))))).trans hBlo_s
    have hCin_s1 : optVal curCin s1.basis = c0.toNat := by
      cases curCin with
      | none => simp only [optVal, optBit] at hCin ⊢; exact congrArg Bool.toNat hCin
      | some ci =>
        simp only [optVal, optBit] at hCin ⊢
        rw [hHi.2.2.2.2.2 ci (hnotHi ci (Or.inr (Or.inr (Or.inl (by simp))))), hCin]
    have hkc_s1 : s1.basis e.kc = cMid :=
      (hHi.2.2.2.2.2 e.kc (hnotHi e.kc (Or.inr (Or.inr (Or.inr rfl))))).trans hkc_val
    have hcancelLo := sub_add_mod_cancel_m aLo bLo c0.toNat (2 ^ e.bsz)
      (Nat.mod_lt _ (Nat.two_pow_pos e.bsz)) (Nat.mod_lt _ (Nat.two_pow_pos e.bsz)) (Bool.toNat_le _)
    have hkc_cond : s1.basis e.kc = decide (regValue (slice B e.pos pos1) s1.basis <
        regValueM (sliceM A e.pos pos1) s1.basis + optVal curCin s1.basis) := by
      rw [hkc_s1, hBlo_s1, hAlo_s1, hCin_s1, hcancelLo.2]
      dsimp only [cMid]; rw [Nat.add_comm aLo bLo]
    have hLo := subGidneyMappedCout0T_spec (sliceM A e.pos pos1) (slice B e.pos pos1) cs curCin e.kc
      hndLo hAdisjLo (by rw [hB1len]; omega) (by rw [hB1len]; omega) (by rw [hB1len, hcsLen]) s1 (m.drop (measurementCount resHi.1)) hcs0 hkc_cond
    set s2 := run (subGidneyMappedCout0T (sliceM A e.pos pos1) (slice B e.pos pos1) cs curCin e.kc)
      (m.drop (measurementCount resHi.1)) s1
    rw [hB1len, hAlo_s1, hBlo_s1, hCin_s1] at hLo
    have hnotLo : ∀ w, (w ∈ slice B pos1 B.length ∨ w ∈ optL cout ∨ w ∈ keptWires es) →
        w ∉ slice B e.pos pos1 ++ [e.kc] := by
      intro w hw hm
      have hcnt := List.nodup_iff_count.mp hnd w
      have hsp := count_slice_split B e.pos pos1 B.length (by omega) (by omega) w
      have hsb := count_slice_le B e.pos B.length w
      simp only [List.mem_append, List.mem_singleton] at hm
      have hlo : 0 < (slice B e.pos pos1).count w + [e.kc].count w := by
        rcases hm with h | rfl
        · have := List.count_pos_iff.mpr h; omega
        · simp [count_cons_eq]
      simp only [keptWires, List.map_cons, List.count_append, count_cons_eq, List.count_nil] at hcnt hlo
      rcases hw with h | h | h
      · have := List.count_pos_iff.mpr h; omega
      · have := List.count_pos_iff.mpr h; omega
      · have := List.count_pos_iff.mpr (by simpa only [keptWires] using h); omega
    refine ⟨by rw [hLo.1, hHi.1], ?_, fun co hco => ?_, ?_, hpermFin, fun q hq => ?_⟩
    · rw [slice_split B e.pos pos1 B.length (by omega) (by omega), regValue_append_eq, hB1len,
          hLo.2.1.trans hcancelLo.1,
          regValue_congr _ _ s1.basis (fun w hw => hLo.2.2.2 w (hnotLo w (Or.inl hw))), hHi.2.1]
      exact Nat.mod_add_div b0 (2 ^ e.bsz)
    · subst hco; rw [hLo.2.2.2 co (hnotLo co (Or.inr (Or.inl (by simp)))), hHi.2.2.1 co rfl, hsp.2]
    · intro w hw
      simp only [keptWires, List.map_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hLo.2.2.1
      · rw [hLo.2.2.2 w (hnotLo w (Or.inr (Or.inr hw)))]; exact hHi.2.2.2.1 w hw
    · simp only [List.mem_append, keptWires, List.map_cons, List.mem_cons, not_or] at hq
      have hq_not_lo : q ∉ slice B e.pos pos1 := fun hm =>
        hq.1.1 (by rw [slice_split B e.pos pos1 B.length (by omega) (by omega)]; exact List.mem_append_left _ hm)
      have hq_not_hi : q ∉ slice B pos1 B.length := fun hm =>
        hq.1.1 (by rw [slice_split B e.pos pos1 B.length (by omega) (by omega)]; exact List.mem_append_right _ hm)
      rw [hLo.2.2.2 q (by simp [hq_not_lo, hq.2.1]), hHi.2.2.2.2.2 q (by simp [keptWires, hq_not_hi, hq.1.2, hq.2.2])]

theorem addKBCMappedRev_spec (A : List MBit) (B : List Wire) (kept : List BankEntry)
    (cin cout : Option Wire) (pool : Pool)
    (hnd : (B ++ optL cin ++ optL cout ++ keptWires kept ++ pool).Nodup)
    (hAdisj : ∀ w ∈ mbitWires A, w ∉ B ++ optL cin ++ optL cout ++ keptWires kept ++ pool)
    (hAB : A.length ≤ B.length)
    (avMin : Nat) (hlay : KbcLayout 0 B.length avMin kept) (hav : avMin ≤ pool.length)
    (a0 b0 : Nat) (c0 : Bool) (hb0 : b0 < 2 ^ B.length)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis)
    (hA : regValueM A s.basis = a0)
    (hBv : regValue B s.basis = (b0 + a0 + c0.toNat) % 2 ^ B.length)
    (hCin : optBit cin s.basis = c0)
    (hKept : AddKbcKept a0 b0 c0 kept s.basis) :
    let res := addKBCMappedRev A B kept cin cout pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    regValue B out.basis = b0 ∧
    (∀ co, cout = some co → out.basis co = (s.basis co ^^ decide (2 ^ B.length ≤ b0 + a0 + c0.toNat))) ∧
    AllZero (keptWires kept) out.basis ∧
    List.Perm res.2 (keptWires kept ++ pool) ∧
    ∀ q, q ∉ B ++ optL cout ++ keptWires kept → out.basis q = s.basis q := by
  have hsliceA : sliceM A 0 B.length = A := by unfold sliceM; simp [List.take_of_length_le hAB]
  have h := addKBCMappedRev_aux false A B 0 kept cin cout pool hnd hAdisj hAB avMin hlay hav a0 b0 c0
    (by simpa using hb0) s m hpool (by rwa [hsliceA]) (by simpa [slice_zero_length] using hBv) hCin
    (by simpa [AddKbcKept] using hKept) (fun h => by cases h)
  simpa only [addKBCMappedRev, slice_zero_length, Nat.sub_zero] using h

theorem addKBCMappedRevCout0T_spec (A : List MBit) (B : List Wire) (kept : List BankEntry)
    (cin : Option Wire) (co : Wire) (pool : Pool)
    (hnd : (B ++ optL cin ++ [co] ++ keptWires kept ++ pool).Nodup)
    (hAdisj : ∀ w ∈ mbitWires A, w ∉ B ++ optL cin ++ [co] ++ keptWires kept ++ pool)
    (hAB : A.length ≤ B.length)
    (avMin : Nat) (hlay : KbcLayout 0 B.length avMin kept) (hav : avMin ≤ pool.length)
    (a0 b0 : Nat) (c0 : Bool) (hb0 : b0 < 2 ^ B.length)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis)
    (hA : regValueM A s.basis = a0)
    (hBv : regValue B s.basis = (b0 + a0 + c0.toNat) % 2 ^ B.length)
    (hCin : optBit cin s.basis = c0)
    (hKept : AddKbcKept a0 b0 c0 kept s.basis)
    (hco : s.basis co = decide (2 ^ B.length ≤ b0 + a0 + c0.toNat)) :
    let res := addKBCMappedRevCout0T A B kept cin co pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    regValue B out.basis = b0 ∧
    out.basis co = false ∧
    AllZero (keptWires kept) out.basis ∧
    List.Perm res.2 (keptWires kept ++ pool) ∧
    ∀ q, q ∉ B ++ [co] ++ keptWires kept → out.basis q = s.basis q := by
  have hsliceA : sliceM A 0 B.length = A := by unfold sliceM; simp [List.take_of_length_le hAB]
  have h := addKBCMappedRev_aux true A B 0 kept cin (some co) pool (by simpa [optL_some, W4_Toom4_Square.optL_some] using hnd)
    (by simpa [optL_some, W4_Toom4_Square.optL_some] using hAdisj) hAB avMin hlay hav a0 b0 c0 (by simpa using hb0) s m hpool
    (by rwa [hsliceA]) (by simpa [slice_zero_length] using hBv) hCin (by simpa [AddKbcKept] using hKept)
    (fun _ co' hco' => by cases hco'; simpa using hco)
  refine ⟨h.1, by simpa [slice_zero_length] using h.2.1, ?_, h.2.2.2.1, h.2.2.2.2.1,
    by simpa [slice_zero_length, optL_some, W4_Toom4_Square.optL_some] using h.2.2.2.2.2⟩
  unfold addKBCMappedRevCout0T
  have hc := h.2.2.1 co rfl
  simp only [Nat.sub_zero] at hc
  rw [hc, hco, Bool.xor_self]

private theorem compl_mod_pow_iff (n k d0 a0 : Nat) (hk : k ≤ n) (hd : d0 < 2 ^ n) :
    decide (2 ^ k ≤ a0 % 2 ^ k + (2 ^ n - 1 - d0) % 2 ^ k + 1) =
      decide (d0 % 2 ^ k ≤ a0 % 2 ^ k) := by
  have hpow : 2 ^ k ∣ 2 ^ n := Nat.pow_dvd_pow 2 hk
  obtain ⟨q, hq⟩ := hpow
  have hq1 : 1 ≤ q := by
    by_contra h0; have hz : q = 0 := by omega
    rw [hz, Nat.mul_zero] at hq; have := Nat.two_pow_pos n; omega
  have hsub : (2 ^ n - 1 - d0) % 2 ^ k = 2 ^ k - 1 - d0 % 2 ^ k := by
    have hdiv := Nat.div_add_mod d0 (2 ^ k)
    have hlt := Nat.mod_lt d0 (Nat.two_pow_pos k)
    have hdq : d0 / 2 ^ k < q := by
      rw [hq] at hd
      by_contra hge
      have : 2 ^ k * q ≤ 2 ^ k * (d0 / 2 ^ k) := Nat.mul_le_mul_left _ (by omega)
      omega
    have heq : 2 ^ n - 1 - d0 = (2 ^ k - 1 - d0 % 2 ^ k) + 2 ^ k * (q - 1 - d0 / 2 ^ k) := by
      have h1 : 2 ^ k * (q - 1 - d0 / 2 ^ k) + 2 ^ k * (d0 / 2 ^ k) + 2 ^ k = 2 ^ n := by
        rw [hq]; have : (q - 1 - d0 / 2 ^ k) + d0 / 2 ^ k + 1 = q := by omega
        calc 2 ^ k * (q - 1 - d0 / 2 ^ k) + 2 ^ k * (d0 / 2 ^ k) + 2 ^ k
            = 2 ^ k * ((q - 1 - d0 / 2 ^ k) + d0 / 2 ^ k + 1) := by ring
          _ = 2 ^ k * q := by rw [this]
      omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hsub]
  have hlt := Nat.mod_lt d0 (Nat.two_pow_pos k)
  by_cases h : d0 % 2 ^ k ≤ a0 % 2 ^ k
  · rw [decide_eq_true h, decide_eq_true (by omega)]
  · rw [decide_eq_false h, decide_eq_false (by omega)]

theorem rsubKBCMapped_spec (A : List MBit) (dst : List Wire) (pool : Pool)
    (hnd : (dst ++ pool).Nodup)
    (hAdisj : ∀ w ∈ mbitWires A, w ∉ dst ++ pool)
    (hD : 1 ≤ dst.length) (hAD : A.length ≤ dst.length) (hpool1 : 1 ≤ pool.length)
    (hcap : dst.length ≤ kbcCap (pool.length - 1))
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis) :
    let res := rsubKBCMapped A dst pool
    let out := run res.1 m s
    let a := regValueM A s.basis
    let d := regValue dst s.basis
    out.phase = s.phase ∧
    regValue dst out.basis = (a + 2 ^ dst.length - d) % 2 ^ dst.length ∧
    RsubKbcKept a d res.2.1 out.basis ∧
    KbcLayout 0 dst.length (res.2.2.length - 1) res.2.1 ∧
    1 ≤ res.2.2.length ∧
    List.Perm (keptWires res.2.1 ++ res.2.2) pool ∧
    ∀ q, q ∉ dst ++ keptWires res.2.1 → out.basis q = s.basis q := by
  unfold rsubKBCMapped
  have ha1 := alloc1_perm pool hpool1
  rcases h1 : alloc1 pool with ⟨w1, p1⟩
  rw [h1] at ha1; dsimp only at ha1 ⊢
  rcases h2 : addKBCMapped A dst (some w1) none p1 with ⟨prg, kept, p2⟩
  dsimp only
  have hrel := release1_perm w1 p2
  obtain ⟨m1, m2, m3, hrun3⟩ := run_append3 (notReg dst ++ [.X w1]) prg [.X w1] m s
  rw [show notReg dst ++ [.X w1] ++ prg ++ [.X w1] = (notReg dst ++ [.X w1]) ++ prg ++ [.X w1] by simp [List.append_assoc], hrun3]
  have hdst_nd : dst.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; clear * -; omega)
  have hw1_not_dst : w1 ∉ dst := disj_of_count hnd (fun u => by
    have _o1 := ha1.2.count_eq u; simp only [List.count_append, count_cons_eq, List.count_nil] at _o1 ⊢; clear * - _o1; omega) (by simp : w1 ∈ [w1])
  have hPre : (run (notReg dst ++ [.X w1]) m1 s).phase = s.phase ∧
      regValue dst (run (notReg dst ++ [.X w1]) m1 s).basis = 2 ^ dst.length - 1 - regValue dst s.basis ∧
      (run (notReg dst ++ [.X w1]) m1 s).basis w1 = true ∧
      ∀ q, q ∉ dst ++ [w1] → (run (notReg dst ++ [.X w1]) m1 s).basis q = s.basis q := by
    obtain ⟨ma, mb, hr⟩ := run_append2 (notReg dst) [.X w1] m1 s
    rw [hr]
    have hN := notReg_spec dst hdst_nd s ma
    set sa := run (notReg dst) ma s
    refine ⟨by simp [run, hN.1], ?_, ?_, fun q hq => ?_⟩
    · rw [regValue_congr dst _ sa.basis (fun q hq => by
        simp only [run]; exact writeBit_of_ne _ _ (fun h => hw1_not_dst (h ▸ hq))), hN.2.1]
    · simp only [run, writeBit_self, hN.2.2 w1 hw1_not_dst, hpool w1 (ha1.2.subset List.mem_cons_self)]; rfl
    · simp only [List.mem_append, List.mem_singleton, not_or] at hq
      simp only [run, writeBit_of_ne _ _ hq.2, hN.2.2 q hq.1]
  set s1 := run (notReg dst ++ [.X w1]) m1 s
  have hndK : (dst ++ optL (some w1) ++ optL none ++ p1).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have _o1 := ha1.2.count_eq w; simp only [List.count_append, optL_some, W4_Toom4_Square.optL_some, optL_none, W4_Toom4_Square.optL_none, count_cons_eq, List.count_nil] at _o1 ⊢; clear * - _o1; omega)
  have hAdisjK : ∀ w ∈ mbitWires A, w ∉ dst ++ optL (some w1) ++ optL none ++ p1 := fun w hw hm =>
    hAdisj w hw (by
      simp only [List.mem_append, optL_some, W4_Toom4_Square.optL_some, optL_none, W4_Toom4_Square.optL_none, List.mem_singleton, List.not_mem_nil, or_false] at hm ⊢
      rcases hm with (h | rfl) | h
      · exact Or.inl h
      · exact Or.inr (ha1.2.subset List.mem_cons_self)
      · exact Or.inr (ha1.2.subset (List.mem_cons_of_mem _ h)))
  have hp1_0 : AllZero p1 s1.basis := fun w hw => by
    rw [hPre.2.2.2 w (by
      have hcnt := List.nodup_iff_count.mp hnd w
      have hp := ha1.2.count_eq w
      have hw1 := List.count_pos_iff.mpr hw
      intro hm; simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq] at hcnt hp; omega
      · simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt hp; omega)]
    exact hpool w (ha1.2.subset (List.mem_cons_of_mem _ hw))
  have hK := addKBCMapped_spec A dst (some w1) none p1 hndK hAdisjK hD hAD (by rw [ha1.1]; exact hcap) s1 m2 hp1_0
  rw [h2] at hK; dsimp only at hK
  set s2 := run prg m2 s1
  have hpermAll : List.Perm (keptWires kept ++ release1 w1 p2) pool := by
    have h1 : List.Perm (keptWires kept ++ (w1 :: p2)) pool :=
      (List.perm_middle.trans ((hK.2.2.2.2.2.1.cons w1).trans ha1.2))
    exact (hrel.2.append_left _).trans h1
  have hw1_not_k : w1 ∉ keptWires kept := fun hm => by
    have hcnt := List.nodup_iff_count.mp hnd w1
    have hp := hpermAll.count_eq w1
    have hr := hrel.2.count_eq w1
    have hw := List.count_pos_iff.mpr hm
    simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt hp hr; omega
  have hA_s1 : regValueM A s1.basis = regValueM A s.basis :=
    regValueM_congr A s1.basis s.basis (fun w hw => hPre.2.2.2 w (fun hm => hAdisj w hw (by
      simp only [List.mem_append, List.mem_singleton] at hm ⊢
      rcases hm with h | rfl
      · exact Or.inl h
      · exact Or.inr (ha1.2.subset List.mem_cons_self))))
  have hrsub_mod : (2 ^ dst.length - 1 - regValue dst s.basis + regValueM A s.basis + 1) % 2 ^ dst.length =
      (regValueM A s.basis + 2 ^ dst.length - regValue dst s.basis) % 2 ^ dst.length := by
    have hd_lt := regValue_lt dst s.basis
    congr 1; omega
  refine ⟨by simp [run, hK.1, hPre.1], ?_, ?_, ?_, by rw [hrel.1]; omega, hpermAll, fun q hq => ?_⟩
  · rw [regValue_congr dst _ s2.basis (fun q hq => by
      simp only [run]; exact writeBit_of_ne _ _ (fun h => hw1_not_dst (h ▸ hq))),
      hK.2.1, hPre.2.1, hA_s1, optBit_some, hPre.2.2.1, Bool.toNat_true, hrsub_mod]
  · intro e he
    have hene : e.kc ≠ w1 := fun h => hw1_not_k (h ▸ List.mem_map_of_mem he)
    simp only [run, writeBit_of_ne _ _ hene]
    have hke := hK.2.2.2.1 e he
    simp only [hA_s1, hPre.2.1, optBit_some, hPre.2.2.1, Bool.toNat_true] at hke
    rw [hke]
    exact compl_mod_pow_iff dst.length (e.pos + e.bsz) (regValue dst s.basis) (regValueM A s.basis)
      (Nat.le_of_lt (hK.2.2.2.2.1.bounds.2 e he).2.2) (regValue_lt dst s.basis)
  · rw [hrel.1, Nat.add_sub_cancel]; exact hK.2.2.2.2.1
  · by_cases hqw : q = w1
    · subst hqw
      have hq_nk : q ∉ dst ++ optL none ++ keptWires kept := by
        simp only [optL_none, List.append_nil, List.mem_append, not_or]
        exact ⟨hw1_not_dst, hw1_not_k⟩
      simp only [run, writeBit_self]
      rw [hK.2.2.2.2.2.2 q hq_nk, hPre.2.2.1, hpool q (ha1.2.subset List.mem_cons_self)]; rfl
    · have hq_nk : q ∉ dst ++ optL none ++ keptWires kept := by
        simpa only [optL_none, List.append_nil] using hq
      have hq_ndst : q ∉ dst ++ [w1] := by
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨fun hm => hq (List.mem_append_left _ hm), hqw⟩
      simp only [run, writeBit_of_ne _ _ hqw]
      rw [hK.2.2.2.2.2.2 q hq_nk, hPre.2.2.2 q hq_ndst]

theorem rsubKBCMappedRev_spec (A : List MBit) (dst : List Wire) (kept : List BankEntry) (pool : Pool)
    (hnd : (dst ++ keptWires kept ++ pool).Nodup)
    (hAdisj : ∀ w ∈ mbitWires A, w ∉ dst ++ keptWires kept ++ pool)
    (hD : 1 ≤ dst.length) (hAD : A.length ≤ dst.length)
    (avMin : Nat) (hlay : KbcLayout 0 dst.length avMin kept) (hav : avMin + 1 ≤ pool.length)
    (a0 d0 : Nat) (hd0 : d0 < 2 ^ dst.length)
    (s : State) (m : List Bool) (hpool : AllZero pool s.basis)
    (hA : regValueM A s.basis = a0)
    (hDv : regValue dst s.basis = (a0 + 2 ^ dst.length - d0) % 2 ^ dst.length)
    (hKept : RsubKbcKept a0 d0 kept s.basis) :
    let res := rsubKBCMappedRev A dst kept pool
    let out := run res.1 m s
    out.phase = s.phase ∧
    regValue dst out.basis = d0 ∧
    AllZero (keptWires kept) out.basis ∧
    List.Perm res.2 (keptWires kept ++ pool) ∧
    ∀ q, q ∉ dst ++ keptWires kept → out.basis q = s.basis q := by
  unfold rsubKBCMappedRev
  have ha1 := alloc1_perm pool (by omega)
  rcases h1 : alloc1 pool with ⟨w1, p1⟩
  rw [h1] at ha1; dsimp only at ha1 ⊢
  rcases h2 : addKBCMappedRev A dst kept (some w1) none p1 with ⟨prg, p2⟩
  dsimp only
  have hrel := release1_perm w1 p2
  obtain ⟨m1, m2, m3, hrun3⟩ := run_append3 [.X w1] prg ([.X w1] ++ notReg dst) m s
  rw [show [.X w1] ++ prg ++ [.X w1] ++ notReg dst = [.X w1] ++ prg ++ ([.X w1] ++ notReg dst) by simp [List.append_assoc], hrun3]
  have hdst_nd : dst.Nodup := nodup_of_count_le hnd (fun w => by simp only [List.count_append]; clear * -; omega)
  have hw1_not_dk : w1 ∉ dst ++ keptWires kept := disj_of_count hnd (fun u => by
    have _o1 := ha1.2.count_eq u; simp only [List.count_append, count_cons_eq, List.count_nil] at _o1 ⊢; clear * - _o1; omega) (by simp : w1 ∈ [w1])
  have hw1_not_dst : w1 ∉ dst := fun hm => hw1_not_dk (List.mem_append_left _ hm)
  have hw1_not_k : w1 ∉ keptWires kept := fun hm => hw1_not_dk (List.mem_append_right _ hm)
  set s1 := run [.X w1] m1 s
  have hs1_w1 : s1.basis w1 = true := by
    simp only [s1, run, writeBit_self, hpool w1 (ha1.2.subset List.mem_cons_self)]; rfl
  have hs1_ne : ∀ q, q ≠ w1 → s1.basis q = s.basis q := fun q hq => by simp only [s1, run, writeBit_of_ne _ _ hq]
  have hndK : (dst ++ optL (some w1) ++ optL none ++ keptWires kept ++ p1).Nodup :=
    nodup_of_count_le hnd (fun w => by
      have _o1 := ha1.2.count_eq w; simp only [List.count_append, optL_some, W4_Toom4_Square.optL_some, optL_none, W4_Toom4_Square.optL_none, count_cons_eq, List.count_nil] at _o1 ⊢; clear * - _o1; omega)
  have hAdisjK : ∀ w ∈ mbitWires A, w ∉ dst ++ optL (some w1) ++ optL none ++ keptWires kept ++ p1 := fun w hw hm =>
    hAdisj w hw (by
      simp only [List.mem_append, optL_some, W4_Toom4_Square.optL_some, optL_none, W4_Toom4_Square.optL_none, List.mem_singleton, List.not_mem_nil, or_false] at hm ⊢
      rcases hm with ((h | rfl) | h) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (ha1.2.subset List.mem_cons_self)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (ha1.2.subset (List.mem_cons_of_mem _ h)))
  have hp1_0 : AllZero p1 s1.basis := fun w hw => by
    have hne : w ≠ w1 := by
      have hcnt := List.nodup_iff_count.mp hnd w
      have hp := ha1.2.count_eq w
      have hw1 := List.count_pos_iff.mpr hw
      intro heq; subst heq; simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte] at hcnt hp; omega
    rw [hs1_ne w hne]; exact hpool w (ha1.2.subset (List.mem_cons_of_mem _ hw))
  have hA_s1 : regValueM A s1.basis = a0 :=
    (regValueM_congr A s1.basis s.basis (fun w hw => hs1_ne w (fun h => hAdisj w hw (h ▸ List.mem_append_right _ (ha1.2.subset List.mem_cons_self))))).trans hA
  have hD_s1 : regValue dst s1.basis = (2 ^ dst.length - 1 - d0 + a0 + (true : Bool).toNat) % 2 ^ dst.length := by
    rw [regValue_congr dst s1.basis s.basis (fun w hw => hs1_ne w (fun h => hw1_not_dst (h ▸ hw))), hDv]
    congr 1; simp only [Bool.toNat_true]; omega
  have hKept_s1 : AddKbcKept a0 (2 ^ dst.length - 1 - d0) true kept s1.basis := fun e he => by
    rw [hs1_ne e.kc (fun h => hw1_not_k (h ▸ List.mem_map_of_mem he)), hKept e he]
    exact (compl_mod_pow_iff dst.length (e.pos + e.bsz) d0 a0 (Nat.le_of_lt (hlay.bounds.2 e he).2.2) hd0).symm
  have hK := addKBCMappedRev_spec A dst kept (some w1) none p1 hndK hAdisjK hAD avMin hlay
    (by rw [ha1.1]; omega) a0 (2 ^ dst.length - 1 - d0) true (by omega) s1 m2 hp1_0 hA_s1 hD_s1
    (by simp [optBit, hs1_w1]) hKept_s1
  rw [h2] at hK; dsimp only at hK
  set s2 := run prg m2 s1
  obtain ⟨ma, mb, hrPost⟩ := run_append2 [.X w1] (notReg dst) m3 s2
  rw [hrPost]
  set s2a := run [.X w1] ma s2
  have hN := notReg_spec dst hdst_nd s2a mb
  have hpermAll : List.Perm (release1 w1 p2) (keptWires kept ++ pool) :=
    (hrel.2.trans (hK.2.2.2.2.1.cons w1)).trans (List.perm_middle.symm.trans (ha1.2.append_left _))
  refine ⟨by rw [hN.1]; simp only [s2a, run, hK.1, s1], ?_, ?_, hpermAll, fun q hq => ?_⟩
  · rw [hN.2.1,
        regValue_congr dst s2a.basis s2.basis (fun q hq => by
          simp only [s2a, run]; exact writeBit_of_ne _ _ (fun h => hw1_not_dst (h ▸ hq))),
        hK.2.1]
    omega
  · intro w hw
    have hne : w ≠ w1 := fun h => hw1_not_k (h ▸ hw)
    have hndst : w ∉ dst := disj_of_count hnd (fun u => by simp only [List.count_append]; clear * -; omega) hw
    rw [hN.2.2 w hndst]; simp only [s2a, run, writeBit_of_ne _ _ hne]; exact hK.2.2.2.1 w hw
  · have hqdst : q ∉ dst := fun hm => hq (List.mem_append_left _ hm)
    by_cases hqw : q = w1
    · subst hqw
      rw [hN.2.2 q hqdst]; simp only [s2a, run, writeBit_self]
      rw [hK.2.2.2.2.2 q (by simpa [optL_none, W4_Toom4_Square.optL_none] using hw1_not_dk), hs1_w1, hpool q (ha1.2.subset List.mem_cons_self)]; rfl
    · rw [hN.2.2 q hqdst]; simp only [s2a, run, writeBit_of_ne _ _ hqw]
      rw [hK.2.2.2.2.2 q (by simpa [optL_none, W4_Toom4_Square.optL_none] using hq), hs1_ne q hqw]

/-! ### 2i. Uniform Closed-Form `ProgStatLe` for `addKBCMapped` / `addKBCMappedRev` / `rsubKBCMapped` -/

def addKBCMappedAuxCnt : Nat → Nat → Nat → Bool → Nat → Bool × Counts × List (Nat × Nat) × Nat
  | 0, bLen, pos, _, av => (decide (pos ≥ bLen), Counts.zero, [], av)
  | fuel' + 1, bLen, pos, hasCout, av =>
    if pos ≥ bLen then (true, Counts.zero, [], av)
    else
      let rem := bLen - pos
      if rem - 1 ≤ av then
        (true, ⟨rem - (if hasCout then 0 else 1), rem - 1, 14 * rem⟩, [], av)
      else if av < 2 then (false, Counts.zero, [], 0)
      else
        let bsz := av
        let c1 : Counts := ⟨bsz, bsz - 1, 14 * bsz⟩
        let (ok2, c2, sh2, av4) := addKBCMappedAuxCnt fuel' bLen (pos + bsz) hasCout (av - 1)
        (ok2, c1.add c2, (pos, bsz) :: sh2, av4)

def addKBCMappedCnt (bLen : Nat) (hasCout : Bool) (av : Nat) :=
  addKBCMappedAuxCnt bLen bLen 0 hasCout av

def addKBCMappedRevLoopGenCnt (clearTop : Bool) (bLen : Nat) :
    List (Nat × Nat × Bool × Bool × Bool) → Nat → Bool × Counts × Nat
  | [], av => (true, Counts.zero, av)
  | (pos, bsz, _, hasCout, isKept) :: bks, av =>
    let ok1 := decide (1 ≤ bsz ∧ bsz - 1 ≤ av ∧ pos + bsz ≤ bLen)
    let c1 : Counts :=
      if (isKept || clearTop) && hasCout then ⟨bsz - 1, bsz, 16 * bsz⟩
      else ⟨bsz - (if hasCout then 0 else 1), bsz - 1, 16 * bsz⟩
    let av' := if isKept && hasCout then av + 1 else av
    let (ok2, c2, avFin) := addKBCMappedRevLoopGenCnt clearTop bLen bks av'
    (ok1 && ok2, c1.add c2, avFin)

def addKBCMappedRevCnt (bLen : Nat) (ks : List (Nat × Nat)) (hasCin hasCout : Bool) (av : Nat) :=
  addKBCMappedRevLoopGenCnt false bLen (buildRevBanksCnt bLen 0 hasCin hasCout ks).reverse av

def addKBCMappedRevCout0TCnt (bLen : Nat) (ks : List (Nat × Nat)) (hasCin : Bool) (av : Nat) :=
  addKBCMappedRevLoopGenCnt true bLen (buildRevBanksCnt bLen 0 hasCin true ks).reverse av

def rsubKBCMappedCnt (dLen av : Nat) :=
  if av < 1 then (false, Counts.zero, [], 0)
  else
    let (ok, c, sh, av2) := addKBCMappedCnt dLen false (av - 1)
    (ok, (⟨0, 0, dLen + 2⟩ : Counts).add c, sh, av2 + 1)

def rsubKBCMappedRevCnt (dLen : Nat) (ks : List (Nat × Nat)) (av : Nat) :=
  if av < 1 then (false, Counts.zero, 0)
  else
    let (ok, c, av2) := addKBCMappedRevCnt dLen ks true false (av - 1)
    (ok, (⟨0, 0, dLen + 2⟩ : Counts).add c, av2 + 1)

theorem addKBCMappedAux_stat {U : List Wire} (fuel : Nat) (A : List MBit) (B : List Wire)
    (pos : Nat) (curCin cout : Option Wire) (pool : Pool)
    (hctx : CtxOK U (B ++ optL curCin ++ optL cout ++ pool))
    (hAU : ∀ w ∈ mbitWires A, w ∈ U)
    (hAdisj : ∀ w ∈ mbitWires A, w ∉ B ++ optL curCin ++ optL cout ++ pool)
    (hact : curCin.isSome ∨ ((sliceM A pos B.length).headD ⟨none, false⟩).wire.isSome)
    (hok : (addKBCMappedAuxCnt fuel B.length pos cout.isSome pool.length).1 = true) :
    ProgStatLe U (addKBCMappedAux fuel A B pos curCin cout pool).1
      (addKBCMappedAuxCnt fuel B.length pos cout.isSome pool.length).2.1 ∧
    ((addKBCMappedAux fuel A B pos curCin cout pool).2.1.map fun e => (e.pos, e.bsz)) =
      (addKBCMappedAuxCnt fuel B.length pos cout.isSome pool.length).2.2.1 ∧
    (addKBCMappedAux fuel A B pos curCin cout pool).2.2.length =
      (addKBCMappedAuxCnt fuel B.length pos cout.isSome pool.length).2.2.2 ∧
    ∀ w, ((addKBCMappedAux fuel A B pos curCin cout pool).2.1.map BankEntry.kc).count w +
      (addKBCMappedAux fuel A B pos curCin cout pool).2.2.count w = pool.count w := by
  induction fuel generalizing pos curCin pool with
  | zero =>
    simp only [addKBCMappedAux, addKBCMappedAuxCnt, List.map_nil, List.count_nil, Nat.zero_add] at hok ⊢
    exact ⟨ProgStatLe.nil U, trivial, trivial, fun _ => trivial⟩
  | succ fuel' ih =>
    unfold addKBCMappedAuxCnt at hok ⊢
    unfold addKBCMappedAux
    dsimp only at hok ⊢
    by_cases hge : pos ≥ B.length
    · simp only [hge, ↓reduceIte, List.map_nil, List.count_nil, Nat.zero_add]
      exact ⟨ProgStatLe.nil U, trivial, trivial, fun _ => trivial⟩
    · simp only [hge, ↓reduceIte] at hok ⊢
      by_cases hrem : B.length - pos - 1 ≤ pool.length
      · simp only [hrem, ↓reduceIte] at hok ⊢
        have ha := alloc_spec (B.length - pos - 1) pool hrem
        rcases he : alloc (B.length - pos - 1) pool with ⟨cs, p1⟩
        rw [he] at ha; dsimp only at ha ⊢
        have hr := release_spec cs p1
        have hBlen : (slice B pos B.length).length = B.length - pos := slice_length_of_le B pos B.length (le_refl _)
        have hG := addGidneyMapped_stat (sliceM A pos B.length) (slice B pos B.length) cs curCin cout
          (hctx.of_count_le fun w => by
            have h1 := count_slice_le B pos B.length w; have h2 := ha.2.2 w
            simp only [List.count_append]; omega)
          (fun w hw => hAU w (sliceM_sub A pos B.length w hw))
          (fun w hw hm => hAdisj w (sliceM_sub A pos B.length w hw) (by
            simp only [List.mem_append] at hm ⊢
            rcases hm with ((h | h) | h) | h
            · exact Or.inl (Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h))))
            · exact Or.inr (List.count_pos_iff.mp (by have := ha.2.2 w; have := List.count_pos_iff.mpr h; omega))
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inl (Or.inr h)))
          (by omega) (by rw [hBlen, ha.1]) hact
        rw [hBlen] at hG
        exact ⟨hG, rfl, by rw [hr.1, ha.1, ha.2.1]; omega, fun w => by simp [hr.2, ha.2.2]⟩
      · simp only [hrem, ↓reduceIte] at hok ⊢
        by_cases hav2 : pool.length < 2
        · simp only [hav2, ↓reduceIte] at hok; cases hok
        · simp only [hav2, ↓reduceIte] at hok ⊢
          set bsz := pool.length
          have ha1 := alloc1_spec pool (by omega)
          rcases he1 : alloc1 pool with ⟨kc, p1⟩
          rw [he1] at ha1; dsimp only at ha1 ⊢
          have ha2 := alloc_spec (bsz - 1) p1 (by rw [ha1.1])
          rcases he2 : alloc (bsz - 1) p1 with ⟨cs, p2⟩
          rw [he2] at ha2; dsimp only at ha2 ⊢
          have hr := release_spec cs p2
          set p3 := release cs p2
          have hp3_l : p3.length = bsz - 1 := by rw [hr.1, ha2.1, ha2.2.1, ha1.1]; omega
          have hp3_c : ∀ w, [kc].count w + p3.count w = pool.count w := fun w => by
            have _o1 := ha1.2 w; have _o2 := ha2.2.2 w; have _o3 := hr.2 w; clear * - _o1 _o2 _o3; omega
          have hB1len : (slice B pos (pos + bsz)).length = bsz := by rw [slice_length_of_le _ _ _ (by omega)]; omega
          have hact1 : curCin.isSome ∨ ((sliceM A pos (pos + bsz)).headD ⟨none, false⟩).wire.isSome := by
            rcases hact with h | h
            · exact Or.inl h
            · right
              have hhd : (sliceM A pos (pos + bsz)).headD ⟨none, false⟩ = (sliceM A pos B.length).headD ⟨none, false⟩ := by
                simp only [sliceM, show pos + bsz - pos = bsz by omega]
                rcases A.drop pos with _ | ⟨x, xs⟩
                · simp
                · cases h1 : bsz with
                  | zero => omega
                  | succ _ =>
                    cases h2 : B.length - pos with
                    | zero => omega
                    | succ _ => rfl
              rw [hhd]; exact h
          have hG := addGidneyMapped_stat (sliceM A pos (pos + bsz)) (slice B pos (pos + bsz)) cs curCin (some kc)
            (hctx.of_count_le fun w => by
              have h1 := count_slice_le B pos (pos + bsz) w; have h2 := ha1.2 w; have h3 := ha2.2.2 w
              simp only [List.count_append, optL_some, W4_Toom4_Square.optL_some, List.count_nil]; omega)
            (fun w hw => hAU w (sliceM_sub A pos (pos + bsz) w hw))
            (fun w hw hm => hAdisj w (sliceM_sub A pos (pos + bsz) w hw) (by
              simp only [List.mem_append, optL_some, W4_Toom4_Square.optL_some, List.mem_singleton] at hm ⊢
              rcases hm with ((h | h) | h) | rfl
              · exact Or.inl (Or.inl (Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h))))
              · exact Or.inr (List.count_pos_iff.mp (by have := ha1.2 w; have := ha2.2.2 w; have := List.count_pos_iff.mpr h; omega))
              · exact Or.inl (Or.inl (Or.inr h))
              · exact Or.inr (List.count_pos_iff.mp (by have := ha1.2 w; simp [count_cons_eq] at this; omega))))
            (by omega) (by rw [hB1len, ha2.1]) hact1
          rw [hB1len, Option.isSome_some] at hG; simp only [↓reduceIte, Nat.sub_zero] at hG
          have hrec := ih (pos + bsz) (some kc) p3
            (hctx.of_count_le fun w => by
              have h1 := hp3_c w; simp only [List.count_append, optL_some, W4_Toom4_Square.optL_some, count_cons_eq, List.count_nil] at h1 ⊢; omega)
            (fun w hw hm => hAdisj w hw (by
              simp only [List.mem_append, optL_some, W4_Toom4_Square.optL_some, List.mem_singleton] at hm ⊢
              rcases hm with ((h | rfl) | h) | h
              · exact Or.inl (Or.inl (Or.inl h))
              · exact Or.inr (List.count_pos_iff.mp (by have := hp3_c w; simp [count_cons_eq] at this; omega))
              · exact Or.inl (Or.inr h)
              · exact Or.inr (List.count_pos_iff.mp (by have := hp3_c w; have := List.count_pos_iff.mpr h; omega))))
            (Or.inl rfl) (by rw [hp3_l]; exact hok)
          rw [hp3_l] at hrec
          rcases hr2 : addKBCMappedAux fuel' A B (pos + bsz) (some kc) cout p3 with ⟨prg2, kept2, p4⟩
          rw [hr2] at hrec; dsimp only at hrec ⊢
          refine ⟨hG.append hrec.1, by simp [hrec.2.1], hrec.2.2.1, fun w => ?_⟩
          simp only [List.map_cons, count_cons_eq]
          have := hrec.2.2.2 w; have := hp3_c w; simp only [count_cons_eq, List.count_nil] at this; omega

theorem addKBCMapped_stat {U : List Wire} (A : List MBit) (B : List Wire)
    (cin cout : Option Wire) (pool : Pool)
    (hctx : CtxOK U (B ++ optL cin ++ optL cout ++ pool))
    (hAU : ∀ w ∈ mbitWires A, w ∈ U)
    (hAdisj : ∀ w ∈ mbitWires A, w ∉ B ++ optL cin ++ optL cout ++ pool)
    (hB : 1 ≤ B.length)
    (hact : cin.isSome ∨ (A.headD ⟨none, false⟩).wire.isSome)
    (hok : (addKBCMappedCnt B.length cout.isSome pool.length).1 = true) :
    ProgStatLe U (addKBCMapped A B cin cout pool).1
      (addKBCMappedCnt B.length cout.isSome pool.length).2.1 ∧
    ((addKBCMapped A B cin cout pool).2.1.map fun e => (e.pos, e.bsz)) =
      (addKBCMappedCnt B.length cout.isSome pool.length).2.2.1 ∧
    (addKBCMapped A B cin cout pool).2.2.length =
      (addKBCMappedCnt B.length cout.isSome pool.length).2.2.2 ∧
    ∀ w, ((addKBCMapped A B cin cout pool).2.1.map BankEntry.kc).count w +
      (addKBCMapped A B cin cout pool).2.2.count w = pool.count w := by
  have hact0 : cin.isSome ∨ ((sliceM A 0 B.length).headD ⟨none, false⟩).wire.isSome := by
    rcases hact with h | h
    · exact Or.inl h
    · right
      cases hB' : B.length with
      | zero => omega
      | succ _ => cases A with | nil => simp at h | cons _ _ => simpa [sliceM, hB'] using h
  exact addKBCMappedAux_stat B.length A B 0 cin cout pool hctx hAU hAdisj hact0 hok

private def RevBankAct (A : List MBit) (bks : List RevBank) : Prop :=
  ∀ bk ∈ bks, bk.bcin.isSome ∨ ((sliceM A bk.pos (bk.pos + bk.bsz)).headD ⟨none, false⟩).wire.isSome

private theorem buildRevBanks_act (A : List MBit) (n pos : Nat) (curCin cout : Option Wire)
    (ks : List BankEntry)
    (hact : curCin.isSome ∨ ((sliceM A pos n).headD ⟨none, false⟩).wire.isSome)
    (hpos_ok : ∀ e ∈ ks, 1 ≤ e.bsz) :
    RevBankAct A (buildRevBanks n pos curCin cout ks).reverse := by
  intro bk hbk
  rw [List.mem_reverse] at hbk
  induction ks generalizing pos curCin with
  | nil =>
    simp only [buildRevBanks] at hbk
    split at hbk
    · simp only [List.mem_singleton] at hbk; subst hbk
      simpa [show pos + (n - pos) = n by omega] using hact
    · cases hbk
  | cons e es ih =>
    simp only [buildRevBanks, List.mem_cons] at hbk
    rcases hbk with rfl | hbk
    · rcases hact with h | h
      · exact Or.inl h
      · right
        have he1 : 1 ≤ e.bsz := hpos_ok e (by simp)
        have hhd : (sliceM A pos (pos + e.bsz)).headD ⟨none, false⟩ = (sliceM A pos n).headD ⟨none, false⟩ := by
          simp only [sliceM, show pos + e.bsz - pos = e.bsz by omega]
          rcases A.drop pos with _ | ⟨x, xs⟩
          · simp
          · cases h1 : e.bsz with
            | zero => omega
            | succ _ =>
              cases h2 : n - pos with
              | zero => simp [sliceM, h2] at h
              | succ _ => rfl
        rw [hhd]; exact h
    · exact ih (pos + e.bsz) (some e.kc) (Or.inl rfl) (fun x hx => hpos_ok x (List.mem_cons_of_mem _ hx)) hbk

private theorem addKBCMappedRevLoopGen_stat {U : List Wire} (clearTop : Bool)
    (A : List MBit) (B ext : List Wire) (bks : List RevBank) (pool : Pool)
    (hctx : CtxOK U (B ++ ext ++ revBankWires bks ++ pool))
    (hAU : ∀ w ∈ mbitWires A, w ∈ U)
    (hAdisj : ∀ w ∈ mbitWires A, w ∉ B ++ ext ++ revBankWires bks ++ pool)
    (hinv : RevBanksInv ext bks)
    (hAct : RevBankAct A bks)
    (hok : (addKBCMappedRevLoopGenCnt clearTop B.length (bks.map revBankShape) pool.length).1 = true) :
    ProgStatLe U (addKBCMappedRevLoopGen clearTop A B bks pool).1
      (addKBCMappedRevLoopGenCnt clearTop B.length (bks.map revBankShape) pool.length).2.1 ∧
    (addKBCMappedRevLoopGen clearTop A B bks pool).2.length =
      (addKBCMappedRevLoopGenCnt clearTop B.length (bks.map revBankShape) pool.length).2.2 ∧
    ∀ w, (addKBCMappedRevLoopGen clearTop A B bks pool).2.count w = (revBankWires bks).count w + pool.count w := by
  induction bks generalizing pool with
  | nil =>
    simp only [addKBCMappedRevLoopGen, addKBCMappedRevLoopGenCnt, List.map_nil]
    exact ⟨ProgStatLe.nil U, trivial, fun w => by simp [revBankWires]⟩
  | cons bk rest ih =>
    unfold addKBCMappedRevLoopGenCnt at hok ⊢
    unfold addKBCMappedRevLoopGen
    simp only [List.map_cons, revBankShape, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
    obtain ⟨⟨hbsz1, hbsz, hbound⟩, hokRest⟩ := hok
    have hactBk := hAct bk (by simp)
    have hActRest : RevBankAct A rest := fun x hx => hAct x (List.mem_cons_of_mem _ hx)
    have ha := alloc_spec (bk.bsz - 1) pool hbsz
    set cs := (alloc (bk.bsz - 1) pool).1
    set p1 := (alloc (bk.bsz - 1) pool).2
    have hrel := release_spec cs p1
    set p2 := release cs p1
    have hp2len : p2.length = pool.length := by omega
    have hp2cnt : ∀ w, p2.count w = pool.count w := fun w => by rw [hrel.2 w, ha.2.2 w]
    have hctxS : CtxOK U (slice B bk.pos (bk.pos + bk.bsz) ++ cs ++ optL bk.bcin ++ optL bk.bcout) :=
      CtxOK.of_count_le hctx (fun w => by
        have h1 := count_slice_le B bk.pos (bk.pos + bk.bsz) w
        have h2 := ha.2.2 w
        have h3 := hinv.1 w
        simp only [List.count_append, optL_eq_sq] at h3 ⊢; omega)
    have hAsubU : ∀ w ∈ mbitWires (sliceM A bk.pos (bk.pos + bk.bsz)), w ∈ U := fun w hw =>
      hAU w (sliceM_sub A bk.pos (bk.pos + bk.bsz) w hw)
    have hAsubDisj : ∀ w ∈ mbitWires (sliceM A bk.pos (bk.pos + bk.bsz)),
        w ∉ slice B bk.pos (bk.pos + bk.bsz) ++ cs ++ optL bk.bcin ++ optL bk.bcout := fun w hw hm =>
      hAdisj w (sliceM_sub A bk.pos (bk.pos + bk.bsz) w hw) (by
        have hcnt : 0 < (B ++ ext ++ revBankWires (bk :: rest) ++ pool).count w := by
          have h1 := count_slice_le B bk.pos (bk.pos + bk.bsz) w
          have h2 := ha.2.2 w
          have h3 := hinv.1 w
          simp only [List.mem_append] at hm
          simp only [List.count_append, optL_eq_sq] at h3 ⊢
          rcases hm with ((h | h) | h) | h <;> (have := List.count_pos_iff.mpr h; simp only [optL_eq_sq] at this; omega)
        exact List.count_pos_iff.mp hcnt)
    have hBlen : (slice B bk.pos (bk.pos + bk.bsz)).length = bk.bsz := by
      rw [slice_length_of_le _ _ _ (by omega)]; omega
    have hS : ProgStatLe U
        (if bk.isKept || clearTop then
           match bk.bcout with
           | some co => subGidneyMappedCout0T (sliceM A bk.pos (bk.pos + bk.bsz)) (slice B bk.pos (bk.pos + bk.bsz)) cs bk.bcin co
           | none => subGidneyMapped (sliceM A bk.pos (bk.pos + bk.bsz)) (slice B bk.pos (bk.pos + bk.bsz)) cs bk.bcin none
         else subGidneyMapped (sliceM A bk.pos (bk.pos + bk.bsz)) (slice B bk.pos (bk.pos + bk.bsz)) cs bk.bcin bk.bcout)
        (if (bk.isKept || clearTop) = true ∧ bk.bcout.isSome = true then ⟨bk.bsz - 1, bk.bsz, 16 * bk.bsz⟩
         else ⟨bk.bsz - (if bk.bcout.isSome then 0 else 1), bk.bsz - 1, 16 * bk.bsz⟩) := by
      cases hfl : (bk.isKept || clearTop)
      · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
        have h := subGidneyMapped_stat (sliceM A bk.pos (bk.pos + bk.bsz)) (slice B bk.pos (bk.pos + bk.bsz))
          cs bk.bcin bk.bcout hctxS hAsubU hAsubDisj (by omega) (by rw [hBlen, ha.1]) hactBk
        rwa [hBlen] at h
      · cases ho : bk.bcout with
        | none =>
          simp only [↓reduceIte, Option.isSome_none, Bool.false_eq_true, and_false]
          have h := subGidneyMapped_stat (sliceM A bk.pos (bk.pos + bk.bsz)) (slice B bk.pos (bk.pos + bk.bsz))
            cs bk.bcin none (by simpa [ho] using hctxS) hAsubU (by simpa [ho] using hAsubDisj)
            (by omega) (by rw [hBlen, ha.1]) hactBk
          rwa [hBlen, Option.isSome_none] at h
        | some co =>
          simp only [↓reduceIte, Option.isSome_some, and_self]
          have h := subGidneyMappedCout0T_stat (sliceM A bk.pos (bk.pos + bk.bsz)) (slice B bk.pos (bk.pos + bk.bsz))
            cs bk.bcin co (by simpa [ho, optL_some, W4_Toom4_Square.optL_some] using hctxS) hAsubU (by simpa [ho, optL_some, W4_Toom4_Square.optL_some] using hAsubDisj)
            (by omega) (by rw [hBlen, ha.1]) hactBk
          rwa [hBlen] at h
    set p3 : Pool := match bk.isKept, bk.bcout with | true, some kc => release1 kc p2 | _, _ => p2
    have hp3 : p3.length = (if bk.isKept = true ∧ bk.bcout.isSome = true then pool.length + 1 else pool.length) ∧
        ∀ w, p3.count w = (if bk.isKept then optL bk.bcout else []).count w + pool.count w := by
      cases hkp : bk.isKept <;> cases ho : bk.bcout
      · simp [p3, hkp, ho, hp2len, hp2cnt]
      · simp [p3, hkp, ho, hp2len, hp2cnt]
      · simp [p3, hkp, ho, hp2len, hp2cnt]
      · rename_i kc
        simp only [p3, hkp, ho, ↓reduceIte, Option.isSome_some, and_self, optL_some, W4_Toom4_Square.optL_some]
        have hr1 := release1_spec kc p2
        exact ⟨by omega, fun w => by rw [hr1.2 w, hp2cnt w]⟩
    have hctxNext : CtxOK U (B ++ ext ++ revBankWires rest ++ p3) :=
      CtxOK.of_count_le hctx (fun w => by
        have h1 := hp3.2 w
        simp only [revBankWires, List.flatMap_cons, List.count_append, optL_eq_sq] at h1 ⊢; omega)
    have hAdisjNext : ∀ w ∈ mbitWires A, w ∉ B ++ ext ++ revBankWires rest ++ p3 := fun w hw hm =>
      hAdisj w hw (by
        have hcnt : 0 < (B ++ ext ++ revBankWires (bk :: rest) ++ pool).count w := by
          have h1 := hp3.2 w; have hp := List.count_pos_iff.mpr hm
          simp only [revBankWires, List.flatMap_cons, List.count_append, optL_eq_sq] at h1 hp ⊢; omega
        exact List.count_pos_iff.mp hcnt)
    have hrec := ih p3 hctxNext hAdisjNext hinv.2 hActRest (by rw [hp3.1]; exact hokRest)
    rw [hp3.1] at hrec
    refine ⟨hS.append hrec.1, hrec.2.1, fun w => ?_⟩
    rw [hrec.2.2 w, hp3.2 w, revBankWires_cons, List.count_append, optL_eq_sq]; omega

private theorem revLoop_bsz_ge1 (clearTop : Bool) (bLen : Nat) :
    ∀ (l : List RevBank) (av : Nat),
      (addKBCMappedRevLoopGenCnt clearTop bLen (l.map revBankShape) av).1 = true →
      ∀ bk ∈ l, 1 ≤ bk.bsz
  | [], _, _, _, h => by cases h
  | x :: xs, av, hok', y, hy => by
    unfold addKBCMappedRevLoopGenCnt at hok'
    simp only [List.map_cons, revBankShape, Bool.and_eq_true, decide_eq_true_eq] at hok'
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hok'.1.1
    · exact revLoop_bsz_ge1 clearTop bLen xs _ hok'.2 y hy

private theorem buildRevBanks_mem_kept (bLen : Nat) :
    ∀ (kept : List BankEntry) (pos : Nat) (c0 cout : Option Wire) (e : BankEntry),
      e ∈ kept → ∃ bk ∈ buildRevBanks bLen pos c0 cout kept, bk.bsz = e.bsz
  | [], _, _, _, _, h => by cases h
  | x :: xs, pos, c0, cout, e, he => by
    rcases List.mem_cons.mp he with rfl | he'
    · exact ⟨⟨pos, e.bsz, c0, some e.kc, true⟩, by simp [buildRevBanks], rfl⟩
    · obtain ⟨bk, hbk, hEq⟩ := buildRevBanks_mem_kept bLen xs (pos + x.bsz) (some x.kc) cout e he'
      exact ⟨bk, by simp [buildRevBanks, hbk], hEq⟩

theorem addKBCMappedRev_stat {U : List Wire} (A : List MBit) (B : List Wire) (kept : List BankEntry)
    (cin cout : Option Wire) (pool : Pool)
    (hctx : CtxOK U (B ++ optL cin ++ optL cout ++ kept.map BankEntry.kc ++ pool))
    (hAU : ∀ w ∈ mbitWires A, w ∈ U)
    (hAdisj : ∀ w ∈ mbitWires A, w ∉ B ++ optL cin ++ optL cout ++ kept.map BankEntry.kc ++ pool)
    (hB : 1 ≤ B.length)
    (hact : cin.isSome ∨ (A.headD ⟨none, false⟩).wire.isSome)
    (hok : (addKBCMappedRevCnt B.length (kept.map fun e => (e.pos, e.bsz)) cin.isSome cout.isSome pool.length).1 = true) :
    ProgStatLe U (addKBCMappedRev A B kept cin cout pool).1
      (addKBCMappedRevCnt B.length (kept.map fun e => (e.pos, e.bsz)) cin.isSome cout.isSome pool.length).2.1 ∧
    (addKBCMappedRev A B kept cin cout pool).2.length =
      (addKBCMappedRevCnt B.length (kept.map fun e => (e.pos, e.bsz)) cin.isSome cout.isSome pool.length).2.2 ∧
    ∀ w, (addKBCMappedRev A B kept cin cout pool).2.count w = (kept.map BankEntry.kc).count w + pool.count w := by
  have hbr := buildRevBanks_rev_spec B.length 0 cin cout kept
  dsimp only at hbr
  set bks := buildRevBanks B.length 0 cin cout kept
  have hshape : bks.reverse.map revBankShape =
      (buildRevBanksCnt B.length 0 cin.isSome cout.isSome (kept.map fun e => (e.pos, e.bsz))).reverse := by
    rw [List.map_reverse, hbr.1]
  have hke1 : ∀ e ∈ kept, 1 ≤ e.bsz := fun e he => by
    obtain ⟨bk, hbk, hEq⟩ := buildRevBanks_mem_kept B.length kept 0 cin cout e he
    rw [← hEq]
    exact revLoop_bsz_ge1 false B.length bks.reverse pool.length (by rw [hshape]; exact hok) bk (List.mem_reverse.mpr hbk)
  have hact0 : cin.isSome ∨ ((sliceM A 0 B.length).headD ⟨none, false⟩).wire.isSome := by
    rcases hact with h | h
    · exact Or.inl h
    · right
      cases hB' : B.length with
      | zero => omega
      | succ _ => cases A with | nil => simp at h | cons _ _ => simpa [sliceM, hB'] using h
  have hctxL : CtxOK U (B ++ (optL cin ++ optL cout) ++ revBankWires bks.reverse ++ pool) :=
    CtxOK.of_count_le hctx (fun w => by have hw := hbr.2.1 w; simp only [List.count_append]; omega)
  have hAdisjL : ∀ w ∈ mbitWires A, w ∉ B ++ (optL cin ++ optL cout) ++ revBankWires bks.reverse ++ pool := fun w hw hm =>
    hAdisj w hw (by
      have hcnt : 0 < (B ++ optL cin ++ optL cout ++ kept.map BankEntry.kc ++ pool).count w := by
        have hw1 := hbr.2.1 w; have hp := List.count_pos_iff.mpr hm
        simp only [List.count_append] at hp ⊢; omega
      exact List.count_pos_iff.mp hcnt)
  have hL := addKBCMappedRevLoopGen_stat false A B (optL cin ++ optL cout) bks.reverse pool
    hctxL hAU hAdisjL (by simpa only [optL_eq_sq] using hbr.2.2) (buildRevBanks_act A B.length 0 cin cout kept hact0 hke1)
    (by rw [hshape]; exact hok)
  unfold addKBCMappedRev addKBCMappedRevCnt
  rw [hshape] at hL
  exact ⟨hL.1, hL.2.1, fun w => by rw [hL.2.2 w, hbr.2.1 w]⟩

theorem addKBCMappedRevCout0T_stat {U : List Wire} (A : List MBit) (B : List Wire) (kept : List BankEntry)
    (cin : Option Wire) (co : Wire) (pool : Pool)
    (hctx : CtxOK U (B ++ optL cin ++ [co] ++ kept.map BankEntry.kc ++ pool))
    (hAU : ∀ w ∈ mbitWires A, w ∈ U)
    (hAdisj : ∀ w ∈ mbitWires A, w ∉ B ++ optL cin ++ [co] ++ kept.map BankEntry.kc ++ pool)
    (hB : 1 ≤ B.length)
    (hact : cin.isSome ∨ (A.headD ⟨none, false⟩).wire.isSome)
    (hok : (addKBCMappedRevCout0TCnt B.length (kept.map fun e => (e.pos, e.bsz)) cin.isSome pool.length).1 = true) :
    ProgStatLe U (addKBCMappedRevCout0T A B kept cin co pool).1
      (addKBCMappedRevCout0TCnt B.length (kept.map fun e => (e.pos, e.bsz)) cin.isSome pool.length).2.1 ∧
    (addKBCMappedRevCout0T A B kept cin co pool).2.length =
      (addKBCMappedRevCout0TCnt B.length (kept.map fun e => (e.pos, e.bsz)) cin.isSome pool.length).2.2 ∧
    ∀ w, (addKBCMappedRevCout0T A B kept cin co pool).2.count w = (kept.map BankEntry.kc).count w + pool.count w := by
  have hbr := buildRevBanks_rev_spec B.length 0 cin (some co) kept
  dsimp only at hbr
  set bks := buildRevBanks B.length 0 cin (some co) kept
  have hshape : bks.reverse.map revBankShape =
      (buildRevBanksCnt B.length 0 cin.isSome true (kept.map fun e => (e.pos, e.bsz))).reverse := by
    rw [List.map_reverse, hbr.1]; rfl
  have hke1 : ∀ e ∈ kept, 1 ≤ e.bsz := fun e he => by
    obtain ⟨bk, hbk, hEq⟩ := buildRevBanks_mem_kept B.length kept 0 cin (some co) e he
    rw [← hEq]
    exact revLoop_bsz_ge1 true B.length bks.reverse pool.length (by rw [hshape]; exact hok) bk (List.mem_reverse.mpr hbk)
  have hact0 : cin.isSome ∨ ((sliceM A 0 B.length).headD ⟨none, false⟩).wire.isSome := by
    rcases hact with h | h
    · exact Or.inl h
    · right
      cases hB' : B.length with
      | zero => omega
      | succ _ => cases A with | nil => simp at h | cons _ _ => simpa [sliceM, hB'] using h
  have hctxL : CtxOK U (B ++ (optL cin ++ optL (some co)) ++ revBankWires bks.reverse ++ pool) :=
    CtxOK.of_count_le hctx (fun w => by have hw := hbr.2.1 w; simp only [List.count_append, optL_some, W4_Toom4_Square.optL_some]; omega)
  have hAdisjL : ∀ w ∈ mbitWires A, w ∉ B ++ (optL cin ++ optL (some co)) ++ revBankWires bks.reverse ++ pool := fun w hw hm =>
    hAdisj w hw (by
      have hcnt : 0 < (B ++ optL cin ++ [co] ++ kept.map BankEntry.kc ++ pool).count w := by
        have hw1 := hbr.2.1 w; have hp := List.count_pos_iff.mpr hm
        simp only [List.count_append, optL_some, W4_Toom4_Square.optL_some] at hp ⊢; omega
      exact List.count_pos_iff.mp hcnt)
  have hL := addKBCMappedRevLoopGen_stat true A B (optL cin ++ optL (some co)) bks.reverse pool
    hctxL hAU hAdisjL (by simpa only [optL_eq_sq] using hbr.2.2) (buildRevBanks_act A B.length 0 cin (some co) kept hact0 hke1)
    (by rw [hshape]; exact hok)
  unfold addKBCMappedRevCout0T addKBCMappedRevCout0TCnt
  rw [hshape] at hL
  exact ⟨hL.1, hL.2.1, fun w => by rw [hL.2.2 w, hbr.2.1 w]⟩

theorem rsubKBCMapped_stat {U : List Wire} (A : List MBit) (dst : List Wire) (pool : Pool)
    (hctx : CtxOK U (dst ++ pool))
    (hAU : ∀ w ∈ mbitWires A, w ∈ U)
    (hAdisj : ∀ w ∈ mbitWires A, w ∉ dst ++ pool)
    (hD : 1 ≤ dst.length)
    (hok : (rsubKBCMappedCnt dst.length pool.length).1 = true) :
    ProgStatLe U (rsubKBCMapped A dst pool).1 (rsubKBCMappedCnt dst.length pool.length).2.1 ∧
    ((rsubKBCMapped A dst pool).2.1.map fun e => (e.pos, e.bsz)) =
      (rsubKBCMappedCnt dst.length pool.length).2.2.1 ∧
    (rsubKBCMapped A dst pool).2.2.length = (rsubKBCMappedCnt dst.length pool.length).2.2.2 ∧
    ∀ w, ((rsubKBCMapped A dst pool).2.1.map BankEntry.kc).count w +
      (rsubKBCMapped A dst pool).2.2.count w = pool.count w := by
  unfold rsubKBCMappedCnt at hok ⊢
  by_cases hp1 : pool.length < 1
  · simp only [hp1, ↓reduceIte] at hok; cases hok
  · simp only [hp1, ↓reduceIte] at hok ⊢
    unfold rsubKBCMapped
    have ha := alloc1_spec pool (by omega)
    rcases he1 : alloc1 pool with ⟨w1, p1⟩
    rw [he1] at ha; dsimp only at ha ⊢
    have hK := addKBCMapped_stat A dst (some w1) none p1
      (hctx.of_count_le fun w => by have _o1 := ha.2 w; simp only [optL_some, W4_Toom4_Square.optL_some, optL_none, W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; clear * - _o1; omega)
      hAU
      (fun w hw hm => hAdisj w hw (by
        have hcnt : 0 < (dst ++ pool).count w := by
          have := ha.2 w; have := List.count_pos_iff.mpr hm
          simp only [optL_some, W4_Toom4_Square.optL_some, optL_none, W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega
        exact List.count_pos_iff.mp hcnt))
      hD (Or.inl rfl) (by rw [Option.isSome_none, ha.1]; exact hok)
    rcases he2 : addKBCMapped A dst (some w1) none p1 with ⟨prg, kept, p2⟩
    rw [he2, Option.isSome_none, ha.1] at hK; dsimp only at hK ⊢
    have hr := release1_spec w1 p2
    have hN := (notReg_stat dst (fun w hw => hctx.sub w (by simp [hw]))).toLe
    have hX := (ProgStat.X (a := w1) (hctx.mem_of_count_le fun w => by have _o1 := ha.2 w; simp only [List.count_append]; clear * - _o1; omega)).toLe
    refine ⟨(((hN.append hX).append hK.1).append hX).of_sl_le (by simp [Counts.add]) (by simp [Counts.add]) (by simp [Counts.add]),
      hK.2.1, by rw [hr.1, hK.2.2.1], fun w => by have _o1 := hr.2 w; have _o2 := hK.2.2.2 w; have _o3 := ha.2 w; clear * - _o1 _o2 _o3; omega⟩

theorem rsubKBCMappedRev_stat {U : List Wire} (A : List MBit) (dst : List Wire) (kept : List BankEntry) (pool : Pool)
    (hctx : CtxOK U (dst ++ kept.map BankEntry.kc ++ pool))
    (hAU : ∀ w ∈ mbitWires A, w ∈ U)
    (hAdisj : ∀ w ∈ mbitWires A, w ∉ dst ++ kept.map BankEntry.kc ++ pool)
    (hD : 1 ≤ dst.length)
    (hok : (rsubKBCMappedRevCnt dst.length (kept.map fun e => (e.pos, e.bsz)) pool.length).1 = true) :
    ProgStatLe U (rsubKBCMappedRev A dst kept pool).1
      (rsubKBCMappedRevCnt dst.length (kept.map fun e => (e.pos, e.bsz)) pool.length).2.1 ∧
    (rsubKBCMappedRev A dst kept pool).2.length =
      (rsubKBCMappedRevCnt dst.length (kept.map fun e => (e.pos, e.bsz)) pool.length).2.2 ∧
    ∀ w, (rsubKBCMappedRev A dst kept pool).2.count w = (kept.map BankEntry.kc).count w + pool.count w := by
  unfold rsubKBCMappedRevCnt at hok ⊢
  by_cases hp1 : pool.length < 1
  · simp only [hp1, ↓reduceIte] at hok; cases hok
  · simp only [hp1, ↓reduceIte] at hok ⊢
    unfold rsubKBCMappedRev
    have ha := alloc1_spec pool (by omega)
    rcases he1 : alloc1 pool with ⟨w1, p1⟩
    rw [he1] at ha; dsimp only at ha ⊢
    have hK := addKBCMappedRev_stat A dst kept (some w1) none p1
      (hctx.of_count_le fun w => by have _o1 := ha.2 w; simp only [optL_some, W4_Toom4_Square.optL_some, optL_none, W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; clear * - _o1; omega)
      hAU
      (fun w hw hm => hAdisj w hw (by
        have hcnt : 0 < (dst ++ kept.map BankEntry.kc ++ pool).count w := by
          have := ha.2 w; have := List.count_pos_iff.mpr hm
          simp only [optL_some, W4_Toom4_Square.optL_some, optL_none, W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega
        exact List.count_pos_iff.mp hcnt))
      hD (Or.inl rfl) (by rw [Option.isSome_some, Option.isSome_none, ha.1]; exact hok)
    rcases he2 : addKBCMappedRev A dst kept (some w1) none p1 with ⟨prg, p2⟩
    rw [he2, Option.isSome_some, Option.isSome_none, ha.1] at hK; dsimp only at hK ⊢
    have hr := release1_spec w1 p2
    have hN := (notReg_stat dst (fun w hw => hctx.sub w (by simp [hw]))).toLe
    have hX := (ProgStat.X (a := w1) (hctx.mem_of_count_le fun w => by have _o1 := ha.2 w; simp only [List.count_append]; clear * - _o1; omega)).toLe
    refine ⟨(((hX.append hK.1).append hX).append hN).of_sl_le (by simp [Counts.add]) (by simp [Counts.add])
        (by dsimp only [Counts.add]; exact Nat.le_of_eq (by ring)),
      by rw [hr.1, hK.2.1], fun w => by have _o1 := hr.2 w; have _o2 := hK.2.2 w; have _o3 := ha.2 w; clear * - _o1 _o2 _o3; omega⟩

end ECDSAAdd.Entrant.OptSquareCFull
end Consolidated_OptSquareCFull_MBit


-- ===== Section 3: `CascadeC` (Fused `W_lo += 2^193 * V` Cascade, `709 T / 699 M` Fwd, `699 T / 709 M` Rev) =====
section Consolidated_OptSquareCFull_CascadeC

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 512
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OptSquareCFull

open ECDSAAdd Challenge ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic
open W4_Toom4_Square hiding count_cons_eq count_drop_headD_split count_drop_le count_headD_add_tail count_slice_le count_take_le count_take_add_drop optL optL_none optL_some slice_length_of_le v33OptWires_mem
open W4_Toom4_Sem W4_Toom4_Arith7 OptSquareR34
open W4_Toom4_Sem7a hiding interpRegsWires

/-! ### 3a. Pure `CascadeC` Arithmetic (`1 + 8*Whi + 2^256*H + 2^512*ov512 = (2*m+1)^2 + 2^193*V`) -/

def casD2 (V : Nat) : Nat := V % 2 ^ 65
def casD3 (V : Nat) : Nat := (V / 2 ^ 65) % 2 ^ 64
def casD4 (V : Nat) : Nat := (V / 2 ^ 129) % 2 ^ 64
def casD5 (V : Nat) : Nat := V / 2 ^ 193

def casS1 (y0r y1 : Nat) : Nat :=
  (iv_c1 y0r y1 / 2) % 2 ^ 63 + ((y0r * y0r + y0r) / 2) / 2 ^ 62

def casK1 (y0r y1 : Nat) : Bool := decide (2 ^ 63 ≤ casS1 y0r y1)

def casC1New (y0r y1 : Nat) : Nat :=
  casS1 y0r y1 % 2 ^ 63 + 2 ^ 63 * ((iv_c1 y0r y1 / 2) / 2 ^ 63)

def casA2 (V y0r y1 : Nat) : Nat :=
  (iv_c1 y0r y1 / 2) / 2 ^ 63 + 2 ^ 65 * casD2 V

def casV2 (V y0r y1 y2 : Nat) : Nat :=
  iv_c2 y0r y1 y2 + casA2 V y0r y1 + (casK1 y0r y1).toNat

def casC2New (V y0r y1 y2 : Nat) : Nat := casV2 V y0r y1 y2 % 2 ^ 130
def casK2 (V y0r y1 y2 : Nat) : Bool := decide (2 ^ 130 ≤ casV2 V y0r y1 y2)

def casA3 (V y0r y1 y2 : Nat) : Nat :=
  casC2New V y0r y1 y2 / 2 ^ 64 + 2 ^ 66 * ((casD3 V + (casK2 V y0r y1 y2).toNat) % 2 ^ 64)

def casV3 (V y0r y1 y2 y3 : Nat) : Nat :=
  iv_c3 y0r y1 y2 y3 + casC2New V y0r y1 y2 / 2 ^ 64 + 2 ^ 66 * (casD3 V + (casK2 V y0r y1 y2).toNat)

def casC3New (V y0r y1 y2 y3 : Nat) : Nat := casV3 V y0r y1 y2 y3 % 2 ^ 130
def casK3 (V y0r y1 y2 y3 : Nat) : Bool := decide (2 ^ 130 ≤ casV3 V y0r y1 y2 y3)

def casA4 (V y0r y1 y2 y3 : Nat) : Nat :=
  casC3New V y0r y1 y2 y3 / 2 ^ 64 + 2 ^ 66 * (casD4 V + (casK3 V y0r y1 y2 y3).toNat)

def casV4 (V y0r y1 y2 y3 : Nat) : Nat :=
  iv_c4 y1 y2 y3 + casA4 V y0r y1 y2 y3

def casK4 (V y0r y1 y2 y3 : Nat) : Bool := decide (2 ^ 130 ≤ casV4 V y0r y1 y2 y3)

def casA5 (V y0r y1 y2 y3 : Nat) : Nat :=
  (casV4 V y0r y1 y2 y3 / 2 ^ 65) % 2 ^ 65 + 2 ^ 65 * ((casD5 V + (casK4 V y0r y1 y2 y3).toNat) % 2 ^ 63)

def casV5 (V y0r y1 y2 y3 : Nat) : Nat :=
  iv_c5 y2 y3 / 2 + (casV4 V y0r y1 y2 y3 / 2 ^ 65) % 2 ^ 65 + 2 ^ 65 * (casD5 V + (casK4 V y0r y1 y2 y3).toNat)

def casC5New (V y0r y1 y2 y3 : Nat) : Nat := casV5 V y0r y1 y2 y3 % 2 ^ 128
def casK5 (V y0r y1 y2 y3 : Nat) : Bool := decide (2 ^ 128 ≤ casV5 V y0r y1 y2 y3)

def casA6 (V y0r y1 y2 y3 : Nat) : Nat :=
  casC5New V y0r y1 y2 y3 / 2 ^ 63 + 2 ^ 65 * (casK5 V y0r y1 y2 y3).toNat

def casV6 (V y0r y1 y2 y3 : Nat) : Nat :=
  iv_c6 y3 + casA6 V y0r y1 y2 y3

def casC6New (V y0r y1 y2 y3 : Nat) : Nat := casV6 V y0r y1 y2 y3 % 2 ^ 128
def casOv512 (V y0r y1 y2 y3 : Nat) : Bool := decide (2 ^ 128 ≤ casV6 V y0r y1 y2 y3)

theorem casV_decomp (V : Nat) (hV : V < 2 ^ 256) :
    V = casD2 V + 2 ^ 65 * casD3 V + 2 ^ 129 * casD4 V + 2 ^ 193 * casD5 V ∧
    casD2 V < 2 ^ 65 ∧ casD3 V < 2 ^ 64 ∧ casD4 V < 2 ^ 64 ∧ casD5 V < 2 ^ 63 := by
  unfold casD2 casD3 casD4 casD5
  refine ⟨?_, Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity),
    Nat.mod_lt _ (by positivity), by omega⟩
  omega

theorem decide_le_toNat_eq_div (x M : Nat) (hM : 0 < M) (hlt : x < 2 * M) :
    (decide (M ≤ x)).toNat = x / M := by
  by_cases h : M ≤ x
  · rw [decide_eq_true h, Bool.toNat_true]
    have hd := Nat.div_add_mod x M
    have hm := Nat.mod_lt x hM
    have h1 : 1 ≤ x / M := by
      by_contra h0; have hz : x / M = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz, Nat.mul_zero, Nat.zero_add] at hd; omega
    have h2 : x / M < 2 := by
      by_contra h2; have hmul : M * 2 ≤ M * (x / M) := Nat.mul_le_mul_left M (Nat.le_of_not_lt h2); omega
    omega
  · rw [decide_eq_false h, Bool.toNat_false, Nat.div_eq_of_lt (by omega)]

theorem cascadeC_arith (V y0r y1 y2 y3 : Nat)
    (hV : V < 2 ^ 256) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64) :
    let y0 := 2 * y0r + 1
    let m := y0r + 2 ^ 63 * y1 + 2 ^ 127 * y2 + 2 ^ 191 * y3
    let r0Lo := ((y0r * y0r + y0r) / 2) % 2 ^ 62
    let Whi := r0Lo + 2 ^ 62 * (casC1New y0r y1 % 2 ^ 63) +
               2 ^ 125 * (casC2New V y0r y1 y2 % 2 ^ 64) +
               2 ^ 189 * (casC3New V y0r y1 y2 y3 % 2 ^ 64)
    let H := casV4 V y0r y1 y2 y3 % 2 ^ 65 +
             2 ^ 65 * (casC5New V y0r y1 y2 y3 % 2 ^ 63) +
             2 ^ 128 * casC6New V y0r y1 y2 y3
    casS1 y0r y1 < 2 ^ 64 ∧
    casV2 V y0r y1 y2 < 2 ^ 131 ∧
    casV3 V y0r y1 y2 y3 < 2 ^ 131 ∧
    (casD3 V = 2 ^ 64 - 1 → casK2 V y0r y1 y2 = true → iv_c3 y0r y1 y2 y3 + casC2New V y0r y1 y2 / 2 ^ 64 < 2 ^ 130) ∧
    casV4 V y0r y1 y2 y3 < 2 ^ 131 ∧
    casV5 V y0r y1 y2 y3 < 2 ^ 129 ∧
    (casD5 V = 2 ^ 63 - 1 → casK4 V y0r y1 y2 y3 = true → iv_c5 y2 y3 / 2 + (casV4 V y0r y1 y2 y3 / 2 ^ 65) % 2 ^ 65 < 2 ^ 128) ∧
    casV6 V y0r y1 y2 y3 < 2 ^ 129 ∧
    1 + 8 * Whi + 2 ^ 256 * H + 2 ^ 512 * (casOv512 V y0r y1 y2 y3).toNat =
      (2 * m + 1) * (2 * m + 1) + 2 ^ 193 * V ∧
    (casOv512 V y0r y1 y2 y3 = true → H < 2 ^ 193) := by
  intro y0 m r0Lo Whi H
  obtain ⟨hVd, hD2, hD3, hD4, hD5⟩ := casV_decomp V hV
  have hy0_lt : y0 < 2 ^ 64 := by omega
  have hy0r_le : y0r ≤ 2 ^ 63 - 1 := by omega
  have hy0_le : y0 ≤ 2 ^ 64 - 1 := by omega
  have hy1_le : y1 ≤ 2 ^ 64 - 1 := by omega
  have hy2_le : y2 ≤ 2 ^ 64 - 1 := by omega
  have hy3_le : y3 ≤ 2 ^ 64 - 1 := by omega
  have hr0_lt : (y0r * y0r + y0r) / 2 < 2 ^ 125 := by
    have : y0r * y0r + y0r ≤ (2 ^ 63 - 1) * (2 ^ 63 - 1) + (2 ^ 63 - 1) :=
      Nat.add_le_add (Nat.mul_le_mul hy0r_le hy0r_le) hy0r_le
    omega
  have hc0_eq : 1 + 8 * ((y0r * y0r + y0r) / 2) = y0 * y0 := by
    have hev : 2 ∣ y0r * y0r + y0r := by
      rcases Nat.mod_two_eq_zero_or_one y0r with h | h
      · exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mul_mod, h])
      · exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.mul_mod, h])
    have hmul : 2 * ((y0r * y0r + y0r) / 2) = y0r * y0r + y0r := Nat.mul_div_cancel' hev
    dsimp only [y0]; nlinarith
  have hc1_eq : iv_c1 y0r y1 / 2 = y0 * y1 := by
    unfold iv_c1 c1Of iv_y0; dsimp only [y0]; omega
  have hc1_lt : iv_c1 y0r y1 / 2 < 2 ^ 128 := by
    rw [hc1_eq]; have := Nat.mul_lt_mul'' hy0_lt hy1; omega
  have hc2_eq : iv_c2 y0r y1 y2 = 2 * (y0 * y2) + y1 * y1 := by unfold iv_c2 c2Of iv_y0; dsimp only [y0]; ring
  have hc2_lt : iv_c2 y0r y1 y2 < 3 * 2 ^ 128 := by
    rw [hc2_eq]; have := Nat.mul_lt_mul'' hy0_lt hy2; have := Nat.mul_lt_mul'' hy1 hy1; omega
  have hc3_eq : iv_c3 y0r y1 y2 y3 = 2 * (y0 * y3) + 2 * (y1 * y2) := by unfold iv_c3 c3Of iv_y0; dsimp only [y0]
  have hc3_le : iv_c3 y0r y1 y2 y3 ≤ 4 * (2 ^ 64 - 1) * (2 ^ 64 - 1) := by
    rw [hc3_eq]
    have h1 := Nat.mul_le_mul hy0_le hy3_le
    have h2 := Nat.mul_le_mul hy1_le hy2_le
    omega
  have hc4_eq : iv_c4 y1 y2 y3 = 2 * (y1 * y3) + y2 * y2 := by unfold iv_c4 c4Of; ring
  have hc4_lt : iv_c4 y1 y2 y3 < 3 * 2 ^ 128 := by
    rw [hc4_eq]; have := Nat.mul_lt_mul'' hy1 hy3; have := Nat.mul_lt_mul'' hy2 hy2; omega
  have hc5_eq : iv_c5 y2 y3 / 2 = y2 * y3 := by unfold iv_c5 c5Of; omega
  have hc5_le : iv_c5 y2 y3 / 2 ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := by
    rw [hc5_eq]; exact Nat.mul_le_mul hy2_le hy3_le
  have hc6_eq : iv_c6 y3 = y3 * y3 := by unfold iv_c6 c6Of; rfl
  have hc6_lt : iv_c6 y3 < 2 ^ 128 := by
    rw [hc6_eq]; have := Nat.mul_lt_mul'' hy3 hy3; simpa [← Nat.pow_add] using this
  -- Step bounds
  have hS1_lt : casS1 y0r y1 < 2 ^ 64 := by unfold casS1; omega
  have hK1_div : (casK1 y0r y1).toNat = casS1 y0r y1 / 2 ^ 63 :=
    decide_le_toNat_eq_div _ (2 ^ 63) (by positivity) (by omega)
  have hV2_lt : casV2 V y0r y1 y2 < 2 ^ 131 := by
    unfold casV2 casA2; have := Bool.toNat_le (casK1 y0r y1); omega
  have hK2_div : (casK2 V y0r y1 y2).toNat = casV2 V y0r y1 y2 / 2 ^ 130 :=
    decide_le_toNat_eq_div _ (2 ^ 130) (by positivity) (by omega)
  have hC2_hi : casC2New V y0r y1 y2 / 2 ^ 64 < 2 ^ 66 := by unfold casC2New; omega
  have hV3_lt : casV3 V y0r y1 y2 y3 < 2 ^ 131 := by
    unfold casV3; have := Bool.toNat_le (casK2 V y0r y1 y2); omega
  have hK3_div : (casK3 V y0r y1 y2 y3).toNat = casV3 V y0r y1 y2 y3 / 2 ^ 130 :=
    decide_le_toNat_eq_div _ (2 ^ 130) (by positivity) (by omega)
  have hD3_nc : casD3 V = 2 ^ 64 - 1 → casK2 V y0r y1 y2 = true →
      iv_c3 y0r y1 y2 y3 + casC2New V y0r y1 y2 / 2 ^ 64 < 2 ^ 130 := fun _ _ => by omega
  have hC3_hi : casC3New V y0r y1 y2 y3 / 2 ^ 64 < 2 ^ 66 := by unfold casC3New; omega
  have hV4_lt : casV4 V y0r y1 y2 y3 < 7 * 2 ^ 128 + 2 ^ 66 := by
    unfold casV4 casA4; have := Bool.toNat_le (casK3 V y0r y1 y2 y3); omega
  have hV4_131 : casV4 V y0r y1 y2 y3 < 2 ^ 131 := by omega
  have hK4_div : (casK4 V y0r y1 y2 y3).toNat = casV4 V y0r y1 y2 y3 / 2 ^ 130 :=
    decide_le_toNat_eq_div _ (2 ^ 130) (by positivity) (by omega)
  have hD5_nc : casD5 V = 2 ^ 63 - 1 → casK4 V y0r y1 y2 y3 = true →
      iv_c5 y2 y3 / 2 + (casV4 V y0r y1 y2 y3 / 2 ^ 65) % 2 ^ 65 < 2 ^ 128 := by
    intro _ hk4
    have h4ge : 2 ^ 130 ≤ casV4 V y0r y1 y2 y3 := of_decide_eq_true hk4
    have hlo : (casV4 V y0r y1 y2 y3 / 2 ^ 65) % 2 ^ 65 < 3 * 2 ^ 63 + 2 := by omega
    omega
  have hV5_lt : casV5 V y0r y1 y2 y3 < 2 ^ 129 := by
    unfold casV5
    by_cases hk4 : casK4 V y0r y1 y2 y3 = true
    · have h4ge : 2 ^ 130 ≤ casV4 V y0r y1 y2 y3 := of_decide_eq_true hk4
      have hlo : (casV4 V y0r y1 y2 y3 / 2 ^ 65) % 2 ^ 65 < 3 * 2 ^ 63 + 2 := by omega
      rw [hk4, Bool.toNat_true]; omega
    · have hk4f : casK4 V y0r y1 y2 y3 = false := Bool.eq_false_iff.mpr hk4
      rw [hk4f, Bool.toNat_false]; omega
  have hK5_div : (casK5 V y0r y1 y2 y3).toNat = casV5 V y0r y1 y2 y3 / 2 ^ 128 :=
    decide_le_toNat_eq_div _ (2 ^ 128) (by positivity) (by omega)
  have hV6_lt : casV6 V y0r y1 y2 y3 < 2 ^ 129 := by
    unfold casV6 casA6 casC5New; have := Bool.toNat_le (casK5 V y0r y1 y2 y3); omega
  have hOv_div : (casOv512 V y0r y1 y2 y3).toNat = casV6 V y0r y1 y2 y3 / 2 ^ 128 :=
    decide_le_toNat_eq_div _ (2 ^ 128) (by positivity) (by omega)
  -- Exact telescoping polynomial identity!
  have hPol : (2 * m + 1) * (2 * m + 1) =
      y0 * y0 + 2 ^ 64 * (2 * (y0 * y1)) + 2 ^ 128 * (2 * y0 * y2 + y1 * y1) +
      2 ^ 192 * (2 * y0 * y3 + 2 * y1 * y2) + 2 ^ 256 * (2 * y1 * y3 + y2 * y2) +
      2 ^ 320 * (2 * (y2 * y3)) + 2 ^ 384 * (y3 * y3) := by
    have hm_eq : 2 * m + 1 = y0 + 2 ^ 64 * y1 + 2 ^ 128 * y2 + 2 ^ 192 * y3 := by
      dsimp only [m, y0]; ring
    rw [hm_eq]; ring
  have h1 : casS1 y0r y1 = casC1New y0r y1 % 2 ^ 63 + 2 ^ 63 * (casK1 y0r y1).toNat := by
    rw [hK1_div]; unfold casC1New; omega
  have h2 : casV2 V y0r y1 y2 = casC2New V y0r y1 y2 % 2 ^ 64 + 2 ^ 64 * (casC2New V y0r y1 y2 / 2 ^ 64) +
      2 ^ 130 * (casK2 V y0r y1 y2).toNat := by
    rw [hK2_div]; unfold casC2New; omega
  have h3 : casV3 V y0r y1 y2 y3 = casC3New V y0r y1 y2 y3 % 2 ^ 64 + 2 ^ 64 * (casC3New V y0r y1 y2 y3 / 2 ^ 64) +
      2 ^ 130 * (casK3 V y0r y1 y2 y3).toNat := by
    rw [hK3_div]; unfold casC3New; omega
  have h4 : casV4 V y0r y1 y2 y3 = casV4 V y0r y1 y2 y3 % 2 ^ 65 +
      2 ^ 65 * ((casV4 V y0r y1 y2 y3 / 2 ^ 65) % 2 ^ 65) + 2 ^ 130 * (casK4 V y0r y1 y2 y3).toNat := by
    rw [hK4_div]; omega
  have h5 : casV5 V y0r y1 y2 y3 = casC5New V y0r y1 y2 y3 % 2 ^ 63 + 2 ^ 63 * (casC5New V y0r y1 y2 y3 / 2 ^ 63) +
      2 ^ 128 * (casK5 V y0r y1 y2 y3).toNat := by
    rw [hK5_div]; unfold casC5New; omega
  have h6 : casV6 V y0r y1 y2 y3 = casC6New V y0r y1 y2 y3 + 2 ^ 128 * (casOv512 V y0r y1 y2 y3).toNat := by
    rw [hOv_div]; unfold casC6New; omega
  have hId : 1 + 8 * Whi + 2 ^ 256 * H + 2 ^ 512 * (casOv512 V y0r y1 y2 y3).toNat =
      (2 * m + 1) * (2 * m + 1) + 2 ^ 193 * V := by
    have hr0_dec : (y0r * y0r + y0r) / 2 = r0Lo + 2 ^ 62 * (((y0r * y0r + y0r) / 2) / 2 ^ 62) := by
      dsimp only [r0Lo]; omega
    have hc1_dec : y0 * y1 = (iv_c1 y0r y1 / 2) % 2 ^ 63 + 2 ^ 63 * ((iv_c1 y0r y1 / 2) / 2 ^ 63) := by
      rw [← hc1_eq]; omega
    have eS1 : (iv_c1 y0r y1 / 2) % 2 ^ 63 + ((y0r * y0r + y0r) / 2) / 2 ^ 62 =
        casC1New y0r y1 % 2 ^ 63 + 2 ^ 63 * (casK1 y0r y1).toNat := h1
    have eV2 : (2 * (y0 * y2) + y1 * y1) + ((iv_c1 y0r y1 / 2) / 2 ^ 63 + 2 ^ 65 * casD2 V) + (casK1 y0r y1).toNat =
        casC2New V y0r y1 y2 % 2 ^ 64 + 2 ^ 64 * (casC2New V y0r y1 y2 / 2 ^ 64) + 2 ^ 130 * (casK2 V y0r y1 y2).toNat := by
      rw [← hc2_eq]; exact h2
    have eV3 : (2 * (y0 * y3) + 2 * (y1 * y2)) + casC2New V y0r y1 y2 / 2 ^ 64 + 2 ^ 66 * (casD3 V + (casK2 V y0r y1 y2).toNat) =
        casC3New V y0r y1 y2 y3 % 2 ^ 64 + 2 ^ 64 * (casC3New V y0r y1 y2 y3 / 2 ^ 64) + 2 ^ 130 * (casK3 V y0r y1 y2 y3).toNat := by
      rw [← hc3_eq]; exact h3
    have eV4 : (2 * (y1 * y3) + y2 * y2) + (casC3New V y0r y1 y2 y3 / 2 ^ 64 + 2 ^ 66 * (casD4 V + (casK3 V y0r y1 y2 y3).toNat)) =
        casV4 V y0r y1 y2 y3 % 2 ^ 65 + 2 ^ 65 * ((casV4 V y0r y1 y2 y3 / 2 ^ 65) % 2 ^ 65) + 2 ^ 130 * (casK4 V y0r y1 y2 y3).toNat := by
      rw [← hc4_eq]; exact h4
    have eV5 : y2 * y3 + (casV4 V y0r y1 y2 y3 / 2 ^ 65) % 2 ^ 65 + 2 ^ 65 * (casD5 V + (casK4 V y0r y1 y2 y3).toNat) =
        casC5New V y0r y1 y2 y3 % 2 ^ 63 + 2 ^ 63 * (casC5New V y0r y1 y2 y3 / 2 ^ 63) + 2 ^ 128 * (casK5 V y0r y1 y2 y3).toNat := by
      rw [← hc5_eq]; exact h5
    have eV6 : y3 * y3 + (casC5New V y0r y1 y2 y3 / 2 ^ 63 + 2 ^ 65 * (casK5 V y0r y1 y2 y3).toNat) =
        casC6New V y0r y1 y2 y3 + 2 ^ 128 * (casOv512 V y0r y1 y2 y3).toNat := by
      rw [← hc6_eq]; exact h6
    conv_rhs => rw [hPol, hVd]
    dsimp only [Whi, H]
    zify at hc0_eq hr0_dec hc1_dec eS1 eV2 eV3 eV4 eV5 eV6 ⊢
    linear_combination
      hc0_eq - 8 * hr0_dec - 2 ^ 65 * hc1_dec - 2 ^ 65 * eS1 - 2 ^ 128 * eV2 -
      2 ^ 192 * eV3 - 2 ^ 256 * eV4 - 2 ^ 321 * eV5 - 2 ^ 384 * eV6
  have hOvH : casOv512 V y0r y1 y2 y3 = true → H < 2 ^ 193 := by
    intro hov
    rw [hov, Bool.toNat_true, Nat.mul_one] at hId
    have hm_lt : 2 * m + 1 < 2 ^ 256 := by dsimp only [m]; omega
    have hsq_lt : (2 * m + 1) * (2 * m + 1) < 2 ^ 512 := by
      have : (2 * m + 1) * (2 * m + 1) < 2 ^ 256 * 2 ^ 256 := Nat.mul_lt_mul'' hm_lt hm_lt
      simpa [← Nat.pow_add] using this
    have hV_lt : 2 ^ 193 * V < 2 ^ 256 * 2 ^ 193 := by
      have : 2 ^ 193 * V < 2 ^ 193 * 2 ^ 256 := Nat.mul_lt_mul_of_pos_left hV (by positivity)
      linarith
    have h256H : 2 ^ 256 * H < 2 ^ 256 * 2 ^ 193 := by linarith
    exact Nat.lt_of_mul_lt_mul_left h256H
  exact ⟨hS1_lt, hV2_lt, hV3_lt, hD3_nc, hV4_131, hV5_lt, hD5_nc, hV6_lt, hId, hOvH⟩

/-! ### 3b. `CascadeStateC`, `toom4CascadeFwdC`, `toom4CascadeRevC` -/

structure CascadeStateC where
  k1 : Wire
  k2 : Wire
  k3 : Wire
  k5 : Wire
  ov512 : Wire
  kc2 : List BankEntry
  kc3 : List BankEntry
  kc4 : List BankEntry
  kc5 : List BankEntry
  kc6 : List BankEntry
  c6_0 : Wire
  c6_1 : Wire
  c6 : List Wire

def cascadeExtraWiresC (C : CascadeStateC) : List Wire :=
  [C.k1, C.k2, C.k3, C.k5, C.ov512, C.c6_0, C.c6_1] ++
  keptWires C.kc2 ++ keptWires C.kc3 ++ keptWires C.kc4 ++ keptWires C.kc5 ++ keptWires C.kc6

def toom4CascadeFwdC (V : Nat) (y3_0 : Wire) (I : InterpRegs) (pool : Pool) :
    Program × CascadeStateC × Pool :=
  let D2 := casD2 V
  let D3 := casD3 V
  let D4 := casD4 V
  let D5 := casD5 V
  let (k1, p0) := alloc1 pool
  let (cs62, p0a) := alloc 62 p0
  let p1 := addGidney (slice I.r0Hi 62 125) (slice I.c1Hi 0 63) cs62 none (some k1)
  let pool1 := release cs62 p0a
  let (k2, pool1a) := alloc1 pool1
  let A2 := wireBits (slice I.c1Hi 63 128) ++ constBits 65 D2
  let (p2, kc2, pool2) := addKBCMapped A2 I.c2 (some k1) (some k2) pool1a
  let (k3, pool2a) := alloc1 pool2
  let A3 := wireBits (slice I.c2 64 130) ++ affineBits 64 D3 k2
  let (p3a, kc3, pool3) := addKBCMapped A3 I.c3 none (some k3) pool2a
  let p3 := p3a ++ (if D3 == 2 ^ 64 - 1 then [.CX k2 k3] else [])
  let A4 := wireBits (slice I.c3 64 130) ++ affineBits 65 D4 k3
  let (p4, kc4, pool4) := rsubKBCMapped A4 I.c4 pool3
  let k4 := (I.c4.drop 130).headD 0
  let (k5, pool4a) := alloc1 pool4
  let A5 := wireBits (slice I.c4 65 130) ++ affineBits 63 D5 k4
  let (p5a, kc5, pool5) := addKBCMapped A5 I.c5Hi none (some k5) pool4a
  let p5 := p5a ++ (if D5 == 2 ^ 63 - 1 then [.CX k4 k5] else [])
  let (c6_0, c6_1, pool5a) := alloc2 pool5
  let (ov512, pool6) := alloc1 pool5a
  let c6 := c6_0 :: c6_1 :: I.r6Hi
  let (p6, kc6, pool7) := addKBC (slice I.c5Hi 63 128 ++ [k5]) c6 none (some ov512) pool6
  (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ [.CX y3_0 c6_0] ++ p6,
   ⟨k1, k2, k3, k5, ov512, kc2, kc3, kc4, kc5, kc6, c6_0, c6_1, c6⟩, pool7)

def toom4CascadeRevC (V : Nat) (y3_0 : Wire) (I : InterpRegs) (C : CascadeStateC) (pool : Pool) :
    Program × Pool :=
  let D2 := casD2 V
  let D3 := casD3 V
  let D4 := casD4 V
  let D5 := casD5 V
  let k4 := (I.c4.drop 130).headD 0
  let (p6, pool1) := addKBCRevCout0T (slice I.c5Hi 63 128 ++ [C.k5]) C.c6 C.kc6 none C.ov512 pool
  let pool2 := release [C.c6_0, C.c6_1, C.ov512] pool1
  let A5 := wireBits (slice I.c4 65 130) ++ affineBits 63 D5 k4
  let (p5a, pool3a) := addKBCMappedRevCout0T A5 I.c5Hi C.kc5 none C.k5 pool2
  let p5 := (if D5 == 2 ^ 63 - 1 then [.CX k4 C.k5] else []) ++ p5a
  let pool3 := release1 C.k5 pool3a
  let A4 := wireBits (slice I.c3 64 130) ++ affineBits 65 D4 C.k3
  let (p4, pool4) := rsubKBCMappedRev A4 I.c4 C.kc4 pool3
  let A3 := wireBits (slice I.c2 64 130) ++ affineBits 64 D3 C.k2
  let (p3a, pool5a) := addKBCMappedRevCout0T A3 I.c3 C.kc3 none C.k3 pool4
  let p3 := (if D3 == 2 ^ 64 - 1 then [.CX C.k2 C.k3] else []) ++ p3a
  let pool5 := release1 C.k3 pool5a
  let A2 := wireBits (slice I.c1Hi 63 128) ++ constBits 65 D2
  let (p2, pool6a) := addKBCMappedRevCout0T A2 I.c2 C.kc2 (some C.k1) C.k2 pool5
  let pool6 := release1 C.k2 pool6a
  let (cs62, pool6b) := alloc 62 pool6
  let p1 := subGidneyCout0T (slice I.r0Hi 62 125) (slice I.c1Hi 0 63) cs62 none C.k1
  let pool7 := release1 C.k1 (release cs62 pool6b)
  (p6 ++ [.CX y3_0 C.c6_0] ++ p5 ++ p4 ++ p3 ++ p2 ++ p1, pool7)

/-! ### 3c. `CascadeValuesC`, `CascadeKeptBitsC`, `CascadeAvC`, `CascadeLayoutsC` -/

def CascadeValuesC (V y0r y1 y2 y3 : Nat) (I : InterpRegs) (C : CascadeStateC) (b : BasisState) : Prop :=
  regValue I.r0Hi b = (y0r * y0r + y0r) / 2 ∧
  regValue I.c1Hi b = casC1New y0r y1 ∧
  regValue I.c2 b = casC2New V y0r y1 y2 ∧
  regValue I.c3 b = casC3New V y0r y1 y2 y3 ∧
  regValue I.c4 b = casV4 V y0r y1 y2 y3 ∧
  regValue I.c5Hi b = casC5New V y0r y1 y2 y3 ∧
  regValue C.c6 b = casC6New V y0r y1 y2 y3 ∧
  b C.ov512 = casOv512 V y0r y1 y2 y3

structure CascadeKeptBitsC (V y0r y1 y2 y3 : Nat) (C : CascadeStateC) (b : BasisState) : Prop where
  b1 : b C.k1 = casK1 y0r y1
  b2 : b C.k2 = casK2 V y0r y1 y2
  b3 : b C.k3 = casK3 V y0r y1 y2 y3
  b5 : b C.k5 = casK5 V y0r y1 y2 y3
  k2 : AddKbcKept (casA2 V y0r y1) (iv_c2 y0r y1 y2) (casK1 y0r y1) C.kc2 b
  k3 : AddKbcKept (casA3 V y0r y1 y2) (iv_c3 y0r y1 y2 y3) false C.kc3 b
  k4 : RsubKbcKept (casA4 V y0r y1 y2 y3) ((2 ^ 131 - iv_c4 y1 y2 y3) % 2 ^ 131) C.kc4 b
  k5 : AddKbcKept (casA5 V y0r y1 y2 y3) (iv_c5 y2 y3 / 2) false C.kc5 b
  k6 : AddKbcKept (casA6 V y0r y1 y2 y3) (iv_c6 y3) false C.kc6 b

theorem CascadeKeptBitsC.congr {V y0r y1 y2 y3 : Nat} {C : CascadeStateC} {b1 b2 : BasisState}
    (h : ∀ w ∈ cascadeExtraWiresC C, b2 w = b1 w) (hk : CascadeKeptBitsC V y0r y1 y2 y3 C b1) :
    CascadeKeptBitsC V y0r y1 y2 y3 C b2 := by
  have sub : ∀ {ks : List BankEntry}, (∀ w ∈ keptWires ks, w ∈ cascadeExtraWiresC C) →
      ∀ w ∈ keptWires ks, b2 w = b1 w := fun hs w hw => h w (hs w hw)
  exact ⟨
    (h C.k1 (by simp [cascadeExtraWiresC])).trans hk.b1,
    (h C.k2 (by simp [cascadeExtraWiresC])).trans hk.b2,
    (h C.k3 (by simp [cascadeExtraWiresC])).trans hk.b3,
    (h C.k5 (by simp [cascadeExtraWiresC])).trans hk.b5,
    hk.k2.congr (sub fun w hw => by simp [cascadeExtraWiresC, hw]),
    hk.k3.congr (sub fun w hw => by simp [cascadeExtraWiresC, hw]),
    hk.k4.congr (sub fun w hw => by simp [cascadeExtraWiresC, hw]),
    hk.k5.congr (sub fun w hw => by simp [cascadeExtraWiresC, hw]),
    hk.k6.congr (sub fun w hw => by simp [cascadeExtraWiresC, hw])⟩

structure CascadeAvC where
  a2 : Nat
  a3 : Nat
  a4 : Nat
  a5 : Nat
  a6 : Nat

structure CascadeAvRelC (C : CascadeStateC) (p39Len : Nat) (av : CascadeAvC) : Prop where
  ha6 : av.a6 ≤ p39Len
  ha5 : av.a5 ≤ p39Len + C.kc6.length + 3
  ha4 : av.a4 + 1 ≤ p39Len + C.kc6.length + 3 + C.kc5.length + 1
  ha3 : av.a3 ≤ p39Len + C.kc6.length + 3 + C.kc5.length + 1 + C.kc4.length
  ha2 : av.a2 ≤ p39Len + C.kc6.length + 3 + C.kc5.length + 1 + C.kc4.length + C.kc3.length + 1
  ha1 : 62 ≤ p39Len + C.kc6.length + 3 + C.kc5.length + 1 + C.kc4.length + C.kc3.length + 1 + C.kc2.length + 1

structure CascadeLayoutsC (C : CascadeStateC) (av : CascadeAvC) : Prop where
  l2 : KbcLayout 0 130 av.a2 C.kc2
  l3 : KbcLayout 0 130 av.a3 C.kc3
  l4 : KbcLayout 0 131 av.a4 C.kc4
  l5 : KbcLayout 0 128 av.a5 C.kc5
  l6 : KbcLayout 0 128 av.a6 C.kc6

theorem whi_h_spec_C (V : Nat) (I : InterpRegs) (C : CascadeStateC)
    (hI : InterpRegsLenR34 I) (hc6 : C.c6 = C.c6_0 :: C.c6_1 :: I.r6Hi)
    (y0r y1 y2 y3 : Nat) (hV : V < 2 ^ 256)
    (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (b : BasisState) (hCv : CascadeValuesC V y0r y1 y2 y3 I C b) :
    let Whi := slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
               slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64
    let H := slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
             slice I.c5Hi 0 63 ++ slice C.c6 0 128
    let m := y0r + 2 ^ 63 * y1 + 2 ^ 127 * y2 + 2 ^ 191 * y3
    Whi.length = 253 ∧
    H.length = 256 ∧
    (∀ w, Whi.count w + H.count w ≤ (W4_Toom4_Sem7a.interpRegsWires I).count w + ([C.c6_0, C.c6_1] : List Wire).count w) ∧
    1 + 8 * regValue Whi b + 2 ^ 256 * regValue H b + 2 ^ 512 * (b C.ov512).toNat =
      (2 * m + 1) * (2 * m + 1) + 2 ^ 193 * V ∧
    (b C.ov512 = true → regValue H b < 2 ^ 193) := by
  obtain ⟨hr0, hc1, hc2, hc3, hc4, hc5, hr6⟩ := hI
  have hc6l : C.c6.length = 128 := by rw [hc6]; simp [hr6]
  have hAr := cascadeC_arith V y0r y1 y2 y3 hV hy0r hy1 hy2 hy3
  dsimp only at hAr ⊢
  have hWhi_l : (slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
      slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64).length = 253 := by
    simp [slice_length_of_le I.r0Hi 0 61 (by omega), slice_length_of_le I.c1Hi 0 63 (by omega),
      slice_length_of_le I.c2 0 64 (by omega), slice_length_of_le I.c3 0 64 (by omega)]
  have hH_l : (slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
      slice I.c5Hi 0 63 ++ slice C.c6 0 128).length = 256 := by
    simp [slice_length_of_le I.c4 0 64 (by omega), slice_length_of_le I.c5Hi 0 63 (by omega),
      slice_length_of_le C.c6 0 128 (by omega)]
  have hCnt : ∀ w, (slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
      slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64).count w +
      (slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
      slice I.c5Hi 0 63 ++ slice C.c6 0 128).count w ≤
      (W4_Toom4_Sem7a.interpRegsWires I).count w + ([C.c6_0, C.c6_1] : List Wire).count w := fun w => by
    have h0 := count_drop_headD_split (l := I.r0Hi) (k := 61) (by omega) w
    have h4 := count_drop_headD_split (l := I.c4) (k := 64) (by omega) w
    have h1 := count_slice_le I.c1Hi 0 63 w; have h2 := count_slice_le I.c2 0 64 w
    have h3 := count_slice_le I.c3 0 64 w; have h5 := count_slice_le I.c5Hi 0 63 w
    have h6 := count_slice_le C.c6 0 128 w
    have hc6c : C.c6.count w = [C.c6_0].count w + [C.c6_1].count w + I.r6Hi.count w := by
      rw [hc6]; simp only [count_cons_eq, List.count_nil]; omega
    have hs0 : slice I.r0Hi 0 61 = I.r0Hi.take 61 := by simp [slice]
    have hs4 : slice I.c4 0 64 = I.c4.take 64 := by simp [slice]
    rw [hs0, hs4]
    simp only [W4_Toom4_Sem7a.interpRegsWires, List.count_append, count_cons_eq, List.count_nil] at *; omega
  have h62 : ∀ (r : List Wire) (k : Nat), k + 1 ≤ r.length →
      slice r 0 k ++ [((r.drop k).headD 0)] = slice r 0 (k + 1) := by
    intro r k hk
    have hd : 0 < (r.drop k).length := by simp; omega
    rcases he : r.drop k with _ | ⟨a, t⟩
    · simp [he] at hd
    · simp only [slice, List.drop_zero, Nat.sub_zero, List.headD_cons]
      have : r.take (k + 1) = r.take k ++ (r.drop k).take 1 := by
        rw [show k + 1 = k + 1 from rfl, List.take_add]
      rw [this, he]; rfl
  have hWhi_val : regValue (slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
      slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64) b =
      ((y0r * y0r + y0r) / 2) % 2 ^ 62 + 2 ^ 62 * (casC1New y0r y1 % 2 ^ 63) +
      2 ^ 125 * (casC2New V y0r y1 y2 % 2 ^ 64) + 2 ^ 189 * (casC3New V y0r y1 y2 y3 % 2 ^ 64) := by
    rw [h62 I.r0Hi 61 (by omega)]
    simp only [regValue_append_eq, slice_length_of_le I.r0Hi 0 62 (by omega),
      slice_length_of_le I.c1Hi 0 63 (by omega), slice_length_of_le I.c2 0 64 (by omega),
      slice_length_of_le I.c3 0 64 (by omega), List.length_append]
    rw [regValue_slice_eq, regValue_slice_eq, regValue_slice_eq, regValue_slice_eq,
      hCv.1, hCv.2.1, hCv.2.2.1, hCv.2.2.2.1]
    simp only [Nat.pow_zero, Nat.div_one, Nat.sub_zero]
  have hH_val : regValue (slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
      slice I.c5Hi 0 63 ++ slice C.c6 0 128) b =
      casV4 V y0r y1 y2 y3 % 2 ^ 65 + 2 ^ 65 * (casC5New V y0r y1 y2 y3 % 2 ^ 63) +
      2 ^ 128 * casC6New V y0r y1 y2 y3 := by
    rw [h62 I.c4 64 (by omega)]
    have hc6_sl : slice C.c6 0 128 = C.c6 := by rw [slice_eq_drop C.c6 0 128 (by omega), List.drop_zero]
    rw [hc6_sl]
    simp only [regValue_append_eq, slice_length_of_le I.c4 0 65 (by omega),
      slice_length_of_le I.c5Hi 0 63 (by omega), List.length_append]
    rw [regValue_slice_eq, regValue_slice_eq, hCv.2.2.2.2.1, hCv.2.2.2.2.2.1, hCv.2.2.2.2.2.2.1]
    simp only [Nat.pow_zero, Nat.div_one, Nat.sub_zero]
  refine ⟨hWhi_l, hH_l, hCnt, ?_, ?_⟩
  · rw [hWhi_val, hH_val, hCv.2.2.2.2.2.2.2]; exact hAr.2.2.2.2.2.2.2.2.1
  · intro hov; rw [hH_val]; exact hAr.2.2.2.2.2.2.2.2.2 (hCv.2.2.2.2.2.2.2.symm.trans hov)

/-! ### 3d. Semantic Proofs (`toom4CascadeFwdC_spec`, `toom4CascadeRevC_spec`) -/

private theorem addKBCMapped_kept_le_one (A : List MBit) (B : List Wire)
    (cin cout : Option Wire) (pool : Pool) (hB : 1 ≤ B.length) (h2 : 2 ≤ pool.length)
    (hlim : B.length ≤ 2 * pool.length) :
    (addKBCMapped A B cin cout pool).2.1.length ≤ 1 := by
  unfold addKBCMapped
  rcases hBl : B.length with _ | m
  · omega
  · unfold addKBCMappedAux
    rw [hBl]
    simp only [ge_iff_le, Nat.not_le.mpr (Nat.zero_lt_succ m), ↓reduceIte, Nat.sub_zero]
    by_cases hrem : m + 1 - 1 ≤ pool.length
    · simp [show m ≤ pool.length by omega]
    · simp only [hrem, ↓reduceIte]
      have h1 : (alloc1 pool).2.length = pool.length - 1 := (alloc1_perm pool (by omega)).1
      have h2' := alloc_perm (pool.length - 1) (alloc1 pool).2 (by rw [h1])
      have h3 := release_perm (alloc (pool.length - 1) (alloc1 pool).2).1 (alloc (pool.length - 1) (alloc1 pool).2).2
      set p3 := release (alloc (pool.length - 1) (alloc1 pool).2).1 (alloc (pool.length - 1) (alloc1 pool).2).2
      have hp3l : p3.length = pool.length - 1 := by rw [h3.1, h2'.1, h2'.2.1, h1]; omega
      cases hm : m with
      | zero => omega
      | succ m' =>
        unfold addKBCMappedAux
        rw [hBl, hm]
        by_cases hge : pool.length ≥ m' + 1 + 1
        · simp [hge]
        · simp only [hge, ↓reduceIte]
          have hrem2 : m' + 1 + 1 - pool.length - 1 ≤ p3.length := by omega
          have hlt : ¬(m' + 1 < pool.length) := by omega
          simp [hrem2, hlt]

private theorem rsubKBCMapped_kept_le_one (A : List MBit) (dst : List Wire) (pool : Pool)
    (hD : 1 ≤ dst.length) (h3 : 3 ≤ pool.length) (hlim : dst.length ≤ 2 * (pool.length - 1)) :
    (rsubKBCMapped A dst pool).2.1.length ≤ 1 := by
  unfold rsubKBCMapped
  have h1 := (alloc1_perm pool (by omega)).1
  exact addKBCMapped_kept_le_one A dst (some (alloc1 pool).1) none (alloc1 pool).2 hD (by omega) (by omega)

private theorem run_opt_CX (cond : Bool) (c t : Wire) (s : State) (m : List Bool) :
    (run (if cond then [.CX c t] else []) m s).phase = s.phase ∧
    (run (if cond then [.CX c t] else []) m s).basis t = (if cond then s.basis t ^^ s.basis c else s.basis t) ∧
    ∀ q, q ≠ t → (run (if cond then [.CX c t] else []) m s).basis q = s.basis q := by
  cases cond
  · exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · exact r34_run_CX c t s m

private theorem toom4CascadeFwdC_p3_step
    (D3 : Nat) (hD3 : D3 < 2 ^ 64) (c3v c2hi : Nat) (k2v : Bool)
    (hc3_nc : D3 = 2 ^ 64 - 1 → k2v = true → c3v + c2hi < 2 ^ 130)
    (hV3_lt : c3v + c2hi + 2 ^ 66 * (D3 + k2v.toNat) < 2 ^ 131) :
    let a3 := c2hi + 2 ^ 66 * ((D3 + k2v.toNat) % 2 ^ 64)
    let v3 := c3v + c2hi + 2 ^ 66 * (D3 + k2v.toNat)
    (c3v + a3) % 2 ^ 130 = v3 % 2 ^ 130 ∧
    (if (D3 == 2 ^ 64 - 1) then decide (2 ^ 130 ≤ c3v + a3) ^^ k2v else decide (2 ^ 130 ≤ c3v + a3)) =
      decide (2 ^ 130 ≤ v3) := by
  dsimp only
  by_cases hd : D3 = 2 ^ 64 - 1
  · rw [hd]; simp only [beq_self_eq_true, ↓reduceIte]
    cases k2v with
    | false =>
      simp only [Bool.toNat_false, Nat.add_zero, Bool.xor_false,
        Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 1 < 2 ^ 64)]
      rw [← Nat.add_assoc]; exact ⟨rfl, rfl⟩
    | true =>
      have h64 : 2 ^ 64 - 1 + 1 = 2 ^ 64 := Nat.sub_add_cancel Nat.one_le_two_pow
      have h130 : (2 : Nat) ^ 66 * 2 ^ 64 = 2 ^ 130 := (Nat.pow_add 2 66 64).symm
      simp only [Bool.toNat_true, h64, Nat.mod_self, Nat.mul_zero, Nat.add_zero]
      have hnc := hc3_nc hd rfl
      have hdec0 : decide (2 ^ 130 ≤ c3v + c2hi) = false := decide_eq_false (by omega)
      have hdec1 : decide (2 ^ 130 ≤ c3v + c2hi + 2 ^ 66 * 2 ^ 64) = true :=
        decide_eq_true (by rw [h130]; omega)
      rw [hdec0, hdec1]
      refine ⟨?_, rfl⟩
      rw [h130, Nat.add_mod_right]
  · have hbeq : (D3 == 2 ^ 64 - 1) = false := beq_false_of_ne hd
    rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : D3 + k2v.toNat < 2 ^ 64 := by have := Bool.toNat_le k2v; omega
    rw [Nat.mod_eq_of_lt hlt, ← Nat.add_assoc]
    exact ⟨rfl, rfl⟩

private theorem toom4CascadeFwdC_p5_step
    (D5 : Nat) (hD5 : D5 < 2 ^ 63) (c5v c4hi : Nat) (k4v : Bool)
    (hc5_nc : D5 = 2 ^ 63 - 1 → k4v = true → c5v + c4hi < 2 ^ 128)
    (hV5_lt : c5v + c4hi + 2 ^ 65 * (D5 + k4v.toNat) < 2 ^ 129) :
    let a5 := c4hi + 2 ^ 65 * ((D5 + k4v.toNat) % 2 ^ 63)
    let v5 := c5v + c4hi + 2 ^ 65 * (D5 + k4v.toNat)
    (c5v + a5) % 2 ^ 128 = v5 % 2 ^ 128 ∧
    (if (D5 == 2 ^ 63 - 1) then decide (2 ^ 128 ≤ c5v + a5) ^^ k4v else decide (2 ^ 128 ≤ c5v + a5)) =
      decide (2 ^ 128 ≤ v5) := by
  dsimp only
  by_cases hd : D5 = 2 ^ 63 - 1
  · rw [hd]; simp only [beq_self_eq_true, ↓reduceIte]
    cases k4v with
    | false =>
      simp only [Bool.toNat_false, Nat.add_zero, Bool.xor_false,
        Nat.mod_eq_of_lt (by omega : 2 ^ 63 - 1 < 2 ^ 63)]
      rw [← Nat.add_assoc]; exact ⟨rfl, rfl⟩
    | true =>
      have h63 : 2 ^ 63 - 1 + 1 = 2 ^ 63 := Nat.sub_add_cancel Nat.one_le_two_pow
      have h128 : (2 : Nat) ^ 65 * 2 ^ 63 = 2 ^ 128 := (Nat.pow_add 2 65 63).symm
      simp only [Bool.toNat_true, h63, Nat.mod_self, Nat.mul_zero, Nat.add_zero]
      have hnc := hc5_nc hd rfl
      have hdec0 : decide (2 ^ 128 ≤ c5v + c4hi) = false := decide_eq_false (by omega)
      have hdec1 : decide (2 ^ 128 ≤ c5v + c4hi + 2 ^ 65 * 2 ^ 63) = true :=
        decide_eq_true (by rw [h128]; omega)
      rw [hdec0, hdec1]
      refine ⟨?_, rfl⟩
      rw [h128, Nat.add_mod_right]
  · have hbeq : (D5 == 2 ^ 63 - 1) = false := beq_false_of_ne hd
    rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : D5 + k4v.toNat < 2 ^ 63 := by have := Bool.toNat_le k4v; omega
    rw [Nat.mod_eq_of_lt hlt, ← Nat.add_assoc]
    exact ⟨rfl, rfl⟩

private theorem bool_ite_xor_cancel (c a b k : Bool)
    (h : (if c then a ^^ b else a) = k) :
    (if c then k ^^ b else k) = a := by
  cases c <;> cases a <;> cases b <;> simp_all

private theorem toom4CascadeRevC_p3_step
    (D3 : Nat) (hD3 : D3 < 2 ^ 64) (c3v c2hi : Nat) (k2v : Bool)
    (hc3_nc : D3 = 2 ^ 64 - 1 → k2v = true → c3v + c2hi < 2 ^ 130)
    (hV3_lt : c3v + c2hi + 2 ^ 66 * (D3 + k2v.toNat) < 2 ^ 131) :
    let a3 := c2hi + 2 ^ 66 * ((D3 + k2v.toNat) % 2 ^ 64)
    let v3 := c3v + c2hi + 2 ^ 66 * (D3 + k2v.toNat)
    (if (D3 == 2 ^ 64 - 1) then decide (2 ^ 130 ≤ v3) ^^ k2v else decide (2 ^ 130 ≤ v3)) =
      decide (2 ^ 130 ≤ c3v + a3) :=
  bool_ite_xor_cancel _ _ _ _ (toom4CascadeFwdC_p3_step D3 hD3 c3v c2hi k2v hc3_nc hV3_lt).2

private theorem toom4CascadeRevC_p5_step
    (D5 : Nat) (hD5 : D5 < 2 ^ 63) (c5v c4hi : Nat) (k4v : Bool)
    (hc5_nc : D5 = 2 ^ 63 - 1 → k4v = true → c5v + c4hi < 2 ^ 128)
    (hV5_lt : c5v + c4hi + 2 ^ 65 * (D5 + k4v.toNat) < 2 ^ 129) :
    let a5 := c4hi + 2 ^ 65 * ((D5 + k4v.toNat) % 2 ^ 63)
    let v5 := c5v + c4hi + 2 ^ 65 * (D5 + k4v.toNat)
    (if (D5 == 2 ^ 63 - 1) then decide (2 ^ 128 ≤ v5) ^^ k4v else decide (2 ^ 128 ≤ v5)) =
      decide (2 ^ 128 ≤ c5v + a5) :=
  bool_ite_xor_cancel _ _ _ _ (toom4CascadeFwdC_p5_step D5 hD5 c5v c4hi k4v hc5_nc hV5_lt).2

attribute [local irreducible]
  alloc alloc1 alloc2 release release1
  addGidney subGidneyCout0T addKBC addKBCRevCout0T
  addKBCMapped addKBCMappedRevCout0T rsubKBCMapped rsubKBCMappedRev
  ECDSAAdd.run in
theorem toom4CascadeFwdC_spec (V : Nat) (y3_0 : Wire) (I : InterpRegs) (pool : Pool)
    (hnd : ([y3_0] ++ W4_Toom4_Sem7a.interpRegsWires I ++ pool).Nodup)
    (hI : InterpRegsLenR34 I) (hpoolLen : 86 ≤ pool.length)
    (hV : V < 2 ^ 256)
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hIv : InterpValuesR34 y0r y1 y2 y3 I s0.basis)
    (hpool0 : AllZero pool s0.basis) :
    let res := toom4CascadeFwdC V y3_0 I pool
    let C := res.2.1
    let p39 := res.2.2
    let out := run res.1 m s0
    C.c6 = C.c6_0 :: C.c6_1 :: I.r6Hi ∧
    pool.length - 12 ≤ p39.length ∧
    List.Perm (cascadeExtraWiresC C ++ p39) pool ∧
    out.phase = s0.phase ∧
    CascadeValuesC V y0r y1 y2 y3 I C out.basis ∧
    AllZero p39 out.basis ∧
    (∃ av : CascadeAvC,
      CascadeAvRelC C p39.length av ∧
      CascadeLayoutsC C av ∧
      CascadeKeptBitsC V y0r y1 y2 y3 C out.basis) ∧
    ∀ q, q ∉ W4_Toom4_Sem7a.interpRegsWires I ++ pool → out.basis q = s0.basis q := by
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  obtain ⟨hVd, hD2, hD3, hD4, hD5⟩ := casV_decomp V hV
  have hAr := cascadeC_arith V y0r y1 y2 y3 hV hy0r hy1 hy2 hy3
  dsimp only at hAr
  have hIw : ∀ w, (W4_Toom4_Sem7a.interpRegsWires I).count w =
      I.r0Hi.count w + I.c1Hi.count w + I.c2.count w + I.c3.count w +
      I.c4.count w + I.c5Hi.count w + I.r6Hi.count w := fun w => by
    simp only [W4_Toom4_Sem7a.interpRegsWires, List.count_append]
  have hs1a_l : (slice I.r0Hi 62 125).length = 63 := slice_length_of_le I.r0Hi 62 125 (by omega)
  have hs1b_l : (slice I.c1Hi 0 63).length = 63 := slice_length_of_le I.c1Hi 0 63 (by omega)
  have hs2_l : (slice I.c1Hi 63 128).length = 65 := slice_length_of_le I.c1Hi 63 128 (by omega)
  have hs3_l : (slice I.c2 64 130).length = 66 := slice_length_of_le I.c2 64 130 (by omega)
  have hs4_l : (slice I.c3 64 130).length = 66 := slice_length_of_le I.c3 64 130 (by omega)
  have hs5_l : (slice I.c4 65 130).length = 65 := slice_length_of_le I.c4 65 130 (by omega)
  have hs6_l : (slice I.c5Hi 63 128).length = 65 := slice_length_of_le I.c5Hi 63 128 (by omega)
  unfold toom4CascadeFwdC
  dsimp (config := { etaStruct := .none }) only
  -- Peel pool steps
  have ha1 := alloc1_perm pool (by omega)
  rcases h1a : alloc1 pool with ⟨k1, p0⟩; rw [h1a] at ha1; dsimp only at ha1 ⊢; clear h1a
  have ha62 := alloc_perm 62 p0 (by omega)
  rcases h1b : alloc 62 p0 with ⟨cs62, p0a⟩; rw [h1b] at ha62; dsimp only at ha62 ⊢; clear h1b
  have hr62 := release_perm cs62 p0a
  set pool1 := release cs62 p0a
  have hC1 : ∀ w, [k1].count w + pool1.count w = pool.count w := fun w => by
    have _o1 := ha1.2.count_eq w; have _o2 := ha62.2.2.count_eq w; have _o3 := hr62.2.count_eq w
    ; simp only [List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega
  have hp1_l : pool1.length = pool.length - 1 := by omega
  have ha_k2 := alloc1_perm pool1 (by omega)
  rcases hk2e : alloc1 pool1 with ⟨k2, pool1a⟩; rw [hk2e] at ha_k2; dsimp only at ha_k2 ⊢; clear hk2e
  have hC1a : ∀ w, [k1].count w + [k2].count w + pool1a.count w = pool.count w := fun w => by
    have _o1 := hC1 w; have _o2 := ha_k2.2.count_eq w; simp only [count_cons_eq, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hp1a_l : pool1a.length = pool.length - 2 := by omega
  set A2 := wireBits (slice I.c1Hi 63 128) ++ constBits 65 (casD2 V)
  have hA2_l : A2.length = 130 := by simp [A2, wireBits_length, constBits_length, hs2_l]
  have hkc2_le := addKBCMapped_kept_le_one A2 I.c2 (some k1) (some k2) pool1a (by omega) (by omega) (by omega)
  rcases h2e : addKBCMapped A2 I.c2 (some k1) (some k2) pool1a with ⟨p2, kc2, pool2⟩
  rw [h2e] at hkc2_le; dsimp only at hkc2_le ⊢
  -- Step 1: p1
  have hnd1 : (slice I.r0Hi 62 125 ++ slice I.c1Hi 0 63 ++ cs62 ++ optL none ++ optL (some k1)).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have _o1 := hIw w; have _o2 := ha1.2.count_eq w; have _o3 := ha62.2.2.count_eq w
      have _o4 := count_slice_le I.r0Hi 62 125 w; have _o5 := count_slice_le I.c1Hi 0 63 w
      ; simp only [optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 _o3 _o4 _o5 ⊢; clear * - _o1 _o2 _o3 _o4 _o5; omega)
  have hcs62_0 : AllZero cs62 s0.basis := fun w hw => hpool0 w (ha1.2.subset (List.mem_cons_of_mem _ (ha62.2.2.subset (List.mem_append_left _ hw))))
  have hk1_0 : s0.basis k1 = false := hpool0 k1 (ha1.2.subset List.mem_cons_self)
  -- Run split of 7 stages: p1, p2, p3, p4, p5, [CX y3_0 c6_0], p6
  -- First peel remaining pool allocations using `addKBCMapped_spec` on dummy/actual states!
  -- Actually let's run sequentially state-by-state: split `run` incrementally!
  simp only [List.append_assoc]
  rw [run_append]
  set m1 := m.take (measurementCount (addGidney (slice I.r0Hi 62 125) (slice I.c1Hi 0 63) cs62 none (some k1)))
  set m234567 := m.drop (measurementCount (addGidney (slice I.r0Hi 62 125) (slice I.c1Hi 0 63) cs62 none (some k1)))
  have h1 := addGidney_spec (slice I.r0Hi 62 125) (slice I.c1Hi 0 63) cs62 none (some k1)
    hnd1 (by omega) (by omega) (by rw [hs1b_l, ha62.1]) s0 m1 hcs62_0
  set s1 := run (addGidney (slice I.r0Hi 62 125) (slice I.c1Hi 0 63) cs62 none (some k1)) m1 s0
  have hs1_c1 : regValue I.c1Hi s1.basis = casC1New y0r y1 := by
    rw [show I.c1Hi = slice I.c1Hi 0 63 ++ slice I.c1Hi 63 128 by
      rw [← slice_split I.c1Hi 0 63 128 (by omega) (by omega), slice_eq_drop I.c1Hi 0 128 (by omega), List.drop_zero],
      regValue_append_eq, hs1b_l, h1.2.1, hs1b_l, optVal_none, Nat.add_zero,
      regValue_slice_eq, regValue_slice_eq, hIv.1, hIv.2.1,
      regValue_congr (slice I.c1Hi 63 128) s1.basis s0.basis (fun q hq => h1.2.2.2 q (by
        have hcnt := List.nodup_iff_count.mp hnd q
        have hsp := count_slice_split I.c1Hi 0 63 128 (by omega) (by omega) q
        have hle := count_slice_le I.c1Hi 0 128 q
        have := hIw q; have := ha1.2.count_eq q; have hq1 := List.count_pos_iff.mpr hq
        intro hm; simp only [List.mem_append, optL_some, W4_Toom4_Square.optL_some, List.mem_singleton] at hm
        simp only [List.count_append, count_cons_eq] at hcnt
        rcases hm with hm | rfl
        · have := List.count_pos_iff.mpr hm; omega
        · have := ha1.2.count_eq q; simp only [count_cons_eq, beq_self_eq_true, ↓reduceIte] at this; omega)),
      regValue_slice_eq, hIv.2.1]
    simp only [Nat.pow_zero, Nat.div_one, Nat.sub_zero, casC1New, casS1]
    have hdiv_lt : (iv_c1 y0r y1 / 2) / 2 ^ 63 < 2 ^ 65 := by
      have hmul : (2 * y0r + 1) * y1 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' (by omega) hy1
      have : iv_c1 y0r y1 / 2 < 2 ^ 128 := by unfold iv_c1 c1Of iv_y0; omega
      omega
    have hr0_lt : ((y0r * y0r + y0r) / 2) / 2 ^ 62 < 2 ^ 63 := by
      have h1 : y0r * y0r + y0r ≤ y0r * 2 ^ 63 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left y0r hy0r
      have h2 : y0r * 2 ^ 63 < 2 ^ 63 * 2 ^ 63 := Nat.mul_lt_mul_of_pos_right hy0r (by positivity)
      omega
    rw [Nat.mod_eq_of_lt hdiv_lt, Nat.mod_eq_of_lt hr0_lt]
  have hs1_k1 : s1.basis k1 = casK1 y0r y1 := by
    rw [h1.2.2.1 k1 rfl, hk1_0, Bool.false_xor, hs1b_l, optVal_none, Nat.add_zero,
      regValue_slice_eq, regValue_slice_eq, hIv.1, hIv.2.1]
    have hr0_lt : ((y0r * y0r + y0r) / 2) / 2 ^ 62 < 2 ^ 63 := by
      have h1 : y0r * y0r + y0r ≤ y0r * 2 ^ 63 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left y0r hy0r
      have h2 : y0r * 2 ^ 63 < 2 ^ 63 * 2 ^ 63 := Nat.mul_lt_mul_of_pos_right hy0r (by positivity)
      omega
    simp only [Nat.pow_zero, Nat.div_one, Nat.sub_zero, Nat.mod_eq_of_lt hr0_lt, casK1, casS1]
  have hs1_fr : ∀ q, q ∉ slice I.c1Hi 0 63 ++ [k1] → s1.basis q = s0.basis q := fun q hq =>
    h1.2.2.2 q (by simpa [optL_some, W4_Toom4_Square.optL_some] using hq)
  -- Step 2: p2
  rw [run_append]
  set m2 := m234567.take (measurementCount p2)
  set m34567 := m234567.drop (measurementCount p2)
  have hnd2 : (I.c2 ++ optL (some k1) ++ optL (some k2) ++ pool1a).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have _o1 := hIw w; have _o2 := hC1a w; simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega)
  have hA2_disj : ∀ w ∈ mbitWires A2, w ∉ I.c2 ++ optL (some k1) ++ optL (some k2) ++ pool1a := fun w hw hm => by
    rw [show mbitWires A2 = slice I.c1Hi 63 128 by simp [A2, mbitWires_append, mbitWires_wireBits, mbitWires_constBits]] at hw
    have hcnt := List.nodup_iff_count.mp hnd w
    have := hIw w; have := hC1a w; have := count_slice_le I.c1Hi 63 128 w
    have hw1 := List.count_pos_iff.mpr hw; have hw2 := List.count_pos_iff.mpr hm
    simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil] at *; omega
  have hp1a_0 : AllZero pool1a s1.basis := fun w hw => by
    rw [hs1_fr w (by
      have hcnt := List.nodup_iff_count.mp hnd w; have := hIw w; have := hC1a w
      have := count_slice_le I.c1Hi 0 63 w; have hw1 := List.count_pos_iff.mpr hw
      intro hm; simp only [List.mem_append, List.mem_singleton] at hm
      simp only [List.count_append, count_cons_eq, List.count_nil] at *
      rcases hm with hm | rfl
      · have := List.count_pos_iff.mpr hm; omega
      · simp only [beq_self_eq_true, ↓reduceIte] at *; omega)]
    exact hpool0 w (List.count_pos_iff.mp (by have := hC1a w; have := List.count_pos_iff.mpr hw; omega))
  have h2 := addKBCMapped_spec A2 I.c2 (some k1) (some k2) pool1a hnd2 hA2_disj (by omega) (by omega)
    (le_kbcCap_of_le_two_mul (by omega)) s1 m2 hp1a_0
  rw [h2e] at h2; dsimp only at h2
  set s2 := run p2 m2 s1
  have hC2 : ∀ w, [k1].count w + [k2].count w + (keptWires kc2).count w + pool2.count w = pool.count w := fun w => by
    have _o1 := hC1a w; have _o2 := h2.2.2.2.2.2.1.count_eq w; simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hp2_l : kc2.length + pool2.length = pool1a.length := by
    have := h2.2.2.2.2.2.1.length_eq; simp only [List.length_append, keptWires, List.length_map] at this; exact this
  have hA2_s1 : regValueM A2 s1.basis = casA2 V y0r y1 := by
    simp only [A2, regValueM_append, wireBits_length, hs2_l, regValueM_wireBits, regValueM_constBits,
      Nat.mod_eq_of_lt hD2]
    rw [regValue_slice_eq, hs1_c1]
    have hlt : (iv_c1 y0r y1 / 2) / 2 ^ 63 < 2 ^ 65 := by
      have hmul : (2 * y0r + 1) * y1 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' (by omega) hy1
      have : iv_c1 y0r y1 / 2 < 2 ^ 128 := by unfold iv_c1 c1Of iv_y0; omega
      omega
    have hdiv : casC1New y0r y1 / 2 ^ 63 = (iv_c1 y0r y1 / 2) / 2 ^ 63 := by unfold casC1New; omega
    rw [hdiv, show 128 - 63 = 65 by decide, Nat.mod_eq_of_lt hlt]; unfold casA2; rfl
  have hC2_s1 : regValue I.c2 s1.basis = iv_c2 y0r y1 y2 :=
    (regValue_congr I.c2 s1.basis s0.basis (fun q hq => hs1_fr q (by
      have hcnt := List.nodup_iff_count.mp hnd q; have := hIw q; have := hC1a q
      have := count_slice_le I.c1Hi 0 63 q; have hq1 := List.count_pos_iff.mpr hq
      intro hm; simp only [List.mem_append, List.mem_singleton] at hm
      simp only [List.count_append, count_cons_eq, List.count_nil] at *
      rcases hm with hm | rfl
      · have := List.count_pos_iff.mpr hm; omega
      · simp only [beq_self_eq_true, ↓reduceIte] at *; omega))).trans hIv.2.2.1
  have hk2_s1 : s1.basis k2 = false := by
    rw [hs1_fr k2 (by
      have hcnt := List.nodup_iff_count.mp hnd k2; have := hIw k2; have := hC1a k2
      have := count_slice_le I.c1Hi 0 63 k2
      intro hm; simp only [List.mem_append, List.mem_singleton] at hm
      simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at *
      rcases hm with hm | rfl
      · have := List.count_pos_iff.mpr hm; omega
      · simp only [beq_self_eq_true, ↓reduceIte] at *; omega)]
    exact hpool0 k2 (List.count_pos_iff.mp (by have := hC1a k2; simp [count_cons_eq] at this; omega))
  have hs2_c2 : regValue I.c2 s2.basis = casC2New V y0r y1 y2 := by
    rw [h2.2.1, hc2_l, hC2_s1, hA2_s1, optBit_some, hs1_k1]; unfold casC2New casV2; rfl
  have hs2_k2 : s2.basis k2 = casK2 V y0r y1 y2 := by
    rw [h2.2.2.1 k2 rfl, hk2_s1, Bool.false_xor, hc2_l, hC2_s1, hA2_s1, optBit_some, hs1_k1]; unfold casK2 casV2; rfl
  have hs2_kc2 : AddKbcKept (casA2 V y0r y1) (iv_c2 y0r y1 y2) (casK1 y0r y1) kc2 s2.basis := by
    simpa [hA2_s1, hC2_s1, optBit_some, hs1_k1] using h2.2.2.2.1
  have hs2_fr : ∀ q, q ∉ I.c2 ++ [k2] ++ keptWires kc2 → s2.basis q = s1.basis q := fun q hq =>
    h2.2.2.2.2.2.2 q (by simpa [optL_some, W4_Toom4_Square.optL_some] using hq)
  -- Step 3: p3
  have ha_k3 := alloc1_perm pool2 (by omega)
  rcases hk3e : alloc1 pool2 with ⟨k3, pool2a⟩; rw [hk3e] at ha_k3; dsimp only at ha_k3 ⊢; clear hk3e
  have hC2a : ∀ w, [k1].count w + [k2].count w + [k3].count w + (keptWires kc2).count w + pool2a.count w = pool.count w := fun w => by
    have _o1 := hC2 w; have _o2 := ha_k3.2.count_eq w; simp only [count_cons_eq, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hp2a_l : pool2a.length = pool2.length - 1 := ha_k3.1
  set A3 := wireBits (slice I.c2 64 130) ++ affineBits 64 (casD3 V) k2
  have hA3_l : A3.length = 130 := by simp [A3, wireBits_length, affineBits_length, hs3_l]
  have hkc3_le := addKBCMapped_kept_le_one A3 I.c3 none (some k3) pool2a (by omega) (by omega) (by omega)
  rcases h3e : addKBCMapped A3 I.c3 none (some k3) pool2a with ⟨p3a, kc3, pool3⟩
  rw [h3e] at hkc3_le; dsimp only at hkc3_le ⊢
  try simp only [List.append_assoc]
  rw [run_append]
  set m3a := m34567.take (measurementCount p3a)
  set m3b4567 := m34567.drop (measurementCount p3a)
  have hnd3 : (I.c3 ++ optL none ++ optL (some k3) ++ pool2a).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have _o1 := hIw w; have _o2 := hC2a w; simp only [optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega)
  have hA3_disj : ∀ w ∈ mbitWires A3, w ∉ I.c3 ++ optL none ++ optL (some k3) ++ pool2a := fun w hw hm => by
    rw [mbitWires_append, mbitWires_wireBits, List.mem_append] at hw
    have hcnt := List.nodup_iff_count.mp hnd w
    have hIw' := hIw w; have h2a := hC2a w; have hcs := count_slice_le I.c2 64 130 w
    have hw2 := List.count_pos_iff.mpr hm
    simp only [optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil] at *
    rcases hw with hw | hw
    · have := List.count_pos_iff.mpr hw; omega
    · have heq := mbitWires_affineBits_sub 64 (casD3 V) k2 w hw; subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at hcnt h2a hw2; omega
  have hp2a_0 : AllZero pool2a s2.basis := fun w hw => by
    have hnot2 : w ∉ I.c2 ++ [k2] ++ keptWires kc2 := by
      have hcnt := List.nodup_iff_count.mp hnd w; have hIw' := hIw w; have h2a := hC2a w; have hwp := List.count_pos_iff.mpr hw
      intro hm; have hmp := List.count_pos_iff.mpr hm
      simp only [List.count_append, count_cons_eq, List.count_nil] at hcnt h2a hmp; omega
    rw [hs2_fr w hnot2, hs1_fr w (by
      have hcnt := List.nodup_iff_count.mp hnd w; have hIw' := hIw w; have h2a := hC2a w
      have hcs := count_slice_le I.c1Hi 0 63 w; have hwp := List.count_pos_iff.mpr hw
      intro hm; have hmp := List.count_pos_iff.mpr hm
      simp only [List.count_append, count_cons_eq, List.count_nil] at hcnt h2a hmp; omega)]
    exact hpool0 w (List.count_pos_iff.mp (by have := hC2a w; have := List.count_pos_iff.mpr hw; omega))
  have h3 := addKBCMapped_spec A3 I.c3 none (some k3) pool2a hnd3 hA3_disj (by omega) (by omega)
    (le_kbcCap_of_le_two_mul (by omega)) s2 m3a hp2a_0
  rw [h3e] at h3; dsimp only at h3
  set s3a := run p3a m3a s2
  have hC3 : ∀ w, [k1].count w + [k2].count w + [k3].count w + (keptWires kc2).count w +
      (keptWires kc3).count w + pool3.count w = pool.count w := fun w => by
    have _o1 := hC2a w; have _o2 := h3.2.2.2.2.2.1.count_eq w; simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hp3_l : kc3.length + pool3.length = pool2a.length := by
    have := h3.2.2.2.2.2.1.length_eq; simp only [List.length_append, keptWires, List.length_map] at this; exact this
  have hA3_s2 : regValueM A3 s2.basis = casA3 V y0r y1 y2 := by
    simp only [A3, regValueM_append, wireBits_length, hs3_l, regValueM_wireBits, regValueM_affineBits, hs2_k2]
    rw [regValue_slice_eq, hs2_c2, show 130 - 64 = 66 by decide, Nat.mod_eq_of_lt (by unfold casC2New; omega)]; unfold casA3; rfl
  have hC3_s2 : regValue I.c3 s2.basis = iv_c3 y0r y1 y2 y3 :=
    (regValue_congr I.c3 s2.basis s0.basis (fun q hq => by
      have hcnt := List.nodup_iff_count.mp hnd q; have hIw' := hIw q; have h2a := hC2a q
      have hcs := count_slice_le I.c1Hi 0 63 q; have hqp := List.count_pos_iff.mpr hq
      rw [hs2_fr q (fun hm => by have hmp := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at hcnt h2a hmp; omega),
          hs1_fr q (fun hm => by have hmp := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at hcnt h2a hmp; omega)])).trans hIv.2.2.2.1
  have hk3_s2 : s2.basis k3 = false := by
    have hcnt := List.nodup_iff_count.mp hnd k3; have hIw' := hIw k3; have h2a := hC2a k3; have hcs := count_slice_le I.c1Hi 0 63 k3
    rw [hs2_fr k3 (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at *; omega),
        hs1_fr k3 (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at *; omega)]
    exact hpool0 k3 (List.count_pos_iff.mp (by simp only [List.count_cons_self, List.count_nil] at h2a; omega))
  rw [run_append]
  set m3b := m3b4567.take (measurementCount (if casD3 V == 2 ^ 64 - 1 then [.CX k2 k3] else []))
  set m4567 := m3b4567.drop (measurementCount (if casD3 V == 2 ^ 64 - 1 then [.CX k2 k3] else []))
  have h3b := run_opt_CX (casD3 V == 2 ^ 64 - 1) k2 k3 s3a m3b
  set s3 := run (if casD3 V == 2 ^ 64 - 1 then [.CX k2 k3] else []) m3b s3a
  have h3st := toom4CascadeFwdC_p3_step (casD3 V) hD3 (iv_c3 y0r y1 y2 y3) (casC2New V y0r y1 y2 / 2 ^ 64)
    (casK2 V y0r y1 y2) hAr.2.2.2.1 hAr.2.2.1
  have hk2_s3a : s3a.basis k2 = casK2 V y0r y1 y2 := by
    rw [h3.2.2.2.2.2.2 k2 (by
      have hcnt := List.nodup_iff_count.mp hnd k2; have := hIw k2; have := hC3 k2
      intro hm; have := List.count_pos_iff.mpr hm
      simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at *; omega), hs2_k2]
  have hk3_not_c3 : k3 ∉ I.c3 := by
    have hcnt := List.nodup_iff_count.mp hnd k3; have := hIw k3; have := hC3 k3
    intro hm; have := List.count_pos_iff.mpr hm
    simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at *; omega
  have hs3_c3 : regValue I.c3 s3.basis = casC3New V y0r y1 y2 y3 := by
    rw [regValue_congr I.c3 s3.basis s3a.basis (fun q hq => h3b.2.2 q (fun h => hk3_not_c3 (h ▸ hq))),
        h3.2.1, hc3_l, hC3_s2, hA3_s2, optBit_none, Bool.toNat_false, Nat.add_zero]
    exact h3st.1
  have hs3_k3 : s3.basis k3 = casK3 V y0r y1 y2 y3 := by
    rw [h3b.2.1, h3.2.2.1 k3 rfl, hk3_s2, Bool.false_xor, hc3_l, hC3_s2, hA3_s2, optBit_none,
        Bool.toNat_false, Nat.add_zero, hk2_s3a]
    exact h3st.2
  have hs3_kc3 : AddKbcKept (casA3 V y0r y1 y2) (iv_c3 y0r y1 y2 y3) false kc3 s3.basis := by
    have htmp : AddKbcKept (casA3 V y0r y1 y2) (iv_c3 y0r y1 y2 y3) false kc3 s3a.basis := by
      simpa [hA3_s2, hC3_s2, optBit_none] using h3.2.2.2.1
    exact htmp.congr (fun q hq => h3b.2.2 q (fun h => by
      rw [h] at hq; have hcnt := List.nodup_iff_count.mp hnd k3; have := hIw k3; have := hC3 k3
      have := List.count_pos_iff.mpr hq
      simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at *; omega))
  have hs3_fr : ∀ q, q ∉ I.c3 ++ [k3] ++ keptWires kc3 → s3.basis q = s2.basis q := fun q hq => by
    have hqk3 : q ≠ k3 := fun h => hq (by simp [h])
    rw [h3b.2.2 q hqk3, h3.2.2.2.2.2.2 q (by simpa [optL_some, W4_Toom4_Square.optL_some] using hq)]
  -- Step 4: p4 (`rsubKBCMapped A4 I.c4 pool3`)
  set A4 := wireBits (slice I.c3 64 130) ++ affineBits 65 (casD4 V) k3
  have hA4_l : A4.length = 131 := by simp [A4, wireBits_length, affineBits_length, hs4_l]
  have hkc4_le := rsubKBCMapped_kept_le_one A4 I.c4 pool3 (by omega) (by omega) (by omega)
  rcases h4e : rsubKBCMapped A4 I.c4 pool3 with ⟨p4, kc4, pool4⟩
  rw [h4e] at hkc4_le; dsimp only at hkc4_le ⊢
  try simp only [List.append_assoc]
  rw [run_append]
  set m4 := m4567.take (measurementCount p4)
  set m567 := m4567.drop (measurementCount p4)
  have hnd4 : (I.c4 ++ pool3).Nodup :=
    nodup_of_count_le_local hnd (fun w => by have _o1 := hIw w; have _o2 := hC3 w; simp only [List.count_append]; clear * - _o1 _o2; omega)
  have hA4_disj : ∀ w ∈ mbitWires A4, w ∉ I.c4 ++ pool3 := fun w hw hm => by
    rw [mbitWires_append, mbitWires_wireBits, List.mem_append] at hw
    have hcnt := List.nodup_iff_count.mp hnd w
    have := hIw w; have := hC3 w; have := count_slice_le I.c3 64 130 w
    have hw2 := List.count_pos_iff.mpr hm
    simp only [List.count_append, count_cons_eq, List.count_nil] at *
    rcases hw with hw | hw
    · have := List.count_pos_iff.mpr hw; omega
    · have heq := mbitWires_affineBits_sub 65 (casD4 V) k3 w hw; subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at *; omega
  have hp3_0 : AllZero pool3 s3.basis := fun w hw => by
    have hcnt := List.nodup_iff_count.mp hnd w; have := hIw w; have := hC3 w
    have := count_slice_le I.c1Hi 0 63 w; have := List.count_pos_iff.mpr hw
    rw [hs3_fr w (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega),
        hs2_fr w (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega),
        hs1_fr w (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega)]
    exact hpool0 w (List.count_pos_iff.mp (by omega))
  have h4 := rsubKBCMapped_spec A4 I.c4 pool3 hnd4 hA4_disj (by omega) (by omega) (by omega)
    (le_kbcCap_of_le_two_mul (by omega)) s3 m4 hp3_0
  rw [h4e] at h4; dsimp only at h4
  set s4 := run p4 m4 s3
  have hC4 : ∀ w, [k1].count w + [k2].count w + [k3].count w + (keptWires kc2).count w +
      (keptWires kc3).count w + (keptWires kc4).count w + pool4.count w = pool.count w := fun w => by
    have _o1 := hC3 w; have _o2 := h4.2.2.2.2.2.1.count_eq w; simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hp4_l : kc4.length + pool4.length = pool3.length := by
    have := h4.2.2.2.2.2.1.length_eq; simp only [List.length_append, keptWires, List.length_map] at this; exact this
  have hA4_s3 : regValueM A4 s3.basis = casA4 V y0r y1 y2 y3 := by
    simp only [A4, regValueM_append, wireBits_length, hs4_l, regValueM_wireBits, regValueM_affineBits, hs3_k3]
    rw [regValue_slice_eq, hs3_c3, show 130 - 64 = 66 by decide, Nat.mod_eq_of_lt (by unfold casC3New; omega),
        Nat.mod_eq_of_lt (by have := Bool.toNat_le (casK3 V y0r y1 y2 y3); omega)]; unfold casA4; rfl
  have hC4_s3 : regValue I.c4 s3.basis = (2 ^ 131 - iv_c4 y1 y2 y3) % 2 ^ 131 :=
    (regValue_congr I.c4 s3.basis s0.basis (fun q hq => by
      have hcnt := List.nodup_iff_count.mp hnd q; have := hIw q; have := hC3 q
      have := count_slice_le I.c1Hi 0 63 q; have := List.count_pos_iff.mpr hq
      rw [hs3_fr q (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega),
          hs2_fr q (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega),
          hs1_fr q (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega)])).trans hIv.2.2.2.2.1
  have hs4_c4 : regValue I.c4 s4.basis = casV4 V y0r y1 y2 y3 := by
    rw [h4.2.1, hc4_l, hA4_s3, hC4_s3]
    have hc4_lt : iv_c4 y1 y2 y3 < 2 ^ 131 := by
      unfold iv_c4 c4Of
      have h1 : y2 * y2 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hy2 hy2
      have h2 : y1 * y3 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hy1 hy3
      omega
    have hv4_lt := hAr.2.2.2.2.1
    by_cases h0 : iv_c4 y1 y2 y3 = 0
    · unfold casV4 at hv4_lt ⊢; rw [h0] at hv4_lt ⊢; rw [Nat.zero_add] at hv4_lt ⊢
      simp only [Nat.sub_zero, Nat.mod_self]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hv4_lt]
    · rw [Nat.mod_eq_of_lt (show 2 ^ 131 - iv_c4 y1 y2 y3 < 2 ^ 131 by omega)]
      have hsub : casA4 V y0r y1 y2 y3 + 2 ^ 131 - (2 ^ 131 - iv_c4 y1 y2 y3) = casV4 V y0r y1 y2 y3 := by
        unfold casV4; omega
      rw [hsub, Nat.mod_eq_of_lt hv4_lt]
  have hs4_kc4 : RsubKbcKept (casA4 V y0r y1 y2 y3) ((2 ^ 131 - iv_c4 y1 y2 y3) % 2 ^ 131) kc4 s4.basis := by
    simpa [hc4_l, hA4_s3, hC4_s3] using h4.2.2.1
  have hs4_fr : ∀ q, q ∉ I.c4 ++ keptWires kc4 → s4.basis q = s3.basis q := h4.2.2.2.2.2.2
  -- Step 5: p5 (`k4 = (I.c4.drop 130).headD 0`, `addKBCMapped A5 I.c5Hi none (some k5) pool4a`)
  set k4 := (I.c4.drop 130).headD 0
  have hk4_cnt : ∀ w, [k4].count w ≤ I.c4.count w := fun w =>
    count_drop_headD_le (l := I.c4) (k := 130) (by omega) w
  have hs4_k4 : s4.basis k4 = casK4 V y0r y1 y2 y3 := by
    have htb : (s4.basis k4).toNat = regValue I.c4 s4.basis / 2 ^ 130 := by
      rw [regValue_drop_take_split I.c4 130 s4.basis,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos 130),
          Nat.div_eq_of_lt (by have := regValue_lt (I.c4.take 130) s4.basis; rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this),
          Nat.zero_add]
      have hd : (I.c4.drop 130).length = 1 := by simp [hc4_l]
      rcases he : I.c4.drop 130 with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp [he] at hd ⊢
      simp only [k4, he, List.headD_cons, regValue_singleton_eq]; cases s4.basis a <;> rfl
    rw [hs4_c4] at htb
    have hlt := hAr.2.2.2.2.1
    unfold casK4
    cases hb : s4.basis k4 <;> (rw [hb] at htb; simp at htb ⊢; omega)
  have ha_k5 := alloc1_perm pool4 (by omega)
  rcases hk5e : alloc1 pool4 with ⟨k5, pool4a⟩; rw [hk5e] at ha_k5; dsimp only at ha_k5 ⊢; clear hk5e
  have hC4a : ∀ w, [k1].count w + [k2].count w + [k3].count w + [k5].count w + (keptWires kc2).count w +
      (keptWires kc3).count w + (keptWires kc4).count w + pool4a.count w = pool.count w := fun w => by
    have _o1 := hC4 w; have _o2 := ha_k5.2.count_eq w; simp only [count_cons_eq, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hp4a_l : pool4a.length = pool4.length - 1 := ha_k5.1
  set A5 := wireBits (slice I.c4 65 130) ++ affineBits 63 (casD5 V) k4
  have hA5_l : A5.length = 128 := by simp [A5, wireBits_length, affineBits_length, hs5_l]
  have hkc5_le := addKBCMapped_kept_le_one A5 I.c5Hi none (some k5) pool4a (by omega) (by omega) (by omega)
  rcases h5e : addKBCMapped A5 I.c5Hi none (some k5) pool4a with ⟨p5a, kc5, pool5⟩
  rw [h5e] at hkc5_le; dsimp only at hkc5_le ⊢
  try simp only [List.append_assoc]
  rw [run_append]
  set m5a := m567.take (measurementCount p5a)
  set m5b67 := m567.drop (measurementCount p5a)
  have hnd5 : (I.c5Hi ++ optL none ++ optL (some k5) ++ pool4a).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have _o1 := hIw w; have _o2 := hC4a w; simp only [optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega)
  have hA5_disj : ∀ w ∈ mbitWires A5, w ∉ I.c5Hi ++ optL none ++ optL (some k5) ++ pool4a := fun w hw hm => by
    rw [mbitWires_append, mbitWires_wireBits, List.mem_append] at hw
    have hcnt := List.nodup_iff_count.mp hnd w
    have := hIw w; have := hC4a w; have := count_slice_le I.c4 65 130 w; have := hk4_cnt w
    have hw2 := List.count_pos_iff.mpr hm
    simp only [optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil] at *
    rcases hw with hw | hw
    · have := List.count_pos_iff.mpr hw; omega
    · have := mbitWires_affineBits_sub 63 (casD5 V) k4 w hw; subst this
      have hk4p : 0 < I.c4.count k4 := by have h := hk4_cnt k4; simp only [count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at h; omega
      omega
  have hp4a_0 : AllZero pool4a s4.basis := fun w hw => by
    have hcnt := List.nodup_iff_count.mp hnd w; have := hIw w; have := hC4a w
    have := count_slice_le I.c1Hi 0 63 w; have := List.count_pos_iff.mpr hw
    rw [hs4_fr w (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega),
        hs3_fr w (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega),
        hs2_fr w (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega),
        hs1_fr w (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega)]
    exact hpool0 w (List.count_pos_iff.mp (by omega))
  have h5 := addKBCMapped_spec A5 I.c5Hi none (some k5) pool4a hnd5 hA5_disj (by omega) (by omega)
    (le_kbcCap_of_le_two_mul (by omega)) s4 m5a hp4a_0
  rw [h5e] at h5; dsimp only at h5
  set s5a := run p5a m5a s4
  have hC5 : ∀ w, [k1].count w + [k2].count w + [k3].count w + [k5].count w + (keptWires kc2).count w +
      (keptWires kc3).count w + (keptWires kc4).count w + (keptWires kc5).count w + pool5.count w = pool.count w := fun w => by
    have _o1 := hC4a w; have _o2 := h5.2.2.2.2.2.1.count_eq w; simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hp5_l : kc5.length + pool5.length = pool4a.length := by
    have := h5.2.2.2.2.2.1.length_eq; simp only [List.length_append, keptWires, List.length_map] at this; exact this
  have hA5_s4 : regValueM A5 s4.basis = casA5 V y0r y1 y2 y3 := by
    simp only [A5, regValueM_append, wireBits_length, hs5_l, regValueM_wireBits, regValueM_affineBits, hs4_k4]
    rw [regValue_slice_eq, hs4_c4, show 130 - 65 = 65 by decide]; unfold casA5; rfl
  have hC5_s4 : regValue I.c5Hi s4.basis = iv_c5 y2 y3 / 2 :=
    (regValue_congr I.c5Hi s4.basis s0.basis (fun q hq => by
      have hcnt := List.nodup_iff_count.mp hnd q; have := hIw q; have := hC4a q
      have := count_slice_le I.c1Hi 0 63 q; have := List.count_pos_iff.mpr hq
      rw [hs4_fr q (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega),
          hs3_fr q (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega),
          hs2_fr q (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega),
          hs1_fr q (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega)])).trans hIv.2.2.2.2.2.2.1
  have hk5_s4 : s4.basis k5 = false := by
    have hcnt := List.nodup_iff_count.mp hnd k5; have hIw' := hIw k5; have h4a := hC4a k5; have hcs := count_slice_le I.c1Hi 0 63 k5
    rw [hs4_fr k5 (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at *; omega),
        hs3_fr k5 (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at *; omega),
        hs2_fr k5 (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at *; omega),
        hs1_fr k5 (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at *; omega)]
    exact hpool0 k5 (List.count_pos_iff.mp (by simp only [List.count_cons_self, List.count_nil] at h4a; omega))
  rw [run_append]
  set m5b := m5b67.take (measurementCount (if casD5 V == 2 ^ 63 - 1 then [.CX k4 k5] else []))
  set m67 := m5b67.drop (measurementCount (if casD5 V == 2 ^ 63 - 1 then [.CX k4 k5] else []))
  have h5b := run_opt_CX (casD5 V == 2 ^ 63 - 1) k4 k5 s5a m5b
  set s5 := run (if casD5 V == 2 ^ 63 - 1 then [.CX k4 k5] else []) m5b s5a
  have h5st := toom4CascadeFwdC_p5_step (casD5 V) hD5 (iv_c5 y2 y3 / 2) ((casV4 V y0r y1 y2 y3 / 2 ^ 65) % 2 ^ 65)
    (casK4 V y0r y1 y2 y3) hAr.2.2.2.2.2.2.1 (by have h := hAr.2.2.2.2.2.1; unfold casV5 at h; exact h)
  dsimp only at h5st
  have hk4_s5a : s5a.basis k4 = casK4 V y0r y1 y2 y3 := by
    rw [h5.2.2.2.2.2.2 k4 (by
      have hcnt := List.nodup_iff_count.mp hnd k4; have := hIw k4; have := hC5 k4
      have hk4p : 0 < I.c4.count k4 := by have h := hk4_cnt k4; rw [List.count_cons_self] at h; omega
      intro hm; have := List.count_pos_iff.mpr hm
      simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil] at *; omega), hs4_k4]
  have hk5_not_c5 : k5 ∉ I.c5Hi := by
    have hcnt := List.nodup_iff_count.mp hnd k5; have := hIw k5; have := hC5 k5
    intro hm; have := List.count_pos_iff.mpr hm
    simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at *; omega
  have hs5_c5 : regValue I.c5Hi s5.basis = casC5New V y0r y1 y2 y3 := by
    rw [regValue_congr I.c5Hi s5.basis s5a.basis (fun q hq => h5b.2.2 q (fun h => hk5_not_c5 (h ▸ hq))),
        h5.2.1, hc5_l, hC5_s4, hA5_s4, optBit_none, Bool.toNat_false, Nat.add_zero]
    unfold casC5New casV5 casA5; exact h5st.1
  have hs5_k5 : s5.basis k5 = casK5 V y0r y1 y2 y3 := by
    rw [h5b.2.1, h5.2.2.1 k5 rfl, hk5_s4, Bool.false_xor, hc5_l, hC5_s4, hA5_s4, optBit_none,
        Bool.toNat_false, Nat.add_zero, hk4_s5a]
    unfold casK5 casV5 casA5; exact h5st.2
  have hs5_kc5 : AddKbcKept (casA5 V y0r y1 y2 y3) (iv_c5 y2 y3 / 2) false kc5 s5.basis := by
    have htmp : AddKbcKept (casA5 V y0r y1 y2 y3) (iv_c5 y2 y3 / 2) false kc5 s5a.basis := by
      simpa [hA5_s4, hC5_s4, optBit_none] using h5.2.2.2.1
    exact htmp.congr (fun q hq => h5b.2.2 q (fun h => by
      rw [h] at hq; have hcnt := List.nodup_iff_count.mp hnd k5; have := hIw k5; have := hC5 k5
      have := List.count_pos_iff.mpr hq
      simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at *; omega))
  have hs5_fr : ∀ q, q ∉ I.c5Hi ++ [k5] ++ keptWires kc5 → s5.basis q = s4.basis q := fun q hq => by
    have hqk5 : q ≠ k5 := fun h => hq (by simp [h])
    rw [h5b.2.2 q hqk5, h5.2.2.2.2.2.2 q (by simpa [optL_some, W4_Toom4_Square.optL_some] using hq)]
  -- Step 6: `[.CX y3_0 c6_0] ++ p6` (`addKBC (slice I.c5Hi 63 128 ++ [k5]) c6 none (some ov512) pool6`)
  have ha_c6 := alloc2_perm pool5 (by omega)
  rcases hc6e : alloc2 pool5 with ⟨c6_0, c6_1, pool5a⟩; rw [hc6e] at ha_c6; dsimp only at ha_c6 ⊢; clear hc6e
  have ha_ov := alloc1_perm pool5a (by omega)
  rcases hove : alloc1 pool5a with ⟨ov512, pool6⟩; rw [hove] at ha_ov; dsimp only at ha_ov ⊢; clear hove
  have hC5a : ∀ w, [k1].count w + [k2].count w + [k3].count w + [k5].count w + [ov512].count w +
      [c6_0].count w + [c6_1].count w + (keptWires kc2).count w + (keptWires kc3).count w +
      (keptWires kc4).count w + (keptWires kc5).count w + pool6.count w = pool.count w := fun w => by
    have _o1 := hC5 w; have _o2 := ha_c6.2.2.count_eq w; have _o3 := ha_ov.2.count_eq w
    ; simp only [List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega
  have hp6_l : pool6.length = pool5.length - 3 := by omega
  set c6 : List Wire := c6_0 :: c6_1 :: I.r6Hi
  have hc6_len : c6.length = 128 := by simp [c6, hr6_l]
  have hkc6_le := addKBC_kept_le_one (slice I.c5Hi 63 128 ++ [k5]) c6 none (some ov512) pool6
    (by omega) (by omega) (by omega)
  rcases h6e : addKBC (slice I.c5Hi 63 128 ++ [k5]) c6 none (some ov512) pool6 with ⟨p6, kc6, pool7⟩
  rw [h6e] at hkc6_le; dsimp only at hkc6_le ⊢
  rw [run_append]
  set m6a := m67.take (measurementCount [.CX y3_0 c6_0])
  set m6b := m67.drop (measurementCount [.CX y3_0 c6_0])
  have hcx6 := r34_run_CX y3_0 c6_0 s5 m6a
  set s6a := run [.CX y3_0 c6_0] m6a s5
  have hnd6 : ((slice I.c5Hi 63 128 ++ [k5]) ++ c6 ++ optL none ++ optL (some ov512) ++ pool6).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have _o1 := hIw w; have _o2 := hC5a w; have _o3 := count_slice_le I.c5Hi 63 128 w
      ; simp only [c6, optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega)
  have h5_to_0 : ∀ q, (∀ u, [q].count u ≤ ([y3_0] ++ [c6_0, c6_1, ov512] ++ I.r6Hi ++ pool6).count u) →
      s5.basis q = s0.basis q := fun q hle => by
    have hcnt := List.nodup_iff_count.mp hnd q; have := hIw q; have := hC5a q
    have := count_slice_le I.c1Hi 0 63 q; have hql := hle q
    simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at hcnt hql
    rw [hs5_fr q (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega),
        hs4_fr q (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega),
        hs3_fr q (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega),
        hs2_fr q (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega),
        hs1_fr q (fun hm => by have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega)]
  have hp6_0 : AllZero pool6 s6a.basis := fun w hw => by
    have hne : w ≠ c6_0 := by
      have hcnt := List.nodup_iff_count.mp hnd w; have := hC5a w; have := List.count_pos_iff.mpr hw
      intro he; subst he; simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at *; omega
    rw [hcx6.2.2 w hne, h5_to_0 w (fun u => by
      have : [w].count u ≤ pool6.count u := by
        by_cases h : w = u
        · subst h; have := List.count_pos_iff.mpr hw; simp [count_cons_eq]; omega
        · simp [count_cons_eq, h]
      simp only [List.count_append]; omega)]
    exact hpool0 w (List.count_pos_iff.mp (by have := hC5a w; have := List.count_pos_iff.mpr hw; omega))
  have h6 := addKBC_spec (slice I.c5Hi 63 128 ++ [k5]) c6 none (some ov512) pool6 hnd6
    (by omega) (by simp [hc6_len, hs6_l]) (le_kbcCap_of_le_two_mul (by omega)) s6a m6b hp6_0
  rw [h6e] at h6; dsimp only at h6
  set s6 := run p6 m6b s6a
  set C : CascadeStateC := ⟨k1, k2, k3, k5, ov512, kc2, kc3, kc4, kc5, kc6, c6_0, c6_1, c6⟩
  have hC6 : ∀ w, (cascadeExtraWiresC C).count w + pool7.count w = pool.count w := fun w => by
    have _o1 := hC5a w; have _o2 := h6.2.2.2.2.2.1.count_eq w
    ; simp only [C, cascadeExtraWiresC, List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hp7_l : kc6.length + pool7.length = pool6.length := by
    have := h6.2.2.2.2.2.1.length_eq; simp only [List.length_append, keptWires, List.length_map] at this; exact this
  have hA6_s6a : regValue (slice I.c5Hi 63 128 ++ [k5]) s6a.basis = casA6 V y0r y1 y2 y3 := by
    have hnot_c60 : ∀ q ∈ slice I.c5Hi 63 128 ++ [k5], q ≠ c6_0 := fun q hq he => by
      rw [he] at hq; have hcnt := List.nodup_iff_count.mp hnd c6_0; have := hIw c6_0; have := hC5a c6_0
      have := count_slice_le I.c5Hi 63 128 c6_0; have := List.count_pos_iff.mpr hq
      simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at *; omega
    rw [regValue_congr _ s6a.basis s5.basis (fun q hq => hcx6.2.2 q (hnot_c60 q hq)),
        regValue_append_eq, hs6_l, regValue_slice_eq, hs5_c5, regValue_singleton_eq, hs5_k5,
        show 128 - 63 = 65 by decide, Nat.mod_eq_of_lt (by unfold casC5New; omega)]; unfold casA6; rfl
  have hC6_s6a : regValue c6 s6a.basis = iv_c6 y3 := by
    have hc6_0_0 : s5.basis c6_0 = false := by
      rw [h5_to_0 c6_0 (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)]
      exact hpool0 c6_0 (List.count_pos_iff.mp (by have := hC5a c6_0; simp [count_cons_eq] at this; omega))
    have hc6_1_0 : s6a.basis c6_1 = false := by
      have hne : c6_1 ≠ c6_0 := by
        have hcnt := List.nodup_iff_count.mp hnd c6_1; have := hC5a c6_1
        intro he; subst he; simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at *; omega
      rw [hcx6.2.2 c6_1 hne, h5_to_0 c6_1 (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)]
      exact hpool0 c6_1 (List.count_pos_iff.mp (by have := hC5a c6_1; simp [count_cons_eq] at this; omega))
    have hy3_s5 : (s5.basis y3_0).toNat = y3 % 2 := by
      rw [h5_to_0 y3_0 (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega), hy3_0]
    have hr6_s6a : regValue I.r6Hi s6a.basis = (y3 * y3) / 4 :=
      (regValue_congr I.r6Hi s6a.basis s0.basis (fun q hq => by
        have hne : q ≠ c6_0 := by
          have hcnt := List.nodup_iff_count.mp hnd q; have := hIw q; have := hC5a q; have := List.count_pos_iff.mpr hq
          intro he; subst he; simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at *; omega
        rw [hcx6.2.2 q hne, h5_to_0 q (fun u => by
          have : [q].count u ≤ I.r6Hi.count u := by
            by_cases h : q = u
            · subst h; have := List.count_pos_iff.mpr hq; simp [count_cons_eq]; omega
            · simp [count_cons_eq, h]
          simp only [List.count_append]; omega)])).trans hIv.2.2.2.2.2.2.2
    simp only [c6, regValue_cons_eq, hcx6.2.1, hc6_0_0, Bool.false_xor, hy3_s5, hc6_1_0,
      Bool.toNat_false, Nat.zero_add, hr6_s6a]
    exact c6_val_eq y3
  have hov_s6a : s6a.basis ov512 = false := by
    have hne : ov512 ≠ c6_0 := by
      have hcnt := List.nodup_iff_count.mp hnd ov512; have := hC5a ov512
      intro he; subst he; simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at *; omega
    rw [hcx6.2.2 ov512 hne, h5_to_0 ov512 (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)]
    exact hpool0 ov512 (List.count_pos_iff.mp (by have := hC5a ov512; simp [count_cons_eq] at this; omega))
  have hs6_fr : ∀ q, q ∉ c6 ++ [ov512] ++ keptWires kc6 → s6.basis q = s5.basis q := fun q hq => by
    have hne : q ≠ c6_0 := fun h => hq (by simp [c6, h])
    rw [h6.2.2.2.2.2.2 q (by simpa [optL_some, W4_Toom4_Square.optL_some] using hq), hcx6.2.2 q hne]
  -- Assemble final state assertions via crisp zero-if frame lemmas!
  have hc6c : ∀ w, c6.count w = [c6_0].count w + [c6_1].count w + I.r6Hi.count w := fun w => by
    simp only [c6, count_cons_eq, List.count_nil]; clear * -; omega
  have hC6_flat : ∀ w, [k1].count w + [k2].count w + [k3].count w + [k5].count w + [ov512].count w +
      [c6_0].count w + [c6_1].count w + (keptWires kc2).count w + (keptWires kc3).count w +
      (keptWires kc4).count w + (keptWires kc5).count w + (keptWires kc6).count w + pool7.count w = pool.count w := fun w => by
    have h1 := hC5a w; have h2 := h6.2.2.2.2.2.1.count_eq w; simp only [List.count_append] at h2; omega
  have hfr5 : ∀ (sub : List Wire),
      (∀ w, sub.count w + (I.r6Hi.count w + [c6_0].count w + [c6_1].count w + [ov512].count w + (keptWires kc6).count w) ≤
        ([y3_0] ++ W4_Toom4_Sem7a.interpRegsWires I ++ pool).count w) →
      ∀ q ∈ sub, s6.basis q = s5.basis q := fun sub hle q hq =>
    hs6_fr q (fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd q; have hqp := List.count_pos_iff.mpr hq
      have hmp := List.count_pos_iff.mpr hm; have hle_q := hle q; have hc6q := hc6c q
      simp only [List.count_append] at hmp; omega)
  have hfr4 : ∀ (sub : List Wire),
      (∀ w, sub.count w + (I.c5Hi.count w + [k5].count w + (keptWires kc5).count w +
        I.r6Hi.count w + [c6_0].count w + [c6_1].count w + [ov512].count w + (keptWires kc6).count w) ≤
        ([y3_0] ++ W4_Toom4_Sem7a.interpRegsWires I ++ pool).count w) →
      ∀ q ∈ sub, s6.basis q = s4.basis q := fun sub hle q hq => by
    rw [hfr5 sub (fun w => by have _o1 := hle w; clear * - _o1; omega) q hq]
    exact hs5_fr q (fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd q; have hqp := List.count_pos_iff.mpr hq
      have hmp := List.count_pos_iff.mpr hm; have hle_q := hle q
      simp only [List.count_append] at hmp; clear * - hcnt hqp hmp hle_q; omega)
  have hfr3 : ∀ (sub : List Wire),
      (∀ w, sub.count w + (I.c4.count w + (keptWires kc4).count w +
        I.c5Hi.count w + [k5].count w + (keptWires kc5).count w +
        I.r6Hi.count w + [c6_0].count w + [c6_1].count w + [ov512].count w + (keptWires kc6).count w) ≤
        ([y3_0] ++ W4_Toom4_Sem7a.interpRegsWires I ++ pool).count w) →
      ∀ q ∈ sub, s6.basis q = s3.basis q := fun sub hle q hq => by
    rw [hfr4 sub (fun w => by have _o1 := hle w; clear * - _o1; omega) q hq]
    exact hs4_fr q (fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd q; have hqp := List.count_pos_iff.mpr hq
      have hmp := List.count_pos_iff.mpr hm; have hle_q := hle q
      simp only [List.count_append] at hmp; clear * - hcnt hqp hmp hle_q; omega)
  have hfr2 : ∀ (sub : List Wire),
      (∀ w, sub.count w + (I.c3.count w + [k3].count w + (keptWires kc3).count w +
        I.c4.count w + (keptWires kc4).count w +
        I.c5Hi.count w + [k5].count w + (keptWires kc5).count w +
        I.r6Hi.count w + [c6_0].count w + [c6_1].count w + [ov512].count w + (keptWires kc6).count w) ≤
        ([y3_0] ++ W4_Toom4_Sem7a.interpRegsWires I ++ pool).count w) →
      ∀ q ∈ sub, s6.basis q = s2.basis q := fun sub hle q hq => by
    rw [hfr3 sub (fun w => by have _o1 := hle w; clear * - _o1; omega) q hq]
    exact hs3_fr q (fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd q; have hqp := List.count_pos_iff.mpr hq
      have hmp := List.count_pos_iff.mpr hm; have hle_q := hle q
      simp only [List.count_append] at hmp; clear * - hcnt hqp hmp hle_q; omega)
  have hfr1 : ∀ (sub : List Wire),
      (∀ w, sub.count w + (I.c2.count w + [k2].count w + (keptWires kc2).count w +
        I.c3.count w + [k3].count w + (keptWires kc3).count w +
        I.c4.count w + (keptWires kc4).count w +
        I.c5Hi.count w + [k5].count w + (keptWires kc5).count w +
        I.r6Hi.count w + [c6_0].count w + [c6_1].count w + [ov512].count w + (keptWires kc6).count w) ≤
        ([y3_0] ++ W4_Toom4_Sem7a.interpRegsWires I ++ pool).count w) →
      ∀ q ∈ sub, s6.basis q = s1.basis q := fun sub hle q hq => by
    rw [hfr2 sub (fun w => by have _o1 := hle w; clear * - _o1; omega) q hq]
    exact hs2_fr q (fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd q; have hqp := List.count_pos_iff.mpr hq
      have hmp := List.count_pos_iff.mpr hm; have hle_q := hle q
      simp only [List.count_append] at hmp; clear * - hcnt hqp hmp hle_q; omega)
  have hPerm : List.Perm (cascadeExtraWiresC C ++ pool7) pool :=
    List.perm_iff_count.mpr (fun w => by rw [List.count_append]; exact hC6 w)
  have hPoolLen : pool.length - 12 ≤ pool7.length := by omega
  have hp7_0 : AllZero pool7 s6.basis := fun w hw => by
    have hcnt := List.nodup_iff_count.mp hnd w; have hIw' := hIw w; have hCf := hC6_flat w
    have hcs := count_slice_le I.c1Hi 0 63 w; have hwp := List.count_pos_iff.mpr hw; have hc6w := hc6c w
    simp only [List.count_append] at hcnt
    rw [hs6_fr w (fun hm => by have hmp := List.count_pos_iff.mpr hm; simp only [List.count_append] at hmp; omega),
        hs5_fr w (fun hm => by have hmp := List.count_pos_iff.mpr hm; simp only [List.count_append] at hmp; omega),
        hs4_fr w (fun hm => by have hmp := List.count_pos_iff.mpr hm; simp only [List.count_append] at hmp; omega),
        hs3_fr w (fun hm => by have hmp := List.count_pos_iff.mpr hm; simp only [List.count_append] at hmp; omega),
        hs2_fr w (fun hm => by have hmp := List.count_pos_iff.mpr hm; simp only [List.count_append] at hmp; omega),
        hs1_fr w (fun hm => by have hmp := List.count_pos_iff.mpr hm; simp only [List.count_append] at hmp; omega)]
    exact hpool0 w (hPerm.subset (List.mem_append_right _ hw))
  refine ⟨trivial, hPoolLen, hPerm, by rw [h6.1, hcx6.1, h5b.1, h5.1, h4.1, h3b.1, h3.1, h2.1, h1.1], ?_, hp7_0, ?_, ?_⟩
  · -- CascadeValuesC
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (regValue_congr I.r0Hi s6.basis s0.basis (fun q hq => by
        have hcnt := List.nodup_iff_count.mp hnd q; have hIw' := hIw q; have hCf := hC6_flat q; have hcs := count_slice_le I.c1Hi 0 63 q
        have hqp := List.count_pos_iff.mpr hq
        rw [hfr1 I.r0Hi (fun u => by have _o1 := hIw u; have _o2 := hC6_flat u; simp only [List.count_append]; clear * - _o1 _o2; omega) q hq,
            hs1_fr q (fun hm => by have hmp := List.count_pos_iff.mpr hm; simp only [List.count_append] at hcnt hmp; omega)])).trans hIv.1
    · exact (regValue_congr I.c1Hi s6.basis s1.basis (hfr1 I.c1Hi (fun u => by
        have _o1 := hIw u; have _o2 := hC6_flat u; simp only [List.count_append]; clear * - _o1 _o2; omega))).trans hs1_c1
    · exact (regValue_congr I.c2 s6.basis s2.basis (hfr2 I.c2 (fun u => by
        have _o1 := hIw u; have _o2 := hC6_flat u; simp only [List.count_append]; clear * - _o1 _o2; omega))).trans hs2_c2
    · exact (regValue_congr I.c3 s6.basis s3.basis (hfr3 I.c3 (fun u => by
        have _o1 := hIw u; have _o2 := hC6_flat u; simp only [List.count_append]; clear * - _o1 _o2; omega))).trans hs3_c3
    · exact (regValue_congr I.c4 s6.basis s4.basis (hfr4 I.c4 (fun u => by
        have _o1 := hIw u; have _o2 := hC6_flat u; simp only [List.count_append]; clear * - _o1 _o2; omega))).trans hs4_c4
    · exact (regValue_congr I.c5Hi s6.basis s5.basis (hfr5 I.c5Hi (fun u => by
        have _o1 := hIw u; have _o2 := hC6_flat u; simp only [List.count_append]; clear * - _o1 _o2; omega))).trans hs5_c5
    · rw [h6.2.1, hc6_len, hC6_s6a, hA6_s6a, optBit_none, Bool.toNat_false, Nat.add_zero]; unfold casC6New casV6; rfl
    · rw [h6.2.2.1 ov512 rfl, hov_s6a, Bool.false_xor, hc6_len, hC6_s6a, hA6_s6a, optBit_none, Bool.toNat_false, Nat.add_zero]; unfold casOv512 casV6; rfl
  · -- Exists av, CascadeAvRelC, CascadeLayoutsC, CascadeKeptBitsC
    refine ⟨⟨pool2.length, pool3.length, pool4.length - 1, pool5.length, pool7.length⟩,
      ⟨le_refl _, by dsimp only [C]; omega, by dsimp only [C]; omega, by dsimp only [C]; omega, by dsimp only [C]; omega, by dsimp only [C]; omega⟩,
      ⟨by simpa [hc2_l] using h2.2.2.2.2.1, by simpa [hc3_l] using h3.2.2.2.2.1,
       by simpa [hc4_l] using h4.2.2.2.1, by simpa [hc5_l] using h5.2.2.2.2.1,
       by simpa [hc6_len] using h6.2.2.2.2.1⟩, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hfr1 [k1] (fun u => by have _o1 := hIw u; have _o2 := hC6_flat u; simp only [List.count_append]; clear * - _o1 _o2; omega) k1 (by simp)).trans hs1_k1
    · exact (hfr2 [k2] (fun u => by have _o1 := hIw u; have _o2 := hC6_flat u; simp only [List.count_append]; clear * - _o1 _o2; omega) k2 (by simp)).trans hs2_k2
    · exact (hfr3 [k3] (fun u => by have _o1 := hIw u; have _o2 := hC6_flat u; simp only [List.count_append]; clear * - _o1 _o2; omega) k3 (by simp)).trans hs3_k3
    · exact (hfr5 [k5] (fun u => by have _o1 := hIw u; have _o2 := hC6_flat u; simp only [List.count_append]; clear * - _o1 _o2; omega) k5 (by simp)).trans hs5_k5
    · exact hs2_kc2.congr (hfr2 (keptWires kc2) (fun u => by have _o1 := hIw u; have _o2 := hC6_flat u; simp only [List.count_append]; clear * - _o1 _o2; omega))
    · exact hs3_kc3.congr (hfr3 (keptWires kc3) (fun u => by have _o1 := hIw u; have _o2 := hC6_flat u; simp only [List.count_append]; clear * - _o1 _o2; omega))
    · exact hs4_kc4.congr (hfr4 (keptWires kc4) (fun u => by have _o1 := hIw u; have _o2 := hC6_flat u; simp only [List.count_append]; clear * - _o1 _o2; omega))
    · exact hs5_kc5.congr (hfr5 (keptWires kc5) (fun u => by have _o1 := hIw u; have _o2 := hC6_flat u; simp only [List.count_append]; clear * - _o1 _o2; omega))
    · simpa [hA6_s6a, hC6_s6a, optBit_none] using h6.2.2.2.1
  · -- Global frame outside `interpRegsWires I ++ pool`
    intro q hq
    have hnot : ∀ sub : List Wire, (∀ u, sub.count u ≤ (W4_Toom4_Sem7a.interpRegsWires I ++ pool).count u) → q ∉ sub :=
      fun sub hle hm => hq (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hm) (hle q)))
    rw [hs6_fr q (hnot _ (fun u => by have _o1 := hIw u; have _o2 := hC6_flat u; have _o3 := hc6c u; simp only [List.count_append]; clear * - _o1 _o2 _o3; omega)),
        hs5_fr q (hnot _ (fun u => by have _o1 := hIw u; have _o2 := hC6_flat u; simp only [List.count_append]; clear * - _o1 _o2; omega)),
        hs4_fr q (hnot _ (fun u => by have _o1 := hIw u; have _o2 := hC6_flat u; simp only [List.count_append]; clear * - _o1 _o2; omega)),
        hs3_fr q (hnot _ (fun u => by have _o1 := hIw u; have _o2 := hC6_flat u; simp only [List.count_append]; clear * - _o1 _o2; omega)),
        hs2_fr q (hnot _ (fun u => by have _o1 := hIw u; have _o2 := hC6_flat u; simp only [List.count_append]; clear * - _o1 _o2; omega)),
        hs1_fr q (hnot _ (fun u => by have _o1 := hIw u; have _o2 := hC6_flat u; have _o3 := count_slice_le I.c1Hi 0 63 u; simp only [List.count_append]; clear * - _o1 _o2 _o3; omega))]

attribute [local irreducible]
  alloc alloc1 alloc2 release release1
  addGidney subGidneyCout0T addKBC addKBCRevCout0T
  addKBCMapped addKBCMappedRevCout0T rsubKBCMapped rsubKBCMappedRev
  ECDSAAdd.run in
set_option maxHeartbeats 3200000 in
theorem toom4CascadeRevC_spec (V : Nat) (y3_0 : Wire) (I : InterpRegs) (C : CascadeStateC) (pool : Pool)
    (hnd : ([y3_0] ++ W4_Toom4_Sem7a.interpRegsWires I ++ cascadeExtraWiresC C ++ pool).Nodup)
    (hI : InterpRegsLenR34 I) (hc6 : C.c6 = C.c6_0 :: C.c6_1 :: I.r6Hi)
    (hV : V < 2 ^ 256)
    (av : CascadeAvC) (hav : CascadeAvRelC C pool.length av) (hLay : CascadeLayoutsC C av)
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hCv : CascadeValuesC V y0r y1 y2 y3 I C s0.basis)
    (hKb : CascadeKeptBitsC V y0r y1 y2 y3 C s0.basis)
    (hpool0 : AllZero pool s0.basis) :
    let res := toom4CascadeRevC V y3_0 I C pool
    let out := run res.1 m s0
    List.Perm res.2 (cascadeExtraWiresC C ++ pool) ∧
    out.phase = s0.phase ∧
    InterpValuesR34 y0r y1 y2 y3 I out.basis ∧
    AllZero res.2 out.basis ∧
    ∀ q, q ∉ W4_Toom4_Sem7a.interpRegsWires I ++ cascadeExtraWiresC C ++ pool → out.basis q = s0.basis q := by
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  obtain ⟨hVd, hD2, hD3, hD4, hD5⟩ := casV_decomp V hV
  have hAr := cascadeC_arith V y0r y1 y2 y3 hV hy0r hy1 hy2 hy3
  dsimp only at hAr
  have hc6_len : C.c6.length = 128 := by rw [hc6]; simp [hr6_l]
  have hIw : ∀ w, (W4_Toom4_Sem7a.interpRegsWires I).count w =
      I.r0Hi.count w + I.c1Hi.count w + I.c2.count w + I.c3.count w +
      I.c4.count w + I.c5Hi.count w + I.r6Hi.count w := fun w => by
    simp only [W4_Toom4_Sem7a.interpRegsWires, List.count_append]
  have hCw : ∀ w, (cascadeExtraWiresC C).count w =
      [C.k1].count w + [C.k2].count w + [C.k3].count w + [C.k5].count w + [C.ov512].count w +
      [C.c6_0].count w + [C.c6_1].count w + (keptWires C.kc2).count w + (keptWires C.kc3).count w +
      (keptWires C.kc4).count w + (keptWires C.kc5).count w + (keptWires C.kc6).count w := fun w => by
    simp only [cascadeExtraWiresC, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega
  have hs1a_l : (slice I.r0Hi 62 125).length = 63 := slice_length_of_le I.r0Hi 62 125 (by omega)
  have hs1b_l : (slice I.c1Hi 0 63).length = 63 := slice_length_of_le I.c1Hi 0 63 (by omega)
  have hs2_l : (slice I.c1Hi 63 128).length = 65 := slice_length_of_le I.c1Hi 63 128 (by omega)
  have hs3_l : (slice I.c2 64 130).length = 66 := slice_length_of_le I.c2 64 130 (by omega)
  have hs4_l : (slice I.c3 64 130).length = 66 := slice_length_of_le I.c3 64 130 (by omega)
  have hs5_l : (slice I.c4 65 130).length = 65 := slice_length_of_le I.c4 65 130 (by omega)
  have hs6_l : (slice I.c5Hi 63 128).length = 65 := slice_length_of_le I.c5Hi 63 128 (by omega)
  unfold toom4CascadeRevC
  dsimp (config := { etaStruct := .none }) only
  set k4 := (I.c4.drop 130).headD 0
  have hk4_cnt : ∀ w, [k4].count w ≤ I.c4.count w := fun w => count_drop_headD_le (l := I.c4) (k := 130) (by omega) w
  -- Step R6: `addKBCRevCout0T` + `[.CX y3_0 C.c6_0]`
  rcases h6e : addKBCRevCout0T (slice I.c5Hi 63 128 ++ [C.k5]) C.c6 C.kc6 none C.ov512 pool with ⟨p6, pool1⟩
  dsimp only
  simp only [List.append_assoc]
  rw [run_append]
  set m6 := m.take (measurementCount p6)
  set mRest1 := m.drop (measurementCount p6)
  have hnd6 : ((slice I.c5Hi 63 128 ++ [C.k5]) ++ C.c6 ++ optL none ++ optL (some C.ov512) ++ keptWires C.kc6 ++ pool).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have _o1 := hIw w; have _o2 := hCw w; have _o3 := count_slice_le I.c5Hi 63 128 w
      ; simp only [hc6, optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega)
  have hA6_s0 : regValue (slice I.c5Hi 63 128 ++ [C.k5]) s0.basis = casA6 V y0r y1 y2 y3 := by
    rw [regValue_append_eq, hs6_l, regValue_slice_eq, hCv.2.2.2.2.2.1, regValue_singleton_eq, hKb.b5,
        show 128 - 63 = 65 by decide, Nat.mod_eq_of_lt (by unfold casC5New; omega)]; unfold casA6; rfl
  have hc6_lt : iv_c6 y3 < 2 ^ 128 := by
    unfold iv_c6 c6Of
    have : y3 * y3 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hy3 hy3
    omega
  have h6 := addKBCRevCout0T_spec (slice I.c5Hi 63 128 ++ [C.k5]) C.c6 C.kc6 none C.ov512 pool
    hnd6 (by omega) (by simp [hc6_len, hs6_l]) av.a6 (by simpa [hc6_len] using hLay.l6) hav.ha6
    (casA6 V y0r y1 y2 y3) (iv_c6 y3) false (by simpa [hc6_len] using hc6_lt) s0 m6 hpool0 hA6_s0
    (by rw [hc6_len, hCv.2.2.2.2.2.2.1]; simp only [Bool.toNat_false, Nat.add_zero]; unfold casC6New casV6; rfl) rfl hKb.k6
    (by rw [hc6_len, hCv.2.2.2.2.2.2.2]; simp only [Bool.toNat_false, Nat.add_zero]; unfold casOv512 casV6; rfl)
  rw [h6e] at h6; dsimp only at h6
  set s1a := run p6 m6 s0
  try simp only [List.append_assoc]
  rw [run_append]
  set m6cx := mRest1.take (measurementCount [.CX y3_0 C.c6_0])
  set mRest2 := mRest1.drop (measurementCount [.CX y3_0 C.c6_0])
  have hcx6 := r34_run_CX y3_0 C.c6_0 s1a m6cx
  set s1 := run [.CX y3_0 C.c6_0] m6cx s1a
  have hs1_c6_parts : s1.basis C.c6_0 = false ∧ s1.basis C.c6_1 = false ∧ regValue I.r6Hi s1.basis = (y3 * y3) / 4 := by
    have hval := h6.2.1
    rw [hc6, regValue_cons_eq, regValue_cons_eq] at hval
    have hc6_eq_y3 := c6_val_eq y3
    have hy3_s1a : (s1a.basis y3_0).toNat = y3 % 2 := by
      rw [h6.2.2.2.2.2 y3_0 (by
        have hcnt := List.nodup_iff_count.mp hnd y3_0; have hIw' := hIw y3_0; have hcw := hCw y3_0
        intro hm; have hmp := List.count_pos_iff.mpr hm
        simp only [hc6, optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at hcnt hcw hmp; omega), hy3_0]
    have hb0 : (s1a.basis C.c6_0).toNat = y3 % 2 := by
      have : ((s1a.basis C.c6_0).toNat + 2 * ((s1a.basis C.c6_1).toNat + 2 * regValue I.r6Hi s1a.basis)) % 2 =
          (y3 % 2 + 2 * (2 * (y3 * y3 / 4))) % 2 := congrArg (· % 2) (hval.trans hc6_eq_y3.symm)
      have := Bool.toNat_le (s1a.basis C.c6_0); omega
    have hb1 : s1a.basis C.c6_1 = false := by
      have hmod4 : ((s1a.basis C.c6_0).toNat + 2 * ((s1a.basis C.c6_1).toNat + 2 * regValue I.r6Hi s1a.basis)) % 4 =
          (y3 % 2 + 2 * (2 * (y3 * y3 / 4))) % 4 := congrArg (· % 4) (hval.trans hc6_eq_y3.symm)
      rw [hb0] at hmod4
      cases hb : s1a.basis C.c6_1
      · rfl
      · simp [hb] at hmod4; omega
    have hr6v : regValue I.r6Hi s1a.basis = y3 * y3 / 4 := by
      rw [hb0, hb1, Bool.toNat_false, Nat.zero_add] at hval; omega
    have hne1 : C.c6_1 ≠ C.c6_0 := by
      have hcnt := List.nodup_iff_count.mp hnd C.c6_1; have hcw := hCw C.c6_1
      intro he; rw [he] at hcnt hcw
      simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at hcnt hcw; omega
    refine ⟨?_, by rw [hcx6.2.2 C.c6_1 hne1, hb1], ?_⟩
    · rw [hcx6.2.1]; cases h1 : s1a.basis C.c6_0 <;> cases h2 : s1a.basis y3_0 <;> simp [h1, h2] at hb0 hy3_s1a ⊢ <;> omega
    · exact (regValue_congr I.r6Hi s1.basis s1a.basis (fun q hq => hcx6.2.2 q (fun he => by
        subst he; have hcnt := List.nodup_iff_count.mp hnd C.c6_0; have hIw' := hIw C.c6_0; have hcw := hCw C.c6_0; have hqp := List.count_pos_iff.mpr hq
        simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at hcnt hcw hqp; omega))).trans hr6v
  set pool2 := release [C.c6_0, C.c6_1, C.ov512] pool1
  have hrel2 := release_perm [C.c6_0, C.c6_1, C.ov512] pool1
  have hP2_perm : List.Perm pool2 ([C.c6_0, C.c6_1, C.ov512] ++ keptWires C.kc6 ++ pool) := by
    simpa only [List.append_assoc] using hrel2.2.trans (h6.2.2.2.2.1.append_left [C.c6_0, C.c6_1, C.ov512])
  have hp2_l : pool2.length = pool.length + C.kc6.length + 3 := by
    have := hP2_perm.length_eq; simp only [List.length_append, List.length_cons, List.length_nil, keptWires, List.length_map] at this; omega
  have hs1_fr : ∀ q, q ∉ C.c6 ++ [C.ov512] ++ keptWires C.kc6 → s1.basis q = s0.basis q := fun q hq => by
    have hne : q ≠ C.c6_0 := fun h => hq (by simp [hc6, h])
    rw [hcx6.2.2 q hne, h6.2.2.2.2.2 q (by simpa [optL_some, W4_Toom4_Square.optL_some] using hq)]
  have hs1_p2_0 : AllZero pool2 s1.basis := fun w hw => by
    have hm := hP2_perm.subset hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ((rfl | rfl | rfl) | hkc) | hp
    · exact hs1_c6_parts.1
    · exact hs1_c6_parts.2.1
    · have hne : C.ov512 ≠ C.c6_0 := by
        have hcnt := List.nodup_iff_count.mp hnd C.ov512; have hcw := hCw C.ov512
        intro he; rw [he] at hcnt hcw
        simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at hcnt hcw; omega
      rw [hcx6.2.2 C.ov512 hne, h6.2.2.1]
    · have hne : w ≠ C.c6_0 := by
        have hcnt := List.nodup_iff_count.mp hnd w; have hcw := hCw w; have hkcp := List.count_pos_iff.mpr hkc
        intro he; subst he
        simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at hcnt hcw hkcp; omega
      rw [hcx6.2.2 w hne, h6.2.2.2.1 w hkc]
    · rw [hs1_fr w (fun hm => by
        have hcnt := List.nodup_iff_count.mp hnd w; have hIw' := hIw w; have hcw := hCw w
        have hpp := List.count_pos_iff.mpr hp; have hmp := List.count_pos_iff.mpr hm
        simp only [hc6, List.count_append, count_cons_eq, List.count_nil] at hcnt hcw hmp; omega)]
      exact hpool0 w hp
  -- Step R5: `(if D5 == 2^63-1 then [CX k4 C.k5] else []) ++ addKBCMappedRevCout0T A5 I.c5Hi C.kc5 none C.k5 pool2`
  set A5 := wireBits (slice I.c4 65 130) ++ affineBits 63 (casD5 V) k4
  have hA5_l : A5.length = 128 := by simp [A5, wireBits_length, affineBits_length, hs5_l]
  rcases h5e : addKBCMappedRevCout0T A5 I.c5Hi C.kc5 none C.k5 pool2 with ⟨p5a, pool3a⟩
  dsimp only
  try simp only [List.append_assoc]
  rw [run_append]
  set m5cx' := mRest2.take (measurementCount (if casD5 V == 2 ^ 63 - 1 then [.CX k4 C.k5] else []))
  set m5aRest := mRest2.drop (measurementCount (if casD5 V == 2 ^ 63 - 1 then [.CX k4 C.k5] else []))
  rw [run_append]
  set m5a' := m5aRest.take (measurementCount p5a)
  set mRest3 := m5aRest.drop (measurementCount p5a)
  have hcx5 := run_opt_CX (casD5 V == 2 ^ 63 - 1) k4 C.k5 s1 m5cx'
  set s2a := run (if casD5 V == 2 ^ 63 - 1 then [.CX k4 C.k5] else []) m5cx' s1
  have hnd5 : (I.c5Hi ++ optL none ++ [C.k5] ++ keptWires C.kc5 ++ pool2).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have _o1 := hIw w; have _o2 := hCw w; have _o3 := hP2_perm.count_eq w
      ; simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega)
  have hA5_disj : ∀ w ∈ mbitWires A5, w ∉ I.c5Hi ++ optL none ++ [C.k5] ++ keptWires C.kc5 ++ pool2 := fun w hw hm => by
    rw [mbitWires_append, mbitWires_wireBits, List.mem_append] at hw
    have hcnt := List.nodup_iff_count.mp hnd w; have hIw' := hIw w; have hcw := hCw w; have hp2 := hP2_perm.count_eq w
    have hcs := count_slice_le I.c4 65 130 w; have hk4 := hk4_cnt w; have hmp := List.count_pos_iff.mpr hm
    simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, count_cons_eq, List.count_nil] at hcnt hcw hp2 hmp
    rcases hw with hw | hw
    · have := List.count_pos_iff.mpr hw; omega
    · have := mbitWires_affineBits_sub 63 (casD5 V) k4 w hw; subst this
      have hk4p : 0 < I.c4.count k4 := by have h := hk4_cnt k4; simp only [count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at h; omega
      omega
  have hs2a_p2_0 : AllZero pool2 s2a.basis := fun w hw => by
    have hne : w ≠ C.k5 := by
      have hcnt := List.nodup_iff_count.mp hnd w; have hcw := hCw w; have hp2 := hP2_perm.count_eq w; have hwp := List.count_pos_iff.mpr hw
      intro he; subst he
      simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at hcnt hcw hp2 hwp; omega
    rw [hcx5.2.2 w hne, hs1_p2_0 w hw]
  have hs1_c4 : regValue I.c4 s1.basis = casV4 V y0r y1 y2 y3 :=
    (regValue_congr I.c4 s1.basis s0.basis (fun q hq => hs1_fr q (by
      have hcnt := List.nodup_iff_count.mp hnd q; have hIw' := hIw q; have hcw := hCw q; have hqp := List.count_pos_iff.mpr hq
      intro hm; have hmp := List.count_pos_iff.mpr hm
      simp only [hc6, List.count_append, count_cons_eq, List.count_nil] at hcnt hcw hmp; omega))).trans hCv.2.2.2.2.1
  have hs1_k4 : s1.basis k4 = casK4 V y0r y1 y2 y3 := by
    have htb : (s1.basis k4).toNat = regValue I.c4 s1.basis / 2 ^ 130 := by
      rw [regValue_drop_take_split I.c4 130 s1.basis, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 130),
          Nat.div_eq_of_lt (by have := regValue_lt (I.c4.take 130) s1.basis; rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this),
          Nat.zero_add]
      have hd : (I.c4.drop 130).length = 1 := by simp [hc4_l]
      rcases he : I.c4.drop 130 with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp [he] at hd ⊢
      simp only [k4, he, List.headD_cons, regValue_singleton_eq]; cases s1.basis a <;> rfl
    rw [hs1_c4] at htb; have hlt := hAr.2.2.2.2.1; unfold casK4
    cases hb : s1.basis k4 <;> (rw [hb] at htb; simp at htb ⊢; omega)
  have hA5_s2a : regValueM A5 s2a.basis = casA5 V y0r y1 y2 y3 := by
    rw [regValueM_congr A5 s2a.basis s1.basis (fun w hw => hcx5.2.2 w (fun he => by
      subst he; exact hA5_disj C.k5 hw (by simp)))]
    simp only [A5, regValueM_append, wireBits_length, hs5_l, regValueM_wireBits, regValueM_affineBits, hs1_k4]
    rw [regValue_slice_eq, hs1_c4, show 130 - 65 = 65 by decide]; unfold casA5; rfl
  have h5st := toom4CascadeFwdC_p5_step (casD5 V) hD5 (iv_c5 y2 y3 / 2) ((casV4 V y0r y1 y2 y3 / 2 ^ 65) % 2 ^ 65)
    (casK4 V y0r y1 y2 y3) hAr.2.2.2.2.2.2.1 (by have h := hAr.2.2.2.2.2.1; unfold casV5 at h; exact h)
  dsimp only at h5st
  have hc5_lt : iv_c5 y2 y3 / 2 < 2 ^ 128 := by
    have hmul : y2 * y3 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hy2 hy3
    unfold iv_c5 c5Of; omega
  have hs2a_c5 : regValue I.c5Hi s2a.basis = (iv_c5 y2 y3 / 2 + casA5 V y0r y1 y2 y3 + (false : Bool).toNat) % 2 ^ 128 := by
    rw [regValue_congr I.c5Hi s2a.basis s0.basis (fun q hq => by
      have hne : q ≠ C.k5 := fun he => by
        subst he; have hcnt := List.nodup_iff_count.mp hnd C.k5; have := hIw C.k5; have := hCw C.k5; have := List.count_pos_iff.mpr hq
        simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at *; omega
      rw [hcx5.2.2 q hne, hs1_fr q (by
        have hcnt := List.nodup_iff_count.mp hnd q; have := hIw q; have := hCw q; have := List.count_pos_iff.mpr hq
        intro hm; have := List.count_pos_iff.mpr hm; simp only [hc6, List.count_append, count_cons_eq, List.count_nil] at *; omega)]),
      hCv.2.2.2.2.2.1]
    simp only [Bool.toNat_false, Nat.add_zero]; unfold casC5New casV5 casA5; exact h5st.1.symm
  have hs2a_k5 : s2a.basis C.k5 = decide (2 ^ 128 ≤ iv_c5 y2 y3 / 2 + casA5 V y0r y1 y2 y3 + (false : Bool).toNat) := by
    have hk5_s1 : s1.basis C.k5 = casK5 V y0r y1 y2 y3 :=
      (hs1_fr C.k5 (by
        have hcnt := List.nodup_iff_count.mp hnd C.k5; have := hIw C.k5; have := hCw C.k5
        intro hm; have := List.count_pos_iff.mpr hm; simp only [hc6, List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at *; omega)).trans hKb.b5
    rw [hcx5.2.1, hk5_s1, hs1_k4]
    simp only [Bool.toNat_false, Nat.add_zero]
    unfold casK5 casV5 casA5
    have h5r := bool_ite_xor_cancel _ _ _ _ h5st.2
    exact h5r
  have hs2a_kc5 : AddKbcKept (casA5 V y0r y1 y2 y3) (iv_c5 y2 y3 / 2) false C.kc5 s2a.basis :=
    hKb.k5.congr (fun q hq => by
      have hne : q ≠ C.k5 := fun he => by
        subst he; have hcnt := List.nodup_iff_count.mp hnd C.k5; have := hCw C.k5; have := List.count_pos_iff.mpr hq
        simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at *; omega
      rw [hcx5.2.2 q hne, hs1_fr q (by
        have hcnt := List.nodup_iff_count.mp hnd q; have := hIw q; have := hCw q; have := List.count_pos_iff.mpr hq
        intro hm; have := List.count_pos_iff.mpr hm; simp only [hc6, List.count_append, count_cons_eq, List.count_nil] at *; omega)])
  have h5 := addKBCMappedRevCout0T_spec A5 I.c5Hi C.kc5 none C.k5 pool2 hnd5 hA5_disj (by omega)
    av.a5 (by simpa [hc5_l] using hLay.l5) (by rw [hp2_l]; exact hav.ha5)
    (casA5 V y0r y1 y2 y3) (iv_c5 y2 y3 / 2) false (by simpa [hc5_l] using hc5_lt) s2a m5a' hs2a_p2_0 hA5_s2a
    (by simpa [hc5_l] using hs2a_c5) rfl hs2a_kc5 (by simpa [hc5_l] using hs2a_k5)
  rw [h5e] at h5; dsimp only at h5
  set s2 := run p5a m5a' s2a
  set pool3 := release1 C.k5 pool3a
  have hrel3 := release1_perm C.k5 pool3a
  have hP3_perm : List.Perm pool3 ([C.k5, C.c6_0, C.c6_1, C.ov512] ++ keptWires C.kc5 ++ keptWires C.kc6 ++ pool) :=
    List.perm_iff_count.mpr (fun w => by
      have h1 : pool3.count w = (C.k5 :: pool3a).count w := hrel3.2.count_eq w
      have h2 := h5.2.2.2.2.1.count_eq w; have h3 := hP2_perm.count_eq w
      simp only [List.count_append, count_cons_eq, List.count_nil] at h1 h2 h3 ⊢; omega)
  have hp3_l : pool3.length = pool.length + C.kc6.length + 3 + C.kc5.length + 1 := by
    have := hP3_perm.length_eq; simp only [List.length_append, List.length_cons, List.length_nil, keptWires, List.length_map] at this; omega
  have hs2_fr : ∀ q, q ∉ I.c5Hi ++ [C.k5] ++ keptWires C.kc5 → s2.basis q = s1.basis q := fun q hq => by
    have hne : q ≠ C.k5 := fun h => hq (by simp [h])
    rw [h5.2.2.2.2.2 q hq, hcx5.2.2 q hne]
  have hs2_p3_0 : AllZero pool3 s2.basis := fun w hw => by
    have hm := hrel3.2.subset hw
    rcases List.mem_cons.mp hm with rfl | hw3a
    · exact h5.2.2.1
    · rcases List.mem_append.mp (h5.2.2.2.2.1.subset hw3a) with hkc5 | hw2
      · exact h5.2.2.2.1 w hkc5
      · rw [h5.2.2.2.2.2 w (by
          have hcnt := List.nodup_iff_count.mp hnd w; have hiw := hIw w; have hcw := hCw w
          have hp2 := hP2_perm.count_eq w; have hwp := List.count_pos_iff.mpr hw2
          intro h; have hmp := List.count_pos_iff.mpr h
          simp only [List.count_append, count_cons_eq, List.count_nil] at hcnt hiw hcw hp2 hmp; omega)]
        exact hs2a_p2_0 w hw2
  -- Step R4: `rsubKBCMappedRev A4 I.c4 C.kc4 pool3`
  set A4 := wireBits (slice I.c3 64 130) ++ affineBits 65 (casD4 V) C.k3
  have hA4_l : A4.length = 131 := by simp [A4, wireBits_length, affineBits_length, hs4_l]
  rcases h4e : rsubKBCMappedRev A4 I.c4 C.kc4 pool3 with ⟨p4, pool4⟩
  dsimp only
  try simp only [List.append_assoc]
  rw [run_append]
  set m4 := mRest3.take (measurementCount p4)
  set mRest4 := mRest3.drop (measurementCount p4)
  have hnd4 : (I.c4 ++ keptWires C.kc4 ++ pool3).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have _o1 := hIw w; have _o2 := hCw w; have _o3 := hP3_perm.count_eq w
      ; simp only [List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega)
  have hA4_disj : ∀ w ∈ mbitWires A4, w ∉ I.c4 ++ keptWires C.kc4 ++ pool3 := fun w hw hm => by
    rw [mbitWires_append, mbitWires_wireBits, List.mem_append] at hw
    have hcnt := List.nodup_iff_count.mp hnd w; have hiw := hIw w; have hcw := hCw w; have hp3 := hP3_perm.count_eq w
    have hcs := count_slice_le I.c3 64 130 w; have hmp := List.count_pos_iff.mpr hm
    simp only [List.count_append, count_cons_eq, List.count_nil] at hcnt hiw hcw hp3 hcs hmp
    rcases hw with hw | hw
    · have hwp := List.count_pos_iff.mpr hw; omega
    · have he := mbitWires_affineBits_sub 65 (casD4 V) C.k3 w hw; subst he
      simp only [beq_self_eq_true, ↓reduceIte] at hcnt hiw hcw hp3 hmp; omega
  have hs2_to_0 : ∀ q, (∀ u, [q].count u ≤ (I.r0Hi ++ I.c1Hi ++ I.c2 ++ I.c3 ++ I.c4 ++ [C.k1, C.k2, C.k3] ++
      keptWires C.kc2 ++ keptWires C.kc3 ++ keptWires C.kc4).count u) → s2.basis q = s0.basis q := fun q hle => by
    have hcnt := List.nodup_iff_count.mp hnd q; have hiw := hIw q; have hcw := hCw q; have hql := hle q
    simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at hcnt hiw hcw hql
    rw [hs2_fr q (fun hm => by have hmp := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at hmp; omega),
        hs1_fr q (fun hm => by have hmp := List.count_pos_iff.mpr hm; simp only [hc6, List.count_append, count_cons_eq, List.count_nil] at hmp; omega)]
  have hA4_s2 : regValueM A4 s2.basis = casA4 V y0r y1 y2 y3 := by
    have hk3_s2 : s2.basis C.k3 = casK3 V y0r y1 y2 y3 :=
      (hs2_to_0 C.k3 (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)).trans hKb.b3
    have hc3_s2 : regValue I.c3 s2.basis = casC3New V y0r y1 y2 y3 :=
      (regValue_congr I.c3 s2.basis s0.basis (fun q hq => hs2_to_0 q (fun u => by
        have : [q].count u ≤ I.c3.count u := by
          by_cases h : q = u
          · subst h; have := List.count_pos_iff.mpr hq; simp [count_cons_eq]; omega
          · simp [count_cons_eq, h]
        simp only [List.count_append]; omega))).trans hCv.2.2.2.1
    simp only [A4, regValueM_append, wireBits_length, hs4_l, regValueM_wireBits, regValueM_affineBits, hk3_s2]
    rw [regValue_slice_eq, hc3_s2, show 130 - 64 = 66 by decide, Nat.mod_eq_of_lt (by unfold casC3New; omega),
        Nat.mod_eq_of_lt (by have := Bool.toNat_le (casK3 V y0r y1 y2 y3); omega)]; unfold casA4; rfl
  have hD4_s2 : regValue I.c4 s2.basis = (casA4 V y0r y1 y2 y3 + 2 ^ 131 - (2 ^ 131 - iv_c4 y1 y2 y3) % 2 ^ 131) % 2 ^ 131 := by
    have hv : regValue I.c4 s2.basis = casV4 V y0r y1 y2 y3 :=
      (regValue_congr I.c4 s2.basis s0.basis (fun q hq => hs2_to_0 q (fun u => by
        have : [q].count u ≤ I.c4.count u := by
          by_cases h : q = u
          · subst h; have := List.count_pos_iff.mpr hq; simp [count_cons_eq]; omega
          · simp [count_cons_eq, h]
        simp only [List.count_append]; omega))).trans hCv.2.2.2.2.1
    rw [hv]
    have hc4_lt : iv_c4 y1 y2 y3 < 2 ^ 131 := by
      unfold iv_c4 c4Of
      have h1 : y2 * y2 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hy2 hy2
      have h2 : y1 * y3 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hy1 hy3
      omega
    have hv4_lt := hAr.2.2.2.2.1
    by_cases h0 : iv_c4 y1 y2 y3 = 0
    · unfold casV4 at hv4_lt ⊢; rw [h0] at hv4_lt ⊢; rw [Nat.zero_add] at hv4_lt ⊢
      simp only [Nat.sub_zero, Nat.mod_self]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hv4_lt]
    · rw [Nat.mod_eq_of_lt (show 2 ^ 131 - iv_c4 y1 y2 y3 < 2 ^ 131 by omega),
          show casA4 V y0r y1 y2 y3 + 2 ^ 131 - (2 ^ 131 - iv_c4 y1 y2 y3) =
            casV4 V y0r y1 y2 y3 by unfold casV4; omega, Nat.mod_eq_of_lt hv4_lt]
  have hs2_kc4 : RsubKbcKept (casA4 V y0r y1 y2 y3) ((2 ^ 131 - iv_c4 y1 y2 y3) % 2 ^ 131) C.kc4 s2.basis :=
    hKb.k4.congr (fun q hq => hs2_to_0 q (fun u => by
      have : [q].count u ≤ (keptWires C.kc4).count u := by
        by_cases h : q = u
        · subst h; have := List.count_pos_iff.mpr hq; simp [count_cons_eq]; omega
        · simp [count_cons_eq, h]
      simp only [List.count_append]; omega))
  have h4 := rsubKBCMappedRev_spec A4 I.c4 C.kc4 pool3 hnd4 hA4_disj (by omega) (by omega)
    av.a4 (by simpa [hc4_l] using hLay.l4) (by rw [hp3_l]; exact hav.ha4)
    (casA4 V y0r y1 y2 y3) ((2 ^ 131 - iv_c4 y1 y2 y3) % 2 ^ 131) (by rw [hc4_l]; exact Nat.mod_lt _ (by positivity))
    s2 m4 hs2_p3_0 hA4_s2 (by simpa [hc4_l] using hD4_s2) (by simpa [hc4_l] using hs2_kc4)
  rw [h4e] at h4; dsimp only at h4
  set s3 := run p4 m4 s2
  have hP4_perm : List.Perm pool4 ([C.k5, C.c6_0, C.c6_1, C.ov512] ++ keptWires C.kc4 ++ keptWires C.kc5 ++ keptWires C.kc6 ++ pool) :=
    List.perm_iff_count.mpr (fun w => by
      have _o1 := h4.2.2.2.1.count_eq w; have _o2 := hP3_perm.count_eq w
      ; simp only [List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega)
  have hp4_l : pool4.length = pool.length + C.kc6.length + 3 + C.kc5.length + 1 + C.kc4.length := by
    have := hP4_perm.length_eq; simp only [List.length_append, List.length_cons, List.length_nil, keptWires, List.length_map] at this; omega
  have hs3_p4_0 : AllZero pool4 s3.basis := fun w hw => by
    rcases List.mem_append.mp (h4.2.2.2.1.subset hw) with hkc4 | hp3
    · exact h4.2.2.1 w hkc4
    · rw [h4.2.2.2.2 w (by
        have hcnt := List.nodup_iff_count.mp hnd w; have := hIw w; have := hCw w; have := hP3_perm.count_eq w; have := List.count_pos_iff.mpr hp3
        intro h; have := List.count_pos_iff.mpr h; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega)]
      exact hs2_p3_0 w hp3
  -- Step R3: `(if D3 == 2^64-1 then [CX C.k2 C.k3] else []) ++ addKBCMappedRevCout0T A3 I.c3 C.kc3 none C.k3 pool4`
  set A3 := wireBits (slice I.c2 64 130) ++ affineBits 64 (casD3 V) C.k2
  have hA3_l : A3.length = 130 := by simp [A3, wireBits_length, affineBits_length, hs3_l]
  rcases h3e : addKBCMappedRevCout0T A3 I.c3 C.kc3 none C.k3 pool4 with ⟨p3a, pool5a⟩
  dsimp only
  try simp only [List.append_assoc]
  rw [run_append]
  set m3cx := mRest4.take (measurementCount (if casD3 V == 2 ^ 64 - 1 then [.CX C.k2 C.k3] else []))
  set m3aRest := mRest4.drop (measurementCount (if casD3 V == 2 ^ 64 - 1 then [.CX C.k2 C.k3] else []))
  rw [run_append]
  set m3a := m3aRest.take (measurementCount p3a)
  set mRest5 := m3aRest.drop (measurementCount p3a)
  have hcx3 := run_opt_CX (casD3 V == 2 ^ 64 - 1) C.k2 C.k3 s3 m3cx
  set s4a := run (if casD3 V == 2 ^ 64 - 1 then [.CX C.k2 C.k3] else []) m3cx s3
  have hnd3 : (I.c3 ++ optL none ++ [C.k3] ++ keptWires C.kc3 ++ pool4).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have _o1 := hIw w; have _o2 := hCw w; have _o3 := hP4_perm.count_eq w
      ; simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega)
  have hA3_disj : ∀ w ∈ mbitWires A3, w ∉ I.c3 ++ optL none ++ [C.k3] ++ keptWires C.kc3 ++ pool4 := fun w hw hm => by
    rw [mbitWires_append, mbitWires_wireBits, List.mem_append] at hw
    have hcnt := List.nodup_iff_count.mp hnd w; have hiw := hIw w; have hcw := hCw w; have hp4 := hP4_perm.count_eq w
    have hcs := count_slice_le I.c2 64 130 w; have hmp := List.count_pos_iff.mpr hm
    simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, count_cons_eq, List.count_nil] at hcnt hiw hcw hp4 hcs hmp
    rcases hw with hw | hw
    · have hwp := List.count_pos_iff.mpr hw; omega
    · have he := mbitWires_affineBits_sub 64 (casD3 V) C.k2 w hw; subst he
      simp only [beq_self_eq_true, ↓reduceIte] at hcnt hiw hcw hp4 hmp; omega
  have hs3_to_0 : ∀ q, (∀ u, [q].count u ≤ (I.r0Hi ++ I.c1Hi ++ I.c2 ++ I.c3 ++ [C.k1, C.k2, C.k3] ++
      keptWires C.kc2 ++ keptWires C.kc3).count u) → s3.basis q = s0.basis q := fun q hle => by
    have hcnt := List.nodup_iff_count.mp hnd q; have hiw := hIw q; have hcw := hCw q; have hql := hle q
    simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at hcnt hiw hcw hql
    rw [h4.2.2.2.2 q (fun hm => by have hmp := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at hmp; omega)]
    exact hs2_to_0 q (fun u => by have hu := hle u; simp only [List.count_append, count_cons_eq, List.count_nil] at hu ⊢; omega)
  have hs4a_p4_0 : AllZero pool4 s4a.basis := fun w hw => by
    have hne : w ≠ C.k3 := by
      have hcnt := List.nodup_iff_count.mp hnd w; have := hCw w; have := hP4_perm.count_eq w; have := List.count_pos_iff.mpr hw
      intro he; subst he; simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at *; omega
    rw [hcx3.2.2 w hne, hs3_p4_0 w hw]
  have hA3_s4a : regValueM A3 s4a.basis = casA3 V y0r y1 y2 := by
    rw [regValueM_congr A3 s4a.basis s3.basis (fun w hw => hcx3.2.2 w (fun he => by subst he; exact hA3_disj C.k3 hw (by simp)))]
    have hk2_s3 : s3.basis C.k2 = casK2 V y0r y1 y2 := (hs3_to_0 C.k2 (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)).trans hKb.b2
    have hc2_s3 : regValue I.c2 s3.basis = casC2New V y0r y1 y2 :=
      (regValue_congr I.c2 s3.basis s0.basis (fun q hq => hs3_to_0 q (fun u => by
        have : [q].count u ≤ I.c2.count u := by
          by_cases h : q = u
          · subst h; have := List.count_pos_iff.mpr hq; simp [count_cons_eq]; omega
          · simp [count_cons_eq, h]
        simp only [List.count_append]; omega))).trans hCv.2.2.1
    simp only [A3, regValueM_append, wireBits_length, hs3_l, regValueM_wireBits, regValueM_affineBits, hk2_s3]
    rw [regValue_slice_eq, hc2_s3, show 130 - 64 = 66 by decide, Nat.mod_eq_of_lt (by unfold casC2New; omega)]; unfold casA3; rfl
  have h3st := toom4CascadeFwdC_p3_step (casD3 V) hD3 (iv_c3 y0r y1 y2 y3) (casC2New V y0r y1 y2 / 2 ^ 64)
    (casK2 V y0r y1 y2) hAr.2.2.2.1 (by have h := hAr.2.2.1; unfold casV3 at h; exact h)
  dsimp only at h3st
  have hc3_lt : iv_c3 y0r y1 y2 y3 < 2 ^ 130 := by
    unfold iv_c3 c3Of iv_y0
    have h1 : (2 * y0r + 1) * y3 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' (by omega) hy3
    have h2 : y1 * y2 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hy1 hy2
    omega
  have hs4a_c3 : regValue I.c3 s4a.basis = (iv_c3 y0r y1 y2 y3 + casA3 V y0r y1 y2 + (false : Bool).toNat) % 2 ^ 130 := by
    rw [regValue_congr I.c3 s4a.basis s0.basis (fun q hq => by
      have hne : q ≠ C.k3 := fun he => by
        subst he; have hcnt := List.nodup_iff_count.mp hnd C.k3; have := hIw C.k3; have := hCw C.k3; have := List.count_pos_iff.mpr hq
        simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at *; omega
      rw [hcx3.2.2 q hne, hs3_to_0 q (fun u => by
        have : [q].count u ≤ I.c3.count u := by
          by_cases h : q = u
          · subst h; have := List.count_pos_iff.mpr hq; simp [count_cons_eq]; omega
          · simp [count_cons_eq, h]
        simp only [List.count_append]; omega)]), hCv.2.2.2.1]
    simp only [Bool.toNat_false, Nat.add_zero]; unfold casC3New casV3 casA3; exact h3st.1.symm
  have hs4a_k3 : s4a.basis C.k3 = decide (2 ^ 130 ≤ iv_c3 y0r y1 y2 y3 + casA3 V y0r y1 y2 + (false : Bool).toNat) := by
    have hk3_s3 : s3.basis C.k3 = casK3 V y0r y1 y2 y3 := (hs3_to_0 C.k3 (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)).trans hKb.b3
    have hk2_s3 : s3.basis C.k2 = casK2 V y0r y1 y2 := (hs3_to_0 C.k2 (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)).trans hKb.b2
    rw [hcx3.2.1, hk3_s3, hk2_s3]
    simp only [Bool.toNat_false, Nat.add_zero]
    unfold casK3 casV3 casA3
    have h3r := bool_ite_xor_cancel _ _ _ _ h3st.2
    exact h3r
  have hs4a_kc3 : AddKbcKept (casA3 V y0r y1 y2) (iv_c3 y0r y1 y2 y3) false C.kc3 s4a.basis :=
    hKb.k3.congr (fun q hq => by
      have hne : q ≠ C.k3 := fun he => by
        subst he; have hcnt := List.nodup_iff_count.mp hnd C.k3; have := hCw C.k3; have := List.count_pos_iff.mpr hq
        simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at *; omega
      rw [hcx3.2.2 q hne, hs3_to_0 q (fun u => by
        have : [q].count u ≤ (keptWires C.kc3).count u := by
          by_cases h : q = u
          · subst h; have := List.count_pos_iff.mpr hq; simp [count_cons_eq]; omega
          · simp [count_cons_eq, h]
        simp only [List.count_append]; omega)])
  have h3 := addKBCMappedRevCout0T_spec A3 I.c3 C.kc3 none C.k3 pool4 hnd3 hA3_disj (by omega)
    av.a3 (by simpa [hc3_l] using hLay.l3) (by rw [hp4_l]; exact hav.ha3)
    (casA3 V y0r y1 y2) (iv_c3 y0r y1 y2 y3) false (by simpa [hc3_l] using hc3_lt) s4a m3a hs4a_p4_0 hA3_s4a
    (by simpa [hc3_l] using hs4a_c3) rfl hs4a_kc3 (by simpa [hc3_l] using hs4a_k3)
  rw [h3e] at h3; dsimp only at h3
  set s4 := run p3a m3a s4a
  set pool5 := release1 C.k3 pool5a
  have hrel5 := release1_perm C.k3 pool5a
  have hP5_perm : List.Perm pool5 ([C.k3, C.k5, C.c6_0, C.c6_1, C.ov512] ++ keptWires C.kc3 ++ keptWires C.kc4 ++ keptWires C.kc5 ++ keptWires C.kc6 ++ pool) :=
    List.perm_iff_count.mpr (fun w => by
      have h1 : pool5.count w = (C.k3 :: pool5a).count w := hrel5.2.count_eq w
      have h2 := h3.2.2.2.2.1.count_eq w; have h3 := hP4_perm.count_eq w
      simp only [List.count_append, count_cons_eq, List.count_nil] at h1 h2 h3 ⊢; omega)
  have hp5_l : pool5.length = pool.length + C.kc6.length + 3 + C.kc5.length + 1 + C.kc4.length + C.kc3.length + 1 := by
    have := hP5_perm.length_eq; simp only [List.length_append, List.length_cons, List.length_nil, keptWires, List.length_map] at this; omega
  have hs4_fr : ∀ q, q ∉ I.c3 ++ [C.k3] ++ keptWires C.kc3 → s4.basis q = s3.basis q := fun q hq => by
    have hne : q ≠ C.k3 := fun h => hq (by simp [h])
    rw [h3.2.2.2.2.2 q hq, hcx3.2.2 q hne]
  have hs4_p5_0 : AllZero pool5 s4.basis := fun w hw => by
    have hm := hrel5.2.subset hw
    rcases List.mem_cons.mp hm with rfl | hw5a
    · exact h3.2.2.1
    · rcases List.mem_append.mp (h3.2.2.2.2.1.subset hw5a) with hkc3 | hp4
      · exact h3.2.2.2.1 w hkc3
      · rw [h3.2.2.2.2.2 w (by
          have hcnt := List.nodup_iff_count.mp hnd w; have := hIw w; have := hCw w; have := hP4_perm.count_eq w; have := List.count_pos_iff.mpr hp4
          intro h; have := List.count_pos_iff.mpr h; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega)]
        exact hs4a_p4_0 w hp4
  -- Step R2: `addKBCMappedRevCout0T A2 I.c2 C.kc2 (some C.k1) C.k2 pool5`
  set A2 := wireBits (slice I.c1Hi 63 128) ++ constBits 65 (casD2 V)
  have hA2_l : A2.length = 130 := by simp [A2, wireBits_length, constBits_length, hs2_l]
  rcases h2e : addKBCMappedRevCout0T A2 I.c2 C.kc2 (some C.k1) C.k2 pool5 with ⟨p2, pool6a⟩
  dsimp only
  try simp only [List.append_assoc]
  rw [run_append]
  set m2 := mRest5.take (measurementCount p2)
  set m1 := mRest5.drop (measurementCount p2)
  have hnd2 : (I.c2 ++ optL (some C.k1) ++ [C.k2] ++ keptWires C.kc2 ++ pool5).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have _o1 := hIw w; have _o2 := hCw w; have _o3 := hP5_perm.count_eq w
      ; simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega)
  have hA2_disj : ∀ w ∈ mbitWires A2, w ∉ I.c2 ++ optL (some C.k1) ++ [C.k2] ++ keptWires C.kc2 ++ pool5 := fun w hw hm => by
    rw [show mbitWires A2 = slice I.c1Hi 63 128 by simp [A2, mbitWires_append, mbitWires_wireBits, mbitWires_constBits]] at hw
    have hcnt := List.nodup_iff_count.mp hnd w; have := hIw w; have := hCw w; have := hP5_perm.count_eq w
    have := count_slice_le I.c1Hi 63 128 w; have := List.count_pos_iff.mpr hw; have := List.count_pos_iff.mpr hm
    simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil] at *; omega
  have hs4_to_0 : ∀ q, (∀ u, [q].count u ≤ (I.r0Hi ++ I.c1Hi ++ I.c2 ++ [C.k1, C.k2] ++ keptWires C.kc2).count u) →
      s4.basis q = s0.basis q := fun q hle => by
    have hcnt := List.nodup_iff_count.mp hnd q; have hiw := hIw q; have hcw := hCw q; have hql := hle q
    simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at hcnt hiw hcw hql
    rw [hs4_fr q (fun hm => by have hmp := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at hmp; omega)]
    exact hs3_to_0 q (fun u => by have hu := hle u; simp only [List.count_append, count_cons_eq, List.count_nil] at hu ⊢; omega)
  have hA2_s4 : regValueM A2 s4.basis = casA2 V y0r y1 := by
    have hc1_s4 : regValue I.c1Hi s4.basis = casC1New y0r y1 :=
      (regValue_congr I.c1Hi s4.basis s0.basis (fun q hq => hs4_to_0 q (fun u => by
        have : [q].count u ≤ I.c1Hi.count u := by
          by_cases h : q = u
          · subst h; have := List.count_pos_iff.mpr hq; simp [count_cons_eq]; omega
          · simp [count_cons_eq, h]
        simp only [List.count_append]; omega))).trans hCv.2.1
    simp only [A2, regValueM_append, wireBits_length, hs2_l, regValueM_wireBits, regValueM_constBits, Nat.mod_eq_of_lt hD2]
    rw [regValue_slice_eq, hc1_s4, show 128 - 63 = 65 by decide]
    have hlt : (iv_c1 y0r y1 / 2) / 2 ^ 63 < 2 ^ 65 := by
      have hmul : (2 * y0r + 1) * y1 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' (by omega) hy1
      have : iv_c1 y0r y1 / 2 < 2 ^ 128 := by unfold iv_c1 c1Of iv_y0; omega
      omega
    have hdiv : casC1New y0r y1 / 2 ^ 63 = (iv_c1 y0r y1 / 2) / 2 ^ 63 := by unfold casC1New; omega
    rw [hdiv, Nat.mod_eq_of_lt hlt]; unfold casA2; rfl
  have hc2_lt : iv_c2 y0r y1 y2 < 2 ^ 130 := by
    unfold iv_c2 c2Of iv_y0
    have h1 : y1 * y1 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hy1 hy1
    have h2 : (2 * y0r + 1) * y2 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' (by omega) hy2
    omega
  have hs4_c2 : regValue I.c2 s4.basis = (iv_c2 y0r y1 y2 + casA2 V y0r y1 + (casK1 y0r y1).toNat) % 2 ^ 130 :=
    (regValue_congr I.c2 s4.basis s0.basis (fun q hq => hs4_to_0 q (fun u => by
      have : [q].count u ≤ I.c2.count u := by
        by_cases h : q = u
        · subst h; have := List.count_pos_iff.mpr hq; simp [count_cons_eq]; omega
        · simp [count_cons_eq, h]
      simp only [List.count_append]; omega))).trans hCv.2.2.1
  have hs4_k1 : optBit (some C.k1) s4.basis = casK1 y0r y1 := by
    simpa [optBit] using (hs4_to_0 C.k1 (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)).trans hKb.b1
  have hs4_k2 : s4.basis C.k2 = decide (2 ^ 130 ≤ iv_c2 y0r y1 y2 + casA2 V y0r y1 + (casK1 y0r y1).toNat) :=
    (hs4_to_0 C.k2 (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)).trans hKb.b2
  have hs4_kc2 : AddKbcKept (casA2 V y0r y1) (iv_c2 y0r y1 y2) (casK1 y0r y1) C.kc2 s4.basis :=
    hKb.k2.congr (fun q hq => hs4_to_0 q (fun u => by
      have : [q].count u ≤ (keptWires C.kc2).count u := by
        by_cases h : q = u
        · subst h; have := List.count_pos_iff.mpr hq; simp [count_cons_eq]; omega
        · simp [count_cons_eq, h]
      simp only [List.count_append]; omega))
  have h2 := addKBCMappedRevCout0T_spec A2 I.c2 C.kc2 (some C.k1) C.k2 pool5 hnd2 hA2_disj (by omega)
    av.a2 (by simpa [hc2_l] using hLay.l2) (by rw [hp5_l]; exact hav.ha2)
    (casA2 V y0r y1) (iv_c2 y0r y1 y2) (casK1 y0r y1) (by simpa [hc2_l] using hc2_lt) s4 m2 hs4_p5_0 hA2_s4
    (by simpa [hc2_l] using hs4_c2) hs4_k1 hs4_kc2 (by simpa [hc2_l] using hs4_k2)
  rw [h2e] at h2; dsimp only at h2
  set s5 := run p2 m2 s4
  set pool6 := release1 C.k2 pool6a
  have hrel6 := release1_perm C.k2 pool6a
  have hP6_perm : List.Perm pool6 ([C.k2, C.k3, C.k5, C.c6_0, C.c6_1, C.ov512] ++ keptWires C.kc2 ++ keptWires C.kc3 ++ keptWires C.kc4 ++ keptWires C.kc5 ++ keptWires C.kc6 ++ pool) :=
    List.perm_iff_count.mpr (fun w => by
      have h1 : pool6.count w = (C.k2 :: pool6a).count w := hrel6.2.count_eq w
      have h2 := h2.2.2.2.2.1.count_eq w; have h3 := hP5_perm.count_eq w
      simp only [List.count_append, count_cons_eq, List.count_nil] at h1 h2 h3 ⊢; omega)
  have hp6_l : pool6.length = pool.length + C.kc6.length + 3 + C.kc5.length + 1 + C.kc4.length + C.kc3.length + 1 + C.kc2.length + 1 := by
    have := hP6_perm.length_eq; simp only [List.length_append, List.length_cons, List.length_nil, keptWires, List.length_map] at this; omega
  have hs5_p6_0 : AllZero pool6 s5.basis := fun w hw => by
    have hm := hrel6.2.subset hw
    rcases List.mem_cons.mp hm with rfl | hw6a
    · exact h2.2.2.1
    · rcases List.mem_append.mp (h2.2.2.2.2.1.subset hw6a) with hkc2 | hp5
      · exact h2.2.2.2.1 w hkc2
      · rw [h2.2.2.2.2.2 w (by
          have hcnt := List.nodup_iff_count.mp hnd w; have := hIw w; have := hCw w; have := hP5_perm.count_eq w; have := List.count_pos_iff.mpr hp5
          intro h; have := List.count_pos_iff.mpr h; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega)]
        exact hs4_p5_0 w hp5
  -- Step R1: `subGidneyCout0T (slice I.r0Hi 62 125) (slice I.c1Hi 0 63) cs62 none C.k1`
  have ha62 := alloc_perm 62 pool6 (by rw [hp6_l]; exact hav.ha1)
  rcases h1a : alloc 62 pool6 with ⟨cs62, pool6b⟩; rw [h1a] at ha62; dsimp only at ha62 ⊢; clear h1a
  have hrel7a := release_perm cs62 pool6b
  have hrel7b := release1_perm C.k1 (release cs62 pool6b)
  set pool7 := release1 C.k1 (release cs62 pool6b)
  have hP7_perm : List.Perm pool7 (cascadeExtraWiresC C ++ pool) :=
    List.perm_iff_count.mpr (fun w => by
      have h1 : pool7.count w = (C.k1 :: release cs62 pool6b).count w := hrel7b.2.count_eq w
      have h2 := hrel7a.2.count_eq w; have h3 := ha62.2.2.count_eq w; have h4 := hP6_perm.count_eq w; have h5 := hCw w
      simp only [List.count_append, count_cons_eq, List.count_nil] at h1 h2 h3 h4 h5 ⊢; omega)
  have hnd1 : (slice I.r0Hi 62 125 ++ slice I.c1Hi 0 63 ++ cs62 ++ optL none ++ [C.k1]).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have _o1 := hIw w; have _o2 := hCw w; have _o3 := hP6_perm.count_eq w; have _o4 := ha62.2.2.count_eq w
      have _o5 := count_slice_le I.r0Hi 62 125 w; have _o6 := count_slice_le I.c1Hi 0 63 w
      ; simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6; omega)
  have hcs62_0 : AllZero cs62 s5.basis := fun w hw => hs5_p6_0 w (ha62.2.2.subset (List.mem_append_left _ hw))
  have hs5_to_0 : ∀ q, (∀ u, [q].count u ≤ (I.r0Hi ++ I.c1Hi ++ [C.k1]).count u) → s5.basis q = s0.basis q := fun q hle => by
    have hcnt := List.nodup_iff_count.mp hnd q; have hiw := hIw q; have hcw := hCw q; have hql := hle q
    simp only [List.count_append, count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte] at hcnt hiw hcw hql
    rw [h2.2.2.2.2.2 q (fun hm => by have hmp := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at hmp; omega)]
    exact hs4_to_0 q (fun u => by have hu := hle u; simp only [List.count_append, count_cons_eq, List.count_nil] at hu ⊢; omega)
  have hr0_s5 : regValue (slice I.r0Hi 62 125) s5.basis = ((y0r * y0r + y0r) / 2) / 2 ^ 62 := by
    rw [regValue_congr _ s5.basis s0.basis (fun q hq => hs5_to_0 q (fun u => by
      have h1 := count_slice_le I.r0Hi 62 125 u
      have : [q].count u ≤ (slice I.r0Hi 62 125).count u := by
        by_cases h : q = u
        · subst h; have := List.count_pos_iff.mpr hq; simp [count_cons_eq]; omega
        · simp [count_cons_eq, h]
      simp only [List.count_append]; omega)), regValue_slice_eq, hCv.1]
    have hr0_lt : ((y0r * y0r + y0r) / 2) / 2 ^ 62 < 2 ^ 63 := by
      have h1 : y0r * y0r + y0r ≤ y0r * 2 ^ 63 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left y0r hy0r
      have h2 : y0r * 2 ^ 63 < 2 ^ 63 * 2 ^ 63 := Nat.mul_lt_mul_of_pos_right hy0r (by positivity)
      omega
    rw [show 125 - 62 = 63 by decide, Nat.mod_eq_of_lt hr0_lt]
  have hc1lo_s5 : regValue (slice I.c1Hi 0 63) s5.basis = casS1 y0r y1 % 2 ^ 63 := by
    rw [regValue_congr _ s5.basis s0.basis (fun q hq => hs5_to_0 q (fun u => by
      have h1 := count_slice_le I.c1Hi 0 63 u
      have : [q].count u ≤ (slice I.c1Hi 0 63).count u := by
        by_cases h : q = u
        · subst h; have := List.count_pos_iff.mpr hq; simp [count_cons_eq]; omega
        · simp [count_cons_eq, h]
      simp only [List.count_append]; omega)), regValue_slice_eq, hCv.2.1]
    simp only [Nat.pow_zero, Nat.div_one, Nat.sub_zero, casC1New]; omega
  have hr0_hi_lt : ((y0r * y0r + y0r) / 2) / 2 ^ 62 < 2 ^ 63 := by
    have h1 : y0r * y0r + y0r ≤ y0r * 2 ^ 63 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left y0r hy0r
    have h2 : y0r * 2 ^ 63 < 2 ^ 63 * 2 ^ 63 := Nat.mul_lt_mul_of_pos_right hy0r (by positivity)
    omega
  have hcancel1 := sub_add_mod_cancel_m (((y0r * y0r + y0r) / 2) / 2 ^ 62) ((iv_c1 y0r y1 / 2) % 2 ^ 63) 0 (2 ^ 63)
    hr0_hi_lt (Nat.mod_lt _ (by positivity)) (by decide)
  have hk1_cond : s5.basis C.k1 = decide (regValue (slice I.c1Hi 0 63) s5.basis <
      regValue (slice I.r0Hi 62 125) s5.basis + optVal none s5.basis) := by
    rw [hs5_to_0 C.k1 (fun u => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega),
        hKb.b1, hc1lo_s5, hr0_s5, optVal_none, Nat.add_zero]
    unfold casK1 casS1
    simpa [Nat.add_zero] using hcancel1.2.symm
  have h1 := subGidneyCout0T_spec (slice I.r0Hi 62 125) (slice I.c1Hi 0 63) cs62 none C.k1
    hnd1 (by omega) (by omega) (by rw [hs1b_l, ha62.1]) s5 m1 hcs62_0 hk1_cond
  set s6 := run (subGidneyCout0T (slice I.r0Hi 62 125) (slice I.c1Hi 0 63) cs62 none C.k1) m1 s5
  -- Assemble restored `InterpValuesR34`, `AllZero pool7`, and global frame!
  have hs6_c1 : regValue I.c1Hi s6.basis = iv_c1 y0r y1 / 2 := by
    rw [show I.c1Hi = slice I.c1Hi 0 63 ++ slice I.c1Hi 63 128 by
      rw [← slice_split I.c1Hi 0 63 128 (by omega) (by omega), slice_eq_drop I.c1Hi 0 128 (by omega), List.drop_zero],
      regValue_append_eq, hs1b_l, h1.2.1, hs1b_l, hc1lo_s5, hr0_s5, optVal_none, Nat.add_zero,
      show casS1 y0r y1 % 2 ^ 63 = ((iv_c1 y0r y1 / 2) % 2 ^ 63 + ((y0r * y0r + y0r) / 2) / 2 ^ 62 + 0) % 2 ^ 63 by rfl,
      show (((iv_c1 y0r y1 / 2) % 2 ^ 63 + ((y0r * y0r + y0r) / 2) / 2 ^ 62 + 0) % 2 ^ 63 + 2 ^ 63 -
        ((y0r * y0r + y0r) / 2) / 2 ^ 62) % 2 ^ 63 = (iv_c1 y0r y1 / 2) % 2 ^ 63 by simpa [Nat.sub_zero] using hcancel1.1,
      regValue_congr (slice I.c1Hi 63 128) s6.basis s0.basis (fun q hq => by
        rw [h1.2.2.2 q (by
          have hcnt := List.nodup_iff_count.mp hnd q; have := hIw q; have := hCw q
          have hsp := count_slice_split I.c1Hi 0 63 128 (by omega) (by omega) q
          have hle := count_slice_le I.c1Hi 0 128 q; have := List.count_pos_iff.mpr hq
          intro hm; have := List.count_pos_iff.mpr hm; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega)]
        exact hs5_to_0 q (fun u => by
          have h1 := count_slice_le I.c1Hi 63 128 u
          have : [q].count u ≤ (slice I.c1Hi 63 128).count u := by
            by_cases h : q = u
            · subst h; have := List.count_pos_iff.mpr hq; simp [count_cons_eq]; omega
            · simp [count_cons_eq, h]
          simp only [List.count_append]; omega)),
      regValue_slice_eq, hCv.2.1, show 128 - 63 = 65 by decide]
    have hlt : (iv_c1 y0r y1 / 2) / 2 ^ 63 < 2 ^ 65 := by
      have hmul : (2 * y0r + 1) * y1 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' (by omega) hy1
      have : iv_c1 y0r y1 / 2 < 2 ^ 128 := by unfold iv_c1 c1Of iv_y0; omega
      omega
    have hdiv : casC1New y0r y1 / 2 ^ 63 = (iv_c1 y0r y1 / 2) / 2 ^ 63 := by unfold casC1New; omega
    rw [hdiv, Nat.mod_eq_of_lt hlt, Nat.mod_add_div]
  have hfrR5 : ∀ (sub : List Wire),
      (∀ w, sub.count w + (slice I.c1Hi 0 63).count w + [C.k1].count w ≤
        ([y3_0] ++ W4_Toom4_Sem7a.interpRegsWires I ++ cascadeExtraWiresC C ++ pool).count w) →
      ∀ q ∈ sub, s6.basis q = s5.basis q := fun sub hle q hq =>
    h1.2.2.2 q (fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd q; have hqp := List.count_pos_iff.mpr hq
      have hmp := List.count_pos_iff.mpr hm; have hle_q := hle q
      simp only [List.count_append] at hmp; clear * - hcnt hqp hmp hle_q; omega)
  have hfrR4 : ∀ (sub : List Wire),
      (∀ w, sub.count w + I.c2.count w + [C.k2].count w + (keptWires C.kc2).count w +
        (slice I.c1Hi 0 63).count w + [C.k1].count w ≤
        ([y3_0] ++ W4_Toom4_Sem7a.interpRegsWires I ++ cascadeExtraWiresC C ++ pool).count w) →
      ∀ q ∈ sub, s6.basis q = s4.basis q := fun sub hle q hq => by
    rw [hfrR5 sub (fun w => by have _o1 := hle w; clear * - _o1; omega) q hq]
    exact h2.2.2.2.2.2 q (fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd q; have hqp := List.count_pos_iff.mpr hq
      have hmp := List.count_pos_iff.mpr hm; have hle_q := hle q
      simp only [List.count_append] at hmp; clear * - hcnt hqp hmp hle_q; omega)
  have hfrR3 : ∀ (sub : List Wire),
      (∀ w, sub.count w + I.c3.count w + [C.k3].count w + (keptWires C.kc3).count w +
        I.c2.count w + [C.k2].count w + (keptWires C.kc2).count w +
        (slice I.c1Hi 0 63).count w + [C.k1].count w ≤
        ([y3_0] ++ W4_Toom4_Sem7a.interpRegsWires I ++ cascadeExtraWiresC C ++ pool).count w) →
      ∀ q ∈ sub, s6.basis q = s3.basis q := fun sub hle q hq => by
    rw [hfrR4 sub (fun w => by have _o1 := hle w; clear * - _o1; omega) q hq]
    exact hs4_fr q (fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd q; have hqp := List.count_pos_iff.mpr hq
      have hmp := List.count_pos_iff.mpr hm; have hle_q := hle q
      simp only [List.count_append] at hmp; clear * - hcnt hqp hmp hle_q; omega)
  have hfrR2 : ∀ (sub : List Wire),
      (∀ w, sub.count w + I.c4.count w + (keptWires C.kc4).count w +
        I.c3.count w + [C.k3].count w + (keptWires C.kc3).count w +
        I.c2.count w + [C.k2].count w + (keptWires C.kc2).count w +
        (slice I.c1Hi 0 63).count w + [C.k1].count w ≤
        ([y3_0] ++ W4_Toom4_Sem7a.interpRegsWires I ++ cascadeExtraWiresC C ++ pool).count w) →
      ∀ q ∈ sub, s6.basis q = s2.basis q := fun sub hle q hq => by
    rw [hfrR3 sub (fun w => by have _o1 := hle w; clear * - _o1; omega) q hq]
    exact h4.2.2.2.2 q (fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd q; have hqp := List.count_pos_iff.mpr hq
      have hmp := List.count_pos_iff.mpr hm; have hle_q := hle q
      simp only [List.count_append] at hmp; clear * - hcnt hqp hmp hle_q; omega)
  have hfrR1 : ∀ (sub : List Wire),
      (∀ w, sub.count w + I.c5Hi.count w + [C.k5].count w + (keptWires C.kc5).count w +
        I.c4.count w + (keptWires C.kc4).count w +
        I.c3.count w + [C.k3].count w + (keptWires C.kc3).count w +
        I.c2.count w + [C.k2].count w + (keptWires C.kc2).count w +
        (slice I.c1Hi 0 63).count w + [C.k1].count w ≤
        ([y3_0] ++ W4_Toom4_Sem7a.interpRegsWires I ++ cascadeExtraWiresC C ++ pool).count w) →
      ∀ q ∈ sub, s6.basis q = s1.basis q := fun sub hle q hq => by
    rw [hfrR2 sub (fun w => by have _o1 := hle w; clear * - _o1; omega) q hq]
    exact hs2_fr q (fun hm => by
      have hcnt := List.nodup_iff_count.mp hnd q; have hqp := List.count_pos_iff.mpr hq
      have hmp := List.count_pos_iff.mpr hm; have hle_q := hle q
      simp only [List.count_append] at hmp; clear * - hcnt hqp hmp hle_q; omega)
  have hs6_c4 : regValue I.c4 s6.basis = (2 ^ 131 - iv_c4 y1 y2 y3) % 2 ^ 131 :=
    (regValue_congr I.c4 s6.basis s3.basis (hfrR3 I.c4 (fun u => by
      have hIu := hIw u; have hCu := hCw u; have hcs := count_slice_le I.c1Hi 0 63 u
      simp only [List.count_append]; omega))).trans h4.2.1
  have hs6_c4_top : s6.basis k4 = decide (0 < iv_c4 y1 y2 y3) := by
    have htb : (s6.basis k4).toNat = regValue I.c4 s6.basis / 2 ^ 130 := by
      rw [regValue_drop_take_split I.c4 130 s6.basis, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 130),
          Nat.div_eq_of_lt (by have := regValue_lt (I.c4.take 130) s6.basis; rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this),
          Nat.zero_add]
      have hd : (I.c4.drop 130).length = 1 := by simp [hc4_l]
      rcases he : I.c4.drop 130 with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp [he] at hd ⊢
      simp only [k4, he, List.headD_cons, regValue_singleton_eq]; cases s6.basis a <;> rfl
    rw [hs6_c4] at htb
    have hc4_lt : iv_c4 y1 y2 y3 < 2 ^ 130 := by
      unfold iv_c4 c4Of
      have h1 : y2 * y2 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hy2 hy2
      have h2 : y1 * y3 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hy1 hy3
      omega
    by_cases h0 : iv_c4 y1 y2 y3 = 0
    · rw [h0] at htb ⊢; simp at htb ⊢; cases hb : s6.basis k4 <;> simp [hb] at htb ⊢
    · rw [Nat.mod_eq_of_lt (by omega)] at htb
      have hpos : decide (0 < iv_c4 y1 y2 y3) = true := decide_eq_true (by omega)
      rw [hpos]; cases hb : s6.basis k4
      · simp [hb] at htb; omega
      · rfl
  refine ⟨hP7_perm, by rw [h1.1, h2.1, h3.1, hcx3.1, h4.1, h5.1, hcx5.1, hcx6.1, h6.1], ?_, ?_, ?_⟩
  · -- InterpValuesR34
    refine ⟨?_, hs6_c1, ?_, ?_, hs6_c4, hs6_c4_top, ?_, ?_⟩
    · exact (regValue_congr I.r0Hi s6.basis s0.basis (fun q hq => by
        rw [hfrR5 I.r0Hi (fun u => by have hIu := hIw u; have hCu := hCw u; have hcs := count_slice_le I.c1Hi 0 63 u; simp only [List.count_append]; omega) q hq]
        exact hs5_to_0 q (fun u => by
          have : [q].count u ≤ I.r0Hi.count u := by
            by_cases h : q = u
            · subst h; have := List.count_pos_iff.mpr hq; simp [count_cons_eq]; omega
            · simp [count_cons_eq, h]
          simp only [List.count_append]; omega))).trans hCv.1
    · exact (regValue_congr I.c2 s6.basis s5.basis (hfrR5 I.c2 (fun u => by
        have hIu := hIw u; have hCu := hCw u; have hcs := count_slice_le I.c1Hi 0 63 u; simp only [List.count_append]; omega))).trans h2.2.1
    · exact (regValue_congr I.c3 s6.basis s4.basis (hfrR4 I.c3 (fun u => by
        have hIu := hIw u; have hCu := hCw u; have hcs := count_slice_le I.c1Hi 0 63 u; simp only [List.count_append]; omega))).trans h3.2.1
    · exact (regValue_congr I.c5Hi s6.basis s2.basis (hfrR2 I.c5Hi (fun u => by
        have hIu := hIw u; have hCu := hCw u; have hcs := count_slice_le I.c1Hi 0 63 u; simp only [List.count_append]; omega))).trans h5.2.1
    · exact (regValue_congr I.r6Hi s6.basis s1.basis (hfrR1 I.r6Hi (fun u => by
        have hIu := hIw u; have hCu := hCw u; have hcs := count_slice_le I.c1Hi 0 63 u; simp only [List.count_append]; omega))).trans hs1_c6_parts.2.2
  · -- AllZero pool7
    intro w hw
    have hm := hrel7b.2.subset hw
    rcases List.mem_cons.mp hm with rfl | hw6
    · exact h1.2.2.1
    · have hw6' : w ∈ pool6 := ha62.2.2.subset (hrel7a.2.subset hw6)
      rw [h1.2.2.2 w (by
        have hcnt := List.nodup_iff_count.mp hnd w; have hIw' := hIw w; have hCw' := hCw w
        have hP6 := hP6_perm.count_eq w; have hcs := count_slice_le I.c1Hi 0 63 w; have hwp := List.count_pos_iff.mpr hw6'
        intro h; have hmp := List.count_pos_iff.mpr h
        simp only [List.count_append, count_cons_eq, List.count_nil] at hcnt hCw' hP6 hmp; omega)]
      exact hs5_p6_0 w hw6'
  · -- Global frame outside `interpRegsWires I ++ cascadeExtraWiresC C ++ pool`
    intro q hq
    have hnot : ∀ sub : List Wire, (∀ u, sub.count u ≤ (W4_Toom4_Sem7a.interpRegsWires I ++ cascadeExtraWiresC C ++ pool).count u) → q ∉ sub :=
      fun sub hle hm => hq (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hm) (by simpa only [List.append_assoc] using hle q)))
    rw [h1.2.2.2 q (hnot _ (fun u => by have hIu := hIw u; have hCu := hCw u; have hcs := count_slice_le I.c1Hi 0 63 u; simp only [List.count_append, count_cons_eq, List.count_nil] at hIu hCu hcs ⊢; omega)),
        h2.2.2.2.2.2 q (hnot _ (fun u => by have hIu := hIw u; have hCu := hCw u; simp only [List.count_append, count_cons_eq, List.count_nil] at hIu hCu ⊢; omega)),
        hs4_fr q (hnot _ (fun u => by have hIu := hIw u; have hCu := hCw u; simp only [List.count_append, count_cons_eq, List.count_nil] at hIu hCu ⊢; omega)),
        h4.2.2.2.2 q (hnot _ (fun u => by have hIu := hIw u; have hCu := hCw u; simp only [List.count_append, count_cons_eq, List.count_nil] at hIu hCu ⊢; omega)),
        hs2_fr q (hnot _ (fun u => by have hIu := hIw u; have hCu := hCw u; simp only [List.count_append, count_cons_eq, List.count_nil] at hIu hCu ⊢; omega)),
        hs1_fr q (hnot _ (fun u => by have hIu := hIw u; have hCu := hCw u; simp only [hc6, List.count_append, count_cons_eq, List.count_nil] at hIu hCu ⊢; omega))]

/-! ### 3e. Uniform Closed-Form `ProgStatLe` for `toom4CascadeFwdC` / `toom4CascadeRevC` (Independent of `V`) -/

structure CascadeShapeC where
  kc2 : List (Nat × Nat)
  kc3 : List (Nat × Nat)
  kc4 : List (Nat × Nat)
  kc5 : List (Nat × Nat)
  kc6 : List (Nat × Nat)

def cascadeStateShapeC (C : CascadeStateC) : CascadeShapeC :=
  ⟨C.kc2.map fun e => (e.pos, e.bsz), C.kc3.map fun e => (e.pos, e.bsz),
   C.kc4.map fun e => (e.pos, e.bsz), C.kc5.map fun e => (e.pos, e.bsz),
   C.kc6.map fun e => (e.pos, e.bsz)⟩

def toom4CascadeFwdCCnt (av : Nat) : Bool × Counts × CascadeShapeC × Nat :=
  let ok0 := decide (63 ≤ av)
  let c1 := addGidneyCnt 63 63 false true
  let ok2a := decide (2 ≤ av)
  let (ok2, c2, sh2, av2) := addKBCMappedCnt 130 true (av - 2)
  let ok3a := decide (1 ≤ av2)
  let (ok3, c3, sh3, av3) := addKBCMappedCnt 130 true (av2 - 1)
  let (ok4, c4, sh4, av4) := rsubKBCMappedCnt 131 av3
  let ok5a := decide (1 ≤ av4)
  let (ok5, c5, sh5, av5) := addKBCMappedCnt 128 true (av4 - 1)
  let ok6a := decide (3 ≤ av5)
  let (ok6, c6, sh6, av7) := addKBCCnt 66 128 false true (av5 - 3)
  let ok := ok0 && ok2a && ok2 && ok3a && ok3 && ok4 && ok5a && ok5 && ok6a && ok6
  let c := (((((c1.add c2).add (c3.add ⟨0, 0, 1⟩)).add c4).add (c5.add ⟨0, 0, 1⟩)).add ⟨0, 0, 1⟩).add c6
  (ok, c, ⟨sh2, sh3, sh4, sh5, sh6⟩, av7)

def toom4CascadeRevCCnt (sh : CascadeShapeC) (av : Nat) : Bool × Counts × Nat :=
  let (ok6, c6, av1) := addKBCRevCout0TCnt 66 128 sh.kc6 false av
  let (ok5, c5, av3a) := addKBCMappedRevCout0TCnt 128 sh.kc5 false (av1 + 3)
  let (ok4, c4, av4) := rsubKBCMappedRevCnt 131 sh.kc4 (av3a + 1)
  let (ok3, c3, av5a) := addKBCMappedRevCout0TCnt 130 sh.kc3 false av4
  let (ok2, c2, av6a) := addKBCMappedRevCout0TCnt 130 sh.kc2 true (av5a + 1)
  let ok1 := decide (62 ≤ av6a + 1)
  let c1 := subGidneyCout0TCnt 63 63 false
  let ok := ok6 && ok5 && ok4 && ok3 && ok2 && ok1
  let c := (((((c6.add ⟨0, 0, 1⟩).add (c5.add ⟨0, 0, 1⟩)).add c4).add (c3.add ⟨0, 0, 1⟩)).add c2).add c1
  (ok, c, av6a + 2)

private theorem wireBits_headD_isSome (ws : List Wire) (ms : List MBit) (h : 1 ≤ ws.length) :
    ((wireBits ws ++ ms).headD ⟨none, false⟩).wire.isSome = true := by
  cases ws with
  | nil => simp at h
  | cons w ws' => rfl

private theorem optCX_stat {U : List Wire} (cond : Bool) (c t : Wire)
    (hc : c ∈ U) (ht : t ∈ U) (hne : c ≠ t) :
    ProgStatLe U (if cond then [.CX c t] else []) ⟨0, 0, 1⟩ := by
  cases cond
  · exact (ProgStatLe.nil U).of_sl_le rfl rfl (by decide)
  · exact (ProgStat.CX hc ht hne).toLe

theorem toom4CascadeFwdC_stat {U : List Wire} (V : Nat) (y3_0 : Wire) (I : InterpRegs) (pool : Pool)
    (hctx : CtxOK U ([y3_0] ++ W4_Toom4_Square.interpRegsWires I ++ pool))
    (hI : InterpRegsLenR34 I)
    (hok : (toom4CascadeFwdCCnt pool.length).1 = true) :
    ProgStatLe U (toom4CascadeFwdC V y3_0 I pool).1 (toom4CascadeFwdCCnt pool.length).2.1 ∧
    cascadeStateShapeC (toom4CascadeFwdC V y3_0 I pool).2.1 = (toom4CascadeFwdCCnt pool.length).2.2.1 ∧
    (toom4CascadeFwdC V y3_0 I pool).2.2.length = (toom4CascadeFwdCCnt pool.length).2.2.2 ∧
    (toom4CascadeFwdC V y3_0 I pool).2.1.c6 = (toom4CascadeFwdC V y3_0 I pool).2.1.c6_0 ::
      (toom4CascadeFwdC V y3_0 I pool).2.1.c6_1 :: I.r6Hi ∧
    ∀ w, (cascadeExtraWiresC (toom4CascadeFwdC V y3_0 I pool).2.1).count w +
      (toom4CascadeFwdC V y3_0 I pool).2.2.count w = pool.count w := by
  unfold toom4CascadeFwdCCnt at hok ⊢
  obtain ⟨_r, hs2⟩ : ∃ z, addKBCMappedCnt 130 true (pool.length - 2) = z := ⟨_, rfl⟩; rw [hs2] at hok ⊢; rcases _r with ⟨ok2, c2, sh2, av2⟩; dsimp only at hok ⊢
  obtain ⟨_r, hs3⟩ : ∃ z, addKBCMappedCnt 130 true (av2 - 1) = z := ⟨_, rfl⟩; rw [hs3] at hok ⊢; rcases _r with ⟨ok3, c3, sh3, av3⟩; dsimp only at hok ⊢
  obtain ⟨_r, hs4⟩ : ∃ z, rsubKBCMappedCnt 131 av3 = z := ⟨_, rfl⟩; rw [hs4] at hok ⊢; rcases _r with ⟨ok4, c4, sh4, av4⟩; dsimp only at hok ⊢
  obtain ⟨_r, hs5⟩ : ∃ z, addKBCMappedCnt 128 true (av4 - 1) = z := ⟨_, rfl⟩; rw [hs5] at hok ⊢; rcases _r with ⟨ok5, c5, sh5, av5⟩; dsimp only at hok ⊢
  obtain ⟨_r, hs6⟩ : ∃ z, addKBCCnt 66 128 false true (av5 - 3) = z := ⟨_, rfl⟩; rw [hs6] at hok ⊢; rcases _r with ⟨ok6, c6, sh6, av7⟩; dsimp only at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ok0, ok2a⟩, ok2⟩, ok3a⟩, ok3⟩, ok4⟩, ok5a⟩, ok5⟩, ok6a⟩, ok6⟩ := hok
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  have hIw : ∀ w, (W4_Toom4_Square.interpRegsWires I).count w =
      I.r0Hi.count w + I.c1Hi.count w + I.c2.count w + I.c3.count w + I.c4.count w + I.c5Hi.count w + I.r6Hi.count w := fun w => by
    simp only [W4_Toom4_Square.interpRegsWires, List.count_append]
  unfold toom4CascadeFwdC; dsimp only
  -- p1
  have ha1 := alloc1_spec pool (by omega)
  rcases h1a : alloc1 pool with ⟨k1, p0⟩; rw [h1a] at ha1; dsimp only at ha1 ⊢; clear h1a
  have ha62 := alloc_spec 62 p0 (by rw [ha1.1]; omega)
  rcases h1b : alloc 62 p0 with ⟨cs62, p0a⟩; rw [h1b] at ha62; dsimp only at ha62 ⊢; clear h1b
  have hr62 := release_spec cs62 p0a
  set pool1 := release cs62 p0a
  have hp1_l : pool1.length = pool.length - 1 := by rw [hr62.1, ha62.1, ha62.2.1, ha1.1]; omega
  have hp1_c : ∀ w, [k1].count w + pool1.count w = pool.count w := fun w => by
    have _o1 := ha1.2 w; have _o2 := ha62.2.2 w; have _o3 := hr62.2 w; clear * - _o1 _o2 _o3; omega
  have hs1a_l : (slice I.r0Hi 62 125).length = 63 := slice_length_of_le I.r0Hi 62 125 (by omega)
  have hs1b_l : (slice I.c1Hi 0 63).length = 63 := slice_length_of_le I.c1Hi 0 63 (by omega)
  have hP1 := (addGidney_stat (slice I.r0Hi 62 125) (slice I.c1Hi 0 63) cs62 none (some k1)
    (hctx.of_count_le fun w => by
      have _o1 := hIw w; have _o2 := ha1.2 w; have _o3 := ha62.2.2 w; have _o4 := count_slice_le I.r0Hi 62 125 w; have _o5 := count_slice_le I.c1Hi 0 63 w
      ; simp only [optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 _o3 _o4 _o5 ⊢; clear * - _o1 _o2 _o3 _o4 _o5; omega)
    (by rw [hs1b_l, ha62.1])).toLe
  rw [hs1a_l, hs1b_l, Option.isSome_none, Option.isSome_some] at hP1
  -- p2
  have ha2 := alloc1_spec pool1 (by omega)
  rcases h2a : alloc1 pool1 with ⟨k2, pool1a⟩; rw [h2a] at ha2; dsimp only at ha2 ⊢; clear h2a
  have hp1a_l : pool1a.length = pool.length - 2 := by rw [ha2.1, hp1_l]; omega
  have hp1a_c : ∀ w, [k1].count w + [k2].count w + pool1a.count w = pool.count w := fun w => by
    have _o1 := hp1_c w; have _o2 := ha2.2 w; clear * - _o1 _o2; omega
  set A2 := wireBits (slice I.c1Hi 63 128) ++ constBits 65 (casD2 V)
  have hP2 := addKBCMapped_stat A2 I.c2 (some k1) (some k2) pool1a
    (hctx.of_count_le fun w => by have _o1 := hIw w; have _o2 := hp1a_c w; simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega)
    (fun w hw => hctx.sub w (by
      rw [show mbitWires A2 = slice I.c1Hi 63 128 by simp [A2, mbitWires_append, mbitWires_wireBits, mbitWires_constBits]] at hw
      have := count_slice_le I.c1Hi 63 128 w; have := hIw w; have := List.count_pos_iff.mpr hw
      exact List.count_pos_iff.mp (by simp only [List.count_append]; omega)))
    (fun w hw hm => by
      rw [show mbitWires A2 = slice I.c1Hi 63 128 by simp [A2, mbitWires_append, mbitWires_wireBits, mbitWires_constBits]] at hw
      have hcnt := List.nodup_iff_count.mp hctx.nodup w; have := hIw w; have := hp1a_c w; have := count_slice_le I.c1Hi 63 128 w
      have := List.count_pos_iff.mpr hw; have := List.count_pos_iff.mpr hm
      simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, List.count_nil] at hcnt this; omega)
    (by omega) (Or.inl rfl) (by rw [hc2_l, Option.isSome_some, hp1a_l, hs2]; exact ok2)
  rcases h2e : addKBCMapped A2 I.c2 (some k1) (some k2) pool1a with ⟨p2, kc2, pool2⟩
  rw [h2e, hc2_l, Option.isSome_some, hp1a_l, hs2] at hP2; dsimp only at hP2 ⊢
  have hp2_c : ∀ w, [k1].count w + [k2].count w + (kc2.map BankEntry.kc).count w + pool2.count w = pool.count w := fun w => by
    have _o1 := hp1a_c w; have _o2 := hP2.2.2.2 w; clear * - _o1 _o2; omega
  -- p3
  have ha3 := alloc1_spec pool2 (by rw [hP2.2.2.1]; exact ok3a)
  rcases h3a : alloc1 pool2 with ⟨k3, pool2a⟩; rw [h3a] at ha3; dsimp only at ha3 ⊢; clear h3a
  have hp2a_l : pool2a.length = av2 - 1 := by rw [ha3.1, hP2.2.2.1]
  have hp2a_c : ∀ w, [k1].count w + [k2].count w + [k3].count w + (kc2.map BankEntry.kc).count w + pool2a.count w = pool.count w := fun w => by
    have _o1 := hp2_c w; have _o2 := ha3.2 w; clear * - _o1 _o2; omega
  set A3 := wireBits (slice I.c2 64 130) ++ affineBits 64 (casD3 V) k2
  have hP3a := addKBCMapped_stat A3 I.c3 none (some k3) pool2a
    (hctx.of_count_le fun w => by have _o1 := hIw w; have _o2 := hp2a_c w; simp only [optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_append, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega)
    (fun w hw => hctx.sub w (by
      rw [mbitWires_append, mbitWires_wireBits, List.mem_append] at hw
      have := hIw w; have := hp2a_c w; have := count_slice_le I.c2 64 130 w
      rcases hw with hw | hw
      · have := List.count_pos_iff.mpr hw; exact List.count_pos_iff.mp (by simp only [List.count_append]; omega)
      · have := mbitWires_affineBits_sub 64 (casD3 V) k2 w hw; subst this
        exact List.count_pos_iff.mp (by simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte, List.count_nil] at *; omega)))
    (fun w hw hm => by
      rw [mbitWires_append, mbitWires_wireBits, List.mem_append] at hw
      have hcnt := List.nodup_iff_count.mp hctx.nodup w; have := hIw w; have := hp2a_c w; have := count_slice_le I.c2 64 130 w
      have := List.count_pos_iff.mpr hm
      simp only [optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_append, List.count_nil] at hcnt this
      rcases hw with hw | hw
      · have := List.count_pos_iff.mpr hw; omega
      · have := mbitWires_affineBits_sub 64 (casD3 V) k2 w hw; subst this
        simp only [count_cons_eq, beq_self_eq_true, ↓reduceIte, List.count_nil] at *; omega)
    (by omega) (Or.inr (wireBits_headD_isSome _ _ (by rw [slice_length_of_le I.c2 64 130 (by omega)]; decide)))
    (by rw [hc3_l, Option.isSome_some, hp2a_l, hs3]; exact ok3)
  rcases h3e : addKBCMapped A3 I.c3 none (some k3) pool2a with ⟨p3a, kc3, pool3⟩
  rw [h3e, hc3_l, Option.isSome_some, hp2a_l, hs3] at hP3a; dsimp only at hP3a ⊢
  have hP3b := optCX_stat (casD3 V == 2 ^ 64 - 1) k2 k3
    (hctx.mem_of_count_le fun w => by have _o1 := hp2a_c w; simp only [List.count_append]; clear * - _o1; omega)
    (hctx.mem_of_count_le fun w => by have _o1 := hp2a_c w; simp only [List.count_append]; clear * - _o1; omega)
    (hctx.ne_of_count_le fun w => by have _o1 := hp2a_c w; simp only [List.count_append, count_cons_eq, List.count_nil] at _o1 ⊢; clear * - _o1; omega)
  have hp3_c : ∀ w, [k1].count w + [k2].count w + [k3].count w + (kc2.map BankEntry.kc).count w +
      (kc3.map BankEntry.kc).count w + pool3.count w = pool.count w := fun w => by
    have _o1 := hp2a_c w; have _o2 := hP3a.2.2.2 w; clear * - _o1 _o2; omega
  -- p4
  set A4 := wireBits (slice I.c3 64 130) ++ affineBits 65 (casD4 V) k3
  have hP4 := rsubKBCMapped_stat A4 I.c4 pool3
    (hctx.of_count_le fun w => by have _o1 := hIw w; have _o2 := hp3_c w; simp only [List.count_append]; clear * - _o1 _o2; omega)
    (fun w hw => hctx.sub w (by
      rw [mbitWires_append, mbitWires_wireBits, List.mem_append] at hw
      have := hIw w; have := hp3_c w; have := count_slice_le I.c3 64 130 w
      rcases hw with hw | hw
      · have := List.count_pos_iff.mpr hw; exact List.count_pos_iff.mp (by simp only [List.count_append]; omega)
      · have := mbitWires_affineBits_sub 65 (casD4 V) k3 w hw; subst this
        exact List.count_pos_iff.mp (by simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte, List.count_nil] at *; omega)))
    (fun w hw hm => by
      rw [mbitWires_append, mbitWires_wireBits, List.mem_append] at hw
      have hcnt := List.nodup_iff_count.mp hctx.nodup w; have := hIw w; have := hp3_c w; have := count_slice_le I.c3 64 130 w
      have := List.count_pos_iff.mpr hm
      simp only [List.count_append, List.count_nil] at hcnt this
      rcases hw with hw | hw
      · have := List.count_pos_iff.mpr hw; omega
      · have := mbitWires_affineBits_sub 65 (casD4 V) k3 w hw; subst this
        simp only [count_cons_eq, beq_self_eq_true, ↓reduceIte, List.count_nil] at *; omega)
    (by omega) (by rw [hc4_l, hP3a.2.2.1, hs4]; exact ok4)
  rcases h4e : rsubKBCMapped A4 I.c4 pool3 with ⟨p4, kc4, pool4⟩
  rw [h4e, hc4_l, hP3a.2.2.1, hs4] at hP4; dsimp only at hP4 ⊢
  have hp4_c : ∀ w, [k1].count w + [k2].count w + [k3].count w + (kc2.map BankEntry.kc).count w +
      (kc3.map BankEntry.kc).count w + (kc4.map BankEntry.kc).count w + pool4.count w = pool.count w := fun w => by
    have _o1 := hp3_c w; have _o2 := hP4.2.2.2 w; clear * - _o1 _o2; omega
  -- p5
  set k4 := (I.c4.drop 130).headD 0
  have hk4_le : ∀ w, [k4].count w ≤ I.c4.count w := fun w => count_drop_headD_le (l := I.c4) (k := 130) (by omega) w
  have ha5 := alloc1_spec pool4 (by rw [hP4.2.2.1]; exact ok5a)
  rcases h5a : alloc1 pool4 with ⟨k5, pool4a⟩; rw [h5a] at ha5; dsimp only at ha5 ⊢; clear h5a
  have hp4a_l : pool4a.length = av4 - 1 := by rw [ha5.1, hP4.2.2.1]
  have hp4a_c : ∀ w, [k1].count w + [k2].count w + [k3].count w + [k5].count w + (kc2.map BankEntry.kc).count w +
      (kc3.map BankEntry.kc).count w + (kc4.map BankEntry.kc).count w + pool4a.count w = pool.count w := fun w => by
    have _o1 := hp4_c w; have _o2 := ha5.2 w; clear * - _o1 _o2; omega
  set A5 := wireBits (slice I.c4 65 130) ++ affineBits 63 (casD5 V) k4
  have hP5a := addKBCMapped_stat A5 I.c5Hi none (some k5) pool4a
    (hctx.of_count_le fun w => by have _o1 := hIw w; have _o2 := hp4a_c w; simp only [optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_append, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega)
    (fun w hw => hctx.sub w (by
      rw [mbitWires_append, mbitWires_wireBits, List.mem_append] at hw
      have := hIw w; have := count_slice_le I.c4 65 130 w; have := hk4_le w
      rcases hw with hw | hw
      · have := List.count_pos_iff.mpr hw; exact List.count_pos_iff.mp (by simp only [List.count_append]; omega)
      · have := mbitWires_affineBits_sub 63 (casD5 V) k4 w hw; subst this
        exact List.count_pos_iff.mp (by simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte, List.count_nil] at *; omega)))
    (fun w hw hm => by
      rw [mbitWires_append, mbitWires_wireBits, List.mem_append] at hw
      have hcnt := List.nodup_iff_count.mp hctx.nodup w; have := hIw w; have := hp4a_c w; have := count_slice_le I.c4 65 130 w; have := hk4_le w
      have := List.count_pos_iff.mpr hm
      simp only [optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_append, List.count_nil] at hcnt this
      rcases hw with hw | hw
      · have := List.count_pos_iff.mpr hw; omega
      · have := mbitWires_affineBits_sub 63 (casD5 V) k4 w hw; subst this
        simp only [count_cons_eq, beq_self_eq_true, ↓reduceIte, List.count_nil] at *; omega)
    (by omega) (Or.inr (wireBits_headD_isSome _ _ (by rw [slice_length_of_le I.c4 65 130 (by omega)]; decide)))
    (by rw [hc5_l, Option.isSome_some, hp4a_l, hs5]; exact ok5)
  rcases h5e : addKBCMapped A5 I.c5Hi none (some k5) pool4a with ⟨p5a, kc5, pool5⟩
  rw [h5e, hc5_l, Option.isSome_some, hp4a_l, hs5] at hP5a; dsimp only at hP5a ⊢
  have hP5b := optCX_stat (casD5 V == 2 ^ 63 - 1) k4 k5
    (hctx.mem_of_count_le fun w => by have _o1 := hIw w; have _o2 := hk4_le w; simp only [List.count_append]; clear * - _o1 _o2; omega)
    (hctx.mem_of_count_le fun w => by have _o1 := hp4a_c w; simp only [List.count_append]; clear * - _o1; omega)
    (hctx.ne_of_count_le fun w => by have _o1 := hIw w; have _o2 := hk4_le w; have _o3 := hp4a_c w; simp only [List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega)
  have hp5_c : ∀ w, [k1].count w + [k2].count w + [k3].count w + [k5].count w + (kc2.map BankEntry.kc).count w +
      (kc3.map BankEntry.kc).count w + (kc4.map BankEntry.kc).count w + (kc5.map BankEntry.kc).count w + pool5.count w = pool.count w := fun w => by
    have _o1 := hp4a_c w; have _o2 := hP5a.2.2.2 w; clear * - _o1 _o2; omega
  -- p6
  have ha6a := alloc2_spec pool5 (by rw [hP5a.2.2.1]; omega)
  rcases h6a : alloc2 pool5 with ⟨c6_0, c6_1, pool5a⟩; rw [h6a] at ha6a; dsimp only at ha6a ⊢; clear h6a
  have ha6b := alloc1_spec pool5a (by rw [ha6a.1, hP5a.2.2.1]; omega)
  rcases h6b : alloc1 pool5a with ⟨ov512, pool6⟩; rw [h6b] at ha6b; dsimp only at ha6b ⊢; clear h6b
  have hp6_l : pool6.length = av5 - 3 := by rw [ha6b.1, ha6a.1, hP5a.2.2.1]; omega
  have hp6_c : ∀ w, [k1].count w + [k2].count w + [k3].count w + [k5].count w + [ov512].count w +
      [c6_0].count w + [c6_1].count w + (kc2.map BankEntry.kc).count w + (kc3.map BankEntry.kc).count w +
      (kc4.map BankEntry.kc).count w + (kc5.map BankEntry.kc).count w + pool6.count w = pool.count w := fun w => by
    have _o1 := hp5_c w; have _o2 := ha6a.2 w; have _o3 := ha6b.2 w; simp only [List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega
  have hCX6 := (ProgStat.CX (a := y3_0) (b := c6_0)
    (hctx.mem_of_count_le fun w => by simp only [List.count_append]; clear * -; omega)
    (hctx.mem_of_count_le fun w => by have _o1 := hp6_c w; simp only [List.count_append]; clear * - _o1; omega)
    (hctx.ne_of_count_le fun w => by have _o1 := hp6_c w; simp only [List.count_append, count_cons_eq, List.count_nil] at _o1 ⊢; clear * - _o1; omega)).toLe
  set c6 := c6_0 :: c6_1 :: I.r6Hi
  have hc6_l : c6.length = 128 := by simp [c6, hr6_l]
  have hA6_l : (slice I.c5Hi 63 128 ++ [k5]).length = 66 := by simp [slice_length_of_le I.c5Hi 63 128 (by omega)]
  have hP6 := addKBC_stat (slice I.c5Hi 63 128 ++ [k5]) c6 none (some ov512) pool6
    (hctx.of_count_le fun w => by
      have _o1 := hIw w; have _o2 := hp6_c w; have _o3 := count_slice_le I.c5Hi 63 128 w
      ; simp only [c6, optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega)
    (by rw [hA6_l, hc6_l, Option.isSome_none, Option.isSome_some, hp6_l, hs6]; exact ok6)
  rcases h6e : addKBC (slice I.c5Hi 63 128 ++ [k5]) c6 none (some ov512) pool6 with ⟨p6, kc6, pool7⟩
  rw [h6e, hA6_l, hc6_l, Option.isSome_none, Option.isSome_some, hp6_l, hs6] at hP6; dsimp only at hP6 ⊢
  refine ⟨(((((hP1.append hP2.1).append (hP3a.1.append hP3b)).append hP4.1).append (hP5a.1.append hP5b)).append hCX6).append hP6.1.toLe,
    by simp only [cascadeStateShapeC, hP2.2.1, hP3a.2.1, hP4.2.1, hP5a.2.1, hP6.2.1],
    hP6.2.2.1, rfl, fun w => ?_⟩
  have := hp6_c w; have := hP6.2.2.2 w
  simp only [cascadeExtraWiresC, keptWires, List.count_append, count_cons_eq, List.count_nil] at *; omega

theorem toom4CascadeRevC_stat {U : List Wire} (V : Nat) (y3_0 : Wire) (I : InterpRegs)
    (C : CascadeStateC) (pool : Pool)
    (hctx : CtxOK U ([y3_0] ++ W4_Toom4_Square.interpRegsWires I ++ cascadeExtraWiresC C ++ pool))
    (hI : InterpRegsLenR34 I) (hc6 : C.c6 = C.c6_0 :: C.c6_1 :: I.r6Hi)
    (hok : (toom4CascadeRevCCnt (cascadeStateShapeC C) pool.length).1 = true) :
    ProgStatLe U (toom4CascadeRevC V y3_0 I C pool).1
      (toom4CascadeRevCCnt (cascadeStateShapeC C) pool.length).2.1 ∧
    (toom4CascadeRevC V y3_0 I C pool).2.length =
      (toom4CascadeRevCCnt (cascadeStateShapeC C) pool.length).2.2 ∧
    ∀ w, (toom4CascadeRevC V y3_0 I C pool).2.count w = (cascadeExtraWiresC C).count w + pool.count w := by
  unfold toom4CascadeRevCCnt at hok ⊢
  dsimp only [cascadeStateShapeC] at hok ⊢
  obtain ⟨_r, hs6⟩ : ∃ z, addKBCRevCout0TCnt 66 128 (C.kc6.map fun e => (e.pos, e.bsz)) false pool.length = z := ⟨_, rfl⟩; rw [hs6] at hok ⊢; rcases _r with ⟨ok6, c6, av1⟩; dsimp only at hok ⊢
  obtain ⟨_r, hs5⟩ : ∃ z, addKBCMappedRevCout0TCnt 128 (C.kc5.map fun e => (e.pos, e.bsz)) false (av1 + 3) = z := ⟨_, rfl⟩; rw [hs5] at hok ⊢; rcases _r with ⟨ok5, c5, av3a⟩; dsimp only at hok ⊢
  obtain ⟨_r, hs4⟩ : ∃ z, rsubKBCMappedRevCnt 131 (C.kc4.map fun e => (e.pos, e.bsz)) (av3a + 1) = z := ⟨_, rfl⟩; rw [hs4] at hok ⊢; rcases _r with ⟨ok4, c4, av4⟩; dsimp only at hok ⊢
  obtain ⟨_r, hs3⟩ : ∃ z, addKBCMappedRevCout0TCnt 130 (C.kc3.map fun e => (e.pos, e.bsz)) false av4 = z := ⟨_, rfl⟩; rw [hs3] at hok ⊢; rcases _r with ⟨ok3, c3, av5a⟩; dsimp only at hok ⊢
  obtain ⟨_r, hs2⟩ : ∃ z, addKBCMappedRevCout0TCnt 130 (C.kc2.map fun e => (e.pos, e.bsz)) true (av5a + 1) = z := ⟨_, rfl⟩; rw [hs2] at hok ⊢; rcases _r with ⟨ok2, c2, av6a⟩; dsimp only at hok ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨ok6, ok5⟩, ok4⟩, ok3⟩, ok2⟩, ok1⟩ := hok
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  have hc6_l : C.c6.length = 128 := by rw [hc6]; simp [hr6_l]
  have hIw : ∀ w, (W4_Toom4_Square.interpRegsWires I).count w =
      I.r0Hi.count w + I.c1Hi.count w + I.c2.count w + I.c3.count w + I.c4.count w + I.c5Hi.count w + I.r6Hi.count w := fun w => by
    simp only [W4_Toom4_Square.interpRegsWires, List.count_append]
  have hCw : ∀ w, (cascadeExtraWiresC C).count w =
      [C.k1].count w + [C.k2].count w + [C.k3].count w + [C.k5].count w + [C.ov512].count w +
      [C.c6_0].count w + [C.c6_1].count w + (C.kc2.map BankEntry.kc).count w + (C.kc3.map BankEntry.kc).count w +
      (C.kc4.map BankEntry.kc).count w + (C.kc5.map BankEntry.kc).count w + (C.kc6.map BankEntry.kc).count w := fun w => by
    simp only [cascadeExtraWiresC, keptWires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega
  unfold toom4CascadeRevC; dsimp only
  set k4 := (I.c4.drop 130).headD 0
  have hk4_le : ∀ w, [k4].count w ≤ I.c4.count w := fun w => count_drop_headD_le (l := I.c4) (k := 130) (by omega) w
  -- R6
  have hA6_l : (slice I.c5Hi 63 128 ++ [C.k5]).length = 66 := by simp [slice_length_of_le I.c5Hi 63 128 (by omega)]
  have hP6 := addKBCRevCout0T_stat (slice I.c5Hi 63 128 ++ [C.k5]) C.c6 C.kc6 none C.ov512 pool
    (hctx.of_count_le fun w => by
      have _o1 := hIw w; have _o2 := hCw w; have _o3 := count_slice_le I.c5Hi 63 128 w
      ; simp only [hc6, optL_none, W4_Toom4_Square.optL_none, List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega)
    (by rw [hA6_l, hc6_l, Option.isSome_none, hs6]; exact ok6)
  rcases h6e : addKBCRevCout0T (slice I.c5Hi 63 128 ++ [C.k5]) C.c6 C.kc6 none C.ov512 pool with ⟨p6, pool1⟩
  rw [h6e, hA6_l, hc6_l, Option.isSome_none, hs6] at hP6; dsimp only at hP6 ⊢
  have hr2 := release_spec [C.c6_0, C.c6_1, C.ov512] pool1
  set pool2 := release [C.c6_0, C.c6_1, C.ov512] pool1
  have hp2_l : pool2.length = av1 + 3 := by rw [hr2.1, hP6.2.1]; simp; omega
  have hp2_c : ∀ w, pool2.count w = [C.c6_0].count w + [C.c6_1].count w + [C.ov512].count w +
      (C.kc6.map BankEntry.kc).count w + pool.count w := fun w => by
    have _o1 := hr2.2 w; have _o2 := hP6.2.2 w; simp only [List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hCX6 := (ProgStat.CX (a := y3_0) (b := C.c6_0)
    (hctx.mem_of_count_le fun w => by simp only [List.count_append]; clear * -; omega)
    (hctx.mem_of_count_le fun w => by have _o1 := hCw w; simp only [List.count_append]; clear * - _o1; omega)
    (hctx.ne_of_count_le fun w => by have _o1 := hCw w; simp only [List.count_append, count_cons_eq, List.count_nil] at _o1 ⊢; clear * - _o1; omega)).toLe
  -- R5
  set A5 := wireBits (slice I.c4 65 130) ++ affineBits 63 (casD5 V) k4
  have hP5a := addKBCMappedRevCout0T_stat A5 I.c5Hi C.kc5 none C.k5 pool2
    (hctx.of_count_le fun w => by have _o1 := hIw w; have _o2 := hCw w; have _o3 := hp2_c w; simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega)
    (fun w hw => hctx.sub w (by
      rw [mbitWires_append, mbitWires_wireBits, List.mem_append] at hw
      have := hIw w; have := count_slice_le I.c4 65 130 w; have := hk4_le w
      rcases hw with hw | hw
      · have := List.count_pos_iff.mpr hw; exact List.count_pos_iff.mp (by simp only [List.count_append]; omega)
      · have := mbitWires_affineBits_sub 63 (casD5 V) k4 w hw; subst this
        exact List.count_pos_iff.mp (by simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte, List.count_nil] at *; omega)))
    (fun w hw hm => by
      rw [mbitWires_append, mbitWires_wireBits, List.mem_append] at hw
      have hcnt := List.nodup_iff_count.mp hctx.nodup w; have := hIw w; have := hCw w; have := hp2_c w
      have := count_slice_le I.c4 65 130 w; have := hk4_le w; have := List.count_pos_iff.mpr hm
      simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at hcnt this
      rcases hw with hw | hw
      · have := List.count_pos_iff.mpr hw; omega
      · have := mbitWires_affineBits_sub 63 (casD5 V) k4 w hw; subst this
        simp only [count_cons_eq, beq_self_eq_true, ↓reduceIte, List.count_nil] at *; omega)
    (by omega) (Or.inr (wireBits_headD_isSome _ _ (by rw [slice_length_of_le I.c4 65 130 (by omega)]; decide)))
    (by rw [hc5_l, Option.isSome_none, hp2_l, hs5]; exact ok5)
  rcases h5e : addKBCMappedRevCout0T A5 I.c5Hi C.kc5 none C.k5 pool2 with ⟨p5a, pool3a⟩
  rw [h5e, hc5_l, Option.isSome_none, hp2_l, hs5] at hP5a; dsimp only at hP5a ⊢
  have hP5cx := optCX_stat (casD5 V == 2 ^ 63 - 1) k4 C.k5
    (hctx.mem_of_count_le fun w => by have _o1 := hIw w; have _o2 := hk4_le w; simp only [List.count_append]; clear * - _o1 _o2; omega)
    (hctx.mem_of_count_le fun w => by have _o1 := hCw w; simp only [List.count_append]; clear * - _o1; omega)
    (hctx.ne_of_count_le fun w => by have _o1 := hIw w; have _o2 := hk4_le w; have _o3 := hCw w; simp only [List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega)
  have hr3 := release1_spec C.k5 pool3a
  set pool3 := release1 C.k5 pool3a
  have hp3_l : pool3.length = av3a + 1 := by rw [hr3.1, hP5a.2.1]
  have hp3_c : ∀ w, pool3.count w = [C.k5].count w + [C.c6_0].count w + [C.c6_1].count w + [C.ov512].count w +
      (C.kc5.map BankEntry.kc).count w + (C.kc6.map BankEntry.kc).count w + pool.count w := fun w => by
    have _o1 := hr3.2 w; have _o2 := hP5a.2.2 w; have _o3 := hp2_c w; clear * - _o1 _o2 _o3; omega
  -- R4
  set A4 := wireBits (slice I.c3 64 130) ++ affineBits 65 (casD4 V) C.k3
  have hP4 := rsubKBCMappedRev_stat A4 I.c4 C.kc4 pool3
    (hctx.of_count_le fun w => by have _o1 := hIw w; have _o2 := hCw w; have _o3 := hp3_c w; simp only [List.count_append]; clear * - _o1 _o2 _o3; omega)
    (fun w hw => hctx.sub w (by
      rw [mbitWires_append, mbitWires_wireBits, List.mem_append] at hw
      have := hIw w; have := hCw w; have := count_slice_le I.c3 64 130 w
      rcases hw with hw | hw
      · have := List.count_pos_iff.mpr hw; exact List.count_pos_iff.mp (by simp only [List.count_append]; omega)
      · have := mbitWires_affineBits_sub 65 (casD4 V) C.k3 w hw; subst this
        exact List.count_pos_iff.mp (by simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte, List.count_nil] at *; omega)))
    (fun w hw hm => by
      rw [mbitWires_append, mbitWires_wireBits, List.mem_append] at hw
      have hcnt := List.nodup_iff_count.mp hctx.nodup w; have := hIw w; have := hCw w; have := hp3_c w
      have := count_slice_le I.c3 64 130 w; have := List.count_pos_iff.mpr hm
      simp only [List.count_append, List.count_nil] at hcnt this
      rcases hw with hw | hw
      · have := List.count_pos_iff.mpr hw; omega
      · have := mbitWires_affineBits_sub 65 (casD4 V) C.k3 w hw; subst this
        simp only [count_cons_eq, beq_self_eq_true, ↓reduceIte, List.count_nil] at *; omega)
    (by omega) (by rw [hc4_l, hp3_l, hs4]; exact ok4)
  rcases h4e : rsubKBCMappedRev A4 I.c4 C.kc4 pool3 with ⟨p4, pool4⟩
  rw [h4e, hc4_l, hp3_l, hs4] at hP4; dsimp only at hP4 ⊢
  have hp4_c : ∀ w, pool4.count w = [C.k5].count w + [C.c6_0].count w + [C.c6_1].count w + [C.ov512].count w +
      (C.kc4.map BankEntry.kc).count w + (C.kc5.map BankEntry.kc).count w + (C.kc6.map BankEntry.kc).count w + pool.count w := fun w => by
    have _o1 := hP4.2.2 w; have _o2 := hp3_c w; clear * - _o1 _o2; omega
  -- R3
  set A3 := wireBits (slice I.c2 64 130) ++ affineBits 64 (casD3 V) C.k2
  have hP3a := addKBCMappedRevCout0T_stat A3 I.c3 C.kc3 none C.k3 pool4
    (hctx.of_count_le fun w => by have _o1 := hIw w; have _o2 := hCw w; have _o3 := hp4_c w; simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega)
    (fun w hw => hctx.sub w (by
      rw [mbitWires_append, mbitWires_wireBits, List.mem_append] at hw
      have := hIw w; have := hCw w; have := count_slice_le I.c2 64 130 w
      rcases hw with hw | hw
      · have := List.count_pos_iff.mpr hw; exact List.count_pos_iff.mp (by simp only [List.count_append]; omega)
      · have := mbitWires_affineBits_sub 64 (casD3 V) C.k2 w hw; subst this
        exact List.count_pos_iff.mp (by simp only [List.count_append, count_cons_eq, beq_self_eq_true, ↓reduceIte, List.count_nil] at *; omega)))
    (fun w hw hm => by
      rw [mbitWires_append, mbitWires_wireBits, List.mem_append] at hw
      have hcnt := List.nodup_iff_count.mp hctx.nodup w; have := hIw w; have := hCw w; have := hp4_c w
      have := count_slice_le I.c2 64 130 w; have := List.count_pos_iff.mpr hm
      simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at hcnt this
      rcases hw with hw | hw
      · have := List.count_pos_iff.mpr hw; omega
      · have := mbitWires_affineBits_sub 64 (casD3 V) C.k2 w hw; subst this
        simp only [count_cons_eq, beq_self_eq_true, ↓reduceIte, List.count_nil] at *; omega)
    (by omega) (Or.inr (wireBits_headD_isSome _ _ (by rw [slice_length_of_le I.c2 64 130 (by omega)]; decide)))
    (by rw [hc3_l, Option.isSome_none, hP4.2.1, hs3]; exact ok3)
  rcases h3e : addKBCMappedRevCout0T A3 I.c3 C.kc3 none C.k3 pool4 with ⟨p3a, pool5a⟩
  rw [h3e, hc3_l, Option.isSome_none, hP4.2.1, hs3] at hP3a; dsimp only at hP3a ⊢
  have hP3cx := optCX_stat (casD3 V == 2 ^ 64 - 1) C.k2 C.k3
    (hctx.mem_of_count_le fun w => by have _o1 := hCw w; simp only [List.count_append]; clear * - _o1; omega)
    (hctx.mem_of_count_le fun w => by have _o1 := hCw w; simp only [List.count_append]; clear * - _o1; omega)
    (hctx.ne_of_count_le fun w => by have _o1 := hCw w; simp only [List.count_append, count_cons_eq, List.count_nil] at _o1 ⊢; clear * - _o1; omega)
  have hr5 := release1_spec C.k3 pool5a
  set pool5 := release1 C.k3 pool5a
  have hp5_l : pool5.length = av5a + 1 := by rw [hr5.1, hP3a.2.1]
  have hp5_c : ∀ w, pool5.count w = [C.k3].count w + [C.k5].count w + [C.c6_0].count w + [C.c6_1].count w + [C.ov512].count w +
      (C.kc3.map BankEntry.kc).count w + (C.kc4.map BankEntry.kc).count w + (C.kc5.map BankEntry.kc).count w +
      (C.kc6.map BankEntry.kc).count w + pool.count w := fun w => by
    have _o1 := hr5.2 w; have _o2 := hP3a.2.2 w; have _o3 := hp4_c w; clear * - _o1 _o2 _o3; omega
  -- R2
  set A2 := wireBits (slice I.c1Hi 63 128) ++ constBits 65 (casD2 V)
  have hP2 := addKBCMappedRevCout0T_stat A2 I.c2 C.kc2 (some C.k1) C.k2 pool5
    (hctx.of_count_le fun w => by have _o1 := hIw w; have _o2 := hCw w; have _o3 := hp5_c w; simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega)
    (fun w hw => hctx.sub w (by
      rw [show mbitWires A2 = slice I.c1Hi 63 128 by simp [A2, mbitWires_append, mbitWires_wireBits, mbitWires_constBits]] at hw
      have := hIw w; have := count_slice_le I.c1Hi 63 128 w; have := List.count_pos_iff.mpr hw
      exact List.count_pos_iff.mp (by simp only [List.count_append]; omega)))
    (fun w hw hm => by
      rw [show mbitWires A2 = slice I.c1Hi 63 128 by simp [A2, mbitWires_append, mbitWires_wireBits, mbitWires_constBits]] at hw
      have hcnt := List.nodup_iff_count.mp hctx.nodup w; have := hIw w; have := hCw w; have := hp5_c w
      have := count_slice_le I.c1Hi 63 128 w; have := List.count_pos_iff.mpr hw; have := List.count_pos_iff.mpr hm
      simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, List.count_nil] at hcnt this; omega)
    (by omega) (Or.inl rfl) (by rw [hc2_l, Option.isSome_some, hp5_l, hs2]; exact ok2)
  rcases h2e : addKBCMappedRevCout0T A2 I.c2 C.kc2 (some C.k1) C.k2 pool5 with ⟨p2, pool6a⟩
  rw [h2e, hc2_l, Option.isSome_some, hp5_l, hs2] at hP2; dsimp only at hP2 ⊢
  have hr6 := release1_spec C.k2 pool6a
  set pool6 := release1 C.k2 pool6a
  have hp6_l : pool6.length = av6a + 1 := by rw [hr6.1, hP2.2.1]
  have hp6_c : ∀ w, pool6.count w = [C.k2].count w + [C.k3].count w + [C.k5].count w + [C.c6_0].count w + [C.c6_1].count w + [C.ov512].count w +
      (C.kc2.map BankEntry.kc).count w + (C.kc3.map BankEntry.kc).count w + (C.kc4.map BankEntry.kc).count w +
      (C.kc5.map BankEntry.kc).count w + (C.kc6.map BankEntry.kc).count w + pool.count w := fun w => by
    have _o1 := hr6.2 w; have _o2 := hP2.2.2 w; have _o3 := hp5_c w; clear * - _o1 _o2 _o3; omega
  -- R1
  have ha62 := alloc_spec 62 pool6 (by rw [hp6_l]; exact ok1)
  rcases h1a : alloc 62 pool6 with ⟨cs62, pool6b⟩; rw [h1a] at ha62; dsimp only at ha62 ⊢; clear h1a
  have hs1a_l : (slice I.r0Hi 62 125).length = 63 := slice_length_of_le I.r0Hi 62 125 (by omega)
  have hs1b_l : (slice I.c1Hi 0 63).length = 63 := slice_length_of_le I.c1Hi 0 63 (by omega)
  have hP1 := (subGidneyCout0T_stat (slice I.r0Hi 62 125) (slice I.c1Hi 0 63) cs62 none C.k1
    (hctx.of_count_le fun w => by
      have _o1 := hIw w; have _o2 := hCw w; have _o3 := hp6_c w; have _o4 := ha62.2.2 w
      have _o5 := count_slice_le I.r0Hi 62 125 w; have _o6 := count_slice_le I.c1Hi 0 63 w
      ; simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6; omega)
    (by rw [hs1b_l, ha62.1])).toLe
  rw [hs1a_l, hs1b_l, Option.isSome_none] at hP1
  have hr7a := release_spec cs62 pool6b
  have hr7b := release1_spec C.k1 (release cs62 pool6b)
  have hp5_stat : ProgStatLe U ((if casD5 V == 2 ^ 63 - 1 then [.CX k4 C.k5] else []) ++ p5a) (c5.add ⟨0, 0, 1⟩) :=
    (hP5cx.append hP5a.1).of_sl_le (by simp [Counts.add]) (by simp [Counts.add]) (by simp [Counts.add]; omega)
  have hp3_stat : ProgStatLe U ((if casD3 V == 2 ^ 64 - 1 then [.CX C.k2 C.k3] else []) ++ p3a) (c3.add ⟨0, 0, 1⟩) :=
    (hP3cx.append hP3a.1).of_sl_le (by simp [Counts.add]) (by simp [Counts.add]) (by simp [Counts.add]; omega)
  refine ⟨(((((hP6.1.toLe.append hCX6).append hp5_stat).append hP4.1).append hp3_stat).append hP2.1).append hP1,
    by rw [hr7b.1, hr7a.1, ha62.1, ha62.2.1, hp6_l]; omega, fun w => ?_⟩
  have := hr7b.2 w; have := hr7a.2 w; have := ha62.2.2 w; have := hp6_c w; have := hCw w; omega

end ECDSAAdd.Entrant.OptSquareCFull
end Consolidated_OptSquareCFull_CascadeC


-- ===== Section 3B: `Opt0T` (Pure-Algebraic 0-T Measurement Uncomputation Upgrades, `-16 T, +16 M`) =====

