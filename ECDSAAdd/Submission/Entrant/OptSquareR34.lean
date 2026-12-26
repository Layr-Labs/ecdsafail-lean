import ECDSAAdd.Submission.Entrant.MainT4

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
      have := hp.2.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : w1 ∈ [w1]) hm
  have hBv1 : regValue B s1.basis = regValue B s.basis :=
    regValue_congr B _ _ fun w hw => h1.2.2 w (fun he => hw1_not (by subst he; exact List.mem_append_left _ hw))
  have hA1 : regValue (w1 :: z1 :: z2 :: r0Hi) s1.basis = iv_c0 y0r := by
    have hnd_s : (w1 :: z1 :: z2 :: r0Hi).Nodup := nodup_of_count_le_local hnd fun u => by simp only [List.count_append, List.count_cons]; omega
    rw [List.nodup_cons] at hnd_s
    have hz1' : s1.basis z1 = false := by rw [h1.2.2 z1 (fun he => hnd_s.1 (by subst he; simp)), hz1]
    have hz2' : s1.basis z2 = false := by rw [h1.2.2 z2 (fun he => hnd_s.1 (by subst he; simp)), hz2]
    have hr0' : regValue r0Hi s1.basis = (y0r * y0r + y0r) / 2 :=
      (regValue_congr r0Hi _ _ fun w hw => h1.2.2 w (fun he => hnd_s.1 (by subst he; simp [hw]))).trans hr0
    exact regValue_r0_full_r34 hy0r (by rw [h1.2.1, hw1]; rfl) hz1' hz2' hr0'
  have hp1_0 : AllZero pool s1.basis := fun w hw => by
    rw [h1.2.2 w (fun he => by rw [he] at hw; exact W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) (by simp : w1 ∈ [w1]) hw)]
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
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) (by simp : w1 ∈ [w1]) hm
  have hBv1 : regValue B s1.basis = regValue B s.basis :=
    regValue_congr B _ _ fun w hw => h1.2.2 w (fun he => hw1_not (by subst he; exact List.mem_append_left _ hw))
  have hA1 : regValue (w1 :: z1 :: z2 :: r0Hi) s1.basis = iv_c0 y0r := by
    have hnd_s : (w1 :: z1 :: z2 :: r0Hi).Nodup := nodup_of_count_le_local hnd fun u => by simp only [List.count_append, List.count_cons]; omega
    rw [List.nodup_cons] at hnd_s
    exact regValue_r0_full_r34 hy0r (by rw [h1.2.1, hw1]; rfl)
      (by rw [h1.2.2 z1 (fun he => hnd_s.1 (by subst he; simp)), hz1])
      (by rw [h1.2.2 z2 (fun he => hnd_s.1 (by subst he; simp)), hz2])
      ((regValue_congr r0Hi _ _ fun w hw => h1.2.2 w (fun he => hnd_s.1 (by subst he; simp [hw]))).trans hr0)
  have hp1_0 : AllZero pool s1.basis := fun w hw => by
    rw [h1.2.2 w (fun he => by rw [he] at hw; exact W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) (by simp : w1 ∈ [w1]) hw)]; exact hp0 w hw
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
    have := hg1.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  obtain ⟨hv_r2_1, hp1_0⟩ := grow_val_allZero he_r2_1 (by omega) hp0_0
  have hk1_01 : k01.length ≤ 1 := by
    have := rsubKBC_kept_le_one r1 r2_1 p1 (by omega) (by omega) (by omega)
    rw [h01] at this; exact this
  have ho01 := rsubKBC_spec r1 r2_1 p1
    (nodup_of_count_le_local hnd fun w => by have := hC_p1 w; simp only [List.count_append]; omega)
    (by omega) (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega)) s0 m01 hp1_0
  rw [h01] at ho01; dsimp only at ho01
  generalize hs1e : run q01 m01 s0 = s1 at *
  have hpl_p2 : p2.length + k01.length + 2 = p0.length := by
    have := perm_len_k_r34 ho01.2.2.2.2.2.1; omega
  have hC_p2 : ∀ w, r2_1.count w + (keptWires k01).count w + p2.count w = r2.count w + p0.count w := fun w => by
    have := hC_p1 w; have := ho01.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p1
  have hs1_r2_1 : regValue r2_1 s1.basis = 2 ^ 1 * iv_S1 y0r y1 y2 y3 := by
    rw [ho01.2.1, hl_r2_1, regValue_congr r1 _ _ (fun _ _ => rfl), hv1, hv_r2_1, hv2]; exact F.f01
  have hrs1 := rshiftRelease_perm r2_1 1 p2 (by omega); rw [he_r2_2] at hrs1; dsimp only at hrs1
  have hl_r2_2 : r2_2.length = 131 := by omega
  have hpl_p3 : p3.length = p2.length + 1 := by omega
  have hC_p3 : ∀ w, r2_2.count w + (keptWires k01).count w + p3.count w = r2.count w + p0.count w := fun w => by
    have := hC_p2 w; have := hrs1.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  obtain ⟨hvr_r2_2, hs1_p3_0⟩ := rshiftRelease_val_allZero he_r2_2
    (by rw [hs1_r2_1]; exact (W4_Toom4_L2.l2_rsh 1 _).1)
    (allZero_sub_r34 (fun w => by have := ho01.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hp1_0
      |> fun h => allZero_frame_r34 ho01.2.2.2.2.2.2 (fun w hw hm =>
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := ho01.2.2.2.2.2.1.count_eq (a := u); have := hC_p2 u; simp only [List.count_append] at *; omega) hw hm) h)
  have hs1_r2_2 : regValue r2_2 s1.basis = iv_S1 y0r y1 y2 y3 := by
    rw [hvr_r2_2, hs1_r2_1]; exact (W4_Toom4_L2.l2_rsh 1 _).2
  have hdisj1 : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r1 ++ r3 ++ r4 ++ r5 ++ r0Hi ++ r6Hi ++ [y3_0]).count w) →
      ∀ q ∈ sub, s1.basis q = s0.basis q := fun sub hle q hq =>
    ho01.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := ho01.2.2.2.2.2.1.count_eq (a := u); have := hC_p2 u
      simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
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
    simp only [r4_2s, r4_133, r4_0, s4w, List.count_cons, List.count_append, List.count_nil]; omega
  have hrel4 := release1_perm r4_2 p3; rw [hrp4] at hrel4
  have hpl_p4 : p4.length = p3.length + 1 := by omega
  have hC_p4 : ∀ w, r2_2.count w + (keptWires k01).count w + p4.count w =
      [r4_2].count w + r2.count w + p0.count w := fun w => by
    have := hC_p3 w; have := hrel4.2.count_eq (a := w); simp only [List.count_cons, List.count_nil] at *; omega
  clear hC_p3
  have hs1_r4_2 : s1.basis r4_2 = false := by
    rw [hdisj1 r4 (fun u => by simp only [List.count_append]; omega) r4_2 (headD_drop_mem r4 2 (by omega))]
    exact hv4.2.1
  have hs1_p4_0 : AllZero p4 s1.basis := allZero_release1_r34 hrp4 hs1_r4_2 hs1_p3_0
  have hk1_02 : k02.length ≤ 1 := by
    have := subKBC_kept_le_one r3_133 r4_133 none none p4 (by omega) (by omega) (by omega)
    rw [h02] at this; exact this
  have hnd02 : (r3_133 ++ r4_133 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p4).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC_p4 w; have := hr4_cnt w; have := W4_Toom4_Square.count_drop_le r3 3 w
      simp only [W4_Toom4_Sem.optL, r4_133, r3_133, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho02 := subKBC_spec r3_133 r4_133 none none p4 hnd02 (by omega) (by omega)
    (le_kbcCap_of_le_two_mul (by omega)) s1 m02 hs1_p4_0
  rw [h02] at ho02; dsimp only at ho02
  generalize hs2e : run q02 m02 s1 = s2 at *
  have hpl_p5 : p5.length + k02.length = p2.length + 2 := by
    have := perm_len_k_r34 ho02.2.2.2.2.2.1; omega
  have hC_p5 : ∀ w, r2_2.count w + r4_2s.count w + (keptWires k01).count w + (keptWires k02).count w + p5.count w =
      r2.count w + r4.count w + p0.count w := fun w => by
    have := hC_p4 w; have := hr4_cnt w; have := hr4_2s_cnt w; have := ho02.2.2.2.2.2.1.count_eq (a := w)
    simp only [r4_133, List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p4
  have hs1_r3_val : regValue r3_133 s1.basis = ivR34_nr3 y0r y1 y2 y3 :=
    (regValue_congr r3_133 _ _ fun q hq => hdisj1 r3 (fun u => by simp only [List.count_append]; omega) q (List.mem_of_mem_drop hq)).trans hv3.2.2.2
  have hs1_r4_val : regValue r4_133 s1.basis = ivR34_nr4 y0r y1 y2 y3 := by
    have hv4_s1 : NegR4Val y0r y1 y2 y3 r4 s1.basis :=
      ⟨(hdisj1 r4 (fun u => by simp only [List.count_append]; omega) _ (headD_drop_mem r4 0 (by omega))).trans hv4.1,
       hs1_r4_2,
       by rw [regValue_congr (r4.drop 3) _ _ (fun q hq => hdisj1 r4 (fun u => by simp only [List.count_append]; omega) q (List.mem_of_mem_drop hq)),
              hdisj1 r4 (fun u => by simp only [List.count_append]; omega) _ (headD_drop_mem r4 1 (by omega))]; exact hv4.2.2⟩
    exact neg_r4_133_val hy0r hy1 hy2 hy3 hr4 hv4_s1
  have hfr2_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r1 ++ r2_2 ++ r3 ++ [r4_0] ++ r5 ++ keptWires k01).count w) →
      ∀ q ∈ sub, s2.basis q = s1.basis q := fun sub hle q hq =>
    ho02.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p5 u; have := ho02.2.2.2.2.2.1.count_eq (a := u); have := hr4_2s_cnt u
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  have hs2_r4_0 : s2.basis r4_0 = false := by
    rw [hfr2_not [r4_0] (fun u => by simp only [List.count_append]; omega) r4_0 (by simp),
        hdisj1 r4 (fun u => by simp only [List.count_append]; omega) r4_0 (headD_drop_mem r4 0 (by omega))]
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
        have := hC_p5 u; have := hr4_2s_cnt u; have := ho02.2.2.2.2.2.1.count_eq (a := u)
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hw hm)
      (allZero_sub_r34 (fun w => by have := ho02.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs1_p4_0)
  have hfr2_r1 : ∀ q ∈ r1, s2.basis q = s0.basis q := fun q hq =>
    (hfr2_not r1 (fun u => by simp only [List.count_append]; omega) q hq).trans
      (hdisj1 r1 (fun u => by simp only [List.count_append]; omega) q hq)
  have hfr2_r0 : ∀ q ∈ r0Hi, s2.basis q = s0.basis q := fun q hq =>
    (hfr2_not r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
      (hdisj1 r0Hi (fun u => by simp only [List.count_append]; omega) q hq)
  have hfr2_r3 : ∀ q ∈ r3, s2.basis q = s0.basis q := fun q hq =>
    (hfr2_not r3 (fun u => by simp only [List.count_append]; omega) q hq).trans
      (hdisj1 r3 (fun u => by simp only [List.count_append]; omega) q hq)
  have hfr2_r5 : ∀ q ∈ r5, s2.basis q = s0.basis q := fun q hq =>
    (hfr2_not r5 (fun u => by simp only [List.count_append]; omega) q hq).trans
      (hdisj1 r5 (fun u => by simp only [List.count_append]; omega) q hq)
  have hfr2_r6 : ∀ q ∈ r6Hi, s2.basis q = s0.basis q := fun q hq =>
    (hfr2_not r6Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
      (hdisj1 r6Hi (fun u => by simp only [List.count_append]; omega) q hq)
  have hs2_y3 : (s2.basis y3_0).toNat = y3 % 2 := by
    rw [hfr2_not [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp),
        hdisj1 [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp), hy3_0]
  have hs2_r2_2 : regValue r2_2 s2.basis = iv_S1 y0r y1 y2 y3 :=
    (regValue_congr r2_2 _ _ (hfr2_not r2_2 (fun u => by simp only [List.count_append]; omega))).trans hs1_r2_2
  have hs2_k01 : RsubKbcKept (iv_r1 y0r y1 y2 y3) (iv_r2 y0r y1 y2 y3) k01 s2.basis :=
    hs1_k01.congr (hfr2_not (keptWires k01) (fun u => by simp only [List.count_append]; omega))
  -- Op 03
  have ha3p := alloc3_perm p5 (by omega); rw [ha03] at ha3p; dsimp only at ha3p
  have hC_p7 : ∀ w, r2_2.count w + r4_2s.count w + (keptWires k01).count w + (keptWires k02).count w +
      [w1, z1, z2].count w + p7.count w = r2.count w + r4.count w + p0.count w := fun w => by
    have := hC_p5 w; have := ha3p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p5
  have hs2_w1z : AllZero [w1, z1, z2] s2.basis :=
    allZero_sub_r34 (fun w => by have := ha3p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hs2_p5_0
  have hs2_p7_0 : AllZero p7 s2.basis :=
    allZero_sub_r34 (fun w => by have := ha3p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hs2_p5_0
  have hk1_03 : k03.length ≤ 1 := by
    have := subKBC_kept_le_one (w1 :: z1 :: z2 :: r0Hi) r1 none none p7 (by omega) (by omega) (by omega)
    rw [h03] at this; exact this
  have hnd03 : (w1 :: z1 :: z2 :: r0Hi ++ r1 ++ p7).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC_p7 w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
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
    have := hC_p7 w; have := ho03.2.2.2.2.1.count_eq (a := w); have := hrel9.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p7
  have hs3_r1 : regValue r1 s3.basis = W4_Toom4_L2.ivL2_a3 y0r y1 y2 y3 := by
    rw [ho03.2.1, hr1, regValue_congr r1 _ _ hfr2_r1, hv1]; exact F.f03
  have hs3_k03 : SubKbcKept (iv_c0 y0r) (iv_r1 y0r y1 y2 y3) false k03 s3.basis := by
    simpa [regValue_congr r1 _ _ hfr2_r1, hv1] using ho03.2.2.1
  have hs3_p9_0 : AllZero p9 s3.basis :=
    allZero_release_r34 hrp9
      (fun w hw => (ho03.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p9 u; have := hrel9.2.count_eq (a := u); have := ho03.2.2.2.2.1.count_eq (a := u)
        simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans (hs2_w1z w hw))
      (allZero_frame_r34 ho03.2.2.2.2.2 (fun w hw hm =>
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p9 u; have := hrel9.2.count_eq (a := u)
          simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw hm)
        (allZero_sub_r34 (fun w => by have := ho03.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs2_p7_0))
  have hfr3_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r2_2 ++ r3 ++ r4_2s ++ r5 ++ keptWires k01 ++ keptWires k02).count w) →
      ∀ q ∈ sub, s3.basis q = s2.basis q := fun sub hle q hq =>
    ho03.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p9 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  -- Op 04
  have ha4p := alloc1_perm p9 (by omega); rw [ha04] at ha4p; dsimp only at ha4p
  have hs3_z3 : s3.basis z3 = false := hs3_p9_0 z3 (ha4p.2.subset (by simp))
  have hs3_p10_0 : AllZero p10 s3.basis := fun w hw => hs3_p9_0 w (ha4p.2.subset (by simp [hw]))
  have hC_p10 : ∀ w, r2_2.count w + r4_2s.count w + (keptWires k01).count w + (keptWires k02).count w +
      (keptWires k03).count w + [z3].count w + p10.count w = r2.count w + r4.count w + p0.count w := fun w => by
    have := hC_p9 w; have := ha4p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p9
  have hk1_04 : k04.length ≤ 1 := by
    have := subKBC_kept_le_one (y3_0 :: z3 :: r6Hi) r1 none none p10 (by omega) (by omega) (by omega)
    rw [h04] at this; exact this
  have hnd04 : (y3_0 :: z3 :: r6Hi ++ r1 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p10).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC_p10 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho04 := subKBC_spec (y3_0 :: z3 :: r6Hi) r1 none none p10 hnd04 (by omega) (by simp; omega)
    (le_kbcCap_of_le_two_mul (by omega)) s3 m04 hs3_p10_0
  rw [h04] at ho04; dsimp only at ho04
  generalize hs4e : run q04 m04 s3 = s4 at *
  have hs3_c6 : regValue (y3_0 :: z3 :: r6Hi) s3.basis = iv_c6 y3 := by
    rw [regValue_cons_eq, regValue_cons_eq, hfr3_not [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp), hs2_y3,
        hs3_z3, Bool.toNat_false, Nat.zero_add,
        regValue_congr r6Hi _ _ (fun q hq => (hfr3_not r6Hi (fun u => by simp only [List.count_append]; omega) q hq).trans (hfr2_r6 q hq)), hv6]
    exact c6_val_eq y3
  have hrel12 := release1_perm z3 p11; rw [hrp12] at hrel12
  have hpl_p11 : p11.length + k04.length = p8.length + 2 := by
    have := perm_len_k_r34 ho04.2.2.2.2.2.1; omega
  have hC_p12 : ∀ w, r2_2.count w + r4_2s.count w + (keptWires k01).count w + (keptWires k02).count w +
      (keptWires k03).count w + (keptWires k04).count w + p12.count w = r2.count w + r4.count w + p0.count w := fun w => by
    have := hC_p10 w; have := ho04.2.2.2.2.2.1.count_eq (a := w); have := hrel12.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p10
  have hs4_r1 : regValue r1 s4.basis = W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3 := by
    rw [ho04.2.1, hr1, hs3_r1, hs3_c6, optBit_none, Bool.toNat_false, Nat.add_zero]; exact F.f04
  have hs4_k04 : SubKbcKept (iv_c6 y3) (W4_Toom4_L2.ivL2_a3 y0r y1 y2 y3) false k04 s4.basis := by
    simpa [hs3_c6, hs3_r1, optBit_none] using ho04.2.2.2.1
  have hs4_p12_0 : AllZero p12 s4.basis :=
    allZero_release1_r34 hrp12
      ((ho04.2.2.2.2.2.2 z3 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p12 u; have := hrel12.2.count_eq (a := u); have := ho04.2.2.2.2.2.1.count_eq (a := u)
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : z3 ∈ [z3]))).trans hs3_z3)
      (allZero_frame_r34 ho04.2.2.2.2.2.2 (fun w hw hm =>
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p12 u; have := hrel12.2.count_eq (a := u)
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hw hm)
        (allZero_sub_r34 (fun w => by have := ho04.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs3_p10_0))
  have hfr4_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r2_2 ++ r3 ++ r4_2s ++ r5 ++ keptWires k01 ++ keptWires k02).count w) →
      ∀ q ∈ sub, s4.basis q = s2.basis q := fun sub hle q hq =>
    (ho04.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p12 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
      (hfr3_not sub hle q hq)
  -- Op 05
  have hk1_05 : k05.length ≤ 1 := by
    have := subKBC_kept_le_one r1 (r5.drop 4) none none p12 (by simp [hr5]) (by omega) (by simp [hr5]; omega)
    rw [h05] at this; exact this
  have hnd05 : (r1 ++ r5.drop 4 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p12).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC_p12 w; have := W4_Toom4_Square.count_drop_le r5 4 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega
  have ho05 := subKBC_spec r1 (r5.drop 4) none none p12 hnd05 (by simp; omega) (by simp; omega)
    (le_kbcCap_of_le_two_mul (by simp; omega)) s4 m05 hs4_p12_0
  rw [h05] at ho05; dsimp only at ho05
  generalize hs5e : run q05 m05 s4 = s5 at *
  have hpl_p13 : p13.length + k05.length = p11.length + 1 := by
    have := perm_len_k_r34 ho05.2.2.2.2.2.1; omega
  have hC_p13 : ∀ w, r2_2.count w + r4_2s.count w + (keptWires k01).count w + (keptWires k02).count w +
      (keptWires k03).count w + (keptWires k04).count w + (keptWires k05).count w + p13.count w =
      r2.count w + r4.count w + p0.count w := fun w => by
    have := hC_p12 w; have := ho05.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p12
  have hs4_r5_v : regValue r5 s4.basis = iv_r5 y0r y1 y2 y3 :=
    (regValue_congr r5 _ _ (fun q hq => (hfr4_not r5 (fun u => by simp only [List.count_append]; omega) q hq).trans (hfr2_r5 q hq))).trans hv5
  have hs5_r5 : regValue r5 s5.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 := by
    rw [regValue_drop_take_split r5 4 s5.basis,
        regValue_congr (r5.take 4) _ _ (fun q hq => ho05.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p13 u; have := count_take_drop_eq r5 4 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)),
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
        have := hC_p13 u; have := W4_Toom4_Square.count_drop_le r5 4 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hw hm)
      (allZero_sub_r34 (fun w => by have := ho05.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs4_p12_0)
  have hfr5_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r1 ++ r2_2 ++ r3 ++ r4_2s ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04).count w) →
      ∀ q ∈ sub, s5.basis q = s4.basis q := fun sub hle q hq =>
    ho05.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p13 u; have := W4_Toom4_Square.count_drop_le r5 4 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)
  -- Op 06
  have hk1_06 : k06.length ≤ 1 := by
    have := subKBC_kept_le_one r2_2 r1 none none p13 (by omega) (by omega) (by omega)
    rw [h06] at this; exact this
  have hnd06 : (r2_2 ++ r1 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p13).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC_p13 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega
  have ho06 := subKBC_spec r2_2 r1 none none p13 hnd06 (by omega) (by omega)
    (le_kbcCap_of_le_two_mul (by omega)) s5 m06 hs5_p13_0
  rw [h06] at ho06; dsimp only at ho06
  generalize hs6e : run q06 m06 s5 = s6 at *
  have hpl_p14 : p14.length + k06.length = p13.length := by have := perm_len_k_r34 ho06.2.2.2.2.2.1; omega
  have hC_p14 : ∀ w, r2_2.count w + r4_2s.count w + (keptWires k01).count w + (keptWires k02).count w +
      (keptWires k03).count w + (keptWires k04).count w + (keptWires k05).count w +
      (keptWires k06).count w + p14.count w = r2.count w + r4.count w + p0.count w := fun w => by
    have := hC_p13 w; have := ho06.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p13
  have hs5_r1 : regValue r1 s5.basis = W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3 :=
    (regValue_congr r1 _ _ (hfr5_not r1 (fun u => by simp only [List.count_append]; omega))).trans hs4_r1
  have hs5_r2_2 : regValue r2_2 s5.basis = iv_S1 y0r y1 y2 y3 :=
    (regValue_congr r2_2 _ _ (fun q hq => (hfr5_not r2_2 (fun u => by simp only [List.count_append]; omega) q hq).trans (hfr4_not r2_2 (fun u => by simp only [List.count_append]; omega) q hq))).trans hs2_r2_2
  have hs6_r1 : regValue r1 s6.basis = W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3 := by
    rw [ho06.2.1, hr1, hs5_r1, hs5_r2_2, optBit_none, Bool.toNat_false, Nat.add_zero]; exact F.f06
  have hs6_k06 : SubKbcKept (iv_S1 y0r y1 y2 y3) (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) false k06 s6.basis := by
    simpa [hs5_r2_2, hs5_r1, optBit_none] using ho06.2.2.2.1
  have hs6_p14_0 : AllZero p14 s6.basis :=
    allZero_frame_r34 ho06.2.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p14 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hw hm)
      (allZero_sub_r34 (fun w => by have := ho06.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs5_p13_0)
  have hsh := shrinkTop_perm r1 1 p14 (by omega); rw [he_r1_1] at hsh; dsimp only at hsh
  have hl_r1_1 : r1_1.length = 131 := by omega
  have hpl_p15 : p15.length = p14.length + 1 := by omega
  obtain ⟨hvr_r1_1, hs6_p15_0⟩ := shrinkTop_val_allZero he_r1_1 (by omega)
    (by rw [hs6_r1, hr1]; exact F.l06) hs6_p14_0
  have hC_p15 : ∀ w, r1_1.count w + r2_2.count w + r3.count w + r4_2s.count w + r5.count w +
      (keptWires k01).count w + (keptWires k02).count w + (keptWires k03).count w +
      (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w + p15.count w =
      r1.count w + r2.count w + r3.count w + r4.count w + r5.count w + p0.count w := fun w => by
    have := hC_p14 w; have := hsh.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have hfr6_noR5 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r2_2 ++ r3 ++ r4_2s ++ keptWires k01 ++ keptWires k02).count w) →
      ∀ q ∈ sub, s6.basis q = s2.basis q := fun sub hle q hq =>
    (ho06.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p14 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)).trans
    ((hfr5_not sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq).trans
    (hfr4_not sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq))
  have hs6_r5 : regValue r5 s6.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 :=
    (regValue_congr r5 _ _ (fun q hq => ho06.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hC_p14 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq))).trans hs5_r5
  have hs6_k05 : SubKbcKept (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) (iv_r5 y0r y1 y2 y3 / 2 ^ 4) false k05 s6.basis :=
    hs5_k05.congr (fun q hq => ho06.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hC_p14 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq))
  have hfr6_all : ∀ q, q ∉ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ p0 → s6.basis q = s0.basis q := fun q hq => by
    have hq' : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ p0).count w) → q ∉ sub :=
      fun sub hle hm => hq (List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hm; have := hle q; omega))
    rw [ho06.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p14 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega)),
        ho05.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p14 u; have := ho06.2.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Square.count_drop_le r5 4 u
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega)),
        ho04.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p14 u; have := ho06.2.2.2.2.2.1.count_eq (a := u); have := ho05.2.2.2.2.2.1.count_eq (a := u)
          have := ha4p.2.count_eq (a := u); have := hrel12.2.count_eq (a := u)
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho03.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p14 u; have := ho06.2.2.2.2.2.1.count_eq (a := u); have := ho05.2.2.2.2.2.1.count_eq (a := u)
          have := ho04.2.2.2.2.2.1.count_eq (a := u); have := hrel12.2.count_eq (a := u); have := hrel9.2.count_eq (a := u)
          simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho02.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p14 u; have := ho06.2.2.2.2.2.1.count_eq (a := u); have := ho05.2.2.2.2.2.1.count_eq (a := u)
          have := ho04.2.2.2.2.2.1.count_eq (a := u); have := hrel12.2.count_eq (a := u); have := hrel9.2.count_eq (a := u)
          have := ho03.2.2.2.2.1.count_eq (a := u); have := hr4_cnt u; have := W4_Toom4_Square.count_drop_le r3 3 u
          have := hr4_2s_cnt u
          simp only [W4_Toom4_Sem.optL, r4_133, r3_133, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho01.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p14 u; have := ho06.2.2.2.2.2.1.count_eq (a := u); have := ho05.2.2.2.2.2.1.count_eq (a := u)
          have := ho04.2.2.2.2.2.1.count_eq (a := u); have := ha4p.2.count_eq (a := u); have := hrel12.2.count_eq (a := u); have := hrel9.2.count_eq (a := u)
          have := ho03.2.2.2.2.1.count_eq (a := u); have := ha3p.2.count_eq (a := u); have := ho02.2.2.2.2.2.1.count_eq (a := u); have := hrel4.2.count_eq (a := u)
          have := hrs1.2.2.count_eq (a := u); have := hg1.2.2.count_eq (a := u); have := hr4_cnt u; have := hr4_2s_cnt u
          simp only [r4_133, List.count_append, List.count_cons, List.count_nil] at *; omega))]
  have hs6_r3 : NegR3Val y0r y1 y2 y3 r3 s6.basis :=
    ⟨(hfr6_noR5 r3 (fun u => by simp only [List.count_append]; omega) _ (headD_drop_mem r3 0 (by omega))).trans
       ((hfr2_r3 _ (headD_drop_mem r3 0 (by omega))).trans hv3.1),
     (hfr6_noR5 r3 (fun u => by simp only [List.count_append]; omega) _ (headD_drop_mem r3 1 (by omega))).trans
       ((hfr2_r3 _ (headD_drop_mem r3 1 (by omega))).trans hv3.2.1),
     (hfr6_noR5 r3 (fun u => by simp only [List.count_append]; omega) _ (headD_drop_mem r3 2 (by omega))).trans
       ((hfr2_r3 _ (headD_drop_mem r3 2 (by omega))).trans hv3.2.2.1),
     (regValue_congr (r3.drop 3) _ _ (fun q hq =>
       (hfr6_noR5 r3 (fun u => by simp only [List.count_append]; omega) q (List.mem_of_mem_drop hq)).trans
         (hfr2_r3 q (List.mem_of_mem_drop hq)))).trans hv3.2.2.2⟩
  refine ⟨⟨s6, rfl, by rw [ho06.1, ho05.1, ho04.1, ho03.1, ho02.1, ho01.1],
    hvr_r1_1.trans hs6_r1,
    (regValue_congr r2_2 _ _ (hfr6_noR5 r2_2 (fun u => by simp only [List.count_append]; omega))).trans hs2_r2_2,
    hs6_r3,
    (regValue_congr r4_2s _ _ (hfr6_noR5 r4_2s (fun u => by simp only [List.count_append]; omega))).trans hs2_r4_2s,
    hs6_r5,
    hs2_k01.congr (hfr6_noR5 _ (fun u => by simp only [List.count_append]; omega)),
    hs2_k02.congr (hfr6_noR5 _ (fun u => by simp only [List.count_append]; omega)),
    hs3_k03.congr (fun q hq => (ho06.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p14 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)).trans
      ((hfr5_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
      (ho04.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p14 u; have := ho06.2.2.2.2.2.1.count_eq (a := u); have := ho05.2.2.2.2.2.1.count_eq (a := u)
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)))),
    hs4_k04.congr (fun q hq => (ho06.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p14 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)).trans
      (hfr5_not _ (fun u => by simp only [List.count_append]; omega) q hq)),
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
      have := W4_Toom4_Square.count_drop_le r3 2 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega
  have ho07 := addKBC_spec r1_1 (r3.drop 2) none none p0 hnd07 (by simp [hr3]) (by simp [hr3]; omega)
    (le_kbcCap_of_le_two_mul (by simp [hr3]; omega)) s0 m07 hp0_0
  rw [h07] at ho07; dsimp only at ho07
  generalize hs1e : run q07 m07 s0 = s1 at *
  have hpl_p1 : p1.length + k07.length = p0.length := by
    have := perm_len_k_r34 ho07.2.2.2.2.2.1; omega
  have hC_p1 : ∀ w, (keptWires k07).count w + p1.count w = p0.count w := fun w => by
    have := ho07.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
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
        have := hC_p1 u; have := W4_Toom4_Square.count_drop_le r3 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hw hm)
      (allZero_sub_r34 (fun w => by have := ho07.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hp0_0)
  have hfr1_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r1_1 ++ r4_2 ++ r5).count w) →
      ∀ q ∈ sub, s1.basis q = s0.basis q := fun sub hle q hq =>
    ho07.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p1 u; have := W4_Toom4_Square.count_drop_le r3 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)
  -- Op 08: addKBC (y3_0 :: z4 :: r6Hi) (r3.drop 6)
  have ha8p := alloc1_perm p1 (by omega); rw [ha08] at ha8p; dsimp only at ha8p
  have hs1_z4 : s1.basis z4 = false := hs1_p1_0 z4 (ha8p.2.subset (by simp))
  have hs1_p2_0 : AllZero p2 s1.basis := fun w hw => hs1_p1_0 w (ha8p.2.subset (by simp [hw]))
  have hC_p2 : ∀ w, (keptWires k07).count w + [z4].count w + p2.count w = p0.count w := fun w => by
    have := hC_p1 w; have := ha8p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p1
  have hk1_08 : k08.length ≤ 1 := by
    have := addKBC_kept_le_one (y3_0 :: z4 :: r6Hi) (r3.drop 6) none none p2 (by simp [hr3]) (by omega) (by simp [hr3]; omega)
    rw [h08] at this; exact this
  have hnd08 : (y3_0 :: z4 :: r6Hi ++ r3.drop 6 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p2).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC_p2 w; have := W4_Toom4_Square.count_drop_le r3 6 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho08 := addKBC_spec (y3_0 :: z4 :: r6Hi) (r3.drop 6) none none p2 hnd08 (by simp [hr3]) (by simp [hr3]; omega)
    (le_kbcCap_of_le_two_mul (by simp [hr3]; omega)) s1 m08 hs1_p2_0
  rw [h08] at ho08; dsimp only at ho08
  generalize hs2e : run q08 m08 s1 = s2 at *
  have hrel4 := release1_perm z4 p3; rw [hrp4] at hrel4
  have hpl_p3 : p3.length + k08.length + 1 = p1.length := by
    have := perm_len_k_r34 ho08.2.2.2.2.2.1; omega
  have hpl_p4 : p4.length = p3.length + 1 := by omega
  have hC_p4 : ∀ w, (keptWires k07).count w + (keptWires k08).count w + p4.count w = p0.count w := fun w => by
    have := hC_p2 w; have := ho08.2.2.2.2.2.1.count_eq (a := w); have := hrel4.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p2
  have hs1_c6 : regValue (y3_0 :: z4 :: r6Hi) s1.basis = iv_c6 y3 := by
    rw [regValue_cons_eq, regValue_cons_eq, hfr1_not [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp), hy3_0,
        hs1_z4, Bool.toNat_false, Nat.zero_add,
        regValue_congr r6Hi _ _ (hfr1_not r6Hi (fun u => by simp only [List.count_append]; omega)), hv6]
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
        have := hC_p4 u; have := hrel4.2.count_eq (a := u); have := ho08.2.2.2.2.2.1.count_eq (a := u)
        have := W4_Toom4_Square.count_drop_le r3 6 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : z4 ∈ [z4]))).trans hs1_z4)
      (allZero_frame_r34 ho08.2.2.2.2.2.2 (fun w hw hm =>
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p4 u; have := hrel4.2.count_eq (a := u); have := W4_Toom4_Square.count_drop_le r3 6 u
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hw hm)
        (allZero_sub_r34 (fun w => by have := ho08.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs1_p2_0))
  have hfr2_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r1_1 ++ r4_2 ++ r5 ++ keptWires k07).count w) →
      ∀ q ∈ sub, s2.basis q = s1.basis q := fun sub hle q hq =>
    ho08.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p4 u; have := W4_Toom4_Square.count_drop_le r3 6 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  -- Op 09: addKBC r0Hi (r3.drop 3)
  have hk1_09 : k09.length ≤ 1 := by
    have := addKBC_kept_le_one r0Hi (r3.drop 3) none none p4 (by simp [hr3]) (by omega) (by simp [hr3]; omega)
    rw [h09] at this; exact this
  have hnd09 : (r0Hi ++ r3.drop 3 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p4).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC_p4 w; have := W4_Toom4_Square.count_drop_le r3 3 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega
  have ho09 := addKBC_spec r0Hi (r3.drop 3) none none p4 hnd09 (by simp; omega) (by simp; omega)
    (le_kbcCap_of_le_two_mul (by simp; omega)) s2 m09 hs2_p4_0
  rw [h09] at ho09; dsimp only at ho09
  generalize hs3e : run q09 m09 s2 = s3 at *
  have hpl_p5 : p5.length + k09.length = p3.length + 1 := by
    have := perm_len_k_r34 ho09.2.2.2.2.2.1; omega
  have hC_p5 : ∀ w, (keptWires k07).count w + (keptWires k08).count w + (keptWires k09).count w + p5.count w = p0.count w := fun w => by
    have := hC_p4 w; have := ho09.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p4
  have hd21 : (r3.drop 2).drop 1 = r3.drop 3 := by rw [List.drop_drop]
  have hs2_r3d3 : regValue (r3.drop 3) s2.basis = ivR34_nb8 y0r y1 y2 y3 / 2 := by
    rw [← hd21, regValue_drop_eq, hs2_r3d2]; rfl
  have hs2_r0 : regValue r0Hi s2.basis = (y0r * y0r + y0r) / 2 :=
    (regValue_congr r0Hi _ _ (fun q hq => (hfr2_not r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans (hfr1_not r0Hi (fun u => by simp only [List.count_append]; omega) q hq))).trans hv0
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
        have := hC_p5 u; have := W4_Toom4_Square.count_drop_le r3 3 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hw hm)
      (allZero_sub_r34 (fun w => by have := ho09.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs2_p4_0)
  have hfr3_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r1_1 ++ r4_2 ++ r5 ++ keptWires k07 ++ keptWires k08).count w) →
      ∀ q ∈ sub, s3.basis q = s2.basis q := fun sub hle q hq =>
    ho09.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p5 u; have := W4_Toom4_Square.count_drop_le r3 3 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)
  -- rshiftRelease r3 2 p5 -> (r3_1, p6)
  have hs3_r3_low : ∀ j, j < 2 → s3.basis ((r3.drop j).headD 0) = false := fun j hj => by
    have hnd3 : r3.Nodup := nodup_of_count_le_local hnd fun u => by simp only [List.count_append]; omega
    have hm := headD_drop_mem r3 j (by omega)
    have hdj : (r3.drop j).headD 0 ∉ r3.drop 2 ∧ (r3.drop j).headD 0 ∉ r3.drop 3 ∧ (r3.drop j).headD 0 ∉ r3.drop 6 :=
      ⟨headD_drop_not_mem_drop r3 j 2 hnd3 (by omega), headD_drop_not_mem_drop r3 j 3 hnd3 (by omega), headD_drop_not_mem_drop r3 j 6 hnd3 (by omega)⟩
    have h32 : s3.basis ((r3.drop j).headD 0) = s2.basis ((r3.drop j).headD 0) :=
      ho09.2.2.2.2.2.2 _ (by simp only [W4_Toom4_Sem.optL, List.append_nil, List.mem_append, not_or]; exact ⟨hdj.2.1,
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hC_p5 u; simp only [List.count_append]; omega) hm⟩)
    have h21 : s2.basis ((r3.drop j).headD 0) = s1.basis ((r3.drop j).headD 0) :=
      ho08.2.2.2.2.2.2 _ (by simp only [W4_Toom4_Sem.optL, List.append_nil, List.mem_append, not_or]; exact ⟨hdj.2.2,
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p5 u; have := ho09.2.2.2.2.2.1.count_eq (a := u); simp only [List.count_append] at *; omega) hm⟩)
    have h10 : s1.basis ((r3.drop j).headD 0) = s0.basis ((r3.drop j).headD 0) :=
      ho07.2.2.2.2.2.2 _ (by simp only [W4_Toom4_Sem.optL, List.append_nil, List.mem_append, not_or]; exact ⟨hdj.1,
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p5 u; have := ho09.2.2.2.2.2.1.count_eq (a := u); have := ho08.2.2.2.2.2.1.count_eq (a := u)
          have := hrel4.2.count_eq (a := u); have := ha8p.2.count_eq (a := u)
          simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hm⟩)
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
    have := hC_p5 w; have := hrs1.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p5
  -- Op 10: subKBC r3_1 (r5.drop 2)
  have hk1_10 : k10.length ≤ 1 := by
    have := subKBC_kept_le_one r3_1 (r5.drop 2) none none p6 (by simp [hr5]) (by omega) (by simp [hr5]; omega)
    rw [h10] at this; exact this
  have hnd10 : (r3_1 ++ r5.drop 2 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p6).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC_p6 w; have := W4_Toom4_Square.count_drop_le r5 2 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega
  have ho10 := subKBC_spec r3_1 (r5.drop 2) none none p6 hnd10 (by simp; omega) (by simp; omega)
    (le_kbcCap_of_le_two_mul (by simp; omega)) s3 m10 hs3_p6_0
  rw [h10] at ho10; dsimp only at ho10
  generalize hs4e : run q10 m10 s3 = s4 at *
  have hpl_p7 : p7.length + k10.length = p5.length + 2 := by
    have := perm_len_k_r34 ho10.2.2.2.2.2.1; omega
  have hC_p7 : ∀ w, r3_1.count w + (keptWires k07).count w + (keptWires k08).count w +
      (keptWires k09).count w + (keptWires k10).count w + p7.count w = r3.count w + p0.count w := fun w => by
    have := hC_p6 w; have := ho10.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p6
  have hs3_r5_v : regValue r5 s3.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 :=
    (regValue_congr r5 _ _ (fun q hq =>
      (hfr3_not r5 (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr2_not r5 (fun u => by simp only [List.count_append]; omega) q hq).trans
       (hfr1_not r5 (fun u => by simp only [List.count_append]; omega) q hq)))).trans hv5
  have hs4_r5 : regValue r5 s4.basis = W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3 := by
    rw [regValue_drop_take_split r5 2 s4.basis,
        regValue_congr (r5.take 2) _ _ (fun q hq => ho10.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p7 u; have := count_take_drop_eq r5 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)),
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
        have := hC_p7 u; have := W4_Toom4_Square.count_drop_le r5 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hw hm)
      (allZero_sub_r34 (fun w => by have := ho10.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs3_p6_0)
  have hfr4_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r1_1 ++ r3_1 ++ r4_2 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09).count w) →
      ∀ q ∈ sub, s4.basis q = s3.basis q := fun sub hle q hq =>
    ho10.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p7 u; have := W4_Toom4_Square.count_drop_le r5 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)
  -- lshiftAlloc r3_1 1 p7 -> (r3_2, p8)
  have hlsh := lshiftAlloc_perm r3_1 1 p7 (by omega); rw [he_r3_2] at hlsh; dsimp only at hlsh
  have hl_r3_2 : r3_2.length = 135 := by omega
  have hpl_p8 : p8.length = p7.length - 1 := by omega
  obtain ⟨hvl_r3_2, hs4_p8_0⟩ := lshiftAlloc_val_allZero he_r3_2 (by omega) hs4_p7_0
  have hs4_r3_2 : regValue r3_2 s4.basis = (2 * ivR34_nb9 y0r y1 y2 y3) % 2 ^ 135 := by
    rw [hvl_r3_2, regValue_congr r3_1 _ _ (hfr4_not r3_1 (fun u => by simp only [List.count_append]; omega)), hs3_r3_1]
    have hlt := R34.2.2.2.2.1.2
    rw [Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
  have hC_p8 : ∀ w, r3_2.count w + (keptWires k07).count w + (keptWires k08).count w +
      (keptWires k09).count w + (keptWires k10).count w + p8.count w = r3.count w + p0.count w := fun w => by
    have := hC_p7 w; have := hlsh.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p7
  -- Op 11: addKBC r4_2 r3_2
  have hk1_11 : k11.length ≤ 1 := by
    have := addKBC_kept_le_one r4_2 r3_2 none none p8 (by omega) (by omega) (by omega)
    rw [h11] at this; exact this
  have hnd11 : (r4_2 ++ r3_2 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p8).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC_p8 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega
  have ho11 := addKBC_spec r4_2 r3_2 none none p8 hnd11 (by omega) (by omega)
    (le_kbcCap_of_le_two_mul (by omega)) s4 m11 hs4_p8_0
  rw [h11] at ho11; dsimp only at ho11
  generalize hs5e : run q11 m11 s4 = s5 at *
  have hpl_p9 : p9.length + k11.length + 1 = p7.length := by
    have := perm_len_k_r34 ho11.2.2.2.2.2.1; omega
  have hC_p9 : ∀ w, r3_2.count w + (keptWires k07).count w + (keptWires k08).count w +
      (keptWires k09).count w + (keptWires k10).count w + (keptWires k11).count w + p9.count w =
      r3.count w + p0.count w := fun w => by
    have := hC_p8 w; have := ho11.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p8
  have hs4_r4_2 : regValue r4_2 s4.basis = iv_S2 y0r y1 y2 y3 :=
    (regValue_congr r4_2 _ _ (fun q hq =>
      (hfr4_not r4_2 (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr3_not r4_2 (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr2_not r4_2 (fun u => by simp only [List.count_append]; omega) q hq).trans
       (hfr1_not r4_2 (fun u => by simp only [List.count_append]; omega) q hq))))).trans hv4_2
  have hs5_r3_2 : regValue r3_2 s5.basis = 2 * ivR34_n3c4 y1 y2 y3 % 2 ^ 135 := by
    rw [ho11.2.1, hl_r3_2, hs4_r3_2, hs4_r4_2, optBit_none, Bool.toNat_false, Nat.add_zero]
    rw [Nat.add_comm]; exact R34.2.2.2.2.2.2.1.1
  have hs5_k11 : AddKbcKept (iv_S2 y0r y1 y2 y3) ((2 * ivR34_nb9 y0r y1 y2 y3) % 2 ^ 135) false k11 s5.basis := by
    simpa [hs4_r4_2, hs4_r3_2, optBit_none] using ho11.2.2.2.1
  have hs5_p9_0 : AllZero p9 s5.basis :=
    allZero_frame_r34 ho11.2.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p9 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hw hm)
      (allZero_sub_r34 (fun w => by have := ho11.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs4_p8_0)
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
    have := hC_p9 w; have := hrs2.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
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
    have := hC_p10 w; have := hct2 w; have := hrel11.2.count_eq (a := w)
    simp only [List.count_cons, List.count_nil] at *; omega
  have hb133_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r1_1 ++ r4_2 ++ r5 ++ r3_132 ++ [b132] ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11 ++ p10).count w) →
      ∀ q ∈ sub, q ≠ b133 := fun sub hle q hq he => by
    rw [he] at hq
    exact W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p10 u; have := hct2 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq (by simp : b133 ∈ [b133])
  have hs6_p11_0 : AllZero p11 s6.basis :=
    allZero_release1_r34 hrp11 hs6_b133 (fun w hw => (hcx.2.2 w (fun he => by
      rw [he] at hw; exact W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p10 u; have := hct2 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw (by simp : b133 ∈ [b133]))).trans (hs5_p10_0 w hw))
  have hs6_r3_132 : regValue r3_132 s6.basis = ivR34_n3c4 y1 y2 y3 % 2 ^ 132 := by
    rw [regValue_congr r3_132 _ _ (fun q hq => hcx.2.2 q (hb133_not r3_132 (fun u => by simp only [List.count_append]; omega) q hq))]
    have hsp := regValue_drop_take_split r3_3 132 s5.basis
    change regValue r3_3 s5.basis = regValue r3_132 s5.basis + 2 ^ 132 * regValue (r3_3.drop 132) s5.basis at hsp
    have hlt : regValue r3_132 s5.basis < 2 ^ 132 := by
      have := regValue_lt r3_132 s5.basis; rw [List.length_take, Nat.min_eq_left (by omega)] at this; exact this
    rw [regValue_drop_eq, hs5_r3_3] at hsp; omega
  have hfr11_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r5 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10).count w) →
      ∀ q ∈ sub, s5.basis q = s4.basis q := fun sub hle q hq =>
    ho11.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p10 u; have := hrs2.2.2.count_eq (a := u); have := ho11.2.2.2.2.2.1.count_eq (a := u)
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  have hfr_all : ∀ q, q ∉ r3 ++ r5 ++ p0 → s6.basis q = s0.basis q := fun q hq => by
    have hq' : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r3 ++ r5 ++ p0).count w) → q ∉ sub :=
      fun sub hle hm => hq (List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hm; have := hle q; omega))
    rw [hcx.2.2 q (fun he => hq' [b133] (fun u => by
            have := hC_p10 u; have := hct2 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp [he])),
        ho11.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p10 u; have := hrs2.2.2.count_eq (a := u); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega)),
        ho10.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p10 u; have := hrs2.2.2.count_eq (a := u); have := ho11.2.2.2.2.2.1.count_eq (a := u)
          have := hlsh.2.2.count_eq (a := u); have := W4_Toom4_Square.count_drop_le r5 2 u
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega)),
        ho09.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p10 u; have := hrs2.2.2.count_eq (a := u); have := ho11.2.2.2.2.2.1.count_eq (a := u)
          have := hlsh.2.2.count_eq (a := u); have := ho10.2.2.2.2.2.1.count_eq (a := u)
          have := hrs1.2.2.count_eq (a := u); have := W4_Toom4_Square.count_drop_le r3 3 u
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega)),
        ho08.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p10 u; have := hrs2.2.2.count_eq (a := u); have := ho11.2.2.2.2.2.1.count_eq (a := u)
          have := hlsh.2.2.count_eq (a := u); have := ho10.2.2.2.2.2.1.count_eq (a := u)
          have := hrs1.2.2.count_eq (a := u); have := ho09.2.2.2.2.2.1.count_eq (a := u)
          have := hrel4.2.count_eq (a := u); have := W4_Toom4_Square.count_drop_le r3 6 u
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho07.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p10 u; have := hrs2.2.2.count_eq (a := u); have := ho11.2.2.2.2.2.1.count_eq (a := u)
          have := hlsh.2.2.count_eq (a := u); have := ho10.2.2.2.2.2.1.count_eq (a := u)
          have := hrs1.2.2.count_eq (a := u); have := ho09.2.2.2.2.2.1.count_eq (a := u)
          have := hrel4.2.count_eq (a := u); have := ho08.2.2.2.2.2.1.count_eq (a := u)
          have := ha8p.2.count_eq (a := u); have := W4_Toom4_Square.count_drop_le r3 2 u
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega))]
  have hk_keep : ∀ (ks : List BankEntry), (∀ w, (keptWires ks).count w ≤ (keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11).count w) →
      ∀ q ∈ keptWires ks, q ≠ b133 := fun ks hle q hq he =>
    hb133_not (keptWires ks) (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq he
  refine ⟨⟨s6, rfl, by rw [hcx.1, ho11.1, ho10.1, ho09.1, ho08.1, ho07.1],
    hs6_r3_132,
    by rw [hcx.2.2 b132 (hb133_not [b132] (fun u => by simp only [List.count_append]; omega) b132 (by simp)), hb132_val],
    (regValue_congr r5 _ _ (fun q hq =>
      (hcx.2.2 q (hb133_not r5 (fun u => by simp only [List.count_append]; omega) q hq)).trans
      (hfr11_not r5 (fun u => by simp only [List.count_append]; omega) q hq))).trans hs4_r5,
    hs1_k07.congr (fun q hq =>
      (hcx.2.2 q (hk_keep k07 (fun u => by simp only [List.count_append]; omega) q hq)).trans
      ((hfr11_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr4_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr3_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
       (hfr2_not _ (fun u => by simp only [List.count_append]; omega) q hq))))),
    hs2_k08.congr (fun q hq =>
      (hcx.2.2 q (hk_keep k08 (fun u => by simp only [List.count_append]; omega) q hq)).trans
      ((hfr11_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr4_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
       (hfr3_not _ (fun u => by simp only [List.count_append]; omega) q hq)))),
    hs3_k09.congr (fun q hq =>
      (hcx.2.2 q (hk_keep k09 (fun u => by simp only [List.count_append]; omega) q hq)).trans
      ((hfr11_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
       (hfr4_not _ (fun u => by simp only [List.count_append]; omega) q hq))),
    hs4_k10.congr (fun q hq =>
      (hcx.2.2 q (hk_keep k10 (fun u => by simp only [List.count_append]; omega) q hq)).trans
       (hfr11_not _ (fun u => by simp only [List.count_append]; omega) q hq)),
    hs5_k11.congr (fun q hq => hcx.2.2 q (hk_keep k11 (fun u => by simp only [List.count_append]; omega) q hq)),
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
    (nodup_of_count_le_local hnd fun w => by simp only [List.count_append]; omega)
    (by omega) (le_kbcCap_of_le_two_mul (by omega)) s0 m12 hp0_0
  rw [h12] at ho12; dsimp only at ho12
  generalize hs1e : run q12a m12 s0 = s1 at *
  have hpl_p1 : p1.length + k12.length = p0.length := by
    have := perm_len_k_r34 ho12.2.2.2.2.1; omega
  have hC_p1 : ∀ w, (keptWires k12).count w + p1.count w = p0.count w := fun w => by
    have := ho12.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs1_r3_132 : regValue r3_132 s1.basis = ivR34_nc4_132 y1 y2 y3 :=
    R34.2.2.2.2.2.2.2.1.2.2 _ (by rw [← hr3_132]; exact regValue_lt r3_132 s1.basis)
      (by rw [← hr3_132, ho12.2.1, hv3_132, hr3_132])
  have hs1_k12 : Div2kp1Kept 1 (ivR34_nc4_132 y1 y2 y3) k12 s1.basis := by
    simpa [hs1_r3_132] using ho12.2.2.1
  have hs1_p1_0 : AllZero p1 s1.basis :=
    allZero_frame_r34 ho12.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hC_p1 u; simp only [List.count_append]; omega) hw hm)
      (allZero_sub_r34 (fun w => by have := ho12.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hp0_0)
  have hfr1_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ [b132] ++ r1_1 ++ r5).count w) →
      ∀ q ∈ sub, s1.basis q = s0.basis q := fun sub hle q hq =>
    ho12.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p1 u; simp only [List.count_append] at *; omega) hq)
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
    (hfr1_not [b132] (fun u => by simp only [List.count_append]; omega) b132 (by simp)).trans hb132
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
      have := hct2 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp [he] : b132 ∈ [b131]) (by simp : b132 ∈ [b132])
  have hne_130_131 : b130 ≠ b131 := fun he =>
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hct2 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp [he] : b131 ∈ [b130]) (by simp : b131 ∈ [b131])
  have hne_130_132 : b130 ≠ b132 := fun he =>
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hct2 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp [he] : b132 ∈ [b130]) (by simp : b132 ∈ [b132])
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
        have := hle u; have := hC_p1 u; have := hct1 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq (by simp : b132 ∈ [b132]),
     fun he => by rw [he] at hq; exact W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hle u; have := hC_p1 u; have := hct1 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq (by simp : b131 ∈ [b131])⟩
  have hrel2 := release_perm [b132, b131] p1; rw [hrp2] at hrel2
  have hpl_p2 : p2.length = p1.length + 2 := by simp only [List.length_cons, List.length_nil] at hrel2; omega
  have hC_p2 : ∀ w, r3_131.count w + (keptWires k12).count w + p2.count w =
      r3_132.count w + [b132].count w + p0.count w := fun w => by
    have := hC_p1 w; have := hct1 w; have := hrel2.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p1
  have hs2_p2_0 : AllZero p2 s2.basis :=
    allZero_release_r34 hrp2
      (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl; exact hs2_b132; exact hs2_b131)
      (fun w hw => (hfr2_not w (hne_pair p1 (fun u => by simp only [List.count_append]; omega) w hw).1
        (hne_pair p1 (fun u => by simp only [List.count_append]; omega) w hw).2).trans (hs1_p1_0 w hw))
  have hs2_r3_131 : regValue r3_131 s2.basis = ivR34_nc4_131 y1 y2 y3 := by
    rw [regValue_congr r3_131 _ _ (fun q hq => hfr2_not q
      (hne_pair r3_131 (fun u => by simp only [List.count_append]; omega) q hq).1
      (hne_pair r3_131 (fun u => by simp only [List.count_append]; omega) q hq).2)]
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
      have := hC_p2 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega
  have ho13 := addKBC_spec r3_131 r1_1 none none p2 hnd13 (by omega) (by simp [r3_131, hr3_132]; omega)
    (le_kbcCap_of_le_two_mul (by omega)) s2 m13 hs2_p2_0
  rw [h13] at ho13; dsimp only at ho13
  generalize hs3e : run q13 m13 s2 = s3 at *
  have hpl_p3 : p3.length + k13.length = p1.length + 2 := by
    have := perm_len_k_r34 ho13.2.2.2.2.2.1; omega
  have hC_p3 : ∀ w, r3_131.count w + (keptWires k12).count w + (keptWires k13).count w + p3.count w =
      r3_132.count w + [b132].count w + p0.count w := fun w => by
    have := hC_p2 w; have := ho13.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p2
  have hs2_r1_1 : regValue r1_1 s2.basis = W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3 :=
    (regValue_congr r1_1 _ _ (fun q hq =>
      (hfr2_not q (hne_pair r1_1 (fun u => by simp only [List.count_append]; omega) q hq).1
        (hne_pair r1_1 (fun u => by simp only [List.count_append]; omega) q hq).2).trans
      (hfr1_not r1_1 (fun u => by simp only [List.count_append]; omega) q hq))).trans hv1_1
  have hs3_r1_1 : regValue r1_1 s3.basis = iv_c2 y0r y1 y2 := by
    rw [ho13.2.1, hr1_1, hs2_r1_1, hs2_r3_131, optBit_none, Bool.toNat_false, Nat.add_zero, Nat.add_comm]
    exact R34.2.2.2.2.2.2.2.2
  have hs3_k13 : AddKbcKept (ivR34_nc4_131 y1 y2 y3) (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) false k13 s3.basis := by
    simpa [hs2_r3_131, hs2_r1_1, optBit_none] using ho13.2.2.2.1
  have hs3_p3_0 : AllZero p3 s3.basis :=
    allZero_frame_r34 ho13.2.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p3 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hw hm)
      (allZero_sub_r34 (fun w => by have := ho13.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs2_p2_0)
  have hsh1 := shrinkTop_perm r1_1 1 p3 (by omega); rw [he_r1_2] at hsh1; dsimp only at hsh1
  have hl_r1_2 : r1_2.length = 130 := by omega
  have hpl_p4 : p4.length = p3.length + 1 := by omega
  obtain ⟨hvr_r1_2, hs3_p4_0⟩ := shrinkTop_val_allZero he_r1_2 (by omega)
    (by rw [hs3_r1_1, hr1_1]; exact F.l13) hs3_p3_0
  have hs3_r1_2 : regValue r1_2 s3.basis = iv_c2 y0r y1 y2 := hvr_r1_2.trans hs3_r1_1
  have hC_p4 : ∀ w, r3_131.count w + r1_2.count w + (keptWires k12).count w + (keptWires k13).count w + p4.count w =
      r3_132.count w + [b132].count w + r1_1.count w + p0.count w := fun w => by
    have := hC_p3 w; have := hsh1.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p3
  have hfr3_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r3_131 ++ r5 ++ keptWires k12).count w) →
      ∀ q ∈ sub, s3.basis q = s2.basis q := fun sub hle q hq =>
    ho13.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p4 u; have := hsh1.2.2.count_eq (a := u)
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)
  -- Op 14: subKBC (y3_0 :: z7 :: r6Hi) r5
  have ha14p := alloc1_perm p4 (by omega); rw [ha14] at ha14p; dsimp only at ha14p
  have hs3_z7 : s3.basis z7 = false := hs3_p4_0 z7 (ha14p.2.subset (by simp))
  have hs3_p5_0 : AllZero p5 s3.basis := fun w hw => hs3_p4_0 w (ha14p.2.subset (by simp [hw]))
  have hC_p5 : ∀ w, r3_131.count w + r1_2.count w + (keptWires k12).count w + (keptWires k13).count w +
      [z7].count w + p5.count w = r3_132.count w + [b132].count w + r1_1.count w + p0.count w := fun w => by
    have := hC_p4 w; have := ha14p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p4
  have hk1_14 : k14.length ≤ 1 := by
    have := subKBC_kept_le_one (y3_0 :: z7 :: r6Hi) r5 none none p5 (by omega) (by omega) (by omega)
    rw [h14] at this; exact this
  have hnd14 : (y3_0 :: z7 :: r6Hi ++ r5 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ p5).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC_p5 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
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
    have := hC_p5 w; have := ho14.2.2.2.2.2.1.count_eq (a := w); have := hrel7.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p5
  have hs3_c6 : regValue (y3_0 :: z7 :: r6Hi) s3.basis = iv_c6 y3 := by
    have hq_s3_s0 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi).count w) →
        ∀ q ∈ sub, s3.basis q = s0.basis q := fun sub hle q hq =>
      (hfr3_not sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq).trans
      ((hfr2_not q (hne_pair sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq).1
        (hne_pair sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq).2).trans
       (hfr1_not sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq))
    rw [regValue_cons_eq, regValue_cons_eq, hq_s3_s0 [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp), hy3_0,
        hs3_z7, Bool.toNat_false, Nat.zero_add,
        regValue_congr r6Hi _ _ (hq_s3_s0 r6Hi (fun u => by simp only [List.count_append]; omega)), hv6]
    exact c6_val_eq y3
  have hs3_r5 : regValue r5 s3.basis = W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3 :=
    (regValue_congr r5 _ _ (fun q hq =>
      (hfr3_not r5 (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr2_not q (hne_pair r5 (fun u => by simp only [List.count_append]; omega) q hq).1
        (hne_pair r5 (fun u => by simp only [List.count_append]; omega) q hq).2).trans
       (hfr1_not r5 (fun u => by simp only [List.count_append]; omega) q hq)))).trans hv5
  have hs4_r5 : regValue r5 s4.basis = W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 := by
    rw [ho14.2.1, hr5, hs3_r5, hs3_c6, optBit_none, Bool.toNat_false, Nat.add_zero]; exact F.f14
  have hs4_k14 : SubKbcKept (iv_c6 y3) (W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3) false k14 s4.basis := by
    simpa [hs3_c6, hs3_r5, optBit_none] using ho14.2.2.2.1
  have hs4_p7_0 : AllZero p7 s4.basis :=
    allZero_release1_r34 hrp7
      ((ho14.2.2.2.2.2.2 z7 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC_p7 u; have := hrel7.2.count_eq (a := u); have := ho14.2.2.2.2.2.1.count_eq (a := u)
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : z7 ∈ [z7]))).trans hs3_z7)
      (allZero_frame_r34 ho14.2.2.2.2.2.2 (fun w hw hm =>
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p7 u; have := hrel7.2.count_eq (a := u)
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hw hm)
        (allZero_sub_r34 (fun w => by have := ho14.2.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs3_p5_0))
  have hfr4_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r3_131 ++ r1_2 ++ keptWires k12 ++ keptWires k13).count w) →
      ∀ q ∈ sub, s4.basis q = s3.basis q := fun sub hle q hq =>
    ho14.2.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p7 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)
  -- Op 15: subKBC_r0_wrap_spec on (r5.drop 6)
  have ha15p := alloc3_perm p7 (by omega); rw [ha15] at ha15p; dsimp only at ha15p
  have hs4_w : AllZero [w1c, z8, z9] s4.basis :=
    allZero_sub_r34 (fun w => by have := ha15p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hs4_p7_0
  have hs4_p8_0 : AllZero p8 s4.basis :=
    allZero_sub_r34 (fun w => by have := ha15p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hs4_p7_0
  have hC_p8 : ∀ w, r3_131.count w + r1_2.count w + (keptWires k12).count w + (keptWires k13).count w +
      (keptWires k14).count w + [w1c, z8, z9].count w + p8.count w =
      r3_132.count w + [b132].count w + r1_1.count w + p0.count w := fun w => by
    have := hC_p7 w; have := ha15p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p7
  have hk1_15 : k15.length ≤ 1 := by
    have := subKBC_kept_le_one (w1c :: z8 :: z9 :: r0Hi) (r5.drop 6) none none p8 (by simp [hr5]) (by omega) (by simp [hr5]; omega)
    rw [h15] at this; exact this
  have hnd15 : (w1c :: z8 :: z9 :: r0Hi ++ r5.drop 6 ++ p8).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC_p8 w; have := W4_Toom4_Square.count_drop_le r5 6 w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hs4_r0 : regValue r0Hi s4.basis = (y0r * y0r + y0r) / 2 :=
    (regValue_congr r0Hi _ _ (fun q hq =>
      (hfr4_not r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr3_not r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr2_not q (hne_pair r0Hi (fun u => by simp only [List.count_append]; omega) q hq).1
        (hne_pair r0Hi (fun u => by simp only [List.count_append]; omega) q hq).2).trans
       (hfr1_not r0Hi (fun u => by simp only [List.count_append]; omega) q hq))))).trans hv0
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
    have := hC_p8 w; have := ho15.2.2.2.2.1.count_eq (a := w); have := hrel10.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC_p8
  have hs5_r5 : regValue r5 s5.basis = 2 ^ 2 * (9 * (W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2)) := by
    rw [regValue_drop_take_split r5 6 s5.basis,
        regValue_congr (r5.take 6) _ _ (fun q hq => ho15.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p10 u; have := count_take_drop_eq r5 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq)),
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
        have := hC_p10 u; have := hrel10.2.count_eq (a := u); have := ho15.2.2.2.2.1.count_eq (a := u)
        have := W4_Toom4_Square.count_drop_le r5 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans (hs4_w w hw))
      (allZero_frame_r34 ho15.2.2.2.2.2 (fun w hw hm =>
        W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC_p10 u; have := hrel10.2.count_eq (a := u); have := W4_Toom4_Square.count_drop_le r5 6 u
          simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw hm)
        (allZero_sub_r34 (fun w => by have := ho15.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs4_p8_0))
  have hfr5_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r3_131 ++ r1_2 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14).count w) →
      ∀ q ∈ sub, s5.basis q = s4.basis q := fun sub hle q hq =>
    ho15.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p10 u; have := W4_Toom4_Square.count_drop_le r5 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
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
    have := hC_p10 w; have := hrs1.2.2.count_eq (a := w); have := hsh2.2.2.count_eq (a := w)
    simp only [List.count_append] at *; omega
  clear hC_p10
  have hk1_16 : k16.length ≤ 1 := by
    have := exactDiv9KBC_kept_le_one r5_2 p12 (by omega) (by omega) (by omega)
    rw [h16] at this; exact this
  have ho16 := exactDiv9KBC_spec r5_2 p12
    (nodup_of_count_le_local hnd fun w => by have := hC_p12 w; simp only [List.count_append]; omega)
    (by omega) (le_kbcCap_of_le_two_mul (by omega)) s5 m16 hs5_p12_0
  rw [h16] at ho16; dsimp only at ho16
  generalize hs6e : run q16 m16 s5 = s6 at *
  have hpl_p13 : p13.length + k16.length = p9.length + 6 := by
    have := perm_len_k_r34 ho16.2.2.2.2.1; omega
  have hC_p13 : ∀ w, r3_131.count w + r1_2.count w + r5_2.count w + (keptWires k12).count w +
      (keptWires k13).count w + (keptWires k14).count w + (keptWires k15).count w +
      (keptWires k16).count w + p13.count w =
      r3_132.count w + [b132].count w + r1_1.count w + r5.count w + p0.count w := fun w => by
    have := hC_p12 w; have := ho16.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p12
  have hs6_r5_2 : regValue r5_2 s6.basis = W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2 :=
    W4_Toom4_L2.l2_mul_mod_unique 9 133 _ _ (by decide)
      (by rw [← hl_r5_2]; exact regValue_lt r5_2 s6.basis) (by have := F.l16; omega)
      (by rw [← hl_r5_2, ho16.2.1, hs5_r5_2])
  have hs6_k16 : Div2kp1Kept 3 (W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2) k16 s6.basis := by
    simpa [hs6_r5_2] using ho16.2.2.1
  have hs6_p13_0 : AllZero p13 s6.basis :=
    allZero_frame_r34 ho16.2.2.2.2.2 (fun w hw hm =>
      W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hC_p13 u; simp only [List.count_append]; omega) hw hm)
      (allZero_sub_r34 (fun w => by have := ho16.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega) hs5_p12_0)
  have hsh3 := shrinkTop_perm r5_2 4 p13 (by omega); rw [he_r5_3] at hsh3; dsimp only at hsh3
  have hl_r5_3 : r5_3.length = 129 := by omega
  have hpl_p14 : p14.length = p13.length + 4 := by omega
  obtain ⟨hvr_r5_3, hs6_p14_0⟩ := shrinkTop_val_allZero he_r5_3 (by omega)
    (by rw [hs6_r5_2, hl_r5_2]; have := F.l16; omega) hs6_p13_0
  have hC_p14 : ∀ w, r3_131.count w + r1_2.count w + r5_3.count w +
      (keptWires k12).count w + (keptWires k13).count w + (keptWires k14).count w +
      (keptWires k15).count w + (keptWires k16).count w + p14.count w =
      r3_132.count w + [b132].count w + r1_1.count w + r5.count w + p0.count w := fun w => by
    have := hC_p13 w; have := hsh3.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC_p13
  have hfr6_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r3_131 ++ r1_2 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14 ++ keptWires k15).count w) →
      ∀ q ∈ sub, s6.basis q = s5.basis q := fun sub hle q hq =>
    ho16.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC_p14 u; have := hsh3.2.2.count_eq (a := u); simp only [List.count_append] at *; omega) hq)
  have hfr_all : ∀ q, q ∉ r3_132 ++ [b132] ++ r1_1 ++ r5 ++ p0 → s6.basis q = s0.basis q := fun q hq => by
    have hq' : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r3_132 ++ [b132] ++ r1_1 ++ r5 ++ p0).count w) → q ∉ sub :=
      fun sub hle hm => hq (List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hm; have := hle q; omega))
    rw [ho16.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p14 u; have := hsh3.2.2.count_eq (a := u); simp only [List.count_append] at *; omega)),
        ho15.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p14 u; have := hsh3.2.2.count_eq (a := u); have := ho16.2.2.2.2.1.count_eq (a := u)
          have := hsh2.2.2.count_eq (a := u); have := hrs1.2.2.count_eq (a := u); have := hrel10.2.count_eq (a := u)
          have := W4_Toom4_Square.count_drop_le r5 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho14.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p14 u; have := hsh3.2.2.count_eq (a := u); have := ho16.2.2.2.2.1.count_eq (a := u)
          have := hsh2.2.2.count_eq (a := u); have := hrs1.2.2.count_eq (a := u); have := hrel10.2.count_eq (a := u)
          have := ho15.2.2.2.2.1.count_eq (a := u); have := ha15p.2.count_eq (a := u); have := hrel7.2.count_eq (a := u)
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho13.2.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p14 u; have := hsh3.2.2.count_eq (a := u); have := ho16.2.2.2.2.1.count_eq (a := u)
          have := hsh2.2.2.count_eq (a := u); have := hrs1.2.2.count_eq (a := u); have := hrel10.2.count_eq (a := u)
          have := ho15.2.2.2.2.1.count_eq (a := u); have := ha15p.2.count_eq (a := u); have := hrel7.2.count_eq (a := u)
          have := ho14.2.2.2.2.2.1.count_eq (a := u); have := ha14p.2.count_eq (a := u); have := hsh1.2.2.count_eq (a := u)
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        hfr2_not q (fun he => hq' [b132] (fun u => by simp only [List.count_append]; omega) (by simp [he]))
          (fun he => hq' r3_132 (fun u => by simp only [List.count_append]; omega)
            (he ▸ headD_drop_mem r3_132 131 (by omega))),
        ho12.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC_p14 u; have := hsh3.2.2.count_eq (a := u); have := ho16.2.2.2.2.1.count_eq (a := u)
          have := hsh2.2.2.count_eq (a := u); have := hrs1.2.2.count_eq (a := u); have := hrel10.2.count_eq (a := u)
          have := ho15.2.2.2.2.1.count_eq (a := u); have := ha15p.2.count_eq (a := u); have := hrel7.2.count_eq (a := u)
          have := ho14.2.2.2.2.2.1.count_eq (a := u); have := ha14p.2.count_eq (a := u); have := hsh1.2.2.count_eq (a := u)
          have := ho13.2.2.2.2.2.1.count_eq (a := u); have := hrel2.2.count_eq (a := u); have := hct1 u
          simp only [List.count_append, List.count_cons, List.count_nil] at *; omega))]
  have hfr62_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r6Hi ++ r0Hi ++ r3_131 ++ keptWires k12).count w) →
      ∀ q ∈ sub, s6.basis q = s2.basis q := fun sub hle q hq =>
    (hfr6_not sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq).trans
    ((hfr5_not sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq).trans
    ((hfr4_not sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq).trans
     (hfr3_not sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq)))
  have h_b130_mem : (r3_131.drop 130).headD 0 = b130 := headD_take_eq r3_132 130 (by omega)
  refine ⟨⟨s6, rfl, by rw [ho16.1, ho15.1, ho14.1, ho13.1, hcx2.1, hcx1.1, ho12.1],
    (regValue_congr r3_131 _ _ (hfr62_not r3_131 (fun u => by simp only [List.count_append]; omega))).trans hs2_r3_131,
    by rw [h_b130_mem, hfr62_not [b130] (fun u => by
        have := hct1 u; have := hct2 u; simp only [List.count_append] at *; omega) b130 (by simp), hs2_b130],
    (regValue_congr r1_2 _ _ (fun q hq =>
      (hfr6_not r1_2 (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr5_not r1_2 (fun u => by simp only [List.count_append]; omega) q hq).trans
       (hfr4_not r1_2 (fun u => by simp only [List.count_append]; omega) q hq)))).trans hs3_r1_2,
    hvr_r5_3.trans hs6_r5_2,
    hs1_k12.congr (fun q hq =>
      ((hfr62_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
       (hfr2_not q (hne_pair _ (fun u => by simp only [List.count_append]; omega) q hq).1
         (hne_pair _ (fun u => by simp only [List.count_append]; omega) q hq).2)).symm),
    hs3_k13.congr (fun q hq =>
      (hfr6_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr5_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
       (hfr4_not _ (fun u => by simp only [List.count_append]; omega) q hq))),
    hs4_k14.congr (fun q hq =>
      (hfr6_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
       (hfr5_not _ (fun u => by simp only [List.count_append]; omega) q hq)),
    hs5_k15.congr (hfr6_not _ (fun u => by simp only [List.count_append]; omega)),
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
      (nodup_of_count_le_local hnd fun w => by have := hLw w; simp only [List.count_append] at *; omega)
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
      have := hle u; have := hLw u; simp only [List.count_append] at *; omega) hq)
  -- B2
  obtain ⟨⟨sB2, hrB2, hphB2, hvB2_r3, hbB2_132, hvB2_r5, hkB2_07, hkB2_08, hkB2_09, hkB2_10, hkB2_11, hzB2, hfrB2⟩,
    ⟨hp16_l, hl07, hk1_07⟩, ⟨hp18_l, hl08, hk1_08⟩, ⟨hp22_l, hl09, hk1_09⟩,
    ⟨hp24_l, hl10, hk1_10⟩, ⟨hp26_l, hl11, hk1_11⟩, ⟨hp28_l, hl_r3_132⟩, hCB2⟩ :=
    interpFwdR34_B2 y3_0 L.r0Hi L.r6Hi L.r3 r1_1 r4_2 L.r5 p15
      r3_1 r3_2 r3_3 z4 p16 p17 p18 p19 p22 p23 p24 p25 p26 p27 p28
      q07 q08 q09 q10 q11 k07 k08 k09 k10 k11
      (nodup_of_count_le_local hnd fun w => by have := hLw w; have := hCB1 w; simp only [List.count_append] at *; omega)
      hr0_l hr6_l hr3_l hl_r1_1 hl_r4_2 hr5_l (by omega)
      h07 ha08 h08 hrp19 h09 he_r3_1 h10 he_r3_2 h11 he_r3_3 hrp28
      y0r y1 y2 y3 hy0r hy1 hy2 hy3 sB1 mB2
      (by rw [hfrB1_in [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp), hy3_0])
      ((regValue_congr L.r0Hi _ _ (hfrB1_in L.r0Hi (fun u => by simp only [List.count_append]; omega))).trans hv0)
      ((regValue_congr L.r6Hi _ _ (hfrB1_in L.r6Hi (fun u => by simp only [List.count_append]; omega))).trans hv6)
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
      have := hle u; have := hLw u; have := hCB1 u; simp only [List.count_append] at *; omega) hq)
  -- B3
  obtain ⟨⟨sB3, hrB3, hphB3, hvB3_r3, hbB3_130, hvB3_r1, hvB3_r5, hkB3_12, hkB3_13, hkB3_14, hkB3_15, hkB3_16, hzB3, hfrB3⟩,
    ⟨hp29_l, hl12, hk1_12⟩, ⟨hp31_l, hl13, hk1_13⟩, ⟨hp34_l, hl14, hk1_14⟩,
    ⟨hp37_l, hl15, hk1_15⟩, ⟨hp41_l, hl16, hk1_16⟩, ⟨hp42_l, hl_r3_131, hl_r1_2, hl_r5_3⟩, hCB3⟩ :=
    interpFwdR34_B3 y3_0 L.r0Hi L.r6Hi r3_132 b132 r1_1 L.r5 p28
      r1_2 r5_1 r5_2 r5_3 z7 w1c z8 z9 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42
      q12a q13 q14 q15b q16 k12 k13 k14 k15 k16
      (nodup_of_count_le_local hnd fun w => by have := hLw w; have := hCB1 w; have := hCB2 w; simp only [List.count_append] at *; omega)
      hr0_l hr6_l hl_r3_132 hl_r1_1 hr5_l (by omega)
      h12 hrp30 h13 he_r1_2 ha14 h14 hrp35 ha15 h15 hrp38 he_r5_1 he_r5_2 h16 he_r5_3
      y0r y1 y2 y3 hy0r hy1 hy2 hy3 sB2 mB3
      (by rw [hfrB2_in [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp),
              hfrB1_in [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp), hy3_0])
      ((regValue_congr L.r0Hi _ _ (fun q hq =>
        (hfrB2_in L.r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
        (hfrB1_in L.r0Hi (fun u => by simp only [List.count_append]; omega) q hq))).trans hv0)
      ((regValue_congr L.r6Hi _ _ (fun q hq =>
        (hfrB2_in L.r6Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
        (hfrB1_in L.r6Hi (fun u => by simp only [List.count_append]; omega) q hq))).trans hv6)
      hvB2_r3 hbB2_132
      ((regValue_congr r1_1 _ _ (hfrB2_in r1_1 (fun u => by simp only [List.count_append]; omega))).trans hvB1_r1)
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
      have := hle u; have := hLw u; have := hCB1 u; have := hCB2 u; simp only [List.count_append] at *; omega) hq)
  -- B4: REUSE public W4_Toom4_L2.interpFwdL2_B4 VERBATIM!
  obtain ⟨⟨sB4, hrB4, hphB4, hvB4_r2, hvB4_r5, hvB4_r4, hkB4_17, hkB4_18, hkB4_19, hkB4_20, hkB4_21, hzB4, hfrB4⟩,
    hp43_l, hl17, hk1_17, hp45_l, hl18, hk1_18, h19_pos, hp48_l, hl19, hk1_19,
    hp51_l, hl20, hk1_20, hp53_l, hl21, hk1_21, hp55_l, hl_r2_3, hl_r5_8, hl_r4_4, hCB4⟩ :=
    W4_Toom4_L2.interpFwdL2_B4 y3_0 L.r0Hi L.r6Hi r5_3 r2_2 r4_2 p42
      r2_3 r5_4 r5_5 r5_6 r5_7 r5_8 r4_3 r4_4 p43 p44 p45 p46 p47 p48 p49 p50 p51 p52 p53 p54 p55
      q17 q18 q19 q20 q21 k17 k18 k19 k20 k21
      (nodup_of_count_le_local hnd fun w => by have := hLw w; have := hCB1 w; have := hCB2 w; have := hCB3 w; simp only [List.count_append] at *; omega)
      hr0_l hr6_l hl_r5_3 hl_r2_2 hl_r4_2 (by omega)
      h17 he_r2_3 h18 he_r5_4 he_r5_5 h19 he_r5_6 he_r5_7 h20 he_r5_8 h21 he_r4_3 he_r4_4
      y0r y1 y2 y3 hy3 F sB3 mB4
      (by rw [hfrB3_in [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp),
              hfrB2_in [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp),
              hfrB1_in [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp), hy3_0])
      ((regValue_congr L.r0Hi _ _ (fun q hq =>
        (hfrB3_in L.r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
        ((hfrB2_in L.r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
         (hfrB1_in L.r0Hi (fun u => by simp only [List.count_append]; omega) q hq)))).trans hv0)
      ((regValue_congr L.r6Hi _ _ (fun q hq =>
        (hfrB3_in L.r6Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
        ((hfrB2_in L.r6Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
         (hfrB1_in L.r6Hi (fun u => by simp only [List.count_append]; omega) q hq)))).trans hv6)
      hvB3_r5
      ((regValue_congr r2_2 _ _ (fun q hq =>
        (hfrB3_in r2_2 (fun u => by simp only [List.count_append]; omega) q hq).trans
        (hfrB2_in r2_2 (fun u => by simp only [List.count_append]; omega) q hq))).trans hvB1_r2)
      ((regValue_congr r4_2 _ _ (fun q hq =>
        (hfrB3_in r4_2 (fun u => by simp only [List.count_append]; omega) q hq).trans
        (hfrB2_in r4_2 (fun u => by simp only [List.count_append]; omega) q hq))).trans hvB1_r4)
      hzB3
  rw [hrB4]
  have hfrB4_in : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ L.r0Hi ++ L.r6Hi ++ r3_131 ++ r1_2 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04 ++ keptWires k05 ++ keptWires k06 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14 ++ keptWires k15 ++ keptWires k16).count w) →
      ∀ q ∈ sub, sB4.basis q = sB3.basis q := fun sub hle q hq =>
    hfrB4 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hLw u; have := hCB1 u; have := hCB2 u; have := hCB3 u; simp only [List.count_append] at *; omega) hq)
  have hfr432 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ L.r0Hi ++ L.r6Hi ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04 ++ keptWires k05 ++ keptWires k06 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11).count w) →
      ∀ q ∈ sub, sB4.basis q = sB2.basis q := fun sub hle q hq =>
    (hfrB4_in sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq).trans
    (hfrB3_in sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq)
  refine ⟨⟨hr0_l, hl_r4_4, hl_r1_2, hl_r2_3, hl_r3_131, hl_r5_8, hr6_l⟩,
    by omega,
    List.perm_iff_count.mpr (fun w => by
      have := hCB1 w; have := hCB2 w; have := hCB3 w; have := hCB4 w
      simp only [W4_Toom4_Sem7a.interpRegsWires, interpKeptWiresR34, W4_Toom4_Sem7a.leafRegsWires, List.count_append] at *; omega),
    by rw [hphB4, hphB3, hphB2, hphB1],
    ⟨(regValue_congr L.r0Hi _ _ (fun q hq =>
       (hfr432 L.r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
       ((hfrB2_in L.r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
        (hfrB1_in L.r0Hi (fun u => by simp only [List.count_append]; omega) q hq)))).trans hv0,
     hvB4_r4,
     (regValue_congr r1_2 _ _ (hfrB4_in r1_2 (fun u => by simp only [List.count_append]; omega))).trans hvB3_r1,
     hvB4_r2,
     (regValue_congr r3_131 _ _ (hfrB4_in r3_131 (fun u => by simp only [List.count_append]; omega))).trans hvB3_r3,
     by rw [hfrB4_in [(r3_131.drop 130).headD 0] (fun u => by
            have := List.count_pos_iff.mpr (headD_drop_mem r3_131 130 (by omega))
            simp only [List.count_append, List.count_cons, List.count_nil]
            by_cases he : u = (r3_131.drop 130).headD 0
            · subst he; simp only [beq_self_eq_true, ↓reduceIte]; omega
            · rw [beq_false_of_ne (Ne.symm he)]; simp) _ (by simp), hbB3_130],
     hvB4_r5,
     (regValue_congr L.r6Hi _ _ (fun q hq =>
       (hfr432 L.r6Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
       ((hfrB2_in L.r6Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
        (hfrB1_in L.r6Hi (fun u => by simp only [List.count_append]; omega) q hq)))).trans hv6⟩,
    hzB4,
    ⟨⟨p2.length, p5.length, p8.length, p11.length, p13.length, p14.length, p16.length, p18.length,
      p22.length, p24.length, p26.length, p29.length, p31.length, p34.length, p37.length, p41.length,
      p43.length, p45.length, p48.length, p51.length, p53.length⟩,
     ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩,
     ⟨hl01, hl02, hl03, hl04, hl05, hl06, hl07, hl08, hl09, hl10, hl11,
      hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21⟩,
     ⟨hkB1_01.congr (fun q hq => (hfr432 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB2_in _ (fun u => by simp only [List.count_append]; omega) q hq)),
      hkB1_02.congr (fun q hq => (hfr432 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB2_in _ (fun u => by simp only [List.count_append]; omega) q hq)),
      hkB1_03.congr (fun q hq => (hfr432 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB2_in _ (fun u => by simp only [List.count_append]; omega) q hq)),
      hkB1_04.congr (fun q hq => (hfr432 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB2_in _ (fun u => by simp only [List.count_append]; omega) q hq)),
      hkB1_05.congr (fun q hq => (hfr432 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB2_in _ (fun u => by simp only [List.count_append]; omega) q hq)),
      hkB1_06.congr (fun q hq => (hfr432 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB2_in _ (fun u => by simp only [List.count_append]; omega) q hq)),
      hkB2_07.congr (hfr432 _ (fun u => by simp only [List.count_append]; omega)),
      hkB2_08.congr (hfr432 _ (fun u => by simp only [List.count_append]; omega)),
      hkB2_09.congr (hfr432 _ (fun u => by simp only [List.count_append]; omega)),
      hkB2_10.congr (hfr432 _ (fun u => by simp only [List.count_append]; omega)),
      hkB2_11.congr (hfr432 _ (fun u => by simp only [List.count_append]; omega)),
      hkB3_12.congr (fun q hq => (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq).symm),
      hkB3_13.congr (hfrB4_in _ (fun u => by simp only [List.count_append]; omega)),
      hkB3_14.congr (hfrB4_in _ (fun u => by simp only [List.count_append]; omega)),
      hkB3_15.congr (hfrB4_in _ (fun u => by simp only [List.count_append]; omega)),
      hkB3_16.congr (fun q hq => (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq).symm),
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
    have := hP14.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have ho16 := exactMul9KBC_spec r5_6 k16 p14
    (nodup_of_count_le_local hnd fun w => by have := hC14 w; simp only [List.count_append]; omega)
    (by omega) a16 (by rw [hl_r5_6]; exact hl16) (by omega) s0 m16 hz_p14 (by rw [hv_r5_6, hv5]; exact hk16)
  rw [he_p15] at ho16; dsimp only at ho16
  generalize hs1e : run q16 m16 s0 = s1 at *
  have hs1_r5_6 : regValue r5_6 s1.basis = 9 * (W4_Toom4_L2.ivL2_s y0r y1 y2 y3 / 2) := by
    have F16a := (W4_Toom4_L2.revL2_ops y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.1.2.2.2.2.2.2
    rw [ho16.2.1, hl_r5_6, hv_r5_6, hv5, Nat.mod_eq_of_lt F16a]
  have hC15 : ∀ w, r5_6.count w + p15.count w = r5_5.count w + (keptWires k16).count w + p13.count w := fun w => by
    have := hC14 w; have := ho16.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs1_p15_0 : AllZero p15 s1.basis := fun w hw => by
    have hm := ho16.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho16.2.2.1 w h1
    · rw [ho16.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC15 u; have := ho16.2.2.2.1.count_eq (a := u); simp only [List.count_append] at *; omega) h2)]
      exact hz_p14 w h2
  have hfr1_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r3_131 ++ r1 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14 ++ keptWires k15).count w) →
      ∀ q ∈ sub, s1.basis q = s0.basis q := fun sub hle q hq =>
    ho16.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC15 u; have := ho16.2.2.2.1.count_eq (a := u); simp only [List.count_append] at *; omega) hq)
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
    have := hC15 w; have := hP16.2.2.count_eq (a := w); have := hP17.2.2.count_eq (a := w)
    simp only [List.count_append] at *; omega
  clear hC15
  have ha18p := alloc3_perm p17 (by omega); rw [he_p18] at ha18p; dsimp only at ha18p
  have hpl_p18 : p18.length = a15 := by omega
  have hs1_w : AllZero [w1, z1, z2] s1.basis :=
    allZero_sub_r34 (fun w => by have := ha18p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hs1_p17_0
  have hs1_p18_0 : AllZero p18 s1.basis :=
    allZero_sub_r34 (fun w => by have := ha18p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hs1_p17_0
  have hC18 : ∀ w, r5_8.count w + [w1, z1, z2].count w + p18.count w =
      r5_5.count w + (keptWires k16).count w + p13.count w := fun w => by
    have := hC17 w; have := ha18p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC17
  have hs1_r5d6 : regValue (r5_8.drop 6) s1.basis = (W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 / 2 ^ 6 + 2 ^ 130 - iv_c0 y0r) % 2 ^ 130 := by
    rw [regValue_drop_eq, hs1_r5_8]
    have haux : ∀ a b : Nat, a < 2 ^ 136 → 2 ^ 6 * b ≤ a → (a - 2 ^ 6 * b) / 2 ^ 6 = (a / 2 ^ 6 + 2 ^ 130 - b) % 2 ^ 130 := fun a b ha hb => by omega
    have hO := (W4_Toom4_L2.revL2_ops y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1
    exact haux _ _ hO.1 hO.2.1
  have hnd15 : (w1 :: z1 :: z2 :: r0Hi ++ r5_8.drop 6 ++ keptWires k15 ++ p18).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC18 w; have := W4_Toom4_Sem.count_drop_le r5_8 6 w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hs1_r0 : regValue r0Hi s1.basis = (y0r * y0r + y0r) / 2 :=
    (regValue_congr r0Hi _ _ (hfr1_not r0Hi (fun u => by simp only [List.count_append]; omega))).trans hv0
  have ho15 := subKBCRev_r0_wrap_spec w1 z1 z2 r0Hi (r5_8.drop 6) k15 p18 hnd15 (by simp; omega) (by simp; omega)
    a15 (by simp [hl_r5_8]; exact hl15) (by omega) y0r (W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 / 2 ^ 6) hy0r
    (by have hr14 := (W4_Toom4_L2.revL2_ops y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1.1; simp only [List.length_drop, hl_r5_8]; omega) s1 m15
    (hs1_w w1 (by simp)) (hs1_w z1 (by simp)) (hs1_w z2 (by simp)) hs1_r0
    (by simpa [show (r5_8.drop 6).length = 130 by simp [hl_r5_8]] using hs1_r5d6)
    (hk15.congr (hfr1_not _ (fun u => by simp only [List.count_append]; omega))) hs1_p18_0
  rw [he_p19] at ho15; dsimp only at ho15
  generalize hs2e : run ([.X w1] ++ q15b ++ [.X w1]) m15 s1 = s2 at *
  have hrel20 := release_perm [w1, z1, z2] p19; rw [he_p20] at hrel20
  have hC20 : ∀ w, r5_8.count w + p20.count w =
      r5_5.count w + (keptWires k15).count w + (keptWires k16).count w + p13.count w := fun w => by
    have := hC18 w; have := ho15.2.2.2.1.count_eq (a := w); have := hrel20.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hs2_r5_8 : regValue r5_8 s2.basis = W4_Toom4_L2.ivL2_r14 y0r y1 y2 y3 := by
    rw [regValue_drop_take_split r5_8 6 s2.basis,
        regValue_congr (r5_8.take 6) _ _ (fun q hq => ho15.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC18 u; have := count_take_drop_eq r5_8 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq)),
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
        have := hC20 u; have := hrel20.2.count_eq (a := u); have := ho15.2.2.2.1.count_eq (a := u)
        have := W4_Toom4_Sem.count_drop_le r5_8 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans (hs1_w w hw))
      (fun w hw => by
        have hm := ho15.2.2.2.1.subset hw
        simp only [List.mem_append] at hm
        rcases hm with h1 | h2
        · exact ho15.2.2.1 w h1
        · rw [ho15.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
            have := hC20 u; have := hrel20.2.count_eq (a := u); have := ho15.2.2.2.1.count_eq (a := u)
            have := W4_Toom4_Sem.count_drop_le r5_8 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
          exact hs1_p18_0 w h2)
  have hfr2_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r3_131 ++ r1 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14).count w) →
      ∀ q ∈ sub, s2.basis q = s1.basis q := fun sub hle q hq =>
    ho15.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC18 u; have := W4_Toom4_Sem.count_drop_le r5_8 6 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  -- rev14: alloc1; subKBCRev; release1
  have ha21p := alloc1_perm p20 (by omega); rw [he_p21] at ha21p; dsimp only at ha21p
  have hpl_p21 : p21.length = a14 := by omega
  have hs2_z3 : s2.basis z3 = false := hs2_p20_0 z3 (ha21p.2.subset (by simp))
  have hs2_p21_0 : AllZero p21 s2.basis := fun w hw => hs2_p20_0 w (ha21p.2.subset (by simp [hw]))
  have hC21 : ∀ w, r5_8.count w + [z3].count w + p21.count w =
      r5_5.count w + (keptWires k15).count w + (keptWires k16).count w + p13.count w := fun w => by
    have := hC20 w; have := ha21p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  clear hC20
  have hs2_c6 : regValue (y3_0 :: z3 :: r6Hi) s2.basis = iv_c6 y3 := by
    rw [regValue_cons_eq, regValue_cons_eq,
        hfr2_not [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp),
        hfr1_not [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp), hy3_0,
        hs2_z3, Bool.toNat_false, Nat.zero_add,
        regValue_congr r6Hi _ _ (fun q hq =>
          (hfr2_not r6Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
          (hfr1_not r6Hi (fun u => by simp only [List.count_append]; omega) q hq)), hv6]
    exact c6_val_eq y3
  have hnd14 : (y3_0 :: z3 :: r6Hi ++ r5_8 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k14 ++ p21).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC21 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho14 := subKBCRev_spec (y3_0 :: z3 :: r6Hi) r5_8 k14 none none p21 hnd14 (by omega) (by simp; omega)
    a14 (by rw [hl_r5_8]; exact hl14) (by omega) (iv_c6 y3) (W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3) false
    (by rw [hl_r5_8]; exact (W4_Toom4_L2.revL2_ops y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1.2.2.2.2.1) s2 m14 hs2_p21_0 hs2_c6
    (by rw [hl_r5_8, hs2_r5_8, Bool.toNat_false, Nat.add_zero]; have hO := (W4_Toom4_L2.revL2_ops y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1.2.2.2; have := hO.1; have := hO.2.1; have := hO.2.2.1; omega)
    rfl (hk14.congr (fun q hq => (hfr2_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
      (hfr1_not _ (fun u => by simp only [List.count_append]; omega) q hq)))
  rw [he_p22] at ho14; dsimp only at ho14
  generalize hs3e : run q14 m14 s2 = s3 at *
  have hrel23 := release1_perm z3 p22; rw [he_p23] at hrel23
  have hC23 : ∀ w, r5_8.count w + p23.count w =
      r5_5.count w + (keptWires k14).count w + (keptWires k15).count w + (keptWires k16).count w + p13.count w := fun w => by
    have := hC21 w; have := ho14.2.2.2.2.1.count_eq (a := w); have := hrel23.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hs3_p23_0 : AllZero p23 s3.basis :=
    allZero_release1_r34 he_p23
      ((ho14.2.2.2.2.2 z3 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := [z3]) hnd (fun u => by
        have := hC21 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) (List.mem_cons_self))).trans hs2_z3)
      (fun w hw => by
        have hm := ho14.2.2.2.2.1.subset hw
        simp only [List.mem_append] at hm
        rcases hm with h1 | h2
        · exact ho14.2.2.2.1 w h1
        · rw [ho14.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
            have := hC21 u; have := hrel23.2.count_eq (a := u); have := ho14.2.2.2.2.1.count_eq (a := u)
            simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
          exact hs2_p21_0 w h2)
  have hfr3_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r3_131 ++ r1 ++ keptWires k12 ++ keptWires k13).count w) →
      ∀ q ∈ sub, s3.basis q = s2.basis q := fun sub hle q hq =>
    ho14.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC21 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  -- rev13: grow r1 1; addKBCRev r3_131 r1_1 k13
  have hP24 := grow_perm r1 1 p23 (by omega); rw [he_p24] at hP24; dsimp only at hP24
  have hl_r1_1 : r1_1.length = 131 := by omega
  have hpl_p24 : p24.length = a13 := by omega
  obtain ⟨hv_r1_1, hs3_p24_0⟩ := grow_val_allZero he_p24 (by omega) hs3_p23_0
  have hC24 : ∀ w, r1_1.count w + r5_8.count w + p24.count w =
      r1.count w + r5_5.count w + (keptWires k14).count w + (keptWires k15).count w + (keptWires k16).count w + p13.count w := fun w => by
    have := hC23 w; have := hP24.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  clear hC23
  have hfr31 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r3_131 ++ r1 ++ keptWires k12 ++ keptWires k13).count w) →
      ∀ q ∈ sub, s3.basis q = s0.basis q := fun sub hle q hq =>
    (hfr3_not sub hle q hq).trans ((hfr2_not sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq).trans
      (hfr1_not sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq))
  have hs3_r3 : regValue r3_131 s3.basis = ivR34_nc4_131 y1 y2 y3 :=
    (regValue_congr r3_131 _ _ (hfr31 r3_131 (fun u => by simp only [List.count_append]; omega))).trans hv3_131
  have hs3_r1_1 : regValue r1_1 s3.basis = (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3 + ivR34_nc4_131 y1 y2 y3) % 2 ^ 131 := by
    rw [hv_r1_1, regValue_congr r1 _ _ (hfr31 r1 (fun u => by simp only [List.count_append]; omega)), hv1]
    rw [Nat.add_comm]; exact (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.2.2.2.2.2.symm
  have hnd13 : (r3_131 ++ r1_1 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k13 ++ p24).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC24 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega
  have ho13 := addKBCRev_spec r3_131 r1_1 k13 none none p24 hnd13 (by omega) (by omega)
    a13 (by rw [hl_r1_1]; exact hl13) (by omega) (ivR34_nc4_131 y1 y2 y3) (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) false
    (by rw [hl_r1_1]; exact (W4_Toom4_L2.revL2_ops y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1.2.2.2.2.2.2.2.1) s3 m13 hs3_p24_0 hs3_r3
    (by rw [hl_r1_1, hs3_r1_1, Bool.toNat_false, Nat.add_zero])
    rfl (hk13.congr (hfr31 _ (fun u => by simp only [List.count_append]; omega)))
  rw [he_p25] at ho13; dsimp only at ho13
  generalize hs4e : run q13 m13 s3 = s4 at *
  have hC25 : ∀ w, r1_1.count w + r5_8.count w + p25.count w =
      r1.count w + r5_5.count w + (keptWires k13).count w + (keptWires k14).count w + (keptWires k15).count w + (keptWires k16).count w + p13.count w := fun w => by
    have := hC24 w; have := ho13.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs4_p25_0 : AllZero p25 s4.basis := fun w hw => by
    have hm := ho13.2.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho13.2.2.2.1 w h1
    · rw [ho13.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC24 u; have := ho13.2.2.2.2.1.count_eq (a := u); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) h2)]
      exact hs3_p24_0 w h2
  have hfr4_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r3_131 ++ r5_8 ++ keptWires k12).count w) →
      ∀ q ∈ sub, s4.basis q = s3.basis q := fun sub hle q hq =>
    ho13.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC24 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega) hq)
  -- rev12s: alloc2; CX b130 b131; CX b131 b132
  have ha26p := alloc2_perm p25 (by omega); rw [he_p26] at ha26p; dsimp only at ha26p
  have hpl_p26 : p26.length = a12 := by omega
  have hs4_b131 : s4.basis b131 = false := hs4_p25_0 b131 (ha26p.2.2.subset (by simp))
  have hs4_b132 : s4.basis b132 = false := hs4_p25_0 b132 (ha26p.2.2.subset (by simp))
  have hs4_p26_0 : AllZero p26 s4.basis := fun w hw => hs4_p25_0 w (ha26p.2.2.subset (by simp [hw]))
  have hC26 : ∀ w, r1_1.count w + r5_8.count w + [b131, b132].count w + p26.count w =
      r1.count w + r5_5.count w + (keptWires k13).count w + (keptWires k14).count w + (keptWires k15).count w + (keptWires k16).count w + p13.count w := fun w => by
    have := hC25 w; have := ha26p.2.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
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
      have := hC26 w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hne_131_132 : b131 ≠ b132 := by
    have := nodup_of_count_le_local (l₁ := [b131, b132]) hnd26 fun u => by simp only [List.count_append]; omega
    exact (List.nodup_cons.mp this).1 ∘ fun h => by rw [h]; simp
  have hne_130_131 : b130 ≠ b131 := fun he =>
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := r3_131) (sub2 := [b131, b132]) hnd26
      (fun u => by simp only [List.count_append]; omega)
      (headD_drop_mem r3_131 130 (by omega)) (by change b130 ∈ _; rw [he]; simp)
  have hne_130_132 : b130 ≠ b132 := fun he =>
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := r3_131) (sub2 := [b131, b132]) hnd26
      (fun u => by simp only [List.count_append]; omega)
      (headD_drop_mem r3_131 130 (by omega)) (by change b130 ∈ _; rw [he]; simp)
  have hs4_b130 : s4.basis b130 = decide (0 < iv_c4 y1 y2 y3) := by
    have hb_mem : b130 ∈ r3_131 := headD_drop_mem r3_131 130 (by omega)
    rw [hfr4_not r3_131 (fun u => by simp only [List.count_append]; omega) b130 hb_mem,
        hfr31 r3_131 (fun u => by simp only [List.count_append]; omega) b130 hb_mem, hb130]
  have hs5_b131 : s5.basis b131 = decide (0 < iv_c4 y1 y2 y3) := by
    rw [hcx2.2.2 b131 hne_131_132, hcx1.2.1, hs4_b131, hs4_b130]; simp
  have hs5_b132 : s5.basis b132 = decide (0 < iv_c4 y1 y2 y3) := by
    rw [hcx2.2.1, hcx1.2.2 b132 hne_131_132.symm, hs4_b132, hcx1.2.1, hs4_b131, hs4_b130]; simp
  have hfr5_not : ∀ q, q ≠ b131 → q ≠ b132 → s5.basis q = s4.basis q := fun q h1 h2 =>
    (hcx2.2.2 q h2).trans (hcx1.2.2 q h1)
  have hne_pair : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r3_131 ++ r1_1 ++ r5_8 ++ keptWires k12 ++ p26).count w) →
      ∀ q ∈ sub, q ≠ b131 ∧ q ≠ b132 := fun sub hle q hq =>
    ⟨fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub2 := [b131, b132]) hnd26 (fun u => by have := hle u; simp only [List.count_append] at *; omega) hq (by rw [he]; simp),
     fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub2 := [b131, b132]) hnd26 (fun u => by have := hle u; simp only [List.count_append] at *; omega) hq (by rw [he]; simp)⟩
  have hs5_r3_132 : regValue r3_132 s5.basis = ivR34_nc4_132 y1 y2 y3 := by
    show regValue (r3_131 ++ [b131]) s5.basis = _
    rw [regValue_append_eq, hr3_131, regValue_cons_eq, regValue_nil_eq, Nat.mul_zero, Nat.add_zero, hs5_b131,
        regValue_congr r3_131 _ _ (fun q hq =>
          (hfr5_not q (hne_pair r3_131 (fun u => by simp only [List.count_append]; omega) q hq).1
            (hne_pair r3_131 (fun u => by simp only [List.count_append]; omega) q hq).2).trans
          ((hfr4_not r3_131 (fun u => by simp only [List.count_append]; omega) q hq).trans
           (hfr31 r3_131 (fun u => by simp only [List.count_append]; omega) q hq))), hv3_131]
    have hc4_lt := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).l12
    unfold ivR34_nc4_131 ivR34_nc4_132
    by_cases h0 : iv_c4 y1 y2 y3 = 0
    · rw [h0]; simp
    · have : decide (0 < iv_c4 y1 y2 y3) = true := decide_eq_true (by omega)
      rw [this]; simp only [Bool.toNat_true, Nat.mul_one]; omega
  -- rev12a: exactMul3KBC r3_132 k12 p26
  have hl_r3_132 : r3_132.length = 132 := by simp [r3_132, hr3_131]
  have hs5_p26_0 : AllZero p26 s5.basis := fun w hw =>
    (hfr5_not w (hne_pair p26 (fun u => by simp only [List.count_append]; omega) w hw).1
      (hne_pair p26 (fun u => by simp only [List.count_append]; omega) w hw).2).trans (hs4_p26_0 w hw)
  have hs5_k12 : Div2kp1Kept 1 (regValue r3_132 s5.basis) k12 s5.basis := by
    rw [hs5_r3_132]
    exact hk12.congr (fun q hq =>
      ((hfr5_not q (hne_pair _ (fun u => by simp only [List.count_append]; omega) q hq).1
        (hne_pair _ (fun u => by simp only [List.count_append]; omega) q hq).2).trans
       ((hfr4_not _ (fun u => by simp only [List.count_append]; omega) q hq).trans
        (hfr31 _ (fun u => by simp only [List.count_append]; omega) q hq))).symm)
  have ho12 := exactMul3KBC_spec r3_132 k12 p26
    (nodup_of_count_le_local hnd26 fun w => by simp only [r3_132, List.count_append, List.count_cons, List.count_nil]; omega)
    (by omega) a12 (by rw [hl_r3_132]; exact hl12) (by omega) s5 m12 hs5_p26_0 hs5_k12
  rw [he_p27] at ho12; dsimp only at ho12
  generalize hs6e : run q12a m12 s5 = s6 at *
  have hC27 : ∀ w, r3_132.count w + [b132].count w + r1_1.count w + r5_8.count w + p27.count w =
      r3_131.count w + r1.count w + r5_5.count w + (keptWires k12).count w +
      (keptWires k13).count w + (keptWires k14).count w + (keptWires k15).count w +
      (keptWires k16).count w + p13.count w := fun w => by
    have := hC26 w; have := ho12.2.2.2.1.count_eq (a := w)
    simp only [r3_132, List.count_append, List.count_cons, List.count_nil] at *; omega
  have hs6_r3_132 : regValue r3_132 s6.basis = ivR34_n3c4 y1 y2 y3 % 2 ^ 132 := by
    rw [ho12.2.1, hl_r3_132, hs5_r3_132, (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.2.2.2.2.1.1]
    unfold ivR34_nc4_132; have := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).l12; omega
  have hs6_p27_0 : AllZero p27 s6.basis := fun w hw => by
    have hm := ho12.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho12.2.2.1 w h1
    · rw [ho12.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd26 (fun u => by
        simp only [r3_132, List.count_append, List.count_cons, List.count_nil]; omega) h2)]
      exact hs5_p26_0 w h2
  have hfr6_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([b132] ++ r1_1 ++ r5_8).count w) →
      ∀ q ∈ sub, s6.basis q = s5.basis q := fun sub hle q hq =>
    ho12.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd26 (fun u => by
      have := hle u; simp only [r3_132, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  have hfr_all : ∀ q, q ∉ r3_131 ++ r1 ++ r5_5 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14 ++ keptWires k15 ++ keptWires k16 ++ p13 →
      s6.basis q = s0.basis q := fun q hq => by
    have hq' : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r3_131 ++ r1 ++ r5_5 ++ keptWires k12 ++ keptWires k13 ++ keptWires k14 ++ keptWires k15 ++ keptWires k16 ++ p13).count w) → q ∉ sub :=
      fun sub hle hm => hq (count_mem_of_le hle hm)
    rw [ho12.2.2.2.2 q (hq' _ (fun u => by
          have := hC26 u; simp only [r3_132, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        hfr5_not q (fun he => hq' [b131, b132] (fun u => by
          have := hC26 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) (by rw [he]; simp))
          (fun he => hq' [b131, b132] (fun u => by
          have := hC26 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) (by rw [he]; simp)),
        ho13.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC24 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho14.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC21 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho15.2.2.2.2 q (hq' _ (fun u => by
          have := hC18 u; have := W4_Toom4_Sem.count_drop_le r5_8 6 u; simp only [List.count_append] at *; omega)),
        ho16.2.2.2.2 q (hq' _ (fun u => by
          have := hC14 u; simp only [List.count_append] at *; omega))]
  exact ⟨s6, rfl, by rw [ho12.1, hcx2.1, hcx1.1, ho13.1, ho14.1, ho15.1, ho16.1],
    hs6_r3_132,
    by rw [hfr6_not [b132] (fun u => by simp only [List.count_append]; omega) b132 (by simp), hs5_b132],
    (regValue_congr r1_1 _ _ (fun q hq =>
      (hfr6_not r1_1 (fun u => by simp only [List.count_append]; omega) q hq).trans
      (hfr5_not q (hne_pair r1_1 (fun u => by simp only [List.count_append]; omega) q hq).1
        (hne_pair r1_1 (fun u => by simp only [List.count_append]; omega) q hq).2))).trans ho13.2.1,
    (regValue_congr r5_8 _ _ (fun q hq =>
      (hfr6_not r5_8 (fun u => by simp only [List.count_append]; omega) q hq).trans
      ((hfr5_not q (hne_pair r5_8 (fun u => by simp only [List.count_append]; omega) q hq).1
        (hne_pair r5_8 (fun u => by simp only [List.count_append]; omega) q hq).2).trans
       (hfr4_not r5_8 (fun u => by simp only [List.count_append]; omega) q hq)))).trans ho14.2.1,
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
      have := ha28p.2.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) (q := b132) (by simp) (by rw [he]; simp)
  have hs1_b133 : s1.basis b133 = decide (0 < iv_c4 y1 y2 y3) := by rw [hcx.2.1, hs0_b133, hb132]; simp
  have hs1_r3_134 : regValue (r3_132 ++ [b132, b133]) s1.basis = ivR34_n3c4 y1 y2 y3 := by
    rw [regValue_append_eq, hr3_132, regValue_cons_eq, regValue_cons_eq, regValue_nil_eq, Nat.mul_zero, Nat.add_zero,
        hs1_b133, hcx.2.2 b132 hne_132_133, hb132,
        regValue_congr r3_132 _ _ (fun q hq => hcx.2.2 q (fun he => by
          exact W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := r3_132) (sub2 := [b133]) hnd (fun u => by
            have := ha28p.2.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq (by rw [he]; simp))),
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
        have := ha28p.2.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) hw (by rw [he]; simp))).trans (hs0_p28_0 w hw)
  have hP29 := lshiftAlloc_perm (r3_132 ++ [b132, b133]) 1 p28 (by omega); rw [he_p29] at hP29; dsimp only at hP29
  have hl_r3_135 : r3_135.length = 135 := by simp at hP29; omega
  have hpl_p29 : p29.length = a11 := by omega
  obtain ⟨hv_r3_135, hs1_p29_0⟩ := lshiftAlloc_val_allZero he_p29 (by omega) hs1_p28_0
  have hC29 : ∀ w, r3_135.count w + p29.count w = r3_132.count w + [b132].count w + p27.count w := fun w => by
    have := ha28p.2.count_eq (a := w); have := hP29.2.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hfr1_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r1_1 ++ r4_2 ++ r5_8 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10 ++ keptWires k11).count w) →
      ∀ q ∈ sub, s1.basis q = s0.basis q := fun sub hle q hq =>
    hcx.2.2 q (fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := sub) (sub2 := [b133]) hnd (fun u => by
      have := hle u; have := ha28p.2.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq (by rw [he]; simp))
  have hs1_r4_2 : regValue r4_2 s1.basis = iv_S2 y0r y1 y2 y3 :=
    (regValue_congr r4_2 _ _ (hfr1_not r4_2 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega))).trans hv4_2
  have hnd11 : (r4_2 ++ r3_135 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k11 ++ p29).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC29 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho11 := addKBCRev_spec r4_2 r3_135 k11 none none p29 hnd11 (by omega) (by omega)
    a11 (by rw [hl_r3_135]; exact hl11) (by omega) (iv_S2 y0r y1 y2 y3) ((2 * ivR34_nb9 y0r y1 y2 y3) % 2 ^ 135) false
    (by rw [hl_r3_135]; exact Nat.mod_lt _ (by decide)) s1 m11 hs1_p29_0 hs1_r4_2
    (by rw [hl_r3_135, hv_r3_135, hs1_r3_134, Bool.toNat_false, Nat.add_zero, Nat.add_comm]
        rw [Nat.pow_one, (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.2.2.2.1.1]; exact (Nat.mod_eq_of_lt (by unfold ivR34_n3c4; omega)).symm)
    rfl (hk11.congr (hfr1_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega)))
  rw [he_p30] at ho11; dsimp only at ho11
  generalize hs2e : run q11 m11 s1 = s2 at *
  have hC30 : ∀ w, r3_135.count w + p30.count w = r3_132.count w + [b132].count w + (keptWires k11).count w + p27.count w := fun w => by
    have := hC29 w; have := ho11.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs2_p30_0 : AllZero p30 s2.basis := fun w hw => by
    have hm := ho11.2.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho11.2.2.2.1 w h1
    · rw [ho11.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC30 u; have := ho11.2.2.2.2.1.count_eq (a := u); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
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
    have := hC30 w; have := hP31.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have hfr2_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r1_1 ++ r5_8 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09 ++ keptWires k10).count w) →
      ∀ q ∈ sub, s2.basis q = s0.basis q := fun sub hle q hq =>
    (ho11.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC30 u; have := ho11.2.2.2.2.1.count_eq (a := u); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
    (hfr1_not sub (fun u => by have := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq)
  -- rev10: subKBCRev r3_134b (r5_8.drop 2) k10
  have hs2_r5_8 : regValue r5_8 s2.basis = W4_Toom4_L2.ivL2_r10 y0r y1 y2 y3 :=
    (regValue_congr r5_8 _ _ (hfr2_not r5_8 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega))).trans hv5_8
  have hnd10 : (r3_134b ++ r5_8.drop 2 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k10 ++ p31).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC31 w; have := W4_Toom4_Sem.count_drop_le r5_8 2 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho10 := subKBCRev_spec r3_134b (r5_8.drop 2) k10 none none p31 hnd10 (by simp; omega) (by simp; omega)
    a10 (by simp [hr5_8]; exact hl10) (by omega) (ivR34_nb9 y0r y1 y2 y3) (W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 / 2 ^ 2) false
    (by have hlt : W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 < 2 ^ 136 := by
          have := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).f05; unfold W4_Toom4_L2.ivL2_r5s; omega
        simp [hr5_8]; omega)
    s2 m10 hs2_p31_0 hs2_r3_134b
    (by rw [regValue_drop_eq, hs2_r5_8, show (r5_8.drop 2).length = 134 by simp [hr5_8], Bool.toNat_false, Nat.add_zero]
        have h := (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.2.2.1; omega)
    rfl (hk10.congr (hfr2_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega)))
  rw [he_p32] at ho10; dsimp only at ho10
  generalize hs3e : run q10 m10 s2 = s3 at *
  have hC32 : ∀ w, r3_134b.count w + p32.count w =
      r3_132.count w + [b132].count w + (keptWires k10).count w + (keptWires k11).count w + p27.count w := fun w => by
    have := hC31 w; have := ho10.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs3_r5_8 : regValue r5_8 s3.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 := by
    rw [regValue_drop_take_split r5_8 2 s3.basis,
        regValue_congr (r5_8.take 2) _ _ (fun q hq => ho10.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC32 u; have := count_take_drop_eq r5_8 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)),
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
        have := hC32 u; have := ho10.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r5_8 2 u
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
      exact hs2_p31_0 w h2
  have hfr3_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r3_134b ++ r1_1 ++ keptWires k07 ++ keptWires k08 ++ keptWires k09).count w) →
      ∀ q ∈ sub, s3.basis q = s2.basis q := fun sub hle q hq =>
    ho10.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC32 u; have := ho10.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r5_8 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  -- rev09: lshiftAlloc 2; addKBCRev r0Hi (r3_136.drop 3) k09
  have hP33 := lshiftAlloc_perm r3_134b 2 p32 (by omega); rw [he_p33] at hP33; dsimp only at hP33
  have hl_r3_136 : r3_136.length = 136 := by omega
  have hpl_p33 : p33.length = a09 := by omega
  obtain ⟨hv_r3_136, hs3_p33_0⟩ := lshiftAlloc_val_allZero he_p33 (by omega) hs3_p32_0
  have hC33 : ∀ w, r3_136.count w + p33.count w =
      r3_132.count w + [b132].count w + (keptWires k10).count w + (keptWires k11).count w + p27.count w := fun w => by
    have := hC32 w; have := hP33.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs3_r3_136 : regValue r3_136 s3.basis = 2 ^ 2 * ivR34_nb9 y0r y1 y2 y3 := by
    rw [hv_r3_136, regValue_congr r3_134b _ _ (hfr3_not r3_134b (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega)), hs2_r3_134b]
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
    (hfr3_not sub (fun u => by have := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq).trans
    (hfr2_not sub (fun u => by have := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq)
  have hnd09 : (r0Hi ++ r3_136.drop 3 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k09 ++ p33).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC33 w; have := W4_Toom4_Sem.count_drop_le r3_136 3 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho09 := addKBCRev_spec r0Hi (r3_136.drop 3) k09 none none p33 hnd09 (by simp; omega) (by simp; omega)
    a09 (by simp [hl_r3_136]; exact hl09) (by omega) ((y0r * y0r + y0r) / 2) (ivR34_nb8 y0r y1 y2 y3 / 2) false
    (by unfold ivR34_nb8; simp [hl_r3_136]; omega) s3 m09 hs3_p33_0
    ((regValue_congr r0Hi _ _ (hfr30 r0Hi (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega))).trans hv0)
    (by simpa [show (r3_136.drop 3).length = 133 by simp [hl_r3_136]] using hs3_r3d3)
    rfl (hk09.congr (hfr30 _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega)))
  rw [he_p36] at ho09; dsimp only at ho09
  generalize hs4e : run q09 m09 s3 = s4 at *
  have hC36 : ∀ w, r3_136.count w + p36.count w =
      r3_132.count w + [b132].count w + (keptWires k09).count w + (keptWires k10).count w + (keptWires k11).count w + p27.count w := fun w => by
    have := hC33 w; have := ho09.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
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
        have := hC36 u; have := ho09.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r3_136 3 u
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
      exact hs3_p33_0 w h2
  have hfr4_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r1_1 ++ r5_8 ++ keptWires k07 ++ keptWires k08).count w) →
      ∀ q ∈ sub, s4.basis q = s3.basis q := fun sub hle q hq =>
    ho09.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC36 u; have := ho09.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r3_136 3 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  -- rev08: alloc1; addKBCRev (y3_0 :: z6 :: r6Hi) (r3_136.drop 6) k08; release1
  have ha37p := alloc1_perm p36 (by omega); rw [he_p37] at ha37p; dsimp only at ha37p
  have hpl_p37 : p37.length = a08 := by omega
  have hs4_z6 : s4.basis z6 = false := hs4_p36_0 z6 (ha37p.2.subset (by simp))
  have hs4_p37_0 : AllZero p37 s4.basis := fun w hw => hs4_p36_0 w (ha37p.2.subset (by simp [hw]))
  have hC37 : ∀ w, r3_136.count w + [z6].count w + p37.count w =
      r3_132.count w + [b132].count w + (keptWires k09).count w + (keptWires k10).count w + (keptWires k11).count w + p27.count w := fun w => by
    have := hC36 w; have := ha37p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hs4_c6 : regValue (y3_0 :: z6 :: r6Hi) s4.basis = iv_c6 y3 := by
    rw [regValue_cons_eq, regValue_cons_eq,
        hfr4_not [y3_0] (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) y3_0 (by simp),
        hfr30 [y3_0] (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) y3_0 (by simp), hy3_0,
        hs4_z6, Bool.toNat_false, Nat.zero_add,
        regValue_congr r6Hi _ _ (fun q hq =>
          (hfr4_not r6Hi (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) q hq).trans
          (hfr30 r6Hi (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) q hq)), hv6]
    exact c6_val_eq y3
  have hd24 : (r3_136.drop 2).drop 4 = r3_136.drop 6 := by rw [List.drop_drop]
  have hnd08 : (y3_0 :: z6 :: r6Hi ++ r3_136.drop 6 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k08 ++ p37).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC37 w; have := W4_Toom4_Sem.count_drop_le r3_136 6 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho08 := addKBCRev_spec (y3_0 :: z6 :: r6Hi) (r3_136.drop 6) k08 none none p37 hnd08 (by simp; omega) (by simp; omega)
    a08 (by simp [hl_r3_136]; exact hl08) (by omega) (iv_c6 y3) (ivR34_nb7 y0r y1 y2 y3 / 2 ^ 4) false
    (by unfold ivR34_nb7; simp [hl_r3_136]; omega) s4 m08 hs4_p37_0 hs4_c6
    (by rw [← hd24, regValue_drop_eq, hs4_r3d2, show ((r3_136.drop 2).drop 4).length = 130 by simp [hl_r3_136], Bool.toNat_false, Nat.add_zero]
        have h := (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.2.1; omega)
    rfl (hk08.congr (fun q hq => (hfr4_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) q hq).trans
      (hfr30 _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) q hq)))
  rw [he_p38] at ho08; dsimp only at ho08
  generalize hs5e : run q08 m08 s4 = s5 at *
  have hrel39 := release1_perm z6 p38; rw [he_p39] at hrel39
  have hC39 : ∀ w, r3_136.count w + p39.count w =
      r3_132.count w + [b132].count w + (keptWires k08).count w + (keptWires k09).count w + (keptWires k10).count w + (keptWires k11).count w + p27.count w := fun w => by
    have := hC37 w; have := ho08.2.2.2.2.1.count_eq (a := w); have := hrel39.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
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
        have := hC39 u; have := hrel39.2.count_eq (a := u); have := ho08.2.2.2.2.1.count_eq (a := u)
        have := W4_Toom4_Sem.count_drop_le r3_136 6 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) (q := z6) (by simp))).trans hs4_z6)
      (fun w hw => by
        have hm := ho08.2.2.2.2.1.subset hw
        simp only [List.mem_append] at hm
        rcases hm with h1 | h2
        · exact ho08.2.2.2.1 w h1
        · rw [ho08.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
            have := hC39 u; have := hrel39.2.count_eq (a := u); have := ho08.2.2.2.2.1.count_eq (a := u)
            have := W4_Toom4_Sem.count_drop_le r3_136 6 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
          exact hs4_p37_0 w h2)
  have hfr5_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r1_1 ++ keptWires k07).count w) →
      ∀ q ∈ sub, s5.basis q = s0.basis q := fun sub hle q hq =>
    (ho08.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC39 u; have := hrel39.2.count_eq (a := u); have := ho08.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r3_136 6 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
    ((hfr4_not sub (fun u => by have := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq).trans
     (hfr30 sub (fun u => by have := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq))
  -- rev07: addKBCRev r1_1 (r3_136.drop 2) k07
  have hnd07 : (r1_1 ++ r3_136.drop 2 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k07 ++ p39).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC39 w; have := W4_Toom4_Sem.count_drop_le r3_136 2 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho07 := addKBCRev_spec r1_1 (r3_136.drop 2) k07 none none p39 hnd07 (by simp; omega) (by simp; omega)
    a07 (by simp [hl_r3_136]; exact hl07) (by omega) (W4_Toom4_L2.ivL2_e1 y0r y1 y2 y3) (2 * ivR34_nr3 y0r y1 y2 y3) false
    (by have := (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.1; simp [hl_r3_136]; omega) s5 m07 hs5_p39_0
    ((regValue_congr r1_1 _ _ (hfr5_not r1_1 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega))).trans hv1_1)
    (by rw [hs5_r3d2, show (r3_136.drop 2).length = 134 by simp [hl_r3_136], Bool.toNat_false, Nat.add_zero]
        exact (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).2.2.1.symm)
    rfl (hk07.congr (hfr5_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega)))
  rw [he_p40] at ho07; dsimp only at ho07
  generalize hs6e : run q07 m07 s5 = s6 at *
  have hC40 : ∀ w, r3_136.count w + r5_8.count w + p40.count w =
      r3_132.count w + [b132].count w + r5_8.count w + (keptWires k07).count w +
      (keptWires k08).count w + (keptWires k09).count w + (keptWires k10).count w +
      (keptWires k11).count w + p27.count w := fun w => by
    have := hC39 w; have := ho07.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs6_p40_0 : AllZero p40 s6.basis := fun w hw => by
    have hm := ho07.2.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho07.2.2.2.1 w h1
    · rw [ho07.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC40 u; have := ho07.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r3_136 2 u
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
      exact hs5_p39_0 w h2
  have hs6_r3_low : ∀ j, j < 2 → s6.basis ((r3_136.drop j).headD 0) = false := fun j hj => by
    have hdisj : ∀ q, q = (r3_136.drop j).headD 0 → q ∉ r3_136.drop 2 ∧ q ∉ r3_136.drop 3 ∧ q ∉ r3_136.drop 6 := fun q hq => by
      rcases r3_136 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, t⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl_r3_136 <;> try omega
      have hnd3 : (a :: b :: c :: d :: e :: f :: t).Nodup :=
        nodup_of_count_le_local hnd fun u => by have := hC40 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
      interval_cases j <;> (simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons, List.mem_cons, not_or] at hq ⊢; subst hq; simp only [List.nodup_cons, List.mem_cons, not_or] at hnd3)
      · exact ⟨hnd3.1.2, hnd3.1.2.2, hnd3.1.2.2.2.2.2⟩
      · exact ⟨hnd3.2.1, hnd3.2.1.2, hnd3.2.1.2.2.2.2⟩
    have hm := headD_drop_mem r3_136 j (by omega); have hd := hdisj _ rfl
    rw [ho07.2.2.2.2.2 _ (by simp only [W4_Toom4_Sem.optL, List.append_nil, List.mem_append, not_or]; exact ⟨hd.1,
          W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hC39 u; have := ho07.2.2.2.2.1.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hm⟩),
        ho08.2.2.2.2.2 _ (by simp only [W4_Toom4_Sem.optL, List.append_nil, List.mem_append, not_or]; exact ⟨hd.2.2,
          W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
            have := hC39 u; have := hrel39.2.count_eq (a := u); have := ho08.2.2.2.2.1.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hm⟩),
        ho09.2.2.2.2.2 _ (by simp only [W4_Toom4_Sem.optL, List.append_nil, List.mem_append, not_or]; exact ⟨hd.2.1,
          W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
            have := hC39 u; have := hrel39.2.count_eq (a := u); have := ho08.2.2.2.2.1.count_eq (a := u)
            have := ha37p.2.count_eq (a := u); have := ho09.2.2.2.2.1.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hm⟩)]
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
    rw [ho07.2.2.2.2.2 q (hq' _ (fun u => by have := hC39 u; have := W4_Toom4_Sem.count_drop_le r3_136 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho08.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC39 u; have := hrel39.2.count_eq (a := u); have := ho08.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r3_136 6 u
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho09.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC39 u; have := hrel39.2.count_eq (a := u); have := ho08.2.2.2.2.1.count_eq (a := u); have := ha37p.2.count_eq (a := u)
          have := ho09.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r3_136 3 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho10.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC39 u; have := hrel39.2.count_eq (a := u); have := ho08.2.2.2.2.1.count_eq (a := u); have := ha37p.2.count_eq (a := u)
          have := ho09.2.2.2.2.1.count_eq (a := u); have := hP33.2.2.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r5_8 2 u
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho11.2.2.2.2.2 q (hq' _ (fun u => by
          have := hC30 u; have := ho11.2.2.2.2.1.count_eq (a := u)
          simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        hcx.2.2 q (fun he => hq' [b133] (fun u => by
          have := ha28p.2.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) (by rw [he]; simp))]
  exact ⟨s6, rfl, by rw [ho07.1, ho08.1, ho09.1, ho10.1, ho11.1, hcx.1],
    hs6_r3,
    (regValue_congr r5_8 _ _ (fun q hq =>
      (ho07.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := r5_8) hnd (fun u => by
        have := hC39 u; have := ho07.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r3_136 2 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
      ((ho08.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := r5_8) hnd (fun u => by
        have := hC39 u; have := hrel39.2.count_eq (a := u); have := ho08.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r3_136 6 u
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
       (ho09.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := r5_8) hnd (fun u => by
        have := hC39 u; have := hrel39.2.count_eq (a := u); have := ho08.2.2.2.2.1.count_eq (a := u); have := ha37p.2.count_eq (a := u)
        have := ho09.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r3_136 3 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq))))).trans hs3_r5_8,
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
    have := hP41.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have hnd06 : (r2_1 ++ r1 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k06 ++ p41).Nodup :=
    nodup_of_count_le_local hnd fun w => by have := hC41 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho06 := subKBCRev_spec r2_1 r1 k06 none none p41 hnd06 (by omega) (by omega)
    a06 (by rw [hl_r1]; exact hl06) (by omega) (iv_S1 y0r y1 y2 y3) (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) false
    (by rw [hl_r1]; exact ha4_lt) s0 m06 hz_p41 hv2_1
    (by rw [hl_r1, hv_r1, hv1_1, Bool.toNat_false, Nat.add_zero]; exact (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).f06.symm)
    rfl hk06
  rw [he_p42] at ho06; dsimp only at ho06
  generalize hs1e : run q06 m06 s0 = s1 at *
  have hC42 : ∀ w, r1.count w + p42.count w = r1_1.count w + (keptWires k06).count w + p40.count w := fun w => by
    have := hC41 w; have := ho06.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs1_p42_0 : AllZero p42 s1.basis := fun w hw => by
    have hm := ho06.2.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho06.2.2.2.1 w h1
    · rw [ho06.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC42 u; have := ho06.2.2.2.2.1.count_eq (a := u); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
      exact hz_p41 w h2
  have hfr1_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r2_1 ++ r3_136 ++ r4_2 ++ r5_8 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04 ++ keptWires k05).count w) →
      ∀ q ∈ sub, s1.basis q = s0.basis q := fun sub hle q hq =>
    ho06.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC42 u; have := ho06.2.2.2.2.1.count_eq (a := u); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  -- rev05: subKBCRev r1 (r5_8.drop 4) k05
  have hs1_r5_8 : regValue r5_8 s1.basis = W4_Toom4_L2.ivL2_r5s y0r y1 y2 y3 :=
    (regValue_congr r5_8 _ _ (hfr1_not r5_8 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega))).trans hv5_8
  have hnd05 : (r1 ++ r5_8.drop 4 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k05 ++ p42).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC42 w; have := W4_Toom4_Sem.count_drop_le r5_8 4 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho05 := subKBCRev_spec r1 (r5_8.drop 4) k05 none none p42 hnd05 (by simp; omega) (by simp; omega)
    a05 (by simp [hr5_8]; exact hl05) (by omega) (W4_Toom4_L2.ivL2_a4 y0r y1 y2 y3) (iv_r5 y0r y1 y2 y3 / 2 ^ 4) false
    (by simp [hr5_8]; omega) s1 m05 hs1_p42_0 ho06.2.1
    (by rw [regValue_drop_eq, hs1_r5_8, show (r5_8.drop 4).length = 132 by simp [hr5_8], Bool.toNat_false, Nat.add_zero]
        have := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).f05; omega)
    rfl (hk05.congr (hfr1_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)))
  rw [he_p43] at ho05; dsimp only at ho05
  generalize hs2e : run q05 m05 s1 = s2 at *
  have hC43 : ∀ w, r1.count w + p43.count w = r1_1.count w + (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have := hC42 w; have := ho05.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs2_r5_8 : regValue r5_8 s2.basis = iv_r5 y0r y1 y2 y3 := by
    rw [regValue_drop_take_split r5_8 4 s2.basis,
        regValue_congr (r5_8.take 4) _ _ (fun q hq => ho05.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hC43 u; have := count_take_drop_eq r5_8 4 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)),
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
        have := hC43 u; have := ho05.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r5_8 4 u
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
      exact hs1_p42_0 w h2
  have hfr2_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r1 ++ r2_1 ++ r3_136 ++ r4_2 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04).count w) →
      ∀ q ∈ sub, s2.basis q = s1.basis q := fun sub hle q hq =>
    ho05.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC43 u; have := ho05.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r5_8 4 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  -- rev04: alloc1; subKBCRev (y3_0 :: z7 :: r6Hi) r1 k04; release1
  have ha44p := alloc1_perm p43 (by omega); rw [he_p44] at ha44p; dsimp only at ha44p
  have hpl_p44 : p44.length = a04 := by omega
  have hs2_z7 : s2.basis z7 = false := hs2_p43_0 z7 (ha44p.2.subset (by simp))
  have hs2_p44_0 : AllZero p44 s2.basis := fun w hw => hs2_p43_0 w (ha44p.2.subset (by simp [hw]))
  have hC44 : ∀ w, r1.count w + [z7].count w + p44.count w =
      r1_1.count w + (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have := hC43 w; have := ha44p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hs2_c6 : regValue (y3_0 :: z7 :: r6Hi) s2.basis = iv_c6 y3 := by
    rw [regValue_cons_eq, regValue_cons_eq,
        hfr2_not [y3_0] (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) y3_0 (by simp),
        hfr1_not [y3_0] (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) y3_0 (by simp), hy3_0,
        hs2_z7, Bool.toNat_false, Nat.zero_add,
        regValue_congr r6Hi _ _ (fun q hq =>
          (hfr2_not r6Hi (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq).trans
          (hfr1_not r6Hi (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq)), hv6]
    exact c6_val_eq y3
  have hnd04 : (y3_0 :: z7 :: r6Hi ++ r1 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k04 ++ p44).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC44 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho04 := subKBCRev_spec (y3_0 :: z7 :: r6Hi) r1 k04 none none p44 hnd04 (by omega) (by simp; omega)
    a04 (by rw [hl_r1]; exact hl04) (by omega) (iv_c6 y3) (W4_Toom4_L2.ivL2_a3 y0r y1 y2 y3) false
    (by rw [hl_r1]; exact ha3_lt) s2 m04 hs2_p44_0 hs2_c6
    (by rw [hl_r1, regValue_congr r1 _ _ (hfr2_not r1 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)), ho06.2.1, Bool.toNat_false, Nat.add_zero]; exact (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).f04.symm)
    rfl (hk04.congr (fun q hq =>
      (hfr2_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq).trans
      (hfr1_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq)))
  rw [he_p45] at ho04; dsimp only at ho04
  generalize hs3e : run q04 m04 s2 = s3 at *
  have hrel46 := release1_perm z7 p45; rw [he_p46] at hrel46
  have hC46 : ∀ w, r1.count w + p46.count w =
      r1_1.count w + (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have := hC44 w; have := ho04.2.2.2.2.1.count_eq (a := w); have := hrel46.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hs3_p46_0 : AllZero p46 s3.basis :=
    allZero_release1_r34 he_p46
      ((ho04.2.2.2.2.2 z7 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count (sub1 := [z7]) hnd (fun u => by
        have := hC46 u; have := hrel46.2.count_eq (a := u); have := ho04.2.2.2.2.1.count_eq (a := u)
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) (q := z7) (by simp))).trans hs2_z7)
      (fun w hw => by
        have hm := ho04.2.2.2.2.1.subset hw
        simp only [List.mem_append] at hm
        rcases hm with h1 | h2
        · exact ho04.2.2.2.1 w h1
        · rw [ho04.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
            have := hC46 u; have := hrel46.2.count_eq (a := u); have := ho04.2.2.2.2.1.count_eq (a := u)
            simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
          exact hs2_p44_0 w h2)
  have hfr3_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r2_1 ++ r3_136 ++ r4_2 ++ r5_8 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03).count w) →
      ∀ q ∈ sub, s3.basis q = s2.basis q := fun sub hle q hq =>
    ho04.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC46 u; have := hrel46.2.count_eq (a := u); have := ho04.2.2.2.2.1.count_eq (a := u); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  -- rev03: alloc3; subKBCRev_r0_wrap_spec; release
  have ha47p := alloc3_perm p46 (by omega); rw [he_p47] at ha47p; dsimp only at ha47p
  have hpl_p47 : p47.length = a03 := by omega
  have hs3_w : AllZero [w1c, z8, z9] s3.basis :=
    allZero_sub_r34 (fun w => by have := ha47p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hs3_p46_0
  have hs3_p47_0 : AllZero p47 s3.basis :=
    allZero_sub_r34 (fun w => by have := ha47p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hs3_p46_0
  have hC47 : ∀ w, r1.count w + [w1c, z8, z9].count w + p47.count w =
      r1_1.count w + (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have := hC46 w; have := ha47p.2.count_eq (a := w); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hfr30_noR5 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r2_1 ++ r3_136 ++ r4_2 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03).count w) →
      ∀ q ∈ sub, s3.basis q = s0.basis q := fun sub hle q hq =>
    (hfr3_not sub (fun u => by have := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq).trans
    ((hfr2_not sub (fun u => by have := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq).trans
     (hfr1_not sub (fun u => by have := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq))
  have hnd03 : (w1c :: z8 :: z9 :: r0Hi ++ r1 ++ keptWires k03 ++ p47).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC47 w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho03 := subKBCRev_r0_wrap_spec w1c z8 z9 r0Hi r1 k03 p47 hnd03 (by omega) (by omega)
    a03 (by rw [hl_r1]; exact hl03) (by omega) y0r (iv_r1 y0r y1 y2 y3) hy0r (by rw [hl_r1]; exact hr1_lt)
    s3 m03 (hs3_w w1c (by simp)) (hs3_w z8 (by simp)) (hs3_w z9 (by simp))
    ((regValue_congr r0Hi _ _ (hfr30_noR5 r0Hi (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega))).trans hv0)
    (by rw [hl_r1, ho04.2.1]; exact (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).f03.symm)
    (hk03.congr (hfr30_noR5 _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega))) hs3_p47_0
  rw [he_p48] at ho03; dsimp only at ho03
  generalize hs4e : run ([.X w1c] ++ q03b ++ [.X w1c]) m03 s3 = s4 at *
  have hrel49 := release_perm [w1c, z8, z9] p48; rw [he_p49] at hrel49
  have hC49 : ∀ w, r1.count w + p49.count w =
      r1_1.count w + (keptWires k03).count w + (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have := hC47 w; have := ho03.2.2.2.1.count_eq (a := w); have := hrel49.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hs4_p49_0 : AllZero p49 s4.basis :=
    allZero_release_r34 he_p49
      (fun w hw => (ho03.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC49 u; have := hrel49.2.count_eq (a := u); have := ho03.2.2.2.1.count_eq (a := u)
        simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans (hs3_w w hw))
      (fun w hw => by
        have hm := ho03.2.2.2.1.subset hw
        simp only [List.mem_append] at hm
        rcases hm with h1 | h2
        · exact ho03.2.2.1 w h1
        · rw [ho03.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
            have := hC49 u; have := hrel49.2.count_eq (a := u); have := ho03.2.2.2.1.count_eq (a := u)
            simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
          exact hs3_p47_0 w h2)
  have hfr40_noR5 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r2_1 ++ r3_136 ++ r4_2 ++ keptWires k01 ++ keptWires k02).count w) →
      ∀ q ∈ sub, s4.basis q = s0.basis q := fun sub hle q hq =>
    (ho03.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC47 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
    (hfr30_noR5 sub (fun u => by have := hle u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq)
  -- rev02: subKBCRev (r3_136.drop 3) r4_2.tail k02
  rcases hr4_cons : r4_2 with _ | ⟨r4_0, r4_133⟩
  · simp [hr4_cons] at hr4_2
  simp only [hr4_cons, List.length_cons] at hr4_2
  have hr4_orig_eq : r4_orig = r4_0 :: (r4_133.drop 132).headD 0 :: r4_2w :: r4_133.take 132 := by
    dsimp only [r4_orig]; rw [hr4_cons]; simp only [List.headD_cons, List.tail_cons]
  simp only [hr4_cons, List.headD_cons, List.tail_cons] at *
  have hs4_r4_v : regValue (r4_0 :: r4_133) s4.basis = iv_S2 y0r y1 y2 y3 :=
    (regValue_congr (r4_0 :: r4_133) _ _ (hfr40_noR5 (r4_0 :: r4_133) (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega))).trans hv4_2
  have hs4_r4_0 : s4.basis r4_0 = false := by
    rw [regValue_cons_eq] at hs4_r4_v
    have hev := (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).1.2.1
    cases hb : s4.basis r4_0 <;> (simp [hb] at hs4_r4_v ⊢; try omega)
  have hs4_r4_133 : regValue r4_133 s4.basis = iv_S2 y0r y1 y2 y3 / 2 := by
    rw [regValue_cons_eq, hs4_r4_0, Bool.toNat_false, Nat.zero_add] at hs4_r4_v; omega
  have hs4_r3d3 : regValue (r3_136.drop 3) s4.basis = ivR34_nr3 y0r y1 y2 y3 :=
    (regValue_congr (r3_136.drop 3) _ _ (fun q hq => hfr40_noR5 r3_136 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q (List.mem_of_mem_drop hq))).trans hv3_136.2.2.2
  have hnd02 : (r3_136.drop 3 ++ r4_133 ++ W4_Toom4_Sem.optL none ++ W4_Toom4_Sem.optL none ++ keptWires k02 ++ p49).Nodup :=
    nodup_of_count_le_local hnd fun w => by
      have := hC49 w; have := W4_Toom4_Sem.count_drop_le r3_136 3 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho02 := subKBCRev_spec (r3_136.drop 3) r4_133 k02 none none p49 hnd02 (by omega) (by simp; omega)
    a02 (by rw [show r4_133.length = 133 by omega]; exact hl02) (by omega) (ivR34_nr3 y0r y1 y2 y3) (ivR34_nr4 y0r y1 y2 y3) false
    (by rw [show r4_133.length = 133 by omega]; unfold ivR34_nr4; exact Nat.mod_lt _ (by decide)) s4 m02 hs4_p49_0 hs4_r3d3
    (by rw [show r4_133.length = 133 by omega, hs4_r4_133, Bool.toNat_false, Nat.add_zero]; exact (r34_arith_facts y0r y1 y2 y3 hy0r hy1 hy2 hy3).1.1.symm)
    rfl (hk02.congr (hfr40_noR5 _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)))
  rw [he_p51] at ho02; dsimp only at ho02
  generalize hs5e : run q02 m02 s4 = s5 at *
  have hC51 : ∀ w, r1.count w + p51.count w =
      r1_1.count w + (keptWires k02).count w + (keptWires k03).count w + (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have := hC49 w; have := ho02.2.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs5_p51_0 : AllZero p51 s5.basis := fun w hw => by
    have hm := ho02.2.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho02.2.2.2.1 w h1
    · rw [ho02.2.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC51 u; have := ho02.2.2.2.2.1.count_eq (a := u); have := W4_Toom4_Sem.count_drop_le r3_136 3 u
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) h2)]
      exact hs4_p49_0 w h2
  have hfr5_not : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ r0Hi ++ r6Hi ++ r1 ++ r2_1 ++ r3_136 ++ [r4_0] ++ keptWires k01).count w) →
      ∀ q ∈ sub, s5.basis q = s4.basis q := fun sub hle q hq =>
    ho02.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hC49 u; have := W4_Toom4_Sem.count_drop_le r3_136 3 u
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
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
    have := hC51 w; have := ha52p.2.count_eq (a := w); have := hP53.2.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hs5_r1 : regValue r1 s5.basis = iv_r1 y0r y1 y2 y3 :=
    (regValue_congr r1 _ _ (hfr5_not r1 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega))).trans ho03.2.1
  have hs5_r2_2 : regValue r2_2 s5.basis = (iv_r1 y0r y1 y2 y3 + 2 ^ 132 - iv_r2 y0r y1 y2 y3) % 2 ^ 132 := by
    rw [hv_r2_2, regValue_congr r2_1 _ _ (fun q hq =>
      (hfr5_not r2_1 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq).trans
      (hfr40_noR5 r2_1 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq)), hv2_1]
    exact (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).f01.symm
  have hnd01 : (r1 ++ r2_2 ++ keptWires k01 ++ p53).Nodup :=
    nodup_of_count_le_local hnd fun w => by have := hC53 w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have ho01 := rsubKBCRev_spec r1 r2_2 k01 p53 hnd01 (by omega) (by omega)
    (a01 - 1) (by rw [hl_r2_2]; exact hl01) (by omega) (iv_r1 y0r y1 y2 y3) (iv_r2 y0r y1 y2 y3)
    (by rw [hl_r2_2]; omega) s5 m01 hs5_p53_0 hs5_r1 (by rw [hl_r2_2]; exact hs5_r2_2)
    (hk01.congr (fun q hq =>
      (hfr5_not _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq).trans
      (hfr40_noR5 _ (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq)))
  rw [he_p54] at ho01; dsimp only at ho01
  generalize hs6e : run q01 m01 s5 = s6 at *
  have hC54 : ∀ w, r1.count w + r2_2.count w + [r4_2w].count w + p54.count w =
      r1_1.count w + r2_1.count w + (keptWires k01).count w + (keptWires k02).count w + (keptWires k03).count w + (keptWires k04).count w + (keptWires k05).count w + (keptWires k06).count w + p40.count w := fun w => by
    have := hC53 w; have := ho01.2.2.2.1.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs6_p54_0 : AllZero p54 s6.basis := fun w hw => by
    have hm := ho01.2.2.2.1.subset hw
    simp only [List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ho01.2.2.1 w h1
    · rw [ho01.2.2.2.2 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC54 u; have := ho01.2.2.2.1.count_eq (a := u); simp only [List.count_append] at *; omega) h2)]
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
      have := hle u; have := hC53 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq)
  have hs6_r4 : NegR4Val y0r y1 y2 y3 r4_orig s6.basis := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [hr4_orig_eq, List.headD_cons]
      rw [hfr6_not [r4_0] (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) r4_0 (by simp),
          hfr5_not [r4_0] (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) r4_0 (by simp), hs4_r4_0]
    · simp only [hr4_orig_eq, List.drop_succ_cons, List.drop_zero, List.headD_cons]
      rw [hfr6_not [r4_2w] (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) r4_2w (by simp), hs5_r4_2w]
    · simp only [hr4_orig_eq, List.drop_succ_cons, List.drop_zero, List.headD_cons]
      have h_inv := r34_r4_133_inv hy0r hy1 hy2 hy3 (by omega : r4_133.length = 133) rfl ho02.2.1
      rw [regValue_congr (r4_133.take 132) _ _ (fun q hq => hfr6_not r4_133 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) q (List.mem_of_mem_take hq)),
          hfr6_not r4_133 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) _ (headD_drop_mem r4_133 132 (by omega))]
      exact h_inv
  have hs6_r3 : NegR3Val y0r y1 y2 y3 r3_136 s6.basis := by
    have hr3_eq : ∀ q ∈ r3_136, s6.basis q = s0.basis q := fun q hq =>
      (hfr6_not r3_136 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq).trans
      ((hfr5_not r3_136 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq).trans
       (hfr40_noR5 r3_136 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) q hq))
    exact ⟨(hr3_eq _ (headD_drop_mem r3_136 0 (by omega))).trans hv3_136.1,
           (hr3_eq _ (headD_drop_mem r3_136 1 (by omega))).trans hv3_136.2.1,
           (hr3_eq _ (headD_drop_mem r3_136 2 (by omega))).trans hv3_136.2.2.1,
           (regValue_congr (r3_136.drop 3) _ _ (fun q hq => hr3_eq q (List.mem_of_mem_drop hq))).trans hv3_136.2.2.2⟩
  have hfr_all : ∀ q, q ∉ r1_1 ++ r2_1 ++ (r4_0 :: r4_133) ++ r5_8 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04 ++ keptWires k05 ++ keptWires k06 ++ p40 →
      s6.basis q = s0.basis q := fun q hq => by
    have hq' : ∀ sub : List Wire, (∀ w, sub.count w ≤ (r1_1 ++ r2_1 ++ (r4_0 :: r4_133) ++ r5_8 ++ keptWires k01 ++ keptWires k02 ++ keptWires k03 ++ keptWires k04 ++ keptWires k05 ++ keptWires k06 ++ p40).count w) → q ∉ sub :=
      fun sub hle hm => hq (count_mem_of_le hle hm)
    rw [ho01.2.2.2.2 q (hq' _ (fun u => by have := hC53 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho02.2.2.2.2.2 q (hq' _ (fun u => by have := hC49 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho03.2.2.2.2 q (hq' _ (fun u => by have := hC47 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho04.2.2.2.2.2 q (hq' _ (fun u => by have := hC44 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho05.2.2.2.2.2 q (hq' _ (fun u => by have := hC42 u; have := W4_Toom4_Sem.count_drop_le r5_8 4 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)),
        ho06.2.2.2.2.2 q (hq' _ (fun u => by have := hC41 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega))]
  exact ⟨s6, rfl, by rw [ho01.1, ho02.1, ho03.1, ho04.1, ho05.1, ho06.1],
    (regValue_congr r1 _ _ (hfr6_not r1 (fun u => by simp only [List.count_append, List.count_cons, List.count_nil] at *; omega))).trans hs5_r1,
    hvr_r2_orig.trans ho01.2.1, hs6_r3, hs6_r4,
    (regValue_congr r5_8 _ _ (fun q hq =>
      (ho01.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC53 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
      ((ho02.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC49 u; have := W4_Toom4_Sem.count_drop_le r3_136 3 u
        simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
       ((ho03.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC47 u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
        (ho04.2.2.2.2.2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hC44 u; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)))))).trans hs2_r5_8,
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
      have := hIw w; have := hKw w; have := hl_p1.2.2.count_eq (a := w); have := hl_p2.2.2.count_eq (a := w)
      have := W4_Toom4_Sem.count_drop_le r4_2 5 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega)
    (by simp; omega) (by simp; omega) av.a21 (by rw [show (r4_2.drop 5).length = 129 by simp [hl_p2.1, hl_p1.1, hc1_l]]; exact hLay.l21) (by omega)
  rw [he_p3] at hQ3; dsimp only at hQ3
  have hpl_p3 : p3.length = av.a20 + 4 := by have := perm_len_kr_r34 hQ3; have := havRel.h21; omega
  have hl_p4 := grow_perm I.c5Hi 4 p3 (by omega); rw [he_p4] at hl_p4; dsimp only at hl_p4
  have hQ5 := exactMul15KBC_pool_perm r5_1 K.k20 p4
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hl_p1.2.2.count_eq (a := w); have := hl_p2.2.2.count_eq (a := w)
      have := hQ3.count_eq (a := w); have := hl_p4.2.2.count_eq (a := w); simp only [List.count_append] at *; omega)
    (by omega) av.a20 (by rw [show r5_1.length = 132 by omega]; exact hLay.l20) (by omega)
  rw [he_p5] at hQ5; dsimp only at hQ5
  have hpl_p5 : p5.length = av.a19 + 2 := by have := perm_len_kr_r34 hQ5; have := havRel.h20; omega
  have hl_p6 := grow_perm r5_1 1 p5 (by omega); rw [he_p6] at hl_p6; dsimp only at hl_p6
  have hl_p7 := lshiftAlloc_perm r5_2 1 p6 (by omega); rw [he_p7] at hl_p7; dsimp only at hl_p7
  have hQ8 := rsubKBCRev_pool_perm r4_2 r5_3 K.k19 p7
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hl_p1.2.2.count_eq (a := w); have := hl_p2.2.2.count_eq (a := w)
      have := hQ3.count_eq (a := w); have := hl_p4.2.2.count_eq (a := w); have := hQ5.count_eq (a := w)
      have := hl_p6.2.2.count_eq (a := w); have := hl_p7.2.2.count_eq (a := w); simp only [List.count_append] at *; omega)
    (by omega) (by omega) (av.a19 - 1) (by rw [show r5_3.length = 134 by omega]; exact hLay.l19) (by have := havRel.h19_pos; omega)
  rw [he_p8] at hQ8; dsimp only at hQ8
  have hpl_p8 : p8.length = av.a18 - 5 := by have := perm_len_kr_r34 hQ8; have := havRel.h19; omega
  have hl_p9 := shrinkTop_perm r5_3 4 p8 (by omega); rw [he_p9] at hl_p9; dsimp only at hl_p9
  have hl_p10 := rshiftRelease_perm r5_4 1 p9 (by omega); rw [he_p10] at hl_p10; dsimp only at hl_p10
  have hpl_p10 : p10.length = av.a18 := by have := havRel.h19; omega
  have hQ11 := subKBCRev_pool_perm I.c3 (r4_2.drop 2) K.k18 none none p10
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hl_p1.2.2.count_eq (a := w); have := hl_p2.2.2.count_eq (a := w)
      have := hQ3.count_eq (a := w); have := hl_p4.2.2.count_eq (a := w); have := hQ5.count_eq (a := w)
      have := hl_p6.2.2.count_eq (a := w); have := hl_p7.2.2.count_eq (a := w); have := hQ8.count_eq (a := w)
      have := hl_p9.2.2.count_eq (a := w); have := hl_p10.2.2.count_eq (a := w); have := W4_Toom4_Sem.count_drop_le r4_2 2 w
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega)
    (by simp; omega) (by simp; omega) av.a18 (by rw [show (r4_2.drop 2).length = 132 by simp [hl_p2.1, hl_p1.1, hc1_l]]; exact hLay.l18) (by omega)
  rw [he_p11] at hQ11; dsimp only at hQ11
  have hpl_p11 : p11.length = av.a17 + 1 := by have := perm_len_kr_r34 hQ11; have := havRel.h18; omega
  have hl_p12 := grow_perm I.c3 1 p11 (by omega); rw [he_p12] at hl_p12; dsimp only at hl_p12
  have hQ13 := subKBCRev_pool_perm r5_5 (r2_1.drop 1) K.k17 none none p12
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hl_p1.2.2.count_eq (a := w); have := hl_p2.2.2.count_eq (a := w)
      have := hQ3.count_eq (a := w); have := hl_p4.2.2.count_eq (a := w); have := hQ5.count_eq (a := w)
      have := hl_p6.2.2.count_eq (a := w); have := hl_p7.2.2.count_eq (a := w); have := hQ8.count_eq (a := w)
      have := hl_p9.2.2.count_eq (a := w); have := hl_p10.2.2.count_eq (a := w); have := hQ11.count_eq (a := w)
      have := hl_p12.2.2.count_eq (a := w); have := W4_Toom4_Sem.count_drop_le r2_1 1 w
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega)
    (by simp; omega) (by simp; omega) av.a17 (by rw [show (r2_1.drop 1).length = 130 by simp [hl_p12.1, hc3_l]]; exact hLay.l17) (by omega)
  rw [he_p13] at hQ13; dsimp only at hQ13
  have hpl_p13 : p13.length = av.a16 + 4 := by have := perm_len_kr_r34 hQ13; have := havRel.h17; omega
  have hCB4 : ∀ w, r4_2.count w + r2_1.count w + r5_5.count w + p13.count w =
      I.c1Hi.count w + I.c3.count w + I.c5Hi.count w + (keptWires K.k17).count w + (keptWires K.k18).count w +
      (keptWires K.k19).count w + (keptWires K.k20).count w + (keptWires K.k21).count w + pool.count w := fun w => by
    have := hl_p1.2.2.count_eq (a := w); have := hl_p2.2.2.count_eq (a := w)
    have := hQ3.count_eq (a := w); have := hl_p4.2.2.count_eq (a := w); have := hQ5.count_eq (a := w)
    have := hl_p6.2.2.count_eq (a := w); have := hl_p7.2.2.count_eq (a := w); have := hQ8.count_eq (a := w)
    have := hl_p9.2.2.count_eq (a := w); have := hl_p10.2.2.count_eq (a := w); have := hQ11.count_eq (a := w)
    have := hl_p12.2.2.count_eq (a := w); have := hQ13.count_eq (a := w); simp only [List.count_append] at *; omega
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
      (nodup_of_count_le_local hnd fun w => by have := hIw w; have := hKw w; simp only [List.count_append]; omega)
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
      have := hle u; have := hIw u; have := hKw u; simp only [List.count_append] at *; omega) hq)
  -- Peel pool lengths for B3
  have hl_p14 := grow_perm r5_5 4 p13 (by omega); rw [he_p14] at hl_p14; dsimp only at hl_p14
  have hQ15 := exactMul9KBC_pool_perm r5_6 K.k16 p14
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hl_p14.2.2.count_eq (a := w); simp only [List.count_append] at *; omega)
    (by omega) av.a16 (by rw [show r5_6.length = 133 by omega]; exact hLay.l16) (by omega)
  rw [he_p15] at hQ15; dsimp only at hQ15
  have hpl_p15 : p15.length = av.a15 + 6 := by have := perm_len_kr_r34 hQ15; have := havRel.h16; omega
  have hl_p16 := grow_perm r5_6 1 p15 (by omega); rw [he_p16] at hl_p16; dsimp only at hl_p16
  have hl_p17 := lshiftAlloc_perm r5_7 2 p16 (by omega); rw [he_p17] at hl_p17; dsimp only at hl_p17
  have ha18p := alloc3_perm p17 (by omega); rw [he_p18] at ha18p; dsimp only at ha18p
  have hQ19 := subKBCRev_pool_perm (w1 :: z1 :: z2 :: I.r0Hi) (r5_8.drop 6) K.k15 none none p18
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hl_p14.2.2.count_eq (a := w)
      have := hQ15.count_eq (a := w); have := hl_p16.2.2.count_eq (a := w); have := hl_p17.2.2.count_eq (a := w)
      have := ha18p.2.count_eq (a := w); have := W4_Toom4_Sem.count_drop_le r5_8 6 w
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by simp; omega) (by simp; omega) av.a15 (by rw [show (r5_8.drop 6).length = 130 by simp [hl_p17.1, hl_p16.1, hl_p14.1, hl_p10.1, hl_p9.1, hl_p7.1, hl_p6.1, hl_p4.1, hc5_l]]; exact hLay.l15) (by omega)
  rw [he_p19] at hQ19; dsimp only at hQ19
  have hrel20 := release_perm [w1, z1, z2] p19; rw [he_p20] at hrel20
  have hpl_p20 : p20.length = av.a14 + 1 := by have := perm_len_kr_r34 hQ19; have := havRel.h15; have := hrel20.1; have := ha18p.1; simp only [List.length_cons, List.length_nil] at *; omega
  have ha21p := alloc1_perm p20 (by omega); rw [he_p21] at ha21p; dsimp only at ha21p
  have hQ22 := subKBCRev_pool_perm (y3_0 :: z3 :: I.r6Hi) r5_8 K.k14 none none p21
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hl_p14.2.2.count_eq (a := w)
      have := hQ15.count_eq (a := w); have := hl_p16.2.2.count_eq (a := w); have := hl_p17.2.2.count_eq (a := w)
      have := ha18p.2.count_eq (a := w); have := hQ19.count_eq (a := w); have := hrel20.2.count_eq (a := w)
      have := ha21p.2.count_eq (a := w); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by simp; omega) av.a14 (by rw [show r5_8.length = 136 by omega]; exact hLay.l14) (by omega)
  rw [he_p22] at hQ22; dsimp only at hQ22
  have hrel23 := release1_perm z3 p22; rw [he_p23] at hrel23
  have hpl_p23 : p23.length = av.a13 + 1 := by have := perm_len_kr_r34 hQ22; have := havRel.h14; have := hrel23.1; have := ha21p.1; omega
  have hl_p24 := grow_perm I.c2 1 p23 (by omega); rw [he_p24] at hl_p24; dsimp only at hl_p24
  have hQ25 := addKBCRev_pool_perm I.c4 r1_1 K.k13 none none p24
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hl_p14.2.2.count_eq (a := w)
      have := hQ15.count_eq (a := w); have := hl_p16.2.2.count_eq (a := w); have := hl_p17.2.2.count_eq (a := w)
      have := ha18p.2.count_eq (a := w); have := hQ19.count_eq (a := w); have := hrel20.2.count_eq (a := w)
      have := ha21p.2.count_eq (a := w); have := hQ22.count_eq (a := w); have := hrel23.2.count_eq (a := w)
      have := hl_p24.2.2.count_eq (a := w); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) av.a13 (by rw [show r1_1.length = 131 by omega]; exact hLay.l13) (by omega)
  rw [he_p25] at hQ25; dsimp only at hQ25
  have hpl_p25 : p25.length = av.a12 + 2 := by have := perm_len_kr_r34 hQ25; have := havRel.h13; omega
  have ha26p := alloc2_perm p25 (by omega); rw [he_p26] at ha26p; dsimp only at ha26p
  have hQ27 := exactMul3KBC_pool_perm (I.c4 ++ [b131]) K.k12 p26
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hl_p14.2.2.count_eq (a := w)
      have := hQ15.count_eq (a := w); have := hl_p16.2.2.count_eq (a := w); have := hl_p17.2.2.count_eq (a := w)
      have := ha18p.2.count_eq (a := w); have := hQ19.count_eq (a := w); have := hrel20.2.count_eq (a := w)
      have := ha21p.2.count_eq (a := w); have := hQ22.count_eq (a := w); have := hrel23.2.count_eq (a := w)
      have := hl_p24.2.2.count_eq (a := w); have := hQ25.count_eq (a := w); have := ha26p.2.2.count_eq (a := w)
      simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by simp; omega) av.a12 (by rw [show (I.c4 ++ [b131]).length = 132 by simp [hc4_l]]; exact hLay.l12) (by omega)
  rw [he_p27] at hQ27; dsimp only at hQ27
  have hpl_p27 : p27.length = av.a11 + 2 := by have := perm_len_kr_r34 hQ27; have := havRel.h12; omega
  -- Run B3
  obtain ⟨sB3, hrB3, hphB3, hvB3_r3, hbB3_132, hvB3_r1, hvB3_r5, hzB3, hl_r3_132, hl_r1_1, hl_r5_8, hCB3, hfrB3⟩ :=
    revR34_B3 y3_0 I.r0Hi I.r6Hi I.c4 I.c2 r5_5 K.k12 K.k13 K.k14 K.k15 K.k16 p13
      r5_6 r5_7 r5_8 r1_1 w1 z1 z2 z3 b131 b132
      p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27
      q16 q15b q14 q13 q12a
      (nodup_of_count_le_local hnd fun w => by have := hIw w; have := hKw w; have := hCB4 w; simp only [List.count_append]; omega)
      hr0_l hr6_l hc4_l hc2_l (by omega)
      av.a11 av.a12 av.a13 av.a14 av.a15 av.a16
      hLay.l12 hLay.l13 hLay.l14 hLay.l15 hLay.l16
      hpl_p13 hpl_p15 hpl_p20 hpl_p23 hpl_p25 hpl_p27
      he_p14 he_p15 he_p16 he_p17 he_p18 he_p19 he_p20 he_p21 he_p22 he_p23 he_p24 he_p25 he_p26 he_p27
      y0r y1 y2 y3 hy0r hy1 hy2 hy3 sB4 mB3
      (by rw [hfrB4_in [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp), hy3_0])
      ((regValue_congr I.r0Hi _ _ (hfrB4_in I.r0Hi (fun u => by simp only [List.count_append]; omega))).trans hv0)
      ((regValue_congr I.r6Hi _ _ (hfrB4_in I.r6Hi (fun u => by simp only [List.count_append]; omega))).trans hv6)
      ((regValue_congr I.c4 _ _ (hfrB4_in I.c4 (fun u => by simp only [List.count_append]; omega))).trans hv_c4)
      (by rw [hfrB4_in I.c4 (fun u => by simp only [List.count_append]; omega) _ (headD_drop_mem I.c4 130 (by omega)), hb130])
      ((regValue_congr I.c2 _ _ (hfrB4_in I.c2 (fun u => by simp only [List.count_append]; omega))).trans hv_c2)
      hvB4_r5
      (hKb.b12.congr (fun q hq => (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq).symm))
      (hKb.b13.congr (hfrB4_in _ (fun u => by simp only [List.count_append]; omega)))
      (hKb.b14.congr (hfrB4_in _ (fun u => by simp only [List.count_append]; omega)))
      (hKb.b15.congr (hfrB4_in _ (fun u => by simp only [List.count_append]; omega)))
      (hKb.b16.congr (fun q hq => (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq).symm))
      hzB4
  rw [hrB3]
  have hfrB30 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ I.r0Hi ++ I.r6Hi ++ r4_2 ++ r2_1 ++
      keptWires K.k01 ++ keptWires K.k02 ++ keptWires K.k03 ++ keptWires K.k04 ++ keptWires K.k05 ++ keptWires K.k06 ++
      keptWires K.k07 ++ keptWires K.k08 ++ keptWires K.k09 ++ keptWires K.k10 ++ keptWires K.k11).count w) →
      ∀ q ∈ sub, sB3.basis q = sB4.basis q := fun sub hle q hq =>
    hfrB3 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hIw u; have := hKw u; have := hCB4 u; simp only [List.count_append] at *; omega) hq)
  -- Peel pool lengths for B2
  have ha28p := alloc1_perm p27 (by omega); rw [he_p28] at ha28p; dsimp only at ha28p
  have hl_p29 := lshiftAlloc_perm (I.c4 ++ [b131] ++ [b132, b133]) 1 p28 (by omega); rw [he_p29] at hl_p29; dsimp only at hl_p29
  have hl_r3_135 : r3_135.length = 135 := by simp [hl_p29.1, hc4_l]
  have hQ30 := addKBCRev_pool_perm r4_2 r3_135 K.k11 none none p29
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w
      have := ha28p.2.count_eq (a := w); have := hl_p29.2.2.count_eq (a := w)
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) av.a11 (by rw [show r3_135.length = 135 by simp [hl_p29.1, hc4_l]]; exact hLay.l11) (by omega)
  rw [he_p30] at hQ30; dsimp only at hQ30
  have hl_p31 := rshiftRelease_perm r3_135 1 p30 (by omega); rw [he_p31] at hl_p31; dsimp only at hl_p31
  have hl_r3_134b : r3_134b.length = 134 := by omega
  have hpl_p31 : p31.length = av.a10 := by have := perm_len_kr_r34 hQ30; have := havRel.h11; have := hl_p31.2.1; have := hl_p29.2.1; have := ha28p.1; omega
  have hQ32 := subKBCRev_pool_perm r3_134b (r5_8.drop 2) K.k10 none none p31
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w
      have := ha28p.2.count_eq (a := w); have := hl_p29.2.2.count_eq (a := w); have := hQ30.count_eq (a := w)
      have := hl_p31.2.2.count_eq (a := w); have := W4_Toom4_Sem.count_drop_le r5_8 2 w
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by simp; omega) (by simp; omega) av.a10 (by rw [show (r5_8.drop 2).length = 134 by simp [hl_r5_8]]; exact hLay.l10) (by omega)
  rw [he_p32] at hQ32; dsimp only at hQ32
  have hpl_p32 : p32.length = av.a09 + 2 := by have := perm_len_kr_r34 hQ32; have := havRel.h10; omega
  have hl_p33 := lshiftAlloc_perm r3_134b 2 p32 (by omega); rw [he_p33] at hl_p33; dsimp only at hl_p33
  have hl_r3_136_l : r3_136.length = 136 := by omega
  have hQ36 := addKBCRev_pool_perm I.r0Hi (r3_136.drop 3) K.k09 none none p33
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w
      have := ha28p.2.count_eq (a := w); have := hl_p29.2.2.count_eq (a := w); have := hQ30.count_eq (a := w)
      have := hl_p31.2.2.count_eq (a := w); have := hQ32.count_eq (a := w); have := hl_p33.2.2.count_eq (a := w)
      have := W4_Toom4_Sem.count_drop_le r3_136 3 w; simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by simp; omega) (by simp; omega) av.a09 (by rw [show (r3_136.drop 3).length = 133 by simp [hl_p33.1, hl_p31.1, hl_p29.1, hc4_l]]; exact hLay.l09) (by omega)
  rw [he_p36] at hQ36; dsimp only at hQ36
  have hpl_p36 : p36.length = av.a08 + 1 := by have := perm_len_kr_r34 hQ36; have := havRel.h09; omega
  have ha37p := alloc1_perm p36 (by omega); rw [he_p37] at ha37p; dsimp only at ha37p
  have hQ38 := addKBCRev_pool_perm (y3_0 :: z6 :: I.r6Hi) (r3_136.drop 6) K.k08 none none p37
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w
      have := ha28p.2.count_eq (a := w); have := hl_p29.2.2.count_eq (a := w); have := hQ30.count_eq (a := w)
      have := hl_p31.2.2.count_eq (a := w); have := hQ32.count_eq (a := w); have := hl_p33.2.2.count_eq (a := w)
      have := hQ36.count_eq (a := w); have := ha37p.2.count_eq (a := w); have := W4_Toom4_Sem.count_drop_le r3_136 6 w
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by simp; omega) (by simp; omega) av.a08 (by rw [show (r3_136.drop 6).length = 130 by simp [hl_p33.1, hl_p31.1, hl_p29.1, hc4_l]]; exact hLay.l08) (by omega)
  rw [he_p38] at hQ38; dsimp only at hQ38
  have hrel39 := release1_perm z6 p38; rw [he_p39] at hrel39
  have hpl_p39 : p39.length = av.a07 := by have := perm_len_kr_r34 hQ38; have := havRel.h08; have := hrel39.1; have := ha37p.1; omega
  have hQ40 := addKBCRev_pool_perm r1_1 (r3_136.drop 2) K.k07 none none p39
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w
      have := ha28p.2.count_eq (a := w); have := hl_p29.2.2.count_eq (a := w); have := hQ30.count_eq (a := w)
      have := hl_p31.2.2.count_eq (a := w); have := hQ32.count_eq (a := w); have := hl_p33.2.2.count_eq (a := w)
      have := hQ36.count_eq (a := w); have := ha37p.2.count_eq (a := w); have := hQ38.count_eq (a := w)
      have := hrel39.2.count_eq (a := w); have := W4_Toom4_Sem.count_drop_le r3_136 2 w
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by simp; omega) (by simp; omega) av.a07 (by rw [show (r3_136.drop 2).length = 134 by simp [hl_p33.1, hl_p31.1, hl_p29.1, hc4_l]]; exact hLay.l07) (by omega)
  rw [he_p40] at hQ40; dsimp only at hQ40
  have hpl_p40 : p40.length = av.a06 + 1 := by have := perm_len_kr_r34 hQ40; have := havRel.h07; omega
  -- Run B2
  obtain ⟨sB2, hrB2, hphB2, hvB2_r3, hvB2_r5, hzB2, hl_r3_136, hCB2, hfrB2⟩ :=
    revR34_B2 y3_0 I.r0Hi I.r6Hi (I.c4 ++ [b131]) b132 r1_1 r4_2 r5_8
      K.k07 K.k08 K.k09 K.k10 K.k11 p27 b133 z6 r3_135 r3_134b r3_136
      p28 p29 p30 p31 p32 p33 p36 p37 p38 p39 p40 q11 q10 q09 q08 q07
      (nodup_of_count_le_local hnd fun w => by have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w; simp only [List.count_append] at *; omega)
      hr0_l hr6_l hl_r3_132 hl_r1_1 (by omega) hl_r5_8
      av.a06 av.a07 av.a08 av.a09 av.a10 av.a11
      hLay.l07 hLay.l08 hLay.l09 hLay.l10 hLay.l11
      hpl_p27 hpl_p31 hpl_p32 hpl_p36 hpl_p39 hpl_p40
      he_p28 he_p29 he_p30 he_p31 he_p32 he_p33 he_p36 he_p37 he_p38 he_p39 he_p40
      y0r y1 y2 y3 hy0r hy1 hy2 hy3 sB3 mB2
      (by rw [hfrB30 [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp),
              hfrB4_in [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp), hy3_0])
      ((regValue_congr I.r0Hi _ _ (fun q hq =>
        (hfrB30 I.r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
        (hfrB4_in I.r0Hi (fun u => by simp only [List.count_append]; omega) q hq))).trans hv0)
      ((regValue_congr I.r6Hi _ _ (fun q hq =>
        (hfrB30 I.r6Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
        (hfrB4_in I.r6Hi (fun u => by simp only [List.count_append]; omega) q hq))).trans hv6)
      hvB3_r3 hbB3_132 hvB3_r1
      ((regValue_congr r4_2 _ _ (hfrB30 r4_2 (fun u => by simp only [List.count_append]; omega))).trans hvB4_r4)
      hvB3_r5
      (hKb.b07.congr (fun q hq => (hfrB30 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq)))
      (hKb.b08.congr (fun q hq => (hfrB30 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq)))
      (hKb.b09.congr (fun q hq => (hfrB30 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq)))
      (hKb.b10.congr (fun q hq => (hfrB30 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq)))
      (hKb.b11.congr (fun q hq => (hfrB30 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq)))
      hzB3
  rw [hrB2]
  have hfrB20 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ I.r0Hi ++ I.r6Hi ++ r1_1 ++ r2_1 ++ r4_2 ++
      keptWires K.k01 ++ keptWires K.k02 ++ keptWires K.k03 ++ keptWires K.k04 ++ keptWires K.k05 ++ keptWires K.k06).count w) →
      ∀ q ∈ sub, sB2.basis q = sB3.basis q := fun sub hle q hq =>
    hfrB2 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hIw u; have := hKw u; have := hCB4 u; have := hCB3 u; simp only [List.count_append] at *; omega) hq)
  -- Peel pool lengths for B1
  have hl_p41 := grow_perm r1_1 1 p40 (by omega); rw [he_p41] at hl_p41; dsimp only at hl_p41
  have hQ42 := subKBCRev_pool_perm r2_1 r1 K.k06 none none p41
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w; have := hCB2 w
      have := hl_p41.2.2.count_eq (a := w); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) av.a06 (by rw [show r1.length = 132 by omega]; exact hLay.l06) (by omega)
  rw [he_p42] at hQ42; dsimp only at hQ42
  have hpl_p42 : p42.length = av.a05 := by have := perm_len_kr_r34 hQ42; have := havRel.h06; have := hl_p41.2.1; omega
  have hQ43 := subKBCRev_pool_perm r1 (r5_8.drop 4) K.k05 none none p42
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w; have := hCB2 w
      have := hl_p41.2.2.count_eq (a := w); have := hQ42.count_eq (a := w); have := W4_Toom4_Sem.count_drop_le r5_8 4 w
      simp only [W4_Toom4_Sem.optL, List.count_append, List.count_nil] at *; omega)
    (by simp; omega) (by simp; omega) av.a05 (by rw [show (r5_8.drop 4).length = 132 by simp [hl_r5_8]]; exact hLay.l05) (by omega)
  rw [he_p43] at hQ43; dsimp only at hQ43
  have hpl_p43 : p43.length = av.a04 + 1 := by have := perm_len_kr_r34 hQ43; have := havRel.h05; omega
  have ha44p := alloc1_perm p43 (by omega); rw [he_p44] at ha44p; dsimp only at ha44p
  have hQ45 := subKBCRev_pool_perm (y3_0 :: z7 :: I.r6Hi) r1 K.k04 none none p44
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w; have := hCB2 w
      have := hl_p41.2.2.count_eq (a := w); have := hQ42.count_eq (a := w); have := hQ43.count_eq (a := w)
      have := ha44p.2.count_eq (a := w); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by simp; omega) av.a04 (by rw [show r1.length = 132 by omega]; exact hLay.l04) (by omega)
  rw [he_p45] at hQ45; dsimp only at hQ45
  have hrel46 := release1_perm z7 p45; rw [he_p46] at hrel46
  have hpl_p46 : p46.length = av.a03 + 3 := by have := perm_len_kr_r34 hQ45; have := havRel.h04; have := hrel46.1; have := ha44p.1; omega
  have ha47p := alloc3_perm p46 (by omega); rw [he_p47] at ha47p; dsimp only at ha47p
  have hQ48 := subKBCRev_pool_perm (w1c :: z8 :: z9 :: I.r0Hi) r1 K.k03 none none p47
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w; have := hCB2 w
      have := hl_p41.2.2.count_eq (a := w); have := hQ42.count_eq (a := w); have := hQ43.count_eq (a := w)
      have := ha44p.2.count_eq (a := w); have := hQ45.count_eq (a := w); have := hrel46.2.count_eq (a := w)
      have := ha47p.2.count_eq (a := w); simp only [W4_Toom4_Sem.optL, List.count_append, List.count_cons, List.count_nil] at *; omega)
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
      (nodup_of_count_le_local hnd fun w => by have := hIw w; have := hKw w; have := hCB4 w; have := hCB3 w; have := hCB2 w; simp only [List.count_append] at *; omega)
      hr0_l hr6_l hl_r1_1 (by omega) hl_r3_136 (by omega) hl_r5_8
      (av.a01 + K.k01.length + 2) av.a01 av.a02 av.a03 av.a04 av.a05 av.a06
      hLay.l01 havRel.h01_pos hLay.l02 hLay.l03 hLay.l04 hLay.l05 hLay.l06
      hpl_p40 hpl_p42 hpl_p43 hpl_p46 hpl_p49 hpl_p51 hpl_p54 h_hav0_ge
      he_p41 he_p42 he_p43 he_p44 he_p45 he_p46 he_p47 he_p48 he_p49 he_p51 he_p52 he_p53 he_p54 he_p55
      y0r y1 y2 y3 hy0r hy1 hy2 hy3 sB2 mB1
      (by rw [hfrB20 [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp),
              hfrB30 [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp),
              hfrB4_in [y3_0] (fun u => by simp only [List.count_append]; omega) y3_0 (by simp), hy3_0])
      ((regValue_congr I.r0Hi _ _ (fun q hq =>
        (hfrB20 I.r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
        ((hfrB30 I.r0Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
         (hfrB4_in I.r0Hi (fun u => by simp only [List.count_append]; omega) q hq)))).trans hv0)
      ((regValue_congr I.r6Hi _ _ (fun q hq =>
        (hfrB20 I.r6Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
        ((hfrB30 I.r6Hi (fun u => by simp only [List.count_append]; omega) q hq).trans
         (hfrB4_in I.r6Hi (fun u => by simp only [List.count_append]; omega) q hq)))).trans hv6)
      ((regValue_congr r1_1 _ _ (hfrB20 r1_1 (fun u => by simp only [List.count_append]; omega))).trans hvB3_r1)
      ((regValue_congr r2_1 _ _ (fun q hq =>
        (hfrB20 r2_1 (fun u => by simp only [List.count_append]; omega) q hq).trans
        (hfrB30 r2_1 (fun u => by simp only [List.count_append]; omega) q hq))).trans hvB4_r2)
      hvB2_r3
      ((regValue_congr r4_2 _ _ (fun q hq =>
        (hfrB20 r4_2 (fun u => by simp only [List.count_append]; omega) q hq).trans
        (hfrB30 r4_2 (fun u => by simp only [List.count_append]; omega) q hq))).trans hvB4_r4)
      hvB2_r5
      (hKb.b01.congr (fun q hq => (hfrB20 _ (fun u => by simp only [List.count_append]; omega) q hq).trans ((hfrB30 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq))))
      (hKb.b02.congr (fun q hq => (hfrB20 _ (fun u => by simp only [List.count_append]; omega) q hq).trans ((hfrB30 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq))))
      (hKb.b03.congr (fun q hq => (hfrB20 _ (fun u => by simp only [List.count_append]; omega) q hq).trans ((hfrB30 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq))))
      (hKb.b04.congr (fun q hq => (hfrB20 _ (fun u => by simp only [List.count_append]; omega) q hq).trans ((hfrB30 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq))))
      (hKb.b05.congr (fun q hq => (hfrB20 _ (fun u => by simp only [List.count_append]; omega) q hq).trans ((hfrB30 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq))))
      (hKb.b06.congr (fun q hq => (hfrB20 _ (fun u => by simp only [List.count_append]; omega) q hq).trans ((hfrB30 _ (fun u => by simp only [List.count_append]; omega) q hq).trans (hfrB4_in _ (fun u => by simp only [List.count_append]; omega) q hq))))
      hzB2
  rw [hrB1]
  have hfrB10 : ∀ sub : List Wire, (∀ w, sub.count w ≤ ([y3_0] ++ I.r0Hi ++ I.r6Hi).count w) →
      ∀ q ∈ sub, sB1.basis q = s0.basis q := fun sub hle q hq =>
    (hfrB1 q (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hle u; have := hIw u; have := hKw u; have := hCB4 u; have := hCB3 u; have := hCB2 u; simp only [List.count_append] at *; omega) hq)).trans
    ((hfrB20 sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq).trans
    ((hfrB30 sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq).trans
     (hfrB4_in sub (fun u => by have := hle u; simp only [List.count_append] at *; omega) q hq)))
  refine ⟨⟨hr0_l, hl_r1, hl_r2_orig, hl_r3_136, hl_r4_orig, hl_r5_8, hr6_l⟩,
    List.perm_iff_count.mpr (fun w => by
      simp only [W4_Toom4_Sem7a.leafRegsWires, W4_Toom4_Sem7a.interpRegsWires, interpKeptWiresR34, List.count_append]
      have := hCB4 w; have := hCB3 w; have := hCB2 w; have := hCB1 w; omega),
    by rw [hphB1, hphB2, hphB3, hphB4],
    ⟨(regValue_congr I.r0Hi _ _ (hfrB10 I.r0Hi (fun u => by simp only [List.count_append]; omega))).trans hv0,
     hvB1_r1, hvB1_r2, hvB1_r3, hvB1_r4, hvB1_r5,
     (regValue_congr I.r6Hi _ _ (hfrB10 I.r6Hi (fun u => by simp only [List.count_append]; omega))).trans hv6⟩,
    hzB1,
    fun q hq => by
      have hq4 : q ∉ I.c1Hi ++ I.c3 ++ I.c5Hi ++ keptWires K.k17 ++ keptWires K.k18 ++ keptWires K.k19 ++ keptWires K.k20 ++ keptWires K.k21 ++ pool :=
        fun hm => hq (count_mem_of_le (fun u => by have := hIw u; have := hKw u; simp only [List.count_append] at *; omega) hm)
      have hq3 : q ∉ I.c4 ++ I.c2 ++ r5_5 ++ keptWires K.k12 ++ keptWires K.k13 ++ keptWires K.k14 ++ keptWires K.k15 ++ keptWires K.k16 ++ p13 :=
        fun hm => hq (count_mem_of_le (fun u => by have := hIw u; have := hKw u; have := hCB4 u; simp only [List.count_append] at *; omega) hm)
      have hq2 : q ∉ (I.c4 ++ [b131]) ++ [b132] ++ r5_8 ++ keptWires K.k07 ++ keptWires K.k08 ++ keptWires K.k09 ++ keptWires K.k10 ++ keptWires K.k11 ++ p27 :=
        fun hm => hq (count_mem_of_le (fun u => by have := hIw u; have := hKw u; have := hCB4 u; have := hCB3 u; simp only [List.count_append] at *; omega) hm)
      have hq1 : q ∉ r1_1 ++ r2_1 ++ r4_2 ++ r5_8 ++ keptWires K.k01 ++ keptWires K.k02 ++ keptWires K.k03 ++ keptWires K.k04 ++ keptWires K.k05 ++ keptWires K.k06 ++ p40 :=
        fun hm => hq (count_mem_of_le (fun u => by have := hIw u; have := hKw u; have := hCB4 u; have := hCB3 u; have := hCB2 u; simp only [List.count_append] at *; omega) hm)
      rw [hfrB1 q hq1, hfrB2 q hq2, hfrB3 q hq3, hfrB4 q hq4]⟩

end InterpR34Sem

end ECDSAAdd.Entrant.OptSquareR34

end Consolidated_OptSquareR34Part8

-- ===== Consolidated OptSquareR34 =====
section Consolidated_OptSquareR34

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OptSquareR34

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic ECDSAAdd.Entrant
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7 W4_Toom4_Sem7a

/-! ## 3. Complete `coreO24_R34_raw` Definition, Parametric `CoreToom4Spec`, & Static Certificate -/

section CoreR34

/-- Middle-stage wire-and-pool tuple for the negated-`R3`/`R4` Toom-4 pipeline. -/
def toom4BackTupleR34Of (out M : List Wire) (G : Wire) (pool : Pool) : LeafRegs × Pool :=
  let y3_0 := (M.drop 191).headD 0
  let (_, _, leafRegs, p37) := toom4LeavesMake M pool
  let (_, iRegs, iKept, p38) := toom4InterpFwdR34 y3_0 leafRegs p37
  let (_, c4_130, cSt, p39) := toom4CascadeFwdR34 y3_0 iRegs p38
  let iRegs130 := { iRegs with c4 := c4_130 }
  let (_, fSt, p40) := toom4FoldFwd iRegs130 cSt 4 true p39
  let (_, p41) := qprogTqCtrl G fSt.W_lo out p40
  let (_, p42) := toom4FoldRev fSt p41
  let (_, c4_131, p43) := toom4CascadeRevR34 y3_0 iRegs130 c4_130 cSt p42
  let (_, leafRegsBack, p44) := toom4InterpRevR34 y3_0 { iRegs with c4 := c4_131 } iKept p43
  (leafRegsBack, p44)

def toom4MidR34OriginalOf (out M : List Wire) (G : Wire) (pool : Pool) : Program :=
  let y3_0 := (M.drop 191).headD 0
  let (_, _, leafRegs, p37) := toom4LeavesMake M pool
  let (pIF, iRegs, iKept, p38) := toom4InterpFwdR34 y3_0 leafRegs p37
  let (pCF, c4_130, cSt, p39) := toom4CascadeFwdR34 y3_0 iRegs p38
  let iRegs130 := { iRegs with c4 := c4_130 }
  let (pFF, fSt, p40) := toom4FoldFwd iRegs130 cSt 4 true p39
  let (pQP, p41) := qprogTqCtrl G fSt.W_lo out p40
  let (pFR, p42) := toom4FoldRev fSt p41
  let (pCR, c4_131, p43) := toom4CascadeRevR34 y3_0 iRegs130 c4_130 cSt p42
  let (pIR, _, _) := toom4InterpRevR34 y3_0 { iRegs with c4 := c4_131 } iKept p43
  pIF ++ pCF ++ pFF ++ pQP ++ pFR ++ pCR ++ pIR

def toom4MidPreIRR34Of (out M : List Wire) (G : Wire) (pool : Pool) : Program × Pool :=
  let y3_0 := (M.drop 191).headD 0
  let (_, _, leafRegs, p37) := toom4LeavesMake M pool
  let (pIF, iRegs, _, p38) := toom4InterpFwdR34 y3_0 leafRegs p37
  let (pCF, c4_130, cSt, p39) := toom4CascadeFwdR34 y3_0 iRegs p38
  let iRegs130 := { iRegs with c4 := c4_130 }
  let (pFF, fSt, p40) := toom4FoldFwd iRegs130 cSt 4 true p39
  let (pQP, p41) := qprogTqCtrl G fSt.W_lo out p40
  let (pFR, p42) := toom4FoldRev fSt p41
  let (pCR, _, p43) := toom4CascadeRevR34 y3_0 iRegs130 c4_130 cSt p42
  (pIF ++ pCF ++ pFF ++ pQP ++ pFR ++ pCR, p43)

def toom4BackTupleR34 : LeafRegs × Pool :=
  toom4BackTupleR34Of toom4Out toom4M toom4G cleanPool1004

def leavesMakeR34 : Program :=
  toom4LeavesMakeR34 toom4M OptSquare.toom4LeafRegs OptSquare.toom4P37

def leavesClearR34 : Program :=
  toom4LeavesClearR34 toom4M toom4BackTupleR34.1 toom4BackTupleR34.2

def toom4MidR34Original : Program :=
  toom4MidR34OriginalOf toom4Out toom4M toom4G cleanPool1004

def coreO24_R34_raw : Program :=
  leavesMakeR34 ++ toom4MidR34Original ++ leavesClearR34

attribute [local irreducible] toom4LeavesMake toom4InterpFwdR34 toom4CascadeFwdR34
  toom4FoldFwd qprogTqCtrl toom4FoldRev toom4CascadeRevR34 toom4InterpRevR34
  toom4LeavesMakeR34 toom4LeavesClearR34 in
/-- Parametric end-to-end Hoare specification for the negated-`R3`/`R4` Toom-4 core;
    accepts any `midOpt` matching `toom4MidR34OriginalOf` on reachable leaf/pool states. -/
theorem coreO24_R34_spec_gen (out M : List Wire) (G : Wire) (pool : Pool)
    (midOpt : Program)
    (hMidSameRun : ∀ tape s (y0r y1 y2 y3 : Nat),
      W4_Toom4_Sem7a.LeafRegsLen (toom4LeavesMake M pool).2.2.1 →
      LeafValuesR34 y0r y1 y2 y3 (toom4LeavesMake M pool).2.2.1 s.basis →
      AllZero (toom4LeavesMake M pool).2.2.2 s.basis →
      (s.basis ((M.drop 191).headD 0)).toNat = y3 % 2 →
      AllZero (toom4MidPreIRR34Of out M G pool).2
        (run (toom4MidPreIRR34Of out M G pool).1
          (tape.take (measurementCount (toom4MidPreIRR34Of out M G pool).1)) s).basis →
      W4_Toom4_Sem7a.LeafRegsLen (toom4BackTupleR34Of out M G pool).1 →
      LeafValuesR34 y0r y1 y2 y3 (toom4BackTupleR34Of out M G pool).1
        (run (toom4MidR34OriginalOf out M G pool) tape s).basis →
      AllZero (toom4BackTupleR34Of out M G pool).2
        (run (toom4MidR34OriginalOf out M G pool) tape s).basis →
      ((run (toom4MidR34OriginalOf out M G pool) tape s).basis ((M.drop 191).headD 0)).toNat = y3 % 2 →
      run midOpt tape s = run (toom4MidR34OriginalOf out M G pool) tape s)
    (hnd : (out ++ M ++ [G] ++ pool).Nodup)
    (hout : out.length = 256) (hM : M.length = 255) (hpoolLen : pool.length = 1004) :
    ∀ (X Mval : Nat) (Bc : Bool) (_hX : X < p) (_hM : Mval < 2 ^ 255)
      (s0 : State) (m : List Bool),
      s0.basis G = Bc →
      regValue out s0.basis = X →
      regValue M s0.basis = Mval →
      (∀ q ∈ pool, s0.basis q = false) →
      let coreP := toom4LeavesMakeR34 M (toom4LeavesMake M pool).2.2.1 (toom4LeavesMake M pool).2.2.2 ++
        midOpt ++
        toom4LeavesClearR34 M (toom4BackTupleR34Of out M G pool).1 (toom4BackTupleR34Of out M G pool).2
      (run coreP m s0).phase = s0.phase ∧
      regValue out (run coreP m s0).basis =
        p - 1 - ((X + p - (if Bc then ((2 * Mval + 1) * (2 * Mval + 1) + foldDelta) % p else 0)) % p) ∧
      ∀ q, q ∉ out → (run coreP m s0).basis q = s0.basis q := by
  intro X Mval Bc hX _hM s0 m hG hOut hMval hPool0
  dsimp only
  set y3_0 := (M.drop 191).headD 0
  obtain ⟨leavesMakeFull, mkProgs, leafRegs, p37, hMk⟩ :
      ∃ a b c d, toom4LeavesMake M pool = (a, b, c, d) := by
    rcases toom4LeavesMake M pool with ⟨a, b, c, d⟩; exact ⟨a, b, c, d, rfl⟩
  obtain ⟨pInterpF, iRegs, iKept, p38, hIF⟩ :
      ∃ a b c d, toom4InterpFwdR34 y3_0 leafRegs p37 = (a, b, c, d) := by
    rcases toom4InterpFwdR34 y3_0 leafRegs p37 with ⟨a, b, c, d⟩; exact ⟨a, b, c, d, rfl⟩
  obtain ⟨pCascF, c4_130, cSt, p39, hCF⟩ :
      ∃ a b c d, toom4CascadeFwdR34 y3_0 iRegs p38 = (a, b, c, d) := by
    rcases toom4CascadeFwdR34 y3_0 iRegs p38 with ⟨a, b, c, d⟩; exact ⟨a, b, c, d, rfl⟩
  set iRegs130 : InterpRegs := { iRegs with c4 := c4_130 }
  obtain ⟨pFoldF, fSt, p40, hFF⟩ :
      ∃ a b c, toom4FoldFwd iRegs130 cSt 4 true p39 = (a, b, c) := by
    rcases toom4FoldFwd iRegs130 cSt 4 true p39 with ⟨a, b, c⟩; exact ⟨a, b, c, rfl⟩
  obtain ⟨pQp, p41, hQp⟩ :
      ∃ a b, qprogTqCtrl G fSt.W_lo out p40 = (a, b) := by
    rcases qprogTqCtrl G fSt.W_lo out p40 with ⟨a, b⟩; exact ⟨a, b, rfl⟩
  obtain ⟨pFoldR, p42, hFR⟩ :
      ∃ a b, toom4FoldRev fSt p41 = (a, b) := by
    rcases toom4FoldRev fSt p41 with ⟨a, b⟩; exact ⟨a, b, rfl⟩
  obtain ⟨pCascR, c4_131, p43, hCR⟩ :
      ∃ a b c, toom4CascadeRevR34 y3_0 iRegs130 c4_130 cSt p42 = (a, b, c) := by
    rcases toom4CascadeRevR34 y3_0 iRegs130 c4_130 cSt p42 with ⟨a, b, c⟩; exact ⟨a, b, c, rfl⟩
  obtain ⟨pInterpR, leafRegsBack, p44, hIR⟩ :
      ∃ a b c, toom4InterpRevR34 y3_0 { iRegs with c4 := c4_131 } iKept p43 = (a, b, c) := by
    rcases toom4InterpRevR34 y3_0 { iRegs with c4 := c4_131 } iKept p43 with ⟨a, b, c⟩; exact ⟨a, b, c, rfl⟩
  have hBack_eq : toom4BackTupleR34Of out M G pool = (leafRegsBack, p44) := by
    unfold toom4BackTupleR34Of; dsimp only; rw [hMk]; dsimp only; rw [hIF]; dsimp only
    rw [hCF]; dsimp only; rw [hFF]; dsimp only; rw [hQp]; dsimp only
    rw [hFR]; dsimp only; rw [hCR]; dsimp only; rw [hIR]
  have hMid_eq : toom4MidR34OriginalOf out M G pool =
      pInterpF ++ pCascF ++ (pFoldF ++ pQp ++ pFoldR) ++ pCascR ++ pInterpR := by
    unfold toom4MidR34OriginalOf; dsimp only; rw [hMk]; dsimp only; rw [hIF]; dsimp only
    rw [hCF]; dsimp only; rw [hFF]; dsimp only; rw [hQp]; dsimp only
    rw [hFR]; dsimp only; rw [hCR]; dsimp only; rw [hIR]; dsimp only
    simp only [List.append_assoc]
  have hPre_eq : toom4MidPreIRR34Of out M G pool =
      (pInterpF ++ pCascF ++ pFoldF ++ pQp ++ pFoldR ++ pCascR, p43) := by
    unfold toom4MidPreIRR34Of; dsimp only; rw [hMk]; dsimp only; rw [hIF]; dsimp only
    rw [hCF]; dsimp only; rw [hFF]; dsimp only; rw [hQp]; dsimp only
    rw [hFR]; dsimp only; rw [hCR]
  -- Extract layout facts from dummy zero state `sZ`
  let sZ : State := ⟨false, fun _ => false⟩
  have hzM : regValue M sZ.basis = 0 := (allZero_iff_regValue_zero M _).mp (fun _ _ => rfl)
  have hzP : AllZero pool sZ.basis := fun _ _ => rfl
  have hMkZ := W4_Toom4_Sem7a.toom4LeavesMake_spec M pool
    (nodup_of_count_le_local hnd (fun w => by simp only [List.count_append]; omega)) hM (by omega) sZ [] hzP
  rw [hMk] at hMkZ; dsimp only at hMkZ
  obtain ⟨hL_len, hp37_l, hPerm1, _, _, hp37_0Z, _⟩ := hMkZ
  have hy3_cnt : ∀ w, ([y3_0] : List Wire).count w ≤ M.count w :=
    (W4_Toom4_Sem7a.headD_drop_191_spec M hM sZ.basis).1
  -- Extract `iRegs`, `iKept`, `c4_130`, `cSt`, `p39` layout on `s1` (actual state after `leavesMakeR34`!)
  rw [hMk, hBack_eq]; dsimp only
  obtain ⟨mMk, mMid, mCl, hrun3⟩ := W4_Toom4_Sem.run_append3
    (toom4LeavesMakeR34 M leafRegs p37) midOpt
    (toom4LeavesClearR34 M leafRegsBack p44) m s0
  rw [hrun3]; clear hrun3
  -- Stage 1: `toom4LeavesMakeR34`
  set mVal := regValue M s0.basis
  have hmVal_lt : mVal < 2 ^ 255 := by rw [← hM]; exact regValue_lt M s0.basis
  obtain ⟨hy0r_lt, _, hy1_lt, hy2_lt, hy3_lt, hdecomp⟩ := W4_Toom4_Arith7.odd_limb_decomp mVal hmVal_lt
  have hy3_0_s0 : (s0.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 :=
    (W4_Toom4_Sem7a.headD_drop_191_spec M hM s0.basis).2
  have hMkOpt := toom4LeavesMakeR34_spec M leafRegs p37
    (nodup_of_count_le_local hnd (fun w => by have := hPerm1.count_eq (a := w); simp only [List.count_append] at *; omega))
    hM hL_len (by omega) s0 mMk
    (allZero_sub_r34 (fun w => by have := hPerm1.count_eq (a := w); simp only [List.count_append] at *; omega) hPool0)
    (allZero_sub_r34 (fun w => by have := hPerm1.count_eq (a := w); simp only [List.count_append] at *; omega) hPool0)
  generalize run (toom4LeavesMakeR34 M leafRegs p37) mMk s0 = s1 at *
  obtain ⟨hs1_ph, hs1_Lv, hs1_p37_0, hs1_fr_lp⟩ := hMkOpt
  have hs1_fr : ∀ q, q ∉ pool → s1.basis q = s0.basis q := fun q hq =>
    hs1_fr_lp q (fun hm => hq (hPerm1.subset hm))
  have hs1_y3_0 : (s1.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 := by
    rw [hs1_fr y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have := hy3_cnt w; simp only [List.count_append]; omega) (by simp : y3_0 ∈ [y3_0])), hy3_0_s0]
  -- Middle stages
  set pPreIR := pInterpF ++ pCascF ++ pFoldF ++ pQp ++ pFoldR ++ pCascR
  set m_preR := mMid.take (measurementCount pPreIR)
  set mIR := mMid.drop (measurementCount pPreIR)
  have hPreIR_assoc : pPreIR = pInterpF ++ pCascF ++ (pFoldF ++ pQp ++ pFoldR) ++ pCascR := by
    simp only [pPreIR, List.append_assoc]
  obtain ⟨m_preCR, mCR, hrCR⟩ := run_append2 (pInterpF ++ pCascF ++ (pFoldF ++ pQp ++ pFoldR)) pCascR m_preR s1
  obtain ⟨m_preF, mFold, hrF⟩ := run_append2 (pInterpF ++ pCascF) (pFoldF ++ pQp ++ pFoldR) m_preCR s1
  obtain ⟨mIF, mCF, hrIF⟩ := run_append2 pInterpF pCascF m_preF s1
  -- Stage 2: InterpFwdR34
  have hIFS := toom4InterpFwdR34_spec y3_0 leafRegs p37
    (nodup_of_count_le_local hnd (fun w => by
      have := hy3_cnt w; have := hPerm1.count_eq (a := w); simp only [List.count_append] at *; omega))
    hL_len (by omega)
    (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal) (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal)
    hy0r_lt hy1_lt hy2_lt hy3_lt s1 mIF hs1_y3_0 hs1_Lv hs1_p37_0
  rw [hIF] at hIFS; dsimp only at hIFS
  generalize run pInterpF mIF s1 = s2 at *
  obtain ⟨hI_len, hp38_ge, hPerm2, hs2_ph, hs2_Iv, hs2_p38_0, ⟨avI, havI_rel, hLayI, hs2_KbI⟩, hs2_fr⟩ := hIFS
  have hs2_y3_0 : (s2.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 := by
    rw [hs2_fr y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have := hy3_cnt w; have := hPerm1.count_eq (a := w); simp only [List.count_append] at *; omega) (by simp : y3_0 ∈ [y3_0])), hs1_y3_0]
  -- Stage 3: CascadeFwdR34
  have hCFS := toom4CascadeFwdR34_spec y3_0 iRegs p38
    (nodup_of_count_le_local hnd (fun w => by
      have := hy3_cnt w; have := hPerm1.count_eq (a := w); have := hPerm2.count_eq (a := w)
      simp only [List.count_append] at *; omega))
    hI_len (by omega)
    (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal) (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal)
    hy0r_lt hy1_lt hy2_lt hy3_lt s2 mCF hs2_y3_0 hs2_Iv hs2_p38_0
  rw [hCF] at hCFS; dsimp only at hCFS
  generalize run pCascF mCF s2 = s3 at *
  obtain ⟨hc4_130_l, hc6_eq, hp39_ge, hPerm3, hs3_ph, hs3_Cv, hs3_p39_0, ⟨avC, havC_rel, hLayC, hs3_KbC⟩, hs3_fr⟩ := hCFS
  have hI130_len : W4_Toom4_Sem7a.InterpRegsLen iRegs130 :=
    ⟨hI_len.1, hI_len.2.1, hI_len.2.2.1, hI_len.2.2.2.1, hc4_130_l, hI_len.2.2.2.2.2.1, hI_len.2.2.2.2.2.2⟩
  have hIw130_cnt : ∀ w, (W4_Toom4_Sem7a.interpRegsWires iRegs130).count w + (cascadeExtraWires cSt).count w + p39.count w =
      (W4_Toom4_Sem7a.interpRegsWires iRegs).count w + p38.count w := fun w => by
    have := hPerm3.count_eq (a := w)
    simp only [iRegs130, W4_Toom4_Sem7a.interpRegsWires, List.count_append] at *; omega
  have hPermPool : List.Perm (W4_Toom4_Sem7a.interpRegsWires iRegs130 ++ interpKeptWiresR34 iKept ++
      cascadeExtraWires cSt ++ p39) pool :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by
      have := hPerm1.count_eq (a := w); have := hPerm2.count_eq (a := w); have := hIw130_cnt w
      simp only [List.count_append] at *; omega)
  have hPermPool_i : List.Perm (W4_Toom4_Sem7a.interpRegsWires iRegs ++ interpKeptWiresR34 iKept ++ p38) pool :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by
      have := hPerm1.count_eq (a := w); have := hPerm2.count_eq (a := w)
      simp only [List.count_append] at *; omega)
  have hs3_fr0 : ∀ q, q ∉ pool → s3.basis q = s0.basis q := fun q hq => by
    rw [hs3_fr q (fun hm => hq (hPermPool_i.subset (by
          have := List.mem_append.mp hm; rcases this with h1 | h2
          · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h1)))
          · exact List.mem_append.mpr (Or.inr h2)))),
        hs2_fr q (fun hm => hq (hPerm1.subset hm)),
        hs1_fr q hq]
  have hs3_KbI : InterpKeptBitsR34 (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal)
      (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal) iKept s3.basis :=
    hs2_KbI.congr (fun w hw => hs3_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hPermPool_i.count_eq (a := u); simp only [List.count_append] at *; omega) hw))
  have hs3_y3_0 : (s3.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 := by
    rw [hs3_fr0 y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have := hy3_cnt w; simp only [List.count_append]; omega) (by simp : y3_0 ∈ [y3_0])), hy3_0_s0]
  have hWhiH_s3 := W4_Toom4_Sem7a.whi_h_spec iRegs130 cSt hI130_len hc6_eq
    (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal) (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal)
    hy0r_lt hy1_lt hy2_lt hy3_lt s3.basis hs3_Cv
  have hWhi_len : (W4_Toom4_Square.slice iRegs130.r0Hi 0 61 ++ [((iRegs130.r0Hi.drop 61).headD 0)] ++
      W4_Toom4_Square.slice iRegs130.c1Hi 0 63 ++ W4_Toom4_Square.slice iRegs130.c2 0 64 ++ W4_Toom4_Square.slice iRegs130.c3 0 64).length = 253 := hWhiH_s3.1
  have hH_len : (W4_Toom4_Square.slice iRegs130.c4 0 64 ++ [((iRegs130.c4.drop 64).headD 0)] ++
      W4_Toom4_Square.slice iRegs130.c5Hi 0 63 ++ W4_Toom4_Square.slice cSt.c6 0 128).length = 256 := hWhiH_s3.2.1
  have hWhiH_cnt := hWhiH_s3.2.2.1
  have hnd_fold : (out ++ [G] ++
      (W4_Toom4_Square.slice iRegs130.r0Hi 0 61 ++ [((iRegs130.r0Hi.drop 61).headD 0)] ++
        W4_Toom4_Square.slice iRegs130.c1Hi 0 63 ++ W4_Toom4_Square.slice iRegs130.c2 0 64 ++ W4_Toom4_Square.slice iRegs130.c3 0 64) ++
      (W4_Toom4_Square.slice iRegs130.c4 0 64 ++ [((iRegs130.c4.drop 64).headD 0)] ++
        W4_Toom4_Square.slice iRegs130.c5Hi 0 63 ++ W4_Toom4_Square.slice cSt.c6 0 128) ++ p39).Nodup :=
    nodup_of_count_le_local hnd (fun w => by
      have hCw : ([cSt.c6_0, cSt.c6_1] : List Wire).count w ≤ (cascadeExtraWires cSt).count w := by
        simp only [cascadeExtraWires, List.count_append, List.count_cons, List.count_nil]; omega
      have hW := hWhiH_cnt w; have hP := hPermPool.count_eq (a := w)
      simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
  have hsq_eq : 1 + 8 * regValue (W4_Toom4_Square.slice iRegs130.r0Hi 0 61 ++ [((iRegs130.r0Hi.drop 61).headD 0)] ++
      W4_Toom4_Square.slice iRegs130.c1Hi 0 63 ++ W4_Toom4_Square.slice iRegs130.c2 0 64 ++ W4_Toom4_Square.slice iRegs130.c3 0 64) s3.basis +
      2 ^ 256 * regValue (W4_Toom4_Square.slice iRegs130.c4 0 64 ++ [((iRegs130.c4.drop 64).headD 0)] ++
      W4_Toom4_Square.slice iRegs130.c5Hi 0 63 ++ W4_Toom4_Square.slice cSt.c6 0 128) s3.basis =
      (2 * mVal + 1) * (2 * mVal + 1) := by
    rw [hWhiH_s3.2.2.2]; unfold W4_Toom4_Sem7a.y0rOf W4_Toom4_Sem7a.y1Of W4_Toom4_Sem7a.y2Of W4_Toom4_Sem7a.y3Of
    rw [← hdecomp]
  -- Stages 4–6: FoldFwd ++ QprogTq ++ FoldRev
  have hout_disj : ∀ q ∈ out, q ∉ pool := fun q hq =>
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by simp only [List.count_append]; omega) hq
  have hout_s3 : ∀ q ∈ out, s3.basis q = s0.basis q := fun q hq => hs3_fr0 q (hout_disj q hq)
  have hG_not_pool : G ∉ pool :=
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by simp only [List.count_append]; omega) (by simp : G ∈ [G])
  have hG_s3 : s3.basis G = s0.basis G := hs3_fr0 G hG_not_pool
  have hXlt_s3 : regValue out s3.basis < p := by rw [regValue_congr out _ _ hout_s3, hOut]; exact hX
  have hMid := W4_Toom4_Sem7b.fold_qprog_roundtrip iRegs130 cSt out G 4 true p39
    hout hWhi_len hH_len (by decide) (by omega) hnd_fold s3 mFold hs3_p39_0 hXlt_s3
  dsimp only at hMid
  rw [hFF] at hMid; dsimp only at hMid
  rw [hQp] at hMid; dsimp only at hMid
  rw [hFR] at hMid; dsimp only at hMid
  generalize hs5_def : run (pFoldF ++ pQp ++ pFoldR) mFold s3 = s5 at *
  obtain ⟨hs5_ph, hPerm42, hp42_0, hs5_out, hfr53⟩ := hMid
  -- Stage 7: CascadeRevR34
  have hPermPool42 : List.Perm (W4_Toom4_Sem7a.interpRegsWires iRegs130 ++ interpKeptWiresR34 iKept ++
      cascadeExtraWires cSt ++ p42) pool :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by
      have := hPermPool.count_eq (a := w); have := hPerm42.count_eq (a := w); simp only [List.count_append] at *; omega)
  have hs5_y3_0 : (s5.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 := by
    rw [hfr53 y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by
      have := hy3_cnt w; have := hPermPool.count_eq (a := w); simp only [List.count_append] at *; omega) (by simp : y3_0 ∈ [y3_0])), hs3_y3_0]
  have hs5_M : regValue M s5.basis = mVal :=
    regValue_congr M _ _ (fun w hw =>
      (hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hPermPool.count_eq (a := u); simp only [List.count_append] at *; omega) hw)).trans
      (hs3_fr0 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by simp only [List.count_append]; omega) hw)))
  have hs5_Cv : CascadeValues (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal)
      (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal) iRegs130 cSt s5.basis := by
    have hI53 : ∀ w ∈ W4_Toom4_Sem7a.interpRegsWires iRegs130, s5.basis w = s3.basis w := fun w hw =>
      hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hPermPool.count_eq (a := u); simp only [List.count_append] at *; omega) hw)
    have hC53 : ∀ w ∈ cSt.c6, s5.basis w = s3.basis w := fun w hw =>
      hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have h1 : ([cSt.c6_0, cSt.c6_1] : List Wire).count u ≤ (cascadeExtraWires cSt).count u := by
          simp only [cascadeExtraWires, List.count_append, List.count_cons, List.count_nil]; omega
        have h2 : iRegs130.r6Hi.count u ≤ (W4_Toom4_Sem7a.interpRegsWires iRegs130).count u := by
          simp only [W4_Toom4_Sem7a.interpRegsWires, List.count_append]; omega
        rw [hc6_eq]; have := hPermPool.count_eq (a := u)
        simp only [iRegs130, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)
    exact ⟨
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.2.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.2.2.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.2.2.2.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.2.2.2.2.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.2.2.2.2.2.1,
      (regValue_congr _ _ _ hC53).trans hs3_Cv.2.2.2.2.2.2⟩
  have hs5_KbC : CascadeKeptBitsR34 (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal)
      (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal) cSt s5.basis :=
    hs3_KbC.congr (fun w hw => hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hPermPool.count_eq (a := u); simp only [List.count_append] at *; omega) hw))
  have hs5_KbI : InterpKeptBitsR34 (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal)
      (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal) iKept s5.basis :=
    hs3_KbI.congr (fun w hw => hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hPermPool.count_eq (a := u); simp only [List.count_append] at *; omega) hw))
  have hCRS := toom4CascadeRevR34_spec y3_0 iRegs130 c4_130 cSt p42
    (nodup_of_count_le_local hnd (fun w => by
      have := hy3_cnt w; have := hPermPool42.count_eq (a := w); simp only [iRegs130, W4_Toom4_Sem7a.interpRegsWires, List.count_append] at *; omega))
    hI130_len hc6_eq avC (by rw [hPerm42.length_eq]; exact havC_rel) hLayC
    (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal) (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal)
    hy0r_lt hy1_lt hy2_lt hy3_lt s5 mCR hs5_y3_0 hs5_Cv hs5_KbC hp42_0
  rw [hCR] at hCRS; dsimp only at hCRS
  generalize hs6_def : run pCascR mCR s5 = s6 at *
  obtain ⟨hc4_131_l, hPerm43, hs6_ph, hs6_Iv, hs6_p43_0, hs6_fr⟩ := hCRS
  set iRegs131 : InterpRegs := { iRegs with c4 := c4_131 }
  have hI131_len : InterpRegsLenR34 iRegs131 :=
    ⟨hI_len.1, hI_len.2.1, hI_len.2.2.1, hI_len.2.2.2.1, hc4_131_l, hI_len.2.2.2.2.2.1, hI_len.2.2.2.2.2.2⟩
  have hp43_len_eq : p43.length = p38.length := by
    have h1 := hPerm43.length_eq
    have h2 := hPerm42.length_eq
    have h3 := hPerm3.length_eq
    have h4 : c4_131.length = iRegs.c4.length := by rw [hc4_131_l, hI_len.2.2.2.2.1]
    simp only [List.length_append] at h1 h3; omega
  have hPermPool43 : List.Perm (W4_Toom4_Sem7a.interpRegsWires iRegs131 ++ interpKeptWiresR34 iKept ++ p43) pool :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by
      have := hPermPool42.count_eq (a := w); have := hPerm43.count_eq (a := w)
      simp only [iRegs131, iRegs130, W4_Toom4_Sem7a.interpRegsWires, List.count_append] at *; omega)
  have hs6_y3_0 : (s6.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 := by
    rw [hs6_fr y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hy3_cnt u; have := hPermPool42.count_eq (a := u); simp only [iRegs130, W4_Toom4_Sem7a.interpRegsWires, List.count_append] at *; omega) (by simp : y3_0 ∈ [y3_0])), hs5_y3_0]
  have hs6_KbI : InterpKeptBitsR34 (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal)
      (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal) iKept s6.basis :=
    hs5_KbI.congr (fun w hw => hs6_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hPermPool42.count_eq (a := u); simp only [iRegs130, W4_Toom4_Sem7a.interpRegsWires, List.count_append] at *; omega) hw))
  -- Stage 8: InterpRevR34
  have hIRS := toom4InterpRevR34_spec y3_0 iRegs131 iKept p43
    (nodup_of_count_le_local hnd (fun w => by
      have := hy3_cnt w; have := hPermPool43.count_eq (a := w); simp only [List.count_append] at *; omega))
    hI131_len avI (by rw [hp43_len_eq]; exact havI_rel) hLayI
    (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal) (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal)
    hy0r_lt hy1_lt hy2_lt hy3_lt s6 mIR hs6_y3_0 hs6_Iv hs6_KbI hs6_p43_0
  rw [hIR] at hIRS; dsimp only at hIRS
  generalize hs7_def : run pInterpR mIR s6 = s7 at *
  obtain ⟨hLb_len, hPerm44, hs7_ph, hs7_Lv, hs7_p44_0, hs7_fr⟩ := hIRS
  have hPermPool44 : List.Perm (W4_Toom4_Sem7a.leafRegsWires leafRegsBack ++ p44) pool :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by
      have := hPerm44.count_eq (a := w); have := hPermPool43.count_eq (a := w); simp only [List.count_append] at *; omega)
  have hp44_ge : 84 ≤ p44.length := by
    have hlen := hPermPool44.length_eq
    have hLw_len : (W4_Toom4_Sem7a.leafRegsWires leafRegsBack).length = 920 := by
      obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := hLb_len
      simp only [W4_Toom4_Sem7a.leafRegsWires, List.length_append, a0, a1, a2, a3, a4, a5, a6]
    rw [List.length_append, hLw_len, hpoolLen] at hlen; omega
  have hs7_M : regValue M s7.basis = mVal :=
    (regValue_congr M _ _ (fun w hw =>
      (hs7_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hPermPool43.count_eq (a := u); simp only [List.count_append] at *; omega) hw)).trans
      (hs6_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hPermPool42.count_eq (a := u); simp only [iRegs130, W4_Toom4_Sem7a.interpRegsWires, List.count_append] at *; omega) hw)))).trans hs5_M
  -- Connect `run midOpt mMid s1 = s7` via `hMidSameRun`
  have hs6_orig : run pPreIR m_preR s1 = s6 := by
    rw [hPreIR_assoc, hrCR, hrF, hrIF, hs5_def, hs6_def]
  have hs7_orig : run (toom4MidR34OriginalOf out M G pool) mMid s1 = s7 := by
    rw [hMid_eq, ← hPreIR_assoc, run_append]
    exact (congrArg (run pInterpR mIR) hs6_orig).trans hs7_def
  have hs7_y3_0 : (s7.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 := by
    rw [hs7_fr y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hy3_cnt u; have := hPermPool43.count_eq (a := u); simp only [List.count_append] at *; omega) (by simp : y3_0 ∈ [y3_0])), hs6_y3_0]
  have hMidRunEq : run midOpt mMid s1 = s7 := by
    rw [← hs7_orig]
    exact hMidSameRun mMid s1 (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal) (W4_Toom4_Sem7a.y2Of mVal)
      (W4_Toom4_Sem7a.y3Of mVal)
      (by rw [hMk]; exact hL_len) (by rw [hMk]; exact hs1_Lv) (by rw [hMk]; exact hs1_p37_0) hs1_y3_0
      (by rw [hPre_eq]; dsimp only; rw [hs6_orig]; exact hs6_p43_0)
      (by rw [hBack_eq]; exact hLb_len)
      (by rw [hBack_eq, hs7_orig]; exact hs7_Lv)
      (by rw [hBack_eq, hs7_orig]; exact hs7_p44_0)
      (by rw [hs7_orig]; exact hs7_y3_0)
  rw [hMidRunEq]
  -- Stage 9: `toom4LeavesClearR34`
  have hLCOpt := toom4LeavesClearR34_spec M leafRegsBack p44
    (nodup_of_count_le_local hnd (fun w => by have := hPermPool44.count_eq (a := w); simp only [List.count_append] at *; omega))
    hM hLb_len hp44_ge s7 mCl (by rw [hs7_M]; exact hs7_Lv) hs7_p44_0
  generalize run (toom4LeavesClearR34 M leafRegsBack p44) mCl s7 = s8 at *
  obtain ⟨hs8_ph, hs8_lp0, hs8_fr⟩ := hLCOpt
  have hs8_pool0 : AllZero pool s8.basis := fun w hw => hs8_lp0 w (hPermPool44.symm.subset hw)
  have hs8_fr5 : ∀ q, q ∉ pool → s8.basis q = s5.basis q := fun q hq => by
    rw [hs8_fr q (fun hm => hq (hPermPool44.subset hm)),
        hs7_fr q (fun hm => hq (count_mem_of_le (fun u => by
          have := hPermPool43.count_eq (a := u); simp only [List.count_append] at *; omega) hm)),
        hs6_fr q (fun hm => hq (count_mem_of_le (fun u => by
          have := hPermPool42.count_eq (a := u); simp only [iRegs130, W4_Toom4_Sem7a.interpRegsWires, List.count_append] at *; omega) hm))]
  have hout_s8 : regValue out s8.basis = regValue out s5.basis :=
    regValue_congr out _ _ (fun q hq => hs8_fr5 q (hout_disj q hq))
  refine ⟨by rw [hs8_ph, hs7_ph, hs6_ph, hs5_ph, hs3_ph, hs2_ph, hs1_ph], ?_, ?_⟩
  · rw [hout_s8, hs5_out, regValue_congr out _ _ hout_s3, hG_s3, hsq_eq, hG, hOut, hMval]
  · intro q hq
    by_cases hqp : q ∈ pool
    · rw [hs8_pool0 q hqp, hPool0 q hqp]
    · have hs5_s3 : s5.basis q = s3.basis q := by
        by_cases hq39 : q ∈ p39
        · rw [hp42_0 q (hPerm42.symm.subset hq39), hs3_p39_0 q hq39]
        · exact hfr53 q (by simp [hq, hq39])
      rw [hs8_fr5 q hqp, hs5_s3, hs3_fr0 q hqp]

/-! ### Static Certificate for `coreO24_R34_raw` -/

def buildToom4MidCntR34 (av1 propBanks : Nat) (keepBlocks : Bool) : Bool × W4_Toom4_Square.Counts × Nat :=
  let (okIF, cIF, shIF, av2) := toom4InterpFwdR34Cnt av1
  let (okCF, cCF, shCF, av3) := toom4CascadeFwdR34Cnt av2
  let (okFF, cFF, shFF, av4) := toom4FoldFwdCnt propBanks keepBlocks av3
  let (okQp, cQp, _) := qprogTqCtrlCnt av4
  let (okFR, cFR, av6) := toom4FoldRevCnt shFF av4
  let (okCR, cCR, av7) := toom4CascadeRevR34Cnt shCF av6
  let (okIR, cIR, av8) := toom4InterpRevR34Cnt shIF av7
  let ok := okIF && okCF && okFF && okQp && okFR && okCR && okIR
  let cnt := (((((cIF.add cCF).add cFF).add cQp).add cFR).add cCR).add cIR
  (ok, cnt, av8)

theorem buildToom4MidR34_stat {U : List Wire} (out M : List Wire) (G : Wire) (pool : Pool)
    (av1 : Nat) (hctx : CtxOK U (out ++ M ++ [G] ++ pool))
    (hOut : out.length = 256) (hM : M.length = 255)
    (hL_len : W4_Toom4_Square.LeafRegsLen (toom4LeavesMake M pool).2.2.1)
    (hp37_l : (toom4LeavesMake M pool).2.2.2.length = av1)
    (hPerm1_cnt : ∀ w, (W4_Toom4_Square.leafRegsWires (toom4LeavesMake M pool).2.2.1).count w +
      (toom4LeavesMake M pool).2.2.2.count w = pool.count w)
    (hok : (buildToom4MidCntR34 av1 4 true).1 = true) :
    ProgStat U (toom4MidR34OriginalOf out M G pool) (buildToom4MidCntR34 av1 4 true).2.1 ∧
    W4_Toom4_Square.LeafRegsLen (toom4BackTupleR34Of out M G pool).1 ∧
    (toom4BackTupleR34Of out M G pool).2.length = (buildToom4MidCntR34 av1 4 true).2.2 ∧
    ∀ w, (W4_Toom4_Square.leafRegsWires (toom4BackTupleR34Of out M G pool).1).count w +
      (toom4BackTupleR34Of out M G pool).2.count w = pool.count w := by
  unfold buildToom4MidCntR34 at hok ⊢
  obtain ⟨_r, hsIF⟩ : ∃ z, toom4InterpFwdR34Cnt av1 = z := ⟨_, rfl⟩; rw [hsIF] at hok ⊢; rcases _r with ⟨okIF, cIF, shIF, av2⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsCF⟩ : ∃ z, toom4CascadeFwdR34Cnt av2 = z := ⟨_, rfl⟩; rw [hsCF] at hok ⊢; rcases _r with ⟨okCF, cCF, shCF, av3⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsFF⟩ : ∃ z, toom4FoldFwdCnt 4 true av3 = z := ⟨_, rfl⟩; rw [hsFF] at hok ⊢; rcases _r with ⟨okFF, cFF, shFF, av4⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsQp⟩ : ∃ z, qprogTqCtrlCnt av4 = z := ⟨_, rfl⟩; rw [hsQp] at hok ⊢; rcases _r with ⟨okQp, cQp, av5⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsFR⟩ : ∃ z, toom4FoldRevCnt shFF av4 = z := ⟨_, rfl⟩; rw [hsFR] at hok ⊢; rcases _r with ⟨okFR, cFR, av6⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsCR⟩ : ∃ z, toom4CascadeRevR34Cnt shCF av6 = z := ⟨_, rfl⟩; rw [hsCR] at hok ⊢; rcases _r with ⟨okCR, cCR, av7⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsIR⟩ : ∃ z, toom4InterpRevR34Cnt shIF av7 = z := ⟨_, rfl⟩; rw [hsIR] at hok ⊢; rcases _r with ⟨okIR, cIR, av8⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨okIF, okCF⟩, okFF⟩, okQp⟩, okFR⟩, okCR⟩, okIR⟩ := hok
  unfold toom4MidR34OriginalOf toom4BackTupleR34Of; dsimp (config := { etaStruct := .none }) only
  set y3_0 := (M.drop 191).headD 0
  have hy3_le : ∀ w, [y3_0].count w ≤ M.count w := fun w =>
    W4_Toom4_Square.count_drop_headD_le (l := M) (k := 191) (by omega) w
  rcases he : toom4LeavesMake M pool with ⟨_, _, leafRegs, p37⟩
  rw [he] at hL_len hp37_l hPerm1_cnt; dsimp (config := { etaStruct := .none }) only at hL_len hp37_l hPerm1_cnt ⊢; clear he
  -- InterpFwdR34
  have hIF := toom4InterpFwdR34_stat y3_0 leafRegs p37
    (hctx.of_count_le fun w => by have := hy3_le w; have := hPerm1_cnt w; simp only [List.count_append]; omega)
    hL_len (by rw [hp37_l, hsIF]; exact okIF)
  rcases he : toom4InterpFwdR34 y3_0 leafRegs p37 with ⟨pIF, iRegs, iKept, p38⟩
  rw [he, hp37_l, hsIF] at hIF; dsimp (config := { etaStruct := .none }) only at hIF ⊢; clear he
  -- CascadeFwdR34
  have hCF := toom4CascadeFwdR34_stat y3_0 iRegs p38
    (hctx.of_count_le fun w => by have := hy3_le w; have := hPerm1_cnt w; have := hIF.2.2.2.2 w; simp only [List.count_append]; omega)
    hIF.2.1 (by rw [hIF.2.2.2.1, hsCF]; exact okCF)
  rcases he : toom4CascadeFwdR34 y3_0 iRegs p38 with ⟨pCF, c4_130, cSt, p39⟩
  rw [he, hIF.2.2.2.1, hsCF] at hCF; dsimp (config := { etaStruct := .none }) only at hCF ⊢; clear he
  set iRegs130 : InterpRegs := { iRegs with c4 := c4_130 }
  -- FoldFwd
  have hCF_I130 : W4_Toom4_Square.InterpRegsLen iRegs130 :=
    ⟨hIF.2.1.1, hIF.2.1.2.1, hIF.2.1.2.2.1, hIF.2.1.2.2.2.1, hCF.2.1, hIF.2.1.2.2.2.2.2.1, hIF.2.1.2.2.2.2.2.2⟩
  have hC130_cnt : ∀ w, (W4_Toom4_Square.interpRegsWires iRegs130).count w + (cascadeStateWires cSt).count w + p39.count w =
      (W4_Toom4_Square.interpRegsWires iRegs).count w + p38.count w := fun w => by
    have := hCF.2.2.2.2.2 w; simp only [iRegs130, W4_Toom4_Square.interpRegsWires, cascadeStateWires, List.count_append] at *; omega
  have hFF := toom4FoldFwd_stat iRegs130 cSt 4 true p39
    (hctx.of_count_le fun w => by
      have := hPerm1_cnt w; have := hIF.2.2.2.2 w; have := hC130_cnt w; simp only [List.count_append]; omega)
    hCF_I130 hCF.2.2.2.2.1 (by rw [hCF.2.2.2.1, hsFF]; exact okFF)
  rcases he : toom4FoldFwd iRegs130 cSt 4 true p39 with ⟨pFF, fSt, p40⟩
  rw [he, hCF.2.2.2.1, hsFF] at hFF; dsimp (config := { etaStruct := .none }) only at hFF ⊢; clear he
  -- qprogTqCtrl
  have hWlo_l : fSt.W_lo.length = 256 := by rw [hFF.2.2.2.1.2.2.1]; simp [hFF.2.2.2.1.1]
  have hQp := qprogTqCtrl_stat G fSt.W_lo out p40
    (hctx.of_count_le fun w => by
      have := hPerm1_cnt w; have := hIF.2.2.2.2 w; have := hC130_cnt w; have := hFF.2.2.2.2 w
      have hW_le : fSt.W_lo.count w ≤ (W4_Toom4_Square.interpRegsWires iRegs130).count w + (cascadeStateWires cSt).count w + (foldStateWires fSt).count w := by
        rw [hFF.2.2.2.1.2.2.1]
        have := hFF.2.2.2.1.2.2.2.2.1 w
        simp only [List.count_append, List.count_cons, List.count_nil, foldStateWires, W4_Toom4_Square.interpRegsWires, cascadeStateWires] at *; omega
      simp only [List.count_append, List.count_cons, List.count_nil]; omega)
    hWlo_l hOut (by rw [hFF.2.2.1, hsQp]; exact okQp)
  rcases he : qprogTqCtrl G fSt.W_lo out p40 with ⟨pQp, p41⟩
  rw [he, hFF.2.2.1, hsQp] at hQp; dsimp (config := { etaStruct := .none }) only at hQp ⊢; clear he
  -- FoldRev
  have hFR := toom4FoldRev_stat iRegs130 cSt fSt p41
    (hctx.of_count_le fun w => by
      have := hPerm1_cnt w; have := hIF.2.2.2.2 w; have := hC130_cnt w; have := hFF.2.2.2.2 w; have := hQp.2.2 w
      simp only [List.count_append]; omega)
    hFF.2.2.2.1 (by rw [hFF.2.1, hQp.2.1, hsFR]; exact okFR)
  rcases he : toom4FoldRev fSt p41 with ⟨pFR, p42⟩
  rw [he, hFF.2.1, hQp.2.1, hsFR] at hFR; dsimp (config := { etaStruct := .none }) only at hFR ⊢; clear he
  -- CascadeRevR34
  have hCR := toom4CascadeRevR34_stat y3_0 iRegs130 c4_130 cSt p42
    (hctx.of_count_le fun w => by
      have := hy3_le w; have := hPerm1_cnt w; have := hIF.2.2.2.2 w; have := hC130_cnt w
      have := hFF.2.2.2.2 w; have := hQp.2.2 w; have := hFR.2.2 w; simp only [iRegs130, W4_Toom4_Square.interpRegsWires, List.count_append] at *; omega)
    hCF_I130 hCF.2.2.2.2.1 (by rw [hCF.2.2.1, hFR.2.1, hsCR]; exact okCR)
  rcases he : toom4CascadeRevR34 y3_0 iRegs130 c4_130 cSt p42 with ⟨pCR, c4_131, p43⟩
  rw [he, hCF.2.2.1, hFR.2.1, hsCR] at hCR; dsimp (config := { etaStruct := .none }) only at hCR ⊢; clear he
  set iRegs131 : InterpRegs := { iRegs with c4 := c4_131 }
  have hI131_len : InterpRegsLenR34 iRegs131 :=
    ⟨hIF.2.1.1, hIF.2.1.2.1, hIF.2.1.2.2.1, hIF.2.1.2.2.2.1, hCR.2.1, hIF.2.1.2.2.2.2.2.1, hIF.2.1.2.2.2.2.2.2⟩
  have hC131_cnt : ∀ w, (W4_Toom4_Square.interpRegsWires iRegs131).count w + (interpKeptWiresR34 iKept).count w + p43.count w = pool.count w := fun w => by
    have := hPerm1_cnt w; have := hIF.2.2.2.2 w; have := hC130_cnt w; have := hFF.2.2.2.2 w
    have := hQp.2.2 w; have := hFR.2.2 w; have := hCR.2.2.2 w
    simp only [iRegs131, iRegs130, W4_Toom4_Square.interpRegsWires, List.count_append] at *; omega
  -- InterpRevR34
  have hIR := toom4InterpRevR34_stat y3_0 iRegs131 iKept p43
    (hctx.of_count_le fun w => by have := hy3_le w; have := hC131_cnt w; simp only [List.count_append]; omega)
    hI131_len (by rw [hIF.2.2.1, hCR.2.2.1, hsIR]; exact okIR)
  rcases he : toom4InterpRevR34 y3_0 iRegs131 iKept p43 with ⟨pIR, leafRegsBack, p44⟩
  rw [he, hIF.2.2.1, hCR.2.2.1, hsIR] at hIR; dsimp (config := { etaStruct := .none }) only at hIR ⊢; clear he
  refine ⟨(((((hIF.1.append hCF.1).append hFF.1).append hQp.1).append hFR.1).append hCR.1).append hIR.1,
    hIR.2.1, hIR.2.2.1, fun w => by
      have := hIR.2.2.2 w; have := hC131_cnt w; simp only [List.count_append] at *; omega⟩

attribute [local irreducible] toom4Out toom4M cleanPool1004 toom4LeavesMake
  toom4InterpFwdR34 toom4CascadeFwdR34 toom4FoldFwd qprogTqCtrl toom4FoldRev
  toom4CascadeRevR34 toom4InterpRevR34 toom4LeavesMakeR34 toom4LeavesClearR34
  toom4BackTupleR34Of toom4MidR34OriginalOf toom4U in
theorem coreO24_R34_raw_static :
    (∀ w ∈ wires coreO24_R34_raw, w ∈ toom4U) ∧
    GatePhysical coreO24_R34_raw ∧
    toffoliCount coreO24_R34_raw =
      (toom4LeavesMakeR34Cnt 84).tc + (buildToom4MidCntR34 84 4 true).2.1.tc + (toom4LeavesClearR34Cnt 84).tc ∧
    measurementCount coreO24_R34_raw =
      (toom4LeavesMakeR34Cnt 84).mc + (buildToom4MidCntR34 84 4 true).2.1.mc + (toom4LeavesClearR34Cnt 84).mc ∧
    Challenge.gateSlots coreO24_R34_raw ≤
      (toom4LeavesMakeR34Cnt 84).sl + (buildToom4MidCntR34 84 4 true).2.1.sl + (toom4LeavesClearR34Cnt 84).sl := by
  have hMkZ := W4_Toom4_Sem7a.toom4LeavesMake_spec toom4M cleanPool1004
    (nodup_of_count_le_local toom4AllWires1004_nodup (fun w => by simp only [List.count_append]; omega))
    toom4M_length (by rw [cleanPool1004_length]; decide) ⟨false, fun _ => false⟩ [] (fun _ _ => rfl)
  obtain ⟨hL_len, hp37_l, hPerm1, _, _, _, _⟩ := hMkZ
  have hPerm1_cnt : ∀ w, (W4_Toom4_Square.leafRegsWires OptSquare.toom4LeafRegs).count w + OptSquare.toom4P37.count w =
      cleanPool1004.count w := fun w => by
    have := hPerm1.count_eq (a := w); simp only [OptSquare.toom4LeafRegs, OptSquare.toom4P37, W4_Toom4_Sem7a.leafRegsWires, W4_Toom4_Square.leafRegsWires, List.count_append] at *; omega
  have hctx_mk : CtxOK toom4U (toom4M ++ W4_Toom4_Square.leafRegsWires OptSquare.toom4LeafRegs ++ OptSquare.toom4P37) :=
    toom4U_ctxOK.of_count_le (fun w => by have := hPerm1_cnt w; simp only [List.count_append]; omega)
  have hp37_85 : OptSquare.toom4P37.length = 84 := by
    change (toom4LeavesMake toom4M cleanPool1004).2.2.2.length = 84
    rw [hp37_l, cleanPool1004_length]
  have hMkStat := toom4LeavesMakeR34_stat toom4M OptSquare.toom4LeafRegs OptSquare.toom4P37 hctx_mk toom4M_length hL_len (by omega)
  rw [hp37_85] at hMkStat
  have hMidOk : (buildToom4MidCntR34 84 4 true).1 = true := by decide
  have hMidStat := buildToom4MidR34_stat toom4Out toom4M toom4G cleanPool1004 84
    toom4U_ctxOK toom4Out_length toom4M_length hL_len hp37_85 hPerm1_cnt hMidOk
  have hP44_85 : (buildToom4MidCntR34 84 4 true).2.2 = 84 := by decide
  have hCl_p44 : toom4BackTupleR34.2.length = 84 := hMidStat.2.2.1.trans hP44_85
  have hctx_cl : CtxOK toom4U (toom4M ++ W4_Toom4_Square.leafRegsWires toom4BackTupleR34.1 ++ toom4BackTupleR34.2) :=
    toom4U_ctxOK.of_count_le (fun w => by have := hMidStat.2.2.2 w; simp only [toom4BackTupleR34, List.count_append]; omega)
  have hClStat := toom4LeavesClearR34_stat toom4M toom4BackTupleR34.1 toom4BackTupleR34.2 hctx_cl toom4M_length hMidStat.2.1 (by omega)
  rw [hCl_p44] at hClStat
  have hValidToGP : ∀ {p : Program}, (∀ i ∈ p, Challenge.instructionValid i) → GatePhysical p := by
    intro p hp i hi
    have h := hp i hi
    cases i with
    | X _ | measureX _ _ _ => exact trivial
    | CX _ _ => exact h
    | CCX _ _ _ => exact ⟨h.2.1, h.2.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    simp only [coreO24_R34_raw, leavesMakeR34, toom4MidR34Original, leavesClearR34, wires_append, Finset.mem_union] at hw
    rcases hw with (h1 | h2) | h3
    · exact hMkStat.sub w h1
    · exact hMidStat.1.sub w h2
    · exact hClStat.sub w h3
  · rw [coreO24_R34_raw, gatePhysical_append, gatePhysical_append]
    exact ⟨⟨hValidToGP hMkStat.phys, hValidToGP hMidStat.1.phys⟩, hValidToGP hClStat.phys⟩
  · simp only [coreO24_R34_raw, leavesMakeR34, toom4MidR34Original, leavesClearR34, toffoliCount_append, hMkStat.tc, hMidStat.1.tc, hClStat.tc]
  · simp only [coreO24_R34_raw, leavesMakeR34, toom4MidR34Original, leavesClearR34, measurementCount_append, hMkStat.mc, hMidStat.1.mc, hClStat.mc]
  · simp only [coreO24_R34_raw, leavesMakeR34, toom4MidR34Original, leavesClearR34, Challenge.gateSlots_append, hMkStat.sl, hMidStat.1.sl, hClStat.sl]
    exact Nat.le_refl _

end CoreR34

end ECDSAAdd.Entrant.OptSquareR34

end Consolidated_OptSquareR34


section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OptSquareR34SuperWire

open ECDSAAdd Challenge ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic StairSiteAvoidance
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7
open ECDSAAdd.Entrant.MeasCut

def checkFoldAllR34Aux (pFF pQP pFR : Program) (p42 : Pool) : Bool :=
  ((((decide (p42 = p42Fast_R34) &&
      Sym6Opt.optChainOK trkR34_FF ((pFF.drop 8058).take 172) [] 0 0 0 0 cs_R34_FF fin_R34_FF) &&
     scanOK pFR 0 sitesF_R34) &&
    scanOK pQP 0 sitesQ_R34) &&
   checkQFAndR_R34 (cutApply pQP 0 sitesQ_R34 ++ cutApply pFR 0 sitesF_R34))

theorem checkFoldAllR34Aux_parts
    (pFF pQP pFR : Program) (p42 : Pool)
    (h : checkFoldAllR34Aux pFF pQP pFR p42 = true) :
    p42 = p42Fast_R34 ∧
    Sym6Opt.optChainOK trkR34_FF ((pFF.drop 8058).take 172) [] 0 0 0 0 cs_R34_FF fin_R34_FF = true ∧
    scanOK pFR 0 sitesF_R34 = true ∧
    scanOK pQP 0 sitesQ_R34 = true ∧
    checkQFAndR_R34 (cutApply pQP 0 sitesQ_R34 ++ cutApply pFR 0 sitesF_R34) = true := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := bool_and5 h
  exact ⟨of_decide_eq_true h1, h2, h3, h4, h5⟩

def checkFoldAllR34 (I : InterpRegs) (C : CascadeState) (p39 : Pool) : Bool :=
  let t0 := toom4FoldFwd I C 4 true p39
  let t1 := qprogTqCtrl toom4G t0.2.1.W_lo toom4Out t0.2.2
  let t2 := toom4FoldRev t0.2.1 t1.2
  checkFoldAllR34Aux (fstProg_r34 t0) (fstProg_r34 t1) (fstProg_r34 t2) t2.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okFoldAllR34_val : checkFoldAllR34 iRegs130Fast_R34 cStFast_R34 p39Fast_R34 = true := by
  decide +kernel

theorem okFoldAllR34_parts :
    (let t0 := toom4FoldFwd iRegs130Fast_R34 cStFast_R34 4 true p39Fast_R34
     let t1 := qprogTqCtrl toom4G t0.2.1.W_lo toom4Out t0.2.2
     (toom4FoldRev t0.2.1 t1.2).2) = p42Fast_R34 ∧
    Sym6Opt.optChainOK trkR34_FF pFF_mid_R34 [] 0 0 0 0 cs_R34_FF fin_R34_FF = true ∧
    scanOK pFR_R34 0 sitesF_R34 = true ∧
    scanOK pQP_R34 0 sitesQ_R34 = true ∧
    checkQFAndR_R34 (cutApply pQP_R34 0 sitesQ_R34 ++ cutApply pFR_R34 0 sitesF_R34) = true :=
  checkFoldAllR34Aux_parts pFF_R34 pQP_R34 pFR_R34
    (let t0 := toom4FoldFwd iRegs130Fast_R34 cStFast_R34 4 true p39Fast_R34
     let t1 := qprogTqCtrl toom4G t0.2.1.W_lo toom4Out t0.2.2
     (toom4FoldRev t0.2.1 t1.2).2)
    okFoldAllR34_val

theorem h_fold_p42_r34 :
    (let t0 := toom4FoldFwd iRegs130Fast_R34 cStFast_R34 4 true p39Fast_R34
     let t1 := qprogTqCtrl toom4G t0.2.1.W_lo toom4Out t0.2.2
     (toom4FoldRev t0.2.1 t1.2).2) = p42Fast_R34 :=
  okFoldAllR34_parts.1

theorem okR34_FF_chain :
    Sym6Opt.optChainOK trkR34_FF pFF_mid_R34 [] 0 0 0 0 cs_R34_FF fin_R34_FF = true :=
  okFoldAllR34_parts.2.1

attribute [local irreducible] toom4LeavesMake
  OptSquareR34.toom4InterpFwdR34 OptSquareR34.toom4CascadeFwdR34
  toom4FoldFwd qprogTqCtrl toom4FoldRev
  OptSquareR34.toom4CascadeRevR34 OptSquareR34.toom4InterpRevR34 in
private theorem toom4MidR34OriginalOf_split_gen
    (out M : List Wire) (G : Wire) (pool : Pool)
    (y3Fast : Wire) (lFast : LeafRegs) (p37Fast : Pool)
    (iFast i130Fast i131Fast : InterpRegs)
    (kFast : OptSquareR34.InterpKeptR34) (p38Fast : Pool)
    (c4_130Fast : List Wire) (cStFast : CascadeState) (p39Fast p42Fast : Pool)
    (c4_131Fast : List Wire) (p43Fast : Pool)
    (pIF pCF pFF pQP pFR pCR pIR : Program)
    (hi130 : i130Fast = { iFast with c4 := c4_130Fast })
    (hi131 : i131Fast = { iFast with c4 := c4_131Fast })
    (hy3 : (M.drop 191).headD 0 = y3Fast)
    (hmk : (toom4LeavesMake M pool).2.2 = (lFast, p37Fast))
    (hif : (OptSquareR34.toom4InterpFwdR34 y3Fast lFast p37Fast).2 = (iFast, kFast, p38Fast))
    (hcf : (OptSquareR34.toom4CascadeFwdR34 y3Fast iFast p38Fast).2 = (c4_130Fast, cStFast, p39Fast))
    (hfp : (let t0 := toom4FoldFwd i130Fast cStFast 4 true p39Fast
            let t1 := qprogTqCtrl G t0.2.1.W_lo out t0.2.2
            (toom4FoldRev t0.2.1 t1.2).2) = p42Fast)
    (hcr : (OptSquareR34.toom4CascadeRevR34 y3Fast i130Fast c4_130Fast cStFast p42Fast).2 = (c4_131Fast, p43Fast))
    (hpIF : pIF = fstProg_r34 (OptSquareR34.toom4InterpFwdR34 y3Fast lFast p37Fast))
    (hpCF : pCF = fstProg_r34 (OptSquareR34.toom4CascadeFwdR34 y3Fast iFast p38Fast))
    (hpFF : pFF = fstProg_r34 (toom4FoldFwd i130Fast cStFast 4 true p39Fast))
    (hpQP : pQP = mkQP_r34 out G i130Fast cStFast p39Fast)
    (hpFR : pFR = mkFR_r34 out G i130Fast cStFast p39Fast)
    (hpCR : pCR = fstProg_r34 (OptSquareR34.toom4CascadeRevR34 y3Fast i130Fast c4_130Fast cStFast p42Fast))
    (hpIR : pIR = fstProg_r34 (OptSquareR34.toom4InterpRevR34 y3Fast i131Fast kFast p43Fast)) :
    OptSquareR34.toom4MidR34OriginalOf out M G pool =
      pIF ++ pCF ++ pFF ++ pQP ++ pFR ++ pCR ++ pIR := by
  subst hi130 hi131 hpIF hpCF hpFF hpQP hpFR hpCR hpIR
  unfold OptSquareR34.toom4MidR34OriginalOf mkQP_r34 mkFR_r34 fstProg_r34
  dsimp (config := { etaStruct := .none }) only
  rw [hy3]
  rcases h0 : toom4LeavesMake M pool with ⟨_, _, leafRegs, p37⟩
  rw [h0] at hmk; dsimp only at hmk ⊢
  rcases Prod.mk.injEq .. |>.mp hmk with ⟨rfl, rfl⟩
  rcases h1 : OptSquareR34.toom4InterpFwdR34 y3Fast leafRegs p37 with ⟨p1, iRegs, iKept, p38⟩
  rw [h1] at hif; dsimp only at hif ⊢
  rcases Prod.mk.injEq .. |>.mp hif with ⟨rfl, hif2⟩
  rcases Prod.mk.injEq .. |>.mp hif2 with ⟨rfl, rfl⟩
  rcases h2 : OptSquareR34.toom4CascadeFwdR34 y3Fast iRegs p38 with ⟨p2, c4_130, cSt, p39⟩
  rw [h2] at hcf; dsimp only at hcf ⊢
  rcases Prod.mk.injEq .. |>.mp hcf with ⟨rfl, hcf2⟩
  rcases Prod.mk.injEq .. |>.mp hcf2 with ⟨rfl, rfl⟩
  rcases h3 : toom4FoldFwd { iRegs with c4 := c4_130 } cSt 4 true p39 with ⟨p3, fSt, p40⟩
  rw [h3] at hfp; dsimp only at hfp ⊢
  rcases h4 : qprogTqCtrl G fSt.W_lo out p40 with ⟨p4, p41⟩
  rw [h4] at hfp; dsimp only at hfp ⊢
  rcases h5 : toom4FoldRev fSt p41 with ⟨p5, p42⟩
  rw [h5] at hfp; dsimp only at hfp ⊢
  subst hfp
  rcases h6 : OptSquareR34.toom4CascadeRevR34 y3Fast { iRegs with c4 := c4_130 } c4_130 cSt p42 with ⟨p6, c4_131, p43⟩
  rw [h6] at hcr; dsimp only at hcr ⊢
  rcases Prod.mk.injEq .. |>.mp hcr with ⟨rfl, rfl⟩
  rcases h7 : OptSquareR34.toom4InterpRevR34 y3Fast { iRegs with c4 := c4_131 } iKept p43 with ⟨p7, _, _⟩
  dsimp only

theorem toom4MidR34Original_split :
    OptSquareR34.toom4MidR34Original =
      pIF_R34 ++ pCF_R34 ++ pFF_R34 ++ pQP_R34 ++ pFR_R34 ++ pCR_R34 ++ pIR_R34 :=
  toom4MidR34OriginalOf_split_gen
    toom4Out toom4M toom4G cleanPool1004
    450 lFast_R34 p37Fast_R34
    iRegsFast_R34 iRegs130Fast_R34 iRegs131Fast_R34
    iKeptFast_R34 p38Fast_R34
    c4_130Fast_R34 cStFast_R34 p39Fast_R34 p42Fast_R34
    c4_131Fast_R34 p43Fast_R34
    pIF_R34 pCF_R34 pFF_R34 pQP_R34 pFR_R34 pCR_R34 pIR_R34
    rfl rfl h_y3_r34 h_mk_r34 h_if_r34 h_cf_r34 h_fold_p42_r34 h_cr_p43_r34
    rfl rfl rfl rfl rfl rfl rfl


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
private theorem okR34_IR_chain :
    Sym6Opt.optChainOK trkR34_IR pIR_R34 [] 0 0 0 0 cs_R34_IR fin_R34_IR = true := by
  decide +kernel

private theorem pIFCF_sym6_meta :
    Sym6Opt.optMeta trkR34_IFCF pIFCF_head e0_R34_IFCF 4 0 0 0 = (15, 12, 2) :=
  Sym6Opt.optMeta_of_chainOK trkR34_IFCF pIFCF_head e0_R34_IFCF 4 0 0 0 cs_R34_IFCF
    fin_R34_IFCF.1 1250 15 12 2 okR34_IFCF_chain

private theorem pFF_sym6_meta :
    Sym6Opt.optMeta trkR34_FF pFF_mid_R34 [] 0 0 0 0 = (1, 0, 0) :=
  Sym6Opt.optMeta_of_chainOK trkR34_FF pFF_mid_R34 [] 0 0 0 0 cs_R34_FF
    fin_R34_FF.1 1 1 0 0 okR34_FF_chain

private theorem pIR_sym6_meta :
    Sym6Opt.optMeta trkR34_IR pIR_R34 [] 0 0 0 0 = (7, 4, 0) :=
  Sym6Opt.optMeta_of_chainOK trkR34_IR pIR_R34 [] 0 0 0 0 cs_R34_IR
    fin_R34_IR.1 749 7 4 0 okR34_IR_chain

def pIFCF_head_sym6 : Program := Sym6Opt.optProg trkR34_IFCF pIFCF_head e0_R34_IFCF 4
def pIFCF_sym6 : Program := pIFCF_head_sym6 ++ pIFCF_tail

def pFF_mid_sym6 : Program := Sym6Opt.optProg trkR34_FF pFF_mid_R34 [] 0
def pFF_R34_sym6 : Program := pFF_pre ++ pFF_mid_sym6 ++ pFF_post

def pIR_R34_sym6 : Program := Sym6Opt.optProg trkR34_IR pIR_R34 [] 0

def toom4MidR34_Sym6 : Program :=
  pIFCF_sym6 ++ pFF_R34_sym6 ++ pQP_R34 ++ pFR_R34 ++ pCR_R34 ++ pIR_R34_sym6

def coreO24_R34_Sym6 : Program :=
  OptSquareR34.leavesMakeR34 ++ toom4MidR34_Sym6 ++ OptSquareR34.leavesClearR34

private theorem pIFCF_head_sym6_props :
    toffoliCount pIFCF_head_sym6 + 15 = toffoliCount pIFCF_head ∧
    measurementCount pIFCF_head_sym6 = measurementCount pIFCF_head ∧
    Challenge.gateSlots pIFCF_head_sym6 ≤ Challenge.gateSlots pIFCF_head ∧
    wires pIFCF_head_sym6 ⊆ wires pIFCF_head ∧
    (GatePhysical pIFCF_head → GatePhysical pIFCF_head_sym6) ∧
    (∀ den s m, Sym6Opt.EnvValid trkR34_IFCF 4 den e0_R34_IFCF s.basis → run pIFCF_head_sym6 m s = run pIFCF_head m s) :=
  Sym6Opt.optFwd_props_of_meta trkR34_IFCF pIFCF_head_sym6 pIFCF_head e0_R34_IFCF 4 15 12 2 rfl (by decide) pIFCF_sym6_meta

private theorem pFF_mid_sym6_props :
    toffoliCount pFF_mid_sym6 + 1 = toffoliCount pFF_mid_R34 ∧
    measurementCount pFF_mid_sym6 = measurementCount pFF_mid_R34 ∧
    Challenge.gateSlots pFF_mid_sym6 ≤ Challenge.gateSlots pFF_mid_R34 ∧
    wires pFF_mid_sym6 ⊆ wires pFF_mid_R34 ∧
    (GatePhysical pFF_mid_R34 → GatePhysical pFF_mid_sym6) ∧
    (∀ s m, run pFF_mid_sym6 m s = run pFF_mid_R34 m s) := by
  have h := Sym6Opt.optFwd_props_of_meta trkR34_FF pFF_mid_sym6 pFF_mid_R34 [] 0 1 0 0 rfl (by decide) pFF_sym6_meta
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    fun s m => h.2.2.2.2.2 (fun _ => false) s m (Sym6Opt.envValid_empty trkR34_FF s.basis)⟩

private theorem pIR_sym6_props :
    toffoliCount pIR_R34_sym6 + 7 = toffoliCount pIR_R34 ∧
    measurementCount pIR_R34_sym6 = measurementCount pIR_R34 ∧
    Challenge.gateSlots pIR_R34_sym6 ≤ Challenge.gateSlots pIR_R34 ∧
    wires pIR_R34_sym6 ⊆ wires pIR_R34 ∧
    (GatePhysical pIR_R34 → GatePhysical pIR_R34_sym6) ∧
    (∀ s m, run pIR_R34_sym6 m s = run pIR_R34 m s) := by
  have h := Sym6Opt.optFwd_props_of_meta trkR34_IR pIR_R34_sym6 pIR_R34 [] 0 7 4 0 rfl (by decide) pIR_sym6_meta
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    fun s m => h.2.2.2.2.2 (fun _ => false) s m (Sym6Opt.envValid_empty trkR34_IR s.basis)⟩

attribute [local irreducible] toom4Out toom4M cleanPool1004 toom4LeavesMake
  OptSquareR34.toom4InterpFwdR34 OptSquareR34.toom4CascadeFwdR34
  toom4FoldFwd qprogTqCtrl toom4FoldRev
  OptSquareR34.toom4CascadeRevR34 OptSquareR34.toom4InterpRevR34
  OptSquareR34.toom4LeavesMakeR34 OptSquareR34.toom4LeavesClearR34
  OptSquareR34.toom4BackTupleR34Of OptSquareR34.toom4MidPreIRR34Of
  pIF_R34 pCF_R34 pIFCF_head pIFCF_tail pIFCF_head_sym6
  pFF_R34 pFF_pre pFF_mid_R34 pFF_post pFF_mid_sym6
  pQP_R34 pFR_R34 pCR_R34 pIR_R34 pIR_R34_sym6 in
theorem coreO24_R34_Sym6_spec : W4_Toom4_Outer.CoreToom4Spec coreO24_R34_Sym6 := by
  intro X Mval Bc hX hM s0 m hG hOut hMval hPool
  refine OptSquareR34.coreO24_R34_spec_gen toom4Out toom4M toom4G cleanPool1004 toom4MidR34_Sym6
    (fun tape s y0r y1 y2 y3 hL hLv1 hP37 hY1 _ _ _ _ _ => ?_)
    toom4AllWires1004_nodup toom4Out_length toom4M_length cleanPool1004_length
    X Mval Bc hX hM s0 m hG hOut hMval (fun q hq => hPool q (cleanPool1004_sub_1005 hq))
  change run toom4MidR34_Sym6 tape s = run OptSquareR34.toom4MidR34Original tape s
  obtain ⟨_, h1_mc, _, _, _, h1_run⟩ := pIFCF_head_sym6_props
  obtain ⟨_, h2_mc, _, _, _, h2_run⟩ := pFF_mid_sym6_props
  obtain ⟨_, _, _, _, _, h3_run⟩ := pIR_sym6_props
  have hv := e0_R34_valid y0r y1 y2 y3 s.basis hL hLv1 hP37 hY1
  set midStatic := pFF_post ++ pQP_R34 ++ pFR_R34 ++ pCR_R34
  have hNew : toom4MidR34_Sym6 =
      pIFCF_head_sym6 ++ (pIFCF_tail ++ pFF_pre ++ (pFF_mid_sym6 ++ (midStatic ++ pIR_R34_sym6))) := by
    simp only [toom4MidR34_Sym6, pIFCF_sym6, pFF_R34_sym6, midStatic, List.append_assoc]
  have hOld : OptSquareR34.toom4MidR34Original =
      pIFCF_head ++ (pIFCF_tail ++ pFF_pre ++ (pFF_mid_R34 ++ (midStatic ++ pIR_R34))) := by
    rw [toom4MidR34Original_split]
    have h12 : pIF_R34 ++ pCF_R34 ++ pFF_R34 ++ pQP_R34 ++ pFR_R34 ++ pCR_R34 ++ pIR_R34 =
        (pIF_R34 ++ pCF_R34) ++ pFF_R34 ++ pQP_R34 ++ pFR_R34 ++ pCR_R34 ++ pIR_R34 := by
      simp only [List.append_assoc]
    rw [h12, pIFCF_split, pFF_R34_split]
    simp only [midStatic, List.append_assoc]
  rw [hNew, hOld]
  rw [run_append pIFCF_head_sym6, run_append pIFCF_head, h1_mc, h1_run (denR34 s.basis) s _ hv]
  generalize run pIFCF_head (tape.take (measurementCount pIFCF_head)) s = sA
  generalize tape.drop (measurementCount pIFCF_head) = tA
  rw [run_append (pIFCF_tail ++ pFF_pre), run_append (pIFCF_tail ++ pFF_pre)]
  generalize run (pIFCF_tail ++ pFF_pre) (tA.take (measurementCount (pIFCF_tail ++ pFF_pre))) sA = sB
  generalize tA.drop (measurementCount (pIFCF_tail ++ pFF_pre)) = tB
  rw [run_append pFF_mid_sym6, run_append pFF_mid_R34, h2_mc, h2_run]
  generalize run pFF_mid_R34 (tB.take (measurementCount pFF_mid_R34)) sB = sC
  generalize tB.drop (measurementCount pFF_mid_R34) = tC
  rw [run_append midStatic, run_append midStatic, h3_run]

private theorem coreR34_tc_val :
    (OptSquareR34.toom4LeavesMakeR34Cnt 84).tc +
    (OptSquareR34.buildToom4MidCntR34 84 4 true).2.1.tc +
    (OptSquareR34.toom4LeavesClearR34Cnt 84).tc = 42121 := by decide

private theorem coreR34_mc_val :
    (OptSquareR34.toom4LeavesMakeR34Cnt 84).mc +
    (OptSquareR34.buildToom4MidCntR34 84 4 true).2.1.mc +
    (OptSquareR34.toom4LeavesClearR34Cnt 84).mc = 41990 := by decide

private theorem coreR34_sl_val :
    (OptSquareR34.toom4LeavesMakeR34Cnt 84).sl +
    (OptSquareR34.buildToom4MidCntR34 84 4 true).2.1.sl +
    (OptSquareR34.toom4LeavesClearR34Cnt 84).sl = 626612 := by decide

attribute [local irreducible] OptSquareR34.leavesMakeR34 OptSquareR34.leavesClearR34
  pIF_R34 pCF_R34 pIFCF_head pIFCF_tail pIFCF_head_sym6
  pFF_R34 pFF_pre pFF_mid_R34 pFF_post pFF_mid_sym6
  pQP_R34 pFR_R34 pCR_R34 pIR_R34 pIR_R34_sym6 in
theorem coreO24_R34_Sym6_static :
    (∀ w ∈ wires coreO24_R34_Sym6, w ∈ toom4U) ∧
    GatePhysical coreO24_R34_Sym6 ∧
    toffoliCount coreO24_R34_Sym6 = 42098 ∧
    measurementCount coreO24_R34_Sym6 ≤ 41990 ∧
    Challenge.gateSlots coreO24_R34_Sym6 ≤ 626612 := by
  obtain ⟨hW0, hP0, hT0, hM0, hS0⟩ := OptSquareR34.coreO24_R34_raw_static
  rw [coreR34_tc_val] at hT0
  rw [coreR34_mc_val] at hM0
  rw [coreR34_sl_val] at hS0
  have hRaw :
      (∀ w ∈ wires OptSquareR34.coreO24_R34_raw, w ∈ toom4U) ∧
      GatePhysical OptSquareR34.coreO24_R34_raw ∧
      toffoliCount OptSquareR34.coreO24_R34_raw = 42106 + 15 ∧
      measurementCount OptSquareR34.coreO24_R34_raw ≤ 41990 ∧
      Challenge.gateSlots OptSquareR34.coreO24_R34_raw ≤ 626612 :=
    ⟨hW0, hP0, hT0, le_of_eq hM0, hS0⟩
  obtain ⟨h1_t, h1_m, h1_s, h1_w, h1_p, _⟩ := pIFCF_head_sym6_props
  obtain ⟨h2_t, h2_m, h2_s, h2_w, h2_p, _⟩ := pFF_mid_sym6_props
  obtain ⟨h3_t, h3_m, h3_s, h3_w, h3_p, _⟩ := pIR_sym6_props
  have hSp0 : OptSquareR34.coreO24_R34_raw =
      OptSquareR34.leavesMakeR34 ++ pIFCF_head ++
      (pIFCF_tail ++ pFF_R34 ++ pQP_R34 ++ pFR_R34 ++ pCR_R34 ++ pIR_R34 ++ OptSquareR34.leavesClearR34) := by
    unfold OptSquareR34.coreO24_R34_raw
    rw [toom4MidR34Original_split]
    have h12 : pIF_R34 ++ pCF_R34 ++ pFF_R34 ++ pQP_R34 ++ pFR_R34 ++ pCR_R34 ++ pIR_R34 =
        (pIF_R34 ++ pCF_R34) ++ pFF_R34 ++ pQP_R34 ++ pFR_R34 ++ pCR_R34 ++ pIR_R34 := by
      simp only [List.append_assoc]
    rw [h12, pIFCF_split]
    simp only [List.append_assoc]
  rw [hSp0] at hRaw
  have hSt1 := OptSquareMidCutV2.mid_replace OptSquareR34.leavesMakeR34 pIFCF_head pIFCF_head_sym6
    (pIFCF_tail ++ pFF_R34 ++ pQP_R34 ++ pFR_R34 ++ pCR_R34 ++ pIR_R34 ++ OptSquareR34.leavesClearR34)
    toom4U 15 42106 41990 626612 h1_t h1_m h1_s h1_w h1_p hRaw
  have hSp1 : OptSquareR34.leavesMakeR34 ++ pIFCF_head_sym6 ++
      (pIFCF_tail ++ pFF_R34 ++ pQP_R34 ++ pFR_R34 ++ pCR_R34 ++ pIR_R34 ++ OptSquareR34.leavesClearR34) =
      (OptSquareR34.leavesMakeR34 ++ pIFCF_head_sym6 ++ pIFCF_tail ++ pFF_pre) ++ pFF_mid_R34 ++
      (pFF_post ++ pQP_R34 ++ pFR_R34 ++ pCR_R34 ++ pIR_R34 ++ OptSquareR34.leavesClearR34) := by
    rw [pFF_R34_split]
    simp only [List.append_assoc]
  rw [hSp1] at hSt1
  have hSt2 := OptSquareMidCutV2.mid_replace
    (OptSquareR34.leavesMakeR34 ++ pIFCF_head_sym6 ++ pIFCF_tail ++ pFF_pre) pFF_mid_R34 pFF_mid_sym6
    (pFF_post ++ pQP_R34 ++ pFR_R34 ++ pCR_R34 ++ pIR_R34 ++ OptSquareR34.leavesClearR34)
    toom4U 1 42105 41990 626612 h2_t h2_m h2_s h2_w h2_p hSt1
  have hSp2 : (OptSquareR34.leavesMakeR34 ++ pIFCF_head_sym6 ++ pIFCF_tail ++ pFF_pre) ++ pFF_mid_sym6 ++
      (pFF_post ++ pQP_R34 ++ pFR_R34 ++ pCR_R34 ++ pIR_R34 ++ OptSquareR34.leavesClearR34) =
      (OptSquareR34.leavesMakeR34 ++ pIFCF_head_sym6 ++ pIFCF_tail ++ pFF_pre ++ pFF_mid_sym6 ++ pFF_post ++
        pQP_R34 ++ pFR_R34 ++ pCR_R34) ++ pIR_R34 ++ OptSquareR34.leavesClearR34 := by
    simp only [List.append_assoc]
  rw [hSp2] at hSt2
  have hSt3 := OptSquareMidCutV2.mid_replace
    (OptSquareR34.leavesMakeR34 ++ pIFCF_head_sym6 ++ pIFCF_tail ++ pFF_pre ++ pFF_mid_sym6 ++ pFF_post ++
      pQP_R34 ++ pFR_R34 ++ pCR_R34) pIR_R34 pIR_R34_sym6 OptSquareR34.leavesClearR34
    toom4U 7 42098 41990 626612 h3_t h3_m h3_s h3_w h3_p hSt2
  have hSp3 : coreO24_R34_Sym6 =
      (OptSquareR34.leavesMakeR34 ++ pIFCF_head_sym6 ++ pIFCF_tail ++ pFF_pre ++ pFF_mid_sym6 ++ pFF_post ++
        pQP_R34 ++ pFR_R34 ++ pCR_R34) ++ pIR_R34_sym6 ++ OptSquareR34.leavesClearR34 := by
    simp only [coreO24_R34_Sym6, toom4MidR34_Sym6, pIFCF_sym6, pFF_R34_sym6, List.append_assoc]
  rwa [← hSp3] at hSt3

/-! ### 11 Measured Uncompute Cuts (`MeasCut`) on `coreO24_R34_Sym6` (`42,086 -> 42,075` T) -/

theorem okF_R34 : scanOK pFR_R34 0 sitesF_R34 = true := okFoldAllR34_parts.2.2.1

def foldRevCut_R34 : Program := (cutScan pFR_R34 0 sitesF_R34).getD pFR_R34

theorem cutF_R34 : Cut pFR_R34 foldRevCut_R34 9 := by
  unfold foldRevCut_R34; exact cut_of_scanOK _ sitesF_R34 okF_R34

theorem foldRevCut_R34_eq : foldRevCut_R34 = cutApply pFR_R34 0 sitesF_R34 := by
  unfold foldRevCut_R34; exact getD_cutScan_eq _ _ okF_R34

def preFR_R34 : Program :=
  OptSquareR34.leavesMakeR34 ++ (pIFCF_sym6 ++ pFF_R34_sym6 ++ pQP_R34)

def postFR_R34 : Program := pCR_R34 ++ pIR_R34_sym6 ++ OptSquareR34.leavesClearR34

def coreO24_R34_Cut0 : Program := preFR_R34 ++ (foldRevCut_R34 ++ postFR_R34)

attribute [local irreducible] OptSquareR34.leavesMakeR34 OptSquareR34.leavesClearR34
  pIFCF_sym6 pFF_R34_sym6 pQP_R34 pFR_R34 pCR_R34 pIR_R34_sym6 in
theorem coreO24_R34_Sym6_split : coreO24_R34_Sym6 = preFR_R34 ++ (pFR_R34 ++ postFR_R34) := by
  simp only [coreO24_R34_Sym6, toom4MidR34_Sym6, preFR_R34, postFR_R34, List.append_assoc]

attribute [local irreducible] preFR_R34 postFR_R34 pFR_R34 foldRevCut_R34 in
theorem coreO24_R34_Cut0_ref : Ref coreO24_R34_Sym6 coreO24_R34_Cut0 9 :=
  (Ref.of_cut preFR_R34 postFR_R34 cutF_R34).cast coreO24_R34_Sym6_split.symm rfl

theorem okQ_R34 : scanOK pQP_R34 0 sitesQ_R34 = true := okFoldAllR34_parts.2.2.2.1

def qpCut_R34 : Program := (cutScan pQP_R34 0 sitesQ_R34).getD pQP_R34

theorem cutQ_R34 : Cut pQP_R34 qpCut_R34 1 := by
  unfold qpCut_R34; exact cut_of_scanOK _ sitesQ_R34 okQ_R34

theorem qpCut_R34_eq : qpCut_R34 = cutApply pQP_R34 0 sitesQ_R34 := by
  unfold qpCut_R34; exact getD_cutScan_eq _ _ okQ_R34

def preQP_R34 : Program :=
  OptSquareR34.leavesMakeR34 ++ (pIFCF_sym6 ++ pFF_R34_sym6)

attribute [local irreducible] OptSquareR34.leavesMakeR34 pIFCF_sym6 pFF_R34_sym6
  pQP_R34 foldRevCut_R34 postFR_R34 in
theorem coreO24_R34_Cut0_split :
    coreO24_R34_Cut0 = preQP_R34 ++ (pQP_R34 ++ (foldRevCut_R34 ++ postFR_R34)) := by
  simp only [coreO24_R34_Cut0, preFR_R34, preQP_R34, List.append_assoc]

def coreO24_R34_Cut9 : Program := preQP_R34 ++ (qpCut_R34 ++ (foldRevCut_R34 ++ postFR_R34))

attribute [local irreducible] preQP_R34 qpCut_R34 foldRevCut_R34 postFR_R34 pQP_R34 coreO24_R34_Cut0 in
theorem coreO24_R34_Cut9_ref : Ref coreO24_R34_Sym6 coreO24_R34_Cut9 10 :=
  coreO24_R34_Cut0_ref.trans ((Ref.of_cut preQP_R34 (foldRevCut_R34 ++ postFR_R34) cutQ_R34).cast coreO24_R34_Cut0_split.symm rfl)

private theorem okQF_and_R_R34_sound (base : Program) (h : checkQFAndR_R34 base = true) :
    scanOK base 0 sitesQF_R34 = true ∧
    (cutApply base 0 sitesQF_R34)[7141]? = some (.CCX 5103 4574 5532) ∧
    (cutApply base 0 sitesQF_R34)[7141 + 1 + 2779]? = some (.measureX 5532 [] [.CZ 5575 4192]) ∧
    chainOK (((cutApply base 0 sitesQF_R34).drop (7141 + 1)).take 2779) false (anchor 5532 [] [.CZ 5575 4192])
      [(2223, false, [(5532, 5532)]), (1667, false, [(5532, 5532)]), (1111, false, [(5532, 5532)]), (555, false, [(5532, 5532)])] false [(5532, 5532)] = true := by
  unfold checkQFAndR_R34 at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem okQF_and_R_R34_val :
    checkQFAndR_R34 (cutApply pQP_R34 0 sitesQ_R34 ++ cutApply pFR_R34 0 sitesF_R34) = true :=
  okFoldAllR34_parts.2.2.2.2

theorem okQF_R34 : scanOK (qpCut_R34 ++ foldRevCut_R34) 0 sitesQF_R34 = true := by
  rw [qpCut_R34_eq, foldRevCut_R34_eq]; exact (okQF_and_R_R34_sound _ okQF_and_R_R34_val).1

def qfCut_R34 : Program := (cutScan (qpCut_R34 ++ foldRevCut_R34) 0 sitesQF_R34).getD (qpCut_R34 ++ foldRevCut_R34)

theorem cutQF_R34 : Cut (qpCut_R34 ++ foldRevCut_R34) qfCut_R34 1 := by
  unfold qfCut_R34; exact cut_of_scanOK _ sitesQF_R34 okQF_R34

attribute [local irreducible] preQP_R34 qpCut_R34 foldRevCut_R34 postFR_R34 in
theorem coreO24_R34_Cut9_split :
    coreO24_R34_Cut9 = preQP_R34 ++ ((qpCut_R34 ++ foldRevCut_R34) ++ postFR_R34) := by
  simp only [coreO24_R34_Cut9, List.append_assoc]

def coreO24_R34_Cut10 : Program := preQP_R34 ++ (qfCut_R34 ++ postFR_R34)

attribute [local irreducible] preQP_R34 qpCut_R34 foldRevCut_R34 qfCut_R34 postFR_R34 coreO24_R34_Cut9 in
theorem coreO24_R34_Cut10_ref : Ref coreO24_R34_Sym6 coreO24_R34_Cut10 11 :=
  coreO24_R34_Cut9_ref.trans ((Ref.of_cut preQP_R34 postFR_R34 cutQF_R34).cast coreO24_R34_Cut9_split.symm rfl)

theorem qfCut_R34_eq : qfCut_R34 = cutApply (qpCut_R34 ++ foldRevCut_R34) 0 sitesQF_R34 := by
  unfold qfCut_R34; exact getD_cutScan_eq _ _ okQF_R34

theorem okR_R34_k : qfCut_R34[7141]? = some (.CCX 5103 4574 5532) := by
  rw [qfCut_R34_eq, qpCut_R34_eq, foldRevCut_R34_eq]; exact (okQF_and_R_R34_sound _ okQF_and_R_R34_val).2.1

theorem okR_R34_m : qfCut_R34[7141 + 1 + 2779]? = some (.measureX 5532 [] [.CZ 5575 4192]) := by
  rw [qfCut_R34_eq, qpCut_R34_eq, foldRevCut_R34_eq]; exact (okQF_and_R_R34_sound _ okQF_and_R_R34_val).2.2.1

theorem okR_R34_chain : chainOK ((qfCut_R34.drop (7141 + 1)).take 2779) false (anchor 5532 [] [.CZ 5575 4192])
    [(2223, false, [(5532, 5532)]), (1667, false, [(5532, 5532)]), (1111, false, [(5532, 5532)]), (555, false, [(5532, 5532)])] false [(5532, 5532)] = true := by
  rw [qfCut_R34_eq, qpCut_R34_eq, foldRevCut_R34_eq]; exact (okQF_and_R_R34_sound _ okQF_and_R_R34_val).2.2.2

def qfCut2_R34 : Program := qfCut_R34.take 7141 ++ .measureX 5532 [] [.CZ 5103 4574] :: qfCut_R34.drop (7141 + 1)

theorem cutR_R34 : Cut qfCut_R34 qfCut2_R34 1 :=
  cut_at qfCut_R34 7141 2779 5103 4574 5532 [] [.CZ 5575 4192] okR_R34_k okR_R34_m (by decide) (by decide)
    (pullR_of_chainOK _ _ _ _ okR_R34_chain)

def coreO24_R34_Cut : Program := preQP_R34 ++ (qfCut2_R34 ++ postFR_R34)

attribute [local irreducible] preQP_R34 qfCut_R34 qfCut2_R34 postFR_R34 in
theorem coreO24_R34_Cut_ref : Ref coreO24_R34_Sym6 coreO24_R34_Cut 12 :=
  coreO24_R34_Cut10_ref.trans ((Ref.of_cut preQP_R34 postFR_R34 cutR_R34).cast rfl rfl)

attribute [local irreducible] coreO24_R34_Cut coreO24_R34_Sym6 in
theorem coreO24_R34_Cut_spec : W4_Toom4_Outer.CoreToom4Spec coreO24_R34_Cut := by
  intro X M Bc hX hM s m' hG hOut hMv hPool
  have hph : ∀ m, (run coreO24_R34_Sym6 m s).phase = s.phase :=
    fun m => (coreO24_R34_Sym6_spec X M Bc hX hM s m hG hOut hMv hPool).1
  obtain ⟨m, e⟩ := coreO24_R34_Cut_ref.sim s hph m'
  rw [e]
  exact coreO24_R34_Sym6_spec X M Bc hX hM s m hG hOut hMv hPool

attribute [local irreducible] coreO24_R34_Cut coreO24_R34_Sym6 in
theorem coreO24_R34_Cut_static :
    (∀ w ∈ wires coreO24_R34_Cut, w ∈ toom4U) ∧
    GatePhysical coreO24_R34_Cut ∧
    toffoliCount coreO24_R34_Cut = 42086 ∧
    measurementCount coreO24_R34_Cut ≤ 42002 ∧
    Challenge.gateSlots coreO24_R34_Cut ≤ 626624 := by
  obtain ⟨hW, hP, hT, hM, hS⟩ := coreO24_R34_Sym6_static
  have r := coreO24_R34_Cut_ref
  refine ⟨fun w hw => hW w (r.ws hw), r.ph hP, ?_, ?_, ?_⟩
  · have := r.tof; omega
  · have := r.mc; omega
  · have := r.sl; omega


end ECDSAAdd.Entrant.OptSquareR34SuperWire
end
