import ECDSAAdd.Submission.Entrant.OptSquareR34Part3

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

private theorem c6_val_eq (y3 : Nat) : y3 % 2 + 2 * (2 * (y3 * y3 / 4)) = iv_c6 y3 := by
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
