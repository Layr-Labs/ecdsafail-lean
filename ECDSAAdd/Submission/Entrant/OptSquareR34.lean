import ECDSAAdd.Submission.Entrant.OptSquareR34Part4

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OptSquareR34

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic ECDSAAdd.Entrant
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7 W4_Toom4_Sem7a

-- ===== Merged from OptSquareR34Part5.lean =====

theorem count_mem_of_le {α : Type} [DecidableEq α] {l₁ l₂ : List α} {x : α}
    (hle : ∀ u, l₁.count u ≤ l₂.count u) (hm : x ∈ l₁) : x ∈ l₂ :=
  List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hm; have := hle x; omega)

theorem c6_val_eq (y3 : Nat) : y3 % 2 + 2 * (2 * (y3 * y3 / 4)) = iv_c6 y3 := by
  unfold iv_c6 c6Of
  have h1 : y3 * y3 = 4 * (y3 * y3 / 4) + y3 * y3 % 4 := (Nat.div_add_mod (y3 * y3) 4).symm
  have h2 : y3 * y3 % 4 = y3 % 2 := by
    rw [Nat.mul_mod]
    have h4 : y3 % 4 = 0 ∨ y3 % 4 = 1 ∨ y3 % 4 = 2 ∨ y3 % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp [h] <;> omega
  omega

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

-- ===== Merged from OptSquareR34Part6.lean =====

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

-- ===== Merged from OptSquareR34Part7.lean =====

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

-- ===== Merged from OptSquareR34Part8.lean =====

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

-- ===== Merged from OptSquareR34.lean =====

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
  toom4BackTupleR34Of toom4Out toom4M toom4G cleanPool1005

def leavesMakeR34 : Program :=
  toom4LeavesMakeR34 toom4M OptSquare.toom4LeafRegs OptSquare.toom4P37

def leavesClearR34 : Program :=
  toom4LeavesClearR34 toom4M toom4BackTupleR34.1 toom4BackTupleR34.2

def toom4MidR34Original : Program :=
  toom4MidR34OriginalOf toom4Out toom4M toom4G cleanPool1005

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
    (hout : out.length = 256) (hM : M.length = 255) (hpoolLen : pool.length = 1005) :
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
  have hp44_ge : 85 ≤ p44.length := by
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

attribute [local irreducible] toom4Out toom4M cleanPool1005 toom4LeavesMake
  toom4InterpFwdR34 toom4CascadeFwdR34 toom4FoldFwd qprogTqCtrl toom4FoldRev
  toom4CascadeRevR34 toom4InterpRevR34 toom4LeavesMakeR34 toom4LeavesClearR34
  toom4BackTupleR34Of toom4MidPreIRR34Of in
/-- Exact Hoare specification `CoreToom4Spec coreO24_R34_raw`. -/
theorem coreO24_R34_raw_spec : W4_Toom4_Outer.CoreToom4Spec coreO24_R34_raw :=
  coreO24_R34_spec_gen toom4Out toom4M toom4G cleanPool1005 toom4MidR34Original
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
    toom4AllWires_nodup toom4Out_length toom4M_length cleanPool1005_length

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

attribute [local irreducible] toom4Out toom4M cleanPool1005 toom4LeavesMake
  toom4InterpFwdR34 toom4CascadeFwdR34 toom4FoldFwd qprogTqCtrl toom4FoldRev
  toom4CascadeRevR34 toom4InterpRevR34 toom4LeavesMakeR34 toom4LeavesClearR34
  toom4BackTupleR34Of toom4MidR34OriginalOf toom4U in
theorem coreO24_R34_raw_static :
    (∀ w ∈ wires coreO24_R34_raw, w ∈ toom4U) ∧
    GatePhysical coreO24_R34_raw ∧
    toffoliCount coreO24_R34_raw =
      (toom4LeavesMakeR34Cnt 85).tc + (buildToom4MidCntR34 85 4 true).2.1.tc + (toom4LeavesClearR34Cnt 85).tc ∧
    measurementCount coreO24_R34_raw =
      (toom4LeavesMakeR34Cnt 85).mc + (buildToom4MidCntR34 85 4 true).2.1.mc + (toom4LeavesClearR34Cnt 85).mc ∧
    Challenge.gateSlots coreO24_R34_raw ≤
      (toom4LeavesMakeR34Cnt 85).sl + (buildToom4MidCntR34 85 4 true).2.1.sl + (toom4LeavesClearR34Cnt 85).sl := by
  have hMkZ := W4_Toom4_Sem7a.toom4LeavesMake_spec toom4M cleanPool1005
    (nodup_of_count_le_local toom4AllWires_nodup (fun w => by simp only [toom4AllWires, List.count_append]; omega))
    toom4M_length (by rw [cleanPool1005_length]; decide) ⟨false, fun _ => false⟩ [] (fun _ _ => rfl)
  obtain ⟨hL_len, hp37_l, hPerm1, _, _, _, _⟩ := hMkZ
  have hPerm1_cnt : ∀ w, (W4_Toom4_Square.leafRegsWires OptSquare.toom4LeafRegs).count w + OptSquare.toom4P37.count w =
      cleanPool1005.count w := fun w => by
    have := hPerm1.count_eq (a := w); simp only [OptSquare.toom4LeafRegs, OptSquare.toom4P37, W4_Toom4_Sem7a.leafRegsWires, W4_Toom4_Square.leafRegsWires, List.count_append] at *; omega
  have hctx_mk : CtxOK toom4U (toom4M ++ W4_Toom4_Square.leafRegsWires OptSquare.toom4LeafRegs ++ OptSquare.toom4P37) :=
    toom4U_ctxOK.of_count_le (fun w => by have := hPerm1_cnt w; simp only [List.count_append]; omega)
  have hp37_85 : OptSquare.toom4P37.length = 85 := by
    change (toom4LeavesMake toom4M cleanPool1005).2.2.2.length = 85
    rw [hp37_l, cleanPool1005_length]
  have hMkStat := toom4LeavesMakeR34_stat toom4M OptSquare.toom4LeafRegs OptSquare.toom4P37 hctx_mk toom4M_length hL_len (by omega)
  rw [hp37_85] at hMkStat
  have hMidOk : (buildToom4MidCntR34 85 4 true).1 = true := by decide
  have hMidStat := buildToom4MidR34_stat toom4Out toom4M toom4G cleanPool1005 85
    toom4U_ctxOK toom4Out_length toom4M_length hL_len hp37_85 hPerm1_cnt hMidOk
  have hP44_85 : (buildToom4MidCntR34 85 4 true).2.2 = 85 := by decide
  have hCl_p44 : toom4BackTupleR34.2.length = 85 := hMidStat.2.2.1.trans hP44_85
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
