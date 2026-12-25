import ECDSAAdd.Submission.Entrant.OptSquareR34Part4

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

end ECDSAAdd.Entrant.OptSquareR34
