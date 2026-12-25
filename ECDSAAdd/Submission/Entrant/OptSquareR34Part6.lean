import ECDSAAdd.Submission.Entrant.OptSquareR34Part5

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
