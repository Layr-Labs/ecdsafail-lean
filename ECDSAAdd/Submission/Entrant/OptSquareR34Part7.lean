import ECDSAAdd.Submission.Entrant.OptSquareR34Part6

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
