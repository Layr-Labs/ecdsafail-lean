import ECDSAAdd.Submission.Entrant.OptSquareR34Part7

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
