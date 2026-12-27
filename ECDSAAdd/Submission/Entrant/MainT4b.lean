import ECDSAAdd.Challenge.Contract
import ECDSAAdd.Framework.Semantics
import ECDSAAdd.Framework.WireRename
import ECDSAAdd.Framework.WireRenamePool
import ECDSAAdd.Submission.Entrant.MainW3
import ECDSAAdd.Submission.Entrant.MainT4a

set_option linter.constructorNameAsVariable false
section Consolidated_OptSquareR34Part3
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open ECDSAAdd.Entrant.OptSquare
namespace ECDSAAdd.Entrant.OptSquareR34
open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic ECDSAAdd.Entrant
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7 W4_Toom4_Sem7a
section R34StatProofs
attribute [local irreducible]
  alloc alloc1 alloc2 alloc3 release release1
  grow shrinkTop rshiftRelease lshiftAlloc
  addGidney subGidneyCout0T addKBC addKBCRev subKBC subKBCRev rsubKBC rsubKBCRev
  exactDiv2kp1KBC exactMul2kp1KBC exactDiv2km1KBC exactMul2km1KBC
  addGidneyCnt subGidneyCout0TCnt addKBCCnt addKBCRevCnt subKBCCnt subKBCRevCnt
  rsubKBCCnt rsubKBCRevCnt exactDiv2kp1KBCCnt exactMul2kp1KBCCnt
  exactDiv2km1KBCCnt exactMul2km1KBCCnt
  ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount Challenge.gateSlots

private theorem r4_split3 (r4 : List Wire) (hr4 : 3 ≤ r4.length) :
    r4 = r4.headD 0 :: (r4.drop 1).headD 0 :: (r4.drop 2).headD 0 :: r4.drop 3 := by
  rcases r4 with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp at hr4 ⊢

private theorem split_top1 (l : List Wire) (n : Nat) (hl : l.length = n + 1) :
    l = l.take n ++ [(l.drop n).headD 0] := by
  have hd : (l.drop n).length = 1 := by simp [hl]
  rcases he : l.drop n with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp [he] at hd
  · have := List.take_append_drop n l; rw [he] at this; simpa using this.symm
  · simp [he] at hd

private theorem split_top2 (l : List Wire) (n : Nat) (hl : l.length = n + 2) :
    l = l.take n ++ [(l.drop n).headD 0, (l.drop (n + 1)).headD 0] := by
  have hd : (l.drop n).length = 2 := by simp [hl]
  rcases he : l.drop n with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp [he] at hd
  · simp [he] at hd
  · have h1 := List.take_append_drop n l
    have h2 : l.drop (n + 1) = [b] := by
      have : l.drop (n + 1) = (l.drop n).drop 1 := by rw [List.drop_drop]
      rw [this, he]; rfl
    rw [he] at h1; rw [h2]; simpa using h1.symm
  · simp [he] at hd

private theorem count_eq_zero_of_head_eq {a b : Wire} {l : List Wire} (h : a = b) :
    [a].count b = 1 := by simp [h]

private theorem progStat_X' {U : List Wire} {a : Wire} (ha : a ∈ U) :
    ProgStat U [.X a] ⟨0, 0, 1⟩ := ProgStat.X ha

private def InterpFwdPostR34_Static (U : List Wire) (L : LeafRegs) (pool : Pool)
    (res : Program × InterpRegs × InterpKeptR34 × Pool)
    (cnt : Bool × Counts × InterpKeptShapeR34 × Nat) : Prop :=
  ProgStat U res.1 cnt.2.1 ∧
  InterpRegsLenR34 res.2.1 ∧
  interpKeptShapeR34 res.2.2.1 = cnt.2.2.1 ∧
  res.2.2.2.length = cnt.2.2.2 ∧
  ∀ w, (W4_Toom4_Square.interpRegsWires res.2.1).count w +
    (interpKeptWiresR34 res.2.2.1).count w + res.2.2.2.count w =
    (W4_Toom4_Square.leafRegsWires L).count w + pool.count w

set_option maxHeartbeats 1000000 in
theorem toom4InterpFwdR34_stat {U : List Wire} (y3_0 : Wire) (L : LeafRegs) (pool : Pool)
    (hctx : CtxOK U ([y3_0] ++ W4_Toom4_Square.leafRegsWires L ++ pool)) (hL : W4_Toom4_Square.LeafRegsLen L)
    (hok : (toom4InterpFwdR34Cnt pool.length).1 = true) :
    let res := toom4InterpFwdR34 y3_0 L pool
    let cnt := toom4InterpFwdR34Cnt pool.length
    ProgStat U res.1 cnt.2.1 ∧
    InterpRegsLenR34 res.2.1 ∧
    interpKeptShapeR34 res.2.2.1 = cnt.2.2.1 ∧
    res.2.2.2.length = cnt.2.2.2 ∧
    ∀ w, (W4_Toom4_Square.interpRegsWires res.2.1).count w +
      (interpKeptWiresR34 res.2.2.1).count w + res.2.2.2.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := by
  change InterpFwdPostR34_Static U L pool (toom4InterpFwdR34 y3_0 L pool) (toom4InterpFwdR34Cnt pool.length)
  unfold toom4InterpFwdR34Cnt at hok ⊢
  obtain ⟨_r, hs01⟩ : ∃ z, rsubKBCCnt 132 132 (pool.length - 2) = z := ⟨_, rfl⟩; rw [hs01] at hok ⊢; rcases _r with ⟨ok01, c01, sh01, a01⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs02⟩ : ∃ z, subKBCCnt 133 133 false false (a01 + 1 + 1) = z := ⟨_, rfl⟩; rw [hs02] at hok ⊢; rcases _r with ⟨ok02, c02, sh02, a02⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs03⟩ : ∃ z, subKBCCnt 128 132 false false (a02 - 3) = z := ⟨_, rfl⟩; rw [hs03] at hok ⊢; rcases _r with ⟨ok03, c03, sh03, a03⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs04⟩ : ∃ z, subKBCCnt 128 132 false false (3 + a03 - 1) = z := ⟨_, rfl⟩; rw [hs04] at hok ⊢; rcases _r with ⟨ok04, c04, sh04, a04⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs05⟩ : ∃ z, subKBCCnt 132 132 false false (a04 + 1) = z := ⟨_, rfl⟩; rw [hs05] at hok ⊢; rcases _r with ⟨ok05, c05, sh05, a05⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs06⟩ : ∃ z, subKBCCnt 131 132 false false a05 = z := ⟨_, rfl⟩; rw [hs06] at hok ⊢; rcases _r with ⟨ok06, c06, sh06, a06⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs07⟩ : ∃ z, addKBCCnt 131 134 false false (a06 + 1) = z := ⟨_, rfl⟩; rw [hs07] at hok ⊢; rcases _r with ⟨ok07, c07, sh07, a07⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs08⟩ : ∃ z, addKBCCnt 128 130 false false (a07 - 1) = z := ⟨_, rfl⟩; rw [hs08] at hok ⊢; rcases _r with ⟨ok08, c08, sh08, a08⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs09⟩ : ∃ z, addKBCCnt 125 133 false false (a08 + 1) = z := ⟨_, rfl⟩; rw [hs09] at hok ⊢; rcases _r with ⟨ok09, c09, sh09, a09⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs10⟩ : ∃ z, subKBCCnt 134 134 false false (a09 + 2) = z := ⟨_, rfl⟩; rw [hs10] at hok ⊢; rcases _r with ⟨ok10, c10, sh10, a10⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs11⟩ : ∃ z, addKBCCnt 134 135 false false (a10 - 1) = z := ⟨_, rfl⟩; rw [hs11] at hok ⊢; rcases _r with ⟨ok11, c11, sh11, a11⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs12⟩ : ∃ z, exactDiv2kp1KBCCnt 132 1 (a11 + 1 + 1) = z := ⟨_, rfl⟩; rw [hs12] at hok ⊢; rcases _r with ⟨ok12, c12, sh12, a12⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs13⟩ : ∃ z, addKBCCnt 131 131 false false (a12 + 2) = z := ⟨_, rfl⟩; rw [hs13] at hok ⊢; rcases _r with ⟨ok13, c13, sh13, a13⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs14⟩ : ∃ z, subKBCCnt 128 136 false false (a13 + 1 - 1) = z := ⟨_, rfl⟩; rw [hs14] at hok ⊢; rcases _r with ⟨ok14, c14, sh14, a14⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs15⟩ : ∃ z, subKBCCnt 128 130 false false (a14 + 1 - 3) = z := ⟨_, rfl⟩; rw [hs15] at hok ⊢; rcases _r with ⟨ok15, c15, sh15, a15⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs16⟩ : ∃ z, exactDiv2kp1KBCCnt 133 3 (3 + a15 + 2 + 1) = z := ⟨_, rfl⟩; rw [hs16] at hok ⊢; rcases _r with ⟨ok16, c16, sh16, a16⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs17⟩ : ∃ z, subKBCCnt 129 130 false false (a16 + 4) = z := ⟨_, rfl⟩; rw [hs17] at hok ⊢; rcases _r with ⟨ok17, c17, sh17, a17⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs18⟩ : ∃ z, subKBCCnt 130 132 false false (a17 + 1) = z := ⟨_, rfl⟩; rw [hs18] at hok ⊢; rcases _r with ⟨ok18, c18, sh18, a18⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs19⟩ : ∃ z, rsubKBCCnt 134 134 (a18 - 1 - 4) = z := ⟨_, rfl⟩; rw [hs19] at hok ⊢; rcases _r with ⟨ok19, c19, sh19, a19⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs20⟩ : ∃ z, exactDiv2km1KBCCnt 132 4 (a19 + 1 + 1) = z := ⟨_, rfl⟩; rw [hs20] at hok ⊢; rcases _r with ⟨ok20, c20, sh20, a20⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs21⟩ : ∃ z, subKBCCnt 128 129 false false (a20 + 4) = z := ⟨_, rfl⟩; rw [hs21] at hok ⊢; rcases _r with ⟨ok21, c21, sh21, a21⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨okc0, ok01⟩, ok02⟩, okc3⟩, ok03⟩, okc5⟩, ok04⟩, ok05⟩, ok06⟩, ok07⟩, okc10⟩, ok08⟩, ok09⟩, ok10⟩, okc14⟩, ok11⟩, ok12⟩, ok13⟩, okc18⟩, ok14⟩, okc20⟩, ok15⟩, ok16⟩, ok17⟩, ok18⟩, okc25⟩, okc26⟩, ok19⟩, ok20⟩, ok21⟩ := hok
  obtain ⟨hr0_l, hr1_l, hr2_l, hr3_l, hr4_l, hr5_l, hr6_l⟩ := hL
  unfold toom4InterpFwdR34 exactDiv3KBC exactDiv9KBC exactDiv15KBC
  dsimp (config := { etaStruct := .none }) only
  have hI0 : ∀ w, L.r0Hi.count w + L.r1.count w + L.r2.count w + L.r3.count w + L.r4.count w +
      L.r5.count w + L.r6Hi.count w + pool.count w = (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    simp only [W4_Toom4_Square.leafRegsWires, List.count_append]
  -- 01
  have hq1 := W4_Toom4_Square.grow_spec L.r2 2 pool (of_decide_eq_true okc0)
  rcases he : grow L.r2 2 pool with ⟨r2_1, p1⟩; rw [he] at hq1; dsimp (config := { etaStruct := .none }) only at hq1 ⊢; clear he
  have h01 := W4_Toom4_Square.rsubKBC_stat L.r1 r2_1 p1
    (hctx.of_count_le fun w => by have := hI0 w; have := hq1.2.2 w; simp only [List.count_append]; omega)
    (by rw [hr1_l, hq1.1, hr2_l, hq1.2.1, hs01]; exact ok01)
  rcases he : rsubKBC L.r1 r2_1 p1 with ⟨q01, k01, p2⟩; rw [he, hr1_l, hq1.1, hr2_l, hq1.2.1, hs01] at h01; dsimp (config := { etaStruct := .none }) only at h01 ⊢; clear he
  have hq3 := W4_Toom4_Square.rshiftRelease_spec r2_1 1 p2 (by omega)
  rcases he : rshiftRelease r2_1 1 p2 with ⟨r2_2, p3⟩; rw [he] at hq3; dsimp (config := { etaStruct := .none }) only at hq3 ⊢; clear he
  have hl_r2_2 : r2_2.length = 131 := by omega
  have hpl_p3 : p3.length = a01 + 1 := by omega
  have hI1 : ∀ w, L.r0Hi.count w + L.r1.count w + r2_2.count w + L.r3.count w + L.r4.count w + L.r5.count w + L.r6Hi.count w +
      (k01.map BankEntry.kc).count w + p3.count w = (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI0 w; have := hq1.2.2 w; have := h01.2.2.2 w; have := hq3.2.2 w; omega
  -- 02
  set r4_0 := L.r4.headD 0
  set s4 := (L.r4.drop 1).headD 0
  set r4_2 := (L.r4.drop 2).headD 0
  set r4_133 := L.r4.drop 3 ++ [s4]
  set r3_133 := L.r3.drop 3
  have hr4_sp := r4_split3 L.r4 (by omega)
  have hr4_cnt : ∀ w, [r4_0].count w + [s4].count w + [r4_2].count w + (L.r4.drop 3).count w = L.r4.count w := fun w => by
    conv_rhs => rw [hr4_sp]
    simp only [List.count_cons, List.count_nil, r4_0, s4, r4_2]; omega
  have hl_r4_133 : r4_133.length = 133 := by simp [r4_133, hr4_l]
  have hl_r3_133 : r3_133.length = 133 := by simp [r3_133, hr3_l]
  have hrp4 := W4_Toom4_Square.release1_spec r4_2 p3
  obtain ⟨p4, hp4⟩ : ∃ z, release1 r4_2 p3 = z := ⟨_, rfl⟩; rw [hp4] at hrp4 ⊢; clear hp4
  have hpl_p4 : p4.length = a01 + 1 + 1 := by omega
  have h02 := W4_Toom4_Square.subKBC_stat r3_133 r4_133 none none p4
    (hctx.of_count_le fun w => by
      have := hI1 w; have := hr4_cnt w; have := hrp4.2 w; have := W4_Toom4_Sem.count_drop_le L.r3 3 w
      simp only [W4_Toom4_Square.optL_none, r4_133, r3_133, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r3_133, hl_r4_133, hpl_p4, Option.isSome_none, hs02]; exact ok02)
  rcases he : subKBC r3_133 r4_133 none none p4 with ⟨q02, k02, p5⟩
  rw [he, hl_r3_133, hl_r4_133, Option.isSome_none, hpl_p4, hs02] at h02; dsimp (config := { etaStruct := .none }) only at h02 ⊢; clear he
  set r4_2s := r4_0 :: r4_133
  have hl_r4_2s : r4_2s.length = 134 := by simp [r4_2s, hl_r4_133]
  have hI2 : ∀ w, L.r0Hi.count w + L.r1.count w + r2_2.count w + L.r3.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w) + p5.count w = (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI1 w; have := hr4_cnt w; have := hrp4.2 w; have := h02.2.2.2 w
    simp only [r4_2s, r4_133, List.count_cons, List.count_append, List.count_nil] at *; omega
  -- 03
  have ha03 := W4_Toom4_Square.alloc3_spec p5 (by rw [h02.2.2.1]; exact of_decide_eq_true okc3)
  rcases he : alloc3 p5 with ⟨w1, z1, z2, p7⟩; rw [he] at ha03; dsimp (config := { etaStruct := .none }) only at ha03 ⊢; clear he
  have hs03l : (w1 :: z1 :: z2 :: L.r0Hi).length = 128 := by simp [hr0_l]
  have h03 := W4_Toom4_Square.subKBC_stat (w1 :: z1 :: z2 :: L.r0Hi) L.r1 none none p7
    (hctx.of_count_le fun w => by
      have := hI2 w; have := ha03.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs03l, hr1_l, ha03.1, h02.2.2.1, Option.isSome_none, hs03]; exact ok03)
  rcases he : subKBC (w1 :: z1 :: z2 :: L.r0Hi) L.r1 none none p7 with ⟨q03b, k03, p8⟩
  rw [he, hs03l, hr1_l, Option.isSome_none, ha03.1, h02.2.2.1, hs03] at h03; dsimp (config := { etaStruct := .none }) only at h03 ⊢; clear he
  have hX03 := progStat_X' (a := w1) (hctx.mem_of_count_le fun w => by
    have := hI2 w; have := ha03.2 w
    have hle : [w1].count w ≤ [w1, z1, z2].count w := (List.singleton_sublist.mpr (by simp)).count_le w
    simp only [List.count_append] at *; omega)
  have hP03 := (hX03.append h03.1).append hX03
  have hr03 := W4_Toom4_Square.release_spec [w1, z1, z2] p8
  obtain ⟨p9, he⟩ : ∃ z, release [w1, z1, z2] p8 = z := ⟨_, rfl⟩; rw [he] at hr03 ⊢; clear he
  have hpl_p9 : p9.length = 3 + a03 := by rw [hr03.1, h03.2.2.1]; rfl
  have hI3 : ∀ w, L.r0Hi.count w + L.r1.count w + r2_2.count w + L.r3.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w) + p9.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI2 w; have := ha03.2 w; have := h03.2.2.2 w; have := hr03.2 w
    simp only [List.count_cons, List.count_nil, List.count_append] at *; omega
  -- 04
  have ha04 := W4_Toom4_Square.alloc1_spec p9 (by rw [hpl_p9]; exact of_decide_eq_true okc5)
  rcases he : alloc1 p9 with ⟨z3, p10⟩; rw [he] at ha04; dsimp (config := { etaStruct := .none }) only at ha04 ⊢; clear he
  have hs04l : (y3_0 :: z3 :: L.r6Hi).length = 128 := by simp [hr6_l]
  have h04 := W4_Toom4_Square.subKBC_stat (y3_0 :: z3 :: L.r6Hi) L.r1 none none p10
    (hctx.of_count_le fun w => by
      have := hI3 w; have := ha04.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs04l, hr1_l, ha04.1, hpl_p9, Option.isSome_none, hs04]; exact ok04)
  rcases he : subKBC (y3_0 :: z3 :: L.r6Hi) L.r1 none none p10 with ⟨q04, k04, p11⟩
  rw [he, hs04l, hr1_l, Option.isSome_none, ha04.1, hpl_p9, hs04] at h04; dsimp (config := { etaStruct := .none }) only at h04 ⊢; clear he
  have hr04 := W4_Toom4_Square.release1_spec z3 p11
  obtain ⟨p12, he⟩ : ∃ z, release1 z3 p11 = z := ⟨_, rfl⟩; rw [he] at hr04 ⊢; clear he
  have hpl_p12 : p12.length = a04 + 1 := by omega
  have hI4 : ∀ w, L.r0Hi.count w + L.r1.count w + r2_2.count w + L.r3.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w + (k04.map BankEntry.kc).count w) + p12.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI3 w; have := ha04.2 w; have := h04.2.2.2 w; have := hr04.2 w
    simp only [List.count_cons, List.count_nil, List.count_append] at *; omega
  -- 05
  have hd05 : (L.r5.drop 4).length = 132 := by simp [hr5_l]
  have h05 := W4_Toom4_Square.subKBC_stat L.r1 (L.r5.drop 4) none none p12
    (hctx.of_count_le fun w => by
      have := hI4 w; have := W4_Toom4_Sem.count_drop_le L.r5 4 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hr1_l, hd05, hpl_p12, Option.isSome_none, hs05]; exact ok05)
  rcases he : subKBC L.r1 (L.r5.drop 4) none none p12 with ⟨q05, k05, p13⟩
  rw [he, hr1_l, hd05, Option.isSome_none, hpl_p12, hs05] at h05; dsimp (config := { etaStruct := .none }) only at h05 ⊢; clear he
  -- 06
  have h06 := W4_Toom4_Square.subKBC_stat r2_2 L.r1 none none p13
    (hctx.of_count_le fun w => by
      have := hI4 w; have := h05.2.2.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r2_2, hr1_l, h05.2.2.1, Option.isSome_none, hs06]; exact ok06)
  rcases he : subKBC r2_2 L.r1 none none p13 with ⟨q06, k06, p14⟩
  rw [he, hl_r2_2, hr1_l, Option.isSome_none, h05.2.2.1, hs06] at h06; dsimp (config := { etaStruct := .none }) only at h06 ⊢; clear he
  have hq15 := W4_Toom4_Square.shrinkTop_spec L.r1 1 p14 (by omega)
  rcases he : shrinkTop L.r1 1 p14 with ⟨r1_1, p15⟩; rw [he] at hq15; dsimp (config := { etaStruct := .none }) only at hq15 ⊢; clear he
  have hl_r1_1 : r1_1.length = 131 := by omega
  have hpl_p15 : p15.length = a06 + 1 := by omega
  have hI6 : ∀ w, L.r0Hi.count w + r1_1.count w + r2_2.count w + L.r3.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w +
       (k04.map BankEntry.kc).count w + (k05.map BankEntry.kc).count w + (k06.map BankEntry.kc).count w) + p15.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI4 w; have := h05.2.2.2 w; have := h06.2.2.2 w; have := hq15.2.2 w; omega
  -- 07
  have hd07 : (L.r3.drop 2).length = 134 := by simp [hr3_l]
  have h07 := W4_Toom4_Square.addKBC_stat r1_1 (L.r3.drop 2) none none p15
    (hctx.of_count_le fun w => by
      have := hI6 w; have := W4_Toom4_Sem.count_drop_le L.r3 2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r1_1, hd07, hpl_p15, Option.isSome_none, hs07]; exact ok07)
  rcases he : addKBC r1_1 (L.r3.drop 2) none none p15 with ⟨q07, k07, p16⟩
  rw [he, hl_r1_1, hd07, Option.isSome_none, hpl_p15, hs07] at h07; dsimp (config := { etaStruct := .none }) only at h07 ⊢; clear he
  -- 08
  have ha08 := W4_Toom4_Square.alloc1_spec p16 (by rw [h07.2.2.1]; exact of_decide_eq_true okc10)
  rcases he : alloc1 p16 with ⟨z4, p17⟩; rw [he] at ha08; dsimp (config := { etaStruct := .none }) only at ha08 ⊢; clear he
  have hs08l : (y3_0 :: z4 :: L.r6Hi).length = 128 := by simp [hr6_l]
  have hd08 : (L.r3.drop 6).length = 130 := by simp [hr3_l]
  have h08 := W4_Toom4_Square.addKBC_stat (y3_0 :: z4 :: L.r6Hi) (L.r3.drop 6) none none p17
    (hctx.of_count_le fun w => by
      have := hI6 w; have := h07.2.2.2 w; have := ha08.2 w; have := W4_Toom4_Sem.count_drop_le L.r3 6 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs08l, hd08, ha08.1, h07.2.2.1, Option.isSome_none, hs08]; exact ok08)
  rcases he : addKBC (y3_0 :: z4 :: L.r6Hi) (L.r3.drop 6) none none p17 with ⟨q08, k08, p18⟩
  rw [he, hs08l, hd08, Option.isSome_none, ha08.1, h07.2.2.1, hs08] at h08; dsimp (config := { etaStruct := .none }) only at h08 ⊢; clear he
  have hr08 := W4_Toom4_Square.release1_spec z4 p18
  obtain ⟨p19, he⟩ : ∃ z, release1 z4 p18 = z := ⟨_, rfl⟩; rw [he] at hr08 ⊢; clear he
  have hpl_p19 : p19.length = a08 + 1 := by omega
  -- 09 (NO alloc3!)
  have h09 := W4_Toom4_Square.addKBC_stat L.r0Hi (L.r3.drop 3) none none p19
    (hctx.of_count_le fun w => by
      have := hI6 w; have := h07.2.2.2 w; have := ha08.2 w; have := h08.2.2.2 w; have := hr08.2 w
      have := W4_Toom4_Sem.count_drop_le L.r3 3 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hr0_l, hl_r3_133, hpl_p19, Option.isSome_none, hs09]; exact ok09)
  rcases he : addKBC L.r0Hi (L.r3.drop 3) none none p19 with ⟨q09, k09, p22⟩
  rw [he, hr0_l, hl_r3_133, Option.isSome_none, hpl_p19, hs09] at h09; dsimp (config := { etaStruct := .none }) only at h09 ⊢; clear he
  have hq23 := W4_Toom4_Square.rshiftRelease_spec L.r3 2 p22 (by omega)
  rcases he : rshiftRelease L.r3 2 p22 with ⟨r3_1, p23⟩; rw [he] at hq23; dsimp (config := { etaStruct := .none }) only at hq23 ⊢; clear he
  have hl_r3_1 : r3_1.length = 134 := by omega
  have hpl_p23 : p23.length = a09 + 2 := by omega
  have hI9 : ∀ w, L.r0Hi.count w + r1_1.count w + r2_2.count w + r3_1.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w +
       (k04.map BankEntry.kc).count w + (k05.map BankEntry.kc).count w + (k06.map BankEntry.kc).count w +
       (k07.map BankEntry.kc).count w + (k08.map BankEntry.kc).count w + (k09.map BankEntry.kc).count w) + p23.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI6 w; have := h07.2.2.2 w; have := ha08.2 w; have := h08.2.2.2 w; have := hr08.2 w
    have := h09.2.2.2 w; have := hq23.2.2 w; simp only [List.count_cons, List.count_nil] at *; omega
  -- 10
  have hd10 : (L.r5.drop 2).length = 134 := by simp [hr5_l]
  have h10 := W4_Toom4_Square.subKBC_stat r3_1 (L.r5.drop 2) none none p23
    (hctx.of_count_le fun w => by
      have := hI9 w; have := W4_Toom4_Sem.count_drop_le L.r5 2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r3_1, hd10, hpl_p23, Option.isSome_none, hs10]; exact ok10)
  rcases he : subKBC r3_1 (L.r5.drop 2) none none p23 with ⟨q10, k10, p24⟩
  rw [he, hl_r3_1, hd10, Option.isSome_none, hpl_p23, hs10] at h10; dsimp (config := { etaStruct := .none }) only at h10 ⊢; clear he
  -- 11
  have hq25 := W4_Toom4_Square.lshiftAlloc_spec r3_1 1 p24 (by rw [h10.2.2.1]; exact of_decide_eq_true okc14)
  rcases he : lshiftAlloc r3_1 1 p24 with ⟨r3_2, p25⟩; rw [he] at hq25; dsimp (config := { etaStruct := .none }) only at hq25 ⊢; clear he
  have hl_r3_2 : r3_2.length = 135 := by omega
  have hpl_p25 : p25.length = a10 - 1 := by omega
  have h11 := W4_Toom4_Square.addKBC_stat r4_2s r3_2 none none p25
    (hctx.of_count_le fun w => by
      have := hI9 w; have := h10.2.2.2 w; have := hq25.2.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r4_2s, hl_r3_2, hpl_p25, Option.isSome_none, hs11]; exact ok11)
  rcases he : addKBC r4_2s r3_2 none none p25 with ⟨q11, k11, p26⟩
  rw [he, hl_r4_2s, hl_r3_2, Option.isSome_none, hpl_p25, hs11] at h11; dsimp (config := { etaStruct := .none }) only at h11 ⊢; clear he
  have hq27 := W4_Toom4_Square.rshiftRelease_spec r3_2 1 p26 (by omega)
  rcases he : rshiftRelease r3_2 1 p26 with ⟨r3_3, p27⟩; rw [he] at hq27; dsimp (config := { etaStruct := .none }) only at hq27 ⊢; clear he
  have hl_r3_3 : r3_3.length = 134 := by omega
  have hI11 : ∀ w, L.r0Hi.count w + r1_1.count w + r2_2.count w + r3_3.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w +
       (k04.map BankEntry.kc).count w + (k05.map BankEntry.kc).count w + (k06.map BankEntry.kc).count w +
       (k07.map BankEntry.kc).count w + (k08.map BankEntry.kc).count w + (k09.map BankEntry.kc).count w +
       (k10.map BankEntry.kc).count w + (k11.map BankEntry.kc).count w) + p27.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI9 w; have := h10.2.2.2 w; have := hq25.2.2 w; have := h11.2.2.2 w; have := hq27.2.2 w; omega
  set b132 := (r3_3.drop 132).headD 0
  set b133 := (r3_3.drop 133).headD 0
  set r3_132 := r3_3.take 132
  have hr3_3_sp := split_top2 r3_3 132 hl_r3_3
  have hr3_3_cnt : ∀ w, r3_132.count w + [b132].count w + [b133].count w = r3_3.count w := fun w => by
    conv_rhs => rw [hr3_3_sp]
    simp only [r3_132, b132, b133, List.count_append, List.count_cons, List.count_nil, Nat.add_zero]
    rw [show 132 + 1 = 133 by rfl]; omega
  have hq11s : ProgStat U [.CX b132 b133] ⟨0, 0, 1⟩ :=
    progStat_CX'
      (hctx.mem_of_count_le fun w => by have := hI11 w; have := hr3_3_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.mem_of_count_le fun w => by have := hI11 w; have := hr3_3_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.ne_of_count_le fun w => by have := hI11 w; have := hr3_3_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
  have hrp28 := W4_Toom4_Square.release1_spec b133 p27
  obtain ⟨p28, he⟩ : ∃ z, release1 b133 p27 = z := ⟨_, rfl⟩; rw [he] at hrp28 ⊢; clear he
  have hpl_p28 : p28.length = a11 + 1 + 1 := by omega
  have hl_r3_132 : r3_132.length = 132 := by simp [r3_132, hl_r3_3]
  -- 12
  have h12 := W4_Toom4_Square.exactDiv2kp1KBC_stat r3_132 1 p28
    (hctx.of_count_le fun w => by have := hI11 w; have := hr3_3_cnt w; have := hrp28.2 w; simp only [List.count_append]; omega)
    (le_refl 1) (by rw [hl_r3_132, hpl_p28, hs12]; exact ok12)
  rcases he : exactDiv2kp1KBC r3_132 1 p28 with ⟨q12a, k12, p29⟩
  rw [he, hl_r3_132, hpl_p28, hs12] at h12; dsimp (config := { etaStruct := .none }) only at h12 ⊢; clear he
  set b130 := (r3_132.drop 130).headD 0
  set b131 := (r3_132.drop 131).headD 0
  set r3_131 := r3_132.take 131
  have hr3_132_sp := split_top2 r3_132 130 hl_r3_132
  have hr3_132_cnt : ∀ w, (r3_132.take 130).count w + [b130].count w + [b131].count w = r3_132.count w := fun w => by
    conv_rhs => rw [hr3_132_sp]
    simp only [b130, b131, List.count_append, List.count_cons, List.count_nil, Nat.add_zero]
    rw [show 130 + 1 = 131 by rfl]; omega
  have hr3_131_cnt : ∀ w, r3_131.count w + [b131].count w = r3_132.count w := fun w => by
    have := split_top1 r3_132 131 hl_r3_132
    conv_rhs => rw [this]
    simp only [r3_131, b131, List.count_append, List.count_cons, List.count_nil]
  have hl_r3_131 : r3_131.length = 131 := by simp [r3_131, hl_r3_132]
  have hI12a : ∀ w, r3_132.count w + [b132].count w + p29.count w ≤ (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI11 w; have := hr3_3_cnt w; have := hrp28.2 w; have := h12.2.2.2 w; omega
  have hq12s : ProgStat U [.CX b131 b132, .CX b130 b131] ⟨0, 0, 2⟩ := by
    have hcx1 : ProgStat U [.CX b131 b132] ⟨0, 0, 1⟩ := progStat_CX'
      (hctx.mem_of_count_le fun w => by have := hI12a w; have := hr3_132_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.mem_of_count_le fun w => by have := hI12a w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.ne_of_count_le fun w => by have := hI12a w; have := hr3_132_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
    have hcx2 : ProgStat U [.CX b130 b131] ⟨0, 0, 1⟩ := progStat_CX'
      (hctx.mem_of_count_le fun w => by have := hI12a w; have := hr3_132_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.mem_of_count_le fun w => by have := hI12a w; have := hr3_132_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.ne_of_count_le fun w => by have := hI12a w; have := hr3_132_cnt w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
    exact hcx1.append hcx2
  have hrp30 := W4_Toom4_Square.release_spec [b132, b131] p29
  obtain ⟨p30, he⟩ : ∃ z, release [b132, b131] p29 = z := ⟨_, rfl⟩; rw [he] at hrp30 ⊢; clear he
  have hpl_p30 : p30.length = a12 + 2 := by rw [hrp30.1, h12.2.2.1]; simp; omega
  have hI12 : ∀ w, L.r0Hi.count w + r1_1.count w + r2_2.count w + r3_131.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w +
       (k04.map BankEntry.kc).count w + (k05.map BankEntry.kc).count w + (k06.map BankEntry.kc).count w +
       (k07.map BankEntry.kc).count w + (k08.map BankEntry.kc).count w + (k09.map BankEntry.kc).count w +
       (k10.map BankEntry.kc).count w + (k11.map BankEntry.kc).count w + (k12.map BankEntry.kc).count w) + p30.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI11 w; have := hr3_3_cnt w; have := hrp28.2 w; have := h12.2.2.2 w; have := hr3_131_cnt w; have := hrp30.2 w
    simp only [List.count_cons, List.count_nil] at *; omega
  -- 13
  have h13 := W4_Toom4_Square.addKBC_stat r3_131 r1_1 none none p30
    (hctx.of_count_le fun w => by have := hI12 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hl_r3_131, hl_r1_1, hpl_p30, Option.isSome_none, hs13]; exact ok13)
  rcases he : addKBC r3_131 r1_1 none none p30 with ⟨q13, k13, p31⟩
  rw [he, hl_r3_131, hl_r1_1, Option.isSome_none, hpl_p30, hs13] at h13; dsimp (config := { etaStruct := .none }) only at h13 ⊢; clear he
  have hq32 := W4_Toom4_Square.shrinkTop_spec r1_1 1 p31 (by omega)
  rcases he : shrinkTop r1_1 1 p31 with ⟨r1_2, p32⟩; rw [he] at hq32; dsimp (config := { etaStruct := .none }) only at hq32 ⊢; clear he
  have hl_r1_2 : r1_2.length = 130 := by omega
  have hpl_p32 : p32.length = a13 + 1 := by omega
  have hI13 : ∀ w, L.r0Hi.count w + r1_2.count w + r2_2.count w + r3_131.count w + r4_2s.count w + L.r5.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w +
       (k04.map BankEntry.kc).count w + (k05.map BankEntry.kc).count w + (k06.map BankEntry.kc).count w +
       (k07.map BankEntry.kc).count w + (k08.map BankEntry.kc).count w + (k09.map BankEntry.kc).count w +
       (k10.map BankEntry.kc).count w + (k11.map BankEntry.kc).count w + (k12.map BankEntry.kc).count w +
       (k13.map BankEntry.kc).count w) + p32.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have := hI12 w; have := h13.2.2.2 w; have := hq32.2.2 w; omega
  -- 14
  have ha14 := W4_Toom4_Square.alloc1_spec p32 (by rw [hpl_p32]; exact of_decide_eq_true okc18)
  rcases he : alloc1 p32 with ⟨z7, p33⟩; rw [he] at ha14; dsimp (config := { etaStruct := .none }) only at ha14 ⊢; clear he
  have hs14l : (y3_0 :: z7 :: L.r6Hi).length = 128 := by simp [hr6_l]
  have h14 := W4_Toom4_Square.subKBC_stat (y3_0 :: z7 :: L.r6Hi) L.r5 none none p33
    (hctx.of_count_le fun w => by
      have := hI13 w; have := ha14.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs14l, hr5_l, ha14.1, hpl_p32, Option.isSome_none, hs14]; exact ok14)
  rcases he : subKBC (y3_0 :: z7 :: L.r6Hi) L.r5 none none p33 with ⟨q14, k14, p34⟩
  rw [he, hs14l, hr5_l, Option.isSome_none, ha14.1, hpl_p32, hs14] at h14; dsimp (config := { etaStruct := .none }) only at h14 ⊢; clear he
  have hr14 := W4_Toom4_Square.release1_spec z7 p34
  obtain ⟨p35, he⟩ : ∃ z, release1 z7 p34 = z := ⟨_, rfl⟩; rw [he] at hr14 ⊢; clear he
  have hpl_p35 : p35.length = a14 + 1 := by omega
  -- 15
  have ha15 := W4_Toom4_Square.alloc3_spec p35 (by rw [hpl_p35]; exact of_decide_eq_true okc20)
  rcases he : alloc3 p35 with ⟨w1c, z8, z9, p36⟩; rw [he] at ha15; dsimp (config := { etaStruct := .none }) only at ha15 ⊢; clear he
  have hs15l : (w1c :: z8 :: z9 :: L.r0Hi).length = 128 := by simp [hr0_l]
  have hd15 : (L.r5.drop 6).length = 130 := by simp [hr5_l]
  have h15 := W4_Toom4_Square.subKBC_stat (w1c :: z8 :: z9 :: L.r0Hi) (L.r5.drop 6) none none p36
    (hctx.of_count_le fun w => by
      have := hI13 w; have := ha14.2 w; have := h14.2.2.2 w; have := hr14.2 w; have := ha15.2 w
      have := W4_Toom4_Sem.count_drop_le L.r5 6 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs15l, hd15, ha15.1, hpl_p35, Option.isSome_none, hs15]; exact ok15)
  rcases he : subKBC (w1c :: z8 :: z9 :: L.r0Hi) (L.r5.drop 6) none none p36 with ⟨q15b, k15, p37⟩
  rw [he, hs15l, hd15, Option.isSome_none, ha15.1, hpl_p35, hs15] at h15; dsimp (config := { etaStruct := .none }) only at h15 ⊢; clear he
  have hX15 := progStat_X' (a := w1c) (hctx.mem_of_count_le fun w => by
    have := hI13 w; have := ha14.2 w; have := h14.2.2.2 w; have := hr14.2 w; have := ha15.2 w
    have hle : [w1c].count w ≤ [w1c, z8, z9].count w := (List.singleton_sublist.mpr (by simp)).count_le w
    simp only [List.count_append] at *; omega)
  have hP15 := (hX15.append h15.1).append hX15
  have hr15 := W4_Toom4_Square.release_spec [w1c, z8, z9] p37
  obtain ⟨p38, he⟩ : ∃ z, release [w1c, z8, z9] p37 = z := ⟨_, rfl⟩; rw [he] at hr15 ⊢; clear he
  have hpl_p38 : p38.length = 3 + a15 := by rw [hr15.1, h15.2.2.1]; rfl
  have hq39 := W4_Toom4_Square.rshiftRelease_spec L.r5 2 p38 (by omega)
  rcases he : rshiftRelease L.r5 2 p38 with ⟨r5_1, p39⟩; rw [he] at hq39; dsimp (config := { etaStruct := .none }) only at hq39 ⊢; clear he
  have hq40 := W4_Toom4_Square.shrinkTop_spec r5_1 1 p39 (by omega)
  rcases he : shrinkTop r5_1 1 p39 with ⟨r5_2, p40⟩; rw [he] at hq40; dsimp (config := { etaStruct := .none }) only at hq40 ⊢; clear he
  have hl_r5_2 : r5_2.length = 133 := by omega
  have hpl_p40 : p40.length = 3 + a15 + 2 + 1 := by omega
  -- 16
  have h16 := W4_Toom4_Square.exactDiv2kp1KBC_stat r5_2 3 p40
    (hctx.of_count_le fun w => by
      have := hI13 w; have := ha14.2 w; have := h14.2.2.2 w; have := hr14.2 w
      have := ha15.2 w; have := h15.2.2.2 w; have := hr15.2 w; have := hq39.2.2 w; have := hq40.2.2 w
      simp only [List.count_cons, List.count_nil, List.count_append] at *; omega)
    (by omega) (by rw [hl_r5_2, hpl_p40, hs16]; exact ok16)
  rcases he : exactDiv2kp1KBC r5_2 3 p40 with ⟨q16, k16, p41⟩
  rw [he, hl_r5_2, hpl_p40, hs16] at h16; dsimp (config := { etaStruct := .none }) only at h16 ⊢; clear he
  have hq42 := W4_Toom4_Square.shrinkTop_spec r5_2 4 p41 (by omega)
  rcases he : shrinkTop r5_2 4 p41 with ⟨r5_3, p42⟩; rw [he] at hq42; dsimp (config := { etaStruct := .none }) only at hq42 ⊢; clear he
  have hl_r5_3 : r5_3.length = 129 := by omega
  have hpl_p42 : p42.length = a16 + 4 := by omega
  have hI16 : ∀ w, L.r0Hi.count w + r1_2.count w + r2_2.count w + r3_131.count w + r4_2s.count w + r5_3.count w + L.r6Hi.count w +
      ((k01.map BankEntry.kc).count w + (k02.map BankEntry.kc).count w + (k03.map BankEntry.kc).count w +
       (k04.map BankEntry.kc).count w + (k05.map BankEntry.kc).count w + (k06.map BankEntry.kc).count w +
       (k07.map BankEntry.kc).count w + (k08.map BankEntry.kc).count w + (k09.map BankEntry.kc).count w +
       (k10.map BankEntry.kc).count w + (k11.map BankEntry.kc).count w + (k12.map BankEntry.kc).count w +
       (k13.map BankEntry.kc).count w + (k14.map BankEntry.kc).count w + (k15.map BankEntry.kc).count w +
       (k16.map BankEntry.kc).count w) + p42.count w =
      (W4_Toom4_Square.leafRegsWires L).count w + pool.count w := fun w => by
    have c1 := hI13 w; have c2 := ha14.2 w; have c3 := h14.2.2.2 w; have c4 := hr14.2 w; have c5 := ha15.2 w
    have c6 := h15.2.2.2 w; have c7 := hr15.2 w; have c8 := hq39.2.2 w; have c9 := hq40.2.2 w; have c10 := h16.2.2.2 w; have c11 := hq42.2.2 w
    simp only [List.count_cons, List.count_nil, List.count_append] at c2 c4 c5 c7; linarith only [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]
  -- 17
  have hd17 : (r2_2.drop 1).length = 130 := by simp [hl_r2_2]
  have h17 := W4_Toom4_Square.subKBC_stat r5_3 (r2_2.drop 1) none none p42
    (hctx.of_count_le fun w => by
      have := hI16 w; have := W4_Toom4_Sem.count_drop_le r2_2 1 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r5_3, hd17, hpl_p42, Option.isSome_none, hs17]; exact ok17)
  rcases he : subKBC r5_3 (r2_2.drop 1) none none p42 with ⟨q17, k17, p43⟩
  rw [he, hl_r5_3, hd17, Option.isSome_none, hpl_p42, hs17] at h17; dsimp (config := { etaStruct := .none }) only at h17 ⊢; clear he
  have hq44 := W4_Toom4_Square.shrinkTop_spec r2_2 1 p43 (by omega)
  rcases he : shrinkTop r2_2 1 p43 with ⟨r2_3, p44⟩; rw [he] at hq44; dsimp (config := { etaStruct := .none }) only at hq44 ⊢; clear he
  have hl_r2_3 : r2_3.length = 130 := by omega
  have hpl_p44 : p44.length = a17 + 1 := by omega
  -- 18
  have hd18 : (r4_2s.drop 2).length = 132 := by simp [hl_r4_2s]
  have h18 := W4_Toom4_Square.subKBC_stat r2_3 (r4_2s.drop 2) none none p44
    (hctx.of_count_le fun w => by
      have := hI16 w; have := h17.2.2.2 w; have := hq44.2.2 w; have := W4_Toom4_Sem.count_drop_le r4_2s 2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r2_3, hd18, hpl_p44, Option.isSome_none, hs18]; exact ok18)
  rcases he : subKBC r2_3 (r4_2s.drop 2) none none p44 with ⟨q18, k18, p45⟩
  rw [he, hl_r2_3, hd18, Option.isSome_none, hpl_p44, hs18] at h18; dsimp (config := { etaStruct := .none }) only at h18 ⊢; clear he
  -- 19
  have hq46 := W4_Toom4_Square.lshiftAlloc_spec r5_3 1 p45 (by rw [h18.2.2.1]; exact of_decide_eq_true okc25)
  rcases he : lshiftAlloc r5_3 1 p45 with ⟨r5_4, p46⟩; rw [he] at hq46; dsimp (config := { etaStruct := .none }) only at hq46 ⊢; clear he
  have hq47 := W4_Toom4_Square.grow_spec r5_4 4 p46 (by rw [hq46.2.1, h18.2.2.1]; exact of_decide_eq_true okc26)
  rcases he : grow r5_4 4 p46 with ⟨r5_5, p47⟩; rw [he] at hq47; dsimp (config := { etaStruct := .none }) only at hq47 ⊢; clear he
  have hl_r5_5 : r5_5.length = 134 := by omega
  have hpl_p47 : p47.length = a18 - 1 - 4 := by omega
  have h19 := W4_Toom4_Square.rsubKBC_stat r4_2s r5_5 p47
    (hctx.of_count_le fun w => by
      have := hI16 w; have := h17.2.2.2 w; have := hq44.2.2 w; have := h18.2.2.2 w; have := hq46.2.2 w; have := hq47.2.2 w
      simp only [List.count_append] at *; omega)
    (by rw [hl_r4_2s, hl_r5_5, hpl_p47, hs19]; exact ok19)
  rcases he : rsubKBC r4_2s r5_5 p47 with ⟨q19, k19, p48⟩
  rw [he, hl_r4_2s, hl_r5_5, hpl_p47, hs19] at h19; dsimp (config := { etaStruct := .none }) only at h19 ⊢; clear he
  have hq49 := W4_Toom4_Square.rshiftRelease_spec r5_5 1 p48 (by omega)
  rcases he : rshiftRelease r5_5 1 p48 with ⟨r5_6, p49⟩; rw [he] at hq49; dsimp (config := { etaStruct := .none }) only at hq49 ⊢; clear he
  have hq50 := W4_Toom4_Square.shrinkTop_spec r5_6 1 p49 (by omega)
  rcases he : shrinkTop r5_6 1 p49 with ⟨r5_7, p50⟩; rw [he] at hq50; dsimp (config := { etaStruct := .none }) only at hq50 ⊢; clear he
  have hl_r5_7 : r5_7.length = 132 := by omega
  have hpl_p50 : p50.length = a19 + 1 + 1 := by omega
  -- 20
  have h20 := W4_Toom4_Square.exactDiv2km1KBC_stat r5_7 4 p50
    (hctx.of_count_le fun w => by
      have := hI16 w; have := h17.2.2.2 w; have := hq44.2.2 w; have := h18.2.2.2 w
      have := hq46.2.2 w; have := hq47.2.2 w; have := h19.2.2.2 w; have := hq49.2.2 w; have := hq50.2.2 w
      simp only [List.count_append] at *; omega)
    (by omega) (by rw [hl_r5_7, hpl_p50, hs20]; exact ok20)
  rcases he : exactDiv2km1KBC r5_7 4 p50 with ⟨q20, k20, p51⟩
  rw [he, hl_r5_7, hpl_p50, hs20] at h20; dsimp (config := { etaStruct := .none }) only at h20 ⊢; clear he
  have hq52 := W4_Toom4_Square.shrinkTop_spec r5_7 4 p51 (by omega)
  rcases he : shrinkTop r5_7 4 p51 with ⟨r5_8, p52⟩; rw [he] at hq52; dsimp (config := { etaStruct := .none }) only at hq52 ⊢; clear he
  have hl_r5_8 : r5_8.length = 128 := by omega
  have hpl_p52 : p52.length = a20 + 4 := by omega
  -- 21
  have hd21 : (r4_2s.drop 5).length = 129 := by simp [hl_r4_2s]
  have h21 := W4_Toom4_Square.subKBC_stat r5_8 (r4_2s.drop 5) none none p52
    (hctx.of_count_le fun w => by
      have := hI16 w; have := h17.2.2.2 w; have := hq44.2.2 w; have := h18.2.2.2 w; have := hq46.2.2 w
      have := hq47.2.2 w; have := h19.2.2.2 w; have := hq49.2.2 w; have := hq50.2.2 w
      have := h20.2.2.2 w; have := hq52.2.2 w; have := W4_Toom4_Sem.count_drop_le r4_2s 5 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil] at *; omega)
    (by rw [hl_r5_8, hd21, hpl_p52, Option.isSome_none, hs21]; exact ok21)
  rcases he : subKBC r5_8 (r4_2s.drop 5) none none p52 with ⟨q21, k21, p53⟩
  rw [he, hl_r5_8, hd21, Option.isSome_none, hpl_p52, hs21] at h21; dsimp (config := { etaStruct := .none }) only at h21 ⊢; clear he
  have hq54 := W4_Toom4_Square.shrinkTop_spec r4_2s 5 p53 (by omega)
  rcases he : shrinkTop r4_2s 5 p53 with ⟨r4_3, p54⟩; rw [he] at hq54; dsimp (config := { etaStruct := .none }) only at hq54 ⊢; clear he
  have hq55 := W4_Toom4_Square.rshiftRelease_spec r4_3 1 p54 (by omega)
  rcases he : rshiftRelease r4_3 1 p54 with ⟨r4_4, p55⟩; rw [he] at hq55; dsimp (config := { etaStruct := .none }) only at hq55 ⊢; clear he
  dsimp only [InterpFwdPostR34_Static, InterpRegsLenR34]
  refine ⟨(((((((((((((((((((((h01.1.append h02.1).append hP03).append h04.1).append h05.1).append h06.1).append
    h07.1).append h08.1).append h09.1).append h10.1).append h11.1).append hq11s).append h12.1).append hq12s).append
    h13.1).append h14.1).append hP15).append h16.1).append h17.1).append h18.1).append h19.1).append h20.1).append h21.1,
    ⟨hr0_l, by omega, hl_r1_2, hl_r2_3, hl_r3_131, hl_r5_8, hr6_l⟩,
    ?_, by omega, fun w => ?_⟩
  · simp only [interpKeptShapeR34, W4_Toom4_L2.bkShL2, h01.2.1, h02.2.1, h03.2.1, h04.2.1, h05.2.1, h06.2.1,
      h07.2.1, h08.2.1, h09.2.1, h10.2.1, h11.2.1, h12.2.1, h13.2.1, h14.2.1, h15.2.1, h16.2.1,
      h17.2.1, h18.2.1, h19.2.1, h20.2.1, h21.2.1]
  · have c1 := hI16 w; have c2 := h17.2.2.2 w; have c3 := hq44.2.2 w; have c4 := h18.2.2.2 w; have c5 := hq46.2.2 w
    have c6 := hq47.2.2 w; have c7 := h19.2.2.2 w; have c8 := hq49.2.2 w; have c9 := hq50.2.2 w; have c10 := h20.2.2.2 w
    have c11 := hq52.2.2 w; have c12 := h21.2.2.2 w; have c13 := hq54.2.2 w; have c14 := hq55.2.2 w
    simp only [W4_Toom4_Square.interpRegsWires, interpKeptWiresR34, keptWires, List.count_append]
    linarith only [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14]

private def InterpRevPostR34_Static (U : List Wire) (I : InterpRegs) (K : InterpKeptR34) (pool : Pool)
    (res : Program × LeafRegs × Pool) (cnt : Bool × Counts × Nat) : Prop :=
  ProgStat U res.1 cnt.2.1 ∧
  W4_Toom4_Square.LeafRegsLen res.2.1 ∧
  res.2.2.length = cnt.2.2 ∧
  ∀ w, (W4_Toom4_Square.leafRegsWires res.2.1).count w + res.2.2.count w =
    (W4_Toom4_Square.interpRegsWires I).count w + (interpKeptWiresR34 K).count w + pool.count w

set_option maxHeartbeats 2000000 in
theorem toom4InterpRevR34_stat {U : List Wire} (y3_0 : Wire) (I : InterpRegs) (K : InterpKeptR34) (pool : Pool)
    (hctx : CtxOK U ([y3_0] ++ W4_Toom4_Square.interpRegsWires I ++ interpKeptWiresR34 K ++ pool))
    (hI : InterpRegsLenR34 I)
    (hok : (toom4InterpRevR34Cnt (interpKeptShapeR34 K) pool.length).1 = true) :
    let res := toom4InterpRevR34 y3_0 I K pool
    let cnt := toom4InterpRevR34Cnt (interpKeptShapeR34 K) pool.length
    ProgStat U res.1 cnt.2.1 ∧
    W4_Toom4_Square.LeafRegsLen res.2.1 ∧
    res.2.2.length = cnt.2.2 ∧
    ∀ w, (W4_Toom4_Square.leafRegsWires res.2.1).count w + res.2.2.count w =
      (W4_Toom4_Square.interpRegsWires I).count w + (interpKeptWiresR34 K).count w + pool.count w := by
  change InterpRevPostR34_Static U I K pool (toom4InterpRevR34 y3_0 I K pool) (toom4InterpRevR34Cnt (interpKeptShapeR34 K) pool.length)
  unfold toom4InterpRevR34Cnt interpKeptShapeR34 W4_Toom4_L2.bkShL2 at hok ⊢
  dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs21⟩ : ∃ z, subKBCRevCnt 128 129 (K.k21.map (fun e => (e.pos, e.bsz))) false false (pool.length - 1 - 5) = z := ⟨_, rfl⟩; rw [hs21] at hok ⊢; rcases _r with ⟨ok21, c21, a21⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs20⟩ : ∃ z, exactMul2km1KBCCnt 132 4 (K.k20.map (fun e => (e.pos, e.bsz))) (a21 - 4) = z := ⟨_, rfl⟩; rw [hs20] at hok ⊢; rcases _r with ⟨ok20, c20, a20⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs19⟩ : ∃ z, rsubKBCRevCnt 134 134 (K.k19.map (fun e => (e.pos, e.bsz))) (a20 - 1 - 1) = z := ⟨_, rfl⟩; rw [hs19] at hok ⊢; rcases _r with ⟨ok19, c19, a19⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs18⟩ : ∃ z, subKBCRevCnt 130 132 (K.k18.map (fun e => (e.pos, e.bsz))) false false (a19 + 4 + 1) = z := ⟨_, rfl⟩; rw [hs18] at hok ⊢; rcases _r with ⟨ok18, c18, a18⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs17⟩ : ∃ z, subKBCRevCnt 129 130 (K.k17.map (fun e => (e.pos, e.bsz))) false false (a18 - 1) = z := ⟨_, rfl⟩; rw [hs17] at hok ⊢; rcases _r with ⟨ok17, c17, a17⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs16⟩ : ∃ z, exactMul2kp1KBCCnt 133 3 (K.k16.map (fun e => (e.pos, e.bsz))) (a17 - 4) = z := ⟨_, rfl⟩; rw [hs16] at hok ⊢; rcases _r with ⟨ok16, c16, a16⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs15⟩ : ∃ z, subKBCRevCnt 128 130 (K.k15.map (fun e => (e.pos, e.bsz))) false false (a16 - 1 - 2 - 3) = z := ⟨_, rfl⟩; rw [hs15] at hok ⊢; rcases _r with ⟨ok15, c15, a15⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs14⟩ : ∃ z, subKBCRevCnt 128 136 (K.k14.map (fun e => (e.pos, e.bsz))) false false (3 + a15 - 1) = z := ⟨_, rfl⟩; rw [hs14] at hok ⊢; rcases _r with ⟨ok14, c14, a14⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs13⟩ : ∃ z, addKBCRevCnt 131 131 (K.k13.map (fun e => (e.pos, e.bsz))) false false (a14 + 1 - 1) = z := ⟨_, rfl⟩; rw [hs13] at hok ⊢; rcases _r with ⟨ok13, c13, a13⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs12⟩ : ∃ z, exactMul2kp1KBCCnt 132 1 (K.k12.map (fun e => (e.pos, e.bsz))) (a13 - 2) = z := ⟨_, rfl⟩; rw [hs12] at hok ⊢; rcases _r with ⟨ok12, c12, a12⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs11⟩ : ∃ z, addKBCRevCnt 134 135 (K.k11.map (fun e => (e.pos, e.bsz))) false false (a12 - 1 - 1) = z := ⟨_, rfl⟩; rw [hs11] at hok ⊢; rcases _r with ⟨ok11, c11, a11⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs10⟩ : ∃ z, subKBCRevCnt 134 134 (K.k10.map (fun e => (e.pos, e.bsz))) false false (a11 + 1) = z := ⟨_, rfl⟩; rw [hs10] at hok ⊢; rcases _r with ⟨ok10, c10, a10⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs09⟩ : ∃ z, addKBCRevCnt 125 133 (K.k09.map (fun e => (e.pos, e.bsz))) false false (a10 - 2) = z := ⟨_, rfl⟩; rw [hs09] at hok ⊢; rcases _r with ⟨ok09, c09, a09⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs08⟩ : ∃ z, addKBCRevCnt 128 130 (K.k08.map (fun e => (e.pos, e.bsz))) false false (a09 - 1) = z := ⟨_, rfl⟩; rw [hs08] at hok ⊢; rcases _r with ⟨ok08, c08, a08⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs07⟩ : ∃ z, addKBCRevCnt 131 134 (K.k07.map (fun e => (e.pos, e.bsz))) false false (a08 + 1) = z := ⟨_, rfl⟩; rw [hs07] at hok ⊢; rcases _r with ⟨ok07, c07, a07⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs06⟩ : ∃ z, subKBCRevCnt 131 132 (K.k06.map (fun e => (e.pos, e.bsz))) false false (a07 - 1) = z := ⟨_, rfl⟩; rw [hs06] at hok ⊢; rcases _r with ⟨ok06, c06, a06⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs05⟩ : ∃ z, subKBCRevCnt 132 132 (K.k05.map (fun e => (e.pos, e.bsz))) false false a06 = z := ⟨_, rfl⟩; rw [hs05] at hok ⊢; rcases _r with ⟨ok05, c05, a05⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs04⟩ : ∃ z, subKBCRevCnt 128 132 (K.k04.map (fun e => (e.pos, e.bsz))) false false (a05 - 1) = z := ⟨_, rfl⟩; rw [hs04] at hok ⊢; rcases _r with ⟨ok04, c04, a04⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs03⟩ : ∃ z, subKBCRevCnt 128 132 (K.k03.map (fun e => (e.pos, e.bsz))) false false (a04 + 1 - 3) = z := ⟨_, rfl⟩; rw [hs03] at hok ⊢; rcases _r with ⟨ok03, c03, a03⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs02⟩ : ∃ z, subKBCRevCnt 133 133 (K.k02.map (fun e => (e.pos, e.bsz))) false false (3 + a03) = z := ⟨_, rfl⟩; rw [hs02] at hok ⊢; rcases _r with ⟨ok02, c02, a02⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hs01⟩ : ∃ z, rsubKBCRevCnt 132 132 (K.k01.map (fun e => (e.pos, e.bsz))) (a02 - 1 - 1) = z := ⟨_, rfl⟩; rw [hs01] at hok ⊢; rcases _r with ⟨ok01, c01, a01⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨okc0, okc1⟩, ok21⟩, okc3⟩, ok20⟩, okc5⟩, okc6⟩, ok19⟩, ok18⟩, okc9⟩, ok17⟩, okc11⟩, ok16⟩, okc13⟩, okc14⟩, okc15⟩, ok15⟩, okc17⟩, ok14⟩, okc19⟩, ok13⟩, okc21⟩, ok12⟩, okc23⟩, okc24⟩, ok11⟩, ok10⟩, okc27⟩, ok09⟩, okc29⟩, ok08⟩, ok07⟩, okc32⟩, ok06⟩, ok05⟩, okc35⟩, ok04⟩, okc37⟩, ok03⟩, ok02⟩, okc40⟩, okc41⟩, ok01⟩ := hok
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  unfold toom4InterpRevR34 exactMul3KBC exactMul9KBC exactMul15KBC
  dsimp (config := { etaStruct := .none }) only
  obtain ⟨totW, htotW⟩ : ∃ f : Wire → Nat, ∀ w, f w = (W4_Toom4_Square.interpRegsWires I).count w + (interpKeptWiresR34 K).count w + pool.count w := ⟨_, fun _ => rfl⟩
  have hI0 : ∀ w, I.r0Hi.count w + I.c1Hi.count w + I.c2.count w + I.c3.count w + I.c4.count w + I.c5Hi.count w + I.r6Hi.count w +
      (K.k01.map BankEntry.kc).count w + (K.k02.map BankEntry.kc).count w + (K.k03.map BankEntry.kc).count w +
      (K.k04.map BankEntry.kc).count w + (K.k05.map BankEntry.kc).count w + (K.k06.map BankEntry.kc).count w +
      (K.k07.map BankEntry.kc).count w + (K.k08.map BankEntry.kc).count w + (K.k09.map BankEntry.kc).count w +
      (K.k10.map BankEntry.kc).count w + (K.k11.map BankEntry.kc).count w + (K.k12.map BankEntry.kc).count w +
      (K.k13.map BankEntry.kc).count w + (K.k14.map BankEntry.kc).count w + (K.k15.map BankEntry.kc).count w +
      (K.k16.map BankEntry.kc).count w + (K.k17.map BankEntry.kc).count w + (K.k18.map BankEntry.kc).count w +
      (K.k19.map BankEntry.kc).count w + (K.k20.map BankEntry.kc).count w + (K.k21.map BankEntry.kc).count w +
      pool.count w = totW w := fun w => by
    rw [htotW]; simp only [W4_Toom4_Square.interpRegsWires, interpKeptWiresR34, keptWires, List.count_append]; omega
  -- 21..14
  have hq1 := W4_Toom4_Square.lshiftAlloc_spec I.c1Hi 1 pool (of_decide_eq_true okc0)
  rcases he : lshiftAlloc I.c1Hi 1 pool with ⟨r4_1, p1⟩; rw [he] at hq1; dsimp (config := { etaStruct := .none }) only at hq1 ⊢; clear he
  have hq2 := W4_Toom4_Square.grow_spec r4_1 5 p1 (by rw [hq1.2.1]; exact of_decide_eq_true okc1)
  rcases he : grow r4_1 5 p1 with ⟨r4_2, p2⟩; rw [he] at hq2; dsimp (config := { etaStruct := .none }) only at hq2 ⊢; clear he
  have hl_r4_2 : r4_2.length = 134 := by omega
  have hpl_p2 : p2.length = pool.length - 1 - 5 := by omega
  have hd21 : (r4_2.drop 5).length = 129 := by simp [hl_r4_2]
  have h21 := W4_Toom4_Square.subKBCRev_stat I.c5Hi (r4_2.drop 5) K.k21 none none p2
    (hctx.of_count_le fun w => by have := htotW w; have := hI0 w; simp only [List.count_append]; have := hq1.2.2 w; have := hq2.2.2 w; have := W4_Toom4_Sem.count_drop_le r4_2 5 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hc5_l, hd21, hpl_p2, Option.isSome_none, hs21]; exact ok21)
  rcases he : subKBCRev I.c5Hi (r4_2.drop 5) K.k21 none none p2 with ⟨q21, p3⟩; rw [he, hc5_l, hd21, Option.isSome_none, hpl_p2, hs21] at h21; dsimp (config := { etaStruct := .none }) only at h21 ⊢; clear he
  have hq4 := W4_Toom4_Square.grow_spec I.c5Hi 4 p3 (by rw [h21.2.1]; exact of_decide_eq_true okc3)
  rcases he : grow I.c5Hi 4 p3 with ⟨r5_1, p4⟩; rw [he] at hq4; dsimp (config := { etaStruct := .none }) only at hq4 ⊢; clear he
  have hl_r5_1 : r5_1.length = 132 := by omega
  have hpl_p4 : p4.length = a21 - 4 := by omega
  have h20 := W4_Toom4_Square.exactMul2km1KBC_stat r5_1 4 K.k20 p4
    (hctx.of_count_le fun w => by have := htotW w; have := hI0 w; have := hq1.2.2 w; have := hq2.2.2 w; have := h21.2.2 w; have := hq4.2.2 w; simp only [List.count_append]; omega)
    (by omega) (by rw [hl_r5_1, hpl_p4, hs20]; exact ok20)
  rcases he : exactMul2km1KBC r5_1 4 K.k20 p4 with ⟨q20, p5⟩; rw [he, hl_r5_1, hpl_p4, hs20] at h20; dsimp (config := { etaStruct := .none }) only at h20 ⊢; clear he
  have hq6 := W4_Toom4_Square.grow_spec r5_1 1 p5 (by rw [h20.2.1]; exact of_decide_eq_true okc5)
  rcases he : grow r5_1 1 p5 with ⟨r5_2, p6⟩; rw [he] at hq6; dsimp (config := { etaStruct := .none }) only at hq6 ⊢; clear he
  have hq7 := W4_Toom4_Square.lshiftAlloc_spec r5_2 1 p6 (by rw [hq6.2.1, h20.2.1]; exact of_decide_eq_true okc6)
  rcases he : lshiftAlloc r5_2 1 p6 with ⟨r5_3, p7⟩; rw [he] at hq7; dsimp (config := { etaStruct := .none }) only at hq7 ⊢; clear he
  have hl_r5_3 : r5_3.length = 134 := by omega
  have hpl_p7 : p7.length = a20 - 1 - 1 := by omega
  have h19 := W4_Toom4_Square.rsubKBCRev_stat r4_2 r5_3 K.k19 p7
    (hctx.of_count_le fun w => by have := htotW w; have := hI0 w; have := hq1.2.2 w; have := hq2.2.2 w; have := h21.2.2 w; have := hq4.2.2 w; have := h20.2.2 w; have := hq6.2.2 w; have := hq7.2.2 w; simp only [List.count_append]; omega)
    (by rw [hl_r4_2, hl_r5_3, hpl_p7, hs19]; exact ok19)
  rcases he : rsubKBCRev r4_2 r5_3 K.k19 p7 with ⟨q19, p8⟩; rw [he, hl_r4_2, hl_r5_3, hpl_p7, hs19] at h19; dsimp (config := { etaStruct := .none }) only at h19 ⊢; clear he
  have hq9 := W4_Toom4_Square.shrinkTop_spec r5_3 4 p8 (by omega)
  rcases he : shrinkTop r5_3 4 p8 with ⟨r5_4, p9⟩; rw [he] at hq9; dsimp (config := { etaStruct := .none }) only at hq9 ⊢; clear he
  have hq10 := W4_Toom4_Square.rshiftRelease_spec r5_4 1 p9 (by omega)
  rcases he : rshiftRelease r5_4 1 p9 with ⟨r5_5, p10⟩; rw [he] at hq10; dsimp (config := { etaStruct := .none }) only at hq10 ⊢; clear he
  have hl_r5_5 : r5_5.length = 129 := by omega
  have hpl_p10 : p10.length = a19 + 4 + 1 := by omega
  have hd18 : (r4_2.drop 2).length = 132 := by simp [hl_r4_2]
  have h18 := W4_Toom4_Square.subKBCRev_stat I.c3 (r4_2.drop 2) K.k18 none none p10
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI0 w; simp only [List.count_append]; have := hq1.2.2 w; have := hq2.2.2 w; have := h21.2.2 w; have := hq4.2.2 w; have := h20.2.2 w
      have := hq6.2.2 w; have := hq7.2.2 w; have := h19.2.2 w; have := hq9.2.2 w; have := hq10.2.2 w
      have := W4_Toom4_Sem.count_drop_le r4_2 2 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hc3_l, hd18, hpl_p10, Option.isSome_none, hs18]; exact ok18)
  rcases he : subKBCRev I.c3 (r4_2.drop 2) K.k18 none none p10 with ⟨q18, p11⟩; rw [he, hc3_l, hd18, Option.isSome_none, hpl_p10, hs18] at h18; dsimp (config := { etaStruct := .none }) only at h18 ⊢; clear he
  have hq12 := W4_Toom4_Square.grow_spec I.c3 1 p11 (by rw [h18.2.1]; exact of_decide_eq_true okc9)
  rcases he : grow I.c3 1 p11 with ⟨r2_1, p12⟩; rw [he] at hq12; dsimp (config := { etaStruct := .none }) only at hq12 ⊢; clear he
  have hl_r2_1 : r2_1.length = 131 := by omega
  have hpl_p12 : p12.length = a18 - 1 := by omega
  have hd17 : (r2_1.drop 1).length = 130 := by simp [hl_r2_1]
  have h17 := W4_Toom4_Square.subKBCRev_stat r5_5 (r2_1.drop 1) K.k17 none none p12
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI0 w; simp only [List.count_append]; have := hq1.2.2 w; have := hq2.2.2 w; have := h21.2.2 w; have := hq4.2.2 w; have := h20.2.2 w
      have := hq6.2.2 w; have := hq7.2.2 w; have := h19.2.2 w; have := hq9.2.2 w; have := hq10.2.2 w
      have := h18.2.2 w; have := hq12.2.2 w; have := W4_Toom4_Sem.count_drop_le r2_1 1 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hl_r5_5, hd17, hpl_p12, Option.isSome_none, hs17]; exact ok17)
  rcases he : subKBCRev r5_5 (r2_1.drop 1) K.k17 none none p12 with ⟨q17, p13⟩; rw [he, hl_r5_5, hd17, Option.isSome_none, hpl_p12, hs17] at h17; dsimp (config := { etaStruct := .none }) only at h17 ⊢; clear he
  have hI17 : ∀ w, I.r0Hi.count w + r4_2.count w + I.c2.count w + r2_1.count w + I.c4.count w + r5_5.count w + I.r6Hi.count w +
      (K.k01.map BankEntry.kc).count w + (K.k02.map BankEntry.kc).count w + (K.k03.map BankEntry.kc).count w +
      (K.k04.map BankEntry.kc).count w + (K.k05.map BankEntry.kc).count w + (K.k06.map BankEntry.kc).count w +
      (K.k07.map BankEntry.kc).count w + (K.k08.map BankEntry.kc).count w + (K.k09.map BankEntry.kc).count w +
      (K.k10.map BankEntry.kc).count w + (K.k11.map BankEntry.kc).count w + (K.k12.map BankEntry.kc).count w +
      (K.k13.map BankEntry.kc).count w + (K.k14.map BankEntry.kc).count w + (K.k15.map BankEntry.kc).count w +
      (K.k16.map BankEntry.kc).count w + p13.count w = totW w := fun w => by
    have hA : I.c5Hi.count w + r4_2.count w + p2.count w = I.c1Hi.count w + I.c5Hi.count w + pool.count w := by
      have := hq1.2.2 w; have := hq2.2.2 w; omega
    have hB : r5_1.count w + p4.count w = I.c5Hi.count w + (K.k21.map BankEntry.kc).count w + p2.count w := by
      have := h21.2.2 w; have := hq4.2.2 w; omega
    have hC : r5_3.count w + p7.count w = r5_1.count w + (K.k20.map BankEntry.kc).count w + p4.count w := by
      have := h20.2.2 w; have := hq6.2.2 w; have := hq7.2.2 w; omega
    have hD : r5_5.count w + p10.count w = r5_3.count w + (K.k19.map BankEntry.kc).count w + p7.count w := by
      have := h19.2.2 w; have := hq9.2.2 w; have := hq10.2.2 w; omega
    have hE : r2_1.count w + p13.count w =
        I.c3.count w + (K.k18.map BankEntry.kc).count w + (K.k17.map BankEntry.kc).count w + p10.count w := by
      have := h18.2.2 w; have := hq12.2.2 w; have := h17.2.2 w; omega
    linarith only [hA, hB, hC, hD, hE, hI0 w]
  have hq14 := W4_Toom4_Square.grow_spec r5_5 4 p13 (by rw [h17.2.1]; exact of_decide_eq_true okc11)
  rcases he : grow r5_5 4 p13 with ⟨r5_6, p14⟩; rw [he] at hq14; dsimp (config := { etaStruct := .none }) only at hq14 ⊢; clear he
  have hl_r5_6 : r5_6.length = 133 := by omega
  have hpl_p14 : p14.length = a17 - 4 := by omega
  have h16 := W4_Toom4_Square.exactMul2kp1KBC_stat r5_6 3 K.k16 p14
    (hctx.of_count_le fun w => by have := htotW w; have := hI17 w; have := hq14.2.2 w; simp only [List.count_append]; omega)
    (by omega) (by rw [hl_r5_6, hpl_p14, hs16]; exact ok16)
  rcases he : exactMul2kp1KBC r5_6 3 K.k16 p14 with ⟨q16, p15⟩; rw [he, hl_r5_6, hpl_p14, hs16] at h16; dsimp (config := { etaStruct := .none }) only at h16 ⊢; clear he
  have hq16 := W4_Toom4_Square.grow_spec r5_6 1 p15 (by rw [h16.2.1]; exact of_decide_eq_true okc13)
  rcases he : grow r5_6 1 p15 with ⟨r5_7, p16⟩; rw [he] at hq16; dsimp (config := { etaStruct := .none }) only at hq16 ⊢; clear he
  have hq17 := W4_Toom4_Square.lshiftAlloc_spec r5_7 2 p16 (by rw [hq16.2.1, h16.2.1]; exact of_decide_eq_true okc14)
  rcases he : lshiftAlloc r5_7 2 p16 with ⟨r5_8, p17⟩; rw [he] at hq17; dsimp (config := { etaStruct := .none }) only at hq17 ⊢; clear he
  have ha15 := W4_Toom4_Square.alloc3_spec p17 (by rw [hq17.2.1, hq16.2.1, h16.2.1]; exact of_decide_eq_true okc15)
  rcases he : alloc3 p17 with ⟨w1, z1, z2, p18⟩; rw [he] at ha15; dsimp (config := { etaStruct := .none }) only at ha15 ⊢; clear he
  have hl_r5_8 : r5_8.length = 136 := by omega
  have hpl_p18 : p18.length = a16 - 1 - 2 - 3 := by omega
  have hs15l : (w1 :: z1 :: z2 :: I.r0Hi).length = 128 := by simp [hr0_l]
  have hd15 : (r5_8.drop 6).length = 130 := by simp [hl_r5_8]
  have h15 := W4_Toom4_Square.subKBCRev_stat (w1 :: z1 :: z2 :: I.r0Hi) (r5_8.drop 6) K.k15 none none p18
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI17 w; simp only [List.count_append]; have := hq14.2.2 w; have := h16.2.2 w; have := hq16.2.2 w; have := hq17.2.2 w; have := ha15.2 w
      have := W4_Toom4_Sem.count_drop_le r5_8 6 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs15l, hd15, hpl_p18, Option.isSome_none, hs15]; exact ok15)
  rcases he : subKBCRev (w1 :: z1 :: z2 :: I.r0Hi) (r5_8.drop 6) K.k15 none none p18 with ⟨q15b, p19⟩; rw [he, hs15l, hd15, Option.isSome_none, hpl_p18, hs15] at h15; dsimp (config := { etaStruct := .none }) only at h15 ⊢; clear he
  have hX15 := progStat_X' (a := w1) (hctx.mem_of_count_le fun w => by
    have c0 := htotW w; have c1 := hI17 w; have c2 := hq14.2.2 w; have c3 := h16.2.2 w; have c4 := hq16.2.2 w; have c5 := hq17.2.2 w; have c6 := ha15.2 w
    simp only [List.count_append, List.count_cons, List.count_nil] at c0 c1 c2 c3 c4 c5 c6 ⊢; omega)
  have hP15 := (hX15.append h15.1).append hX15
  have hr15 := W4_Toom4_Square.release_spec [w1, z1, z2] p19
  obtain ⟨p20, he⟩ : ∃ z, release [w1, z1, z2] p19 = z := ⟨_, rfl⟩; rw [he] at hr15 ⊢; clear he
  have ha14 := W4_Toom4_Square.alloc1_spec p20 (by rw [hr15.1, h15.2.1]; exact of_decide_eq_true okc17)
  rcases he : alloc1 p20 with ⟨z3, p21⟩; rw [he] at ha14; dsimp (config := { etaStruct := .none }) only at ha14 ⊢; clear he
  have hs14l : (y3_0 :: z3 :: I.r6Hi).length = 128 := by simp [hr6_l]
  have hpl_p21 : p21.length = 3 + a15 - 1 := by rw [ha14.1, hr15.1, h15.2.1]; simp
  have h14 := W4_Toom4_Square.subKBCRev_stat (y3_0 :: z3 :: I.r6Hi) r5_8 K.k14 none none p21
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI17 w; simp only [List.count_append]; have := hq14.2.2 w; have := h16.2.2 w; have := hq16.2.2 w; have := hq17.2.2 w; have := ha15.2 w
      have := h15.2.2 w; have := hr15.2 w; have := ha14.2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs14l, hl_r5_8, hpl_p21, Option.isSome_none, hs14]; exact ok14)
  rcases he : subKBCRev (y3_0 :: z3 :: I.r6Hi) r5_8 K.k14 none none p21 with ⟨q14, p22⟩; rw [he, hs14l, hl_r5_8, Option.isSome_none, hpl_p21, hs14] at h14; dsimp (config := { etaStruct := .none }) only at h14 ⊢; clear he
  have hr14 := W4_Toom4_Square.release1_spec z3 p22
  obtain ⟨p23, he⟩ : ∃ z, release1 z3 p22 = z := ⟨_, rfl⟩; rw [he] at hr14 ⊢; clear he
  have hI14 : ∀ w, I.r0Hi.count w + r4_2.count w + I.c2.count w + r2_1.count w + I.c4.count w + r5_8.count w + I.r6Hi.count w +
      (K.k01.map BankEntry.kc).count w + (K.k02.map BankEntry.kc).count w + (K.k03.map BankEntry.kc).count w +
      (K.k04.map BankEntry.kc).count w + (K.k05.map BankEntry.kc).count w + (K.k06.map BankEntry.kc).count w +
      (K.k07.map BankEntry.kc).count w + (K.k08.map BankEntry.kc).count w + (K.k09.map BankEntry.kc).count w +
      (K.k10.map BankEntry.kc).count w + (K.k11.map BankEntry.kc).count w + (K.k12.map BankEntry.kc).count w +
      (K.k13.map BankEntry.kc).count w + p23.count w = totW w := fun w => by
    have c1 := hI17 w; have c2 := hq14.2.2 w; have c3 := h16.2.2 w; have c4 := hq16.2.2 w; have c5 := hq17.2.2 w
    have c6 := ha15.2 w; have c7 := h15.2.2 w; have c8 := hr15.2 w; have c9 := ha14.2 w; have c10 := h14.2.2 w; have c11 := hr14.2 w
    simp only [List.count_cons, List.count_nil] at c6 c8 c9 c11; linarith only [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]
  -- 13
  have hq24 := W4_Toom4_Square.grow_spec I.c2 1 p23 (by rw [hr14.1, h14.2.1]; exact of_decide_eq_true okc19)
  rcases he : grow I.c2 1 p23 with ⟨r1_1, p24⟩; rw [he] at hq24; dsimp (config := { etaStruct := .none }) only at hq24 ⊢; clear he
  have hl_r1_1 : r1_1.length = 131 := by omega
  have hpl_p24 : p24.length = a14 + 1 - 1 := by omega
  have h13 := W4_Toom4_Square.addKBCRev_stat I.c4 r1_1 K.k13 none none p24
    (hctx.of_count_le fun w => by have := htotW w; have := hI14 w; simp only [List.count_append]; have := hq24.2.2 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hc4_l, hl_r1_1, hpl_p24, Option.isSome_none, hs13]; exact ok13)
  rcases he : addKBCRev I.c4 r1_1 K.k13 none none p24 with ⟨q13, p25⟩; rw [he, hc4_l, hl_r1_1, Option.isSome_none, hpl_p24, hs13] at h13; dsimp (config := { etaStruct := .none }) only at h13 ⊢; clear he
  -- 12
  have ha26 := W4_Toom4_Square.alloc2_spec p25 (by rw [h13.2.1]; exact of_decide_eq_true okc21)
  rcases he : alloc2 p25 with ⟨b131, b132, p26⟩; rw [he] at ha26; dsimp (config := { etaStruct := .none }) only at ha26 ⊢; clear he
  set b130 := (I.c4.drop 130).headD 0
  set r3_132 := I.c4 ++ [b131]
  have hl_r3_132 : r3_132.length = 132 := by simp [r3_132, hc4_l]
  have hpl_p26 : p26.length = a13 - 2 := by omega
  have hb130_le : ∀ w, [b130].count w ≤ I.c4.count w := fun w => W4_Toom4_Square.count_drop_headD_le (by omega) w
  have h12_sub : ∀ w, [b130].count w + [b131].count w + [b132].count w ≤ totW w := fun w => by
    have := htotW w; have := hI14 w; have := hq24.2.2 w; have := h13.2.2 w; have := ha26.2 w; have := hb130_le w; omega
  have hq12s : ProgStat U [.CX b130 b131, .CX b131 b132] ⟨0, 0, 2⟩ :=
    (progStat_CX'
      (hctx.mem_of_count_le fun w => by have := htotW w; have := h12_sub w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.mem_of_count_le fun w => by have := htotW w; have := h12_sub w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.ne_of_count_le fun w => by have := htotW w; have := h12_sub w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)).append
    (progStat_CX'
      (hctx.mem_of_count_le fun w => by have := htotW w; have := h12_sub w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.mem_of_count_le fun w => by have := htotW w; have := h12_sub w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
      (hctx.ne_of_count_le fun w => by have := htotW w; have := h12_sub w; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega))
  have h12 := W4_Toom4_Square.exactMul2kp1KBC_stat r3_132 1 K.k12 p26
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI14 w; simp only [List.count_append]; have := hq24.2.2 w; have := h13.2.2 w; have := ha26.2 w
      simp only [r3_132, List.count_append]; omega)
    (le_refl 1) (by rw [hl_r3_132, hpl_p26, hs12]; exact ok12)
  rcases he : exactMul2kp1KBC r3_132 1 K.k12 p26 with ⟨q12a, p27⟩; rw [he, hl_r3_132, hpl_p26, hs12] at h12; dsimp (config := { etaStruct := .none }) only at h12 ⊢; clear he
  -- 11
  have ha28 := W4_Toom4_Square.alloc1_spec p27 (by rw [h12.2.1]; exact of_decide_eq_true okc23)
  rcases he : alloc1 p27 with ⟨b133, p28⟩; rw [he] at ha28; dsimp (config := { etaStruct := .none }) only at ha28 ⊢; clear he
  have hq11s : ProgStat U [.CX b132 b133] ⟨0, 0, 1⟩ :=
    progStat_CX'
      (hctx.mem_of_count_le fun w => by have := htotW w; have := hI14 w; simp only [List.count_append]; have := hq24.2.2 w; have := h13.2.2 w; have := ha26.2 w; have := h12.2.2 w; have := ha28.2 w; omega)
      (hctx.mem_of_count_le fun w => by have := htotW w; have := hI14 w; simp only [List.count_append]; have := hq24.2.2 w; have := h13.2.2 w; have := ha26.2 w; have := h12.2.2 w; have := ha28.2 w; omega)
      (hctx.ne_of_count_le fun w => by have c0 := htotW w; have c1 := hI14 w; have c2 := hq24.2.2 w; have c3 := h13.2.2 w; have c4 := ha26.2 w; have c5 := h12.2.2 w; have c6 := ha28.2 w; simp only [List.count_append, List.count_cons, List.count_nil] at c0 c1 c2 c3 c4 c5 c6 ⊢; omega)
  set r3_134 := r3_132 ++ [b132, b133]
  have hl_r3_134 : r3_134.length = 134 := by simp [r3_134, hl_r3_132]
  have hq29 := W4_Toom4_Square.lshiftAlloc_spec r3_134 1 p28 (by rw [ha28.1, h12.2.1]; exact of_decide_eq_true okc24)
  rcases he : lshiftAlloc r3_134 1 p28 with ⟨r3_135, p29⟩; rw [he] at hq29; dsimp (config := { etaStruct := .none }) only at hq29 ⊢; clear he
  have hl_r3_135 : r3_135.length = 135 := by omega
  have hpl_p29 : p29.length = a12 - 1 - 1 := by omega
  have h11 := W4_Toom4_Square.addKBCRev_stat r4_2 r3_135 K.k11 none none p29
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI14 w; simp only [List.count_append]; have := hq24.2.2 w; have := h13.2.2 w; have := ha26.2 w; have := h12.2.2 w; have := ha28.2 w; have := hq29.2.2 w
      simp only [W4_Toom4_Square.optL_none, r3_134, r3_132, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hl_r4_2, hl_r3_135, hpl_p29, Option.isSome_none, hs11]; exact ok11)
  rcases he : addKBCRev r4_2 r3_135 K.k11 none none p29 with ⟨q11, p30⟩; rw [he, hl_r4_2, hl_r3_135, Option.isSome_none, hpl_p29, hs11] at h11; dsimp (config := { etaStruct := .none }) only at h11 ⊢; clear he
  have hq31 := W4_Toom4_Square.rshiftRelease_spec r3_135 1 p30 (by omega)
  rcases he : rshiftRelease r3_135 1 p30 with ⟨r3_134b, p31⟩; rw [he] at hq31; dsimp (config := { etaStruct := .none }) only at hq31 ⊢; clear he
  have hl_r3_134b : r3_134b.length = 134 := by omega
  have hpl_p31 : p31.length = a11 + 1 := by omega
  have hI11 : ∀ w, I.r0Hi.count w + r4_2.count w + r1_1.count w + r2_1.count w + r3_134b.count w + r5_8.count w + I.r6Hi.count w +
      (K.k01.map BankEntry.kc).count w + (K.k02.map BankEntry.kc).count w + (K.k03.map BankEntry.kc).count w +
      (K.k04.map BankEntry.kc).count w + (K.k05.map BankEntry.kc).count w + (K.k06.map BankEntry.kc).count w +
      (K.k07.map BankEntry.kc).count w + (K.k08.map BankEntry.kc).count w + (K.k09.map BankEntry.kc).count w +
      (K.k10.map BankEntry.kc).count w + p31.count w = totW w := fun w => by
    have c1 := hI14 w; have c2 := hq24.2.2 w; have c3 := h13.2.2 w; have c4 := ha26.2 w; have c5 := h12.2.2 w
    have c6 := ha28.2 w; have c7 := hq29.2.2 w; have c8 := h11.2.2 w; have c9 := hq31.2.2 w
    simp only [r3_134, r3_132, List.count_append, List.count_cons, List.count_nil] at c4 c5 c6 c7 c8 c9
    linarith only [c1, c2, c3, c4, c5, c6, c7, c8, c9]
  -- 10..07
  have hd10 : (r5_8.drop 2).length = 134 := by simp [hl_r5_8]
  have h10 := W4_Toom4_Square.subKBCRev_stat r3_134b (r5_8.drop 2) K.k10 none none p31
    (hctx.of_count_le fun w => by have := htotW w; have := hI11 w; simp only [List.count_append]; have := W4_Toom4_Sem.count_drop_le r5_8 2 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hl_r3_134b, hd10, hpl_p31, Option.isSome_none, hs10]; exact ok10)
  rcases he : subKBCRev r3_134b (r5_8.drop 2) K.k10 none none p31 with ⟨q10, p32⟩; rw [he, hl_r3_134b, hd10, Option.isSome_none, hpl_p31, hs10] at h10; dsimp (config := { etaStruct := .none }) only at h10 ⊢; clear he
  have hq33 := W4_Toom4_Square.lshiftAlloc_spec r3_134b 2 p32 (by rw [h10.2.1]; exact of_decide_eq_true okc27)
  rcases he : lshiftAlloc r3_134b 2 p32 with ⟨r3_136, p33⟩; rw [he] at hq33; dsimp (config := { etaStruct := .none }) only at hq33 ⊢; clear he
  have hl_r3_136 : r3_136.length = 136 := by omega
  have hpl_p33 : p33.length = a10 - 2 := by omega
  have hd09 : (r3_136.drop 3).length = 133 := by simp [hl_r3_136]
  have h09 := W4_Toom4_Square.addKBCRev_stat I.r0Hi (r3_136.drop 3) K.k09 none none p33
    (hctx.of_count_le fun w => by have := htotW w; have := hI11 w; simp only [List.count_append]; have := h10.2.2 w; have := hq33.2.2 w; have := W4_Toom4_Sem.count_drop_le r3_136 3 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hr0_l, hd09, hpl_p33, Option.isSome_none, hs09]; exact ok09)
  rcases he : addKBCRev I.r0Hi (r3_136.drop 3) K.k09 none none p33 with ⟨q09, p36⟩; rw [he, hr0_l, hd09, Option.isSome_none, hpl_p33, hs09] at h09; dsimp (config := { etaStruct := .none }) only at h09 ⊢; clear he
  have ha37 := W4_Toom4_Square.alloc1_spec p36 (by rw [h09.2.1]; exact of_decide_eq_true okc29)
  rcases he : alloc1 p36 with ⟨z6, p37⟩; rw [he] at ha37; dsimp (config := { etaStruct := .none }) only at ha37 ⊢; clear he
  have hs08l : (y3_0 :: z6 :: I.r6Hi).length = 128 := by simp [hr6_l]
  have hd08 : (r3_136.drop 6).length = 130 := by simp [hl_r3_136]
  have hpl_p37 : p37.length = a09 - 1 := by omega
  have h08 := W4_Toom4_Square.addKBCRev_stat (y3_0 :: z6 :: I.r6Hi) (r3_136.drop 6) K.k08 none none p37
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI11 w; simp only [List.count_append]; have := h10.2.2 w; have := hq33.2.2 w; have := h09.2.2 w; have := ha37.2 w
      have := W4_Toom4_Sem.count_drop_le r3_136 6 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs08l, hd08, hpl_p37, Option.isSome_none, hs08]; exact ok08)
  rcases he : addKBCRev (y3_0 :: z6 :: I.r6Hi) (r3_136.drop 6) K.k08 none none p37 with ⟨q08, p38⟩; rw [he, hs08l, hd08, Option.isSome_none, hpl_p37, hs08] at h08; dsimp (config := { etaStruct := .none }) only at h08 ⊢; clear he
  have hr39 := W4_Toom4_Square.release1_spec z6 p38
  obtain ⟨p39, he⟩ : ∃ z, release1 z6 p38 = z := ⟨_, rfl⟩; rw [he] at hr39 ⊢; clear he
  have hd07 : (r3_136.drop 2).length = 134 := by simp [hl_r3_136]
  have hpl_p39 : p39.length = a08 + 1 := by omega
  have h07 := W4_Toom4_Square.addKBCRev_stat r1_1 (r3_136.drop 2) K.k07 none none p39
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI11 w; simp only [List.count_append]; have := h10.2.2 w; have := hq33.2.2 w; have := h09.2.2 w; have := ha37.2 w; have := h08.2.2 w; have := hr39.2 w
      have := W4_Toom4_Sem.count_drop_le r3_136 2 w
      simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hl_r1_1, hd07, hpl_p39, Option.isSome_none, hs07]; exact ok07)
  rcases he : addKBCRev r1_1 (r3_136.drop 2) K.k07 none none p39 with ⟨q07, p40⟩; rw [he, hl_r1_1, hd07, Option.isSome_none, hpl_p39, hs07] at h07; dsimp (config := { etaStruct := .none }) only at h07 ⊢; clear he
  have hI07 : ∀ w, I.r0Hi.count w + r4_2.count w + r1_1.count w + r2_1.count w + r3_136.count w + r5_8.count w + I.r6Hi.count w +
      (K.k01.map BankEntry.kc).count w + (K.k02.map BankEntry.kc).count w + (K.k03.map BankEntry.kc).count w +
      (K.k04.map BankEntry.kc).count w + (K.k05.map BankEntry.kc).count w + (K.k06.map BankEntry.kc).count w + p40.count w = totW w := fun w => by
    have c1 := hI11 w; have c2 := h10.2.2 w; have c3 := hq33.2.2 w; have c4 := h09.2.2 w; have c5 := ha37.2 w
    have c6 := h08.2.2 w; have c7 := hr39.2 w; have c8 := h07.2.2 w
    simp only [List.count_cons, List.count_nil] at c5 c7; linarith only [c1, c2, c3, c4, c5, c6, c7, c8]
  -- 06..01
  have hq41 := W4_Toom4_Square.grow_spec r1_1 1 p40 (by rw [h07.2.1]; exact of_decide_eq_true okc32)
  rcases he : grow r1_1 1 p40 with ⟨r1_2, p41⟩; rw [he] at hq41; dsimp (config := { etaStruct := .none }) only at hq41 ⊢; clear he
  have hl_r1_2 : r1_2.length = 132 := by omega
  have hpl_p41 : p41.length = a07 - 1 := by omega
  have h06 := W4_Toom4_Square.subKBCRev_stat r2_1 r1_2 K.k06 none none p41
    (hctx.of_count_le fun w => by have := htotW w; have := hI07 w; simp only [List.count_append]; have := hq41.2.2 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hl_r2_1, hl_r1_2, hpl_p41, Option.isSome_none, hs06]; exact ok06)
  rcases he : subKBCRev r2_1 r1_2 K.k06 none none p41 with ⟨q06, p42⟩; rw [he, hl_r2_1, hl_r1_2, Option.isSome_none, hpl_p41, hs06] at h06; dsimp (config := { etaStruct := .none }) only at h06 ⊢; clear he
  have hd05 : (r5_8.drop 4).length = 132 := by simp [hl_r5_8]
  have h05 := W4_Toom4_Square.subKBCRev_stat r1_2 (r5_8.drop 4) K.k05 none none p42
    (hctx.of_count_le fun w => by have := htotW w; have := hI07 w; simp only [List.count_append]; have := hq41.2.2 w; have := h06.2.2 w; have := W4_Toom4_Sem.count_drop_le r5_8 4 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; omega)
    (by rw [hl_r1_2, hd05, h06.2.1, Option.isSome_none, hs05]; exact ok05)
  rcases he : subKBCRev r1_2 (r5_8.drop 4) K.k05 none none p42 with ⟨q05, p43⟩; rw [he, hl_r1_2, hd05, Option.isSome_none, h06.2.1, hs05] at h05; dsimp (config := { etaStruct := .none }) only at h05 ⊢; clear he
  have ha44 := W4_Toom4_Square.alloc1_spec p43 (by rw [h05.2.1]; exact of_decide_eq_true okc35)
  rcases he : alloc1 p43 with ⟨z7, p44⟩; rw [he] at ha44; dsimp (config := { etaStruct := .none }) only at ha44 ⊢; clear he
  have hs04l : (y3_0 :: z7 :: I.r6Hi).length = 128 := by simp [hr6_l]
  have hpl_p44 : p44.length = a05 - 1 := by omega
  have h04 := W4_Toom4_Square.subKBCRev_stat (y3_0 :: z7 :: I.r6Hi) r1_2 K.k04 none none p44
    (hctx.of_count_le fun w => by have := htotW w; have := hI07 w; simp only [List.count_append]; have := hq41.2.2 w; have := h06.2.2 w; have := h05.2.2 w; have := ha44.2 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs04l, hl_r1_2, hpl_p44, Option.isSome_none, hs04]; exact ok04)
  rcases he : subKBCRev (y3_0 :: z7 :: I.r6Hi) r1_2 K.k04 none none p44 with ⟨q04, p45⟩; rw [he, hs04l, hl_r1_2, Option.isSome_none, hpl_p44, hs04] at h04; dsimp (config := { etaStruct := .none }) only at h04 ⊢; clear he
  have hr46 := W4_Toom4_Square.release1_spec z7 p45
  obtain ⟨p46, he⟩ : ∃ z, release1 z7 p45 = z := ⟨_, rfl⟩; rw [he] at hr46 ⊢; clear he
  have ha47 := W4_Toom4_Square.alloc3_spec p46 (by rw [hr46.1, h04.2.1]; exact of_decide_eq_true okc37)
  rcases he : alloc3 p46 with ⟨w1c, z8, z9, p47⟩; rw [he] at ha47; dsimp (config := { etaStruct := .none }) only at ha47 ⊢; clear he
  have hs03l : (w1c :: z8 :: z9 :: I.r0Hi).length = 128 := by simp [hr0_l]
  have hpl_p47 : p47.length = a04 + 1 - 3 := by omega
  have h03 := W4_Toom4_Square.subKBCRev_stat (w1c :: z8 :: z9 :: I.r0Hi) r1_2 K.k03 none none p47
    (hctx.of_count_le fun w => by have := htotW w; have := hI07 w; simp only [List.count_append]; have := hq41.2.2 w; have := h06.2.2 w; have := h05.2.2 w; have := ha44.2 w; have := h04.2.2 w; have := hr46.2 w; have := ha47.2 w; simp only [W4_Toom4_Square.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hs03l, hl_r1_2, hpl_p47, Option.isSome_none, hs03]; exact ok03)
  rcases he : subKBCRev (w1c :: z8 :: z9 :: I.r0Hi) r1_2 K.k03 none none p47 with ⟨q03b, p48⟩; rw [he, hs03l, hl_r1_2, Option.isSome_none, hpl_p47, hs03] at h03; dsimp (config := { etaStruct := .none }) only at h03 ⊢; clear he
  have hX03 := progStat_X' (a := w1c) (hctx.mem_of_count_le fun w => by have c0 := htotW w; have c1 := hI07 w; have c2 := hq41.2.2 w; have c3 := h06.2.2 w; have c4 := h05.2.2 w; have c5 := ha44.2 w; have c6 := h04.2.2 w; have c7 := hr46.2 w; have c8 := ha47.2 w; simp only [List.count_append, List.count_cons, List.count_nil] at c0 c1 c2 c3 c4 c5 c6 c7 c8 ⊢; omega)
  have hP03 := (hX03.append h03.1).append hX03
  have hr49 := W4_Toom4_Square.release_spec [w1c, z8, z9] p48
  obtain ⟨p49, he⟩ : ∃ z, release [w1c, z8, z9] p48 = z := ⟨_, rfl⟩; rw [he] at hr49 ⊢; clear he
  set r4_0 := r4_2.headD 0
  set r4_133 := r4_2.tail
  have hr4_cons : r4_2 = r4_0 :: r4_133 := by cases r4_2 with | nil => simp at hl_r4_2 | cons a t => rfl
  have hl_r4_133 : r4_133.length = 133 := by simp [r4_133, hl_r4_2]
  have hpl_p49 : p49.length = 3 + a03 := by rw [hr49.1, h03.2.1]; rfl
  have h02 := W4_Toom4_Square.subKBCRev_stat (r3_136.drop 3) r4_133 K.k02 none none p49
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI07 w; simp only [List.count_append]; have := hq41.2.2 w; have := h06.2.2 w; have := h05.2.2 w; have := ha44.2 w; have := h04.2.2 w
      have := hr46.2 w; have := ha47.2 w; have := h03.2.2 w; have := hr49.2 w
      have := W4_Toom4_Sem.count_drop_le r3_136 3 w; have := W4_Toom4_Square.count_tail_le r4_2 w
      simp only [W4_Toom4_Square.optL_none, r4_133, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hd09, hl_r4_133, hpl_p49, Option.isSome_none, hs02]; exact ok02)
  rcases he : subKBCRev (r3_136.drop 3) r4_133 K.k02 none none p49 with ⟨q02, p51⟩; rw [he, hd09, hl_r4_133, Option.isSome_none, hpl_p49, hs02] at h02; dsimp (config := { etaStruct := .none }) only at h02 ⊢; clear he
  have ha52 := W4_Toom4_Square.alloc1_spec p51 (by rw [h02.2.1]; exact of_decide_eq_true okc40)
  rcases he : alloc1 p51 with ⟨r4_2w, p52⟩; rw [he] at ha52; dsimp (config := { etaStruct := .none }) only at ha52 ⊢; clear he
  set s4 := (r4_133.drop 132).headD 0
  set r4_orig := r4_0 :: s4 :: r4_2w :: r4_133.take 132
  have hl_r4_orig : r4_orig.length = 135 := by simp [r4_orig, hl_r4_133]
  have hr4_orig_cnt : ∀ w, r4_orig.count w = r4_2.count w + [r4_2w].count w := fun w => by
    have hsp := split_top1 r4_133 132 hl_r4_133
    have h1 : r4_133.count w = (r4_133.take 132).count w + [s4].count w := by
      conv_lhs => rw [hsp]
      simp only [s4, List.count_append, List.count_cons, List.count_nil]
    have h2 : r4_2.count w = [r4_0].count w + r4_133.count w := by
      conv_lhs => rw [hr4_cons]
      simp only [List.count_cons, List.count_nil]; omega
    simp only [r4_orig, s4, List.count_cons, List.count_nil] at h1 h2 ⊢; omega
  have hq53 := W4_Toom4_Square.lshiftAlloc_spec r2_1 1 p52 (by rw [ha52.1, h02.2.1]; exact of_decide_eq_true okc41)
  rcases he : lshiftAlloc r2_1 1 p52 with ⟨r2_2, p53⟩; rw [he] at hq53; dsimp (config := { etaStruct := .none }) only at hq53 ⊢; clear he
  have hl_r2_2 : r2_2.length = 132 := by omega
  have hpl_p53 : p53.length = a02 - 1 - 1 := by omega
  have h01 := W4_Toom4_Square.rsubKBCRev_stat r1_2 r2_2 K.k01 p53
    (hctx.of_count_le fun w => by
      have := htotW w; have := hI07 w; simp only [List.count_append]; have := hq41.2.2 w; have := h06.2.2 w; have := h05.2.2 w; have := ha44.2 w; have := h04.2.2 w
      have := hr46.2 w; have := ha47.2 w; have := h03.2.2 w; have := hr49.2 w; have := h02.2.2 w; have := ha52.2 w; have := hq53.2.2 w
      simp only [List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by rw [hl_r1_2, hl_r2_2, hpl_p53, hs01]; exact ok01)
  rcases he : rsubKBCRev r1_2 r2_2 K.k01 p53 with ⟨q01, p54⟩; rw [he, hl_r1_2, hl_r2_2, hpl_p53, hs01] at h01; dsimp (config := { etaStruct := .none }) only at h01 ⊢; clear he
  have hq55 := W4_Toom4_Square.shrinkTop_spec r2_2 2 p54 (by omega)
  rcases he : shrinkTop r2_2 2 p54 with ⟨r2_3, p55⟩; rw [he] at hq55; dsimp (config := { etaStruct := .none }) only at hq55 ⊢; clear he
  dsimp only [InterpRevPostR34_Static, W4_Toom4_Square.LeafRegsLen]
  refine ⟨(((((((((((((((((((((h21.1.append h20.1).append h19.1).append h18.1).append h17.1).append h16.1).append
    hP15).append h14.1).append h13.1).append hq12s).append h12.1).append hq11s).append h11.1).append
    h10.1).append h09.1).append h08.1).append h07.1).append h06.1).append h05.1).append h04.1).append hP03).append h02.1).append h01.1,
    ⟨hr0_l, hl_r1_2, by omega, hl_r3_136, hl_r4_orig, hl_r5_8, hr6_l⟩,
    by omega, fun w => ?_⟩
  have c0 := htotW w; have c1 := hI07 w; have c2 := hq41.2.2 w; have c3 := h06.2.2 w; have c4 := h05.2.2 w
  have c5 := ha44.2 w; have c6 := h04.2.2 w; have c7 := hr46.2 w; have c8 := ha47.2 w; have c9 := h03.2.2 w
  have c10 := hr49.2 w; have c11 := h02.2.2 w; have c12 := ha52.2 w; have c13 := hq53.2.2 w; have c14 := h01.2.2 w
  have c15 := hq55.2.2 w; have c16 := hr4_orig_cnt w
  simp only [W4_Toom4_Square.leafRegsWires, List.count_append, List.count_cons, List.count_nil] at c0 c5 c7 c8 c10 c12 c16 ⊢
  linarith only [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16]

end R34StatProofs

/-! ## 2c. Cascade R34 Semantic Proofs -/

section CascadeR34Sem

attribute [local irreducible]
  alloc alloc1 alloc2 alloc3 release release1
  grow shrinkTop rshiftRelease lshiftAlloc
  addKBC addKBCRev subKBC subKBCRev rsubKBC rsubKBCRev
  addGidney subGidneyCout0T ECDSAAdd.run

private theorem perm_len_kept_r34 {ks : List BankEntry} {p1 p0 : Pool}
    (hp : List.Perm (keptWires ks ++ p1) p0) : ks.length + p1.length = p0.length := by
  have h := hp.length_eq; rw [List.length_append, keptWires, List.length_map] at h; exact h

private theorem perm_len_rev_r34 {p1 p0 : Pool} {ks : List BankEntry}
    (hp : List.Perm p1 (keptWires ks ++ p0)) : p1.length = ks.length + p0.length := by
  have h := hp.length_eq; rw [List.length_append, keptWires, List.length_map] at h; exact h

private theorem ne_of_nodup_count_r34 {L A : List Wire} {a w : Wire}
    (hnd : L.Nodup) (hle : ∀ u, A.count u + [a].count u ≤ L.count u) (hw : w ∈ A) : w ≠ a :=
  fun he => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd hle hw (by simp [he])

private theorem regValue_slice_hi_r34 {r : List Wire} {lo hi : Nat} (hle : r.length ≤ hi) (b : BasisState) :
    regValue (W4_Toom4_Square.slice r lo hi) b = regValue r b / 2 ^ lo := by
  rw [slice_eq_drop r lo hi hle, regValue_drop_eq]

private theorem cascade_bounds_r34 {y0r y1 y2 y3 : Nat}
    (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64) :
    cv_k1 y0r y1 < 2 ^ 128 ∧ cv_k2 y0r y1 y2 < 2 ^ 130 ∧ cv_k3 y0r y1 y2 y3 < 2 ^ 130 ∧
    cv_k4 y0r y1 y2 y3 < 2 ^ 130 ∧ cv_k5 y0r y1 y2 y3 < 2 ^ 128 ∧ cv_k6 y0r y1 y2 y3 < 2 ^ 128 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _, _⟩ :=
    cascade_exact hy0r hy1 hy2 hy3 (rfl : cv_r0Hi y0r = _)
      (rfl : cv_k1 y0r y1 = _) (rfl : cv_k2 y0r y1 y2 = _) (rfl : cv_k3 y0r y1 y2 y3 = _)
      (rfl : cv_k4 y0r y1 y2 y3 = _) (rfl : cv_k5 y0r y1 y2 y3 = _) (rfl : cv_k6 y0r y1 y2 y3 = _)
      rfl rfl
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem run_CX_spec_r34 (c t : Wire) (s : State) (m : List Bool) :
    (run [.CX c t] m s).phase = s.phase ∧
    (run [.CX c t] m s).basis t = (s.basis t ^^ s.basis c) ∧
    ∀ q, q ≠ t → (run [.CX c t] m s).basis q = s.basis q := by
  exact W4_Toom4_Sem7a.run_CX_spec c t s m

structure CascadeAvRelR34 (C : CascadeState) (avEnd : Nat) (av : CascadeAv) : Prop where
  hEnd : avEnd = av.a6
  h6   : av.a6 + C.kc6.length + 2 = av.a5
  h5   : av.a5 + C.kc5.length = av.a4 + 1
  h4   : av.a4 + C.kc4.length = av.a3
  h3   : av.a3 + C.kc3.length = av.a2
  h2   : av.a2 + C.kc2.length = av.a1
  h1_ge : 62 ≤ av.a1
  h4_pos : 1 ≤ av.a4

structure CascadeLayoutsR34 (C : CascadeState) (av : CascadeAv) : Prop where
  l2 : KbcLayout 0 130 av.a2 C.kc2
  l3 : KbcLayout 0 130 av.a3 C.kc3
  l4 : KbcLayout 0 131 (av.a4 - 1) C.kc4
  l5 : KbcLayout 0 128 av.a5 C.kc5
  l6 : KbcLayout 0 128 av.a6 C.kc6

structure CascadeKeptBitsR34 (y0r y1 y2 y3 : Nat) (C : CascadeState) (b : BasisState) : Prop where
  b1 : b C.k1 = decide (2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62)
  b2 : AddKbcKept (((2 * y0r + 1) * y1) / 2 ^ 63) (c2Of (2 * y0r + 1) y1 y2)
         (decide (2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62)) C.kc2 b
  b3 : AddKbcKept (cv_k2 y0r y1 y2 / 2 ^ 64) (c3Of (2 * y0r + 1) y1 y2 y3) false C.kc3 b
  b4 : RsubKbcKept (cv_k3 y0r y1 y2 y3 / 2 ^ 64) (ivR34_nc4_131 y1 y2 y3) C.kc4 b
  b5 : AddKbcKept (cv_k4 y0r y1 y2 y3 / 2 ^ 65) (y2 * y3) false C.kc5 b
  b6 : AddKbcKept (cv_k5 y0r y1 y2 y3 / 2 ^ 63) (c6Of y3) false C.kc6 b

theorem CascadeKeptBitsR34.congr {y0r y1 y2 y3 : Nat} {C : CascadeState} {b1 b2 : BasisState}
    (h : ∀ w ∈ cascadeExtraWires C, b2 w = b1 w) (hk : CascadeKeptBitsR34 y0r y1 y2 y3 C b1) :
    CascadeKeptBitsR34 y0r y1 y2 y3 C b2 := by
  have sub : ∀ {ks : List BankEntry}, (∀ w ∈ keptWires ks, w ∈ cascadeExtraWires C) →
      ∀ w ∈ keptWires ks, b2 w = b1 w := fun hs w hw => h w (hs w hw)
  exact ⟨
    (h C.k1 (by simp [cascadeExtraWires])).trans hk.b1,
    hk.b2.congr (sub fun w hw => by simp [cascadeExtraWires, hw]),
    hk.b3.congr (sub fun w hw => by simp [cascadeExtraWires, hw]),
    hk.b4.congr (sub fun w hw => by simp [cascadeExtraWires, hw]),
    hk.b5.congr (sub fun w hw => by simp [cascadeExtraWires, hw]),
    hk.b6.congr (sub fun w hw => by simp [cascadeExtraWires, hw])⟩

theorem toom4CascadeFwdR34_spec (y3_0 : Wire) (I : InterpRegs) (pool : Pool)
    (hnd : ([y3_0] ++ W4_Toom4_Sem7a.interpRegsWires I ++ pool).Nodup)
    (hI : InterpRegsLenR34 I) (hpoolLen : 78 ≤ pool.length)
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hIv : InterpValuesR34 y0r y1 y2 y3 I s0.basis)
    (hpool0 : AllZero pool s0.basis) :
    let res := toom4CascadeFwdR34 y3_0 I pool
    let c4_130 := res.2.1
    let C := res.2.2.1
    let p39 := res.2.2.2
    let out := run res.1 m s0
    c4_130.length = 130 ∧
    C.c6 = C.c6_0 :: C.c6_1 :: I.r6Hi ∧
    pool.length - 8 ≤ p39.length ∧
    List.Perm (c4_130 ++ cascadeExtraWires C ++ p39) (I.c4 ++ pool) ∧
    out.phase = s0.phase ∧
    CascadeValues y0r y1 y2 y3 { I with c4 := c4_130 } C out.basis ∧
    AllZero p39 out.basis ∧
    (∃ av : CascadeAv,
      CascadeAvRelR34 C p39.length av ∧
      CascadeLayoutsR34 C av ∧
      CascadeKeptBitsR34 y0r y1 y2 y3 C out.basis) ∧
    ∀ q, q ∉ W4_Toom4_Sem7a.interpRegsWires I ++ pool → out.basis q = s0.basis q := by
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  have hIw : ∀ w, (W4_Toom4_Sem7a.interpRegsWires I).count w =
      I.r0Hi.count w + I.c1Hi.count w + I.c2.count w + I.c3.count w +
      I.c4.count w + I.c5Hi.count w + I.r6Hi.count w := fun w => by
    simp only [W4_Toom4_Sem7a.interpRegsWires, List.count_append]
  have hsl1a_l : (W4_Toom4_Square.slice I.r0Hi 62 125).length = 63 := W4_Toom4_Square.slice_length_of_le I.r0Hi 62 125 (by omega)
  have hsl1b_l : (W4_Toom4_Square.slice I.c1Hi 0 63).length = 63 := W4_Toom4_Square.slice_length_of_le I.c1Hi 0 63 (by omega)
  have hsl2_l : (W4_Toom4_Square.slice I.c1Hi 63 128).length = 65 := W4_Toom4_Square.slice_length_of_le I.c1Hi 63 128 (by omega)
  have hsl3_l : (W4_Toom4_Square.slice I.c2 64 130).length = 66 := W4_Toom4_Square.slice_length_of_le I.c2 64 130 (by omega)
  have hsl4_l : (W4_Toom4_Square.slice I.c3 64 130).length = 66 := W4_Toom4_Square.slice_length_of_le I.c3 64 130 (by omega)
  have hsl6_l : (W4_Toom4_Square.slice I.c5Hi 63 128).length = 65 := W4_Toom4_Square.slice_length_of_le I.c5Hi 63 128 (by omega)
  unfold toom4CascadeFwdR34
  dsimp (config := { etaStruct := .none }) only
  -- Peel pool perms
  have ha1 := alloc1_perm pool (by omega)
  rcases h1a : alloc1 pool with ⟨k1, p0⟩; rw [h1a] at ha1; dsimp (config := { etaStruct := .none }) only at ha1 ⊢; clear h1a
  have ha62 := alloc_perm 62 p0 (by omega)
  rcases h1b : alloc 62 p0 with ⟨cs62, p0a⟩; rw [h1b] at ha62; dsimp (config := { etaStruct := .none }) only at ha62 ⊢; clear h1b
  have hr62 := release_perm cs62 p0a
  obtain ⟨pool1, hp1e⟩ : ∃ z, release cs62 p0a = z := ⟨_, rfl⟩; rw [hp1e] at hr62 ⊢; clear hp1e
  have hC1 : ∀ w, [k1].count w + pool1.count w = pool.count w := fun w => by
    have := ha1.2.count_eq (a := w); have := ha62.2.2.count_eq (a := w); have := hr62.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hC1a : ∀ w, [k1].count w + cs62.count w + p0a.count w = pool.count w := fun w => by
    have := ha1.2.count_eq (a := w); have := ha62.2.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have hp1_l : pool1.length = pool.length - 1 := by
    have := hr62.1; have := ha62.2.1; have := ha62.1; have := ha1.1; omega
  have h2p := addKBC_pool_perm (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 (some k1) none pool1
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC1 w; have := W4_Toom4_Square.count_slice_le I.c1Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_some, W4_Toom4_Sem.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega))
  rcases h2 : addKBC (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 (some k1) none pool1 with ⟨p2, kc2, pool2⟩
  rw [h2] at h2p; dsimp (config := { etaStruct := .none }) only at h2p ⊢
  have hkc2_le := addKBC_kept_le_one (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 (some k1) none pool1 (by omega) (by omega) (by omega)
  rw [h2] at hkc2_le; dsimp only at hkc2_le
  have hp2_l : kc2.length + pool2.length = pool1.length := perm_len_kept_r34 h2p.2
  have hC2 : ∀ w, [k1].count w + (keptWires kc2).count w + pool2.count w = pool.count w := fun w => by
    have := hC1 w; have := h2p.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have h3p := addKBC_pool_perm (W4_Toom4_Square.slice I.c2 64 130) I.c3 none none pool2
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC2 w; have := W4_Toom4_Square.count_slice_le I.c2 64 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega))
  rcases h3 : addKBC (W4_Toom4_Square.slice I.c2 64 130) I.c3 none none pool2 with ⟨p3, kc3, pool3⟩
  rw [h3] at h3p; dsimp (config := { etaStruct := .none }) only at h3p ⊢
  have hkc3_le := addKBC_kept_le_one (W4_Toom4_Square.slice I.c2 64 130) I.c3 none none pool2 (by omega) (by omega) (by omega)
  rw [h3] at hkc3_le; dsimp only at hkc3_le
  have hp3_l : kc3.length + pool3.length = pool2.length := perm_len_kept_r34 h3p.2
  have hC3 : ∀ w, [k1].count w + (keptWires kc2).count w + (keptWires kc3).count w + pool3.count w = pool.count w := fun w => by
    have := hC2 w; have := h3p.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have h4p := rsubKBC_pool_perm (W4_Toom4_Square.slice I.c3 64 130) I.c4 pool3
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC3 w; have := W4_Toom4_Square.count_slice_le I.c3 64 130 w
      simp only [List.count_append] at *; omega)
    (by omega) (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega))
  rcases h4 : rsubKBC (W4_Toom4_Square.slice I.c3 64 130) I.c4 pool3 with ⟨p4, kc4, pool4⟩
  rw [h4] at h4p; dsimp (config := { etaStruct := .none }) only at h4p ⊢
  have hkc4_le := rsubKBC_kept_le_one (W4_Toom4_Square.slice I.c3 64 130) I.c4 pool3 (by omega) (by omega) (by omega)
  rw [h4] at hkc4_le; dsimp only at hkc4_le
  have hp4_l : kc4.length + pool4.length = pool3.length := perm_len_kept_r34 h4p.2.2
  have hsh := shrinkTop_perm I.c4 1 pool4 (by omega)
  rcases hshe : shrinkTop I.c4 1 pool4 with ⟨c4_130, pool4a⟩
  rw [hshe] at hsh; dsimp (config := { etaStruct := .none }) only at hsh ⊢
  have hc4_130_l : c4_130.length = 130 := by omega
  have hp4a_l : pool4a.length = pool4.length + 1 := by omega
  have hC4a : ∀ w, c4_130.count w + [k1].count w + (keptWires kc2).count w + (keptWires kc3).count w +
      (keptWires kc4).count w + pool4a.count w = I.c4.count w + pool.count w := fun w => by
    have := hC3 w; have := h4p.2.2.count_eq (a := w); have := hsh.2.2.count_eq (a := w)
    simp only [List.count_append] at *; omega
  have hsl5_l : (W4_Toom4_Square.slice c4_130 65 130).length = 65 := W4_Toom4_Square.slice_length_of_le c4_130 65 130 (by omega)
  have h5p := addKBC_pool_perm (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi none none pool4a
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC4a w; have := W4_Toom4_Square.count_slice_le c4_130 65 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega))
  rcases h5 : addKBC (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi none none pool4a with ⟨p5, kc5, pool5⟩
  rw [h5] at h5p; dsimp (config := { etaStruct := .none }) only at h5p ⊢
  have hkc5_le := addKBC_kept_le_one (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi none none pool4a (by omega) (by omega) (by omega)
  rw [h5] at hkc5_le; dsimp only at hkc5_le
  have hp5_l : kc5.length + pool5.length = pool4a.length := perm_len_kept_r34 h5p.2
  have ha6 := alloc2_perm pool5 (by omega)
  rcases h6a : alloc2 pool5 with ⟨c6_0, c6_1, pool6⟩; rw [h6a] at ha6; dsimp (config := { etaStruct := .none }) only at ha6 ⊢; clear h6a
  set c6 := c6_0 :: c6_1 :: I.r6Hi
  have hc6_l : c6.length = 128 := by simp [c6, hr6_l]
  have hCa : ∀ w, c4_130.count w + [k1].count w + (keptWires kc2).count w + (keptWires kc3).count w +
      (keptWires kc4).count w + (keptWires kc5).count w + [c6_0, c6_1].count w + pool6.count w =
      I.c4.count w + pool.count w := fun w => by
    have := hC4a w; have := h5p.2.count_eq (a := w); have := ha6.2.2.count_eq (a := w)
    simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  have h6p := addKBC_pool_perm (W4_Toom4_Square.slice I.c5Hi 63 128) c6 none none pool6
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCa w; have := W4_Toom4_Square.count_slice_le I.c5Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_none, c6, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega))
  rcases h6 : addKBC (W4_Toom4_Square.slice I.c5Hi 63 128) c6 none none pool6 with ⟨p6, kc6, pool7⟩
  rw [h6] at h6p; dsimp (config := { etaStruct := .none }) only at h6p ⊢
  have hkc6_le := addKBC_kept_le_one (W4_Toom4_Square.slice I.c5Hi 63 128) c6 none none pool6 (by omega) (by omega) (by omega)
  rw [h6] at hkc6_le; dsimp only at hkc6_le
  have hp6_l : kc6.length + pool7.length = pool6.length := perm_len_kept_r34 h6p.2
  have hC6 : ∀ w, c4_130.count w + [k1].count w + (keptWires kc2).count w + (keptWires kc3).count w +
      (keptWires kc4).count w + (keptWires kc5).count w + (keptWires kc6).count w + [c6_0, c6_1].count w + pool7.count w =
      I.c4.count w + pool.count w := fun w => by
    have := hCa w; have := h6p.2.count_eq (a := w); simp only [List.count_append] at *; omega
  set C : CascadeState := ⟨k1, kc2, kc3, kc4, kc5, kc6, c6_0, c6_1, c6⟩
  have hPermAll : List.Perm (c4_130 ++ cascadeExtraWires C ++ pool7) (I.c4 ++ pool) :=
    W4_Toom4_Sem7a.perm_of_count_eq fun w => by
      have := hC6 w; simp only [cascadeExtraWires, C, List.count_append]; omega
  set av : CascadeAv := ⟨pool1.length, pool2.length, pool3.length, pool4.length, pool5.length, pool7.length⟩
  have havRel : CascadeAvRelR34 C pool7.length av :=
    ⟨rfl, by dsimp [av, C]; omega, by dsimp [av, C]; omega, by dsimp [av, C]; omega,
     by dsimp [av, C]; omega, by dsimp [av, C]; omega, by dsimp [av]; omega, by dsimp [av]; omega⟩
  have hLay : CascadeLayoutsR34 C av :=
    ⟨by simpa [hc2_l, av, C] using h2p.1,
     by simpa [hc3_l, av, C] using h3p.1,
     by simpa [hc4_l, av, C] using h4p.2.1,
     by simpa [hc5_l, av, C] using h5p.1,
     by simpa [hc6_l, av, C] using h6p.1⟩
  have hp7_ge : pool.length - 8 ≤ pool7.length := by omega
  -- Now trace `run`
  obtain ⟨hv_r0, hv_c1, hv_c2, hv_c3, hv_c4, hv_c4_top, hv_c5, hv_r6⟩ := hIv
  obtain ⟨hk1_lt, hk2_lt, hk3_lt, hk4_lt, hk5_lt, hk6_lt⟩ := cascade_bounds_r34 hy0r hy1 hy2 hy3
  have hm1 : (((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62) % 2 ^ 63 = cv_k1 y0r y1 % 2 ^ 63 ∧
      ((2 * y0r + 1) * y1) / 2 ^ 63 + (decide (2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62)).toNat =
        cv_k1 y0r y1 / 2 ^ 63 := by
    unfold cv_k1
    have hq := Nat.div_add_mod ((2 * y0r + 1) * y1) (2 ^ 63)
    have hlt : cv_r0Hi y0r / 2 ^ 62 < 2 ^ 63 := by
      unfold cv_r0Hi
      have hsq : y0r * y0r + y0r < 2 ^ 126 := by
        have h1 : y0r + 1 ≤ 2 ^ 63 := Nat.succ_le_of_lt hy0r
        calc y0r * y0r + y0r = y0r * (y0r + 1) := by ring
          _ < 2 ^ 63 * 2 ^ 63 := Nat.mul_lt_mul_of_lt_of_le hy0r h1 (by norm_num)
          _ = 2 ^ 126 := by norm_num
      have hdiv : (y0r * y0r + y0r) / 2 < 2 ^ 125 := by omega
      omega
    by_cases hc : 2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62
    · simp only [decide_eq_true hc, Bool.toNat_true]; constructor <;> omega
    · simp only [decide_eq_false hc, Bool.toNat_false]; constructor <;> omega
  set p1 := addGidney (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none (some k1)
  simp only [List.append_assoc]
  obtain ⟨mA, mB, hrAB⟩ := run_append2 (p1 ++ p2 ++ p3 ++ p4) (p5 ++ [.CX y3_0 c6_0] ++ p6) m s0
  rw [show p1 ++ (p2 ++ (p3 ++ (p4 ++ (p5 ++ ([.CX y3_0 c6_0] ++ p6))))) = (p1 ++ p2 ++ p3 ++ p4) ++ (p5 ++ [.CX y3_0 c6_0] ++ p6) by simp [List.append_assoc]]
  rw [hrAB]; clear hrAB
  obtain ⟨m123, m4, hr4⟩ := run_append2 (p1 ++ p2 ++ p3) p4 mA s0; rw [hr4]; clear hr4
  obtain ⟨m12, m3, hr3⟩ := run_append2 (p1 ++ p2) p3 m123 s0; rw [hr3]; clear hr3
  obtain ⟨m1, m2, hr2⟩ := run_append2 p1 p2 m12 s0; rw [hr2]; clear hr2
  -- Step 1: addGidney
  have hcs62_0 : AllZero cs62 s0.basis := hpool0.sub cs62 fun w => by have := hC1a w; omega
  have hk1_0 : s0.basis k1 = false := hpool0.mem_of_count (by have := hC1a k1; simp at this; omega)
  have hc1_split_nd : (W4_Toom4_Square.slice I.c1Hi 0 63 ++ W4_Toom4_Square.slice I.c1Hi 63 128).Nodup := by
    have heq : W4_Toom4_Square.slice I.c1Hi 0 63 ++ W4_Toom4_Square.slice I.c1Hi 63 128 = I.c1Hi := by
      simp only [W4_Toom4_Square.slice, List.drop_zero]; rw [show 128 - 63 = (I.c1Hi.drop 63).length by simp [hc1_l], List.take_length]
      exact List.take_append_drop 63 I.c1Hi
    rw [heq]; exact nodup_of_count_le_local hnd fun w => by have := hIw w; simp only [List.count_append]; omega
  have hs0_c1_lo : regValue (W4_Toom4_Square.slice I.c1Hi 0 63) s0.basis = ((2 * y0r + 1) * y1) % 2 ^ 63 := by
    rw [regValue_slice_eq, Nat.pow_zero, Nat.div_one, Nat.sub_zero, hv_c1,
      (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).c1h]
  have hs0_c1_hi : regValue (W4_Toom4_Square.slice I.c1Hi 63 128) s0.basis = ((2 * y0r + 1) * y1) / 2 ^ 63 := by
    rw [regValue_slice_hi_r34 (by omega), hv_c1,
      (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).c1h]
  have hs0_sl1a : regValue (W4_Toom4_Square.slice I.r0Hi 62 125) s0.basis = cv_r0Hi y0r / 2 ^ 62 := by
    rw [regValue_slice_hi_r34 (by omega), hv_r0]; rfl
  have ho1 := addGidney_spec (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none (some k1)
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC1a w; have := W4_Toom4_Square.count_slice_le I.r0Hi 62 125 w; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 w
      simp only [W4_Toom4_Sem.optL_none, W4_Toom4_Sem.optL_some, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) (by rw [hsl1b_l, ha62.1]) s0 m1 hcs62_0
  obtain ⟨s1, hs1e⟩ : ∃ z, run p1 m1 s0 = z := ⟨_, rfl⟩; rw [hs1e] at ho1 ⊢; clear hs1e
  have ho1_fr : ∀ q, q ∉ W4_Toom4_Square.slice I.c1Hi 0 63 ++ [k1] → s1.basis q = s0.basis q := fun q hq =>
    ho1.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none, W4_Toom4_Sem.optL_some] using hq)
  have ho1_fr_c1 : ∀ q, q ∉ I.c1Hi ++ [k1] → s1.basis q = s0.basis q := fun q hq =>
    ho1_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [List.count_append]; omega) hq)
  have hs1_c1_lo : regValue (W4_Toom4_Square.slice I.c1Hi 0 63) s1.basis = cv_k1 y0r y1 % 2 ^ 63 := by
    rw [ho1.2.1, hsl1b_l, hs0_c1_lo, hs0_sl1a, optVal_none, Nat.add_zero]; exact hm1.1
  have hs1_c1_hi : regValue (W4_Toom4_Square.slice I.c1Hi 63 128) s1.basis = ((2 * y0r + 1) * y1) / 2 ^ 63 := by
    have hc1_eq_sp : W4_Toom4_Square.slice I.c1Hi 0 63 ++ W4_Toom4_Square.slice I.c1Hi 63 128 = I.c1Hi := by
      simp only [W4_Toom4_Square.slice, List.drop_zero]; rw [show 128 - 63 = (I.c1Hi.drop 63).length by simp [hc1_l], List.take_length]
      exact List.take_append_drop 63 I.c1Hi
    rw [regValue_congr (W4_Toom4_Square.slice I.c1Hi 63 128) _ _ (fun w hw => ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd
      (fun u => by
        have := hIw u; have := hC1 u
        have hsp : (W4_Toom4_Square.slice I.c1Hi 0 63).count u + (W4_Toom4_Square.slice I.c1Hi 63 128).count u = I.c1Hi.count u := by
          rw [← List.count_append, hc1_eq_sp]
        simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hs0_c1_hi]
  have hs1_c1 : regValue I.c1Hi s1.basis = cv_k1 y0r y1 % 2 ^ 63 + 2 ^ 63 * (((2 * y0r + 1) * y1) / 2 ^ 63) := by
    rw [W4_Toom4_Sem7a.regValue_split_63 I.c1Hi hc1_l s1.basis, hs1_c1_lo, hs1_c1_hi]
  have hs1_k1 : s1.basis k1 = decide (2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62) := by
    rw [ho1.2.2.1 k1 rfl, hk1_0, Bool.false_xor, hsl1b_l, hs0_c1_lo, hs0_sl1a, optVal_none, Nat.add_zero]
  have hs1_p1_0 : AllZero pool1 s1.basis :=
    (hpool0.sub pool1 fun w => by have := hC1 w; omega).of_frame ho1_fr_c1
      (fun w hw => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC1 u; simp only [List.count_append]; omega) hw)
  have hs1_c2 : regValue I.c2 s1.basis = c2Of (2 * y0r + 1) y1 y2 :=
    (regValue_congr I.c2 _ _ (fun w hw => ho1_fr_c1 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC1 u; simp only [List.count_append]; omega) hw))).trans hv_c2
  -- Step 2
  have ho2 := addKBC_spec (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 (some k1) none pool1
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC1 w; have := W4_Toom4_Square.count_slice_le I.c1Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_some, W4_Toom4_Sem.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega)) s1 m2 hs1_p1_0
  rw [h2] at ho2; dsimp only at ho2
  obtain ⟨s2, hs2e⟩ : ∃ z, run p2 m2 s1 = z := ⟨_, rfl⟩; rw [hs2e] at ho2 ⊢; clear hs2e
  have ho2_fr : ∀ q, q ∉ I.c2 ++ keptWires kc2 → s2.basis q = s1.basis q := fun q hq =>
    ho2.2.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have hs2_c2 : regValue I.c2 s2.basis = cv_k2 y0r y1 y2 := by
    rw [ho2.2.1, hs1_c1_hi, hs1_c2, hc2_l, optBit_some, hs1_k1, Nat.add_assoc, hm1.2]
    exact Nat.mod_eq_of_lt hk2_lt
  have hs2_b2 : AddKbcKept (((2 * y0r + 1) * y1) / 2 ^ 63) (c2Of (2 * y0r + 1) y1 y2)
      (decide (2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62)) kc2 s2.basis := by
    simpa only [hs1_c1_hi, hs1_c2, optBit_some, hs1_k1] using ho2.2.2.2.1
  have hs2_p2_0 : AllZero pool2 s2.basis :=
    (hs1_p1_0.sub pool2 fun w => by have := hC1 w; have := hC2 w; omega).of_frame ho2_fr
      (fun w hw => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC2 u; simp only [List.count_append]; omega) hw)
  have hs2_c3 : regValue I.c3 s2.basis = c3Of (2 * y0r + 1) y1 y2 y3 :=
    (regValue_congr I.c3 _ _ (fun w hw => (ho2_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC2 u; simp only [List.count_append]; omega) hw)).trans
      (ho1_fr_c1 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC1 u; simp only [List.count_append]; omega) hw)))).trans hv_c3
  -- Step 3
  have ho3 := addKBC_spec (W4_Toom4_Square.slice I.c2 64 130) I.c3 none none pool2
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC2 w; have := W4_Toom4_Square.count_slice_le I.c2 64 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega)) s2 m3 hs2_p2_0
  rw [h3] at ho3; dsimp only at ho3
  obtain ⟨s3, hs3e⟩ : ∃ z, run p3 m3 s2 = z := ⟨_, rfl⟩; rw [hs3e] at ho3 ⊢; clear hs3e
  have ho3_fr : ∀ q, q ∉ I.c3 ++ keptWires kc3 → s3.basis q = s2.basis q := fun q hq =>
    ho3.2.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have hs2_sl3 : regValue (W4_Toom4_Square.slice I.c2 64 130) s2.basis = cv_k2 y0r y1 y2 / 2 ^ 64 := by
    rw [regValue_slice_hi_r34 (by omega), hs2_c2]
  have hs3_c3 : regValue I.c3 s3.basis = cv_k3 y0r y1 y2 y3 := by
    rw [ho3.2.1, hs2_sl3, hs2_c3, hc3_l, optBit_none, Bool.toNat_false, Nat.add_zero]
    exact Nat.mod_eq_of_lt hk3_lt
  have hs3_b3 : AddKbcKept (cv_k2 y0r y1 y2 / 2 ^ 64) (c3Of (2 * y0r + 1) y1 y2 y3) false kc3 s3.basis := by
    simpa only [hs2_sl3, hs2_c3, optBit_none] using ho3.2.2.2.1
  have hs3_p3_0 : AllZero pool3 s3.basis :=
    (hs2_p2_0.sub pool3 fun w => by have := hC2 w; have := hC3 w; omega).of_frame ho3_fr
      (fun w hw => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC3 u; simp only [List.count_append]; omega) hw)
  have hs3_c4 : regValue I.c4 s3.basis = ivR34_nc4_131 y1 y2 y3 :=
    (regValue_congr I.c4 _ _ (fun w hw => ((ho3_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC3 u; simp only [List.count_append]; omega) hw)).trans
      (ho2_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC2 u; simp only [List.count_append]; omega) hw))).trans
      (ho1_fr_c1 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC1 u; simp only [List.count_append]; omega) hw)))).trans hv_c4
  -- Step 4: rsubKBC (W4_Toom4_Square.slice I.c3 64 130) I.c4 pool3
  have ho4 := rsubKBC_spec (W4_Toom4_Square.slice I.c3 64 130) I.c4 pool3
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC3 w; have := W4_Toom4_Square.count_slice_le I.c3 64 130 w; simp only [List.count_append] at *; omega)
    (by omega) (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega)) s3 m4 hs3_p3_0
  rw [h4] at ho4; dsimp only at ho4
  obtain ⟨s4, hs4e⟩ : ∃ z, run p4 m4 s3 = z := ⟨_, rfl⟩; rw [hs4e] at ho4 ⊢; clear hs4e
  have ho4_fr : ∀ q, q ∉ I.c4 ++ keptWires kc4 → s4.basis q = s3.basis q := ho4.2.2.2.2.2.2
  have hs3_sl4 : regValue (W4_Toom4_Square.slice I.c3 64 130) s3.basis = cv_k3 y0r y1 y2 y3 / 2 ^ 64 := by
    rw [regValue_slice_hi_r34 (by omega), hs3_c3]
  have hs4_c4_131 : regValue I.c4 s4.basis = cv_k4 y0r y1 y2 y3 := by
    rw [ho4.2.1, hs3_sl4, hs3_c4, hc4_l]
    have hdef : cv_k4 y0r y1 y2 y3 = cv_k3 y0r y1 y2 y3 / 2 ^ 64 + iv_c4 y1 y2 y3 := by
      unfold cv_k4 iv_c4; exact Nat.add_comm _ _
    have hc4_lt : iv_c4 y1 y2 y3 < 2 ^ 130 := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).l12
    unfold ivR34_nc4_131; omega
  have hs4_c4_130 : regValue c4_130 s4.basis = cv_k4 y0r y1 y2 y3 := by
    have hc4_def : c4_130 = I.c4.take 130 := by unfold shrinkTop at hshe; simp [hc4_l] at hshe; exact hshe.1.symm
    rw [hc4_def, regValue_take_eq, hs4_c4_131]; exact Nat.mod_eq_of_lt hk4_lt
  have hs4_top_0 : ∀ w ∈ (I.c4.drop 130), s4.basis w = false := by
    have hdrop_v : regValue (I.c4.drop 130) s4.basis = 0 := by
      rw [regValue_drop_eq, hs4_c4_131]; exact Nat.div_eq_of_lt hk4_lt
    exact (allZero_iff_regValue_zero (I.c4.drop 130) s4.basis).mpr hdrop_v
  have hs4_b4 : RsubKbcKept (cv_k3 y0r y1 y2 y3 / 2 ^ 64) (ivR34_nc4_131 y1 y2 y3) kc4 s4.basis := by
    simpa only [hs3_sl4, hs3_c4] using ho4.2.2.1
  have hs4_p4_0 : AllZero pool4 s4.basis :=
    (hs3_p3_0.sub pool4 fun w => by have := hC3 w; have := h4p.2.2.count_eq (a := w); simp only [List.count_append] at *; omega).of_frame ho4_fr
      (fun w hw => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hC3 u; have := h4p.2.2.count_eq (a := u); simp only [List.count_append] at *; omega) hw)
  have hs4_p4a_0 : AllZero pool4a s4.basis := fun w hw => by
    have hmem : w ∈ I.c4.drop 130 ∨ w ∈ pool4 := by
      have : pool4a = (I.c4.drop 130).reverse ++ pool4 := by unfold shrinkTop at hshe; simp [release, hc4_l] at hshe; exact hshe.2.symm
      rw [this] at hw; simpa using hw
    rcases hmem with hd | hp
    · exact hs4_top_0 w hd
    · exact hs4_p4_0 w hp
  -- Block B: p5 ++ [.CX y3_0 c6_0] ++ p6
  obtain ⟨m5, mCX, m6, hrunB⟩ := run_append3 p5 [.CX y3_0 c6_0] p6 mB s4; rw [hrunB]; clear hrunB
  have h40 : ∀ q, q ∉ I.c1Hi ++ I.c2 ++ I.c3 ++ I.c4 ++ [k1] ++ keptWires kc2 ++ keptWires kc3 ++ keptWires kc4 →
      s4.basis q = s0.basis q := fun q hq => by
    rw [ho4_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq),
      ho3_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq),
      ho2_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq),
      ho1_fr_c1 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)]
  have hC4_tot : ∀ w, [k1].count w + (keptWires kc2).count w + (keptWires kc3).count w +
      (keptWires kc4).count w + pool4.count w = pool.count w := fun w => by
    have := hC3 w; have := h4p.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have hs4_c5 : regValue I.c5Hi s4.basis = y2 * y3 :=
    (regValue_congr I.c5Hi _ _ (fun w hw => h40 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC4_tot u; simp only [List.count_append]; omega) hw))).trans
      (hv_c5.trans (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).c5h)
  -- Step 5
  have ho5 := addKBC_spec (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi none none pool4a
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hC4a w; have := W4_Toom4_Square.count_slice_le c4_130 65 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega)) s4 m5 hs4_p4a_0
  rw [h5] at ho5; dsimp only at ho5
  obtain ⟨s5, hs5e⟩ : ∃ z, run p5 m5 s4 = z := ⟨_, rfl⟩; rw [hs5e] at ho5 ⊢; clear hs5e
  have ho5_fr : ∀ q, q ∉ I.c5Hi ++ keptWires kc5 → s5.basis q = s4.basis q := fun q hq =>
    ho5.2.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have hs4_sl5 : regValue (W4_Toom4_Square.slice c4_130 65 130) s4.basis = cv_k4 y0r y1 y2 y3 / 2 ^ 65 := by
    rw [regValue_slice_hi_r34 (by omega), hs4_c4_130]
  have hs5_c5 : regValue I.c5Hi s5.basis = cv_k5 y0r y1 y2 y3 := by
    rw [ho5.2.1, hs4_sl5, hs4_c5, hc5_l, optBit_none, Bool.toNat_false, Nat.add_zero]
    exact Nat.mod_eq_of_lt hk5_lt
  have hs5_b5 : AddKbcKept (cv_k4 y0r y1 y2 y3 / 2 ^ 65) (y2 * y3) false kc5 s5.basis := by
    simpa only [hs4_sl5, hs4_c5, optBit_none] using ho5.2.2.2.1
  have hs5_p5_0 : AllZero pool5 s5.basis :=
    (hs4_p4a_0.sub pool5 fun w => by have := h5p.2.count_eq (a := w); simp only [List.count_append] at *; omega).of_frame ho5_fr
      (fun w hw => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hC4a u; have := h5p.2.count_eq (a := u); simp only [List.count_append] at *; omega) hw)
  have hs5_c6_0 : s5.basis c6_0 = false := hs5_p5_0.mem_of_count (by have := ha6.2.2.count_eq (a := c6_0); simp at this; omega)
  have hs5_c6_1 : s5.basis c6_1 = false := hs5_p5_0.mem_of_count (by have := ha6.2.2.count_eq (a := c6_1); simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at this; omega)
  have hs5_p6_0 : AllZero pool6 s5.basis := hs5_p5_0.sub pool6 fun w => by have := ha6.2.2.count_eq (a := w); simp only [List.count_cons] at this; omega
  have hs5_y3_0 : (s5.basis y3_0).toNat = y3 % 2 := by
    rw [ho5_fr y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hCa u; simp only [List.count_append]; omega) (by simp : y3_0 ∈ [y3_0])),
      h40 y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC4_tot u; simp only [List.count_append]; omega) (by simp : y3_0 ∈ [y3_0])), hy3_0]
  have hs5_r6 : regValue I.r6Hi s5.basis = (y3 * y3) / 4 :=
    (regValue_congr I.r6Hi _ _ (fun w hw => (ho5_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hCa u; simp only [List.count_append]; omega) hw)).trans
      (h40 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC4_tot u; simp only [List.count_append]; omega) hw)))).trans hv_r6
  -- Step CX + Step 6
  have hcx := run_CX_spec_r34 y3_0 c6_0 s5 mCX
  obtain ⟨s5b, hs5be⟩ : ∃ z, run [.CX y3_0 c6_0] mCX s5 = z := ⟨_, rfl⟩; rw [hs5be] at hcx ⊢; clear hs5be
  have hc6_ne : c6_1 ≠ c6_0 := by
    have hnd2 : [c6_0, c6_1].Nodup := nodup_of_count_le_local hnd fun u => by have := hIw u; have := hCa u; simp only [List.count_append]; omega
    rw [List.nodup_cons] at hnd2; intro he; exact hnd2.1 (by simp [he])
  have hs5b_c6_0 : (s5b.basis c6_0).toNat = y3 % 2 := by rw [hcx.2.1, hs5_c6_0, Bool.false_xor, hs5_y3_0]
  have hs5b_c6_1 : s5b.basis c6_1 = false := by rw [hcx.2.2 c6_1 hc6_ne, hs5_c6_1]
  have hs5b_r6 : regValue I.r6Hi s5b.basis = (y3 * y3) / 4 :=
    (regValue_congr I.r6Hi _ _ (fun w hw => hcx.2.2 w (ne_of_nodup_count_r34 hnd (fun u => by have := hIw u; have := hCa u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hs5_r6
  have hs5b_c6 : regValue c6 s5b.basis = c6Of y3 := regValue_r6_full hy3 hs5b_c6_0 hs5b_c6_1 hs5b_r6
  have hs5b_p6_0 : AllZero pool6 s5b.basis := fun w hw => by
    rw [hcx.2.2 w (ne_of_nodup_count_r34 hnd (fun u => by have := hIw u; have := hCa u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw)]; exact hs5_p6_0 w hw
  have hs5b_c5 : regValue I.c5Hi s5b.basis = cv_k5 y0r y1 y2 y3 :=
    (regValue_congr I.c5Hi _ _ (fun w hw => hcx.2.2 w (ne_of_nodup_count_r34 hnd (fun u => by have := hIw u; have := hCa u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hs5_c5
  have ho6 := addKBC_spec (W4_Toom4_Square.slice I.c5Hi 63 128) c6 none none pool6
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCa w; have := W4_Toom4_Square.count_slice_le I.c5Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_none, c6, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) (le_kbcCap_of_le_two_mul (by omega)) s5b m6 hs5b_p6_0
  rw [h6] at ho6; dsimp only at ho6
  obtain ⟨s6, hs6e⟩ : ∃ z, run p6 m6 s5b = z := ⟨_, rfl⟩; rw [hs6e] at ho6 ⊢; clear hs6e
  have ho6_fr : ∀ q, q ∉ c6 ++ keptWires kc6 → s6.basis q = s5b.basis q := fun q hq =>
    ho6.2.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have hs5b_sl6 : regValue (W4_Toom4_Square.slice I.c5Hi 63 128) s5b.basis = cv_k5 y0r y1 y2 y3 / 2 ^ 63 := by
    rw [regValue_slice_hi_r34 (by omega), hs5b_c5]
  have hs6_c6 : regValue c6 s6.basis = cv_k6 y0r y1 y2 y3 := by
    rw [ho6.2.1, hs5b_sl6, hs5b_c6, hc6_l, optBit_none, Bool.toNat_false, Nat.add_zero]
    exact Nat.mod_eq_of_lt hk6_lt
  have hs6_b6 : AddKbcKept (cv_k5 y0r y1 y2 y3 / 2 ^ 63) (c6Of y3) false kc6 s6.basis := by
    simpa only [hs5b_sl6, hs5b_c6, optBit_none] using ho6.2.2.2.1
  have hs6_p7_0 : AllZero pool7 s6.basis :=
    (hs5b_p6_0.sub pool7 fun w => by have := h6p.2.count_eq (a := w); simp only [List.count_append] at *; omega).of_frame ho6_fr
      (fun w hw => W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)
  -- Frame helpers
  have h65 : ∀ q, q ∉ c6 ++ keptWires kc6 → s6.basis q = s5.basis q := fun q hq =>
    (ho6_fr q hq).trans (hcx.2.2 q (fun he => hq (by simp [c6, he])))
  have h64 : ∀ q, q ∉ I.c5Hi ++ c6 ++ keptWires kc5 ++ keptWires kc6 → s6.basis q = s4.basis q := fun q hq =>
    (h65 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)).trans
    (ho5_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq))
  have h63 : ∀ q, q ∉ I.c4 → q ∉ I.c5Hi ++ c6 ++ keptWires kc4 ++ keptWires kc5 ++ keptWires kc6 → s6.basis q = s3.basis q := fun q hqc4 hq =>
    (h64 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)).trans
    (ho4_fr q (by simp only [List.mem_append, not_or]; exact ⟨hqc4, fun hm => hq (by simp [hm])⟩))
  have h62 : ∀ q, q ∉ I.c4 → q ∉ I.c3 ++ I.c5Hi ++ c6 ++ keptWires kc3 ++ keptWires kc4 ++ keptWires kc5 ++ keptWires kc6 → s6.basis q = s2.basis q := fun q hqc4 hq =>
    (h63 q hqc4 (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)).trans
    (ho3_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq))
  have h61 : ∀ q, q ∉ I.c4 → q ∉ I.c2 ++ I.c3 ++ I.c5Hi ++ c6 ++ keptWires kc2 ++ keptWires kc3 ++ keptWires kc4 ++ keptWires kc5 ++ keptWires kc6 → s6.basis q = s1.basis q := fun q hqc4 hq =>
    (h62 q hqc4 (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)).trans
    (ho2_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq))
  have hfr_all : ∀ q, q ∉ W4_Toom4_Sem7a.interpRegsWires I ++ pool → s6.basis q = s0.basis q := fun q hq =>
    (h64 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
    (h40 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by have := hIw u; have := hC4_tot u; simp only [List.count_append]; omega) hq))
  refine ⟨hc4_130_l, trivial, hp7_ge, (by simpa only [List.append_assoc] using hPermAll),
    by rw [ho6.1, hcx.1, ho5.1, ho4.1, ho3.1, ho2.1, ho1.1], ?_, hs6_p7_0, ⟨av, havRel, hLay, ?_⟩, hfr_all⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hs6_c6⟩
    · exact (regValue_congr I.r0Hi _ _ (fun w hw => h61 w
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; simp only [List.count_append]; omega) hw)
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans
        ((regValue_congr I.r0Hi _ _ (fun w hw => ho1_fr_c1 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC1 u; simp only [List.count_append]; omega) hw))).trans hv_r0)
    · exact (regValue_congr I.c1Hi _ _ (fun w hw => h61 w
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; simp only [List.count_append]; omega) hw)
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hs1_c1
    · exact (regValue_congr I.c2 _ _ (fun w hw => h62 w
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; simp only [List.count_append]; omega) hw)
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hs2_c2
    · exact (regValue_congr I.c3 _ _ (fun w hw => h63 w
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; simp only [List.count_append]; omega) hw)
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hs3_c3
    · exact (regValue_congr c4_130 _ _ (fun w hw => h64 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; have := hsh.2.2.count_eq (a := u); simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hs4_c4_130
    · exact (regValue_congr I.c5Hi _ _ (fun w hw => h65 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hs5_c5
  · exact ⟨
      (h61 k1
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC4_tot u; simp only [List.count_append]; omega) (by simp : k1 ∈ [k1]))
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [c6, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : k1 ∈ [k1]))).trans hs1_k1,
      hs2_b2.congr (fun w hw => h62 w
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC4_tot u; simp only [C, List.count_append]; omega) hw)
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [C, c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
      hs3_b3.congr (fun w hw => h63 w
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC4_tot u; simp only [C, List.count_append]; omega) hw)
        (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [C, c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
      hs4_b4.congr (fun w hw => h64 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [C, c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
      hs5_b5.congr (fun w hw => h65 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have := hIw u; have := hC6 u; simp only [C, c6, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
      hs6_b6⟩

theorem toom4CascadeRevR34_spec (y3_0 : Wire) (I : InterpRegs) (c4_130 : List Wire)
    (C : CascadeState) (pool : Pool)
    (hnd : ([y3_0] ++ W4_Toom4_Sem7a.interpRegsWires { I with c4 := c4_130 } ++ cascadeExtraWires C ++ pool).Nodup)
    (hI : W4_Toom4_Sem7a.InterpRegsLen { I with c4 := c4_130 })
    (hc6_eq : C.c6 = C.c6_0 :: C.c6_1 :: I.r6Hi)
    (av : CascadeAv) (havRel : CascadeAvRelR34 C pool.length av) (hLay : CascadeLayoutsR34 C av)
    (y0r y1 y2 y3 : Nat) (hy0r : y0r < 2 ^ 63) (hy1 : y1 < 2 ^ 64) (hy2 : y2 < 2 ^ 64) (hy3 : y3 < 2 ^ 64)
    (s0 : State) (m : List Bool)
    (hy3_0 : (s0.basis y3_0).toNat = y3 % 2)
    (hCv : CascadeValues y0r y1 y2 y3 { I with c4 := c4_130 } C s0.basis)
    (hKb : CascadeKeptBitsR34 y0r y1 y2 y3 C s0.basis)
    (hpool0 : AllZero pool s0.basis) :
    let res := toom4CascadeRevR34 y3_0 I c4_130 C pool
    let c4_131 := res.2.1
    let p43 := res.2.2
    let out := run res.1 m s0
    c4_131.length = 131 ∧
    List.Perm (c4_131 ++ p43) (c4_130 ++ cascadeExtraWires C ++ pool) ∧
    out.phase = s0.phase ∧
    InterpValuesR34 y0r y1 y2 y3 { I with c4 := c4_131 } out.basis ∧
    AllZero p43 out.basis ∧
    ∀ q, q ∉ W4_Toom4_Sem7a.interpRegsWires { I with c4 := c4_130 } ++ cascadeExtraWires C ++ pool → out.basis q = s0.basis q := by
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  dsimp only at hr0_l hc1_l hc2_l hc3_l hc4_l hc5_l hr6_l
  have hc6_l : C.c6.length = 128 := by rw [hc6_eq]; simp [hr6_l]
  have hIw : ∀ w, (W4_Toom4_Sem7a.interpRegsWires { I with c4 := c4_130 }).count w =
      I.r0Hi.count w + I.c1Hi.count w + I.c2.count w + I.c3.count w + c4_130.count w + I.c5Hi.count w + I.r6Hi.count w := fun w => by
    simp only [W4_Toom4_Sem7a.interpRegsWires, List.count_append]
  have hCw : ∀ w, (cascadeExtraWires C).count w =
      [C.c6_0, C.c6_1].count w + [C.k1].count w + (keptWires C.kc2).count w +
      (keptWires C.kc3).count w + (keptWires C.kc4).count w + (keptWires C.kc5).count w +
      (keptWires C.kc6).count w := fun w => by
    simp only [cascadeExtraWires, List.count_append]
  have hsl1a_l : (W4_Toom4_Square.slice I.r0Hi 62 125).length = 63 := W4_Toom4_Square.slice_length_of_le I.r0Hi 62 125 (by omega)
  have hsl1b_l : (W4_Toom4_Square.slice I.c1Hi 0 63).length = 63 := W4_Toom4_Square.slice_length_of_le I.c1Hi 0 63 (by omega)
  have hsl2_l : (W4_Toom4_Square.slice I.c1Hi 63 128).length = 65 := W4_Toom4_Square.slice_length_of_le I.c1Hi 63 128 (by omega)
  have hsl3_l : (W4_Toom4_Square.slice I.c2 64 130).length = 66 := W4_Toom4_Square.slice_length_of_le I.c2 64 130 (by omega)
  have hsl4_l : (W4_Toom4_Square.slice I.c3 64 130).length = 66 := W4_Toom4_Square.slice_length_of_le I.c3 64 130 (by omega)
  have hsl5_l : (W4_Toom4_Square.slice c4_130 65 130).length = 65 := W4_Toom4_Square.slice_length_of_le c4_130 65 130 (by omega)
  have hsl6_l : (W4_Toom4_Square.slice I.c5Hi 63 128).length = 65 := W4_Toom4_Square.slice_length_of_le I.c5Hi 63 128 (by omega)
  have hp0_l : pool.length = av.a6 := havRel.hEnd
  unfold toom4CascadeRevR34
  dsimp (config := { etaStruct := .none }) only
  -- Peel pool perms
  have h6p := addKBCRev_pool_perm (W4_Toom4_Square.slice I.c5Hi 63 128) C.c6 C.kc6 none none pool
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := W4_Toom4_Square.count_slice_le I.c5Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_none, hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) av.a6 (by rw [hc6_l]; exact hLay.l6) (by omega)
  rcases h6 : addKBCRev (W4_Toom4_Square.slice I.c5Hi 63 128) C.c6 C.kc6 none none pool with ⟨p6, pool1⟩
  rw [h6] at h6p; dsimp (config := { etaStruct := .none }) only at h6p ⊢
  have hp1_l : pool1.length = C.kc6.length + av.a6 := by have := perm_len_rev_r34 h6p; omega
  have hrp := release_perm [C.c6_0, C.c6_1] pool1
  obtain ⟨pool2, hr⟩ : ∃ z, release [C.c6_0, C.c6_1] pool1 = z := ⟨_, rfl⟩; rw [hr] at hrp ⊢
  have hp2_l : pool2.length = av.a5 := by have := hrp.1; have := havRel.h6; simp at *; omega
  have hR6 : ∀ w, pool2.count w = [C.c6_0, C.c6_1].count w + (keptWires C.kc6).count w + pool.count w := fun w => by
    have := h6p.count_eq (a := w); have := hrp.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have h5p := addKBCRev_pool_perm (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi C.kc5 none none pool2
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR6 w; have := W4_Toom4_Square.count_slice_le c4_130 65 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) av.a5 (by rw [hc5_l]; exact hLay.l5) (by omega)
  rcases h5 : addKBCRev (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi C.kc5 none none pool2 with ⟨p5, pool3⟩
  rw [h5] at h5p; dsimp (config := { etaStruct := .none }) only at h5p ⊢
  have hp3_l : pool3.length = av.a4 + 1 := by have := perm_len_rev_r34 h5p; have := havRel.h5; omega
  have hR5 : ∀ w, pool3.count w = [C.c6_0, C.c6_1].count w + (keptWires C.kc5).count w + (keptWires C.kc6).count w + pool.count w := fun w => by
    have := hR6 w; have := h5p.count_eq (a := w); simp only [List.count_append] at *; omega
  have hgp := grow_perm c4_130 1 pool3 (by omega)
  rcases hg : grow c4_130 1 pool3 with ⟨c4_131, pool3a⟩
  rw [hg] at hgp; dsimp (config := { etaStruct := .none }) only at hgp ⊢
  have hc4_131_l : c4_131.length = 131 := by omega
  have hp3a_l : pool3a.length = av.a4 := by omega
  have hR5a : ∀ w, c4_131.count w + pool3a.count w = c4_130.count w + [C.c6_0, C.c6_1].count w +
      (keptWires C.kc5).count w + (keptWires C.kc6).count w + pool.count w := fun w => by
    have := hR5 w; have := hgp.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have h4p := rsubKBCRev_pool_perm (W4_Toom4_Square.slice I.c3 64 130) c4_131 C.kc4 pool3a
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR5a w; have := W4_Toom4_Square.count_slice_le I.c3 64 130 w
      simp only [List.count_append] at *; omega)
    (by omega) (by omega) (av.a4 - 1) (by rw [hc4_131_l]; exact hLay.l4) (by have := havRel.h4_pos; omega)
  rcases h4 : rsubKBCRev (W4_Toom4_Square.slice I.c3 64 130) c4_131 C.kc4 pool3a with ⟨p4, pool4⟩
  rw [h4] at h4p; dsimp (config := { etaStruct := .none }) only at h4p ⊢
  have hp4_l : pool4.length = av.a3 := by have := perm_len_rev_r34 h4p; have := havRel.h4; omega
  have hR4 : ∀ w, c4_131.count w + pool4.count w = c4_130.count w + [C.c6_0, C.c6_1].count w +
      (keptWires C.kc4).count w + (keptWires C.kc5).count w + (keptWires C.kc6).count w + pool.count w := fun w => by
    have := hR5a w; have := h4p.count_eq (a := w); simp only [List.count_append] at *; omega
  have h3p := addKBCRev_pool_perm (W4_Toom4_Square.slice I.c2 64 130) I.c3 C.kc3 none none pool4
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR4 w; have := W4_Toom4_Square.count_slice_le I.c2 64 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) av.a3 (by rw [hc3_l]; exact hLay.l3) (by omega)
  rcases h3 : addKBCRev (W4_Toom4_Square.slice I.c2 64 130) I.c3 C.kc3 none none pool4 with ⟨p3, pool5⟩
  rw [h3] at h3p; dsimp (config := { etaStruct := .none }) only at h3p ⊢
  have hp5_l : pool5.length = av.a2 := by have := perm_len_rev_r34 h3p; have := havRel.h3; omega
  have hR3 : ∀ w, c4_131.count w + pool5.count w = c4_130.count w + [C.c6_0, C.c6_1].count w +
      (keptWires C.kc3).count w + (keptWires C.kc4).count w + (keptWires C.kc5).count w +
      (keptWires C.kc6).count w + pool.count w := fun w => by
    have := hR4 w; have := h3p.count_eq (a := w); simp only [List.count_append] at *; omega
  have h2p := addKBCRev_pool_perm (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 C.kc2 (some C.k1) none pool5
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR3 w; have := W4_Toom4_Square.count_slice_le I.c1Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_some, W4_Toom4_Sem.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) av.a2 (by rw [hc2_l]; exact hLay.l2) (by omega)
  rcases h2 : addKBCRev (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 C.kc2 (some C.k1) none pool5 with ⟨p2, pool6⟩
  rw [h2] at h2p; dsimp (config := { etaStruct := .none }) only at h2p ⊢
  have hp6_l : pool6.length = av.a1 := by have := perm_len_rev_r34 h2p; have := havRel.h2; omega
  have hR2 : ∀ w, c4_131.count w + pool6.count w = c4_130.count w + [C.c6_0, C.c6_1].count w +
      (keptWires C.kc2).count w + (keptWires C.kc3).count w + (keptWires C.kc4).count w +
      (keptWires C.kc5).count w + (keptWires C.kc6).count w + pool.count w := fun w => by
    have := hR3 w; have := h2p.count_eq (a := w); simp only [List.count_append] at *; omega
  have ha62 := alloc_perm 62 pool6 (by have := havRel.h1_ge; omega)
  rcases h1a : alloc 62 pool6 with ⟨cs62, pool6a⟩; rw [h1a] at ha62; dsimp (config := { etaStruct := .none }) only at ha62 ⊢; clear h1a
  have hrel62 := release_perm cs62 pool6a
  have hrelk1 := release1_perm C.k1 (release cs62 pool6a)
  have hPermAll : List.Perm (c4_131 ++ release1 C.k1 (release cs62 pool6a)) (c4_130 ++ cascadeExtraWires C ++ pool) :=
    W4_Toom4_Sem7a.perm_of_count_eq fun w => by
      have := hR2 w; have := ha62.2.2.count_eq (a := w); have := hrel62.2.count_eq (a := w)
      have := hrelk1.2.count_eq (a := w); have := hCw w
      simp only [List.count_append, List.count_cons, List.count_nil] at *; omega
  -- Now trace `run`
  obtain ⟨hv_r0, hv_c1, hv_c2, hv_c3, hv_c4, hv_c5, hv_c6⟩ := hCv
  obtain ⟨hk1_lt, hk2_lt, hk3_lt, hk4_lt, hk5_lt, hk6_lt⟩ := cascade_bounds_r34 hy0r hy1 hy2 hy3
  have hm1 : (((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62) % 2 ^ 63 = cv_k1 y0r y1 % 2 ^ 63 ∧
      ((2 * y0r + 1) * y1) / 2 ^ 63 + (decide (2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62)).toNat =
        cv_k1 y0r y1 / 2 ^ 63 := by
    unfold cv_k1
    have hq := Nat.div_add_mod ((2 * y0r + 1) * y1) (2 ^ 63)
    have hlt : cv_r0Hi y0r / 2 ^ 62 < 2 ^ 63 := by
      unfold cv_r0Hi
      have hsq : y0r * y0r + y0r < 2 ^ 126 := by
        have h1 : y0r + 1 ≤ 2 ^ 63 := Nat.succ_le_of_lt hy0r
        calc y0r * y0r + y0r = y0r * (y0r + 1) := by ring
          _ < 2 ^ 63 * 2 ^ 63 := Nat.mul_lt_mul_of_lt_of_le hy0r h1 (by norm_num)
          _ = 2 ^ 126 := by norm_num
      have hdiv : (y0r * y0r + y0r) / 2 < 2 ^ 125 := by omega
      omega
    by_cases hc : 2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62
    · simp only [decide_eq_true hc, Bool.toNat_true]; constructor <;> omega
    · simp only [decide_eq_false hc, Bool.toNat_false]; constructor <;> omega
  simp only [List.append_assoc]
  obtain ⟨mA, mB, hrAB⟩ := run_append2 (p6 ++ [.CX y3_0 C.c6_0] ++ p5 ++ p4) (p3 ++ p2 ++ subGidneyCout0T (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none C.k1) m s0
  rw [show p6 ++ ([.CX y3_0 C.c6_0] ++ (p5 ++ (p4 ++ (p3 ++ (p2 ++ subGidneyCout0T (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none C.k1))))) =
      (p6 ++ [.CX y3_0 C.c6_0] ++ p5 ++ p4) ++ (p3 ++ p2 ++ subGidneyCout0T (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none C.k1) by simp [List.append_assoc]]
  rw [hrAB]; clear hrAB
  obtain ⟨m6CX5, m4, hr4⟩ := run_append2 (p6 ++ [.CX y3_0 C.c6_0] ++ p5) p4 mA s0; rw [hr4]; clear hr4
  obtain ⟨m6, mCX, m5, hr5⟩ := run_append3 p6 [.CX y3_0 C.c6_0] p5 m6CX5 s0; rw [hr5]; clear hr5
  obtain ⟨m3, m2, m1, hr1⟩ := run_append3 p3 p2 (subGidneyCout0T (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none C.k1) mB (run p4 m4 (run p5 m5 (run [.CX y3_0 C.c6_0] mCX (run p6 m6 s0)))); rw [hr1]; clear hr1
  -- Step 6 rev
  have ho6 := addKBCRev_spec (W4_Toom4_Square.slice I.c5Hi 63 128) C.c6 C.kc6 none none pool
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := W4_Toom4_Square.count_slice_le I.c5Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_none, hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) av.a6 (by rw [hc6_l]; exact hLay.l6) (by omega)
    (cv_k5 y0r y1 y2 y3 / 2 ^ 63) (c6Of y3) false (by rw [hc6_l]; exact (leaf_r6_props y3 hy3).1)
    s0 m6 hpool0 (by rw [regValue_slice_hi_r34 (by omega), hv_c5])
    (by rw [hc6_l, Bool.toNat_false, Nat.add_zero, hv_c6]
        exact (Nat.mod_eq_of_lt hk6_lt).symm)
    rfl hKb.b6
  rw [h6] at ho6; dsimp only at ho6
  obtain ⟨s1, hs1e⟩ : ∃ z, run p6 m6 s0 = z := ⟨_, rfl⟩; rw [hs1e] at ho6 ⊢; clear hs1e
  have ho6_fr : ∀ q, q ∉ C.c6 ++ keptWires C.kc6 → s1.basis q = s0.basis q := fun q hq =>
    ho6.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have hs1_c6 : regValue C.c6 s1.basis = c6Of y3 := ho6.2.1
  have hs1_y3_0 : (s1.basis y3_0).toNat = y3 % 2 := by
    rw [ho6_fr y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : y3_0 ∈ [y3_0])), hy3_0]
  have hs1_r6 : regValue I.r6Hi s1.basis = (y3 * y3) / 4 := by
    have hsplit : regValue C.c6 s1.basis = (s1.basis C.c6_0).toNat + 2 * (s1.basis C.c6_1).toNat + 4 * regValue I.r6Hi s1.basis := by
      rw [hc6_eq, regValue_cons_eq, regValue_cons_eq]; ring
    have heq : (s1.basis C.c6_0).toNat + 2 * (s1.basis C.c6_1).toNat + 4 * regValue I.r6Hi s1.basis = y3 * y3 := by
      simpa [c6Of] using hsplit.symm.trans hs1_c6
    obtain ⟨_, _, hr6_m2, hr6_d2m2, _⟩ := leaf_r6_props y3 hy3
    have hlt0 : (s1.basis C.c6_0).toNat < 2 := by cases s1.basis C.c6_0 <;> decide
    have hlt1 : (s1.basis C.c6_1).toNat < 2 := by cases s1.basis C.c6_1 <;> decide
    omega
  have hcx := run_CX_spec_r34 y3_0 C.c6_0 s1 mCX
  obtain ⟨s1b, hs1be⟩ : ∃ z, run [.CX y3_0 C.c6_0] mCX s1 = z := ⟨_, rfl⟩; rw [hs1be] at hcx ⊢; clear hs1be
  have hbit_c6 : s1.basis C.c6_0 = s1.basis y3_0 ∧ s1.basis C.c6_1 = false := by
    have hsplit : regValue C.c6 s1.basis = (s1.basis C.c6_0).toNat + 2 * (s1.basis C.c6_1).toNat + 4 * regValue I.r6Hi s1.basis := by
      rw [hc6_eq, regValue_cons_eq, regValue_cons_eq]; ring
    have heq : (s1.basis C.c6_0).toNat + 2 * (s1.basis C.c6_1).toNat + 4 * regValue I.r6Hi s1.basis = y3 * y3 := by
      simpa [c6Of] using hsplit.symm.trans hs1_c6
    obtain ⟨_, _, hr6_m2, hr6_d2m2, _⟩ := leaf_r6_props y3 hy3
    have hlt0 : (s1.basis C.c6_0).toNat < 2 := by cases s1.basis C.c6_0 <;> decide
    have hlt1 : (s1.basis C.c6_1).toNat < 2 := by cases s1.basis C.c6_1 <;> decide
    have h0 : (s1.basis C.c6_0).toNat = (s1.basis y3_0).toNat := by rw [hs1_y3_0]; omega
    have h1 : (s1.basis C.c6_1).toNat = 0 := by omega
    exact ⟨by cases h_a : s1.basis C.c6_0 <;> cases h_b : s1.basis y3_0 <;> simp [h_a, h_b] at h0 ⊢,
      by cases h_a : s1.basis C.c6_1 <;> simp [h_a] at h1 ⊢⟩
  have hs1b_c6_0 : s1b.basis C.c6_0 = false := by rw [hcx.2.1, hbit_c6.1, Bool.xor_self]
  have hc6_ne : C.c6_1 ≠ C.c6_0 := by
    have hnd2 : [C.c6_0, C.c6_1].Nodup := nodup_of_count_le_local hnd fun u => by have := hCw u; simp only [List.count_append]; omega
    rw [List.nodup_cons] at hnd2; intro he; exact hnd2.1 (by simp [he])
  have hs1b_c6_1 : s1b.basis C.c6_1 = false := by rw [hcx.2.2 C.c6_1 hc6_ne, hbit_c6.2]
  have h1b0 : ∀ q, q ∉ C.c6 ++ keptWires C.kc6 → s1b.basis q = s0.basis q := fun q hq =>
    (hcx.2.2 q (fun he => hq (by simp [hc6_eq, he]))).trans (ho6_fr q hq)
  have hs1b_p2_0 : AllZero pool2 s1b.basis := fun w hw => by
    have hmem := hrp.2.subset hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (rfl | rfl) | hp1
    · exact hs1b_c6_0
    · exact hs1b_c6_1
    · rw [hcx.2.2 w (ne_of_nodup_count_r34 hnd (fun u => by
        have := hCw u; have := h6p.count_eq (a := u); simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hp1)]
      have hmk := h6p.subset hp1
      simp only [List.mem_append] at hmk
      rcases hmk with hk | hp
      · exact ho6.2.2.2.1 w hk
      · rw [ho6_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hp)]
        exact hpool0 w hp
  -- Step 5 rev
  have ho5 := addKBCRev_spec (W4_Toom4_Square.slice c4_130 65 130) I.c5Hi C.kc5 none none pool2
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR6 w; have := W4_Toom4_Square.count_slice_le c4_130 65 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) av.a5 (by rw [hc5_l]; exact hLay.l5) (by omega)
    (cv_k4 y0r y1 y2 y3 / 2 ^ 65) (y2 * y3) false
    (by rw [hc5_l]; calc y2 * y3 < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt hy2 hy3
      _ = 2 ^ 128 := by norm_num)
    s1b m5 hs1b_p2_0
    (by rw [regValue_slice_hi_r34 (by omega), regValue_congr c4_130 _ _ (fun w hw => h1b0 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hv_c4])
    (by rw [hc5_l, Bool.toNat_false, Nat.add_zero, regValue_congr I.c5Hi _ _ (fun w hw => h1b0 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hv_c5]; exact (Nat.mod_eq_of_lt hk5_lt).symm)
    rfl (hKb.b5.congr (fun w hw => h1b0 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)))
  rw [h5] at ho5; dsimp only at ho5
  obtain ⟨s2, hs2e⟩ : ∃ z, run p5 m5 s1b = z := ⟨_, rfl⟩; rw [hs2e] at ho5 ⊢; clear hs2e
  have ho5_fr : ∀ q, q ∉ I.c5Hi ++ keptWires C.kc5 → s2.basis q = s1b.basis q := fun q hq =>
    ho5.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have h20 : ∀ q, q ∉ I.c5Hi ++ C.c6 ++ keptWires C.kc5 ++ keptWires C.kc6 → s2.basis q = s0.basis q := fun q hq =>
    (ho5_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)).trans
    (h1b0 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq))
  have hs2_p3_0 : AllZero pool3 s2.basis := fun w hw => by
    have hm := h5p.subset hw; simp only [List.mem_append] at hm
    rcases hm with hk | hp
    · exact ho5.2.2.2.1 w hk
    · rw [ho5_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR6 u; simp only [List.count_append] at *; omega) hp)]
      exact hs1b_p2_0 w hp
  have hs2_c4_131 : regValue c4_131 s2.basis = cv_k4 y0r y1 y2 y3 := by
    have hgw : c4_131 = c4_130 ++ (alloc 1 pool3).1 := by unfold grow at hg; simp at hg; exact hg.1.symm
    have htop0 : AllZero (alloc 1 pool3).1 s2.basis :=
      hs2_p3_0.sub _ fun w => by have := (alloc_perm 1 pool3 (by omega)).2.2.count_eq (a := w); simp only [List.count_append] at *; omega
    rw [hgw, regValue_append_eq, (allZero_iff_regValue_zero _ _).mp htop0, Nat.mul_zero, Nat.add_zero,
      regValue_congr c4_130 _ _ (fun w hw => h20 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hv_c4]
  have hs2_p3a_0 : AllZero pool3a s2.basis :=
    hs2_p3_0.sub pool3a fun w => by
      have hpa : pool3a = (alloc 1 pool3).2 := by unfold grow at hg; simp at hg; exact hg.2.symm
      have := (alloc_perm 1 pool3 (by omega)).2.2.count_eq (a := w)
      rw [hpa]; simp only [List.count_append] at this; omega
  -- Step 4 rev: rsubKBCRev (W4_Toom4_Square.slice I.c3 64 130) c4_131 C.kc4 pool3a
  have hnc4_lt : ivR34_nc4_131 y1 y2 y3 < 2 ^ 131 := by unfold ivR34_nc4_131; omega
  have ho4 := rsubKBCRev_spec (W4_Toom4_Square.slice I.c3 64 130) c4_131 C.kc4 pool3a
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR5a w; have := W4_Toom4_Square.count_slice_le I.c3 64 130 w
      simp only [List.count_append] at *; omega)
    (by omega) (by omega) (av.a4 - 1) (by rw [hc4_131_l]; exact hLay.l4) (by have := havRel.h4_pos; omega)
    (cv_k3 y0r y1 y2 y3 / 2 ^ 64) (ivR34_nc4_131 y1 y2 y3) (by rw [hc4_131_l]; exact hnc4_lt)
    s2 m4 hs2_p3a_0
    (by rw [regValue_slice_hi_r34 (by omega), regValue_congr I.c3 _ _ (fun w hw => h20 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hv_c3])
    (by rw [hc4_131_l, hs2_c4_131]
        have hdef : cv_k4 y0r y1 y2 y3 = cv_k3 y0r y1 y2 y3 / 2 ^ 64 + iv_c4 y1 y2 y3 := by
          unfold cv_k4 iv_c4; exact Nat.add_comm _ _
        have hc4_lt : iv_c4 y1 y2 y3 < 2 ^ 130 := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).l12
        unfold ivR34_nc4_131; omega)
    (hKb.b4.congr (fun w hw => h20 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)))
  rw [h4] at ho4; dsimp only at ho4
  obtain ⟨s3, hs3e⟩ : ∃ z, run p4 m4 s2 = z := ⟨_, rfl⟩; rw [hs3e] at ho4 ⊢; clear hs3e
  have ho4_fr : ∀ q, q ∉ c4_131 ++ keptWires C.kc4 → s3.basis q = s2.basis q := ho4.2.2.2.2
  have hs3_c4_top : s3.basis ((c4_131.drop 130).headD 0) = decide (0 < iv_c4 y1 y2 y3) := by
    have hbit := congrArg (fun x => x / 2 ^ 130) ho4.2.1
    dsimp only at hbit
    rw [← regValue_drop_eq c4_131 130 s3.basis] at hbit
    have hd1 : (c4_131.drop 130).length = 1 := by simp [hc4_131_l]
    have hrc : regValue (c4_131.drop 130) s3.basis = (s3.basis ((c4_131.drop 130).headD 0)).toNat := by
      rcases he : c4_131.drop 130 with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp [he] at hd1 ⊢; cases s3.basis a <;> rfl
    rw [hrc] at hbit
    have hc4_lt : iv_c4 y1 y2 y3 < 2 ^ 130 := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).l12
    unfold ivR34_nc4_131 at hbit
    by_cases hpos : 0 < iv_c4 y1 y2 y3
    · rw [decide_eq_true hpos]
      have hmod : (2 ^ 131 - iv_c4 y1 y2 y3) % 2 ^ 131 = 2 ^ 131 - iv_c4 y1 y2 y3 := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hbit
      have hdiv1 : (2 ^ 131 - iv_c4 y1 y2 y3) / 2 ^ 130 = 1 := by
        have hlo : 1 ≤ (2 ^ 131 - iv_c4 y1 y2 y3) / 2 ^ 130 := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
        have hhi : (2 ^ 131 - iv_c4 y1 y2 y3) / 2 ^ 130 < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      rw [hdiv1] at hbit
      cases hb : s3.basis ((c4_131.drop 130).headD 0)
      · rw [hb] at hbit; simp at hbit
      · rfl
    · rw [decide_eq_false hpos]
      have hz : iv_c4 y1 y2 y3 = 0 := by omega
      rw [hz] at hbit
      simp only [Nat.sub_zero, Nat.mod_self, Nat.zero_div] at hbit
      cases hb : s3.basis ((c4_131.drop 130).headD 0)
      · rfl
      · rw [hb] at hbit; simp at hbit
  have hs3_p4_0 : AllZero pool4 s3.basis := fun w hw => by
    have hm := h4p.subset hw; simp only [List.mem_append] at hm
    rcases hm with hk | hp
    · exact ho4.2.2.1 w hk
    · rw [ho4_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR5a u; simp only [List.count_append] at *; omega) hp)]
      exact hs2_p3a_0 w hp
  have h30 : ∀ q, q ∉ c4_130 ++ I.c5Hi ++ C.c6 ++ keptWires C.kc4 ++ keptWires C.kc5 ++ keptWires C.kc6 ++ pool → s3.basis q = s0.basis q := fun q hq =>
    (ho4_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by have := hR5a u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)).trans
    (h20 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq))
  -- Step 3 rev
  have ho3 := addKBCRev_spec (W4_Toom4_Square.slice I.c2 64 130) I.c3 C.kc3 none none pool4
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR4 w; have := W4_Toom4_Square.count_slice_le I.c2 64 130 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_nil] at *; omega)
    (by omega) (by omega) av.a3 (by rw [hc3_l]; exact hLay.l3) (by omega)
    (cv_k2 y0r y1 y2 / 2 ^ 64) (c3Of (2 * y0r + 1) y1 y2 y3) false (by rw [hc3_l]; unfold cv_k3 at hk3_lt; omega)
    s3 m3 hs3_p4_0
    (by rw [regValue_slice_hi_r34 (by omega), regValue_congr I.c2 _ _ (fun w hw => h30 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hv_c2])
    (by rw [hc3_l, Bool.toNat_false, Nat.add_zero, regValue_congr I.c3 _ _ (fun w hw => h30 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hv_c3]; exact (Nat.mod_eq_of_lt hk3_lt).symm)
    rfl (hKb.b3.congr (fun w hw => h30 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)))
  rw [h3] at ho3; dsimp only at ho3
  obtain ⟨s4, hs4e⟩ : ∃ z, run p3 m3 s3 = z := ⟨_, rfl⟩; rw [hs4e] at ho3 ⊢; clear hs4e
  have ho3_fr : ∀ q, q ∉ I.c3 ++ keptWires C.kc3 → s4.basis q = s3.basis q := fun q hq =>
    ho3.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have hs4_p5_0 : AllZero pool5 s4.basis := fun w hw => by
    have hm := h3p.subset hw; simp only [List.mem_append] at hm
    rcases hm with hk | hp
    · exact ho3.2.2.2.1 w hk
    · rw [ho3_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR4 u; simp only [List.count_append] at *; omega) hp)]
      exact hs3_p4_0 w hp
  have h40 : ∀ q, q ∉ I.c3 ++ c4_130 ++ I.c5Hi ++ C.c6 ++ keptWires C.kc3 ++ keptWires C.kc4 ++ keptWires C.kc5 ++ keptWires C.kc6 ++ pool → s4.basis q = s0.basis q := fun q hq =>
    (ho3_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)).trans
    (h30 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq))
  -- Step 2 rev
  have ho2 := addKBCRev_spec (W4_Toom4_Square.slice I.c1Hi 63 128) I.c2 C.kc2 (some C.k1) none pool5
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR3 w; have := W4_Toom4_Square.count_slice_le I.c1Hi 63 128 w
      simp only [W4_Toom4_Sem.optL_some, W4_Toom4_Sem.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) av.a2 (by rw [hc2_l]; exact hLay.l2) (by omega)
    (((2 * y0r + 1) * y1) / 2 ^ 63) (c2Of (2 * y0r + 1) y1 y2)
    (decide (2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62))
    (by rw [hc2_l]; unfold cv_k2 at hk2_lt; omega)
    s4 m2 hs4_p5_0
    (by rw [regValue_slice_hi_r34 (by omega), regValue_congr I.c1Hi _ _ (fun w hw => h40 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)), hv_c1, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.zero_add])
    (by rw [hc2_l, regValue_congr I.c2 _ _ (fun w hw => h40 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
          hv_c2, Nat.add_assoc, hm1.2]
        exact (Nat.mod_eq_of_lt hk2_lt).symm)
    (by rw [optBit_some, h40 C.k1 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : C.k1 ∈ [C.k1])), hKb.b1])
    (hKb.b2.congr (fun w hw => h40 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)))
  rw [h2] at ho2; dsimp only at ho2
  obtain ⟨s5, hs5e⟩ : ∃ z, run p2 m2 s4 = z := ⟨_, rfl⟩; rw [hs5e] at ho2 ⊢; clear hs5e
  have ho2_fr : ∀ q, q ∉ I.c2 ++ keptWires C.kc2 → s5.basis q = s4.basis q := fun q hq =>
    ho2.2.2.2.2.2 q (by simpa [W4_Toom4_Sem.optL_some, W4_Toom4_Sem.optL_none] using hq)
  have hs5_p6_0 : AllZero pool6 s5.basis := fun w hw => by
    have hm := h2p.subset hw; simp only [List.mem_append] at hm
    rcases hm with hk | hp
    · exact ho2.2.2.2.1 w hk
    · rw [ho2_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR3 u; simp only [List.count_append] at *; omega) hp)]
      exact hs4_p5_0 w hp
  have h50 : ∀ q, q ∉ I.c2 ++ I.c3 ++ c4_130 ++ I.c5Hi ++ C.c6 ++ keptWires C.kc2 ++ keptWires C.kc3 ++ keptWires C.kc4 ++ keptWires C.kc5 ++ keptWires C.kc6 ++ pool → s5.basis q = s0.basis q := fun q hq =>
    (ho2_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq)).trans
    (h40 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by simp only [List.count_append]; omega) hq))
  -- Step 1 rev: subGidneyCout0T
  have hcs62_0 : AllZero cs62 s5.basis := hs5_p6_0.sub cs62 fun w => by have := ha62.2.2.count_eq (a := w); simp only [List.count_append] at *; omega
  have hr0_div_lt : cv_r0Hi y0r / 2 ^ 62 < 2 ^ 63 := by
    unfold cv_r0Hi
    have hsq : y0r * y0r + y0r < 2 ^ 126 := by
      have h1 : y0r + 1 ≤ 2 ^ 63 := Nat.succ_le_of_lt hy0r
      calc y0r * y0r + y0r = y0r * (y0r + 1) := by ring
        _ < 2 ^ 63 * 2 ^ 63 := Nat.mul_lt_mul_of_lt_of_le hy0r h1 (by norm_num)
        _ = 2 ^ 126 := by norm_num
    omega
  have hs5_sl1a : regValue (W4_Toom4_Square.slice I.r0Hi 62 125) s5.basis = cv_r0Hi y0r / 2 ^ 62 := by
    rw [regValue_congr (W4_Toom4_Square.slice I.r0Hi 62 125) _ _ (fun w hw => h50 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; have := W4_Toom4_Square.count_slice_le I.r0Hi 62 125 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
      regValue_slice_hi_r34 (by omega), hv_r0]
  have hs5_c1_lo : regValue (W4_Toom4_Square.slice I.c1Hi 0 63) s5.basis = (((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62) % 2 ^ 63 := by
    rw [regValue_congr (W4_Toom4_Square.slice I.c1Hi 0 63) _ _ (fun w hw => h50 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
      regValue_slice_eq, Nat.pow_zero, Nat.div_one, Nat.sub_zero, hv_c1, Nat.add_mul_mod_self_left, Nat.mod_mod_of_dvd _ (dvd_refl _), ← hm1.1]
  have hs5_k1_cond : s5.basis C.k1 =
      decide (regValue (W4_Toom4_Square.slice I.c1Hi 0 63) s5.basis < regValue (W4_Toom4_Square.slice I.r0Hi 62 125) s5.basis + optVal none s5.basis) := by
    rw [h50 C.k1 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have := hIw u; have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : C.k1 ∈ [C.k1])), hKb.b1,
      hs5_c1_lo, hs5_sl1a, optVal_none, Nat.add_zero]
    by_cases hc : 2 ^ 63 ≤ ((2 * y0r + 1) * y1) % 2 ^ 63 + cv_r0Hi y0r / 2 ^ 62
    · rw [decide_eq_true hc, decide_eq_true (by omega)]
    · rw [decide_eq_false hc, decide_eq_false (by omega)]
  have ho1 := subGidneyCout0T_spec (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none C.k1
    (nodup_of_count_le_local hnd fun w => by
      have := hIw w; have := hCw w; have := hR2 w; have := ha62.2.2.count_eq (a := w)
      have := W4_Toom4_Square.count_slice_le I.r0Hi 62 125 w; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 w
      simp only [W4_Toom4_Sem.optL_none, List.count_append, List.count_cons, List.count_nil] at *; omega)
    (by omega) (by omega) (by rw [hsl1b_l, ha62.1]) s5 m1 hcs62_0 hs5_k1_cond
  obtain ⟨s6, hs6e⟩ : ∃ z, run (subGidneyCout0T (W4_Toom4_Square.slice I.r0Hi 62 125) (W4_Toom4_Square.slice I.c1Hi 0 63) cs62 none C.k1) m1 s5 = z := ⟨_, rfl⟩
  rw [hs6e] at ho1 ⊢; clear hs6e
  have ho1_fr : ∀ q, q ∉ W4_Toom4_Square.slice I.c1Hi 0 63 ++ [C.k1] → s6.basis q = s5.basis q := fun q hq =>
    ho1.2.2.2 q (by simpa [W4_Toom4_Sem.optL_none] using hq)
  have hc1_eq_sp : W4_Toom4_Square.slice I.c1Hi 0 63 ++ W4_Toom4_Square.slice I.c1Hi 63 128 = I.c1Hi := by
    simp only [W4_Toom4_Square.slice, List.drop_zero]; rw [show 128 - 63 = (I.c1Hi.drop 63).length by simp [hc1_l], List.take_length]
    exact List.take_append_drop 63 I.c1Hi
  have h60 : ∀ q, q ∉ W4_Toom4_Square.slice I.c1Hi 0 63 ++ I.c2 ++ I.c3 ++ c4_130 ++ I.c5Hi ++ I.r6Hi ++ cascadeExtraWires C ++ pool → s6.basis q = s0.basis q := fun q hq =>
    (ho1_fr q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by have := hCw u; simp only [List.count_append]; omega) hq)).trans
    (h50 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by have := hCw u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hq))
  have hs6_p43_0 : AllZero (release1 C.k1 (release cs62 pool6a)) s6.basis := fun w hw => by
    have hm := (hrelk1.2.trans (hrel62.2.cons C.k1)).subset hw
    simp only [List.mem_cons, List.mem_append] at hm
    rcases hm with rfl | hcs | hp6a
    · exact ho1.2.2.1
    · rw [ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR2 u; have := ha62.2.2.count_eq (a := u); have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u
        simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hcs)]
      exact hcs62_0 w hcs
    · rw [ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR2 u; have := ha62.2.2.count_eq (a := u); have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u
        simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hp6a)]
      exact hs5_p6_0 w (ha62.2.2.subset (List.mem_append_right _ hp6a))
  have hs6_c1_lo : regValue (W4_Toom4_Square.slice I.c1Hi 0 63) s6.basis = ((2 * y0r + 1) * y1) % 2 ^ 63 := by
    rw [ho1.2.1, hsl1b_l, hs5_c1_lo, hs5_sl1a, optVal_none, Nat.add_zero]
    omega
  have hs6_c1 : regValue I.c1Hi s6.basis = iv_c1 y0r y1 / 2 := by
    rw [W4_Toom4_Sem7a.regValue_split_63 I.c1Hi hc1_l s6.basis, hs6_c1_lo,
      regValue_congr (W4_Toom4_Square.slice I.c1Hi 63 128) _ _ (fun w hw => h60 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u
        have hsp : (W4_Toom4_Square.slice I.c1Hi 0 63).count u + (W4_Toom4_Square.slice I.c1Hi 63 128).count u = I.c1Hi.count u := by rw [← List.count_append, hc1_eq_sp]
        simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)),
      regValue_slice_hi_r34 (by omega), hv_c1, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.zero_add]
    have hc1h := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).c1h
    rw [hc1h]; omega
  refine ⟨hc4_131_l, (by simpa only [List.append_assoc] using hPermAll), by rw [ho1.1, ho2.1, ho3.1, ho4.1, ho5.1, hcx.1, ho6.1], ?_, hs6_p43_0, fun q hq => ?_⟩
  · refine ⟨?_, hs6_c1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (regValue_congr I.r0Hi _ _ (fun w hw => h60 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans hv_r0
    · exact (regValue_congr I.c2 _ _ (fun w hw => ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))).trans ho2.2.1
    · exact (regValue_congr I.c3 _ _ (fun w hw => (ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR2 u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        (ho2_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR3 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)))).trans ho3.2.1
    · exact (regValue_congr c4_131 _ _ (fun w hw => (ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR2 u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        ((ho2_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR3 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        (ho3_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR4 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw))))).trans ho4.2.1
    · rw [(ho1_fr _ (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR2 u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; have := W4_Toom4_Square.count_drop_headD_le (l := c4_131) (k := 130) (by omega) u
        simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : (c4_131.drop 130).headD 0 ∈ [(c4_131.drop 130).headD 0]))),
        (ho2_fr _ (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR3 u; have := W4_Toom4_Square.count_drop_headD_le (l := c4_131) (k := 130) (by omega) u
          simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : (c4_131.drop 130).headD 0 ∈ [(c4_131.drop 130).headD 0]))),
        (ho3_fr _ (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR4 u; have := W4_Toom4_Square.count_drop_headD_le (l := c4_131) (k := 130) (by omega) u
          simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) (by simp : (c4_131.drop 130).headD 0 ∈ [(c4_131.drop 130).headD 0]))), hs3_c4_top]
    · exact (regValue_congr I.c5Hi _ _ (fun w hw => (ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR2 u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        ((ho2_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR3 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        ((ho3_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR4 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        (ho4_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR5a u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)))))).trans
        (by rw [ho5.2.1]; have := (W4_Toom4_L2.interpL2_arith y0r y1 y2 y3 hy0r hy1 hy2 hy3).c5h; omega)
    · exact (regValue_congr I.r6Hi _ _ (fun w hw => (ho1_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
        have := hIw u; have := hCw u; have := hR2 u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        ((ho2_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR3 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        ((ho3_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR4 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        ((ho4_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR5a u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        ((ho5_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
          have := hIw u; have := hCw u; have := hR6 u; simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hw)).trans
        (hcx.2.2 w (ne_of_nodup_count_r34 hnd (fun u => by
          have := hIw u; have := hCw u; simp only [List.count_append, List.count_cons, List.count_nil] at *; omega) hw)))))))).trans hs1_r6
  · exact h60 q (W4_Toom4_Sem7a.not_mem_of_count_le (fun u => by
      have := hIw u; have := hCw u; have := hR2 u; have := W4_Toom4_Square.count_slice_le I.c1Hi 0 63 u
      simp only [hc6_eq, List.count_append, List.count_cons, List.count_nil] at *; omega) hq)

end CascadeR34Sem

end ECDSAAdd.Entrant.OptSquareR34

end Consolidated_OptSquareR34Part3



section Sym6Optimizer
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.Sym6Opt

open ECDSAAdd ECDSAAdd.Arithmetic

private theorem wb_self (b : BasisState) (q : Wire) (val : Bool) :
    writeBit b q val q = val := by
  simp [writeBit]

private theorem wb_ne {b : BasisState} {q w : Wire} (val : Bool) (h : w ≠ q) :
    writeBit b q val w = b w := by
  simp [writeBit, h]

private theorem gp_nil : GatePhysical [] :=
  fun _ h => nomatch h

private theorem gp_x (t : Wire) : GatePhysical [.X t] :=
  fun j hj => by simp at hj; subst hj; trivial

private theorem gp_cx {a t : Wire} (h : a ≠ t) : GatePhysical [.CX a t] :=
  fun j hj => by simp at hj; subst hj; exact h

private theorem gp_xnor {a b t : Wire} (ha : a ≠ t) (hb : b ≠ t) :
    GatePhysical [.X t, .CX a t, .CX b t] :=
  fun j hj => by
    simp at hj
    rcases hj with rfl | rfl | rfl
    · trivial
    · exact ha
    · exact hb

private theorem run_x_basis (t : Wire) (m : List Bool) (s : State) :
    (run [.X t] m s).basis = writeBit s.basis t (!s.basis t) := by
  cases s; rfl

private theorem run_cx_basis (a t : Wire) (m : List Bool) (s : State) :
    (run [.CX a t] m s).basis = writeBit s.basis t (s.basis t ^^ s.basis a) := by
  cases s; rfl

private theorem run_ccx_basis (a b t : Wire) (m : List Bool) (s : State) :
    (run [.CCX a b t] m s).basis = writeBit s.basis t (s.basis t ^^ (s.basis a && s.basis b)) := by
  cases s; rfl

inductive TTree where
  | leaf (b : Bool)
  | node (lo hi : TTree)
deriving DecidableEq, Repr

def TTree.eval (env : Nat → Bool) : List Nat → TTree → Bool
  | _,       .leaf b     => b
  | [],      .node lo _  => lo.eval env []
  | x :: xs, .node lo hi => if env x then hi.eval env xs else lo.eval env xs

def TTree.not : TTree → TTree
  | .leaf b     => .leaf (!b)
  | .node lo hi => .node lo.not hi.not

theorem TTree.eval_not (env : Nat → Bool) (vs : List Nat) (t : TTree) :
    t.not.eval env vs = !(t.eval env vs) := by
  induction t generalizing vs with
  | leaf b => rfl
  | node lo hi ihL ihH =>
    cases vs with
    | nil => exact ihL []
    | cons x xs =>
      simp only [TTree.not, TTree.eval]
      cases env x
      · exact ihL xs
      · exact ihH xs

def TTree.isConst (b : Bool) : TTree → Bool
  | .leaf c     => c == b
  | .node lo hi => lo.isConst b && hi.isConst b

theorem TTree.isConst_sound (env : Nat → Bool) (vs : List Nat) (t : TTree) (b : Bool)
    (h : t.isConst b = true) : t.eval env vs = b := by
  induction t generalizing vs with
  | leaf c =>
    simp only [TTree.isConst, beq_iff_eq] at h
    exact h
  | node lo hi ihL ihH =>
    simp only [TTree.isConst, Bool.and_eq_true] at h
    cases vs with
    | nil => exact ihL [] h.1
    | cons x xs =>
      simp only [TTree.eval]
      cases env x
      · exact ihL xs h.1
      · exact ihH xs h.2

def TTree.ofFun : List Nat → ((Nat → Bool) → Bool) → TTree
  | [],      f => .leaf (f (fun _ => false))
  | x :: xs, f =>
      .node (TTree.ofFun xs (fun e => f (fun y => if y = x then false else e y)))
            (TTree.ofFun xs (fun e => f (fun y => if y = x then true  else e y)))

theorem TTree.eval_ofFun (vs : List Nat) (f : (Nat → Bool) → Bool)
    (hf : ∀ e1 e2 : Nat → Bool, (∀ y ∈ vs, e1 y = e2 y) → f e1 = f e2)
    (env : Nat → Bool) :
    (TTree.ofFun vs f).eval env vs = f env := by
  induction vs generalizing f with
  | nil =>
    simp only [TTree.ofFun, TTree.eval]
    exact hf _ _ (fun _ h => nomatch h)
  | cons x xs ih =>
    simp only [TTree.ofFun, TTree.eval]
    cases hx : env x
    · rw [ih (fun e => f (fun y => if y = x then false else e y)) (fun e1 e2 he =>
        hf _ _ (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hys
          · simp
          · by_cases hyx : y = x
            · simp [hyx]
            · simp [hyx, he y hys]))]
      exact hf _ _ (fun y hy => by
        by_cases hyx : y = x
        · subst hyx; simp [hx]
        · simp [hyx])
    · rw [ih (fun e => f (fun y => if y = x then true else e y)) (fun e1 e2 he =>
        hf _ _ (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hys
          · simp
          · by_cases hyx : y = x
            · simp [hyx]
            · simp [hyx, he y hys]))]
      exact hf _ _ (fun y hy => by
        by_cases hyx : y = x
        · subst hyx; simp [hx]
        · simp [hyx])

theorem TTree.eval_congr {e1 e2 : Nat → Bool} (vs : List Nat) (t : TTree)
    (h : ∀ y ∈ vs, e1 y = e2 y) : t.eval e1 vs = t.eval e2 vs := by
  induction t generalizing vs with
  | leaf b => rfl
  | node lo hi ihL ihH =>
    cases vs with
    | nil => exact ihL [] (fun _ hm => nomatch hm)
    | cons x xs =>
      simp only [TTree.eval, h x List.mem_cons_self]
      cases e2 x
      · exact ihL xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      · exact ihH xs (fun y hy => h y (List.mem_cons_of_mem _ hy))

def eraseAt : Nat → List Nat → List Nat
  | _,     []      => []
  | 0,     _ :: xs => xs
  | i + 1, x :: xs => x :: eraseAt i xs

theorem eraseAt_nil (i : Nat) : eraseAt i [] = [] := by
  cases i <;> rfl

theorem mem_eraseAt {y : Nat} (i : Nat) (vs : List Nat) (h : y ∈ eraseAt i vs) : y ∈ vs := by
  induction vs generalizing i with
  | nil => rw [eraseAt_nil] at h; exact nomatch h
  | cons x xs ih =>
    cases i with
    | zero => exact List.mem_cons_of_mem _ h
    | succ j =>
      simp only [eraseAt] at h
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih j h')

def TTree.indepAt : Nat → TTree → Bool
  | _,     .leaf _     => true
  | 0,     .node lo hi => lo == hi
  | i + 1, .node lo hi => lo.indepAt i && hi.indepAt i

def TTree.dropAt : Nat → TTree → TTree
  | _,     .leaf b     => .leaf b
  | 0,     .node lo _  => lo
  | i + 1, .node lo hi => .node (lo.dropAt i) (hi.dropAt i)

theorem TTree.dropAt_sound (env : Nat → Bool) (i : Nat) (vs : List Nat) (t : TTree)
    (h : t.indepAt i = true) : (t.dropAt i).eval env (eraseAt i vs) = t.eval env vs := by
  induction t generalizing i vs with
  | leaf b =>
    cases i <;> rfl
  | node lo hi ihL ihH =>
    cases i with
    | zero =>
      simp only [TTree.indepAt, beq_iff_eq] at h
      subst h
      cases vs with
      | nil => rfl
      | cons x xs =>
        simp only [TTree.dropAt, eraseAt, TTree.eval]
        cases env x <;> rfl
    | succ j =>
      simp only [TTree.indepAt, Bool.and_eq_true] at h
      cases vs with
      | nil =>
        rw [eraseAt_nil]
        simp only [TTree.dropAt, TTree.eval]
        have h0 := ihL j [] h.1
        rwa [eraseAt_nil] at h0
      | cons x xs =>
        simp only [TTree.dropAt, eraseAt, TTree.eval]
        cases env x
        · exact ihL j xs h.1
        · exact ihH j xs h.2

def pruneLoop : Nat → List Nat → TTree → List Nat × TTree
  | 0,     vs, t => (vs, t)
  | k + 1, vs, t =>
      if t.indepAt k then pruneLoop k (eraseAt k vs) (t.dropAt k)
      else pruneLoop k vs t

theorem pruneLoop_sound (env : Nat → Bool) (k : Nat) (vs : List Nat) (t : TTree) :
    (pruneLoop k vs t).2.eval env (pruneLoop k vs t).1 = t.eval env vs ∧
    (∀ y ∈ (pruneLoop k vs t).1, y ∈ vs) := by
  induction k generalizing vs t with
  | zero => exact ⟨rfl, fun _ h => h⟩
  | succ k ih =>
    simp only [pruneLoop]
    by_cases h : t.indepAt k = true
    · simp only [h, ↓reduceIte]
      obtain ⟨he, hm⟩ := ih (eraseAt k vs) (t.dropAt k)
      exact ⟨he.trans (TTree.dropAt_sound env k vs t h), fun y hy => mem_eraseAt k vs (hm y hy)⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ih vs t

structure Val6 where
  vars : List Nat
  tree : TTree
deriving DecidableEq, Repr

def Val6.eval (env : Nat → Bool) (v : Val6) : Bool :=
  v.tree.eval env v.vars

def Val6.const (b : Bool) : Val6 := ⟨[], .leaf b⟩

def Val6.fresh (id : Nat) : Val6 := ⟨[id], .node (.leaf false) (.leaf true)⟩

def Val6.not (v : Val6) : Val6 := ⟨v.vars, v.tree.not⟩

def Val6.canon (v : Val6) : Val6 :=
  let (vs', t') := pruneLoop v.vars.length v.vars v.tree
  ⟨vs', t'⟩

theorem Val6.eval_const (env : Nat → Bool) (b : Bool) : (Val6.const b).eval env = b := rfl

theorem Val6.eval_fresh (env : Nat → Bool) (id : Nat) : (Val6.fresh id).eval env = env id := by
  simp only [Val6.fresh, Val6.eval, TTree.eval]
  cases env id <;> rfl

theorem Val6.eval_not (env : Nat → Bool) (v : Val6) : v.not.eval env = !(v.eval env) :=
  TTree.eval_not env v.vars v.tree

theorem Val6.eval_canon (env : Nat → Bool) (v : Val6) :
    v.canon.eval env = v.eval env ∧ (∀ y ∈ v.canon.vars, y ∈ v.vars) :=
  pruneLoop_sound env v.vars.length v.vars v.tree

theorem Val6.eval_congr {e1 e2 : Nat → Bool} (v : Val6)
    (h : ∀ y ∈ v.vars, e1 y = e2 y) : v.eval e1 = v.eval e2 :=
  TTree.eval_congr v.vars v.tree h

def mergeVarsAux : List Nat → List Nat → Option (List Nat)
  | acc, [] => if acc.length ≤ 6 then some acc else none
  | acc, y :: ys =>
      if acc.contains y then mergeVarsAux acc ys
      else
        let acc' := acc ++ [y]
        if acc'.length ≤ 6 then mergeVarsAux acc' ys else none

def mergeVars (v1 v2 : List Nat) : Option (List Nat) :=
  if v1.length ≤ 6 then mergeVarsAux v1 v2 else none

theorem mergeVarsAux_sub {acc ys res : List Nat} (h : mergeVarsAux acc ys = some res) :
    (∀ x ∈ acc, x ∈ res) ∧ (∀ y ∈ ys, y ∈ res) := by
  induction ys generalizing acc with
  | nil =>
    simp only [mergeVarsAux] at h
    split at h
    · injection h with h; subst h; exact ⟨fun _ hx => hx, fun _ hy => nomatch hy⟩
    · contradiction
  | cons y ys ih =>
    simp only [mergeVarsAux] at h
    by_cases hc : acc.contains y = true
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨h1, h2⟩ := ih h
      refine ⟨h1, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact h1 z (List.contains_iff_mem.mp hc)
      · exact h2 z hzs
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · obtain ⟨h1, h2⟩ := ih h
        refine ⟨fun x hx => h1 x (List.mem_append_left _ hx), fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact h1 z (List.mem_append_right _ (List.mem_singleton_self _))
        · exact h2 z hzs
      · contradiction

theorem mergeVars_sub {v1 v2 res : List Nat} (h : mergeVars v1 v2 = some res) :
    (∀ x ∈ v1, x ∈ res) ∧ (∀ y ∈ v2, y ∈ res) := by
  simp only [mergeVars] at h
  split at h
  · exact mergeVarsAux_sub h
  · contradiction

theorem mergeVarsAux_bound {acc ys vs : List Nat} {n : Nat}
    (hm : mergeVarsAux acc ys = some vs)
    (h1 : ∀ y ∈ acc, y < n) (h2 : ∀ y ∈ ys, y < n) : ∀ y ∈ vs, y < n := by
  induction ys generalizing acc with
  | nil =>
    simp only [mergeVarsAux] at hm
    split at hm
    · injection hm with hm; subst hm; exact h1
    · contradiction
  | cons z zs ih =>
    simp only [mergeVarsAux] at hm
    have hz : z < n := h2 z List.mem_cons_self
    have hzs : ∀ y ∈ zs, y < n := fun y hy => h2 y (List.mem_cons_of_mem _ hy)
    by_cases hc : acc.contains z = true
    · simp only [hc, ↓reduceIte] at hm
      exact ih hm h1 hzs
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hm
      split at hm
      · refine ih hm (fun y hy => ?_) hzs
        rcases List.mem_append.mp hy with ha | hsingle
        · exact h1 y ha
        · rw [List.mem_singleton.mp hsingle]; exact hz
      · contradiction

theorem mergeVars_bound {v1 v2 vs : List Nat} {n : Nat}
    (hm : mergeVars v1 v2 = some vs)
    (h1 : ∀ y ∈ v1, y < n) (h2 : ∀ y ∈ v2, y < n) : ∀ y ∈ vs, y < n := by
  simp only [mergeVars] at hm
  split at hm
  · exact mergeVarsAux_bound hm h1 h2
  · contradiction

def liftTree (v : Val6) (vs : List Nat) : TTree :=
  TTree.ofFun vs (fun e => v.eval e)

theorem eval_liftTree (v : Val6) (vs : List Nat) (hsub : ∀ x ∈ v.vars, x ∈ vs) (env : Nat → Bool) :
    (liftTree v vs).eval env vs = v.eval env :=
  TTree.eval_ofFun vs (fun e => v.eval e)
    (fun _ _ he => Val6.eval_congr v (fun y hy => he y (hsub y hy))) env

def xorTree (v1 v2 : Val6) (vs : List Nat) : TTree :=
  TTree.ofFun vs (fun e => v1.eval e ^^ v2.eval e)

theorem eval_xorTree (v1 v2 : Val6) (vs : List Nat)
    (h1 : ∀ x ∈ v1.vars, x ∈ vs) (h2 : ∀ x ∈ v2.vars, x ∈ vs) (env : Nat → Bool) :
    (xorTree v1 v2 vs).eval env vs = (v1.eval env ^^ v2.eval env) :=
  TTree.eval_ofFun vs (fun e => v1.eval e ^^ v2.eval e)
    (fun e1 e2 he => by
      dsimp only
      rw [Val6.eval_congr v1 (fun y hy => he y (h1 y hy)),
          Val6.eval_congr v2 (fun y hy => he y (h2 y hy))]) env

def andTree (v1 v2 : Val6) (vs : List Nat) : TTree :=
  TTree.ofFun vs (fun e => v1.eval e && v2.eval e)

theorem eval_andTree (v1 v2 : Val6) (vs : List Nat)
    (h1 : ∀ x ∈ v1.vars, x ∈ vs) (h2 : ∀ x ∈ v2.vars, x ∈ vs) (env : Nat → Bool) :
    (andTree v1 v2 vs).eval env vs = (v1.eval env && v2.eval env) :=
  TTree.eval_ofFun vs (fun e => v1.eval e && v2.eval e)
    (fun e1 e2 he => by
      dsimp only
      rw [Val6.eval_congr v1 (fun y hy => he y (h1 y hy)),
          Val6.eval_congr v2 (fun y hy => he y (h2 y hy))]) env

abbrev SymEnv := List (Wire × Val6)

def envLookup : SymEnv → Wire → Option Val6
  | [],            _ => none
  | (w, v) :: rest, q => if q == w then some v else envLookup rest q

def envSet : SymEnv → Wire → Val6 → SymEnv
  | [],            q, v => [(q, v)]
  | (w, u) :: rest, q, v => if q == w then (q, v) :: rest else (w, u) :: envSet rest q v

theorem envLookup_set_self (e : SymEnv) (q : Wire) (v : Val6) :
    envLookup (envSet e q v) q = some v := by
  induction e with
  | nil => simp [envSet, envLookup]
  | cons p rest ih =>
    rcases p with ⟨w, u⟩
    simp only [envSet]
    by_cases h : (q == w) = true
    · simp [h, envLookup]
    · simp [h, envLookup, ih]

theorem envLookup_set_ne (e : SymEnv) {q r : Wire} (v : Val6) (hne : r ≠ q) :
    envLookup (envSet e q v) r = envLookup e r := by
  have hbeq : (r == q) = false := beq_false_of_ne hne
  induction e with
  | nil => simp [envSet, envLookup, hbeq]
  | cons p rest ih =>
    rcases p with ⟨w, u⟩
    simp only [envSet]
    by_cases h : (q == w) = true
    · have hqw : q = w := beq_iff_eq.mp h
      subst hqw
      simp [envLookup, hbeq]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, envLookup]
      by_cases hrw : (r == w) = true
      · simp [hrw]
      · simp [hrw, ih]

def AllTracked (trk : Wire → Bool) (e : SymEnv) : Prop :=
  ∀ w v, envLookup e w = some v → trk w = true

theorem allTracked_set {trk : Wire → Bool} {e : SymEnv} {q : Wire} {v : Val6}
    (he : AllTracked trk e) (hq : trk q = true) : AllTracked trk (envSet e q v) := by
  intro w u hlu
  by_cases hwq : w = q
  · subst hwq; exact hq
  · rw [envLookup_set_ne e v hwq] at hlu
    exact he w u hlu

def EnvValid (trk : Wire → Bool) (nextId : Nat) (den : Nat → Bool) (e : SymEnv) (b : BasisState) : Prop :=
  AllTracked trk e ∧
  ∀ w v, envLookup e w = some v → (∀ y ∈ v.vars, y < nextId) ∧ v.eval den = b w

theorem envValid_write_untracked {trk : Wire → Bool} {nextId : Nat} {den : Nat → Bool} {e : SymEnv}
    {b : BasisState} {q : Wire} (hv : EnvValid trk nextId den e b) (hq : trk q = false) (val : Bool) :
    EnvValid trk nextId den e (writeBit b q val) := by
  refine ⟨hv.1, fun w v hlu => ?_⟩
  have hwq : w ≠ q := fun he => by subst he; rw [hv.1 w v hlu] at hq; contradiction
  obtain ⟨hbd, hev⟩ := hv.2 w v hlu
  exact ⟨hbd, hev.trans (wb_ne val hwq).symm⟩

theorem envValid_set_write {trk : Wire → Bool} {nextId : Nat} {den : Nat → Bool} {e : SymEnv}
    {b : BasisState} {q : Wire} {v : Val6} {val : Bool}
    (hv : EnvValid trk nextId den e b) (hq : trk q = true)
    (hvars : ∀ y ∈ v.vars, y < nextId) (heval : v.eval den = val) :
    EnvValid trk nextId den (envSet e q v) (writeBit b q val) := by
  refine ⟨allTracked_set hv.1 hq, fun w u hlu => ?_⟩
  by_cases hwq : w = q
  · subst hwq
    rw [envLookup_set_self] at hlu
    injection hlu with hlu; subst hlu
    exact ⟨hvars, heval.trans (wb_self b w val).symm⟩
  · rw [envLookup_set_ne e v hwq] at hlu
    obtain ⟨hbd, hev⟩ := hv.2 w u hlu
    exact ⟨hbd, hev.trans (wb_ne val hwq).symm⟩

theorem envValid_mint_write {trk : Wire → Bool} {nextId : Nat} {den : Nat → Bool} {e : SymEnv}
    {b : BasisState} {q : Wire} (hv : EnvValid trk nextId den e b) (hq : trk q = true) (val : Bool) :
    ∃ den' : Nat → Bool,
      (∀ y < nextId, den' y = den y) ∧
      den' nextId = val ∧
      EnvValid trk (nextId + 1) den' (envSet e q (Val6.fresh nextId)) (writeBit b q val) := by
  let den' : Nat → Bool := fun y => if y = nextId then val else den y
  have hpres : ∀ y < nextId, den' y = den y := fun y hy => by
    have hne : y ≠ nextId := Nat.ne_of_lt hy
    simp [den', hne]
  have hself : den' nextId = val := by simp [den']
  refine ⟨den', hpres, hself, allTracked_set hv.1 hq, fun w u hlu => ?_⟩
  by_cases hwq : w = q
  · subst hwq
    rw [envLookup_set_self] at hlu
    injection hlu with hlu; subst hlu
    refine ⟨fun y hy => by simp [Val6.fresh] at hy; omega, ?_⟩
    rw [Val6.eval_fresh, hself, wb_self]
  · rw [envLookup_set_ne e _ hwq] at hlu
    obtain ⟨hbd, hev⟩ := hv.2 w u hlu
    refine ⟨fun y hy => Nat.lt_succ_of_lt (hbd y hy), ?_⟩
    rw [Val6.eval_congr u (fun y hy => hpres y (hbd y hy)), hev, wb_ne val hwq]

theorem envValid_mint_set {trk : Wire → Bool} {nextId : Nat} {den : Nat → Bool} {e : SymEnv}
    {b : BasisState} {q : Wire} (hv : EnvValid trk nextId den e b) (hq : trk q = true) :
    ∃ den' : Nat → Bool,
      (∀ y < nextId, den' y = den y) ∧
      den' nextId = b q ∧
      EnvValid trk (nextId + 1) den' (envSet e q (Val6.fresh nextId)) b := by
  have hw : writeBit b q (b q) = b := by
    funext w; by_cases hwq : w = q
    · subst hwq; exact wb_self b w (b w)
    · exact wb_ne (b q) hwq
  obtain ⟨den', hp, hs, hv'⟩ := envValid_mint_write hv hq (b q)
  rw [hw] at hv'
  exact ⟨den', hp, hs, hv'⟩

def getOrMint (trk : Wire → Bool) (w : Wire) (e : SymEnv) (nextId : Nat) :
    Option Val6 × SymEnv × Nat :=
  if trk w then
    match envLookup e w with
    | some v => (some v, e, nextId)
    | none   =>
        let v := Val6.fresh nextId
        (some v, envSet e w v, nextId + 1)
  else
    (none, e, nextId)

theorem getOrMint_sound (trk : Wire → Bool) (w : Wire) (e : SymEnv) (nextId : Nat)
    (den : Nat → Bool) (b : BasisState) (hv : EnvValid trk nextId den e b) :
    let r := getOrMint trk w e nextId
    ∃ den' : Nat → Bool,
      (∀ y < nextId, den' y = den y) ∧
      nextId ≤ r.2.2 ∧
      EnvValid trk r.2.2 den' r.2.1 b ∧
      (∀ v, r.1 = some v → (∀ y ∈ v.vars, y < r.2.2) ∧ v.eval den' = b w) := by
  dsimp only [getOrMint]
  by_cases htw : trk w = true
  · rw [if_pos htw]
    cases hlu : envLookup e w with
    | some v =>
      dsimp only
      obtain ⟨hbd, hev⟩ := hv.2 w v hlu
      exact ⟨den, fun _ _ => rfl, Nat.le_refl _, hv, fun u hu => by injection hu with hu; subst hu; exact ⟨hbd, hev⟩⟩
    | none =>
      dsimp only
      obtain ⟨den', hpres, hself, hv'⟩ := envValid_mint_set hv htw
      refine ⟨den', hpres, Nat.le_succ _, hv', fun u hu => ?_⟩
      injection hu with hu; subst hu
      exact ⟨fun y hy => by simp [Val6.fresh] at hy; omega, (Val6.eval_fresh den' nextId).trans hself⟩
  · rw [if_neg htw]; dsimp only
    exact ⟨den, fun _ _ => rfl, Nat.le_refl _, hv, fun _ hu => nomatch hu⟩

def tryCutCCX (a b t : Wire) (ova ovb : Option Val6) :
    Option (Program × Nat × Nat × Option Val6) :=
  if a != t && b != t then
    match ova, ovb with
    | some va, some vb =>
        if va.tree.isConst false then some ([], 1, 0, some (Val6.const false))
        else if vb.tree.isConst false then some ([], 1, 0, some (Val6.const false))
        else if va.tree.isConst true then some ([.CX b t], 0, 0, some vb)
        else if vb.tree.isConst true then some ([.CX a t], 0, 0, some va)
        else
          match mergeVars va.vars vb.vars with
          | some vs =>
              let tAnd := andTree va vb vs
              let vProd := (Val6.mk vs tAnd).canon
              if tAnd.isConst false then some ([], 1, 0, some (Val6.const false))
              else if tAnd.isConst true then some ([.X t], 0, 0, some (Val6.const true))
              else if tAnd == liftTree va vs then some ([.CX a t], 0, 0, some va)
              else if tAnd == liftTree vb vs then some ([.CX b t], 0, 0, some vb)
              else if tAnd == (xorTree va vb vs).not then some ([.X t, .CX a t, .CX b t], 0, 2, some vProd)
              else none
          | none => none
    | some va, none =>
        if va.tree.isConst false then some ([], 1, 0, some (Val6.const false))
        else if va.tree.isConst true then some ([.CX b t], 0, 0, none)
        else none
    | none, some vb =>
        if vb.tree.isConst false then some ([], 1, 0, some (Val6.const false))
        else if vb.tree.isConst true then some ([.CX a t], 0, 0, none)
        else none
    | none, none => none
  else none

def andProdOpt (ova ovb : Option Val6) : Option Val6 :=
  match ova, ovb with
  | some va, some vb =>
      match mergeVars va.vars vb.vars with
      | some vs => some (Val6.mk vs (andTree va vb vs)).canon
      | none    => none
  | _, _ => none

private theorem ccx_eq_nil (a b t : Wire) (s : State) (m : List Bool)
    (h0 : (s.basis a && s.basis b) = false) :
    run [] m s = run [.CCX a b t] m s := by
  cases s with
  | mk ph bs =>
    dsimp only at h0
    simp only [run]
    congr 1; funext w
    by_cases hw : w = t
    · subst hw; rw [wb_self, h0, Bool.xor_false]
    · rw [wb_ne _ hw]

private theorem ccx_eq_x (a b t : Wire) (s : State) (m : List Bool)
    (h1 : (s.basis a && s.basis b) = true) :
    run [.X t] m s = run [.CCX a b t] m s := by
  cases s with
  | mk ph bs =>
    dsimp only at h1
    simp only [run]
    congr 1; funext w
    by_cases hw : w = t
    · subst hw; rw [wb_self, wb_self, h1, Bool.xor_true]
    · rw [wb_ne _ hw, wb_ne _ hw]

private theorem ccx_eq_cx_a (a b t : Wire) (s : State) (m : List Bool)
    (ha : (s.basis a && s.basis b) = s.basis a) :
    run [.CX a t] m s = run [.CCX a b t] m s := by
  cases s with
  | mk ph bs =>
    dsimp only at ha
    simp only [run]
    congr 1; funext w
    by_cases hw : w = t
    · subst hw; rw [wb_self, wb_self, ha]
    · rw [wb_ne _ hw, wb_ne _ hw]

private theorem ccx_eq_cx_b (a b t : Wire) (s : State) (m : List Bool)
    (hb : (s.basis a && s.basis b) = s.basis b) :
    run [.CX b t] m s = run [.CCX a b t] m s := by
  cases s with
  | mk ph bs =>
    dsimp only at hb
    simp only [run]
    congr 1; funext w
    by_cases hw : w = t
    · subst hw; rw [wb_self, wb_self, hb]
    · rw [wb_ne _ hw, wb_ne _ hw]

private theorem ccx_eq_xnor (a b t : Wire) (hat : a ≠ t) (hbt : b ≠ t) (s : State) (m : List Bool)
    (hx : (s.basis a && s.basis b) = !(s.basis a ^^ s.basis b)) :
    run [.X t, .CX a t, .CX b t] m s = run [.CCX a b t] m s := by
  cases s with
  | mk ph bs =>
    dsimp only at hx
    simp only [run]
    congr 1; funext w
    by_cases hw : w = t
    · subst hw
      rw [wb_self, wb_self, wb_self, wb_ne _ hat, wb_ne _ hbt, wb_ne _ hbt, wb_self, hx]
      cases bs w <;> cases bs a <;> cases bs b <;> rfl
    · rw [wb_ne _ hw, wb_ne _ hw, wb_ne _ hw, wb_ne _ hw]

theorem tryCutCCX_static (a b t : Wire) (ova ovb : Option Val6)
    {rep : Program} {zc es : Nat} {oprod : Option Val6}
    (hcut : tryCutCCX a b t ova ovb = some (rep, zc, es, oprod)) :
    toffoliCount rep = 0 ∧
    measurementCount rep = 0 ∧
    Challenge.gateSlots rep + zc = 1 + es ∧
    wires rep ⊆ wires [.CCX a b t] ∧
    (GatePhysical [.CCX a b t] → GatePhysical rep) := by
  simp only [tryCutCCX] at hcut
  by_cases hne : (a != t && b != t) = true
  · rw [if_pos hne] at hcut
    simp only [Bool.and_eq_true, bne_iff_ne] at hne
    obtain ⟨hat, hbt⟩ := hne
    have hgp_nil : GatePhysical [.CCX a b t] → GatePhysical [] := fun _ => gp_nil
    have hgp_x : GatePhysical [.CCX a b t] → GatePhysical [.X t] := fun _ => gp_x t
    have hgp_cxa : GatePhysical [.CCX a b t] → GatePhysical [.CX a t] := fun _ => gp_cx hat
    have hgp_cxb : GatePhysical [.CCX a b t] → GatePhysical [.CX b t] := fun _ => gp_cx hbt
    have hgp_xnor : GatePhysical [.CCX a b t] → GatePhysical [.X t, .CX a t, .CX b t] :=
      fun _ => gp_xnor hat hbt
    have hw_nil : wires [] ⊆ wires [.CCX a b t] := fun _ h => nomatch h
    have hw_x : wires [.X t] ⊆ wires [.CCX a b t] := by
      intro w hw; simp [wires, Instr.wires] at hw ⊢; tauto
    have hw_cxa : wires [.CX a t] ⊆ wires [.CCX a b t] := by
      intro w hw; simp [wires, Instr.wires] at hw ⊢; tauto
    have hw_cxb : wires [.CX b t] ⊆ wires [.CCX a b t] := by
      intro w hw; simp [wires, Instr.wires] at hw ⊢; tauto
    have hw_xnor : wires [.X t, .CX a t, .CX b t] ⊆ wires [.CCX a b t] := by
      intro w hw; simp [wires, Instr.wires] at hw ⊢; tauto
    cases ova with
    | some va =>
      cases ovb with
      | some vb =>
        dsimp only at hcut
        by_cases c1 : va.tree.isConst false = true
        · rw [if_pos c1] at hcut; injection hcut with hcut
          rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, _⟩
          exact ⟨rfl, rfl, rfl, hw_nil, hgp_nil⟩
        · rw [if_neg c1] at hcut
          by_cases c2 : vb.tree.isConst false = true
          · rw [if_pos c2] at hcut; injection hcut with hcut
            rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, _⟩
            exact ⟨rfl, rfl, rfl, hw_nil, hgp_nil⟩
          · rw [if_neg c2] at hcut
            by_cases c3 : va.tree.isConst true = true
            · rw [if_pos c3] at hcut; injection hcut with hcut
              rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, _⟩
              exact ⟨rfl, rfl, rfl, hw_cxb, hgp_cxb⟩
            · rw [if_neg c3] at hcut
              by_cases c4 : vb.tree.isConst true = true
              · rw [if_pos c4] at hcut; injection hcut with hcut
                rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, _⟩
                exact ⟨rfl, rfl, rfl, hw_cxa, hgp_cxa⟩
              · rw [if_neg c4] at hcut
                cases hm : mergeVars va.vars vb.vars with
                | none => rw [hm] at hcut; contradiction
                | some vs =>
                  rw [hm] at hcut; dsimp only at hcut
                  by_cases m1 : (andTree va vb vs).isConst false = true
                  · rw [if_pos m1] at hcut; injection hcut with hcut
                    rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, _⟩
                    exact ⟨rfl, rfl, rfl, hw_nil, hgp_nil⟩
                  · rw [if_neg m1] at hcut
                    by_cases m2 : (andTree va vb vs).isConst true = true
                    · rw [if_pos m2] at hcut; injection hcut with hcut
                      rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, _⟩
                      exact ⟨rfl, rfl, rfl, hw_x, hgp_x⟩
                    · rw [if_neg m2] at hcut
                      by_cases m3 : (andTree va vb vs == liftTree va vs) = true
                      · rw [if_pos m3] at hcut; injection hcut with hcut
                        rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, _⟩
                        exact ⟨rfl, rfl, rfl, hw_cxa, hgp_cxa⟩
                      · rw [if_neg m3] at hcut
                        by_cases m4 : (andTree va vb vs == liftTree vb vs) = true
                        · rw [if_pos m4] at hcut; injection hcut with hcut
                          rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, _⟩
                          exact ⟨rfl, rfl, rfl, hw_cxb, hgp_cxb⟩
                        · rw [if_neg m4] at hcut
                          by_cases m5 : (andTree va vb vs == (xorTree va vb vs).not) = true
                          · rw [if_pos m5] at hcut; injection hcut with hcut
                            rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, _⟩
                            exact ⟨rfl, rfl, rfl, hw_xnor, hgp_xnor⟩
                          · rw [if_neg m5] at hcut; contradiction
      | none =>
        dsimp only at hcut
        by_cases c1 : va.tree.isConst false = true
        · rw [if_pos c1] at hcut; injection hcut with hcut
          rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, _⟩
          exact ⟨rfl, rfl, rfl, hw_nil, hgp_nil⟩
        · rw [if_neg c1] at hcut
          by_cases c2 : va.tree.isConst true = true
          · rw [if_pos c2] at hcut; injection hcut with hcut
            rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, _⟩
            exact ⟨rfl, rfl, rfl, hw_cxb, hgp_cxb⟩
          · rw [if_neg c2] at hcut; contradiction
    | none =>
      cases ovb with
      | some vb =>
        dsimp only at hcut
        by_cases c1 : vb.tree.isConst false = true
        · rw [if_pos c1] at hcut; injection hcut with hcut
          rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, _⟩
          exact ⟨rfl, rfl, rfl, hw_nil, hgp_nil⟩
        · rw [if_neg c1] at hcut
          by_cases c2 : vb.tree.isConst true = true
          · rw [if_pos c2] at hcut; injection hcut with hcut
            rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, _⟩
            exact ⟨rfl, rfl, rfl, hw_cxa, hgp_cxa⟩
          · rw [if_neg c2] at hcut; contradiction
      | none => dsimp only at hcut; contradiction
  · rw [if_neg hne] at hcut; contradiction

theorem tryCutCCX_sound (a b t : Wire) (ova ovb : Option Val6)
    (n : Nat) (den : Nat → Bool) (s : State)
    (hva : ∀ va, ova = some va → (∀ y ∈ va.vars, y < n) ∧ va.eval den = s.basis a)
    (hvb : ∀ vb, ovb = some vb → (∀ y ∈ vb.vars, y < n) ∧ vb.eval den = s.basis b)
    {rep : Program} {zc es : Nat} {oprod : Option Val6}
    (hcut : tryCutCCX a b t ova ovb = some (rep, zc, es, oprod)) :
    (∀ m, run rep m s = run [.CCX a b t] m s) ∧
    (∀ vp, oprod = some vp → (∀ y ∈ vp.vars, y < n) ∧ vp.eval den = (s.basis a && s.basis b)) := by
  simp only [tryCutCCX] at hcut
  by_cases hne : (a != t && b != t) = true
  · rw [if_pos hne] at hcut
    simp only [Bool.and_eq_true, bne_iff_ne] at hne
    obtain ⟨hat, hbt⟩ := hne
    cases ova with
    | some va =>
      obtain ⟨hva_bd, hva_ev⟩ := hva va rfl
      cases ovb with
      | some vb =>
        obtain ⟨hvb_bd, hvb_ev⟩ := hvb vb rfl
        dsimp only at hcut
        by_cases c1 : va.tree.isConst false = true
        · rw [if_pos c1] at hcut; injection hcut with hcut
          rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, rfl⟩
          have ha0 : s.basis a = false := hva_ev.symm.trans (TTree.isConst_sound den va.vars va.tree false c1)
          have hp0 : (s.basis a && s.basis b) = false := by rw [ha0]; rfl
          refine ⟨fun m => ccx_eq_nil a b t s m hp0, fun vp hvp => ?_⟩
          injection hvp with hvp; subst hvp; exact ⟨(fun _ h => nomatch h), hp0.symm⟩
        · rw [if_neg c1] at hcut
          by_cases c2 : vb.tree.isConst false = true
          · rw [if_pos c2] at hcut; injection hcut with hcut
            rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, rfl⟩
            have hb0 : s.basis b = false := hvb_ev.symm.trans (TTree.isConst_sound den vb.vars vb.tree false c2)
            have hp0 : (s.basis a && s.basis b) = false := by rw [hb0, Bool.and_false]
            refine ⟨fun m => ccx_eq_nil a b t s m hp0, fun vp hvp => ?_⟩
            injection hvp with hvp; subst hvp; exact ⟨(fun _ h => nomatch h), hp0.symm⟩
          · rw [if_neg c2] at hcut
            by_cases c3 : va.tree.isConst true = true
            · rw [if_pos c3] at hcut; injection hcut with hcut
              rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, rfl⟩
              have ha1 : s.basis a = true := hva_ev.symm.trans (TTree.isConst_sound den va.vars va.tree true c3)
              have hpb : (s.basis a && s.basis b) = s.basis b := by rw [ha1, Bool.true_and]
              refine ⟨fun m => ccx_eq_cx_b a b t s m hpb, fun vp hvp => ?_⟩
              injection hvp with hvp; subst hvp; exact ⟨hvb_bd, hvb_ev.trans hpb.symm⟩
            · rw [if_neg c3] at hcut
              by_cases c4 : vb.tree.isConst true = true
              · rw [if_pos c4] at hcut; injection hcut with hcut
                rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, rfl⟩
                have hb1 : s.basis b = true := hvb_ev.symm.trans (TTree.isConst_sound den vb.vars vb.tree true c4)
                have hpa : (s.basis a && s.basis b) = s.basis a := by rw [hb1, Bool.and_true]
                refine ⟨fun m => ccx_eq_cx_a a b t s m hpa, fun vp hvp => ?_⟩
                injection hvp with hvp; subst hvp; exact ⟨hva_bd, hva_ev.trans hpa.symm⟩
              · rw [if_neg c4] at hcut
                cases hm : mergeVars va.vars vb.vars with
                | none => rw [hm] at hcut; contradiction
                | some vs =>
                  rw [hm] at hcut; dsimp only at hcut
                  obtain ⟨hsubA, hsubB⟩ := mergeVars_sub hm
                  have hvs_bd : ∀ y ∈ vs, y < n := mergeVars_bound hm hva_bd hvb_bd
                  have hand_ev : (andTree va vb vs).eval den vs = (s.basis a && s.basis b) := by
                    rw [eval_andTree va vb vs hsubA hsubB den, hva_ev, hvb_ev]
                  by_cases m1 : (andTree va vb vs).isConst false = true
                  · rw [if_pos m1] at hcut; injection hcut with hcut
                    rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, rfl⟩
                    have hp0 : (s.basis a && s.basis b) = false :=
                      hand_ev.symm.trans (TTree.isConst_sound den vs _ false m1)
                    refine ⟨fun m => ccx_eq_nil a b t s m hp0, fun vp hvp => ?_⟩
                    injection hvp with hvp; subst hvp; exact ⟨(fun _ h => nomatch h), hp0.symm⟩
                  · rw [if_neg m1] at hcut
                    by_cases m2 : (andTree va vb vs).isConst true = true
                    · rw [if_pos m2] at hcut; injection hcut with hcut
                      rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, rfl⟩
                      have hp1 : (s.basis a && s.basis b) = true :=
                        hand_ev.symm.trans (TTree.isConst_sound den vs _ true m2)
                      refine ⟨fun m => ccx_eq_x a b t s m hp1, fun vp hvp => ?_⟩
                      injection hvp with hvp; subst hvp; exact ⟨(fun _ h => nomatch h), hp1.symm⟩
                    · rw [if_neg m2] at hcut
                      by_cases m3 : (andTree va vb vs == liftTree va vs) = true
                      · rw [if_pos m3] at hcut; injection hcut with hcut
                        rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, rfl⟩
                        have hteq : andTree va vb vs = liftTree va vs := beq_iff_eq.mp m3
                        have hpa : (s.basis a && s.basis b) = s.basis a := by
                          rw [← hand_ev, hteq, eval_liftTree va vs hsubA den, hva_ev]
                        refine ⟨fun m => ccx_eq_cx_a a b t s m hpa, fun vp hvp => ?_⟩
                        injection hvp with hvp; subst hvp; exact ⟨hva_bd, hva_ev.trans hpa.symm⟩
                      · rw [if_neg m3] at hcut
                        by_cases m4 : (andTree va vb vs == liftTree vb vs) = true
                        · rw [if_pos m4] at hcut; injection hcut with hcut
                          rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, rfl⟩
                          have hteq : andTree va vb vs = liftTree vb vs := beq_iff_eq.mp m4
                          have hpb : (s.basis a && s.basis b) = s.basis b := by
                            rw [← hand_ev, hteq, eval_liftTree vb vs hsubB den, hvb_ev]
                          refine ⟨fun m => ccx_eq_cx_b a b t s m hpb, fun vp hvp => ?_⟩
                          injection hvp with hvp; subst hvp; exact ⟨hvb_bd, hvb_ev.trans hpb.symm⟩
                        · rw [if_neg m4] at hcut
                          by_cases m5 : (andTree va vb vs == (xorTree va vb vs).not) = true
                          · rw [if_pos m5] at hcut; injection hcut with hcut
                            rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, rfl⟩
                            have hteq : andTree va vb vs = (xorTree va vb vs).not := beq_iff_eq.mp m5
                            have hpx : (s.basis a && s.basis b) = !(s.basis a ^^ s.basis b) := by
                              rw [← hand_ev, hteq, TTree.eval_not, eval_xorTree va vb vs hsubA hsubB den, hva_ev, hvb_ev]
                            refine ⟨fun m => ccx_eq_xnor a b t hat hbt s m hpx, fun vp hvp => ?_⟩
                            injection hvp with hvp; subst hvp
                            obtain ⟨hcev, hcsub⟩ := Val6.eval_canon den (Val6.mk vs (andTree va vb vs))
                            exact ⟨fun y hy => hvs_bd y (hcsub y hy), hcev.trans hand_ev⟩
                          · rw [if_neg m5] at hcut; contradiction
      | none =>
        dsimp only at hcut
        by_cases c1 : va.tree.isConst false = true
        · rw [if_pos c1] at hcut; injection hcut with hcut
          rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, rfl⟩
          have ha0 : s.basis a = false := hva_ev.symm.trans (TTree.isConst_sound den va.vars va.tree false c1)
          have hp0 : (s.basis a && s.basis b) = false := by rw [ha0]; rfl
          refine ⟨fun m => ccx_eq_nil a b t s m hp0, fun vp hvp => ?_⟩
          injection hvp with hvp; subst hvp; exact ⟨(fun _ h => nomatch h), hp0.symm⟩
        · rw [if_neg c1] at hcut
          by_cases c2 : va.tree.isConst true = true
          · rw [if_pos c2] at hcut; injection hcut with hcut
            rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, rfl⟩
            have ha1 : s.basis a = true := hva_ev.symm.trans (TTree.isConst_sound den va.vars va.tree true c2)
            have hpb : (s.basis a && s.basis b) = s.basis b := by rw [ha1, Bool.true_and]
            exact ⟨fun m => ccx_eq_cx_b a b t s m hpb, fun _ h => nomatch h⟩
          · rw [if_neg c2] at hcut; contradiction
    | none =>
      cases ovb with
      | some vb =>
        obtain ⟨hvb_bd, hvb_ev⟩ := hvb vb rfl
        dsimp only at hcut
        by_cases c1 : vb.tree.isConst false = true
        · rw [if_pos c1] at hcut; injection hcut with hcut
          rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, rfl⟩
          have hb0 : s.basis b = false := hvb_ev.symm.trans (TTree.isConst_sound den vb.vars vb.tree false c1)
          have hp0 : (s.basis a && s.basis b) = false := by rw [hb0, Bool.and_false]
          refine ⟨fun m => ccx_eq_nil a b t s m hp0, fun vp hvp => ?_⟩
          injection hvp with hvp; subst hvp; exact ⟨(fun _ h => nomatch h), hp0.symm⟩
        · rw [if_neg c1] at hcut
          by_cases c2 : vb.tree.isConst true = true
          · rw [if_pos c2] at hcut; injection hcut with hcut
            rcases Prod.mk.injEq .. |>.mp hcut with ⟨rfl, h2⟩; rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl, rfl⟩
            have hb1 : s.basis b = true := hvb_ev.symm.trans (TTree.isConst_sound den vb.vars vb.tree true c2)
            have hpa : (s.basis a && s.basis b) = s.basis a := by rw [hb1, Bool.and_true]
            exact ⟨fun m => ccx_eq_cx_a a b t s m hpa, fun _ h => nomatch h⟩
          · rw [if_neg c2] at hcut; contradiction
      | none => dsimp only at hcut; contradiction
  · rw [if_neg hne] at hcut; contradiction

theorem andProdOpt_sound (ova ovb : Option Val6) (n : Nat) (den : Nat → Bool) (ba bb : Bool)
    (hva : ∀ va, ova = some va → (∀ y ∈ va.vars, y < n) ∧ va.eval den = ba)
    (hvb : ∀ vb, ovb = some vb → (∀ y ∈ vb.vars, y < n) ∧ vb.eval den = bb) :
    ∀ vp, andProdOpt ova ovb = some vp → (∀ y ∈ vp.vars, y < n) ∧ vp.eval den = (ba && bb) := by
  intro vp hvp
  cases ova with
  | none => simp [andProdOpt] at hvp
  | some va =>
    cases ovb with
    | none => simp [andProdOpt] at hvp
    | some vb =>
      dsimp only [andProdOpt] at hvp
      cases hm : mergeVars va.vars vb.vars with
      | none => rw [hm] at hvp; contradiction
      | some vs =>
        rw [hm] at hvp; injection hvp with hvp; subst hvp
        obtain ⟨hbdA, hevA⟩ := hva va rfl
        obtain ⟨hbdB, hevB⟩ := hvb vb rfl
        obtain ⟨hsubA, hsubB⟩ := mergeVars_sub hm
        have hvs_bd := mergeVars_bound hm hbdA hbdB
        obtain ⟨hcev, hcsub⟩ := Val6.eval_canon den (Val6.mk vs (andTree va vb vs))
        refine ⟨fun y hy => hvs_bd y (hcsub y hy), ?_⟩
        rw [hcev]; change (andTree va vb vs).eval den vs = _
        rw [eval_andTree va vb vs hsubA hsubB den, hevA, hevB]

def updateXorTarget (trk : Wire → Bool) (t : Wire) (oprod : Option Val6) (e : SymEnv) (nextId : Nat) :
    SymEnv × Nat :=
  if trk t then
    match oprod with
    | some vp =>
        let (ovt, e1, n1) := getOrMint trk t e nextId
        match ovt with
        | some vt =>
            match mergeVars vt.vars vp.vars with
            | some vs => (envSet e1 t (Val6.mk vs (xorTree vt vp vs)).canon, n1)
            | none    => (envSet e1 t (Val6.fresh n1), n1 + 1)
        | none => (envSet e1 t (Val6.fresh n1), n1 + 1)
    | none => (envSet e t (Val6.fresh nextId), nextId + 1)
  else (e, nextId)

theorem updateXorTarget_sound (trk : Wire → Bool) (t : Wire) (oprod : Option Val6)
    (e : SymEnv) (n : Nat) (den : Nat → Bool) (b : BasisState) (delta : Bool)
    (hv : EnvValid trk n den e b)
    (hp : ∀ vp, oprod = some vp → (∀ y ∈ vp.vars, y < n) ∧ vp.eval den = delta) :
    ∃ den' : Nat → Bool,
      EnvValid trk (updateXorTarget trk t oprod e n).2 den' (updateXorTarget trk t oprod e n).1
        (writeBit b t (b t ^^ delta)) := by
  dsimp only [updateXorTarget]
  by_cases htt : trk t = true
  · rw [if_pos htt]
    cases oprod with
    | none =>
      dsimp only
      obtain ⟨den', _, _, hv'⟩ := envValid_mint_write hv htt (b t ^^ delta)
      exact ⟨den', hv'⟩
    | some vp =>
      dsimp only
      obtain ⟨hvp_bd, hvp_ev⟩ := hp vp rfl
      obtain ⟨den1, hpres1, hle1, hv1, hvt1⟩ := getOrMint_sound trk t e n den b hv
      have hvp_bd1 : ∀ y ∈ vp.vars, y < (getOrMint trk t e n).2.2 := fun y hy => Nat.lt_of_lt_of_le (hvp_bd y hy) hle1
      have hvp_ev1 : vp.eval den1 = delta :=
        (Val6.eval_congr vp (fun y hy => hpres1 y (hvp_bd y hy))).trans hvp_ev
      rcases hgm : getOrMint trk t e n with ⟨ovt, e1, n1⟩
      rw [hgm] at hv1 hvt1 hvp_bd1
      dsimp only at hv1 hvt1 hvp_bd1 ⊢
      cases ovt with
      | none =>
        dsimp only
        obtain ⟨den', _, _, hv'⟩ := envValid_mint_write hv1 htt (b t ^^ delta)
        exact ⟨den', hv'⟩
      | some vt =>
        dsimp only
        obtain ⟨hvt_bd1, hvt_ev1⟩ := hvt1 vt rfl
        cases hm : mergeVars vt.vars vp.vars with
        | none =>
          dsimp only
          obtain ⟨den', _, _, hv'⟩ := envValid_mint_write hv1 htt (b t ^^ delta)
          exact ⟨den', hv'⟩
        | some vs =>
          dsimp only
          obtain ⟨hsubT, hsubP⟩ := mergeVars_sub hm
          have hvs_bd : ∀ y ∈ vs, y < n1 := mergeVars_bound hm hvt_bd1 hvp_bd1
          obtain ⟨hcev, hcsub⟩ := Val6.eval_canon den1 (Val6.mk vs (xorTree vt vp vs))
          have hx_ev : (Val6.mk vs (xorTree vt vp vs)).canon.eval den1 = (b t ^^ delta) := by
            rw [hcev]; change (xorTree vt vp vs).eval den1 vs = _
            rw [eval_xorTree vt vp vs hsubT hsubP den1, hvt_ev1, hvp_ev1]
          exact ⟨den1, envValid_set_write hv1 htt (fun y hy => hvs_bd y (hcsub y hy)) hx_ev⟩
  · rw [if_neg htt]; dsimp only
    exact ⟨den, envValid_write_untracked hv (Bool.eq_false_iff.mpr htt) (b t ^^ delta)⟩

def optStep (trk : Wire → Bool) (i : Instr) (e : SymEnv) (nextId : Nat) :
    Program × SymEnv × Nat × Nat × Nat × Nat :=
  match i with
  | .X t =>
      if trk t then
        let (ovt, e1, n1) := getOrMint trk t e nextId
        match ovt with
        | some vt => ([.X t], envSet e1 t vt.not, n1, 0, 0, 0)
        | none    => ([.X t], envSet e1 t (Val6.fresh n1), n1 + 1, 0, 0, 0)
      else ([.X t], e, nextId, 0, 0, 0)
  | .measureX t c0 c1 =>
      if trk t then ([.measureX t c0 c1], envSet e t (Val6.const false), nextId, 0, 0, 0)
      else ([.measureX t c0 c1], e, nextId, 0, 0, 0)
  | .CX a t =>
      if trk t then
        let (ova, e1, n1) := getOrMint trk a e nextId
        let (e2, n2) := updateXorTarget trk t ova e1 n1
        ([.CX a t], e2, n2, 0, 0, 0)
      else ([.CX a t], e, nextId, 0, 0, 0)
  | .CCX a b t =>
      let (ova, e1, n1) := getOrMint trk a e nextId
      let (ovb, e2, n2) := getOrMint trk b e1 n1
      match tryCutCCX a b t ova ovb with
      | some (rep, zc, es, oprod) =>
          let (e3, n3) := updateXorTarget trk t oprod e2 n2
          (rep, e3, n3, 1, zc, es)
      | none =>
          let (e3, n3) := updateXorTarget trk t (andProdOpt ova ovb) e2 n2
          ([.CCX a b t], e3, n3, 0, 0, 0)

theorem optStep_sound (trk : Wire → Bool) (i : Instr) (e : SymEnv) (n : Nat) :
    let (rep, e', n', dt, dz, de) := optStep trk i e n
    toffoliCount rep + dt = toffoliCount [i] ∧
    measurementCount rep = measurementCount [i] ∧
    Challenge.gateSlots rep + dz = Challenge.gateSlots [i] + de ∧
    wires rep ⊆ wires [i] ∧
    (GatePhysical [i] → GatePhysical rep) ∧
    (∀ den s m, EnvValid trk n den e s.basis →
      run rep m s = run [i] m s ∧
      ∃ den', EnvValid trk n' den' e' (run [i] m s).basis) := by
  cases i with
  | X t =>
    dsimp only [optStep]
    by_cases htt : trk t = true
    · rw [if_pos htt]
      rcases hgm : getOrMint trk t e n with ⟨ovt, e1, n1⟩
      cases ovt with
      | some vt =>
        dsimp only
        refine ⟨rfl, rfl, rfl, Finset.Subset.refl _, id, fun den s m hv => ⟨rfl, ?_⟩⟩
        obtain ⟨den1, _, _, hv1, hvt1⟩ := getOrMint_sound trk t e n den s.basis hv
        rw [hgm] at hv1 hvt1; dsimp only at hv1 hvt1
        obtain ⟨hbd, hev⟩ := hvt1 vt rfl
        rw [run_x_basis]
        exact ⟨den1, envValid_set_write hv1 htt hbd ((Val6.eval_not den1 vt).trans (congrArg Bool.not hev))⟩
      | none =>
        dsimp only
        refine ⟨rfl, rfl, rfl, Finset.Subset.refl _, id, fun den s m hv => ⟨rfl, ?_⟩⟩
        obtain ⟨den1, _, _, hv1, _⟩ := getOrMint_sound trk t e n den s.basis hv
        rw [hgm] at hv1; dsimp only at hv1
        rw [run_x_basis]
        obtain ⟨den', _, _, hv'⟩ := envValid_mint_write hv1 htt (!s.basis t)
        exact ⟨den', hv'⟩
    · rw [if_neg htt]; dsimp only
      refine ⟨rfl, rfl, rfl, Finset.Subset.refl _, id, fun den s m hv => ⟨rfl, ?_⟩⟩
      rw [run_x_basis]
      exact ⟨den, envValid_write_untracked hv (Bool.eq_false_iff.mpr htt) (!s.basis t)⟩
  | measureX t c0 c1 =>
    dsimp only [optStep]
    by_cases htt : trk t = true
    · rw [if_pos htt]; dsimp only
      refine ⟨rfl, rfl, rfl, Finset.Subset.refl _, id, fun den s m hv => ⟨rfl, ?_⟩⟩
      have hmb : (run [.measureX t c0 c1] m s).basis = writeBit s.basis t false := by
        simp [run, measureAndCorrect, correct_basis]
      rw [hmb]
      exact ⟨den, envValid_set_write hv htt (fun _ h => nomatch h) rfl⟩
    · rw [if_neg htt]; dsimp only
      refine ⟨rfl, rfl, rfl, Finset.Subset.refl _, id, fun den s m hv => ⟨rfl, ?_⟩⟩
      have hmb : (run [.measureX t c0 c1] m s).basis = writeBit s.basis t false := by
        simp [run, measureAndCorrect, correct_basis]
      rw [hmb]
      exact ⟨den, envValid_write_untracked hv (Bool.eq_false_iff.mpr htt) false⟩
  | CX a t =>
    dsimp only [optStep]
    by_cases htt : trk t = true
    · rw [if_pos htt]
      rcases hgm : getOrMint trk a e n with ⟨ova, e1, n1⟩
      rcases hux : updateXorTarget trk t ova e1 n1 with ⟨e2, n2⟩
      dsimp only
      refine ⟨rfl, rfl, rfl, Finset.Subset.refl _, id, fun den s m hv => ⟨rfl, ?_⟩⟩
      obtain ⟨den1, _, _, hv1, hva1⟩ := getOrMint_sound trk a e n den s.basis hv
      rw [hgm] at hv1 hva1; dsimp only at hv1 hva1
      have hux_s := updateXorTarget_sound trk t ova e1 n1 den1 s.basis (s.basis a) hv1 hva1
      rw [hux] at hux_s; dsimp only at hux_s; rw [run_cx_basis]; exact hux_s
    · rw [if_neg htt]; dsimp only
      refine ⟨rfl, rfl, rfl, Finset.Subset.refl _, id, fun den s m hv => ⟨rfl, ?_⟩⟩
      rw [run_cx_basis]
      exact ⟨den, envValid_write_untracked hv (Bool.eq_false_iff.mpr htt) (s.basis t ^^ s.basis a)⟩
  | CCX a b t =>
    dsimp only [optStep]
    rcases hgma : getOrMint trk a e n with ⟨ova, e1, n1⟩
    rcases hgmb : getOrMint trk b e1 n1 with ⟨ovb, e2, n2⟩
    dsimp only
    cases hcut : tryCutCCX a b t ova ovb with
    | some q =>
      rcases q with ⟨rep, zc, es, oprod⟩
      dsimp only
      rcases hux : updateXorTarget trk t oprod e2 n2 with ⟨e3, n3⟩
      dsimp only
      obtain ⟨htc, hmc, hgs, hw, hgp⟩ := tryCutCCX_static a b t ova ovb hcut
      refine ⟨by rw [htc]; rfl, hmc, hgs, hw, hgp, fun den s m hv => ?_⟩
      obtain ⟨den1, _, _, hv1, hva1⟩ := getOrMint_sound trk a e n den s.basis hv
      rw [hgma] at hv1 hva1; dsimp only at hv1 hva1
      obtain ⟨den2, hpres2, hle2, hv2, hvb2⟩ := getOrMint_sound trk b e1 n1 den1 s.basis hv1
      rw [hgmb] at hle2 hv2 hvb2; dsimp only at hle2 hv2 hvb2
      have hva2 : ∀ va, ova = some va → (∀ y ∈ va.vars, y < n2) ∧ va.eval den2 = s.basis a := by
        intro va hva_eq
        obtain ⟨hbd, hev⟩ := hva1 va hva_eq
        exact ⟨fun y hy => Nat.lt_of_lt_of_le (hbd y hy) hle2,
               (Val6.eval_congr va (fun y hy => hpres2 y (hbd y hy))).trans hev⟩
      obtain ⟨hrun, hprod⟩ := tryCutCCX_sound a b t ova ovb n2 den2 s hva2 hvb2 hcut
      have hux_s := updateXorTarget_sound trk t oprod e2 n2 den2 s.basis (s.basis a && s.basis b) hv2 hprod
      rw [hux] at hux_s; dsimp only at hux_s
      rw [run_ccx_basis]
      exact ⟨hrun m, hux_s⟩
    | none =>
      rcases hux : updateXorTarget trk t (andProdOpt ova ovb) e2 n2 with ⟨e3, n3⟩
      dsimp only
      refine ⟨rfl, rfl, rfl, Finset.Subset.refl _, id, fun den s m hv => ⟨rfl, ?_⟩⟩
      obtain ⟨den1, _, _, hv1, hva1⟩ := getOrMint_sound trk a e n den s.basis hv
      rw [hgma] at hv1 hva1; dsimp only at hv1 hva1
      obtain ⟨den2, hpres2, hle2, hv2, hvb2⟩ := getOrMint_sound trk b e1 n1 den1 s.basis hv1
      rw [hgmb] at hle2 hv2 hvb2; dsimp only at hle2 hv2 hvb2
      have hva2 : ∀ va, ova = some va → (∀ y ∈ va.vars, y < n2) ∧ va.eval den2 = s.basis a := by
        intro va hva_eq
        obtain ⟨hbd, hev⟩ := hva1 va hva_eq
        exact ⟨fun y hy => Nat.lt_of_lt_of_le (hbd y hy) hle2,
               (Val6.eval_congr va (fun y hy => hpres2 y (hbd y hy))).trans hev⟩
      have hprod2 := andProdOpt_sound ova ovb n2 den2 (s.basis a) (s.basis b) hva2 hvb2
      have hux_s := updateXorTarget_sound trk t (andProdOpt ova ovb) e2 n2 den2 s.basis (s.basis a && s.basis b) hv2 hprod2
      rw [hux] at hux_s; dsimp only at hux_s
      rw [run_ccx_basis]
      exact hux_s

def optFwd (trk : Wire → Bool) : Program → SymEnv → Nat → Program × Nat × Nat × Nat
  | [],      _, _ => ([], 0, 0, 0)
  | i :: is, e, n =>
      let (rep, e', n', dt, dz, de) := optStep trk i e n
      let (rest, sT, zC, eS) := optFwd trk is e' n'
      (rep ++ rest, dt + sT, dz + zC, de + eS)

private def forceTree : TTree → Bool
  | .leaf false => true
  | .leaf true  => true
  | .node l r   => forceTree l && forceTree r

private theorem forceTree_true : ∀ t : TTree, forceTree t = true
  | .leaf false => rfl
  | .leaf true  => rfl
  | .node l r   => by simp only [forceTree, forceTree_true l, forceTree_true r]; rfl

private def forceNat : Nat → Bool
  | 0     => true
  | _ + 1 => true

private theorem forceNat_true : ∀ k : Nat, forceNat k = true
  | 0     => rfl
  | _ + 1 => rfl

private def forceNats : List Nat → Bool
  | []      => true
  | x :: xs => forceNat x && forceNats xs

private theorem forceNats_true : ∀ xs : List Nat, forceNats xs = true
  | []      => rfl
  | x :: xs => by simp only [forceNats, forceNat_true x, forceNats_true xs]; rfl

private def forceEnv : SymEnv → Bool
  | []          => true
  | (w, v) :: es => forceNat w && forceNats v.vars && forceTree v.tree && forceEnv es

private theorem forceEnv_true : ∀ e : SymEnv, forceEnv e = true
  | []           => rfl
  | (w, v) :: es => by
      simp only [forceEnv, forceNat_true w, forceNats_true v.vars, forceTree_true v.tree, forceEnv_true es]
      rfl

private def forceState (e : SymEnv) (n sT zC eS : Nat) : Bool :=
  forceEnv e && forceNat n && forceNat sT && forceNat zC && forceNat eS

private theorem forceState_true (e : SymEnv) (n sT zC eS : Nat) :
    forceState e n sT zC eS = true := by
  simp only [forceState, forceEnv_true, forceNat_true]; rfl

private def addIfPos (acc d : Nat) : Nat :=
  match d with
  | 0 => acc
  | _ => acc + d

private theorem addIfPos_eq (acc d : Nat) : addIfPos acc d = acc + d := by
  cases d <;> simp [addIfPos]

private theorem tryCutCCX_none_none (a b t : Wire) : tryCutCCX a b t none none = none := by
  unfold tryCutCCX
  split_ifs <;> rfl

def optMeta (trk : Wire → Bool) : Program → SymEnv → Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | [],      _, _, sT, zC, eS => (sT, zC, eS)
  | i :: is, e, n, sT, zC, eS =>
      match i with
      | .X t =>
          if trk t then
            match optStep trk (.X t) e n with
            | (_, e', n', _, _, _) =>
                if forceState e' n' sT zC eS then optMeta trk is e' n' sT zC eS else (0, 0, 0)
          else optMeta trk is e n sT zC eS
      | .measureX t c0 c1 =>
          if trk t then
            match optStep trk (.measureX t c0 c1) e n with
            | (_, e', n', _, _, _) =>
                if forceState e' n' sT zC eS then optMeta trk is e' n' sT zC eS else (0, 0, 0)
          else optMeta trk is e n sT zC eS
      | .CX a t =>
          if trk t then
            match optStep trk (.CX a t) e n with
            | (_, e', n', _, _, _) =>
                if forceState e' n' sT zC eS then optMeta trk is e' n' sT zC eS else (0, 0, 0)
          else optMeta trk is e n sT zC eS
      | .CCX a b t =>
          if !trk a && !trk b && !trk t then
            optMeta trk is e n sT zC eS
          else
            match optStep trk (.CCX a b t) e n with
            | (_, e', n', dt, dz, de) =>
                let sT' := addIfPos sT dt
                let zC' := addIfPos zC dz
                let eS' := addIfPos eS de
                if forceState e' n' sT' zC' eS' then optMeta trk is e' n' sT' zC' eS' else (0, 0, 0)

def optMetaFull (trk : Wire → Bool) :
    Program → SymEnv → Nat → Nat → Nat → Nat → SymEnv × Nat × Nat × Nat × Nat
  | [],      e, n, sT, zC, eS => (e, n, sT, zC, eS)
  | i :: is, e, n, sT, zC, eS =>
      match i with
      | .X t =>
          if trk t then
            match optStep trk (.X t) e n with
            | (_, e', n', _, _, _) =>
                if forceState e' n' sT zC eS then optMetaFull trk is e' n' sT zC eS else (e', n', 0, 0, 0)
          else optMetaFull trk is e n sT zC eS
      | .measureX t c0 c1 =>
          if trk t then
            match optStep trk (.measureX t c0 c1) e n with
            | (_, e', n', _, _, _) =>
                if forceState e' n' sT zC eS then optMetaFull trk is e' n' sT zC eS else (e', n', 0, 0, 0)
          else optMetaFull trk is e n sT zC eS
      | .CX a t =>
          if trk t then
            match optStep trk (.CX a t) e n with
            | (_, e', n', _, _, _) =>
                if forceState e' n' sT zC eS then optMetaFull trk is e' n' sT zC eS else (e', n', 0, 0, 0)
          else optMetaFull trk is e n sT zC eS
      | .CCX a b t =>
          if !trk a && !trk b && !trk t then
            optMetaFull trk is e n sT zC eS
          else
            match optStep trk (.CCX a b t) e n with
            | (_, e', n', dt, dz, de) =>
                let sT' := addIfPos sT dt
                let zC' := addIfPos zC dz
                let eS' := addIfPos eS de
                if forceState e' n' sT' zC' eS' then optMetaFull trk is e' n' sT' zC' eS' else (e', n', 0, 0, 0)

theorem optMetaFull_meta (trk : Wire → Bool) (p : Program) (e : SymEnv) (n sT zC eS : Nat) :
    (optMetaFull trk p e n sT zC eS).2.2 = optMeta trk p e n sT zC eS := by
  induction p generalizing e n sT zC eS with
  | nil => rfl
  | cons i is ih =>
    cases i with
    | X t =>
      simp only [optMetaFull, optMeta]
      by_cases ht : trk t = true
      · rw [if_pos ht, if_pos ht]
        rcases optStep trk (.X t) e n with ⟨_, e', n', _, _, _⟩
        dsimp only
        rw [if_pos (forceState_true ..), if_pos (forceState_true ..), ih]
      · rw [if_neg ht, if_neg ht, ih]
    | measureX t c0 c1 =>
      simp only [optMetaFull, optMeta]
      by_cases ht : trk t = true
      · rw [if_pos ht, if_pos ht]
        rcases optStep trk (.measureX t c0 c1) e n with ⟨_, e', n', _, _, _⟩
        dsimp only
        rw [if_pos (forceState_true ..), if_pos (forceState_true ..), ih]
      · rw [if_neg ht, if_neg ht, ih]
    | CX a t =>
      simp only [optMetaFull, optMeta]
      by_cases ht : trk t = true
      · rw [if_pos ht, if_pos ht]
        rcases optStep trk (.CX a t) e n with ⟨_, e', n', _, _, _⟩
        dsimp only
        rw [if_pos (forceState_true ..), if_pos (forceState_true ..), ih]
      · rw [if_neg ht, if_neg ht, ih]
    | CCX a b t =>
      simp only [optMetaFull, optMeta]
      by_cases hall : (!trk a && !trk b && !trk t) = true
      · rw [if_pos hall, if_pos hall, ih]
      · rw [if_neg hall, if_neg hall]
        rcases optStep trk (.CCX a b t) e n with ⟨_, e', n', dt, dz, de⟩
        dsimp only
        rw [if_pos (forceState_true ..), if_pos (forceState_true ..), ih]

theorem optMetaFull_append (trk : Wire → Bool) (A B : Program) (e : SymEnv) (n sT zC eS : Nat) :
    optMetaFull trk (A ++ B) e n sT zC eS =
      let (e1, n1, t1, z1, s1) := optMetaFull trk A e n sT zC eS
      optMetaFull trk B e1 n1 t1 z1 s1 := by
  induction A generalizing e n sT zC eS with
  | nil => rfl
  | cons i is ih =>
    cases i with
    | X t =>
      simp only [List.cons_append, optMetaFull]
      by_cases ht : trk t = true
      · rw [if_pos ht, if_pos ht]
        rcases optStep trk (.X t) e n with ⟨_, e', n', _, _, _⟩
        dsimp only
        rw [if_pos (forceState_true ..), if_pos (forceState_true ..), ih]
      · rw [if_neg ht, if_neg ht, ih]
    | measureX t c0 c1 =>
      simp only [List.cons_append, optMetaFull]
      by_cases ht : trk t = true
      · rw [if_pos ht, if_pos ht]
        rcases optStep trk (.measureX t c0 c1) e n with ⟨_, e', n', _, _, _⟩
        dsimp only
        rw [if_pos (forceState_true ..), if_pos (forceState_true ..), ih]
      · rw [if_neg ht, if_neg ht, ih]
    | CX a t =>
      simp only [List.cons_append, optMetaFull]
      by_cases ht : trk t = true
      · rw [if_pos ht, if_pos ht]
        rcases optStep trk (.CX a t) e n with ⟨_, e', n', _, _, _⟩
        dsimp only
        rw [if_pos (forceState_true ..), if_pos (forceState_true ..), ih]
      · rw [if_neg ht, if_neg ht, ih]
    | CCX a b t =>
      simp only [List.cons_append, optMetaFull]
      by_cases hall : (!trk a && !trk b && !trk t) = true
      · rw [if_pos hall, if_pos hall, ih]
      · rw [if_neg hall, if_neg hall]
        rcases optStep trk (.CCX a b t) e n with ⟨_, e', n', dt, dz, de⟩
        dsimp only
        rw [if_pos (forceState_true ..), if_pos (forceState_true ..), ih]

def splitAtRev : Nat → Program → Program → Program × Program
  | 0,     acc, P       => (acc, P)
  | _ + 1, acc, []      => (acc, [])
  | k + 1, acc, i :: is => splitAtRev k (i :: acc) is

theorem splitAtRev_eq (k : Nat) (acc P : Program) :
    splitAtRev k acc P = ((P.take k).reverse ++ acc, P.drop k) := by
  induction k generalizing acc P with
  | zero => simp [splitAtRev]
  | succ k ih =>
    cases P with
    | nil => simp [splitAtRev]
    | cons i is =>
      simp only [splitAtRev, List.take_succ_cons, List.drop_succ_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      exact ih (i :: acc) is

def optChainOK (trk : Wire → Bool) :
    Program → SymEnv → Nat → Nat → Nat → Nat →
    List (Nat × SymEnv × Nat × Nat × Nat × Nat) →
    SymEnv × Nat × Nat × Nat × Nat → Bool
  | P, e, n, sT, zC, eS, [], fin =>
      decide (optMetaFull trk P e n sT zC eS = fin)
  | P, e, n, sT, zC, eS, (k, e', n', t', z', s') :: rest, fin =>
      match splitAtRev k [] P with
      | (revChunk, tailP) =>
          decide (optMetaFull trk revChunk.reverse e n sT zC eS = (e', n', t', z', s')) &&
          optChainOK trk tailP e' n' t' z' s' rest fin

theorem optMetaFull_of_chainOK (trk : Wire → Bool) (P : Program) (e : SymEnv) (n sT zC eS : Nat)
    (cs : List (Nat × SymEnv × Nat × Nat × Nat × Nat)) (fin : SymEnv × Nat × Nat × Nat × Nat)
    (h : optChainOK trk P e n sT zC eS cs fin = true) :
    optMetaFull trk P e n sT zC eS = fin := by
  induction cs generalizing P e n sT zC eS with
  | nil =>
    simpa [optChainOK] using h
  | cons c rest ih =>
    rcases c with ⟨k, e', n', t', z', s'⟩
    simp only [optChainOK, splitAtRev_eq, List.append_nil, List.reverse_reverse,
      Bool.and_eq_true, decide_eq_true_eq] at h
    conv_lhs => rw [← List.take_append_drop k P]
    rw [optMetaFull_append, h.1]
    exact ih (P.drop k) e' n' t' z' s' h.2

theorem optMeta_of_chainOK (trk : Wire → Bool) (P : Program) (e : SymEnv) (n sT zC eS : Nat)
    (cs : List (Nat × SymEnv × Nat × Nat × Nat × Nat)) (eF : SymEnv) (nF tF zF sF : Nat)
    (h : optChainOK trk P e n sT zC eS cs (eF, nF, tF, zF, sF) = true) :
    optMeta trk P e n sT zC eS = (tF, zF, sF) := by
  rw [← optMetaFull_meta, optMetaFull_of_chainOK trk P e n sT zC eS cs (eF, nF, tF, zF, sF) h]

theorem optMeta_eq (trk : Wire → Bool) (p : Program) (e : SymEnv) (n sT zC eS : Nat) :
    optMeta trk p e n sT zC eS =
      (sT + (optFwd trk p e n).2.1, zC + (optFwd trk p e n).2.2.1, eS + (optFwd trk p e n).2.2.2) := by
  induction p generalizing e n sT zC eS with
  | nil => simp [optMeta, optFwd]
  | cons i is ih =>
    cases i with
    | X t =>
      simp only [optMeta, optFwd]
      by_cases ht : trk t = true
      · rw [if_pos ht]
        have hs0 : (optStep trk (.X t) e n).2.2.2 = (0, 0, 0) := by
          simp only [optStep, ht, ↓reduceIte]
          rcases getOrMint trk t e n with ⟨ov, e1, n1⟩
          cases ov <;> rfl
        rcases hs : optStep trk (.X t) e n with ⟨rep, e', n', dt, dz, de⟩
        rw [hs] at hs0; dsimp only at hs0 ⊢
        rw [if_pos (forceState_true ..)]
        rcases Prod.mk.injEq .. |>.mp hs0 with ⟨rfl, h2⟩
        rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl⟩
        rcases h : optFwd trk is e' n' with ⟨rest, t', z', s'⟩
        rw [ih]; simp [h]
      · rw [if_neg ht]
        have hs : optStep trk (.X t) e n = ([.X t], e, n, 0, 0, 0) := by simp [optStep, ht]
        rw [hs]
        rcases h : optFwd trk is e n with ⟨rest, t', z', s'⟩
        rw [ih]; simp [h]
    | measureX t c0 c1 =>
      simp only [optMeta, optFwd]
      by_cases ht : trk t = true
      · rw [if_pos ht]
        have hs : optStep trk (.measureX t c0 c1) e n = ([.measureX t c0 c1], envSet e t (Val6.const false), n, 0, 0, 0) := by
          simp [optStep, ht]
        rw [hs]; dsimp only
        rw [if_pos (forceState_true ..)]
        rcases h : optFwd trk is (envSet e t (Val6.const false)) n with ⟨rest, t', z', s'⟩
        rw [ih]; simp [h]
      · rw [if_neg ht]
        have hs : optStep trk (.measureX t c0 c1) e n = ([.measureX t c0 c1], e, n, 0, 0, 0) := by
          simp [optStep, ht]
        rw [hs]
        rcases h : optFwd trk is e n with ⟨rest, t', z', s'⟩
        rw [ih]; simp [h]
    | CX a t =>
      simp only [optMeta, optFwd]
      by_cases ht : trk t = true
      · rw [if_pos ht]
        have hs0 : (optStep trk (.CX a t) e n).2.2.2 = (0, 0, 0) := by
          simp only [optStep, ht, ↓reduceIte]
        rcases hs : optStep trk (.CX a t) e n with ⟨rep, e', n', dt, dz, de⟩
        rw [hs] at hs0; dsimp only at hs0 ⊢
        rw [if_pos (forceState_true ..)]
        rcases Prod.mk.injEq .. |>.mp hs0 with ⟨rfl, h2⟩
        rcases Prod.mk.injEq .. |>.mp h2 with ⟨rfl, rfl⟩
        rcases h : optFwd trk is e' n' with ⟨rest, t', z', s'⟩
        rw [ih]; simp [h]
      · rw [if_neg ht]
        have hs : optStep trk (.CX a t) e n = ([.CX a t], e, n, 0, 0, 0) := by simp [optStep, ht]
        rw [hs]
        rcases h : optFwd trk is e n with ⟨rest, t', z', s'⟩
        rw [ih]; simp [h]
    | CCX a b t =>
      simp only [optMeta, optFwd]
      by_cases hall : (!trk a && !trk b && !trk t) = true
      · rw [if_pos hall]
        have ha : trk a = false := by revert hall; cases trk a <;> simp
        have hb : trk b = false := by revert hall; cases trk b <;> simp
        have ht : trk t = false := by revert hall; cases trk t <;> simp
        have hs : optStep trk (.CCX a b t) e n = ([.CCX a b t], e, n, 0, 0, 0) := by
          simp [optStep, getOrMint, ha, hb, tryCutCCX_none_none, updateXorTarget, ht]
        rw [hs]
        rcases h : optFwd trk is e n with ⟨rest, t', z', s'⟩
        rw [ih]; simp [h]
      · rw [if_neg hall]
        rcases hs : optStep trk (.CCX a b t) e n with ⟨rep, e', n', dt, dz, de⟩
        rcases h : optFwd trk is e' n' with ⟨rest, t', z', s'⟩
        dsimp only
        rw [if_pos (forceState_true ..), addIfPos_eq, addIfPos_eq, addIfPos_eq, ih]
        simp only [h, Prod.mk.injEq]
        omega

theorem optFwd_sound (trk : Wire → Bool) (p : Program) (e : SymEnv) (n : Nat) :
    let (out, sT, zC, eS) := optFwd trk p e n
    toffoliCount out + sT = toffoliCount p ∧
    measurementCount out = measurementCount p ∧
    Challenge.gateSlots out + zC = Challenge.gateSlots p + eS ∧
    wires out ⊆ wires p ∧
    (GatePhysical p → GatePhysical out) ∧
    (∀ den s m, EnvValid trk n den e s.basis → run out m s = run p m s) := by
  induction p generalizing e n with
  | nil =>
    dsimp only [optFwd]
    exact ⟨rfl, rfl, rfl, Finset.Subset.refl _, id, fun _ _ _ _ => rfl⟩
  | cons i is ih =>
    dsimp only [optFwd]
    have h1 := optStep_sound trk i e n
    rcases hs : optStep trk i e n with ⟨rep, e', n', dt, dz, de⟩
    rw [hs] at h1; dsimp only at h1 ⊢
    have h2 := ih e' n'
    rcases hf : optFwd trk is e' n' with ⟨rest, sT, zC, eS⟩
    rw [hf] at h2; dsimp only at h2 ⊢
    have hcons : i :: is = [i] ++ is := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcons, toffoliCount_append, toffoliCount_append]; omega
    · rw [hcons, measurementCount_append, measurementCount_append, h1.2.1, h2.2.1]
    · rw [hcons, Challenge.gateSlots_append, Challenge.gateSlots_append]; omega
    · rw [hcons, wires_append, wires_append]
      intro w hw
      rcases Finset.mem_union.mp hw with ha | hb
      · exact Finset.mem_union_left _ (h1.2.2.2.1 ha)
      · exact Finset.mem_union_right _ (h2.2.2.2.1 hb)
    · rw [hcons, gatePhysical_append, gatePhysical_append]
      exact fun ⟨hp1, hp2⟩ => ⟨h1.2.2.2.2.1 hp1, h2.2.2.2.2.1 hp2⟩
    · intro den s m hv
      obtain ⟨hr1, den', hv'⟩ := h1.2.2.2.2.2 den s (m.take (measurementCount [i])) hv
      rw [hcons, run_append rep rest, run_append [i] is, h1.2.1, hr1]
      exact h2.2.2.2.2.2 den' _ _ hv'

def initZeroEnv (trk : Wire → Bool) : List Wire → SymEnv
  | []      => []
  | w :: ws => if trk w then envSet (initZeroEnv trk ws) w (Val6.const false) else initZeroEnv trk ws

theorem envValid_empty (trk : Wire → Bool) (b : BasisState) :
    EnvValid trk 0 (fun _ => false) [] b :=
  ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩

def optProg (trk : Wire → Bool) (p : Program) (e : SymEnv) (n : Nat) : Program :=
  (optFwd trk p e n).1

theorem optFwd_props_of_meta (trk : Wire → Bool) (P' P : Program) (e : SymEnv)
    (n tF zF sF : Nat) (hP' : P' = optProg trk P e n) (hsz : sF ≤ zF)
    (hm : optMeta trk P e n 0 0 0 = (tF, zF, sF)) :
    toffoliCount P' + tF = toffoliCount P ∧
    measurementCount P' = measurementCount P ∧
    Challenge.gateSlots P' ≤ Challenge.gateSlots P ∧
    wires P' ⊆ wires P ∧
    (GatePhysical P → GatePhysical P') ∧
    (∀ den s m, EnvValid trk n den e s.basis → run P' m s = run P m s) := by
  subst hP'
  unfold optProg
  have hsnd := optFwd_sound trk P e n
  have hmeq := optMeta_eq trk P e n 0 0 0
  rcases hf : optFwd trk P e n with ⟨out, sT, zC, eS⟩
  rw [hf] at hsnd hmeq
  dsimp only at hsnd hmeq ⊢
  rw [hm] at hmeq
  rcases Prod.mk.injEq .. |>.mp hmeq with ⟨hsT, h2⟩
  rcases Prod.mk.injEq .. |>.mp h2 with ⟨hzC, heS⟩
  exact ⟨by have := hsnd.1; omega, hsnd.2.1, by have := hsnd.2.2.1; omega,
    hsnd.2.2.2.1, hsnd.2.2.2.2.1, hsnd.2.2.2.2.2⟩

theorem envValid_initZero (trk : Wire → Bool) (ws : List Wire) (b : BasisState)
    (hz : ∀ w ∈ ws, b w = false) :
    EnvValid trk 0 (fun _ => false) (initZeroEnv trk ws) b := by
  induction ws with
  | nil => exact envValid_empty trk b
  | cons w ws ih =>
    have ih' := ih (fun u hu => hz u (List.mem_cons_of_mem _ hu))
    simp only [initZeroEnv]
    by_cases htw : trk w = true
    · rw [if_pos htw]
      have hwb : writeBit b w false = b := by
        funext u
        by_cases huw : u = w
        · subst huw; rw [wb_self, hz u List.mem_cons_self]
        · exact wb_ne false huw
      have hs := envValid_set_write ih' htw (v := Val6.const false) (val := false) (fun _ h => nomatch h) rfl
      rwa [hwb] at hs
    · rw [if_neg htw]
      exact ih'

end ECDSAAdd.Entrant.Sym6Opt
end Sym6Optimizer


section
-- ===== MeasCut: measured clears of four chain ends in `foldRev` (-4 T) =====
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.MeasCut
open ECDSAAdd

/-! ## Quadratic polynomials over wires and their backward pullback -/

abbrev Mono := Wire × Wire
abbrev Poly := List Mono

def mval (m : Mono) (b : BasisState) : Bool := b m.1 && b m.2

def peval : Poly → BasisState → Bool
  | [], _ => false
  | m :: p, b => mval m b ^^ peval p b

/-- xor a monomial into a polynomial, cancelling an equal one. -/
def togRaw (m : Mono) : Poly → Poly
  | [] => [m]
  | n :: p => if n = m then p else n :: togRaw m p

theorem peval_togRaw (m : Mono) (p : Poly) (b : BasisState) :
    peval (togRaw m p) b = (mval m b ^^ peval p b) := by
  induction p with
  | nil => simp [togRaw, peval]
  | cons n p ih =>
    simp only [togRaw]
    split
    · next h => subst h; simp [peval]
    · simp only [peval, ih]
      cases mval m b <;> cases mval n b <;> cases peval p b <;> rfl

/-- orient a monomial -/
def nm (m : Mono) : Mono := if m.1 ≤ m.2 then m else (m.2, m.1)

theorem mval_nm (m : Mono) (b : BasisState) : mval (nm m) b = mval m b := by
  unfold nm; split
  · rfl
  · simp [mval, Bool.and_comm]

def tog (m : Mono) (p : Poly) : Poly := togRaw (nm m) p

theorem peval_tog (m : Mono) (p : Poly) (b : BasisState) :
    peval (tog m p) b = (mval m b ^^ peval p b) := by
  rw [tog, peval_togRaw, mval_nm]

def togs (q : Poly) (p : Poly) : Poly := q.foldr tog p

theorem peval_togs (q p : Poly) (b : BasisState) :
    peval (togs q p) b = (peval q b ^^ peval p b) := by
  induction q with
  | nil => simp [togs, peval]
  | cons m q ih =>
    have : togs (m :: q) p = tog m (togs q p) := rfl
    rw [this, peval_tog, ih]
    simp only [peval]
    cases mval m b <;> cases peval q b <;> cases peval p b <;> rfl

/-- Image of one monomial (over the state after `i`) as constant + polynomial over the state before `i`. -/
def subst (i : Instr) (m : Mono) : Option (Bool × Poly) :=
  match i with
  | .X a =>
    if m.1 = a then
      if m.2 = a then some (true, [m]) else some (false, [m, (m.2, m.2)])
    else if m.2 = a then some (false, [m, (m.1, m.1)]) else some (false, [m])
  | .CX c a =>
    if m.1 = a then
      if m.2 = a then some (false, [m, (c, c)]) else some (false, [m, (c, m.2)])
    else if m.2 = a then some (false, [m, (m.1, c)]) else some (false, [m])
  | .CCX c d a =>
    if m.1 = a then
      if m.2 = a then some (false, [m, (c, d)]) else none
    else if m.2 = a then none else some (false, [m])
  | .measureX a _ _ =>
    if m.1 = a then some (false, []) else if m.2 = a then some (false, []) else some (false, [m])

theorem correct_basis' (cs : List Correction) (s : State) : (correct cs s).basis = s.basis :=
  correct_basis cs s

theorem run_one_basis (i : Instr) (mt : List Bool) (s : State) (q : Wire) :
    (run [i] mt s).basis q =
      match i with
      | .X a => if q = a then !s.basis a else s.basis q
      | .CX c a => if q = a then (s.basis a ^^ s.basis c) else s.basis q
      | .CCX c d a => if q = a then (s.basis a ^^ (s.basis c && s.basis d)) else s.basis q
      | .measureX a _ _ => if q = a then false else s.basis q := by
  cases i with
  | X a => by_cases h : q = a <;> simp [run, writeBit, Function.update_apply, h]
  | CX c a => by_cases h : q = a <;> simp [run, writeBit, Function.update_apply, h]
  | CCX c d a => by_cases h : q = a <;> simp [run, writeBit, Function.update_apply, h]
  | measureX a c0 c1 =>
    by_cases h : q = a <;>
      simp [run, measureAndCorrect, correct_basis, writeBit, Function.update_apply, h]

theorem subst_sound (i : Instr) (m : Mono) (c : Bool) (q : Poly) (h : subst i m = some (c, q))
    (mt : List Bool) (s : State) :
    mval m (run [i] mt s).basis = (c ^^ peval q s.basis) := by
  obtain ⟨x, y⟩ := m
  cases i with
  | X a =>
    simp only [subst] at h
    simp only [mval, run_one_basis]
    by_cases hx : x = a <;> by_cases hy : y = a <;> simp [hx, hy] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      simp [peval, mval, hx, hy] <;>
      (try subst hx) <;> (try subst hy) <;>
      (cases s.basis x <;> cases s.basis y <;> simp_all)
  | CX cc a =>
    simp only [subst] at h
    simp only [mval, run_one_basis]
    by_cases hx : x = a <;> by_cases hy : y = a <;> simp [hx, hy] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      simp [peval, mval, hx, hy] <;>
      (try subst hx) <;> (try subst hy) <;>
      (cases s.basis x <;> cases s.basis y <;> cases s.basis cc <;> simp_all)
  | CCX cc d a =>
    simp only [subst] at h
    simp only [mval, run_one_basis]
    by_cases hx : x = a <;> by_cases hy : y = a <;> simp [hx, hy] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      simp [peval, mval, hx, hy] <;>
      (try subst hx) <;> (try subst hy) <;>
      (cases s.basis x <;> cases s.basis cc <;> cases s.basis d <;> simp_all)
  | measureX a c0 c1 =>
    simp only [subst] at h
    simp only [mval, run_one_basis]
    by_cases hx : x = a <;> by_cases hy : y = a <;> simp [hx, hy] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      simp [peval, mval, hx, hy]

/-- Pull a polynomial back through one instruction. -/
def pullI (i : Instr) : Poly → Option (Bool × Poly)
  | [] => some (false, [])
  | m :: p =>
    match subst i m, pullI i p with
    | some (c, q), some (c', p') => some (c ^^ c', togs q p')
    | _, _ => none

theorem pullI_sound (i : Instr) (p : Poly) (c : Bool) (p' : Poly) (h : pullI i p = some (c, p'))
    (mt : List Bool) (s : State) :
    peval p (run [i] mt s).basis = (c ^^ peval p' s.basis) := by
  induction p generalizing c p' with
  | nil => simp [pullI] at h; obtain ⟨rfl, rfl⟩ := h; simp [peval]
  | cons m p ih =>
    simp only [pullI] at h
    cases hs : subst i m with
    | none => simp [hs] at h
    | some cq =>
      obtain ⟨c1, q⟩ := cq
      cases hp : pullI i p with
      | none => simp [hs, hp] at h
      | some cp =>
        obtain ⟨c2, p2⟩ := cp
        simp [hs, hp] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [peval, subst_sound i m c1 q hs mt s, ih c2 p2 hp, peval_togs]
        cases c1 <;> cases c2 <;> cases peval q s.basis <;> cases peval p2 s.basis <;> rfl

/-- Pull back through a window given in REVERSE execution order, accumulating the constant. -/
def pullRC : Program → Bool → Poly → Option (Bool × Poly)
  | [], c, p => some (c, p)
  | i :: r, c, p =>
    match pullI i p with
    | some (c', p') => pullRC r (c ^^ c') p'
    | none => none

theorem pullRC_sound : ∀ (r : Program) (c : Bool) (p : Poly) (c' : Bool) (p' : Poly),
    pullRC r c p = some (c', p') →
    ∀ (mt : List Bool) (s : State), (c ^^ peval p (run r.reverse mt s).basis) = (c' ^^ peval p' s.basis) := by
  intro r
  induction r with
  | nil => intro c p c' p' h mt s; simp [pullRC] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | cons i r ih =>
    intro c p c' p' h mt s
    simp only [pullRC] at h
    cases hp : pullI i p with
    | none => simp [hp] at h
    | some cp =>
      obtain ⟨c1, p1⟩ := cp
      simp [hp] at h
      rw [List.reverse_cons, run_append]
      rw [pullI_sound i p c1 p1 hp, ← Bool.xor_assoc]
      exact ih (c ^^ c1) p1 c' p' h _ s

def pullR (r : Program) (p : Poly) : Option Poly :=
  match pullRC r false p with
  | some (false, p') => some p'
  | _ => none

theorem pullR_sound (r : Program) (p p' : Poly) (h : pullR r p = some p')
    (mt : List Bool) (s : State) : peval p (run r.reverse mt s).basis = peval p' s.basis := by
  unfold pullR at h
  split at h
  · next q hq =>
    simp at h; subst h
    have := pullRC_sound r false p false q hq mt s
    simpa using this
  · simp at h

/-! ## Phase bookkeeping -/

def corrVal : List Correction → BasisState → Bool
  | [], _ => false
  | .Z a :: cs, b => b a ^^ corrVal cs b
  | .CZ a c :: cs, b => (b a && b c) ^^ corrVal cs b

theorem correct_eq (cs : List Correction) (s : State) :
    correct cs s = ⟨s.phase ^^ corrVal cs s.basis, s.basis⟩ := by
  induction cs generalizing s with
  | nil => simp [correct, corrVal]
  | cons c cs ih =>
    cases c with
    | Z a => simp only [correct, ih, corrVal]; congr 1; cases s.phase <;> cases s.basis a <;> cases corrVal cs s.basis <;> rfl
    | CZ a d =>
      simp only [correct, ih, corrVal]; congr 1
      cases s.phase <;> cases (s.basis a && s.basis d) <;> cases corrVal cs s.basis <;> rfl

/-- Polynomial of a correction list, read on a state where `t` has been reset. -/
def corrPoly (t : Wire) : List Correction → Poly
  | [] => []
  | .Z a :: cs => if a = t then corrPoly t cs else tog (a, a) (corrPoly t cs)
  | .CZ a c :: cs => if a = t ∨ c = t then corrPoly t cs else tog (a, c) (corrPoly t cs)

theorem corrPoly_eval (t : Wire) (cs : List Correction) (b : BasisState) :
    peval (corrPoly t cs) b = corrVal cs (writeBit b t false) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | Z a =>
      simp only [corrPoly, corrVal]
      by_cases h : a = t
      · subst h; simp [ih, writeBit]
      · simp [h, peval_tog, ih, mval, writeBit, Function.update_of_ne h]
    | CZ a d =>
      simp only [corrPoly, corrVal]
      by_cases h : a = t ∨ d = t
      · rcases h with h | h
        · subst h; simp [ih, writeBit]
        · subst h; simp [ih, writeBit]
      · have ha : a ≠ t := fun e => h (Or.inl e)
        have hd : d ≠ t := fun e => h (Or.inr e)
        simp [h, peval_tog, ih, mval, writeBit, Function.update_of_ne ha, Function.update_of_ne hd]

theorem run_phase (p : Program) (m : List Bool) (d : Bool) (s : State) :
    run p m ⟨s.phase ^^ d, s.basis⟩ = ⟨(run p m s).phase ^^ d, (run p m s).basis⟩ := by
  induction p generalizing m s with
  | nil => rfl
  | cons i p ih =>
    cases i with
    | X a => simpa [run] using ih m ⟨s.phase, _⟩
    | CX c a => simpa [run] using ih m ⟨s.phase, _⟩
    | CCX c e a => simpa [run] using ih m ⟨s.phase, _⟩
    | measureX a c0 c1 =>
      simp only [run, measureAndCorrect, correct_eq]
      have := ih m.tail ⟨(s.phase ^^ (m.headD false && s.basis a)) ^^
        corrVal (if m.headD false = true then c1 else c0) (writeBit s.basis a false), writeBit s.basis a false⟩
      simp only at this
      rw [← this]; congr 2
      cases s.phase <;> cases d <;> cases (m.headD false && s.basis a) <;>
        cases corrVal (if m.headD false = true then c1 else c0) (writeBit s.basis a false) <;> rfl

theorem run_pad (p : Program) (m : List Bool) (k : Nat) (s : State) :
    run p (m ++ List.replicate k false) s = run p m s := by
  induction p generalizing m s k with
  | nil => rfl
  | cons i p ih =>
    cases i with
    | X a => simpa [run] using ih m k _
    | CX c a => simpa [run] using ih m k _
    | CCX c e a => simpa [run] using ih m k _
    | measureX a c0 c1 =>
      cases m with
      | nil =>
        cases k with
        | zero => rfl
        | succ k =>
          simp only [List.nil_append, List.replicate_succ, run, List.headD_cons, List.tail_cons, List.headD_nil, List.tail_nil]
          have := ih [] k (measureAndCorrect a c0 c1 false s)
          simpa using this
      | cons x m => simpa [run] using ih m k _

/-- exact-length version of a tape prefix -/
def padTo (m : List Bool) (n : Nat) : List Bool := m.take n ++ List.replicate (n - m.length) false

theorem padTo_length (m : List Bool) (n : Nat) : (padTo m n).length = n := by
  simp only [padTo, List.length_append, List.length_take, List.length_replicate]; omega

theorem run_padTo (p : Program) (m : List Bool) (s : State) :
    run p (padTo m (measurementCount p)) s = run p m s := by
  rw [padTo, run_pad, run_take]

theorem run_app_exact (p q : Program) (mp mq : List Bool) (s : State)
    (h : mp.length = measurementCount p) :
    run (p ++ q) (mp ++ mq) s = run q mq (run p mp s) := by
  rw [run_append, ← h, List.take_left, List.drop_left]

/-- In a program whose phase is restored for every tape, a measured wire equals its correction polynomial. -/
theorem meas_fact (A C : Program) (t : Wire) (c0 c1 : List Correction) (s : State)
    (hC : ∀ m, (run (A ++ .measureX t c0 c1 :: C) m s).phase = s.phase)
    (mA : List Bool) (hlen : mA.length = measurementCount A) :
    (run A mA s).basis t =
      (corrVal c1 (writeBit (run A mA s).basis t false) ^^ corrVal c0 (writeBit (run A mA s).basis t false)) := by
  have h1 := hC (mA ++ [true])
  have h0 := hC (mA ++ [false])
  rw [run_app_exact _ _ _ _ _ hlen] at h1 h0
  simp only [run, measureAndCorrect, correct_eq, List.headD_cons, List.tail_cons, Bool.true_and, Bool.false_and,
    Bool.xor_false, if_true, Bool.false_eq_true, if_false] at h1 h0
  set σ := run A mA s
  set b1 := writeBit σ.basis t false
  have e1 : (run C [] ⟨σ.phase ^^ (σ.basis t ^^ corrVal c1 b1), b1⟩).phase =
      ((run C [] ⟨σ.phase, b1⟩).phase ^^ (σ.basis t ^^ corrVal c1 b1)) :=
    congrArg State.phase (run_phase C [] (σ.basis t ^^ corrVal c1 b1) ⟨σ.phase, b1⟩)
  have e0 : (run C [] ⟨σ.phase ^^ corrVal c0 b1, b1⟩).phase =
      ((run C [] ⟨σ.phase, b1⟩).phase ^^ corrVal c0 b1) :=
    congrArg State.phase (run_phase C [] (corrVal c0 b1) ⟨σ.phase, b1⟩)
  rw [Bool.xor_assoc, e1] at h1
  rw [e0] at h0
  have : ((run C [] ⟨σ.phase, b1⟩).phase ^^ (σ.basis t ^^ corrVal c1 b1)) =
      ((run C [] ⟨σ.phase, b1⟩).phase ^^ corrVal c0 b1) := by rw [h1, h0]
  revert this
  cases (run C [] ⟨σ.phase, b1⟩).phase <;> cases σ.basis t <;> cases corrVal c1 b1 <;> cases corrVal c0 b1 <;> simp

/-! ## One site -/

def anchor (t : Wire) (c0 c1 : List Correction) : Poly :=
  tog (t, t) (togs (corrPoly t c0) (corrPoly t c1))

theorem site_fact (A W C : Program) (x y t : Wire) (c0 c1 : List Correction) (s : State)
    (hpull : pullR W.reverse (anchor t c0 c1) = some [(t, t)])
    (hC : ∀ m, (run (A ++ .CCX x y t :: (W ++ .measureX t c0 c1 :: C)) m s).phase = s.phase)
    (mA : List Bool) (hlen : mA.length = measurementCount A) :
    (run A mA s).basis t = ((run A mA s).basis x && (run A mA s).basis y) := by
  set σ := run A mA s with hσ
  set σ1 : State := ⟨σ.phase, writeBit σ.basis t (σ.basis t ^^ (σ.basis x && σ.basis y))⟩ with hσ1
  let mW := List.replicate (measurementCount W) false
  have hlenW : (mA ++ mW).length = measurementCount (A ++ .CCX x y t :: W) := by
    simp [mW, hlen, measurementCount, measurementCount_append]
  have hC' : ∀ m, (run ((A ++ .CCX x y t :: W) ++ .measureX t c0 c1 :: C) m s).phase = s.phase := by
    intro m; simpa [List.append_assoc] using hC m
  have hf := meas_fact (A ++ .CCX x y t :: W) C t c0 c1 s hC' (mA ++ mW) hlenW
  have hrun : run (A ++ .CCX x y t :: W) (mA ++ mW) s = run W mW σ1 := by
    rw [run_app_exact _ _ _ _ _ hlen]; rfl
  rw [hrun] at hf
  have hp := pullR_sound W.reverse _ _ hpull mW σ1
  rw [List.reverse_reverse] at hp
  have hz : peval (anchor t c0 c1) (run W mW σ1).basis = false := by
    rw [anchor, peval_tog, peval_togs, corrPoly_eval, corrPoly_eval, mval, hf]
    cases corrVal c1 (writeBit (run W mW σ1).basis t false) <;>
      cases corrVal c0 (writeBit (run W mW σ1).basis t false) <;> rfl
  rw [hz] at hp
  have ht1 : σ1.basis t = false := by
    have : peval [(t, t)] σ1.basis = σ1.basis t := by simp [peval, mval]
    rw [← this, ← hp]
  have : σ1.basis t = (σ.basis t ^^ (σ.basis x && σ.basis y)) := by simp [hσ1, writeBit]
  rw [this] at ht1
  revert ht1
  cases σ.basis t <;> cases (σ.basis x && σ.basis y) <;> simp

theorem site_refine (A W C : Program) (x y t : Wire) (c0 c1 : List Correction) (s : State)
    (hxt : x ≠ t) (hyt : y ≠ t)
    (hpull : pullR W.reverse (anchor t c0 c1) = some [(t, t)])
    (hC : ∀ m, (run (A ++ .CCX x y t :: (W ++ .measureX t c0 c1 :: C)) m s).phase = s.phase)
    (m' : List Bool) :
    ∃ m, run (A ++ .measureX t [] [.CZ x y] :: (W ++ .measureX t c0 c1 :: C)) m' s =
      run (A ++ .CCX x y t :: (W ++ .measureX t c0 c1 :: C)) m s := by
  let nA := measurementCount A
  let mA := padTo m' nA
  have hlen : mA.length = nA := padTo_length _ _
  refine ⟨mA ++ (m'.drop nA).tail, ?_⟩
  rw [run_app_exact _ _ _ _ _ hlen, run_append]
  have hA : run A (m'.take nA) s = run A mA s := by
    rw [show mA = padTo m' (measurementCount A) from rfl, run_padTo, run_take]
  rw [hA]
  have hf := site_fact A W C x y t c0 c1 s hpull hC mA hlen
  set σ := run A mA s
  simp only [run, measureAndCorrect, correct_eq, corrVal]
  congr 1
  simp only [State.mk.injEq]
  constructor
  · cases (List.drop nA m').headD false <;>
      simp [corrVal, writeBit, Function.update_of_ne hxt, Function.update_of_ne hyt, hf] <;>
      cases σ.phase <;> cases σ.basis x <;> cases σ.basis y <;> rfl
  · simp only [hf, Bool.xor_self]

/-! ## Scanning a stage -/

structure Site where
  k : Nat
  len : Nat
  x : Wire
  y : Wire
  t : Wire

def winOK (S : Program) (st : Site) : Bool :=
  match S.drop st.len with
  | .measureX t' c0 c1 :: _ =>
    decide (t' = st.t) && decide (st.x ≠ st.t) && decide (st.y ≠ st.t) &&
      decide (pullR (S.take st.len).reverse (anchor st.t c0 c1) = some [(st.t, st.t)])
  | _ => false

theorem winOK_spec (S : Program) (st : Site) (h : winOK S st = true) :
    ∃ W c0 c1 C, S = W ++ .measureX st.t c0 c1 :: C ∧ st.x ≠ st.t ∧ st.y ≠ st.t ∧
      pullR W.reverse (anchor st.t c0 c1) = some [(st.t, st.t)] := by
  unfold winOK at h
  split at h
  · next t' c0 c1 C hd =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, hx⟩, hy⟩, hp⟩ := h
    exact ⟨S.take st.len, c0, c1, C, by rw [← hd, List.take_append_drop], hx, hy, hp⟩
  · simp at h

def cutScan : Program → Nat → List Site → Option Program
  | S, _, [] => some S
  | [], _, _ :: _ => none
  | i :: S, pos, st :: sites =>
    if pos = st.k then
      match i with
      | .CCX x y t =>
        if x = st.x ∧ y = st.y ∧ t = st.t ∧ winOK S st = true then
          (cutScan S (pos + 1) sites).map (fun r => .measureX t [] [.CZ x y] :: r)
        else none
      | _ => none
    else (cutScan S (pos + 1) (st :: sites)).map (fun r => i :: r)

/-- Shape of a successful scan. -/
inductive Cut : Program → Program → Nat → Prop
  | done (S : Program) : Cut S S 0
  | keep (i : Instr) {S S' : Program} {n : Nat} : Cut S S' n → Cut (i :: S) (i :: S') n
  | site (x y t : Wire) (W : Program) (c0 c1 : List Correction) (C : Program) {S' : Program} {n : Nat}
      (hxt : x ≠ t) (hyt : y ≠ t)
      (hpull : pullR W.reverse (anchor t c0 c1) = some [(t, t)]) :
      Cut (W ++ .measureX t c0 c1 :: C) S' n →
      Cut (.CCX x y t :: (W ++ .measureX t c0 c1 :: C)) (.measureX t [] [.CZ x y] :: S') (n + 1)

theorem cutScan_cut : ∀ (S : Program) (pos : Nat) (sites : List Site) (S' : Program),
    cutScan S pos sites = some S' → Cut S S' sites.length := by
  intro S
  induction S with
  | nil =>
    intro pos sites S' h
    cases sites with
    | nil => simp [cutScan] at h; subst h; exact Cut.done _
    | cons st sites => simp [cutScan] at h
  | cons i S ih =>
    intro pos sites S' h
    cases sites with
    | nil => simp [cutScan] at h; subst h; exact Cut.done _
    | cons st sites =>
      simp only [cutScan] at h
      split at h
      · next hpos =>
        cases i with
        | CCX x y t =>
          simp only at h
          split at h
          · next hc =>
            obtain ⟨rfl, rfl, rfl, hw⟩ := hc
            cases hr : cutScan S (pos + 1) sites with
            | none => simp [hr] at h
            | some r =>
              simp [hr] at h; subst h
              obtain ⟨W, c0, c1, C, rfl, hx, hy, hp⟩ := winOK_spec S st hw
              exact Cut.site _ _ _ W c0 c1 C hx hy hp (ih _ _ _ hr)
          · simp at h
        | X a => simp at h
        | CX c a => simp at h
        | measureX a c0 c1 => simp at h
      · cases hr : cutScan S (pos + 1) (st :: sites) with
        | none => simp [hr] at h
        | some r => simp [hr] at h; subst h; exact Cut.keep i (ih _ _ _ hr)

theorem Cut.refine (B : Program) (s : State) {S S' : Program} {n : Nat} (h : Cut S S' n) :
    ∀ (A : Program), (∀ m, (run (A ++ (S ++ B)) m s).phase = s.phase) →
      ∀ m', ∃ m, run (A ++ (S' ++ B)) m' s = run (A ++ (S ++ B)) m s := by
  induction h with
  | done S => intro A _ m'; exact ⟨m', rfl⟩
  | keep i _ ih =>
    intro A hC m'
    have e : ∀ (T : Program), A ++ (i :: T ++ B) = (A ++ [i]) ++ (T ++ B) := by intro T; simp
    rw [e, e]
    exact ih (A ++ [i]) (by intro m; rw [← e]; exact hC m) m'
  | site x y t W c0 c1 C hxt hyt hpull _ ih =>
    intro A hC m'
    have e : ∀ (g : Instr) (T : Program), A ++ (g :: T ++ B) = (A ++ [g]) ++ (T ++ B) := by intro g T; simp
    have e2 : ∀ (g : Instr), A ++ (g :: (W ++ .measureX t c0 c1 :: C) ++ B) =
        A ++ g :: (W ++ .measureX t c0 c1 :: (C ++ B)) := by intro g; simp
    have hC0 : ∀ m, (run (A ++ .CCX x y t :: (W ++ .measureX t c0 c1 :: (C ++ B))) m s).phase = s.phase := by
      intro m; rw [← e2]; exact hC m
    have hC1 : ∀ m, (run ((A ++ [.measureX t [] [.CZ x y]]) ++ ((W ++ .measureX t c0 c1 :: C) ++ B)) m s).phase
        = s.phase := by
      intro m
      rw [← e, e2]
      obtain ⟨m0, h0⟩ := site_refine A W (C ++ B) x y t c0 c1 s hxt hyt hpull hC0 m
      rw [h0]; exact hC0 m0
    obtain ⟨m1, h1⟩ := ih (A ++ [.measureX t [] [.CZ x y]]) hC1 m'
    obtain ⟨m0, h0⟩ := site_refine A W (C ++ B) x y t c0 c1 s hxt hyt hpull hC0 m1
    refine ⟨m0, ?_⟩
    rw [e, h1, ← e, e2, h0, ← e2]

theorem Cut.toffoli {S S' : Program} {n : Nat} (h : Cut S S' n) : toffoliCount S' + n = toffoliCount S := by
  induction h with
  | done S => rfl
  | keep i _ ih => cases i <;> simp only [toffoliCount] <;> omega
  | site x y t W c0 c1 C _ _ _ _ ih => simp only [toffoliCount]; omega

theorem Cut.measurements {S S' : Program} {n : Nat} (h : Cut S S' n) :
    measurementCount S' = measurementCount S + n := by
  induction h with
  | done S => rfl
  | keep i _ ih => cases i <;> simp only [measurementCount] <;> omega
  | site x y t W c0 c1 C _ _ _ _ ih => simp only [measurementCount]; omega

theorem gateSlots_cons (i : Instr) (p : Program) :
    Challenge.gateSlots (i :: p) = Challenge.instructionSlots i + Challenge.gateSlots p := by
  simp [Challenge.gateSlots]

theorem Cut.slots {S S' : Program} {n : Nat} (h : Cut S S' n) :
    Challenge.gateSlots S' = Challenge.gateSlots S + n := by
  induction h with
  | done S => rfl
  | keep i _ ih => rw [gateSlots_cons, gateSlots_cons, ih]; omega
  | site x y t W c0 c1 C _ _ _ _ ih =>
    rw [gateSlots_cons, gateSlots_cons, ih]
    show 1 + 0 + 1 + (Challenge.gateSlots (W ++ Instr.measureX t c0 c1 :: C) + _) = 1 + Challenge.gateSlots (W ++ Instr.measureX t c0 c1 :: C) + (_ + 1)
    omega

theorem Cut.wires_sub {S S' : Program} {n : Nat} (h : Cut S S' n) : ECDSAAdd.wires S' ⊆ ECDSAAdd.wires S := by
  induction h with
  | done S => exact Finset.Subset.refl _
  | keep i _ ih => simp only [ECDSAAdd.wires]; exact Finset.union_subset_union (Finset.Subset.refl _) ih
  | site x y t W c0 c1 C _ _ _ _ ih =>
    simp only [ECDSAAdd.wires]
    refine Finset.union_subset_union ?_ ih
    intro q hq
    simp only [Instr.wires, correctionWires, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert,
      Finset.notMem_empty, or_false, false_or] at hq ⊢
    rcases hq with rfl | rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

theorem Cut.physical {S S' : Program} {n : Nat} (h : Cut S S' n) (hp : ECDSAAdd.Arithmetic.GatePhysical S) : ECDSAAdd.Arithmetic.GatePhysical S' := by
  induction h with
  | done S => exact hp
  | keep i _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hp _ List.mem_cons_self
    · exact ih (fun j hj => hp j (List.mem_cons_of_mem _ hj)) j hj
  | site x y t W c0 c1 C _ _ _ _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact trivial
    · exact ih (fun j hj => hp j (List.mem_cons_of_mem _ hj)) j hj

/-! ## Refinement bundle -/

structure Ref (P P' : Program) (n : Nat) : Prop where
  sim : ∀ s : State, (∀ m, (run P m s).phase = s.phase) → ∀ m', ∃ m, run P' m' s = run P m s
  tof : toffoliCount P' + n = toffoliCount P
  mc : measurementCount P' = measurementCount P + n
  sl : Challenge.gateSlots P' = Challenge.gateSlots P + n
  ws : ECDSAAdd.wires P' ⊆ ECDSAAdd.wires P
  ph : ECDSAAdd.Arithmetic.GatePhysical P → ECDSAAdd.Arithmetic.GatePhysical P'

theorem Ref.of_cut (A B : Program) {S S' : Program} {n : Nat} (h : Cut S S' n) :
    Ref (A ++ (S ++ B)) (A ++ (S' ++ B)) n where
  sim s hC m' := h.refine B s A hC m'
  tof := by simp only [toffoliCount_append]; have := h.toffoli; omega
  mc := by simp only [measurementCount_append]; have := h.measurements; omega
  sl := by simp only [Challenge.gateSlots_append]; have := h.slots; omega
  ws := by
    simp only [wires_append]
    exact Finset.union_subset_union (Finset.Subset.refl _)
      (Finset.union_subset_union h.wires_sub (Finset.Subset.refl _))
  ph hp := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact hp i (List.mem_append_left _ hi)
    · rcases List.mem_append.mp hi with hi | hi
      · exact h.physical (fun j hj => hp j (List.mem_append_right _ (List.mem_append_left _ hj))) i hi
      · exact hp i (List.mem_append_right _ (List.mem_append_right _ hi))

theorem Ref.trans {P Q R : Program} {a b : Nat} (h1 : Ref P Q a) (h2 : Ref Q R b) : Ref P R (a + b) where
  sim s hC m' := by
    have hQ : ∀ m, (run Q m s).phase = s.phase := by
      intro m; obtain ⟨m0, e⟩ := h1.sim s hC m; rw [e]; exact hC m0
    obtain ⟨m1, e1⟩ := h2.sim s hQ m'
    obtain ⟨m0, e0⟩ := h1.sim s hC m1
    exact ⟨m0, e1.trans e0⟩
  tof := by have := h1.tof; have := h2.tof; omega
  mc := by have := h1.mc; have := h2.mc; omega
  sl := by have := h1.sl; have := h2.sl; omega
  ws := h2.ws.trans h1.ws
  ph hp := h2.ph (h1.ph hp)

theorem Ref.cast {P Q P' Q' : Program} {n : Nat} (h : Ref P Q n) (eP : P = P') (eQ : Q = Q') : Ref P' Q' n := by
  subst eP; subst eQ; exact h

/-- Tail-recursive acceptance test for `cutScan`. -/
def scanOK : Program → Nat → List Site → Bool
  | _, _, [] => true
  | [], _, _ :: _ => false
  | i :: S, pos, st :: sites =>
    if pos = st.k then
      match i with
      | .CCX x y t =>
        (decide (x = st.x ∧ y = st.y ∧ t = st.t) && winOK S st) && scanOK S (pos + 1) sites
      | _ => false
    else scanOK S (pos + 1) (st :: sites)

theorem scanOK_some : ∀ (S : Program) (pos : Nat) (sites : List Site),
    scanOK S pos sites = true → ∃ S', cutScan S pos sites = some S' := by
  intro S
  induction S with
  | nil =>
    intro pos sites h
    cases sites with
    | nil => exact ⟨_, rfl⟩
    | cons st sites => simp [scanOK] at h
  | cons i S ih =>
    intro pos sites h
    cases sites with
    | nil => exact ⟨_, rfl⟩
    | cons st sites =>
      simp only [scanOK] at h
      simp only [cutScan]
      split at h
      · next hpos =>
        rw [if_pos hpos]
        cases i with
        | CCX x y t =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨⟨hx, hy, ht⟩, hw⟩, hr⟩ := h
          obtain ⟨r, hr'⟩ := ih _ _ hr
          refine ⟨.measureX t [] [.CZ x y] :: r, ?_⟩
          simp only [hx, hy, ht, hw, hr', and_self, if_true, Option.map_some]
        | X a => simp at h
        | CX c a => simp at h
        | measureX a c0 c1 => simp at h
      · next hpos =>
        rw [if_neg hpos]
        obtain ⟨r, hr'⟩ := ih _ _ h
        exact ⟨i :: r, by simp [hr']⟩

theorem cut_of_scanOK (S : Program) (sites : List Site) (h : scanOK S 0 sites = true) :
    Cut S ((cutScan S 0 sites).getD S) sites.length := by
  obtain ⟨r, hr⟩ := scanOK_some S 0 sites h
  rw [hr]
  exact cutScan_cut S 0 sites r hr

/-! ## Long windows

`cutScan` wraps its output in `Option.map` at every position, so reading a cut stage inside `decide +kernel`
first unwinds that whole recursion, which overflows the stack for stages cut thousands of instructions in.
`cutApply` builds the same program lazily, and `getD_cutScan_eq` rewrites one into the other.

A single `winOK` window of more than about 1,500 instructions also overflows. `pullRC` leaves the accumulated
constant and polynomial as unevaluated terms that the final comparison forces all at once. `chainOK` checks
the window in chunks, each against a stated literal state, which keeps the forcing depth at the chunk length.
`cut_at` turns one such certified site into a `Cut`. -/

/-- The program `cutScan` produces, built lazily (no `Option` wrapper), so the kernel can read it element by element. -/
def cutApply : Program → Nat → List Site → Program
  | S, _, [] => S
  | [], _, _ :: _ => []
  | i :: S, pos, st :: sites =>
    if pos = st.k then
      match i with
      | .CCX x y t => .measureX t [] [.CZ x y] :: cutApply S (pos + 1) sites
      | _ => i :: cutApply S (pos + 1) sites
    else i :: cutApply S (pos + 1) (st :: sites)

theorem cutScan_eq_cutApply : ∀ (S : Program) (pos : Nat) (sites : List Site) (S' : Program),
    cutScan S pos sites = some S' → S' = cutApply S pos sites := by
  intro S
  induction S with
  | nil =>
    intro pos sites S' h
    cases sites with
    | nil => simp only [cutScan, Option.some.injEq] at h; subst h; rfl
    | cons st sites => simp [cutScan] at h
  | cons i S ih =>
    intro pos sites S' h
    cases sites with
    | nil => simp only [cutScan, Option.some.injEq] at h; subst h; rfl
    | cons st sites =>
      simp only [cutScan] at h
      simp only [cutApply]
      split at h
      · next hpos =>
        rw [if_pos hpos]
        cases i with
        | CCX x y t =>
          simp only at h ⊢
          split at h
          · cases hr : cutScan S (pos + 1) sites with
            | none => simp [hr] at h
            | some r => simp [hr] at h; subst h; rw [ih _ _ _ hr]
          · simp at h
        | X a => simp at h
        | CX c a => simp at h
        | measureX a c0 c1 => simp at h
      · next hpos =>
        rw [if_neg hpos]
        cases hr : cutScan S (pos + 1) (st :: sites) with
        | none => simp [hr] at h
        | some r => simp [hr] at h; subst h; rw [ih _ _ _ hr]

theorem getD_cutScan_eq (S : Program) (sites : List Site) (h : scanOK S 0 sites = true) :
    (cutScan S 0 sites).getD S = cutApply S 0 sites := by
  obtain ⟨r, hr⟩ := scanOK_some S 0 sites h
  rw [hr, Option.getD_some]
  exact cutScan_eq_cutApply S 0 sites r hr

theorem pullRC_append (a b : Program) (c : Bool) (p : Poly) :
    pullRC (a ++ b) c p = (pullRC a c p).bind (fun q => pullRC b q.1 q.2) := by
  induction a generalizing c p with
  | nil => rfl
  | cons i a ih =>
    simp only [List.cons_append, pullRC]
    cases h : pullI i p with
    | none => rfl
    | some q => exact ih _ _

theorem pullRC_split (W : Program) (n : Nat) (c : Bool) (p : Poly) :
    pullRC W.reverse c p = (pullRC (W.drop n).reverse c p).bind (fun q => pullRC (W.take n).reverse q.1 q.2) := by
  conv_lhs => rw [← List.take_append_drop n W, List.reverse_append]
  exact pullRC_append _ _ c p

/-- Chunked pullback certificate. Each entry `(n, c', p')` claims that pulling `(c, p)` back through the suffix
`W.drop n` gives exactly `(c', p')`; the check then continues on the prefix `W.take n` from that literal state. -/
def chainOK : Program → Bool → Poly → List (Nat × Bool × Poly) → Bool → Poly → Bool
  | W, c, p, [], cf, pf => decide (pullRC W.reverse c p = some (cf, pf))
  | W, c, p, (n, c', p') :: rest, cf, pf =>
    decide (pullRC (W.drop n).reverse c p = some (c', p')) && chainOK (W.take n) c' p' rest cf pf

theorem chainOK_sound : ∀ (cs : List (Nat × Bool × Poly)) (W : Program) (c : Bool) (p : Poly) (cf : Bool) (pf : Poly),
    chainOK W c p cs cf pf = true → pullRC W.reverse c p = some (cf, pf)
  | [], W, c, p, cf, pf, h => by simpa [chainOK] using h
  | (n, c', p') :: rest, W, c, p, cf, pf, h => by
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [pullRC_split W n, h.1]
    exact chainOK_sound rest (W.take n) c' p' cf pf h.2

theorem pullR_of_chainOK (W : Program) (P q : Poly) (cs : List (Nat × Bool × Poly))
    (h : chainOK W false P cs false q = true) : pullR W.reverse P = some q := by
  unfold pullR; rw [chainOK_sound cs W false P false q h]

theorem Cut.prefix : ∀ (A : Program) {S S' : Program} {n : Nat}, Cut S S' n → Cut (A ++ S) (A ++ S') n
  | [], _, _, _, h => h
  | i :: A, _, _, _, h => Cut.keep i (Cut.prefix A h)

/-- A single measured clear at offset `k` of `P`, certified by the measurement `len` instructions later. -/
theorem cut_at (P : Program) (k len : Nat) (x y t : Wire) (c0 c1 : List Correction)
    (hk : P[k]? = some (.CCX x y t)) (hm : P[k + 1 + len]? = some (.measureX t c0 c1))
    (hxt : x ≠ t) (hyt : y ≠ t)
    (hpull : pullR ((P.drop (k + 1)).take len).reverse (anchor t c0 c1) = some [(t, t)]) :
    Cut P (P.take k ++ .measureX t [] [.CZ x y] :: P.drop (k + 1)) 1 := by
  have hk' : P.drop k = .CCX x y t :: P.drop (k + 1) := by
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hk
    rw [List.drop_eq_getElem_cons hlt, he]
  have hdd : (P.drop (k + 1)).drop len = P.drop (k + 1 + len) := by
    rw [List.drop_drop]
  have hm' : (P.drop (k + 1)).drop len = .measureX t c0 c1 :: P.drop (k + 1 + len + 1) := by
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hm
    rw [hdd, List.drop_eq_getElem_cons hlt, he]
  have hW : P.drop (k + 1) = (P.drop (k + 1)).take len ++ .measureX t c0 c1 :: P.drop (k + 1 + len + 1) := by
    rw [← hm', List.take_append_drop]
  have hc : Cut (.CCX x y t :: ((P.drop (k + 1)).take len ++ .measureX t c0 c1 :: P.drop (k + 1 + len + 1)))
      (.measureX t [] [.CZ x y] :: ((P.drop (k + 1)).take len ++ .measureX t c0 c1 :: P.drop (k + 1 + len + 1))) 1 :=
    Cut.site x y t _ c0 c1 _ hxt hyt hpull (Cut.done _)
  rw [← hW] at hc
  have h2 := Cut.prefix (P.take k) hc
  rw [← hk', List.take_append_drop] at h2
  exact h2

end ECDSAAdd.Entrant.MeasCut
end


section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OptSquareR34SuperWire

open ECDSAAdd Challenge ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic StairSiteAvoidance
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7
open ECDSAAdd.Entrant.MeasCut

def lFast_R34 : LeafRegs := ⟨[4180, 4115, 4263, 4264, 4265, 4183, 4266, 4182, 4267, 4181, 4268, 4247, 4269, 4248, 4270, 4249, 4271, 4250, 4272, 4472, 4273, 4477, 4274, 4473, 4275, 4476, 4276, 4474, 4277, 4475, 4278, 4246, 4279, 4311, 4280, 4310, 4281, 4309, 4282, 4308, 4283, 4307, 4284, 4306, 4285, 4305, 4286, 4304, 4287, 4303, 4288, 4302, 4289, 4301, 4290, 4300, 4291, 4299, 4292, 4298, 4293, 4297, 4294, 4296, 4295, 5636, 5635, 5634, 5633, 5632, 5631, 5630, 5629, 5628, 5627, 5626, 5625, 5624, 5623, 5622, 5621, 5620, 5619, 5618, 5617, 5616, 5615, 5614, 5613, 5612, 5611, 5610, 5609, 5608, 5607, 5606, 5605, 5604, 5603, 5602, 5601, 5600, 5599, 5598, 5597, 5596, 5595, 5594, 5593, 5592, 5591, 5590, 5555, 5556, 5554, 5557, 5553, 5558, 5552, 5559, 5551, 5560, 5550, 5561, 5549], [4312, 4313, 4314, 4315, 4316, 4317, 4318, 4319, 4320, 4321, 4322, 4323, 4324, 4325, 4326, 4327, 4328, 4329, 4330, 4331, 4332, 4333, 4334, 4335, 4336, 4337, 4338, 4339, 4340, 4341, 4342, 4343, 4344, 4345, 4346, 4347, 4348, 4349, 4350, 4351, 4352, 4353, 4354, 4355, 4356, 4357, 4358, 4359, 4360, 4361, 4362, 4363, 4364, 4365, 4366, 4367, 4368, 4369, 4370, 4371, 4372, 4373, 4374, 4375, 4376, 4377, 4378, 4379, 4380, 4381, 4382, 4383, 4384, 4385, 4386, 4387, 4388, 4389, 4390, 4391, 4392, 4393, 4394, 4395, 4396, 4397, 4398, 4399, 4400, 4401, 4402, 4403, 4404, 4405, 4406, 4407, 4408, 4409, 4410, 4411, 4412, 4413, 4414, 4415, 4416, 4417, 4418, 4419, 4420, 4421, 4422, 4423, 4424, 4425, 4426, 4427, 4428, 4429, 4430, 4431, 4432, 4433, 4434, 4435, 4436, 4437, 4438, 4439, 4440, 4441, 4442, 4443], [4893, 4892, 4891, 4890, 4889, 4888, 4887, 4886, 4832, 4629, 4628, 4627, 4626, 4625, 4624, 4623, 4622, 4621, 4620, 4619, 4618, 4617, 4616, 4615, 4614, 4613, 4612, 4611, 4610, 4609, 4608, 4607, 4606, 4605, 4604, 4603, 4602, 4601, 4600, 4599, 4598, 4597, 4596, 4595, 4594, 4593, 4592, 4591, 4590, 4589, 4588, 4587, 4586, 4585, 4584, 4583, 4582, 4581, 4580, 4579, 4578, 4577, 4576, 4575, 4574, 4573, 4572, 4571, 4570, 4569, 4568, 4567, 4566, 4565, 4564, 4563, 4562, 4561, 4560, 4559, 4558, 4557, 4556, 4555, 4554, 4553, 4552, 4551, 4550, 4549, 4548, 4547, 4546, 4545, 4544, 4543, 4542, 4541, 4540, 4539, 4538, 4537, 4536, 4535, 4534, 4533, 4532, 4531, 4530, 4529, 4528, 4527, 4526, 4525, 4524, 4523, 4522, 4521, 4520, 4519, 4518, 4517, 4516, 4515, 4514, 4513, 4512, 4511, 4510, 4509], [4251, 5030, 5031, 5032, 5096, 5033, 5095, 5034, 5094, 5035, 5093, 5036, 5092, 5037, 5091, 5038, 5090, 5039, 5089, 5040, 5088, 5041, 5087, 5042, 5086, 5043, 5085, 5044, 5084, 5045, 5083, 5046, 5082, 5047, 5081, 5048, 5080, 5049, 5079, 5050, 5078, 5051, 5077, 5052, 5076, 5053, 5075, 5054, 5074, 5055, 5073, 5056, 5072, 5057, 5071, 5058, 5070, 5059, 5069, 5060, 5068, 5061, 5067, 5062, 5066, 5063, 5065, 5064, 5452, 5451, 5450, 5449, 5448, 5447, 5446, 5445, 5444, 5443, 5442, 5441, 5440, 5439, 5438, 5437, 5436, 5435, 5434, 5433, 5432, 5431, 5430, 5429, 5428, 5427, 5426, 5425, 5424, 5423, 5422, 5421, 5420, 5419, 5418, 5417, 5416, 5415, 5414, 5413, 5412, 5411, 5410, 5409, 5408, 5407, 5406, 5405, 5404, 5403, 5402, 5399, 5143, 5142, 5141, 5140, 5139, 5138, 5137, 5136, 5135, 5134, 5133, 5132, 5131, 5130, 5129, 5128], [5028, 5027, 5127, 5026, 5126, 5025, 5125, 5024, 5124, 5023, 5123, 5022, 5122, 5020, 5121, 5018, 5120, 5017, 5119, 5015, 5118, 5013, 5117, 5012, 5116, 5010, 5115, 5008, 5114, 5007, 5113, 5005, 5112, 5003, 5111, 5002, 5110, 5000, 4958, 4998, 4959, 4997, 4960, 4995, 4961, 4993, 4962, 4992, 4963, 4990, 4965, 4988, 4967, 4987, 4968, 4985, 4970, 4983, 4972, 4982, 4973, 4980, 4975, 4978, 4977, 5453, 5454, 5455, 5456, 5457, 5458, 5459, 5460, 5461, 5462, 5463, 5464, 5465, 5466, 5467, 5468, 5469, 5470, 5471, 5472, 5473, 5474, 5475, 5476, 5477, 5478, 5479, 5480, 5481, 5482, 5483, 5484, 5485, 5486, 5487, 5488, 5489, 5490, 5491, 5492, 5493, 5494, 5495, 5496, 5497, 5498, 5499, 5500, 5501, 5502, 5503, 5504, 5505, 5506, 5507, 5508, 5509, 5510, 5511, 5512, 5513, 5514, 5515, 5516, 5517, 5518, 5519, 5520, 5521, 5522], [4478, 4471, 4479, 4470, 4480, 4469, 4481, 4468, 4482, 4467, 4483, 4466, 4484, 4465, 4485, 4464, 4486, 4463, 4487, 4462, 4488, 4461, 4489, 4460, 4490, 4459, 4491, 4458, 4492, 4457, 4493, 4456, 4494, 4455, 4495, 4454, 4496, 4453, 4497, 4452, 4498, 4451, 4499, 4450, 4500, 4449, 4501, 4448, 4502, 4447, 4503, 4446, 4504, 4445, 4505, 4444, 4506, 4507, 4508, 4957, 4956, 4955, 4894, 4954, 4895, 4953, 4896, 4952, 4897, 4951, 4898, 4950, 4899, 4949, 4900, 4948, 4901, 4947, 4902, 4946, 4903, 4945, 4904, 4944, 4905, 4943, 4906, 4942, 4907, 4941, 4908, 4940, 4909, 4939, 4910, 4938, 4911, 4937, 4912, 4936, 4913, 4935, 4914, 4934, 4915, 4933, 4916, 4932, 4917, 4931, 4918, 4930, 4919, 4929, 4920, 4928, 4921, 4927, 4922, 4926, 4923, 4925, 4924, 5109, 5108, 5107, 5106, 5105, 5104, 5103, 5102, 5101, 5100, 5099, 5098, 5097], [4179, 4178, 4177, 4176, 4175, 4174, 4173, 4172, 4171, 4170, 4169, 4168, 4167, 4166, 4165, 4164, 4163, 4162, 4161, 4160, 4159, 4158, 4157, 4156, 4155, 4154, 4153, 4152, 4151, 4150, 4149, 4148, 4147, 4146, 4145, 4144, 4143, 4142, 4141, 4140, 4139, 4138, 4137, 4136, 4135, 4134, 4133, 4132, 4131, 4130, 4129, 4128, 4127, 4126, 4125, 4124, 4123, 4122, 4121, 4120, 4119, 4118, 4117, 4116, 4245, 4244, 4243, 4242, 4241, 4240, 4239, 4238, 4237, 4236, 4235, 4234, 4233, 4232, 4231, 4230, 4229, 4228, 4227, 4226, 4225, 4224, 4223, 4222, 4221, 4220, 4219, 4218, 4217, 4216, 4215, 4214, 4213, 4212, 4211, 4210, 4209, 4208, 4207, 4206, 4205, 4204, 4203, 4202, 4201, 4200, 4199, 4198, 4197, 4196, 4195, 4194, 4193, 4192, 4191, 4190, 4189, 4188, 4187, 4186, 4185, 4184]⟩
def p37Fast_R34 : Pool := [4258, 4257, 4256, 5562, 4255, 5548, 4254, 5563, 4253, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5544, 5524, 5567, 5586, 5543, 5525, 5568, 5585, 5542, 5526, 5569, 5584, 5541, 5527, 5570, 5583, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5575, 5578, 5535, 5533, 5576, 5577, 5534, 4259, 4260, 4261, 4262, 5637, 5638, 5639, 5640, 5641, 5642, 5643, 5644, 5645, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5654, 5655]
def iRegsFast_R34 : InterpRegs := ⟨[4180, 4115, 4263, 4264, 4265, 4183, 4266, 4182, 4267, 4181, 4268, 4247, 4269, 4248, 4270, 4249, 4271, 4250, 4272, 4472, 4273, 4477, 4274, 4473, 4275, 4476, 4276, 4474, 4277, 4475, 4278, 4246, 4279, 4311, 4280, 4310, 4281, 4309, 4282, 4308, 4283, 4307, 4284, 4306, 4285, 4305, 4286, 4304, 4287, 4303, 4288, 4302, 4289, 4301, 4290, 4300, 4291, 4299, 4292, 4298, 4293, 4297, 4294, 4296, 4295, 5636, 5635, 5634, 5633, 5632, 5631, 5630, 5629, 5628, 5627, 5626, 5625, 5624, 5623, 5622, 5621, 5620, 5619, 5618, 5617, 5616, 5615, 5614, 5613, 5612, 5611, 5610, 5609, 5608, 5607, 5606, 5605, 5604, 5603, 5602, 5601, 5600, 5599, 5598, 5597, 5596, 5595, 5594, 5593, 5592, 5591, 5590, 5555, 5556, 5554, 5557, 5553, 5558, 5552, 5559, 5551, 5560, 5550, 5561, 5549], [5026, 5126, 5025, 5125, 5024, 5124, 5023, 5123, 5022, 5122, 5020, 5121, 5018, 5120, 5017, 5119, 5015, 5118, 5013, 5117, 5012, 5116, 5010, 5115, 5008, 5114, 5007, 5113, 5005, 5112, 5003, 5111, 5002, 5110, 5000, 4958, 4998, 4959, 4997, 4960, 4995, 4961, 4993, 4962, 4992, 4963, 4990, 4965, 4988, 4967, 4987, 4968, 4985, 4970, 4983, 4972, 4982, 4973, 4980, 4975, 4978, 4977, 5453, 5454, 5455, 5456, 5457, 5458, 5459, 5460, 5461, 5462, 5463, 5464, 5465, 5466, 5467, 5468, 5469, 5470, 5471, 5472, 5473, 5474, 5475, 5476, 5477, 5478, 5479, 5480, 5481, 5482, 5483, 5484, 5485, 5486, 5487, 5488, 5489, 5490, 5491, 5492, 5493, 5494, 5495, 5496, 5497, 5498, 5499, 5500, 5501, 5502, 5503, 5504, 5505, 5506, 5507, 5508, 5509, 5510, 5511, 5512, 5513, 5514, 5515, 5516, 5517, 5518], [4312, 4313, 4314, 4315, 4316, 4317, 4318, 4319, 4320, 4321, 4322, 4323, 4324, 4325, 4326, 4327, 4328, 4329, 4330, 4331, 4332, 4333, 4334, 4335, 4336, 4337, 4338, 4339, 4340, 4341, 4342, 4343, 4344, 4345, 4346, 4347, 4348, 4349, 4350, 4351, 4352, 4353, 4354, 4355, 4356, 4357, 4358, 4359, 4360, 4361, 4362, 4363, 4364, 4365, 4366, 4367, 4368, 4369, 4370, 4371, 4372, 4373, 4374, 4375, 4376, 4377, 4378, 4379, 4380, 4381, 4382, 4383, 4384, 4385, 4386, 4387, 4388, 4389, 4390, 4391, 4392, 4393, 4394, 4395, 4396, 4397, 4398, 4399, 4400, 4401, 4402, 4403, 4404, 4405, 4406, 4407, 4408, 4409, 4410, 4411, 4412, 4413, 4414, 4415, 4416, 4417, 4418, 4419, 4420, 4421, 4422, 4423, 4424, 4425, 4426, 4427, 4428, 4429, 4430, 4431, 4432, 4433, 4434, 4435, 4436, 4437, 4438, 4439, 4440, 4441], [4892, 4891, 4890, 4889, 4888, 4887, 4886, 4832, 4629, 4628, 4627, 4626, 4625, 4624, 4623, 4622, 4621, 4620, 4619, 4618, 4617, 4616, 4615, 4614, 4613, 4612, 4611, 4610, 4609, 4608, 4607, 4606, 4605, 4604, 4603, 4602, 4601, 4600, 4599, 4598, 4597, 4596, 4595, 4594, 4593, 4592, 4591, 4590, 4589, 4588, 4587, 4586, 4585, 4584, 4583, 4582, 4581, 4580, 4579, 4578, 4577, 4576, 4575, 4574, 4573, 4572, 4571, 4570, 4569, 4568, 4567, 4566, 4565, 4564, 4563, 4562, 4561, 4560, 4559, 4558, 4557, 4556, 4555, 4554, 4553, 4552, 4551, 4550, 4549, 4548, 4547, 4546, 4545, 4544, 4543, 4542, 4541, 4540, 4539, 4538, 4537, 4536, 4535, 4534, 4533, 4532, 4531, 4530, 4529, 4528, 4527, 4526, 4525, 4524, 4523, 4522, 4521, 4520, 4519, 4518, 4517, 4516, 4515, 4514, 4513, 4512, 4511, 4510, 4509, 4258], [5031, 5032, 5096, 5033, 5095, 5034, 5094, 5035, 5093, 5036, 5092, 5037, 5091, 5038, 5090, 5039, 5089, 5040, 5088, 5041, 5087, 5042, 5086, 5043, 5085, 5044, 5084, 5045, 5083, 5046, 5082, 5047, 5081, 5048, 5080, 5049, 5079, 5050, 5078, 5051, 5077, 5052, 5076, 5053, 5075, 5054, 5074, 5055, 5073, 5056, 5072, 5057, 5071, 5058, 5070, 5059, 5069, 5060, 5068, 5061, 5067, 5062, 5066, 5063, 5065, 5064, 5452, 5451, 5450, 5449, 5448, 5447, 5446, 5445, 5444, 5443, 5442, 5441, 5440, 5439, 5438, 5437, 5436, 5435, 5434, 5433, 5432, 5431, 5430, 5429, 5428, 5427, 5426, 5425, 5424, 5423, 5422, 5421, 5420, 5419, 5418, 5417, 5416, 5415, 5414, 5413, 5412, 5411, 5410, 5409, 5408, 5407, 5406, 5405, 5404, 5403, 5402, 5399, 5143, 5142, 5141, 5140, 5139, 5138, 5137, 5136, 5135, 5134, 5133, 5132, 5131], [4479, 4470, 4480, 4469, 4481, 4468, 4482, 4467, 4483, 4466, 4484, 4465, 4485, 4464, 4486, 4463, 4487, 4462, 4488, 4461, 4489, 4460, 4490, 4459, 4491, 4458, 4492, 4457, 4493, 4456, 4494, 4455, 4495, 4454, 4496, 4453, 4497, 4452, 4498, 4451, 4499, 4450, 4500, 4449, 4501, 4448, 4502, 4447, 4503, 4446, 4504, 4445, 4505, 4444, 4506, 4507, 4508, 4957, 4956, 4955, 4894, 4954, 4895, 4953, 4896, 4952, 4897, 4951, 4898, 4950, 4899, 4949, 4900, 4948, 4901, 4947, 4902, 4946, 4903, 4945, 4904, 4944, 4905, 4943, 4906, 4942, 4907, 4941, 4908, 4940, 4909, 4939, 4910, 4938, 4911, 4937, 4912, 4936, 4913, 4935, 4914, 4934, 4915, 4933, 4916, 4932, 4917, 4931, 4918, 4930, 4919, 4929, 4920, 4928, 4921, 4927, 4922, 4926, 4923, 4925, 4924, 5109, 5108, 5107, 5106, 5105, 5104, 5103], [4179, 4178, 4177, 4176, 4175, 4174, 4173, 4172, 4171, 4170, 4169, 4168, 4167, 4166, 4165, 4164, 4163, 4162, 4161, 4160, 4159, 4158, 4157, 4156, 4155, 4154, 4153, 4152, 4151, 4150, 4149, 4148, 4147, 4146, 4145, 4144, 4143, 4142, 4141, 4140, 4139, 4138, 4137, 4136, 4135, 4134, 4133, 4132, 4131, 4130, 4129, 4128, 4127, 4126, 4125, 4124, 4123, 4122, 4121, 4120, 4119, 4118, 4117, 4116, 4245, 4244, 4243, 4242, 4241, 4240, 4239, 4238, 4237, 4236, 4235, 4234, 4233, 4232, 4231, 4230, 4229, 4228, 4227, 4226, 4225, 4224, 4223, 4222, 4221, 4220, 4219, 4218, 4217, 4216, 4215, 4214, 4213, 4212, 4211, 4210, 4209, 4208, 4207, 4206, 4205, 4204, 4203, 4202, 4201, 4200, 4199, 4198, 4197, 4196, 4195, 4194, 4193, 4192, 4191, 4190, 4189, 4188, 4187, 4186, 4185, 4184]⟩
def iKeptFast_R34 : OptSquareR34.InterpKeptR34 := ⟨[⟨0, 82, 5562⟩], [⟨0, 84, 5127⟩], [⟨0, 80, 5643⟩], [⟨0, 81, 5641⟩], [⟨0, 81, 5642⟩], [⟨0, 80, 5585⟩], [⟨0, 80, 4443⟩], [⟨0, 78, 5544⟩], [⟨0, 78, 5524⟩], [⟨0, 79, 5030⟩], [⟨0, 77, 5639⟩], [⟨1, 78, 5128⟩], [⟨0, 79, 5130⟩], [⟨0, 78, 5525⟩], [⟨0, 75, 4262⟩], [⟨3, 80, 5097⟩], [⟨0, 83, 5098⟩], [⟨0, 83, 4257⟩], [⟨0, 76, 5540⟩], [⟨0, 78, 5571⟩], [⟨0, 81, 5582⟩]⟩
def p38Fast_R34 : Pool := [5028, 5027, 5522, 5521, 5520, 5519, 5570, 5527, 5541, 5584, 5569, 5538, 5581, 5572, 4251, 5526, 5542, 5567, 5586, 5543, 5583, 4256, 4893, 5587, 4471, 4478, 4259, 4260, 4442, 5100, 5101, 5577, 5576, 5533, 5535, 5578, 5644, 5645, 5646, 5129, 4261, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5528, 4255, 5655, 5654, 5653, 5652, 5651, 5650, 5649, 5648, 5647, 5638, 5637, 5534, 5548, 4254, 5563, 4253, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5640, 5568, 5099, 5102, 5529, 5539]
def c4_130Fast_R34 : List Wire := [5031, 5032, 5096, 5033, 5095, 5034, 5094, 5035, 5093, 5036, 5092, 5037, 5091, 5038, 5090, 5039, 5089, 5040, 5088, 5041, 5087, 5042, 5086, 5043, 5085, 5044, 5084, 5045, 5083, 5046, 5082, 5047, 5081, 5048, 5080, 5049, 5079, 5050, 5078, 5051, 5077, 5052, 5076, 5053, 5075, 5054, 5074, 5055, 5073, 5056, 5072, 5057, 5071, 5058, 5070, 5059, 5069, 5060, 5068, 5061, 5067, 5062, 5066, 5063, 5065, 5064, 5452, 5451, 5450, 5449, 5448, 5447, 5446, 5445, 5444, 5443, 5442, 5441, 5440, 5439, 5438, 5437, 5436, 5435, 5434, 5433, 5432, 5431, 5430, 5429, 5428, 5427, 5426, 5425, 5424, 5423, 5422, 5421, 5420, 5419, 5418, 5417, 5416, 5415, 5414, 5413, 5412, 5411, 5410, 5409, 5408, 5407, 5406, 5405, 5404, 5403, 5402, 5399, 5143, 5142, 5141, 5140, 5139, 5138, 5137, 5136, 5135, 5134, 5133, 5132]
def cStFast_R34 : CascadeState := ⟨5028, [⟨0, 85, 5638⟩], [⟨0, 84, 4256⟩], [⟨0, 82, 5099⟩], [⟨0, 83, 5131⟩], [⟨0, 80, 5581⟩], 5569, 5538, [5569, 5538, 4179, 4178, 4177, 4176, 4175, 4174, 4173, 4172, 4171, 4170, 4169, 4168, 4167, 4166, 4165, 4164, 4163, 4162, 4161, 4160, 4159, 4158, 4157, 4156, 4155, 4154, 4153, 4152, 4151, 4150, 4149, 4148, 4147, 4146, 4145, 4144, 4143, 4142, 4141, 4140, 4139, 4138, 4137, 4136, 4135, 4134, 4133, 4132, 4131, 4130, 4129, 4128, 4127, 4126, 4125, 4124, 4123, 4122, 4121, 4120, 4119, 4118, 4117, 4116, 4245, 4244, 4243, 4242, 4241, 4240, 4239, 4238, 4237, 4236, 4235, 4234, 4233, 4232, 4231, 4230, 4229, 4228, 4227, 4226, 4225, 4224, 4223, 4222, 4221, 4220, 4219, 4218, 4217, 4216, 4215, 4214, 4213, 4212, 4211, 4210, 4209, 4208, 4207, 4206, 4205, 4204, 4203, 4202, 4201, 4200, 4199, 4198, 4197, 4196, 4195, 4194, 4193, 4192, 4191, 4190, 4189, 4188, 4187, 4186, 4185, 4184]⟩
def p39Fast_R34 : Pool := [4260, 4259, 4478, 4471, 5587, 4893, 5539, 5529, 5102, 5584, 5541, 5527, 5570, 5519, 5520, 5521, 5522, 5027, 5637, 5534, 5548, 4254, 5563, 4253, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5640, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5654, 5655, 4255, 5568, 4442, 5100, 5101, 5577, 5576, 5533, 5535, 5578, 5644, 5645, 5646, 5129, 4261, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5528, 5583, 5543, 5586, 5567, 5542, 5526, 4251, 5572]
def p42Fast_R34 : Pool := [4260, 4259, 4478, 4471, 5587, 4893, 5539, 5529, 5533, 5547, 5541, 5527, 5570, 5519, 5520, 5521, 5522, 5027, 5534, 5637, 5548, 4253, 5563, 4254, 5584, 5649, 5650, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5640, 5647, 4442, 4252, 5564, 5543, 5654, 5653, 5652, 5655, 4255, 5568, 5648, 5100, 5101, 5577, 5536, 5102, 5535, 5645, 5644, 5578, 4261, 5129, 5646, 5574, 5579, 5576, 5532, 5575, 5531, 5537, 5580, 5573, 5530, 5528, 5583, 5651, 5567, 5586, 5542, 5526, 4251, 5572]
def c4_131Fast_R34 : List Wire := [5031, 5032, 5096, 5033, 5095, 5034, 5094, 5035, 5093, 5036, 5092, 5037, 5091, 5038, 5090, 5039, 5089, 5040, 5088, 5041, 5087, 5042, 5086, 5043, 5085, 5044, 5084, 5045, 5083, 5046, 5082, 5047, 5081, 5048, 5080, 5049, 5079, 5050, 5078, 5051, 5077, 5052, 5076, 5053, 5075, 5054, 5074, 5055, 5073, 5056, 5072, 5057, 5071, 5058, 5070, 5059, 5069, 5060, 5068, 5061, 5067, 5062, 5066, 5063, 5065, 5064, 5452, 5451, 5450, 5449, 5448, 5447, 5446, 5445, 5444, 5443, 5442, 5441, 5440, 5439, 5438, 5437, 5436, 5435, 5434, 5433, 5432, 5431, 5430, 5429, 5428, 5427, 5426, 5425, 5424, 5423, 5422, 5421, 5420, 5419, 5418, 5417, 5416, 5415, 5414, 5413, 5412, 5411, 5410, 5409, 5408, 5407, 5406, 5405, 5404, 5403, 5402, 5399, 5143, 5142, 5141, 5140, 5139, 5138, 5137, 5136, 5135, 5134, 5133, 5132, 5131]
def p43Fast_R34 : Pool := [5028, 5027, 5522, 5521, 5520, 5519, 5570, 5527, 5541, 5547, 5538, 5569, 5581, 5572, 4251, 5526, 5542, 5586, 5567, 5651, 5583, 4256, 4893, 5587, 4471, 4478, 4259, 4260, 5648, 5100, 5101, 5577, 5536, 5102, 5535, 5645, 5644, 5578, 4261, 5129, 5646, 5574, 5579, 5576, 5532, 5575, 5531, 5537, 5580, 5573, 5530, 5528, 4255, 5655, 5652, 5653, 5654, 5543, 5564, 4252, 4442, 5647, 5638, 5534, 5637, 5548, 4253, 5563, 4254, 5584, 5649, 5650, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5640, 5568, 5099, 5533, 5529, 5539]

def iRegs130Fast_R34 : InterpRegs := { iRegsFast_R34 with c4 := c4_130Fast_R34 }
def iRegs131Fast_R34 : InterpRegs := { iRegsFast_R34 with c4 := c4_131Fast_R34 }

theorem prod3_eq_of_snd_r34 {α β γ : Type} {x : α × β × γ} {b : β} {c : γ}
    (h : x.2 = (b, c)) : x = (x.1, b, c) := by
  rcases x with ⟨a, b', c'⟩; simp_all

theorem prod4_eq_of_snd_r34 {α β γ δ : Type} {x : α × β × γ × δ} {b : β} {c : γ} {d : δ}
    (h : x.2 = (b, c, d)) : x = (x.1, b, c, d) := by
  rcases x with ⟨a, b', c', d'⟩; simp_all

theorem prod4_eq_of_snd2_r34 {α β γ δ : Type} {x : α × β × γ × δ} {c : γ} {d : δ}
    (h : x.2.2 = (c, d)) : x = (x.1, x.2.1, c, d) := by
  rcases x with ⟨a, b, c', d'⟩; simp_all

theorem leafRegs_eq_r34 {a b : LeafRegs}
    (h0 : a.r0Hi = b.r0Hi) (h1 : a.r1 = b.r1) (h2 : a.r2 = b.r2)
    (h3 : a.r3 = b.r3) (h4 : a.r4 = b.r4) (h5 : a.r5 = b.r5) (h6 : a.r6Hi = b.r6Hi) : a = b := by
  cases a; cases b; simp_all

theorem interpRegs_eq_r34 {a b : InterpRegs}
    (h0 : a.r0Hi = b.r0Hi) (h1 : a.c1Hi = b.c1Hi) (h2 : a.c2 = b.c2)
    (h3 : a.c3 = b.c3) (h4 : a.c4 = b.c4) (h5 : a.c5Hi = b.c5Hi) (h6 : a.r6Hi = b.r6Hi) : a = b := by
  cases a; cases b; simp_all

theorem interpKeptR34_eq {a b : OptSquareR34.InterpKeptR34}
    (h01 : a.k01 = b.k01) (h02 : a.k02 = b.k02) (h03 : a.k03 = b.k03)
    (h04 : a.k04 = b.k04) (h05 : a.k05 = b.k05) (h06 : a.k06 = b.k06)
    (h07 : a.k07 = b.k07) (h08 : a.k08 = b.k08) (h09 : a.k09 = b.k09)
    (h10 : a.k10 = b.k10) (h11 : a.k11 = b.k11) (h12 : a.k12 = b.k12)
    (h13 : a.k13 = b.k13) (h14 : a.k14 = b.k14) (h15 : a.k15 = b.k15)
    (h16 : a.k16 = b.k16) (h17 : a.k17 = b.k17) (h18 : a.k18 = b.k18)
    (h19 : a.k19 = b.k19) (h20 : a.k20 = b.k20) (h21 : a.k21 = b.k21) : a = b := by
  cases a; cases b; simp_all

theorem cascadeState_eq_r34 {a b : CascadeState}
    (h1 : a.k1 = b.k1) (h2 : a.kc2 = b.kc2) (h3 : a.kc3 = b.kc3) (h4 : a.kc4 = b.kc4)
    (h5 : a.kc5 = b.kc5) (h6 : a.kc6 = b.kc6) (h7 : a.c6_0 = b.c6_0) (h8 : a.c6_1 = b.c6_1)
    (h9 : a.c6 = b.c6) : a = b := by
  cases a; cases b; simp_all

theorem h_y3_r34 : (toom4M.drop 191).headD 0 = 450 := by decide +kernel

def checkMkR34 {A B : Type} (r : A × B × LeafRegs × Pool) : Bool :=
  match r with
  | (_, _, ⟨r0, r1, r2, r3, r4, r5, r6⟩, p37) =>
    r0 == lFast_R34.r0Hi && r1 == lFast_R34.r1 && r2 == lFast_R34.r2 &&
    r3 == lFast_R34.r3 && r4 == lFast_R34.r4 && r5 == lFast_R34.r5 &&
    r6 == lFast_R34.r6Hi && p37 == p37Fast_R34

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem h_mk_r34 :
    (toom4LeavesMake toom4M cleanPool1005).2.2 = (lFast_R34, p37Fast_R34) := by
  have hb : checkMkR34 (toom4LeavesMake toom4M cleanPool1005) = true := by decide +kernel
  rcases h : toom4LeavesMake toom4M cleanPool1005 with ⟨_, _, ⟨r0, r1, r2, r3, r4, r5, r6⟩, p37⟩
  rw [h] at hb
  simp only [checkMkR34, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hp⟩ := hb
  exact Prod.ext (leafRegs_eq_r34 h0 h1 h2 h3 h4 h5 h6) hp

end ECDSAAdd.Entrant.OptSquareR34SuperWire
end
