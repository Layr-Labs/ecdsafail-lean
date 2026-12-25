import ECDSAAdd.Submission.Entrant.OptSquareR34Part8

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
