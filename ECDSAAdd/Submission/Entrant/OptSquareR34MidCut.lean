import ECDSAAdd.Submission.Entrant.OptSquareR34

set_option autoImplicit false
set_option maxRecDepth 100000000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OptSquareR34MidCut

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic ECDSAAdd.Entrant
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7 W4_Toom4_Sem7a
open OptSquareR34 OptSquareMidCutV2

/-! ## 1. Tracked Wire Masks & `LeafValuesR34` Environment -/

def extraWiresR34 : List Wire :=
  [4251, 4255, 4257, 4258, 4259, 4312, 4313, 4376, 4471, 4478, 4892, 4893,
   5028, 5030, 5031, 5127, 5129, 5543, 5640, 5641, 5642, 5644, 5648, 5652]

def trkR34 (w : Wire) : Bool := trk29 w || extraWiresR34.contains w
def trkCR34 (w : Wire) : Bool := w == 4892 || w == 4376

def leafEnvR34 (y3_0 : Wire) (L : LeafRegs) (pool : Pool) : Env :=
  let r1_0 := L.r1.headD 0; let r1_1 := (L.r1.drop 1).headD 0
  let r2_0 := L.r2.headD 0; let r2_1 := (L.r2.drop 1).headD 0
  let r3_0 := L.r3.headD 0; let r3_1 := (L.r3.drop 1).headD 0; let r3_2 := (L.r3.drop 2).headD 0
  let r4_0 := L.r4.headD 0; let r4_2 := (L.r4.drop 2).headD 0
  let r5_0 := L.r5.headD 0; let r5_1 := (L.r5.drop 1).headD 0
  [(r1_1, .const false),
   (r2_1, .const false),
   (r2_0, .var r1_0 false),
   (r3_0, .const false),
   (r3_1, .const false),
   (r3_2, .const false),
   (r4_0, .const false),
   (r4_2, .const false),
   (r5_0, .var y3_0 false),
   (r5_1, .const false)] ++ zEnv pool

private theorem sq_bit1_r34 (n : Nat) : (n * n / 2) % 2 = 0 := by
  set q := n / 4; set r := n % 4
  have hn : n = 4 * q + r := (Nat.div_add_mod n 4).symm
  have hmul : n * n = 4 * (4 * q * q + 2 * q * r) + r * r := by rw [hn]; ring
  rw [hmul]
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr with h | h | h | h <;> (rw [h]; omega)

private theorem sq_mod2_r34 (n : Nat) : (n * n) % 2 = n % 2 := by
  rw [Nat.mul_mod]
  have hr : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hr with h | h <;> simp [h]

theorem leafEnvR34_holds (y3_0 : Wire) (L : LeafRegs) (pool : Pool)
    (y0r y1 y2 y3 : Nat) (b : BasisState)
    (hLen : W4_Toom4_Sem7a.LeafRegsLen L)
    (hy3 : (b y3_0).toNat = y3 % 2)
    (hLv : LeafValuesR34 y0r y1 y2 y3 L b)
    (hPool : AllZero pool b) :
    EnvHolds (leafEnvR34 y3_0 L pool) b := by
  have hy3b : b y3_0 = decide (y3 % 2 = 1) := by
    cases hbv : b y3_0 <;> simp [hbv] at hy3 ⊢ <;> omega
  obtain ⟨_, hr1l, hr2l, _, _, hr5l, _⟩ := hLen
  obtain ⟨_, hr1, hr2, hr3, hr4, hr5, _⟩ := hLv
  intro q hq
  simp only [leafEnvR34, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hzp
  · simp only [Val.eval]
    rw [regBit_eq L.r1 b 1 (by omega), hr1]; simp [iv_r1, Nat.pow_two, sq_bit1_r34]
  · simp only [Val.eval]
    rw [regBit_eq L.r2 b 1 (by omega), hr2]; simp [iv_r2, Nat.pow_two, sq_bit1_r34]
  · simp only [Val.eval, Bool.xor_false]
    have h1 := regBit_eq L.r1 b 0 (by omega)
    have h2 := regBit_eq L.r2 b 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at h1 h2
    rw [h2, h1, hr1, hr2]
    simp only [iv_r1, iv_r2, Nat.pow_two, sq_mod2_r34]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  · exact hr3.1
  · exact hr3.2.1
  · exact hr3.2.2.1
  · exact hr4.1
  · exact hr4.2.1
  · simp only [Val.eval, Bool.xor_false]
    have h := regBit_eq L.r5 b 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at h
    rw [h, hr5, hy3b]
    simp only [iv_r5, Nat.pow_two, sq_mod2_r34]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  · simp only [Val.eval]
    rw [regBit_eq L.r5 b 1 (by omega), hr5]; simp [iv_r5, Nat.pow_two, sq_bit1_r34]
  · exact zEnv_holds pool b hPool q hzp

/-! ## 2. Concrete Stage Tuples & Connector Equalities -/

def tIF_r34 := toom4InterpFwdR34 450 OptSquare.toom4LeafRegs OptSquare.toom4P37
def tCF_r34 := toom4CascadeFwdR34 450 tIF_r34.2.1 tIF_r34.2.2.2
def iRegs130_r34 : InterpRegs := { tIF_r34.2.1 with c4 := tCF_r34.2.1 }
def tFF_r34 := toom4FoldFwd iRegs130_r34 tCF_r34.2.2.1 4 true tCF_r34.2.2.2
def tQP_r34 := qprogTqCtrl toom4G tFF_r34.2.1.W_lo toom4Out tFF_r34.2.2
def tFR_r34 := toom4FoldRev tFF_r34.2.1 tQP_r34.2
def tCR_r34 := toom4CascadeRevR34 450 iRegs130_r34 tCF_r34.2.1 tCF_r34.2.2.1 tFR_r34.2
def tIR_r34 := toom4InterpRevR34 450 { tIF_r34.2.1 with c4 := tCR_r34.2.1 } tIF_r34.2.2.1 tCR_r34.2.2

private theorem h_y3_r34 : (toom4M.drop 191).headD 0 = 450 := by decide +kernel

private def checkMkR34 (r : Program × Toom4LeafProgs × LeafRegs × Pool) : Bool :=
  match r with
  | (_, _, ⟨r0, r1, r2, r3, r4, r5, r6⟩, p37) =>
    r0 == OptSquare.toom4LeafRegs.r0Hi && r1 == OptSquare.toom4LeafRegs.r1 &&
    r2 == OptSquare.toom4LeafRegs.r2 && r3 == OptSquare.toom4LeafRegs.r3 &&
    r4 == OptSquare.toom4LeafRegs.r4 && r5 == OptSquare.toom4LeafRegs.r5 &&
    r6 == OptSquare.toom4LeafRegs.r6Hi && p37 == OptSquare.toom4P37

private theorem leafRegs_eq_r34 {a b : LeafRegs}
    (h0 : a.r0Hi = b.r0Hi) (h1 : a.r1 = b.r1) (h2 : a.r2 = b.r2)
    (h3 : a.r3 = b.r3) (h4 : a.r4 = b.r4) (h5 : a.r5 = b.r5) (h6 : a.r6Hi = b.r6Hi) : a = b := by
  cases a; cases b; simp_all

private theorem h_mk_r34 :
    (toom4LeavesMake toom4M cleanPool1005).2.2 = (OptSquare.toom4LeafRegs, OptSquare.toom4P37) := by
  have hb : checkMkR34 (toom4LeavesMake toom4M cleanPool1005) = true := by decide +kernel
  rcases h : toom4LeavesMake toom4M cleanPool1005 with ⟨_, _, ⟨r0, r1, r2, r3, r4, r5, r6⟩, p37⟩
  rw [h] at hb
  simp only [checkMkR34, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hp⟩ := hb
  exact Prod.ext (leafRegs_eq_r34 h0 h1 h2 h3 h4 h5 h6) hp

private theorem prod4_eq_of_snd_r34 {α β γ δ : Type} {x : α × β × γ × δ} {c : γ} {d : δ}
    (h : x.2.2 = (c, d)) : x = (x.1, x.2.1, c, d) := by
  rcases x with ⟨a, b, c', d'⟩; simp_all

attribute [local irreducible] toom4Out toom4M toom4G cleanPool1005
  toom4LeavesMake toom4InterpFwdR34 toom4CascadeFwdR34 toom4FoldFwd
  qprogTqCtrl toom4FoldRev toom4CascadeRevR34 toom4InterpRevR34
  OptSquare.toom4LeafRegs OptSquare.toom4P37 in
theorem toom4MidR34_eq :
    toom4MidR34OriginalOf toom4Out toom4M toom4G cleanPool1005 =
      tIF_r34.1 ++ tCF_r34.1 ++ tFF_r34.1 ++ tQP_r34.1 ++ tFR_r34.1 ++ tCR_r34.1 ++ tIR_r34.1 := by
  simp only [toom4MidR34OriginalOf, tIR_r34, tCR_r34, tFR_r34, tQP_r34, tFF_r34, iRegs130_r34, tCF_r34, tIF_r34]
  rw [h_y3_r34, prod4_eq_of_snd_r34 h_mk_r34]

attribute [local irreducible] toom4Out toom4M toom4G cleanPool1005
  toom4LeavesMake toom4InterpFwdR34 toom4CascadeFwdR34 toom4FoldFwd
  qprogTqCtrl toom4FoldRev toom4CascadeRevR34 toom4InterpRevR34
  OptSquare.toom4LeafRegs OptSquare.toom4P37 in
theorem toom4MidPreIRR34_eq :
    toom4MidPreIRR34Of toom4Out toom4M toom4G cleanPool1005 =
      (tIF_r34.1 ++ tCF_r34.1 ++ tFF_r34.1 ++ tQP_r34.1 ++ tFR_r34.1 ++ tCR_r34.1, tCR_r34.2.2) := by
  simp only [toom4MidPreIRR34Of, tCR_r34, tFR_r34, tQP_r34, tFF_r34, iRegs130_r34, tCF_r34, tIF_r34]
  rw [h_y3_r34, prod4_eq_of_snd_r34 h_mk_r34]

attribute [local irreducible] toom4Out toom4M toom4G cleanPool1005
  toom4LeavesMake toom4InterpFwdR34 toom4CascadeFwdR34 toom4FoldFwd
  qprogTqCtrl toom4FoldRev toom4CascadeRevR34 toom4InterpRevR34
  OptSquare.toom4LeafRegs OptSquare.toom4P37 in
theorem toom4BackTupleR34_eq :
    toom4BackTupleR34Of toom4Out toom4M toom4G cleanPool1005 =
      (tIR_r34.2.1, tIR_r34.2.2) := by
  simp only [toom4BackTupleR34Of, tIR_r34, tCR_r34, tFR_r34, tQP_r34, tFF_r34, iRegs130_r34, tCF_r34, tIF_r34]
  rw [h_y3_r34, prod4_eq_of_snd_r34 h_mk_r34]

/-! ## 3. Pruned Middle Stages (`-26 T`: 11 + 1 + 1 + 1 + 7 + 5) -/

def eIF_0 : Env := filtEnv trkR34 (leafEnvR34 450 OptSquare.toom4LeafRegs OptSquare.toom4P37)
def eIR_f0 : Env := filtEnv trkR34 (zEnv tCR_r34.2.2)
def eIR_b0 : Env := filtEnv trkR34 (leafEnvR34 450 tIR_r34.2.1 tIR_r34.2.2)

def pIF_opt : Program := (optFwd trkR34 eIF_0 tIF_r34.1).1
def pCF_opt : Program := (optFwd trk4892 [(4892, .const false)] tCF_r34.1).1
def pFF_opt : Program := (optFwd trkFF1 [] tFF_r34.1).1
def pCR_opt : Program := (optBwd trkCR34 [(4892, .const false)] tCR_r34.1).1
def pIR_f   : Program := (optFwd trkR34 eIR_f0 tIR_r34.1).1
def pIR_opt : Program := (optBwd trkR34 eIR_b0 pIR_f).1

def toom4MidR34Opt26 : Program :=
  pIF_opt ++ pCF_opt ++ pFF_opt ++ tQP_r34.1 ++ tFR_r34.1 ++ pCR_opt ++ pIR_opt

private theorem mem_of_any_4892 {e : Env}
    (h : e.any (fun p => p.1 == 4892 && p.2 == Val.const false) = true) :
    (4892, Val.const false) ∈ e := by
  rw [List.any_eq_true] at h
  obtain ⟨⟨w, v⟩, hmem, hp⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  have hw : w = 4892 := hp.1
  have hv : v = Val.const false := by
    cases v with
    | const b => cases b <;> simp_all
    | var _ _ => simp_all
  subst hw; subst hv; exact hmem

private def allTrackedB (trk : Wire → Bool) (e : Env) : Bool :=
  e.all (fun p => trk p.1 && p.2.tracked trk)

private theorem allTracked_of_allB (trk : Wire → Bool) (e : Env)
    (h : allTrackedB trk e = true) : AllTracked trk e := by
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true] at h1
  exact h1

private theorem htr_eIF0  : AllTracked trkR34 eIF_0 := allTracked_of_allB _ _ (by decide +kernel)
private theorem htr_4892  : AllTracked trk4892 [(4892, .const false)] := allTracked_of_allB _ _ (by decide)
private theorem htr_empty : AllTracked trkFF1 [] := allTracked_of_allB _ _ (by decide)
private theorem htr_cr    : AllTracked trkCR34 [(4892, .const false)] := allTracked_of_allB _ _ (by decide)
private theorem htr_eIRf0 : AllTracked trkR34 eIR_f0 := allTracked_of_allB _ _ (by decide +kernel)
private theorem htr_eIRb0 : AllTracked trkR34 eIR_b0 := allTracked_of_allB _ _ (by decide +kernel)

private theorem hIF_comb :
    (optFwdMetaFast trkR34 eIF_0 0 tIF_r34.1).2 = 11 ∧
    (4892, Val.const false) ∈ (optFwdMetaFast trkR34 eIF_0 0 tIF_r34.1).1 := by
  have h : (let r := optFwdMetaFast trkR34 eIF_0 0 tIF_r34.1
            r.2 == 11 && r.1.any (fun p => p.1 == 4892 && p.2 == Val.const false)) = true := by
    decide +kernel
  dsimp only at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, mem_of_any_4892 h.2⟩

private theorem hCF_cnt :
    (optFwdMetaFast trk4892 [(4892, .const false)] 0 tCF_r34.1).2 = 1 := by decide +kernel

private theorem hFF_cnt :
    (optFwdMetaFast trkFF1 [] 0 tFF_r34.1).2 = 1 := by decide +kernel

private theorem hCR_cnt :
    (optBwdMetaRevFast trkCR34 [(4892, .const false)] 0 tCR_r34.1.reverse).2 = 1 := by decide +kernel

private theorem hIR_f_cnt :
    (optFwdMetaFast trkR34 eIR_f0 0 tIR_r34.1).2 = 7 := by decide +kernel

private theorem hIR_b_comb :
    (optBwdMetaRevFast trkR34 eIR_b0 0 pIR_f.reverse).2 = 5 ∧
    (4892, Val.const false) ∈ (optBwdMetaRevFast trkR34 eIR_b0 0 pIR_f.reverse).1 := by
  have h : (let r := optBwdMetaRevFast trkR34 eIR_b0 0 pIR_f.reverse
            r.2 == 5 && r.1.any (fun p => p.1 == 4892 && p.2 == Val.const false)) = true := by
    decide +kernel
  dsimp only at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, mem_of_any_4892 h.2⟩

attribute [local irreducible] tIF_r34 tCF_r34 tFF_r34 tQP_r34 tFR_r34 tCR_r34 tIR_r34
  optFwd optBwd in
theorem refIF_r34 : MidRefPP (EnvHolds eIF_0) (fun _ => True) tIF_r34.1 pIF_opt 11 :=
  MidRefPP.of_optFwd trkR34 eIF_0 tIF_r34.1 htr_eIF0 (fun _ h => h)
    ((congrArg Prod.snd (optFwdMetaFast_eq trkR34 tIF_r34.1 eIF_0 0)).symm.trans hIF_comb.1)

attribute [local irreducible] tIF_r34 tCF_r34 tFF_r34 tQP_r34 tFR_r34 tCR_r34 tIR_r34
  optFwd optBwd in
theorem refIF_end4892 :
    ∀ m s, EnvHolds eIF_0 s.basis → EnvHolds [(4892, .const false)] (run tIF_r34.1 m s).basis := by
  intro m s h0 q hq
  simp only [List.mem_singleton] at hq; subst hq
  have hend := (optFwd_endEnv trkR34 eIF_0 tIF_r34.1 m s htr_eIF0 h0).2
  rw [← optFwdMetaFast_eq] at hend
  exact hend _ hIF_comb.2

attribute [local irreducible] tIF_r34 tCF_r34 tFF_r34 tQP_r34 tFR_r34 tCR_r34 tIR_r34
  optFwd optBwd in
theorem refCF_r34 : MidRefPP (EnvHolds [(4892, .const false)]) (fun _ => True) tCF_r34.1 pCF_opt 1 :=
  MidRefPP.of_optFwd trk4892 [(4892, .const false)] tCF_r34.1 htr_4892 (fun _ h => h)
    ((congrArg Prod.snd (optFwdMetaFast_eq trk4892 tCF_r34.1 [(4892, .const false)] 0)).symm.trans hCF_cnt)

attribute [local irreducible] tIF_r34 tCF_r34 tFF_r34 tQP_r34 tFR_r34 tCR_r34 tIR_r34
  optFwd optBwd in
theorem refFF_r34 : MidRefPP (fun _ => True) (fun _ => True) tFF_r34.1 pFF_opt 1 :=
  MidRefPP.of_optFwd trkFF1 [] tFF_r34.1 htr_empty (fun _ _ q hq => by cases hq)
    ((congrArg Prod.snd (optFwdMetaFast_eq trkFF1 tFF_r34.1 [] 0)).symm.trans hFF_cnt)

attribute [local irreducible] tIF_r34 tCF_r34 tFF_r34 tQP_r34 tFR_r34 tCR_r34 tIR_r34
  optFwd optBwd in
theorem refCR_r34 : MidRefPP (fun _ => True) (EnvHolds [(4892, .const false)]) tCR_r34.1 pCR_opt 1 :=
  MidRefPP.of_optBwd trkCR34 [(4892, .const false)] tCR_r34.1 htr_cr (fun _ h => h)
    ((congrArg Prod.snd (optBwdMetaRevFast_eq trkCR34 tCR_r34.1.reverse [(4892, .const false)] 0)).symm.trans hCR_cnt)

attribute [local irreducible] tIF_r34 tCF_r34 tFF_r34 tQP_r34 tFR_r34 tCR_r34 tIR_r34
  optFwd optBwd in
theorem refIR_r34_and_start :
    MidRefPP (EnvHolds eIR_f0) (EnvHolds eIR_b0) tIR_r34.1 pIR_opt 12 ∧
    (∀ m s, EnvHolds eIR_f0 s.basis → EnvHolds eIR_b0 (run tIR_r34.1 m s).basis →
      EnvHolds [(4892, .const false)] s.basis) := by
  have hF : MidRefPP (EnvHolds eIR_f0) (EnvHolds eIR_b0) tIR_r34.1 pIR_f 7 :=
    MidRefPP.of_optFwd trkR34 eIR_f0 tIR_r34.1 htr_eIRf0 (fun _ h => h)
      ((congrArg Prod.snd (optFwdMetaFast_eq trkR34 tIR_r34.1 eIR_f0 0)).symm.trans hIR_f_cnt)
  have hB : MidRefPP (EnvHolds eIR_f0) (EnvHolds eIR_b0) pIR_f pIR_opt 5 :=
    MidRefPP.of_optBwd trkR34 eIR_b0 pIR_f htr_eIRb0 (fun _ h => h)
      ((congrArg Prod.snd (optBwdMetaRevFast_eq trkR34 pIR_f.reverse eIR_b0 0)).symm.trans hIR_b_comb.1)
  refine ⟨hF.trans hB, ?_⟩
  intro m s hf hb q hq
  simp only [List.mem_singleton] at hq; subst hq
  have hEq := hF.sameRun m s hf hb
  rw [← hEq] at hb
  have hst := (optBwd_startEnv trkR34 eIR_b0 pIR_f m s htr_eIRb0 hb).2
  rw [← optBwdMetaRevFast_eq] at hst
  exact hst _ hIR_b_comb.2

/-! ## 4. End-to-End `coreO24_R34_Opt26` Spec & Static Certificate -/

attribute [local irreducible] tIF_r34 tCF_r34 tFF_r34 tQP_r34 tFR_r34 tCR_r34 tIR_r34
  pIF_opt pCF_opt pFF_opt pCR_opt pIR_opt toom4MidR34OriginalOf in
theorem toom4MidR34Opt26_static :
    toffoliCount toom4MidR34Opt26 + 26 = toffoliCount toom4MidR34Original ∧
    measurementCount toom4MidR34Opt26 = measurementCount toom4MidR34Original ∧
    Challenge.gateSlots toom4MidR34Opt26 ≤ Challenge.gateSlots toom4MidR34Original ∧
    wires toom4MidR34Opt26 ⊆ wires toom4MidR34Original ∧
    (GatePhysical toom4MidR34Original → GatePhysical toom4MidR34Opt26) := by
  unfold toom4MidR34Original
  rw [toom4MidR34_eq]
  have h1 := refIF_r34; have h2 := refCF_r34; have h3 := refFF_r34
  have h6 := refCR_r34; have h7 := refIR_r34_and_start.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := h1.tc; have := h2.tc; have := h3.tc; have := h6.tc; have := h7.tc
    simp only [toom4MidR34Opt26, toffoliCount_append]; omega
  · simp only [toom4MidR34Opt26, measurementCount_append, h1.mc, h2.mc, h3.mc, h6.mc, h7.mc]
  · have := h1.sl; have := h2.sl; have := h3.sl; have := h6.sl; have := h7.sl
    simp only [toom4MidR34Opt26, Challenge.gateSlots_append]; omega
  · simp only [toom4MidR34Opt26, wires_append]
    exact Finset.union_subset_union
      (Finset.union_subset_union
        (Finset.union_subset_union
          (Finset.union_subset_union
            (Finset.union_subset_union
              (Finset.union_subset_union h1.sub h2.sub) h3.sub)
            (Finset.Subset.refl _))
          (Finset.Subset.refl _))
        h6.sub)
      h7.sub
  · intro hp
    simp only [toom4MidR34Opt26, gatePhysical_append] at hp ⊢
    exact ⟨⟨⟨⟨⟨⟨h1.gp hp.1.1.1.1.1.1, h2.gp hp.1.1.1.1.1.2⟩, h3.gp hp.1.1.1.1.2⟩,
      hp.1.1.1.2⟩, hp.1.1.2⟩, h6.gp hp.1.2⟩, h7.gp hp.2⟩

attribute [local irreducible] tIF_r34 tCF_r34 tFF_r34 tQP_r34 tFR_r34 tCR_r34 tIR_r34
  pIF_opt pCF_opt pFF_opt pCR_opt pIR_opt toom4MidR34OriginalOf toom4MidPreIRR34Of
  toom4BackTupleR34Of toom4LeavesMake in
theorem toom4MidR34Opt26_sameRun (tape : List Bool) (s1 : State) (y0r y1 y2 y3 : Nat)
    (hLen  : W4_Toom4_Sem7a.LeafRegsLen (toom4LeavesMake toom4M cleanPool1005).2.2.1)
    (hLv1  : LeafValuesR34 y0r y1 y2 y3 (toom4LeavesMake toom4M cleanPool1005).2.2.1 s1.basis)
    (hP37  : AllZero (toom4LeavesMake toom4M cleanPool1005).2.2.2 s1.basis)
    (hY1   : (s1.basis ((toom4M.drop 191).headD 0)).toNat = y3 % 2)
    (hP43  : AllZero (toom4MidPreIRR34Of toom4Out toom4M toom4G cleanPool1005).2
      (run (toom4MidPreIRR34Of toom4Out toom4M toom4G cleanPool1005).1
        (tape.take (measurementCount (toom4MidPreIRR34Of toom4Out toom4M toom4G cleanPool1005).1)) s1).basis)
    (hLenB : W4_Toom4_Sem7a.LeafRegsLen (toom4BackTupleR34Of toom4Out toom4M toom4G cleanPool1005).1)
    (hLv7  : LeafValuesR34 y0r y1 y2 y3 (toom4BackTupleR34Of toom4Out toom4M toom4G cleanPool1005).1
      (run (toom4MidR34OriginalOf toom4Out toom4M toom4G cleanPool1005) tape s1).basis)
    (hP44  : AllZero (toom4BackTupleR34Of toom4Out toom4M toom4G cleanPool1005).2
      (run (toom4MidR34OriginalOf toom4Out toom4M toom4G cleanPool1005) tape s1).basis)
    (hY7   : ((run (toom4MidR34OriginalOf toom4Out toom4M toom4G cleanPool1005) tape s1).basis
      ((toom4M.drop 191).headD 0)).toNat = y3 % 2) :
    run toom4MidR34Opt26 tape s1 =
      run (toom4MidR34OriginalOf toom4Out toom4M toom4G cleanPool1005) tape s1 := by
  have hmk1 : (toom4LeavesMake toom4M cleanPool1005).2.2.1 = OptSquare.toom4LeafRegs :=
    congrArg Prod.fst h_mk_r34
  have hmk2 : (toom4LeavesMake toom4M cleanPool1005).2.2.2 = OptSquare.toom4P37 :=
    congrArg Prod.snd h_mk_r34
  rw [hmk1] at hLen hLv1
  rw [hmk2] at hP37
  rw [h_y3_r34] at hY1 hY7
  rw [toom4MidPreIRR34_eq] at hP43
  rw [toom4BackTupleR34_eq] at hLenB hLv7 hP44
  rw [toom4MidR34_eq] at hLv7 hP44 hY7 ⊢
  have hIF := refIF_r34; have hCF := refCF_r34; have hFF := refFF_r34
  have hCR := refCR_r34; have hIR := refIR_r34_and_start.1
  have heIF0 : EnvHolds eIF_0 s1.basis :=
    filtEnv_holds trkR34 _ s1.basis (leafEnvR34_holds 450 OptSquare.toom4LeafRegs OptSquare.toom4P37 y0r y1 y2 y3 s1.basis hLen hY1 hLv1 hP37)
  simp only [toom4MidR34Opt26]
  rw [run_append _ pIR_opt, run_append _ tIR_r34.1]
  have hmc16 : measurementCount (pIF_opt ++ pCF_opt ++ pFF_opt ++ tQP_r34.1 ++ tFR_r34.1 ++ pCR_opt) =
      measurementCount (tIF_r34.1 ++ tCF_r34.1 ++ tFF_r34.1 ++ tQP_r34.1 ++ tFR_r34.1 ++ tCR_r34.1) := by
    simp only [measurementCount_append, hIF.mc, hCF.mc, hFF.mc, hCR.mc]
  rw [hmc16]
  set m16 := tape.take (measurementCount (tIF_r34.1 ++ tCF_r34.1 ++ tFF_r34.1 ++ tQP_r34.1 ++ tFR_r34.1 ++ tCR_r34.1))
  set m7  := tape.drop (measurementCount (tIF_r34.1 ++ tCF_r34.1 ++ tFF_r34.1 ++ tQP_r34.1 ++ tFR_r34.1 ++ tCR_r34.1))
  set s6  := run (tIF_r34.1 ++ tCF_r34.1 ++ tFF_r34.1 ++ tQP_r34.1 ++ tFR_r34.1 ++ tCR_r34.1) m16 s1
  have heIRf0 : EnvHolds eIR_f0 s6.basis := filtEnv_holds trkR34 _ s6.basis (zEnv_holds tCR_r34.2.2 s6.basis hP43)
  have hs7_eq : run (tIF_r34.1 ++ tCF_r34.1 ++ tFF_r34.1 ++ tQP_r34.1 ++ tFR_r34.1 ++ tCR_r34.1 ++ tIR_r34.1) tape s1 =
      run tIR_r34.1 m7 s6 := by
    rw [run_append _ tIR_r34.1]
  rw [hs7_eq] at hLv7 hP44 hY7
  have heIRb0 : EnvHolds eIR_b0 (run tIR_r34.1 m7 s6).basis :=
    filtEnv_holds trkR34 _ _ (leafEnvR34_holds 450 tIR_r34.2.1 tIR_r34.2.2 y0r y1 y2 y3 _ hLenB hY7 hLv7 hP44)
  have hs6_4892 : EnvHolds [(4892, .const false)] s6.basis :=
    refIR_r34_and_start.2 m7 s6 heIRf0 heIRb0
  have hs16_eq : run (pIF_opt ++ pCF_opt ++ pFF_opt ++ tQP_r34.1 ++ tFR_r34.1 ++ pCR_opt) m16 s1 = s6 := by
    change run (pIF_opt ++ pCF_opt ++ pFF_opt ++ tQP_r34.1 ++ tFR_r34.1 ++ pCR_opt) m16 s1 =
      run (tIF_r34.1 ++ tCF_r34.1 ++ tFF_r34.1 ++ tQP_r34.1 ++ tFR_r34.1 ++ tCR_r34.1) m16 s1
    rw [run_append _ pCR_opt, run_append _ tCR_r34.1]
    have hmc15 : measurementCount (pIF_opt ++ pCF_opt ++ pFF_opt ++ tQP_r34.1 ++ tFR_r34.1) =
        measurementCount (tIF_r34.1 ++ tCF_r34.1 ++ tFF_r34.1 ++ tQP_r34.1 ++ tFR_r34.1) := by
      simp only [measurementCount_append, hIF.mc, hCF.mc, hFF.mc]
    rw [hmc15]
    have hs15_eq : run (pIF_opt ++ pCF_opt ++ pFF_opt ++ tQP_r34.1 ++ tFR_r34.1)
        (m16.take (measurementCount (tIF_r34.1 ++ tCF_r34.1 ++ tFF_r34.1 ++ tQP_r34.1 ++ tFR_r34.1))) s1 =
        run (tIF_r34.1 ++ tCF_r34.1 ++ tFF_r34.1 ++ tQP_r34.1 ++ tFR_r34.1)
        (m16.take (measurementCount (tIF_r34.1 ++ tCF_r34.1 ++ tFF_r34.1 ++ tQP_r34.1 ++ tFR_r34.1))) s1 := by
      rw [run_append _ tFR_r34.1, run_append _ tFR_r34.1]
      have hmc14 : measurementCount (pIF_opt ++ pCF_opt ++ pFF_opt ++ tQP_r34.1) =
          measurementCount (tIF_r34.1 ++ tCF_r34.1 ++ tFF_r34.1 ++ tQP_r34.1) := by
        simp only [measurementCount_append, hIF.mc, hCF.mc, hFF.mc]
      rw [hmc14]; congr 1
      rw [run_append _ tQP_r34.1, run_append _ tQP_r34.1]
      have hmc13 : measurementCount (pIF_opt ++ pCF_opt ++ pFF_opt) =
          measurementCount (tIF_r34.1 ++ tCF_r34.1 ++ tFF_r34.1) := by
        simp only [measurementCount_append, hIF.mc, hCF.mc, hFF.mc]
      rw [hmc13]; congr 1
      rw [run_append _ pFF_opt, run_append _ tFF_r34.1]
      have hmc12 : measurementCount (pIF_opt ++ pCF_opt) = measurementCount (tIF_r34.1 ++ tCF_r34.1) := by
        simp only [measurementCount_append, hIF.mc, hCF.mc]
      rw [hmc12]
      have h12 : ∀ m', run (pIF_opt ++ pCF_opt) m' s1 = run (tIF_r34.1 ++ tCF_r34.1) m' s1 := fun m' => by
        rw [run_append pIF_opt pCF_opt, run_append tIF_r34.1 tCF_r34.1, hIF.mc, hIF.sameRun _ s1 heIF0 trivial]
        exact hCF.sameRun _ _ (refIF_end4892 _ s1 heIF0) trivial
      rw [h12]
      exact hFF.sameRun _ _ trivial trivial
    rw [hs15_eq]
    have h6_eq : run tCR_r34.1 (m16.drop (measurementCount (tIF_r34.1 ++ tCF_r34.1 ++ tFF_r34.1 ++ tQP_r34.1 ++ tFR_r34.1)))
        (run (tIF_r34.1 ++ tCF_r34.1 ++ tFF_r34.1 ++ tQP_r34.1 ++ tFR_r34.1)
          (m16.take (measurementCount (tIF_r34.1 ++ tCF_r34.1 ++ tFF_r34.1 ++ tQP_r34.1 ++ tFR_r34.1))) s1) = s6 := by
      exact (run_append (tIF_r34.1 ++ tCF_r34.1 ++ tFF_r34.1 ++ tQP_r34.1 ++ tFR_r34.1) tCR_r34.1 m16 s1).symm
    exact hCR.sameRun _ _ trivial (h6_eq.symm ▸ hs6_4892)
  rw [hs16_eq]
  exact hIR.sameRun m7 s6 heIRf0 heIRb0

/-- The negated-`R3`/`R4` Toom-4 core with the `-26 T` pruned middle stages (`42,098 T`). -/
def coreO24_R34_Opt26 : Program :=
  leavesMakeR34 ++ toom4MidR34Opt26 ++ leavesClearR34

attribute [local irreducible] toom4Out toom4M cleanPool1005 toom4LeavesMake
  toom4LeavesMakeR34 toom4LeavesClearR34 toom4MidR34Opt26 toom4MidR34OriginalOf
  toom4MidPreIRR34Of toom4BackTupleR34Of OptSquare.toom4LeafRegs OptSquare.toom4P37 in
theorem coreO24_R34_Opt26_spec : W4_Toom4_Outer.CoreToom4Spec coreO24_R34_Opt26 := by
  have h := OptSquareR34.coreO24_R34_spec_gen toom4Out toom4M toom4G cleanPool1005 toom4MidR34Opt26
    toom4MidR34Opt26_sameRun
    toom4AllWires_nodup toom4Out_length toom4M_length cleanPool1005_length
  have hmk1 : (toom4LeavesMake toom4M cleanPool1005).2.2.1 = OptSquare.toom4LeafRegs :=
    congrArg Prod.fst h_mk_r34
  have hmk2 : (toom4LeavesMake toom4M cleanPool1005).2.2.2 = OptSquare.toom4P37 :=
    congrArg Prod.snd h_mk_r34
  intro X Mval Bc hX hM s0 m hG hOut hMv hPool
  have hspec := h X Mval Bc hX hM s0 m hG hOut hMv hPool
  dsimp only at hspec
  rw [hmk1, hmk2] at hspec
  exact hspec

private theorem coreR34_tc_26 :
    (toom4LeavesMakeR34Cnt 85).tc + (buildToom4MidCntR34 85 4 true).2.1.tc + (toom4LeavesClearR34Cnt 85).tc = 42098 + 26 := by
  decide

private theorem coreR34_mc_26 :
    (toom4LeavesMakeR34Cnt 85).mc + (buildToom4MidCntR34 85 4 true).2.1.mc + (toom4LeavesClearR34Cnt 85).mc = 41988 := by
  decide

private theorem coreR34_sl_26 :
    (toom4LeavesMakeR34Cnt 85).sl + (buildToom4MidCntR34 85 4 true).2.1.sl + (toom4LeavesClearR34Cnt 85).sl = 626589 := by
  decide

attribute [local irreducible] leavesMakeR34 leavesClearR34 toom4MidR34Original toom4MidR34Opt26 in
theorem coreO24_R34_Opt26_static :
    (∀ w ∈ wires coreO24_R34_Opt26, w ∈ toom4U) ∧
    GatePhysical coreO24_R34_Opt26 ∧
    toffoliCount coreO24_R34_Opt26 = 42098 ∧
    measurementCount coreO24_R34_Opt26 ≤ 41988 ∧
    Challenge.gateSlots coreO24_R34_Opt26 ≤ 626589 := by
  obtain ⟨hWo, hPo, hTo, hMo, hSo⟩ := OptSquareR34.coreO24_R34_raw_static
  rw [coreR34_tc_26] at hTo
  rw [coreR34_mc_26] at hMo
  rw [coreR34_sl_26] at hSo
  obtain ⟨hT, hM, hS, hW, hP⟩ := toom4MidR34Opt26_static
  exact mid_replace leavesMakeR34 toom4MidR34Original toom4MidR34Opt26 leavesClearR34 toom4U
    26 42098 41988 626589 hT hM hS hW hP
    ⟨hWo, hPo, hTo, Nat.le_of_eq hMo, hSo⟩

end ECDSAAdd.Entrant.OptSquareR34MidCut