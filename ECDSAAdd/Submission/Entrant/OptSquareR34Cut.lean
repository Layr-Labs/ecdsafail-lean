import ECDSAAdd.Submission.Entrant.MainBase
import ECDSAAdd.Submission.Entrant.OptSquareR34MidCut

set_option autoImplicit false
set_option maxRecDepth 100000000
set_option maxHeartbeats 0

namespace ECDSAAdd.Entrant.OptSquareR34Cut

open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Entrant.MeasCut
open ECDSAAdd.Entrant.W4_Toom4_Square ECDSAAdd.Entrant.OptSquareR34
open ECDSAAdd.Entrant.OptSquareR34MidCut

def sitesF_r34 : List Site :=
  [⟨116, 141, 5651, 4305, 5586⟩, ⟨216, 427, 5535, 4277, 5570⟩,
   ⟨612, 540, 5647, 4574, 5637⟩, ⟨680, 107, 4471, 4603, 5587⟩,
   ⟨752, 110, 5647, 4373, 5640⟩, ⟨826, 113, 5587, 4335, 4893⟩,
   ⟨902, 116, 5640, 4965, 5566⟩, ⟨980, 105, 4893, 5123, 5548⟩]

theorem okF_r34 : scanOK tFR_r34.1 0 sitesF_r34 = true := by decide +kernel

def foldRevCut_r34 : Program := (cutScan tFR_r34.1 0 sitesF_r34).getD tFR_r34.1

theorem cutF_r34 : Cut tFR_r34.1 foldRevCut_r34 8 := by
  unfold foldRevCut_r34; exact cut_of_scanOK _ sitesF_r34 okF_r34

def preFR_r34 : Program :=
  leavesMakeR34 ++ (pIF_opt ++ pCF_opt ++ pFF_opt ++ tQP_r34.1)

def postFR_r34 : Program := pCR_opt ++ pIR_opt ++ leavesClearR34

def coreO24_R34_Cut0 : Program := preFR_r34 ++ (foldRevCut_r34 ++ postFR_r34)

attribute [local irreducible] leavesMakeR34 leavesClearR34 pIF_opt pCF_opt pFF_opt
  tQP_r34 tFR_r34 pCR_opt pIR_opt in
theorem coreO24_R34_Opt26_split :
    coreO24_R34_Opt26 = preFR_r34 ++ (tFR_r34.1 ++ postFR_r34) := by
  simp only [coreO24_R34_Opt26, toom4MidR34Opt26, preFR_r34, postFR_r34, List.append_assoc]

attribute [local irreducible] preFR_r34 postFR_r34 tFR_r34 foldRevCut_r34 in
theorem coreO24_R34_Cut0_ref : Ref coreO24_R34_Opt26 coreO24_R34_Cut0 8 :=
  (Ref.of_cut preFR_r34 postFR_r34 cutF_r34).cast coreO24_R34_Opt26_split.symm rfl

def sitesQ_r34 : List Site := [⟨3846, 1209, 5576, 33, 5101⟩]

theorem okQ_r34 : scanOK tQP_r34.1 0 sitesQ_r34 = true := by decide +kernel

def qpCut_r34 : Program := (cutScan tQP_r34.1 0 sitesQ_r34).getD tQP_r34.1

theorem cutQ_r34 : Cut tQP_r34.1 qpCut_r34 1 := by
  unfold qpCut_r34; exact cut_of_scanOK _ sitesQ_r34 okQ_r34

theorem qpCut_r34_eq : qpCut_r34 = cutApply tQP_r34.1 0 sitesQ_r34 := by
  unfold qpCut_r34; exact getD_cutScan_eq _ _ okQ_r34

theorem foldRevCut_r34_eq : foldRevCut_r34 = cutApply tFR_r34.1 0 sitesF_r34 := by
  unfold foldRevCut_r34; exact getD_cutScan_eq _ _ okF_r34

def preQP_r34 : Program :=
  leavesMakeR34 ++ (pIF_opt ++ pCF_opt ++ pFF_opt)

attribute [local irreducible] leavesMakeR34 pIF_opt pCF_opt pFF_opt tQP_r34 foldRevCut_r34 postFR_r34 in
theorem coreO24_R34_Cut0_split :
    coreO24_R34_Cut0 = preQP_r34 ++ (tQP_r34.1 ++ (foldRevCut_r34 ++ postFR_r34)) := by
  simp only [coreO24_R34_Cut0, preFR_r34, preQP_r34, List.append_assoc]

def coreO24_R34_Cut9 : Program := preQP_r34 ++ (qpCut_r34 ++ (foldRevCut_r34 ++ postFR_r34))

attribute [local irreducible] preQP_r34 qpCut_r34 foldRevCut_r34 postFR_r34 tQP_r34 coreO24_R34_Cut0 in
theorem coreO24_R34_Cut9_ref : Ref coreO24_R34_Opt26 coreO24_R34_Cut9 9 :=
  coreO24_R34_Cut0_ref.trans ((Ref.of_cut preQP_r34 (foldRevCut_r34 ++ postFR_r34) cutQ_r34).cast coreO24_R34_Cut0_split.symm rfl)

def sitesQF_r34 : List Site := [⟨5026, 1133, 4113, 4471, 5567⟩]

private def checkQFAndR_r34 (base : Program) : Bool :=
  let qf := cutApply base 0 sitesQF_r34
  scanOK base 0 sitesQF_r34 &&
  decide (qf[7130]? = some (.CCX 4893 4574 5574)) &&
  decide (qf[7130 + 1 + 2795]? = some (.measureX 5574 [] [.CZ 5579 4192])) &&
  chainOK ((qf.drop (7130 + 1)).take 2795) false (anchor 5574 [] [.CZ 5579 4192])
    [(2236, false, [(5574, 5574)]), (1677, false, [(5574, 5574)]), (1118, false, [(5574, 5574)]),
      (559, false, [(5574, 5574)])] false [(5574, 5574)]

private theorem okQF_and_R_r34_sound (base : Program) (h : checkQFAndR_r34 base = true) :
    scanOK base 0 sitesQF_r34 = true ∧
    (cutApply base 0 sitesQF_r34)[7130]? = some (.CCX 4893 4574 5574) ∧
    (cutApply base 0 sitesQF_r34)[7130 + 1 + 2795]? = some (.measureX 5574 [] [.CZ 5579 4192]) ∧
    chainOK (((cutApply base 0 sitesQF_r34).drop (7130 + 1)).take 2795) false (anchor 5574 [] [.CZ 5579 4192])
      [(2236, false, [(5574, 5574)]), (1677, false, [(5574, 5574)]), (1118, false, [(5574, 5574)]),
        (559, false, [(5574, 5574)])] false [(5574, 5574)] = true := by
  simp only [checkQFAndR_r34, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem okQF_and_R_r34_val :
    checkQFAndR_r34 (cutApply tQP_r34.1 0 sitesQ_r34 ++ cutApply tFR_r34.1 0 sitesF_r34) = true := by
  decide +kernel

theorem okQF_r34 : scanOK (qpCut_r34 ++ foldRevCut_r34) 0 sitesQF_r34 = true := by
  rw [qpCut_r34_eq, foldRevCut_r34_eq]; exact (okQF_and_R_r34_sound _ okQF_and_R_r34_val).1

def qfCut_r34 : Program := (cutScan (qpCut_r34 ++ foldRevCut_r34) 0 sitesQF_r34).getD (qpCut_r34 ++ foldRevCut_r34)

theorem cutQF_r34 : Cut (qpCut_r34 ++ foldRevCut_r34) qfCut_r34 1 := by
  unfold qfCut_r34; exact cut_of_scanOK _ sitesQF_r34 okQF_r34

attribute [local irreducible] preQP_r34 qpCut_r34 foldRevCut_r34 postFR_r34 in
theorem coreO24_R34_Cut9_split :
    coreO24_R34_Cut9 = preQP_r34 ++ ((qpCut_r34 ++ foldRevCut_r34) ++ postFR_r34) := by
  simp only [coreO24_R34_Cut9, List.append_assoc]

def coreO24_R34_Cut10 : Program := preQP_r34 ++ (qfCut_r34 ++ postFR_r34)

attribute [local irreducible] preQP_r34 qpCut_r34 foldRevCut_r34 qfCut_r34 postFR_r34 coreO24_R34_Cut9 in
theorem coreO24_R34_Cut10_ref : Ref coreO24_R34_Opt26 coreO24_R34_Cut10 10 :=
  coreO24_R34_Cut9_ref.trans ((Ref.of_cut preQP_r34 postFR_r34 cutQF_r34).cast coreO24_R34_Cut9_split.symm rfl)

theorem qfCut_r34_eq : qfCut_r34 = cutApply (qpCut_r34 ++ foldRevCut_r34) 0 sitesQF_r34 := by
  unfold qfCut_r34; exact getD_cutScan_eq _ _ okQF_r34

theorem okR_k_r34 : qfCut_r34[7130]? = some (.CCX 4893 4574 5574) := by
  rw [qfCut_r34_eq, qpCut_r34_eq, foldRevCut_r34_eq]; exact (okQF_and_R_r34_sound _ okQF_and_R_r34_val).2.1

theorem okR_m_r34 : qfCut_r34[7130 + 1 + 2795]? = some (.measureX 5574 [] [.CZ 5579 4192]) := by
  rw [qfCut_r34_eq, qpCut_r34_eq, foldRevCut_r34_eq]; exact (okQF_and_R_r34_sound _ okQF_and_R_r34_val).2.2.1

theorem okR_chain_r34 :
    chainOK ((qfCut_r34.drop (7130 + 1)).take 2795) false (anchor 5574 [] [.CZ 5579 4192])
      [(2236, false, [(5574, 5574)]), (1677, false, [(5574, 5574)]), (1118, false, [(5574, 5574)]),
        (559, false, [(5574, 5574)])] false [(5574, 5574)] = true := by
  rw [qfCut_r34_eq, qpCut_r34_eq, foldRevCut_r34_eq]; exact (okQF_and_R_r34_sound _ okQF_and_R_r34_val).2.2.2

def qfCut2_r34 : Program :=
  qfCut_r34.take 7130 ++ .measureX 5574 [] [.CZ 4893 4574] :: qfCut_r34.drop (7130 + 1)

theorem cutR_r34 : Cut qfCut_r34 qfCut2_r34 1 :=
  cut_at qfCut_r34 7130 2795 4893 4574 5574 [] [.CZ 5579 4192] okR_k_r34 okR_m_r34 (by decide) (by decide)
    (pullR_of_chainOK _ _ _ _ okR_chain_r34)

/-- `coreO24_R34_Opt26` with 11 measured clears (`42,087 T`, `-37 T` vs `coreO24_R34_raw`). -/
def coreO24_R34_Cut : Program := preQP_r34 ++ (qfCut2_r34 ++ postFR_r34)

attribute [local irreducible] preQP_r34 qfCut_r34 qfCut2_r34 postFR_r34 in
theorem coreO24_R34_Cut_ref : Ref coreO24_R34_Opt26 coreO24_R34_Cut 11 :=
  coreO24_R34_Cut10_ref.trans ((Ref.of_cut preQP_r34 postFR_r34 cutR_r34).cast rfl rfl)

attribute [local irreducible] coreO24_R34_Cut coreO24_R34_Opt26 in
theorem coreO24_R34_Cut_spec : W4_Toom4_Outer.CoreToom4Spec coreO24_R34_Cut := by
  intro X M Bc hX hM s m' hG hOut hMv hPool
  have hph : ∀ m, (run coreO24_R34_Opt26 m s).phase = s.phase :=
    fun m => (coreO24_R34_Opt26_spec X M Bc hX hM s m hG hOut hMv hPool).1
  obtain ⟨m, e⟩ := coreO24_R34_Cut_ref.sim s hph m'
  rw [e]
  exact coreO24_R34_Opt26_spec X M Bc hX hM s m hG hOut hMv hPool

attribute [local irreducible] coreO24_R34_Cut coreO24_R34_Opt26 in
theorem coreO24_R34_Cut_static :
    (∀ w ∈ wires coreO24_R34_Cut, w ∈ W4_Toom4_Wire.toom4U) ∧
    ECDSAAdd.Arithmetic.GatePhysical coreO24_R34_Cut ∧
    toffoliCount coreO24_R34_Cut = 42087 ∧
    measurementCount coreO24_R34_Cut ≤ 41999 ∧
    Challenge.gateSlots coreO24_R34_Cut ≤ 626600 := by
  obtain ⟨hW, hP, hT, hM, hS⟩ := coreO24_R34_Opt26_static
  have r := coreO24_R34_Cut_ref
  refine ⟨fun w hw => hW w (r.ws hw), r.ph hP, ?_, ?_, ?_⟩
  · have := r.tof; omega
  · have := r.mc; omega
  · have := r.sl; omega

end ECDSAAdd.Entrant.OptSquareR34Cut