import ECDSAAdd.Submission.Entrant.MainBase
import ECDSAAdd.Submission.Entrant.OptSquareR34Cut

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ECDSAAdd.Entrant.OptSquareR34Wire

open private
  ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.divMainHooks
  from ECDSAAdd.Submission.Entrant.MainBase

open ECDSAAdd Challenge ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic StairSiteAvoidance

/-- `squareOpt` over the negated-`R3`/`R4` + MidCut26 + MeasCut12 Toom-4 core `OptSquareR34Cut.coreO24_R34_Cut`. -/
def squareR34 (k : Fp) : Program :=
  SquareOdd.fanY ++
    renameProgram SquareOdd.rotY OptSquareR34Cut.coreO24_R34_Cut ++
    SquareOdd.fanY ++
    W4_Q1518_SquareB.routed24 (k + ((ControlLoan1589BFFold.K : Fp) + (W4_Toom4_Square.foldDelta : Fp)))

theorem squareR34_oddNC (k : Fp) : SqOddContract.SquareOddNC (squareR34 k) k :=
  W4_Toom4_Outer.squareToom4_oddNC_gen OptSquareR34Cut.coreO24_R34_Cut OptSquareR34Cut.coreO24_R34_Cut_spec k

private theorem fanY_slots_r34 : Challenge.gateSlots SquareOdd.fanY = 255 := by
  show Challenge.gateSlots ((List.range' 258 255).map (fun q => Instr.CX 513 q)) = 255
  have h : ∀ l : List Wire, Challenge.gateSlots (l.map (fun q => Instr.CX 513 q)) = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.length_cons]
      rw [show (Instr.CX 513 a :: l.map (fun q => Instr.CX 513 q)) = [Instr.CX 513 a] ++ l.map (fun q => Instr.CX 513 q)
        from rfl, Challenge.gateSlots_append, ih]
      simp only [Challenge.gateSlots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Challenge.instructionSlots]
      omega
  rw [h, List.length_range']

attribute [local irreducible] OptSquareR34Cut.coreO24_R34_Cut W4_Q1518_SquareB.routed24 in
private theorem squareR34_counts (k : Fp) :
    toffoliCount (squareR34 k) = 43109 ∧
    measurementCount (squareR34 k) ≤ 43026 ∧
    Challenge.gateSlots (squareR34 k) ≤ 652113 := by
  obtain ⟨_, _, hT, hM, hS⟩ := OptSquareR34Cut.coreO24_R34_Cut_static
  have hr := W4_Q1518_SquareB.routed24_counts (k + ((ControlLoan1589BFFold.K : Fp) + (W4_Toom4_Square.foldDelta : Fp)))
  have hm := Stair44Square.routedMetrics (k + ((ControlLoan1589BFFold.K : Fp) + (W4_Toom4_Square.foldDelta : Fp)))
  have he := E1ReflectedPlacement.entryR_counts StairSquareContract.L0
    (k + ((ControlLoan1589BFFold.K : Fp) + (W4_Toom4_Square.foldDelta : Fp)))
  have hs := E1ReflectedPlacement.entryR_slots StairSquareContract.L0
    (k + ((ControlLoan1589BFFold.K : Fp) + (W4_Toom4_Square.foldDelta : Fp)))
  have hrot := renameProgram_counts SquareOdd.rotY OptSquareR34Cut.coreO24_R34_Cut
  have hrs := Baselines.rename_gateSlots SquareOdd.rotY OptSquareR34Cut.coreO24_R34_Cut
  have hfan := SquareOdd.fanY_counts
  have hfs := fanY_slots_r34
  rw [squareR34]
  simp only [toffoliCount_append, measurementCount_append, Challenge.gateSlots_append]
  refine ⟨by omega, by omega, by omega⟩

private theorem UG_eq_ugB_r34 (q : Wire) : UG q = StairPlaceFast.ugB q := StairPlaceFast.ug_eqB q

attribute [local irreducible] OptSquareR34Cut.coreO24_R34_Cut W4_Q1518_SquareB.routed24 in
/-- Optimized 1,005-wire Toom-4 square with negated-`R3`/`R4` + MidCut26 + MeasCut12
    (credit `5,397 T`, `+126 T` over `OptSquare.squareCut`, `-2,311 M`). -/
theorem sqR34 : N1CertV1aT4.SquareP squareR34 5396 43026 652113 where
  odd_ok k := squareR34_oddNC k
  phys k := by
    rw [squareR34, gatePhysical_append, gatePhysical_append, gatePhysical_append]
    exact ⟨⟨⟨SquareOdd.fanY_physical,
      gatePhysical_rename _ SquareOdd.rotY.injective _ OptSquareR34Cut.coreO24_R34_Cut_static.2.1⟩,
      SquareOdd.fanY_physical⟩, W4_Q1518_SquareB.routed24_physical _⟩
  piece_ok k := by
    have hyGood : ∀ q ∈ StairSquareContract.L0.point.y,
        W4_Q1518_SquareB.good1518B (StairPlaceFast.ugB q) = true := by
      have h : (List.range' 258 256).all (fun q => W4_Q1518_SquareB.good1518B (StairPlaceFast.ugB q)) = true := by
        decide +kernel
      intro q hq; rw [SquareOdd.y_eq] at hq; exact List.all_eq_true.mp h q hq
    have hFanOK : PieceOK W4_Q1518_SquareB.holes68 UG SquareOdd.fanY :=
      W4_Q1518_SquareB.pieceOK_of_good1518 (fun x hx => by
        rw [UG_eq_ugB_r34]; exact hyGood x (SquareOdd.wires_fanY x hx))
    have hCore : PieceOK W4_Q1518_SquareB.holes68 UG
        (renameProgram SquareOdd.rotY OptSquareR34Cut.coreO24_R34_Cut) := by
      apply W4_Q1518_SquareB.pieceOK_of_good1518
      intro x hx
      rw [UG_eq_ugB_r34]
      rw [renameProgram_support, Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hyU : y ∈ W4_Toom4_Wire.toom4U := OptSquareR34Cut.coreO24_R34_Cut_static.1 y hy
      rw [SquareOdd.rotY_apply]
      exact List.all_eq_true.mp W4_Toom4_Wire.toom4U_good y hyU
    rw [squareR34]
    exact ((hFanOK.append hCore).append hFanOK).append (W4_Q1518_SquareB.routed24_pieceOK _)
  creditT k := by
    have h := (squareR34_counts k).1
    have g := W4_Toom4_Wire.stockSquare_tc_ge k
    omega
  countM k := by
    have h := (squareR34_counts k).2.1
    omega
  countS k := by
    have h := (squareR34_counts k).2.2
    omega

def entryR34 : Challenge.Entry :=
  N1CertV1aT4.entryOfP
    W4_Q1518_SweepConstGeWire.divide_Stack_Z
    W4_Q1518_SweepConstGeWire.multiply_Stack_Z
    squareR34

def boundsR34 : Challenge.Bounds := ⟨2020263, 1511043, 1518, 72000000⟩

theorem certificateR34_main : Challenge.Certificate entryR34 boundsR34 :=
  N1CertV1aT4.certificateP_of
    W4_Q1518_SweepConstGeWire.divide_Stack_Z
    W4_Q1518_SweepConstGeWire.multiply_Stack_Z
    squareR34 sqR34
    (W4_Q1518_SweepConstGeWire.contractsSweepConstGe
      ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.divMainHooks
      ECDSAAdd.Entrant.W4_Q1518_SweepConstGeWire.dxStockSpec_Z_proved
      ECDSAAdd.Entrant.W4_Q1518_SweepConstGeWire.seg450DivSpec_Z_proved
      ECDSAAdd.Entrant.N1KDd.ren_unleaveXE5_sim
      ECDSAAdd.Entrant.N1KDd.ren_edge45P_R_sim
      squareR34 sqR34.odd_ok)
    boundsR34 (by decide) (by decide) (by decide) (by decide)

end ECDSAAdd.Entrant.OptSquareR34Wire