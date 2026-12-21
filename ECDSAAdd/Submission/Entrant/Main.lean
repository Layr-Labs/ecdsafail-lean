import ECDSAAdd.Challenge.Contract
import ECDSAAdd.Framework.Semantics
import ECDSAAdd.Framework.WireRename
import ECDSAAdd.Submission.Entrant.FullLogic
import ECDSAAdd.Submission.Entrant.StairSideA
import ECDSAAdd.Submission.Entrant.Stair44Stock
import ECDSAAdd.Submission.Entrant.OddField
import ECDSAAdd.Submission.Entrant.MainP1
import ECDSAAdd.Submission.Entrant.Mixed20D
import ECDSAAdd.Submission.Entrant.MainM0
import ECDSAAdd.Submission.Entrant.MainA
import ECDSAAdd.Submission.Entrant.Wave3Initial
import ECDSAAdd.Framework.WireRenamePool
import ECDSAAdd.Submission.Entrant.DeadCarry
import ECDSAAdd.Framework.Cost
import ECDSAAdd.Submission.Entrant.MainW3
import ECDSAAdd.Submission.Entrant.MainT4
import ECDSAAdd.Submission.Entrant.SweepConstGe
import ECDSAAdd.Submission.Entrant.MainCore
import ECDSAAdd.Submission.Entrant.MainOptSquare

set_option linter.constructorNameAsVariable false
set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000


section
-- pasted module N1_CertRung4.lean
set_option maxRecDepth 100000

/-!
# `N1_CertRung4`: the Rung-4 certificate = Stack + Toom-4 `pool1005` on Q1518

Instantiates `N1CertV1aT4.certificateP_of` at `OptSquare.squareCut` (`OptSquare`),
with a 5,271-Toffoli credit for the optimized square (`k2OddHeld` on `R2`, `k2HeldV3` on `R1, R5, R6`, the
21-op interpolation) and fused archive bank hooks (`oten62_24` on banks `86` and `88`). The entry has bounds
`⟨2021658, 1514448, 1518, 72000000⟩` and score `3,068,876,844`.
-/


namespace ECDSAAdd.Entrant.N1CertRung4

open ECDSAAdd Challenge ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic StairSiteAvoidance

private theorem fanY_slots_opt : Challenge.gateSlots SquareOdd.fanY = 255 := by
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

attribute [local irreducible] OptSquare.coreO24_Cut W4_Q1518_SquareB.routed24 in
private theorem squareOpt_counts (k : Fp) :
    toffoliCount (OptSquare.squareCut k) = 43234 ∧
    measurementCount (OptSquare.squareCut k) ≤ 45338 ∧
    Challenge.gateSlots (OptSquare.squareCut k) ≤ 737524 := by
  obtain ⟨_, _, hT, hM, hS⟩ := OptSquare.coreO24_Cut_static
  have hr := W4_Q1518_SquareB.routed24_counts (k + ((ControlLoan1589BFFold.K : Fp) + (W4_Toom4_Square.foldDelta : Fp)))
  have hm := Stair44Square.routedMetrics (k + ((ControlLoan1589BFFold.K : Fp) + (W4_Toom4_Square.foldDelta : Fp)))
  have he := E1ReflectedPlacement.entryR_counts StairSquareContract.L0
    (k + ((ControlLoan1589BFFold.K : Fp) + (W4_Toom4_Square.foldDelta : Fp)))
  have hs := E1ReflectedPlacement.entryR_slots StairSquareContract.L0
    (k + ((ControlLoan1589BFFold.K : Fp) + (W4_Toom4_Square.foldDelta : Fp)))
  have hrot := renameProgram_counts SquareOdd.rotY OptSquare.coreO24_Cut
  have hrs := Baselines.rename_gateSlots SquareOdd.rotY OptSquare.coreO24_Cut
  have hfan := SquareOdd.fanY_counts
  have hfs := fanY_slots_opt
  rw [OptSquare.squareCut]
  simp only [toffoliCount_append, measurementCount_append, Challenge.gateSlots_append]
  refine ⟨by omega, by omega, by omega⟩

private theorem UG_eq_ugB_opt (q : Wire) : UG q = StairPlaceFast.ugB q := StairPlaceFast.ug_eqB q

attribute [local irreducible] OptSquare.coreO24_Cut W4_Q1518_SquareB.routed24 in
/-- Optimized 1,005-wire Toom-4 square using odd/even held-carry Karatsuba (`R2`, `R1`, `R5`, `R6`),
    partial-spill no-top `R4` and the 21-op interpolation (credit `5,271 T`, `+2,163 T` over stock Toom-4 leaves). -/
theorem sqOpt : N1CertV1aT4.SquareP OptSquare.squareCut 5271 45338 737524 where
  odd_ok k := OptSquare.squareCut_oddNC k
  phys k := by
    rw [OptSquare.squareCut, gatePhysical_append, gatePhysical_append, gatePhysical_append]
    exact ⟨⟨⟨SquareOdd.fanY_physical,
      gatePhysical_rename _ SquareOdd.rotY.injective _ OptSquare.coreO24_Cut_static.2.1⟩,
      SquareOdd.fanY_physical⟩, W4_Q1518_SquareB.routed24_physical _⟩
  piece_ok k := by
    have hyGood : ∀ q ∈ StairSquareContract.L0.point.y,
        W4_Q1518_SquareB.good1518B (StairPlaceFast.ugB q) = true := by
      have h : (List.range' 258 256).all (fun q => W4_Q1518_SquareB.good1518B (StairPlaceFast.ugB q)) = true := by
        decide +kernel
      intro q hq; rw [SquareOdd.y_eq] at hq; exact List.all_eq_true.mp h q hq
    have hFanOK : PieceOK W4_Q1518_SquareB.holes68 UG SquareOdd.fanY :=
      W4_Q1518_SquareB.pieceOK_of_good1518 (fun x hx => by
        rw [UG_eq_ugB_opt]; exact hyGood x (SquareOdd.wires_fanY x hx))
    have hCore : PieceOK W4_Q1518_SquareB.holes68 UG
        (renameProgram SquareOdd.rotY OptSquare.coreO24_Cut) := by
      apply W4_Q1518_SquareB.pieceOK_of_good1518
      intro x hx
      rw [UG_eq_ugB_opt]
      rw [renameProgram_support, Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have hyU : y ∈ W4_Toom4_Wire.toom4U := OptSquare.coreO24_Cut_static.1 y hy
      rw [SquareOdd.rotY_apply]
      exact List.all_eq_true.mp W4_Toom4_Wire.toom4U_good y hyU
    rw [OptSquare.squareCut]
    exact ((hFanOK.append hCore).append hFanOK).append (W4_Q1518_SquareB.routed24_pieceOK _)
  creditT k := by
    have h := (squareOpt_counts k).1
    have g := W4_Toom4_Wire.stockSquare_tc_ge k
    omega
  countM k := by
    have h := (squareOpt_counts k).2.1
    omega
  countS k := by
    have h := (squareOpt_counts k).2.2
    omega

def entryRung4 : Challenge.Entry :=
  N1CertV1aT4.entryOfP KCutStack.divide_Stack_v1a_cut KCutStack.multiply_Stack_cut
    OptSquare.squareCut

/-- Held-carry Karatsuba Toom-4 leaves (`k2OddHeld` on `R2` and `k2HeldV3` on `R1, R5, R6`),
    partial-spill no-top `R4` (`OptSquare`), the 21-op interpolation, and fused bank hooks `oten62_24` on
    banks `86` and `88` (`cryptography.consulting`): `T = 2006621 + 20308 - 5271 = 2,021,658`. -/
def boundsRung4 : Challenge.Bounds := ⟨2020706, 1513952, 1518, 72000000⟩

theorem certificateRung4 : Challenge.Certificate entryRung4 boundsRung4 :=
  N1CertV1aT4.certificateP_of KCutStack.divide_Stack_v1a_cut KCutStack.multiply_Stack_cut
    OptSquare.squareCut sqOpt
    (KCutStack.contractsStackP_cut OptSquare.squareCut sqOpt.odd_ok)
    boundsRung4 (by decide) (by decide) (by decide) (by decide)

end ECDSAAdd.Entrant.N1CertRung4
end

/-!
# `ShadowCodec450Wire`: End-to-End Integration of `ShadowCodec450` (`-80 T` on `div`/`mul` + `-1 T` `tinyMulExit_cut`)

Stacks on top of `OptSquareMidCutV2` (`-38 T`, `sqOpt = 5,068`) and `d211c9a` (`21,054` raw stack):
- Division `newDiv450Core`: `-42 T, -41 M, -325 slots` vs `oldDiv450Core`
- Multiplication `newMul450Core`: `-38 T, -41 M, -317 slots` vs `oldMul450Core_S`
- Plus `KCutStack.tinyMulExit_cut`: `-1 T` on `multiply_Stack_Codec450`
- Combined: `dT = 20,973`, `T = 2,006,621 + 20,973 - 5,068 = 2,022,526`, `Q = 1,518`, Score = `3,070,194,468`.
-/

section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge W4_Q1518_Assembly
open W4_Q1518_Late450 W4_Q1518_Late450_Stack Rolling1588Lifetime
open W4_Q1518_ShadowCodec450 W4_Q1518_ShadowCodec450Bridge W4_Q1518_ShadowCodec450Core

/-! ## 1. Program Definitions & 3-Way Splits -/

def preCore450Div_S : Program :=
  let mid : Program :=
    ((TailB3_h31.coreL450FY_h31.drop 2).take 2 ++ edge45P_newF_S ++ (TailB3_h31.coreL450FY_h31.drop 7).take 2).flatten
  let parkP : Program := TailB3_h31.coreL450FY_h31.getD 10 []
  dropCtlW 440 (Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e4) ++ mid ++ leaveXE5_S ++ parkP

def postCore450Mul_S : Program :=
  let parkInvP : Program := TailB3_h31.coreL450RY_h31.getD 1 []
  let mid : Program :=
    ((TailB3_h31.coreL450RY_h31.drop 3).take 2 ++ edge45P_newR_S ++ (TailB3_h31.coreL450RY_h31.drop 8).take 2).flatten
  parkInvP ++ unleaveXE5_S ++ mid ++
    dropCtlW 440 (Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e4)

def postCore450Mul_noRS : Program :=
  let parkInvP : Program := TailB3_h31.coreL450RY_h31.getD 1 []
  let mid : Program :=
    ((TailB3_h31.coreL450RY_h31.drop 3).take 2 ++ Shadow20.MergeCut_h31.newR45_h31 ++
      (TailB3_h31.coreL450RY_h31.drop 8).take 2).flatten
  parkInvP ++ ccxToCxAt 168 false (ccxToCxAt 82 true Shadow20.MergeCut_h31.unleaveXE5_h31) ++ mid ++
    dropCtlW 440 (Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e4)

def archiveSeg450Ext24Div_Codec450 : Program :=
  unpack425BodyG0 ++
    renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' preCore450Div_S) ++
    newDiv450Core ++
    e138Placed450

def archiveSeg450Ext24Mul_Codec450 : Program :=
  newMul450Core ++
    renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' postCore450Mul_S) ++
    pack425BodyG0

def archiveSeg450Ext24Mul_Codec450_noRS : Program :=
  newMul450Core ++
    renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' postCore450Mul_noRS) ++
    pack425BodyG0

def archiveRow450Ext24Div_Codec450 : Program :=
  archiveSeg450Ext24Div_Codec450 ++ archivePacketsExt24F

def archiveRow450Ext24Mul_Codec450 : Program :=
  archivePacketsExt24R ++ archiveSeg450Ext24Mul_Codec450

def entryTailPrefix_Codec450 : Program :=
  group75SignExt24 true ++
    cutRow380Div_S ++
    cutRow410Div_PC ++
    archiveRow450Ext24Div_Codec450 ++
    cutRowHighDiv_PC 62 47 450 465 90 3 ++
    cutRowHighDiv_PC 47 32 465 480 93 3 ++
    cutRowHighDiv_PC 32 22 480 490 96 2 ++
    cutRowHighDiv_PC 22 12 490 500 98 2 ++
    forwardLastExt24_PC

def entryFieldHosted_Codec450 : Program :=
  StairSchedule.fieldRename
    (firstPacketQ1518 true ++ FourScratchWindow.clearProgram ++
      renameProgram Prefix1590.borrow entryTailPrefix_Codec450) ++
    setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename entryLowSuffix_Stack ++
    StairSchedule.hostedX ++ WindowFieldParity.setup

def exitHeadSuffix_Codec450 : Program :=
  reverseLastExt24_PC ++
    cutRowHighMul_PC 22 12 490 500 98 2 ++
    cutRowHighMul_PC 32 22 480 490 96 2 ++
    cutRowHighMul_PC 47 32 465 480 93 3 ++
    cutRowHighMul_PC 62 47 450 465 90 3 ++
    archiveRow450Ext24Mul_Codec450 ++
    cutRow410Mul_PC ++
    cutRow380Mul_S ++
    group75SignExt24 false

def exitFieldHosted_Codec450 : Program :=
  WindowFieldParity.setup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename exitLowPrefix_Stack ++
    setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename
      (renameProgram Prefix1590.borrow exitHeadSuffix_Codec450 ++
        FourScratchWindow.unprefix ++ firstPacketQ1518 false)

def divide_Stack_Codec450 : Program :=
  phasePlace walkTrue380F_S ++
    phasePlace firstPack380Tail ++
    kernelPlace entryFieldHosted_Codec450 ++
    phasePlace reverseEnd ++
    phasePlace (walkFalse450Ext24R_S 55) ++
    phasePlace (renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base))

def multiply_Stack_Codec450_raw (k : Nat) : Program :=
  phasePlace (walkFalse450Ext24F_S 54) ++
    phasePlace forwardEnd ++
    kernelPlace exitFieldHosted_Codec450 ++
    phasePlace firstUnpack380Head_S ++
    phasePlace walkTrue380R_S ++
    exitX1518 k

def mulBodyCodec450 : Program :=
  phasePlace (walkFalse450Ext24F_S 54) ++ phasePlace Stair44Outer.forwardEnd ++
    kernelPlace exitFieldHosted_Codec450 ++ phasePlace firstUnpack380Head_S ++ phasePlace walkTrue380R_S

def divHeadCodec450 : Program :=
  N1Skel.divHeadOf walkTrue380F_S entryFieldHosted_Codec450

def divRawCodec450 : Program :=
  divHeadCodec450 ++ N1Skel.divTailS

def mulRawCodec450 (k : Nat) : Program :=
  renameProgram phaseHost (Stair44Kernel.firstR ++ walkFalse450Ext24F_S 54 ++ Stair44Outer.forwardEnd) ++
    exitFieldHosted_Codec450 ++ renameProgram phaseHost (firstUnpack380Head_S ++ walkTrue380R_S ++
      renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k))

-- `multiply_Stack_Codec450`: apply `KCutStack.tinyMulExit_cut` (`-1 T`) on top of `multiply_Stack_Codec450_raw`!
def mulAfterExit_Codec450 (k : Nat) : Program :=
  phasePlace (renameProgram Stair44WalkMap.rest (Shadow7.exitLoadP 450 false ++ Rolling1588TickGap.forward false 451 54)) ++
  phasePlace forwardEnd ++
  kernelPlace exitFieldHosted_Codec450 ++
  phasePlace firstUnpack380Head_S ++
  phasePlace walkTrue380R_S ++
  exitX1518 k

def multiply_Stack_Codec450 (k : Nat) : Program :=
  KCutStack.mulBeforeExit ++ KCutStack.tinyMulExit_cut ++ mulAfterExit_Codec450 k

private def rowP (P : Program) : Program :=
  StairSchedule.fieldRename (renameProgram Prefix1590.borrow P)

private def bkp (P : Program) : Program :=
  kernelPlace (rowP P)

private def fkp (P : Program) : Program :=
  kernelPlace (StairSchedule.fieldRename P)

private theorem renameProgram_app (f : Wire → Wire) (A B : Program) :
    renameProgram f (A ++ B) = renameProgram f A ++ renameProgram f B :=
  List.map_append

private theorem fieldRename_app (A B : Program) :
    StairSchedule.fieldRename (A ++ B) = StairSchedule.fieldRename A ++ StairSchedule.fieldRename B := by
  simp only [StairSchedule.fieldRename, StairSchedule.parityRename, renameProgram, List.map_append]

private theorem kernelPlace_app (A B : Program) :
    kernelPlace (A ++ B) = kernelPlace A ++ kernelPlace B := by
  simp only [kernelPlace, renameProgram, List.map_append]

private theorem phasePlace_app (A B : Program) :
    phasePlace (A ++ B) = phasePlace A ++ phasePlace B := by
  simp only [phasePlace, kernelPlace, renameProgram, List.map_append]

private theorem rowP_app (A B : Program) : rowP (A ++ B) = rowP A ++ rowP B := by
  simp only [rowP, renameProgram_app, fieldRename_app]

private theorem bkp_app (A B : Program) : bkp (A ++ B) = bkp A ++ bkp B := by
  simp only [bkp, rowP_app, kernelPlace_app]

-- 3-way splits for `entryTailPrefix` and `exitHeadSuffix`
def divPrefixCore : Program :=
  group75SignExt24 true ++ cutRow380Div_S ++ cutRow410Div_PC ++
    unpack425BodyG0 ++ renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' preCore450Div_S)

def divSuffixCore : Program :=
  e138Placed450 ++ archivePacketsExt24F ++
    cutRowHighDiv_PC 62 47 450 465 90 3 ++
    cutRowHighDiv_PC 47 32 465 480 93 3 ++
    cutRowHighDiv_PC 32 22 480 490 96 2 ++
    cutRowHighDiv_PC 22 12 490 500 98 2 ++
    forwardLastExt24_PC

def mulPrefixCore : Program :=
  reverseLastExt24_PC ++
    cutRowHighMul_PC 22 12 490 500 98 2 ++
    cutRowHighMul_PC 32 22 480 490 96 2 ++
    cutRowHighMul_PC 47 32 465 480 93 3 ++
    cutRowHighMul_PC 62 47 450 465 90 3 ++
    archivePacketsExt24R

def mulSuffixCore : Program :=
  renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' postCore450Mul_S) ++
    pack425BodyG0 ++ cutRow410Mul_PC ++ cutRow380Mul_S ++ group75SignExt24 false

private theorem entryTailPrefix_S_split :
    entryTailPrefix_Stack_V false = divPrefixCore ++ oldDiv450Core ++ divSuffixCore := by
  unfold entryTailPrefix_Stack_V archiveRow450Ext24Div_S_V archiveSeg450Ext24Div_S_V core450FY_S_V
    divPrefixCore preCore450Div_S oldDiv450Core divSuffixCore e138Placed450
  simp only [Bool.false_eq_true, ↓reduceIte, renameProgram_app, List.append_assoc]

private theorem entryTailPrefix_Codec450_split :
    entryTailPrefix_Codec450 = divPrefixCore ++ newDiv450Core ++ divSuffixCore := by
  unfold entryTailPrefix_Codec450 archiveRow450Ext24Div_Codec450 archiveSeg450Ext24Div_Codec450
    divPrefixCore divSuffixCore
  simp only [List.append_assoc]

private theorem exitHeadSuffix_S_split :
    exitHeadSuffix_Stack = mulPrefixCore ++ oldMul450Core_S ++ mulSuffixCore := by
  unfold exitHeadSuffix_Stack archiveRow450Ext24Mul_S archiveSeg450Ext24Mul_S core450RY_S
    mulPrefixCore oldMul450Core_S d26M450 mulSuffixCore postCore450Mul_S
  have hc528 : clean450MulLogical.contains 528 = true := by decide
  rw [hc528]
  simp only [renameProgram_app, List.append_assoc]

private theorem exitHeadSuffix_Codec450_split :
    exitHeadSuffix_Codec450 = mulPrefixCore ++ newMul450Core ++ mulSuffixCore := by
  unfold exitHeadSuffix_Codec450 archiveRow450Ext24Mul_Codec450 archiveSeg450Ext24Mul_Codec450
    mulPrefixCore mulSuffixCore
  simp only [List.append_assoc]

def divBeforeCore : Program :=
  phasePlace walkTrue380F_S ++ phasePlace firstPack380Tail ++
    fkp (firstPacketQ1518 true) ++ fkp FourScratchWindow.clearProgram ++ bkp divPrefixCore

def divAfterCore : Program :=
  bkp divSuffixCore ++
    kernelPlace setupOpen100 ++ kernelPlace StairSchedule.hostedX ++ kernelPlace WindowParityCaller.signWin ++
    kernelPlace (StairSchedule.fieldRename entryLowSuffix_Stack) ++
    kernelPlace StairSchedule.hostedX ++ kernelPlace WindowFieldParity.setup ++
    phasePlace reverseEnd ++ phasePlace (walkFalse450Ext24R_S 55) ++
    phasePlace (renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base))

def mulBeforeCore : Program :=
  phasePlace (walkFalse450Ext24F_S 54) ++ phasePlace forwardEnd ++
    kernelPlace WindowFieldParity.setup ++ kernelPlace StairSchedule.hostedX ++
    fkp exitLowPrefix_Stack ++
    kernelPlace setupOpen100 ++ kernelPlace StairSchedule.hostedX ++ kernelPlace WindowParityCaller.signWin ++
    bkp mulPrefixCore

def mulAfterCore (k : Nat) : Program :=
  bkp mulSuffixCore ++ fkp FourScratchWindow.unprefix ++ fkp (firstPacketQ1518 false) ++
    phasePlace firstUnpack380Head_S ++ phasePlace walkTrue380R_S ++ exitX1518 k

private theorem divide_Stack_v1a_core_split :
    divide_Stack_v1a = divBeforeCore ++ bkp oldDiv450Core ++ divAfterCore := by
  unfold divide_Stack_v1a divide_Stack_V entryFieldHosted_Stack_V
  rw [entryTailPrefix_S_split]
  simp only [divBeforeCore, divAfterCore, fkp, bkp, rowP,
    kernelPlace_app, fieldRename_app, renameProgram_app, List.append_assoc]

private theorem divide_Stack_Codec450_core_split :
    divide_Stack_Codec450 = divBeforeCore ++ bkp newDiv450Core ++ divAfterCore := by
  unfold divide_Stack_Codec450 entryFieldHosted_Codec450
  rw [entryTailPrefix_Codec450_split]
  simp only [divBeforeCore, divAfterCore, fkp, bkp, rowP,
    kernelPlace_app, fieldRename_app, renameProgram_app, List.append_assoc]

private theorem multiply_Stack_core_split (k : Nat) :
    multiply_Stack k = mulBeforeCore ++ bkp oldMul450Core_S ++ mulAfterCore k := by
  unfold multiply_Stack exitFieldHosted_Stack
  rw [exitHeadSuffix_S_split]
  simp only [mulBeforeCore, mulAfterCore, fkp, bkp, rowP,
    kernelPlace_app, fieldRename_app, renameProgram_app, List.append_assoc]

private theorem multiply_Stack_Codec450_core_split (k : Nat) :
    multiply_Stack_Codec450_raw k = mulBeforeCore ++ bkp newMul450Core ++ mulAfterCore k := by
  unfold multiply_Stack_Codec450_raw exitFieldHosted_Codec450
  rw [exitHeadSuffix_Codec450_split]
  simp only [mulBeforeCore, mulAfterCore, fkp, bkp, rowP,
    kernelPlace_app, fieldRename_app, renameProgram_app, List.append_assoc]

theorem multiply_Stack_Codec450_raw_split (k : Nat) :
    multiply_Stack_Codec450_raw k = KCutStack.mulBeforeExit ++ KCutStack.tinyMulExit ++ mulAfterExit_Codec450 k := by
  simp only [multiply_Stack_Codec450_raw, walkFalse450Ext24F_S, mixedFalse450Ext24F_S, forwardSuffix450P_S, exitNew450F_S,
    KCutStack.mulBeforeExit, KCutStack.tinyMulExit, mulAfterExit_Codec450,
    phasePlace_app, renameProgram_app, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

theorem multiply_Stack_Codec450_cut_spec (k : Nat) :
    ReadoutCut.CutM (multiply_Stack_Codec450 k) (multiply_Stack_Codec450_raw k) 1 := by
  rw [multiply_Stack_Codec450_raw_split k]
  exact (((ReadoutCut.CutM.refl _).app (KCut.cutM_absorb KCutStack.okTinyMul)).app
    (ReadoutCut.CutM.refl _)).cast (by omega)

-- Raw 3-way splits (for `callerDomain`)
def divRawBeforeCore : Program :=
  renameProgram phaseHost (Stair44Kernel.firstR ++ walkTrue380F_S ++ firstPack380Tail) ++
    StairSchedule.fieldRename (firstPacketQ1518 true ++ FourScratchWindow.clearProgram) ++ rowP divPrefixCore

def divRawAfterCore : Program :=
  rowP divSuffixCore ++
    setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename entryLowSuffix_Stack ++
    StairSchedule.hostedX ++ WindowFieldParity.setup ++
    renameProgram phaseHost reverseEnd ++ N1Skel.divTailS

def mulRawBeforeCore : Program :=
  renameProgram phaseHost (Stair44Kernel.firstR ++ walkFalse450Ext24F_S 54 ++ Stair44Outer.forwardEnd) ++
    WindowFieldParity.setup ++ StairSchedule.hostedX ++ StairSchedule.fieldRename exitLowPrefix_Stack ++
    setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++ rowP mulPrefixCore

def mulRawAfterCore (k : Nat) : Program :=
  rowP mulSuffixCore ++ StairSchedule.fieldRename (FourScratchWindow.unprefix ++ firstPacketQ1518 false) ++
    renameProgram phaseHost (firstUnpack380Head_S ++ walkTrue380R_S ++
      renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k))

private theorem divRawS_core_split :
    N1Skel.divRawS = divRawBeforeCore ++ rowP oldDiv450Core ++ divRawAfterCore := by
  unfold N1Skel.divRawS N1Skel.divHeadS N1Skel.divHeadOf entryFieldHosted_Stack_V
  rw [entryTailPrefix_S_split]
  simp only [divRawBeforeCore, divRawAfterCore, rowP, fieldRename_app, renameProgram_app, List.append_assoc]

private theorem divRawCodec450_core_split :
    divRawCodec450 = divRawBeforeCore ++ rowP newDiv450Core ++ divRawAfterCore := by
  unfold divRawCodec450 divHeadCodec450 N1Skel.divHeadOf entryFieldHosted_Codec450
  rw [entryTailPrefix_Codec450_split]
  simp only [divRawBeforeCore, divRawAfterCore, rowP, fieldRename_app, renameProgram_app, List.append_assoc]

private theorem mulRawS_core_split (k : Nat) :
    N1Skel.mulRawS k = mulRawBeforeCore ++ rowP oldMul450Core_S ++ mulRawAfterCore k := by
  unfold N1Skel.mulRawS exitFieldHosted_Stack
  rw [exitHeadSuffix_S_split]
  simp only [mulRawBeforeCore, mulRawAfterCore, rowP, fieldRename_app, renameProgram_app, List.append_assoc]

private theorem mulRawCodec450_core_split (k : Nat) :
    mulRawCodec450 k = mulRawBeforeCore ++ rowP newMul450Core ++ mulRawAfterCore k := by
  unfold mulRawCodec450 exitFieldHosted_Codec450
  rw [exitHeadSuffix_Codec450_split]
  simp only [mulRawBeforeCore, mulRawAfterCore, rowP, fieldRename_app, renameProgram_app, List.append_assoc]

/-! ## 2. Static Contracts: Physicality, Counts, `TailOK`, `PieceOK`, `callerDomain`, Shapes -/

private theorem mc_ccxToCxAt_local (idx : Nat) (b : Bool) (P : Program) :
    measurementCount (ccxToCxAt idx b P) = measurementCount P := by
  unfold ccxToCxAt
  cases h : P.drop idx with
  | nil => rfl
  | cons g suf =>
    cases g with
    | X _ => rfl
    | CX _ _ => rfl
    | measureX _ _ _ => rfl
    | CCX a c t =>
      have hP : P = P.take idx ++ [Instr.CCX a c t] ++ suf := by
        have := (List.take_append_drop idx P).symm
        rw [h] at this
        simpa [List.append_assoc] using this
      conv_rhs => rw [hP]
      rw [measurementCount_append, measurementCount_append, measurementCount_append, measurementCount_append]
      cases b <;> rfl

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount
  ECDSAAdd.measurementCount Challenge.gateSlots GatePhysical
  divide_Stack_v1a divide_Stack_V multiply_Stack N1Skel.divRawS N1Skel.mulRawS

private theorem tailOK_of_outerGood {P : Program}
    (h : ∀ q ∈ wires P, W4_Q1518_ContractsA2.outerGoodMask.testBit q = true) :
    W4_Q1518_ContractsA2.TailOK P :=
  fun q hq => W4_Q1518_ContractsA2.outerGood_caller (h q hq)

private theorem tailOK_newDiv450Core : W4_Q1518_ContractsA2.TailOK newDiv450Core := by
  apply tailOK_of_outerGood
  intro q hq
  unfold newDiv450Core at hq
  simp only [wires_append, Finset.mem_union] at hq
  rcases hq with (hR | hM) | hP
  · rw [renameProgram_support, Finset.mem_image] at hR
    obtain ⟨u, hu, rfl⟩ := hR
    rw [rowSwapPerm24_eqB]
    exact StairWireCheck.allSites_sound _ _ newCores_outerGood_sites.2.2.2 u
      (by simp only [wires_append, Finset.mem_union] at hu ⊢; tauto)
  · exact StairWireCheck.allSites_sound _ _ newCores_outerGood_sites.2.2.1 q
      (by simp only [wires_append, Finset.mem_union]; left; exact hM)
  · exact StairWireCheck.allSites_sound _ _ newCores_outerGood_sites.1 q hP

private theorem tailOK_newMul450Core : W4_Q1518_ContractsA2.TailOK newMul450Core := by
  apply tailOK_of_outerGood
  intro q hq
  unfold newMul450Core at hq
  simp only [wires_append, Finset.mem_union] at hq
  rcases hq with (hU | hM) | hR
  · exact StairWireCheck.allSites_sound _ _ newCores_outerGood_sites.2.1 q hU
  · exact StairWireCheck.allSites_sound _ _ newCores_outerGood_sites.2.2.1 q
      (by simp only [wires_append, Finset.mem_union]; right; exact hM)
  · rw [renameProgram_support, Finset.mem_image] at hR
    obtain ⟨u, hu, rfl⟩ := hR
    rw [rowSwapPerm24_eqB]
    exact StairWireCheck.allSites_sound _ _ newCores_outerGood_sites.2.2.2 u
      (by simp only [wires_append, Finset.mem_union] at hu ⊢; tauto)

private theorem gatePhysical_bkp {P : Program} (h : GatePhysical P) (ht : W4_Q1518_ContractsA2.TailOK P) :
    GatePhysical (bkp P) :=
  StairPhysicalV3.rest_physical _ (N1StackK.field_sound h ht)

private theorem bkp_counts (P : Program) :
    toffoliCount (bkp P) = toffoliCount P ∧
    measurementCount (bkp P) = measurementCount P ∧
    Challenge.gateSlots (bkp P) = Challenge.gateSlots P := by
  unfold bkp rowP kernelPlace StairSchedule.fieldRename StairSchedule.parityRename
  refine ⟨?_, ?_, ?_⟩
  · rw [(renameProgram_counts _ _).1, (renameProgram_counts _ _).1, (renameProgram_counts _ _).1, (renameProgram_counts _ _).1]
  · rw [(renameProgram_counts _ _).2, (renameProgram_counts _ _).2, (renameProgram_counts _ _).2, (renameProgram_counts _ _).2]
  · rw [Baselines.rename_gateSlots, Baselines.rename_gateSlots, Baselines.rename_gateSlots, Baselines.rename_gateSlots]

theorem div_physical_Codec450 : GatePhysical divide_Stack_Codec450 := by
  have hold := N1Skel.div_physical_S
  rw [divide_Stack_v1a_core_split, gatePhysical_append, gatePhysical_append] at hold
  rw [divide_Stack_Codec450_core_split, gatePhysical_append, gatePhysical_append]
  exact ⟨⟨hold.1.1, gatePhysical_bkp newDiv450Core_phys tailOK_newDiv450Core⟩, hold.2⟩

theorem mul_physical_Codec450 (k : Nat) : GatePhysical (multiply_Stack_Codec450_raw k) := by
  have hold := N1Skel.mul_physical_S k
  rw [multiply_Stack_core_split k, gatePhysical_append, gatePhysical_append] at hold
  rw [multiply_Stack_Codec450_core_split k, gatePhysical_append, gatePhysical_append]
  exact ⟨⟨hold.1.1, gatePhysical_bkp newMul450Core_phys tailOK_newMul450Core⟩, hold.2⟩

theorem div_mul_counts_Codec450 (k : Nat) :
    toffoliCount divide_Stack_Codec450 + toffoliCount (multiply_Stack_Codec450_raw k) ≤
      toffoliCount StairPacket.WindowParityCaller.divideNC +
        toffoliCount (StairPacket.WindowParityCaller.multiplyNC k) + 19344 ∧
    measurementCount divide_Stack_Codec450 + measurementCount (multiply_Stack_Codec450_raw k) ≤
      measurementCount StairPacket.WindowParityCaller.divideNC +
        measurementCount (StairPacket.WindowParityCaller.multiplyNC k) + 22778 ∧
    Challenge.gateSlots divide_Stack_Codec450 + Challenge.gateSlots (multiply_Stack_Codec450_raw k) ≤
      Challenge.gateSlots Stair44Outer.divide + Challenge.gateSlots (Stair44Outer.multiply k) + 15446611 := by
  have hS := N1CertStackT4.div_mul_counts_StackP k
  rw [divide_Stack_v1a_core_split, multiply_Stack_core_split k] at hS
  rw [divide_Stack_Codec450_core_split, multiply_Stack_Codec450_core_split k]
  simp only [toffoliCount_append, measurementCount_append, Challenge.gateSlots_append] at hS ⊢
  have hDold := bkp_counts oldDiv450Core
  have hDnew := bkp_counts newDiv450Core
  have hMold := bkp_counts oldMul450Core_S
  have hMnew := bkp_counts newMul450Core
  have hDc := div450_core_counts
  have hMc := mul450_core_counts
  exact ⟨by omega, by omega, by omega⟩

private theorem pieceOK_bkp_of_tailOK {P : Program} (h : W4_Q1518_ContractsA2.TailOK P) :
    PieceOK W4_Q1518_SquareB.holes68 UG (bkp P) :=
  ok_kernel (ok_field (ok_borrow (W4_Q1518_ContractsA2.tailOK_pieceOK h)))

private theorem caller_rowP_of_tailOK {P : Program} (h : W4_Q1518_ContractsA2.TailOK P) :
    wires (rowP P) ⊆ StairSemanticFinal.callerDomain :=
  N1Routed.sites_hfld (N1Routed.sites_hbor (fun q hq => (h q hq).2))

theorem div_pieceOK_Codec450 : PieceOK W4_Q1518_SquareB.holes68 UG divide_Stack_Codec450 := by
  have hold := N1RoutedStackP.div_pieceOK_S
  rw [divide_Stack_v1a_core_split] at hold
  rw [divide_Stack_Codec450_core_split]
  exact ((N1Piece.pieceOK_appL (N1Piece.pieceOK_appL hold)).append
    (pieceOK_bkp_of_tailOK tailOK_newDiv450Core)).append (N1Piece.pieceOK_appR hold)

theorem mul_pieceOK_Codec450 (k : Nat) : PieceOK W4_Q1518_SquareB.holes68 UG (multiply_Stack_Codec450_raw k) := by
  have hold := N1RoutedStackP.mul_pieceOK_S k
  rw [multiply_Stack_core_split k] at hold
  rw [multiply_Stack_Codec450_core_split k]
  exact ((N1Piece.pieceOK_appL (N1Piece.pieceOK_appL hold)).append
    (pieceOK_bkp_of_tailOK tailOK_newMul450Core)).append (N1Piece.pieceOK_appR hold)

theorem divSites_Codec450 : wires divRawCodec450 ⊆ StairSemanticFinal.callerDomain := by
  have hold : wires N1RoutedStackP.divRawS ⊆ StairSemanticFinal.callerDomain := N1RoutedStack.divSitesS
  rw [N1CertStackT4.divRawS_routed, divRawS_core_split] at hold
  rw [divRawCodec450_core_split]
  intro q hq
  simp only [wires_append, Finset.mem_union] at hq
  rcases hq with (h1 | h2) | h3
  · exact hold (by simp only [wires_append, Finset.mem_union]; exact Or.inl (Or.inl h1))
  · exact caller_rowP_of_tailOK tailOK_newDiv450Core h2
  · exact hold (by simp only [wires_append, Finset.mem_union]; exact Or.inr h3)

theorem mulSites_Codec450 (k : Nat) : wires (mulRawCodec450 k) ⊆ StairSemanticFinal.callerDomain := by
  have hold : wires (N1RoutedStackP.mulRawS k) ⊆ StairSemanticFinal.callerDomain := N1RoutedStack.mulSitesS k
  rw [N1CertStackT4.mulRawS_routed k, mulRawS_core_split k] at hold
  rw [mulRawCodec450_core_split k]
  intro q hq
  simp only [wires_append, Finset.mem_union] at hq
  rcases hq with (h1 | h2) | h3
  · exact hold (by simp only [wires_append, Finset.mem_union]; exact Or.inl (Or.inl h1))
  · exact caller_rowP_of_tailOK tailOK_newMul450Core h2
  · exact hold (by simp only [wires_append, Finset.mem_union]; exact Or.inr h3)

theorem division_shape_Codec450 :
    FrontierEntry1591Callers.entry divRawCodec450 layout = Stair44Splits.tick ++ divide_Stack_Codec450 := by
  change kernelPlace divRawCodec450 = _
  simp only [divRawCodec450, divHeadCodec450, N1Skel.divHeadOf, N1Skel.divTailS, divide_Stack_Codec450,
    kernelPlace, phasePlace, Six505.rename_append, List.append_assoc]
  change phasePlace Stair44Kernel.firstR ++ _ = Stair44Splits.tick ++ _
  rw [Stair44Splits.tick_eq]

theorem multiply_eq_body_exit_Codec450 (k : Nat) :
    multiply_Stack_Codec450_raw k = mulBodyCodec450 ++ exitX1518 k := by
  unfold multiply_Stack_Codec450_raw mulBodyCodec450
  simp only [List.append_assoc]

theorem mulSplit_Codec450 (k : Nat) :
    FrontierEntry1591Callers.exit (mulRawCodec450 k) layout =
      Stair44Splits.tick ++ (mulBodyCodec450 ++ Stair44PointMap.switchX (phasePlace (ParityXExitInverse23Kernel.x1N k))) := by
  change kernelPlace (mulRawCodec450 k) = _
  simp only [mulRawCodec450, mulBodyCodec450, kernelPlace, phasePlace, Six505.rename_append, List.append_assoc]
  change phasePlace Stair44Kernel.firstR ++ _ = Stair44Splits.tick ++ _
  rw [Stair44Splits.tick_eq]
  have hsw : Stair44PointMap.switchX (phasePlace (ParityXExitInverse23Kernel.x1N k)) =
      phasePlace (renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k)) :=
    (Stair44Splits.placeMove Stair44Kernel.rawX Stair44PointMap.duringX
      (fun q => (Stair44Placement.maps q).2.1) _).symm
  simp only [phasePlace, kernelPlace] at hsw
  rw [hsw]

theorem mulBody_avoids_omit24_Codec450 :
    ∀ q ∈ omit24Phys, q ∉ wires mulBodyCodec450 := by
  have hmul := mul_pieceOK_Codec450 0
  rw [multiply_eq_body_exit_Codec450] at hmul
  intro q hq hw
  have hno := hmul.2 q (by rw [wires_append, Finset.mem_union]; exact Or.inl hw)
  rw [N1Routed.omit24_fix_UG q hq] at hno
  exact hno (List.mem_append_right _ hq)

/-! ## 3. Stage 2.2 — Multiplication Semantics (`mulRunEq_Codec450`) -/

/-- `SkywalkAny 62 39` at tick `450` (`B = 62`, `m = 39`) for every valid `0 < x < ECDSAAdd.p`. -/
theorem skywalkAny450 (x : Nat) (hx0 : 0 < x) (hxp : x < ECDSAAdd.p) :
    W4_Q1518_ShadowSpec.SkywalkAny 62 39
      (StairBridgeDomain.realNatState x ECDSAAdd.p 450).u
      (StairBridgeDomain.realNatState x ECDSAAdd.p 450).v
      (StairBridgeDomain.realSign x ECDSAAdd.p 450) := by
  obtain ⟨hp0, hodd, hcap⟩ := StairField2V3Unpack.p_facts
  have hcop : x.Coprime ECDSAAdd.p := StairField2V3Unpack.coprime_of_lt x hx0 hxp
  have hcd := StairBridgeDomain.real_codecDomain x ECDSAAdd.p 450 hp0 hx0 hodd hcap hxp hcop (by decide)
  have hsum : (StairBridgeDomain.realNatState x ECDSAAdd.p 450).u +
      (StairBridgeDomain.realNatState x ECDSAAdd.p 450).v ≤ 2 ^ 61 := by
    have h := ECDSAAdd.Entrant.W.iter_sum_width x ECDSAAdd.p 450 hp0 hx0 hodd hcap hxp hcop (by decide)
    simpa only [StairBridgeDomain.realNatState, show 511 - 450 = 61 by decide] using h
  obtain ⟨_, hv0, hv_odd, _, hbl, hzv⟩ := hcd
  set u := (StairBridgeDomain.realNatState x ECDSAAdd.p 450).u
  set v := (StairBridgeDomain.realNatState x ECDSAAdd.p 450).v
  have hu_lt : u < 2 ^ 61 := by omega
  have hv_lt : v < 2 ^ 61 := by
    by_cases hu0 : u = 0
    · have := (hzv hu0).1; omega
    · omega
  have hsplit : u < 2 ^ 39 ∨ v < 2 ^ 39 := by
    by_contra hboth
    push_neg at hboth
    have hbu : 40 ≤ StairCodec.natBitLength u := by
      have hlt : 2 ^ 39 < 2 ^ StairCodec.natBitLength u :=
        lt_of_le_of_lt hboth.1 (StairField2V3Unpack.lt_pow_natBitLength u)
      have h1 : 39 < StairCodec.natBitLength u :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
      omega
    have hbv : 40 ≤ StairCodec.natBitLength v := by
      have hlt : 2 ^ 39 < 2 ^ StairCodec.natBitLength v :=
        lt_of_le_of_lt hboth.2 (StairField2V3Unpack.lt_pow_natBitLength v)
      have h1 : 39 < StairCodec.natBitLength v :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
      omega
    omega
  exact ⟨by decide, hv_odd, hu_lt, hv_lt, hsplit, hbl, hzv⟩

/-- Helper: `RestState450Full` transfers across any two basis states agreeing on all rest wires. -/
private theorem regValue_congr_w : ∀ (xs : List Wire) (b₁ b₂ : BasisState),
    (∀ q ∈ xs, b₁ q = b₂ q) → ECDSAAdd.regValue xs b₁ = ECDSAAdd.regValue xs b₂
  | [], _, _, _ => rfl
  | q :: qs, b₁, b₂, h => by
    have ih := regValue_congr_w qs b₁ b₂ (fun r hr => h r (List.mem_cons_of_mem _ hr))
    simp only [ECDSAAdd.regValue, List.foldr_cons] at ih ⊢
    rw [h q List.mem_cons_self, ih]

private theorem restState450Full_congr {u v : Nat} {σ : Bool} {b₁ b₂ : BasisState}
    (h : RestState450Full u v σ b₁)
    (heq : ∀ q ∈ rest450FullSites, b₁ q = b₂ q) :
    RestState450Full u v σ b₂ := by
  have hS : ∀ q ∈ W4_ShadowCodec.reg layout450Q1518.S 62, b₁ q = b₂ q := fun q hq =>
    heq q (by simp only [rest450FullSites, List.mem_append]; left; left; left; left; left; exact hq)
  have hA : ∀ q ∈ StairCodec.reg codecLayout450.A 6, b₁ q = b₂ q := fun q hq =>
    heq q (by simp only [rest450FullSites, List.mem_append]; left; left; left; left; right; exact hq)
  have hD : ∀ q ∈ W4_ShadowCodec.reg layout450Q1518.D 62, b₁ q = b₂ q := fun q hq =>
    heq q (by simp only [rest450FullSites, List.mem_append]; left; left; left; right; exact hq)
  have hC : ∀ q ∈ W4_ShadowCodec.reg layout450Q1518.C 41, b₁ q = b₂ q := fun q hq =>
    heq q (by simp only [rest450FullSites, List.mem_append]; left; left; right; exact hq)
  have hF : ∀ q ∈ ([flagF450, flagU450, flagN450, 528, bSite 62] : List Wire), b₁ q = b₂ q := fun q hq =>
    heq q (by simp only [rest450FullSites, List.mem_append]; left; right; exact hq)
  have hCl : ∀ q ∈ stockClean62Raw.map (rowSwap24B 62), b₁ q = b₂ q := fun q hq =>
    heq q (by simp only [rest450FullSites, List.mem_append]; right; exact hq)
  have hS60 : ∀ q ∈ StairCodec.reg codecLayout450.S 60, b₁ q = b₂ q := fun q hq => by
    simp only [StairCodec.reg, List.mem_map, List.mem_range] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    exact hS _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← regValue_congr_w _ b₁ b₂ hS60]; exact h.rest.hS
  · rw [← hS _ (List.mem_map.mpr ⟨60, List.mem_range.mpr (by decide), rfl⟩)]; exact h.rest.hSign
  · rw [← hS _ (List.mem_map.mpr ⟨61, List.mem_range.mpr (by decide), rfl⟩)]; exact h.rest.hS61
  · rw [← regValue_congr_w _ b₁ b₂ hA]; exact h.rest.hA
  · rw [← hF flagF450 (by simp)]; exact h.rest.hF3
  · rw [← hF flagU450 (by simp)]; exact h.rest.hF4
  · rw [← hF flagN450 (by simp)]; exact h.rest.hFN
  · intro q hq; rw [← hD q hq]; exact h.rest.hD0 q hq
  · intro q hq; rw [← hC q hq]; exact h.rest.hC0 q hq
  · rw [← hF 528 (by simp)]; exact h.hS528
  · rw [← hF (bSite 62) (by simp)]; exact h.hB62
  · intro q hq
    rw [rowSwapPerm24_eqB, ← hCl (rowSwap24B 62 q) (List.mem_map.mpr ⟨q, hq, rfl⟩), ← rowSwapPerm24_eqB]
    exact h.hClean q hq

private def refZero62B (q : Wire) : Bool :=
  let raw := StairField2V3RecScratch.sigK q
  !StairField2V3RecScratch.epMaskK.testBit q &&
    @decide (16 ≤ raw ∧ Placement5.zeroRegion (raw - 16)) (by unfold Placement5.zeroRegion; infer_instance)

private def endpointCheck62M (fp rl ra : Nat) (q : Wire) : Bool :=
  (fp.testBit q && !rl.testBit q && !ra.testBit q) || (!fp.testBit q && refZero62B q)

private def extraPortsList : List Wire :=
  (List.range 16).map (W4_Bank450Hooks.port 86) ++ (List.range 16).map (W4_Bank450Hooks.port 88)

private theorem mul450_wire_checks_fast :
    (StairLoan.maskOf checkWiresMul &&&
      StairLoan.maskOf (W4_Bank450Join.archivesLit ++ extraPortsList)) = 0 ∧
    checkWiresMul.all OddStockLockstep.notRY = true ∧
    (let fp := StairLoan.maskOf (StairPhysicalLayout.futurePayload 62)
     let sc := StairLoan.maskOf (StairField2V3Seg.scratchT 87 62)
     (StairPhysicalLayout.rowSites 62).all (fun q => fp.testBit q || sc.testBit q)) = true ∧
    (let rs := StairLoan.maskOf (StairPhysicalLayout.rowSites 62 ++ StairPhysicalLayout.futurePayload 62)
     let sw := StairLoan.maskOf N1Row450.swapIn24
     rest450FullSites.all (fun q =>
       let r := rowSwap24B 62 q
       rs.testBit r && (rowSwap24B 62 r == q) &&
         ((r == q) || (sw.testBit q && sw.testBit r)))) = true ∧
    (let fp := StairLoan.maskOf (StairPhysicalLayout.futurePayload 62)
     let rl := StairLoan.maskOf (StairField2V3Seg.restLetters 62)
     let ra := StairLoan.maskOf (StairCodec.reg (physicalLayout 62).A (StairCodec.bitWidth 62))
     let sc := StairLoan.maskOf (StairField2V3Seg.scratchT 87 62)
     extraCleanWiresMul.all (fun q => endpointCheck62M fp rl ra q || sc.testBit q)) = true := by
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

private theorem mul450_wire_checks :
    (StairLoan.maskOf checkWiresMul &&&
      StairLoan.maskOf (W4_Bank450Join.archivesLit ++ extraPortsList)) = 0 ∧
    checkWiresMul.all OddStockLockstep.notRY = true ∧
    (let mChk := StairLoan.maskOf enc85AvoidList
     StairWireCheck.allSites (fun q => !mChk.testBit q) W4_Hosted450Facts.encode85) = true ∧
    (let fp := StairLoan.maskOf (StairPhysicalLayout.futurePayload 62)
     let sc := StairLoan.maskOf (StairField2V3Seg.scratchT 87 62)
     (StairPhysicalLayout.rowSites 62).all (fun q => fp.testBit q || sc.testBit q)) = true ∧
    (let rs := StairLoan.maskOf (StairPhysicalLayout.rowSites 62 ++ StairPhysicalLayout.futurePayload 62)
     let sw := StairLoan.maskOf N1Row450.swapIn24
     rest450FullSites.all (fun q =>
       let r := rowSwap24B 62 q
       rs.testBit r && (rowSwap24B 62 r == q) &&
         ((r == q) || (sw.testBit q && sw.testBit r)))) = true ∧
    (let fp := StairLoan.maskOf (StairPhysicalLayout.futurePayload 62)
     let rl := StairLoan.maskOf (StairField2V3Seg.restLetters 62)
     let ra := StairLoan.maskOf (StairCodec.reg (physicalLayout 62).A (StairCodec.bitWidth 62))
     let sc := StairLoan.maskOf (StairField2V3Seg.scratchT 87 62)
     extraCleanWiresMul.all (fun q => endpointCheck62M fp rl ra q || sc.testBit q)) = true :=
  ⟨mul450_wire_checks_fast.1, mul450_wire_checks_fast.2.1, encode85_avoid_check,
    mul450_wire_checks_fast.2.2.1, mul450_wire_checks_fast.2.2.2.1, mul450_wire_checks_fast.2.2.2.2⟩

private theorem port88_eq_rowSwap87 (i : Fin 16) :
    rowSwap24B 87 (TailB2.ArchiveSeg88.codePorts ⟨i.val, by omega⟩) = W4_Bank450Hooks.port 88 i.val := by
  fin_cases i <;> (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

private theorem mask_avoid_sound {xs : List Wire} {P : Program}
    (h : (let m := StairLoan.maskOf xs; StairWireCheck.allSites (fun q => !m.testBit q) P) = true)
    {q : Wire} (hq : q ∈ xs) : q ∉ wires P := fun hw => by
  have h1 : (!(StairLoan.maskOf xs).testBit q) = true := StairWireCheck.allSites_sound _ _ h q hw
  have h2 : (StairLoan.maskOf xs).testBit q = true := (StairLoan.testBit_maskOf xs q).trans (decide_eq_true hq)
  rw [h2] at h1
  exact Bool.noConfusion h1

private theorem port88_not_encode85 (i : Fin 16) :
    W4_Bank450Hooks.port 88 i.val ∉ wires W4_Hosted450Facts.encode85 :=
  mask_avoid_sound mul450_wire_checks.2.2.1
    (List.mem_append_right checkWiresMul
      (List.mem_append_left (b62SitesDiv ++ mv12SitesDiv)
        (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)))

private theorem code_true_eq_startCols :
    ArchivePortAction.code true = ArchivePortAction.startCols false true := by
  unfold ArchivePortAction.startCols; rfl

private theorem not_mem_of_mask_and_zero {xs ys : List Wire}
    (h : (StairLoan.maskOf xs &&& StairLoan.maskOf ys) = 0) {q : Wire} (hq : q ∈ xs) : q ∉ ys := by
  intro hy
  have h1 : (StairLoan.maskOf xs).testBit q = true := (StairLoan.testBit_maskOf xs q).trans (decide_eq_true hq)
  have h2 : (StairLoan.maskOf ys).testBit q = true := (StairLoan.testBit_maskOf ys q).trans (decide_eq_true hy)
  have h0 := congrArg (fun n => n.testBit q) h
  simp only [Nat.testBit_and, h1, h2, Bool.and_true, Nat.zero_testBit, Bool.true_eq_false] at h0

private theorem zero_of_endpointCheck62M {x : Nat} {b : State}
    (stock : W3_ContractsB3.Bridge425Record x 62 b) {q : Wire}
    (hc : endpointCheck62M (StairLoan.maskOf (StairPhysicalLayout.futurePayload 62))
      (StairLoan.maskOf (StairField2V3Seg.restLetters 62))
      (StairLoan.maskOf (StairCodec.reg (physicalLayout 62).A (StairCodec.bitWidth 62))) q = true) :
    (StairField2V3Seg.pullIn b).basis q = false := by
  obtain ⟨record, frame, agree, _, _, compared⟩ := stock
  simp only [endpointCheck62M, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hc
  rcases hc with ⟨⟨inP, noL⟩, noA⟩ | ⟨noP, hzero⟩
  · have hp : q ∈ StairPhysicalLayout.futurePayload 62 :=
      of_decide_eq_true ((StairLoan.testBit_maskOf _ q).symm.trans inP)
    change b.basis (StairOuterPlacement.fieldPlace q) = false
    rw [(compared q hp).2, StairField2V3Seg.cmpBits,
      StairField2V3Codec.registerBasis_not_mem _ _ q (StairLoan.not_mem_of_maskOf noL),
      StairField2V3Codec.registerBasis_not_mem _ _ q (StairLoan.not_mem_of_maskOf noA), Bool.false_or]
  · have outP : q ∉ StairPhysicalLayout.futurePayload 62 := StairLoan.not_mem_of_maskOf noP
    simp only [refZero62B, StairField2V3RecScratch.sigK_eq, ← StairField2V3RecScratch.epMaskK_eq,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hzero
    obtain ⟨noEP, ge, zero⟩ := hzero
    obtain ⟨origin, X, Y, ref, ctx, _, _, cutFrame, refAgree⟩ := frame
    have zeros := Rolling1588.cutFrame_zero_region 85 origin ctx X Y (pullState (OB5.sig 511) ref) cutFrame
    have same : (StairField2V3Seg.pullIn b).basis q = (StairField2V3Seg.pullIn record).basis q := by
      change b.basis (StairOuterPlacement.fieldPlace q) = record.basis (StairOuterPlacement.fieldPlace q)
      apply agree.2
      simp only [StairField2V3Delta.Δv, List.mem_toFinset, List.mem_map]
      rintro ⟨w, hw, eq⟩
      exact outP (StairOuterPlacement.fieldPlace_injective eq ▸ hw)
    have site : OB5.sig 511 (base (OB5.sig 511 q - 16)) = q := by
      rw [show base (OB5.sig 511 q - 16) = OB5.sig 511 q by dsimp only [Wire, base] at *; omega,
          OB5.sig_invol 511 (by decide)]
    rw [same, refAgree q (StairField2V3RecScratch.off_of_not_EP q (StairLoan.not_mem_of_maskOf noEP))]
    simpa only [pullState, site] using zeros (OB5.sig 511 q - 16) zero

private theorem restState450Full_of_stock62 {x : Nat} (hx0 : 0 < x) (hxp : x < ECDSAAdd.p)
    {b st : State}
    (stock : W3_ContractsB3.Bridge425Record x 62 b)
    (hs1 : ∀ r ∈ StairPhysicalLayout.futurePayload 62, (StairField2V3Seg.pullIn b).basis r = StairField2V3Seg.cmpBits 62 x r)
    (hs3 : ∀ r ∈ StairField2V3Seg.scratchT 87 62, (StairField2V3Seg.pullIn b).basis r = false)
    (heq : ∀ q ∈ rest450FullSites, st.basis q = (StairField2V3Seg.pullIn b).basis q) :
    RestState450Full
      (StairBridgeDomain.realNatState x ECDSAAdd.p 450).u
      (StairBridgeDomain.realNatState x ECDSAAdd.p 450).v
      (StairBridgeDomain.realSign x ECDSAAdd.p 450)
      st.basis := by
  let rsMask := StairLoan.maskOf (StairPhysicalLayout.rowSites 62 ++ StairPhysicalLayout.futurePayload 62)
  let u : State := ⟨false, fun r => if rsMask.testBit r then (StairField2V3Seg.pullIn b).basis r else false⟩
  have hpay : ∀ r ∈ StairPhysicalLayout.futurePayload 62, u.basis r = StairField2V3Seg.cmpBits 62 x r := by
    intro r hr
    have hbit : rsMask.testBit r = true :=
      (StairLoan.testBit_maskOf _ r).trans (decide_eq_true (List.mem_append_right _ hr))
    simp only [u, hbit, if_true]
    exact hs1 r hr
  have hscr : ∀ r ∈ StairPhysicalLayout.rowSites 62 ++ StairField2V3Seg.allBC,
      r ∉ StairPhysicalLayout.futurePayload 62 → u.basis r = false := by
    intro r hr hnf
    by_cases hrow : r ∈ StairPhysicalLayout.rowSites 62
    · have hbit : rsMask.testBit r = true :=
        (StairLoan.testBit_maskOf _ r).trans (decide_eq_true (List.mem_append_left _ hrow))
      simp only [u, hbit, if_true]
      have hall := List.all_eq_true.mp mul450_wire_checks.2.2.2.1 r hrow
      simp only [Bool.or_eq_true] at hall
      rcases hall with hfp | hsc
      · exact absurd (of_decide_eq_true ((StairLoan.testBit_maskOf _ r).symm.trans hfp)) hnf
      · exact hs3 r (of_decide_eq_true ((StairLoan.testBit_maskOf _ r).symm.trans hsc))
    · have hbit : rsMask.testBit r = false :=
        (StairLoan.testBit_maskOf _ r).trans (decide_eq_false (by simp [hrow, hnf]))
      simp only [u, hbit, Bool.false_eq_true, if_false]
  have hR := restState450Full_of_cmpBits_pull x hx0 hxp u hpay hscr
  have hsw := N1Row450.endpointClean24 (Or.inr rfl) stock
  refine restState450Full_congr hR (fun q hq => ?_)
  have hall := List.all_eq_true.mp mul450_wire_checks.2.2.2.2.1 q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hall
  obtain ⟨⟨hrs, hinv⟩, hcase⟩ := hall
  have hsymm : (rowSwapPerm24 62).symm q = rowSwap24B 62 q :=
    (rowSwapPerm24 62).symm_apply_eq.mpr (by rw [rowSwapPerm24_eqB]; exact hinv.symm)
  change u.basis ((rowSwapPerm24 62).symm q) = st.basis q
  rw [hsymm, heq q hq]
  have hrs' : rsMask.testBit (rowSwap24B 62 q) = true := hrs
  simp only [u, hrs', if_true]
  rcases hcase with hfix | ⟨hqS, hrS⟩
  · rw [hfix]
  · rw [hsw _ (of_decide_eq_true ((StairLoan.testBit_maskOf _ _).symm.trans hrS)),
        hsw _ (of_decide_eq_true ((StairLoan.testBit_maskOf _ _).symm.trans hqS))]

def S6_Codec450 : Program :=
  rowP archiveSeg450Ext24Mul_Codec450_noRS

def mulRawNoRS_Codec450 (k : Nat) : Program :=
  N1KM.frame N1KM.S0 N1KM.S1 N1KM.S2 N1KM.S3 N1KM.S4 N1KM.S5 S6_Codec450 N1KM.S7 N1KM.S8 N1KM.S9 k

private theorem oldMul450Core_cut24_split :
    oldMul450Core_cut24 =
      W4_N1_Total.archiveSeg450MulPrefix ++
        renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' portalC450_cut24) := by
  unfold oldMul450Core_cut24 W4_N1_Total.archiveSeg450MulPrefix d26M450
  simp only [renameProgram_app, List.append_assoc]

attribute [local irreducible]
  group75SignExt24 cutRowHighDiv_PC cutRowHighMul_PC forwardLastExt24_PC reverseLastExt24_PC
  entryLowSuffix_Stack exitLowPrefix_Stack firstPacketQ1518 Rolling1588.reverse
  Rolling1588TickGap.forward WindowFieldParity.setup setupOpen100 StairSchedule.hostedX
  WindowParityCaller.signWin FourScratchWindow.clearProgram FourScratchWindow.unprefix
  row380PacketsDiv row380PacketsMul archivePacketsExt24F archivePacketsExt24R
  unpack380BodyG0_S unpack410BodyG0_S unpack425BodyG0 pack380BodyG0 pack410BodyG0 pack425BodyG0
  moveF3_380_in moveF3_380_out move132To102Full move102To132Full move102To87Full move87To102Full
  move12_87_62 move12_62_87 firstPack380Tail firstUnpack380Head_S
  Stair44Kernel.firstR Stair44Outer.forwardEnd Stair44Outer.reverseEnd
  walkFalse450Ext24F_h31 endPacket760OddLoanExt24 hostedGroupExt24 reverseLastExt24
  W4_Q1518_Assembly.cutRowHighMul W4_Q1518_Assembly.cutRow410Mul W4_Q1518_Assembly.cutRow380Mul
  cutRow410Mul_Opt cutRow380Mul_Opt
  newMul450Core oldMul450Core_cut24 newDiv450Core oldDiv450Core
  archiveSeg450Ext24Mul_Opt_h31 W4_N1_Total.archiveSeg450MulPrefix
  StairField13V3.cut N1Mul.throughXps10N1 N1Mul.reverseThrough90N1
  N1Row450.reverseThroughBanks24 hostedPacket85Ext24 W4_Hosted450Facts.encode85
  W3_Walk395.signBracketPay W4_Q1518_Walk380.signBracketPay
  N1KM.rowPull N1KM.pull450 N1KM.head450V rowSwapPerm24
  N1KDd.walkFalse450Ext24F_noRS walkTrue380R_Opt N1KDd.cutRow410Mul_noRS N1KDd.cutRow380Mul_noRS
  portalC450_cut24 N1KM.ry1 N1KM.mid450 Shadow15End.EnterJ15E.enterInvP15E
  Shadow20.MergeCut_h31.unleaveXE5_h31 TailB2.phiSeg87'

private theorem vp6_split_local :
    N1KM.VP6 = (N1Mul.throughXps10N1 ++ StairField2V3Entry.liftF N1Mul.reverseThrough90N1) ++
      StairField2V3Entry.liftF archivePacketsExt24R := by
  have h1 : N1KM.VP5 ++ N1KM.V5 = N1Mul.throughXps10N1 ++ StairField2V3Entry.liftF N1Mul.reverseThrough90N1 := by
    simp only [N1KM.VP5, N1KM.VP4, N1KM.VP3, N1KM.VP2, N1KM.VP1, N1KM.cA0, N1KM.cA1,
      N1KM.V0, N1KM.V1, N1KM.V2, N1KM.V3, N1KM.V4, N1KM.V5, N1KM.win1, N1KM.rowP,
      N1Mul.throughXps10N1, N1Mul.opening24, N1Mul.rest10N1, N1Mul.endpoint24, N1Mul.rows101100_24,
      W3_ContractsB3.multiplicationParityAndClear, W3_ContractsB3.multiplicationBracket,
      N1Mul.reverseThrough90N1, N1Mul.upperReverse24, N1Late24.upperReverse24,
      StairField2V3Entry.liftF, fieldRename_app, renameProgram_app, List.append_assoc]
  rw [N1KM.VP6, h1, N1KM.cA6]; rfl

private theorem archPackets_split_local :
    archivePacketsExt24R =
      N1Row450.reverseThroughBanks24 ++
        (hostedPacket85Ext24 false ++ W4_Q1518_Walk380.signBracketPay pay85OpenExt24) := by
  unfold archivePacketsExt24R N1Row450.reverseThroughBanks24 N1Row450.bankPrograms24R
  simp only [List.append_assoc]

private theorem archiveSeg450Mul_Codec450_sim
    (hUnl : N1KDd.Sim (renameProgram TailB2.phiSeg87' unleaveXE5_S)
      (renameProgram TailB2.phiSeg87' (ccxToCxAt 168 false (ccxToCxAt 82 true Shadow20.MergeCut_h31.unleaveXE5_h31))))
    (hE45R : N1KDd.Sim (renameProgram TailB2.phiSeg87' edge45P_newR_S.flatten)
      (renameProgram TailB2.phiSeg87' Shadow20.MergeCut_h31.edge45P_h31.newR.flatten)) :
    N1KDd.Sim archiveSeg450Ext24Mul_Codec450 archiveSeg450Ext24Mul_Codec450_noRS := by
  unfold archiveSeg450Ext24Mul_Codec450 archiveSeg450Ext24Mul_Codec450_noRS
    postCore450Mul_S postCore450Mul_noRS
  refine ((N1KDd.Sim.refl _).app ?_).app (N1KDd.Sim.refl _)
  apply N1KDd.Sim.rename_inj _ (Equiv.injective _)
  simp only [Six505.rename_append]
  refine (((N1KDd.Sim.refl _).app hUnl).app ?_).app (N1KDd.Sim.refl _)
  simp only [List.flatten_append, Six505.rename_append]
  exact ((N1KDd.Sim.refl _).app hE45R).app (N1KDd.Sim.refl _)

private theorem mulRawCodec450_sim_noRS
    (hUnl : N1KDd.Sim (renameProgram TailB2.phiSeg87' unleaveXE5_S)
      (renameProgram TailB2.phiSeg87' (ccxToCxAt 168 false (ccxToCxAt 82 true Shadow20.MergeCut_h31.unleaveXE5_h31))))
    (hE45R : N1KDd.Sim (renameProgram TailB2.phiSeg87' edge45P_newR_S.flatten)
      (renameProgram TailB2.phiSeg87' Shadow20.MergeCut_h31.edge45P_h31.newR.flatten))
    (k : Nat) :
    N1KDd.Sim (mulRawCodec450 k) (mulRawNoRS_Codec450 k) := by
  have hen : N1KDd.exitNew450F_noRS = N1KM.exitNew450F_noRS := by
    unfold N1KDd.exitNew450F_noRS N1KM.exitNew450F_noRS; rfl
  have hfs : N1KDd.forwardSuffix450P_noRS = N1KM.forwardSuffix450P_noRS := by
    unfold N1KDd.forwardSuffix450P_noRS N1KM.forwardSuffix450P_noRS; rw [hen]
  have hmix : N1KDd.mixedFalse450Ext24F_noRS = N1KM.mixedFalse450Ext24F_noRS := by
    unfold N1KDd.mixedFalse450Ext24F_noRS N1KM.mixedFalse450Ext24F_noRS; rw [hfs]
  have hS0 : N1KM.S0 = renameProgram phaseHost (N1KDd.walkFalse450Ext24F_noRS 54) := by
    unfold N1KM.S0 N1KM.walkFalse450Ext24F_noRS N1KDd.walkFalse450Ext24F_noRS; rw [hmix]
  have hS7 : N1KM.S7 = rowP N1KDd.cutRow410Mul_noRS := by
    have hc : N1KDd.core410To425R_noRS = N1KM.core410To425R_noRS := by
      unfold N1KDd.core410To425R_noRS N1KM.core410To425R_noRS; rfl
    unfold N1KM.S7 N1KM.rowP rowP N1KM.cutRow410Mul_noRS N1KDd.cutRow410Mul_noRS; rw [hc]
  have hS8 : N1KM.S8 = rowP N1KDd.cutRow380Mul_noRS := by
    have hc : N1KDd.core380To410R_noRS = N1KM.core380To410R_noRS := by
      unfold N1KDd.core380To410R_noRS N1KM.core380To410R_noRS; rfl
    unfold N1KM.S8 N1KM.rowP rowP N1KM.cutRow380Mul_noRS N1KDd.cutRow380Mul_noRS; rw [hc]
  have hframe : mulRawNoRS_Codec450 k =
      renameProgram phaseHost (Stair44Kernel.firstR ++ N1KDd.walkFalse450Ext24F_noRS 54 ++ Stair44Outer.forwardEnd) ++
      (WindowFieldParity.setup ++ StairSchedule.hostedX ++
        StairSchedule.fieldRename exitLowPrefix_Stack ++
        setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
        StairSchedule.fieldRename
          (renameProgram Prefix1590.borrow
            (reverseLastExt24_PC ++
              cutRowHighMul_PC 22 12 490 500 98 2 ++
              cutRowHighMul_PC 32 22 480 490 96 2 ++
              cutRowHighMul_PC 47 32 465 480 93 3 ++
              cutRowHighMul_PC 62 47 450 465 90 3 ++
              (archivePacketsExt24R ++ archiveSeg450Ext24Mul_Codec450_noRS) ++
              N1KDd.cutRow410Mul_noRS ++
              N1KDd.cutRow380Mul_noRS ++
              group75SignExt24 false) ++
            FourScratchWindow.unprefix ++ firstPacketQ1518 false)) ++
      renameProgram phaseHost (firstUnpack380Head_S ++ walkTrue380R_Opt ++
        renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k)) := by
    unfold mulRawNoRS_Codec450 N1KM.frame
    rw [hS0, hS7, hS8]
    unfold N1KM.S1 N1KM.S2 N1KM.S3 N1KM.S4 N1KM.S5 S6_Codec450 N1KM.S9
      N1KM.cA0 N1KM.cA1 N1KM.cA6 N1KM.cA9 N1KM.cA10 N1KM.win1 N1KM.rowP rowP
    simp only [exitLowPrefix_Stack, renameProgram_app, fieldRename_app, List.append_assoc]
  rw [hframe]
  unfold mulRawCodec450 exitFieldHosted_Codec450 exitHeadSuffix_Codec450 archiveRow450Ext24Mul_Codec450
  refine (N1KDd.Sim.app (N1KDd.Sim.rename_inj _ (Equiv.injective _)
      (((N1KDd.Sim.refl _).app (N1KDd.walkFalse450Ext24F_S_sim 54)).app (N1KDd.Sim.refl _)))
    ?_).app (N1KDd.Sim.rename_inj _ (Equiv.injective _)
      (((N1KDd.Sim.refl _).app N1KDd.walkTrue380R_S_sim).app (N1KDd.Sim.refl _)))
  refine (N1KDd.Sim.refl _).app (N1KDd.Sim.fieldRename
    ((((N1KDd.Sim.rename_inj _ (Equiv.injective _) ?_).app (N1KDd.Sim.refl _)).app (N1KDd.Sim.refl _))))
  refine (((((N1KDd.Sim.refl _).app ((N1KDd.Sim.refl _).app (archiveSeg450Mul_Codec450_sim hUnl hE45R))).app ?_).app ?_).app
    (N1KDd.Sim.refl _))
  · unfold cutRow410Mul_PC N1KDd.cutRow410Mul_noRS
    exact ((N1KDd.Sim.refl _).app N1KDd.core410To425R_S_sim).app (N1KDd.Sim.refl _)
  · unfold cutRow380Mul_S N1KDd.cutRow380Mul_noRS
    exact (((N1KDd.Sim.refl _).app N1KDd.core380To410R_S_sim).app (N1KDd.Sim.refl _)).app (N1KDd.Sim.refl _)

private theorem postCore450Mul_noRS_eq :
    portalC450_cut24 ++ postCore450Mul_noRS =
      portalC450_cut24 ++ N1KM.ry1 ++
        ccxToCxAt 168 false (ccxToCxAt 82 true Shadow20.MergeCut_h31.unleaveXE5_h31) ++
        N1KM.mid450 ++
        dropCtlW 440 (Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e4) := by
  unfold postCore450Mul_noRS N1KM.ry1 N1KM.mid450
  simp only [List.append_assoc]
  rfl

private theorem seg450_codec450_post_core (x : State) (m : List Bool)
    (h440 : ∀ m, (run N1KM.head450V m (N1KM.pull450 x)).basis 440 = false) :
    run (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87'
        (portalC450_cut24 ++ postCore450Mul_noRS))) m x =
      run (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87'
        (N1KM.head450V ++ Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e4))) m x := by
  rw [postCore450Mul_noRS_eq]
  have hEq : N1KM.EqFrom (N1KM.pull450 x)
      (portalC450_cut24 ++ N1KM.ry1 ++
        ccxToCxAt 168 false (ccxToCxAt 82 true Shadow20.MergeCut_h31.unleaveXE5_h31) ++
        N1KM.mid450 ++
        dropCtlW 440 (Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e4))
      (N1KM.head450V ++ Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e4) := by
    have e : N1KM.head450V = portalC450_cut24 ++ N1KM.ry1 ++ Shadow20.MergeCut_h31.unleaveXE5_h31 ++ N1KM.mid450 := by
      unfold N1KM.head450V; rfl
    rw [e] at h440 ⊢
    exact N1KM.EqFrom.app
      (N1KM.EqFrom.app_same
        (N1KM.EqFrom.app (N1KM.EqFrom.refl _ _) N1KM.c450_b (N1KM.c450_c (N1KM.pull450 x))) _)
      (N1KM.dropCtlW_mc _ _) (fun m1 m => N1KM.c450_d _ m (h440 m1))
  have hsub : wires (portalC450_cut24 ++ N1KM.ry1 ++
        ccxToCxAt 168 false (ccxToCxAt 82 true Shadow20.MergeCut_h31.unleaveXE5_h31) ++
        N1KM.mid450 ++
        dropCtlW 440 (Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e4)) ⊆
      wires (N1KM.head450V ++ Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e4) := by
    unfold N1KM.head450V
    exact N1KM.wires_app_mono (N1KM.wires_app_mono (N1KM.wires_app_mono (N1KM.wires_app_mono
      (Finset.Subset.refl _) (Finset.Subset.refl _))
      ((N1KM.wires_ccxToCxAt_sub _ _ _).trans (N1KM.wires_ccxToCxAt_sub _ _ _)))
      (Finset.Subset.refl _)) (N1KM.wires_dropCtlW_sub _ _)
  have hinj : ∀ a ∈ TailB2.coreDomList'.toFinset, ∀ b ∈ TailB2.coreDomList'.toFinset,
      TailB2.phiSeg87' a = TailB2.phiSeg87' b → a = b :=
    fun a ha b hb e => TailB2.phiSeg87'_inj a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) e
  have hEqm := hEq.2 m
  unfold N1KM.pull450 at hEqm
  exact N1KM.run_ren_eq _ (Equiv.injective _)
    (TailB3.run_rename_congr_pool_at TailB2.phiSeg87' _ hinj _ _ (hsub.trans N1KM.core450V_scope)
      N1KM.core450V_scope m _ hEqm)

private theorem rowP_eq_liftF_local (P : Program) :
    rowP P = StairField2V3Entry.liftF P := rfl

private theorem n1km_rowP_eq_liftF_local (P : Program) :
    N1KM.rowP P = StairField2V3Entry.liftF P := rfl

private theorem rowPull_eq_pullIn_local (t : State) :
    N1KM.rowPull t = StairField2V3Seg.pullIn t := by
  unfold N1KM.rowPull; exact State.extensionality _ _ rfl (funext fun _ => rfl)

attribute [local irreducible] renameProgram postCore450Mul_noRS archiveSeg450Ext24Mul_Codec450_noRS in
private theorem seg450_codec450_field_eq (u v : Nat) (σ : Bool)
    (h : W4_Q1518_ShadowSpec.SkywalkAny 62 39 u v σ)
    (row : Nat) (hrow : row < 63145) (st : State) (m6 : List Bool)
    (hrest : RestState450Full u v σ st.basis)
    (hcleanExtra : ∀ q ∈ stash87 ++ move12Dst87, st.basis q = false)
    (hbank88 : ∀ i : Fin 16,
      st.basis (rowSwap24B 87 (TailB2.ArchiveSeg88.codePorts ⟨i.val, by omega⟩)) =
        (CodecBitSliceVerify.get (ArchivePortAction.startCols false true) i.val).testBit row)
    (hrest88 : ∀ i : Fin 157, 16 ≤ i.val →
      rowSwap24B 87 (TailB2.ArchiveSeg88.codePorts i) ∉ W4_ShadowCodec.reg layout450Q1518.A 6 →
      st.basis (rowSwap24B 87 (TailB2.ArchiveSeg88.codePorts i)) = false)
    (h440 : ∀ mA m1, (run N1KM.head450V m1 (N1KM.pull450 (run W4_N1_Total.archiveSeg450MulPrefix mA st))).basis 440 = false) :
    ∃ m6', run archiveSeg450Ext24Mul_Codec450_noRS m6 st =
      run archiveSeg450Ext24Mul_Opt_h31 m6' st := by
  unfold archiveSeg450Ext24Mul_Codec450_noRS
  rw [run_append (newMul450Core ++ renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' postCore450Mul_noRS)),
      run_append newMul450Core]
  set m1 := (m6.take (measurementCount (newMul450Core ++ renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' postCore450Mul_noRS)))).take (measurementCount newMul450Core)
  set m2 := (m6.take (measurementCount (newMul450Core ++ renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' postCore450Mul_noRS)))).drop (measurementCount newMul450Core)
  set m3 := m6.drop (measurementCount (newMul450Core ++ renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' postCore450Mul_noRS)))
  obtain ⟨m1', hm1'⟩ := mul450_core_eq u v σ h row hrow st m1 hrest hcleanExtra hbank88 hrest88
  rw [hm1', oldMul450Core_cut24_split, run_append W4_N1_Total.archiveSeg450MulPrefix]
  set mA := m1'.take (measurementCount W4_N1_Total.archiveSeg450MulPrefix)
  set mP := m1'.drop (measurementCount W4_N1_Total.archiveSeg450MulPrefix)
  obtain ⟨xMid, hxMid⟩ : ∃ z, run W4_N1_Total.archiveSeg450MulPrefix mA st = z := ⟨_, rfl⟩
  rw [hxMid]
  have hComb : run (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' postCore450Mul_noRS)) m2
        (run (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' portalC450_cut24)) mP xMid) =
      run (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' (portalC450_cut24 ++ postCore450Mul_noRS)))
        (WindowFieldJourney.joinTapes (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' portalC450_cut24)) mP m2)
        xMid := by
    rw [renameProgram_app, renameProgram_app, WindowFieldJourney.joined]
  rw [hComb, seg450_codec450_post_core xMid _ (by rw [← hxMid]; exact h440 mA)]
  refine ⟨WindowFieldJourney.joinTapes
    (W4_N1_Total.archiveSeg450MulPrefix ++
      renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87'
        (N1KM.head450V ++ Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e4)))
    (WindowFieldJourney.joinTapes W4_N1_Total.archiveSeg450MulPrefix mA
      (WindowFieldJourney.joinTapes (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' portalC450_cut24)) mP m2))
    m3, ?_⟩
  rw [N1KM.seg450_split.2, WindowFieldJourney.joined, WindowFieldJourney.joined, hxMid]

private theorem simAt_of_field_eq (t : State)
    (h : ∀ m6, ∃ m6', run archiveSeg450Ext24Mul_Codec450_noRS m6 (N1KM.rowPull t) =
      run archiveSeg450Ext24Mul_Opt_h31 m6' (N1KM.rowPull t)) :
    N1KM.SimAt t S6_Codec450 N1KM.V6 := by
  intro m6
  obtain ⟨m6', hm6'⟩ := h m6
  obtain ⟨m6'', hlen, hrun⟩ := N1KM.exists_tape_len N1KM.V6 m6' t
  refine ⟨m6'', hlen, ?_⟩
  rw [← hrun]
  have hS6 : S6_Codec450 = StairField2V3Entry.liftF archiveSeg450Ext24Mul_Codec450_noRS := by
    rw [S6_Codec450.eq_def, rowP_eq_liftF_local]
  have hV6 : N1KM.V6 = StairField2V3Entry.liftF archiveSeg450Ext24Mul_Opt_h31 := by
    rw [N1KM.V6.eq_def, n1km_rowP_eq_liftF_local]
  rw [hS6, hV6, StairField2V3Seg.liftF_run, StairField2V3Seg.liftF_run]
  exact congrArg StairField2V3Seg.pullOut (by rw [← rowPull_eq_pullIn_local]; exact hm6')

attribute [local irreducible] renameProgram N1KM.VP6 postCore450Mul_noRS archiveSeg450Ext24Mul_Codec450_noRS
  S6_Codec450 N1KM.V6 StairField2V3Entry.liftF N1KM.rowP rowP in
private theorem win6_Codec450 (k : Nat) : N1KM.WinOK k N1KM.VP6 S6_Codec450 N1KM.V6 := by
  intro o ho m
  have hsup6 : N1KM.Pre6 (N1KM.rowPull (run N1KM.VP6 m o)) := N1KM.sup6 k o ho m
  obtain ⟨s, F, ag, hv⟩ := ho
  obtain ⟨mPre, hmPre⟩ : ∃ t, m.take (measurementCount (N1Mul.throughXps10N1 ++ StairField2V3Entry.liftF N1Mul.reverseThrough90N1)) = t := ⟨_, rfl⟩
  obtain ⟨mPack, hmPack⟩ : ∃ t, m.drop (measurementCount (N1Mul.throughXps10N1 ++ StairField2V3Entry.liftF N1Mul.reverseThrough90N1)) = t := ⟨_, rfl⟩
  obtain ⟨t10, ht10⟩ : ∃ t, mPre.take (measurementCount N1Mul.throughXps10N1) = t := ⟨_, rfl⟩
  obtain ⟨mR, hmR⟩ : ∃ t, mPre.drop (measurementCount N1Mul.throughXps10N1) = t := ⟨_, rfl⟩
  obtain ⟨a10, ha10⟩ : ∃ z, run N1Mul.throughXps10N1 t10 o = z := ⟨_, rfl⟩
  obtain ⟨u10, n10, fit10, frames10, rel10, saved10, parity10⟩ := N1Mul.mulN1_at10 k F ag hv t10
  rw [ha10] at fit10 saved10 parity10
  obtain ⟨u19, r19, fit19, rel19, frames19, saved19⟩ :=
    N1Mul.mulN1_10_to_19 k F (Shadow20.MixedGeo425.fieldRows (StockRowVector.rows F.x ECDSAAdd.p))
      (StairField2V3Seg.pullIn a10) _ u10 mR fit10 frames10 rel10 saved10 parity10
  obtain ⟨a19, ha19⟩ : ∃ z, run (StairField2V3Entry.liftF N1Mul.reverseThrough90N1) mR a10 = z := ⟨_, rfl⟩
  have pull19 : StairField2V3Seg.pullIn a19 = run N1Mul.reverseThrough90N1 mR (StairField2V3Seg.pullIn a10) := by
    rw [← ha19]; exact StairField2V3RecScratch.pullIn_liftF _ _ _
  rw [← pull19] at fit19 saved19
  obtain ⟨mB, hmB⟩ : ∃ t, mPack.take (measurementCount (StairField2V3Entry.liftF N1Row450.reverseThroughBanks24)) = t := ⟨_, rfl⟩
  obtain ⟨mHS, hmHS⟩ : ∃ t, mPack.drop (measurementCount (StairField2V3Entry.liftF N1Row450.reverseThroughBanks24)) = t := ⟨_, rfl⟩
  obtain ⟨tSpan, r86, rec, match86, fit86, vals86, frames86, win86⟩ :=
    N1Row450.reverse_cut86_24 k F a19 r19 u19 mB fit19 frames19 rel19 saved19
  obtain ⟨a86, ha86⟩ : ∃ z, run (StairField2V3Entry.liftF N1Row450.reverseThroughBanks24) mB a19 = z := ⟨_, rfl⟩
  rw [ha86] at fit86 vals86
  obtain ⟨mH, hmH⟩ : ∃ t, mHS.take (measurementCount (hostedPacket85Ext24 false)) = t := ⟨_, rfl⟩
  obtain ⟨mS, hmS⟩ : ∃ t, mHS.drop (measurementCount (hostedPacket85Ext24 false)) = t := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ st : State, run (hostedPacket85Ext24 false) mH (StairField2V3Seg.pullIn a86) = st := ⟨_, rfl⟩
  obtain ⟨x85, hx85, hl85, word85⟩ :=
    N1Row450.hosted_of_ref24 N1Row450.ref_hosted_spec24 k F a86 r86 rec u19 tSpan mH match86 fit86 vals86 frames86 win86
  obtain ⟨m', hm'⟩ : ∃ t, WindowFieldJourney.joinTapes (hostedPacket85Ext24 false) mH [] = t := ⟨_, rfl⟩
  obtain ⟨tape, r20, rec20, match85, fit20, saved20, frames20, win20⟩ :=
    N1Row450.packet85_step24 k F a86 r86 rec u19 tSpan m' match86 fit86 vals86 frames86 win86
  have hA' : StairField2V3Seg.pullIn (run (StairField2V3Entry.liftF (N1Div.A2.fullPacket24 false)) m' a86) =
      run W4_Hosted450Facts.encode85 [] H := by
    rw [StairField2V3RecScratch.pullIn_liftF, N1Row450.fullPacket24_split_reverse, ← hm', WindowFieldJourney.joined, hH]
  have good := StockWalkEndpoints.bounds F.x F.x_pos F.x_lt
  have code (j : Nat) (_ : j ∈ WindowFieldMask.bankIds) :
      (W3_ContractsB3.lateRowsCode false j).take 16 = (ArchivePortAction.code false).take 16 :=
    WindowFieldView.initial_signCode false j
  rw [hA'] at fit20 saved20
  have first := W4_Mul450Cut20.restore_cut85 F.x good _ _ _ r20 _ rec20 [] match85 fit20 saved20 frames20 win20 code
  have cleanH : ∀ i ∈ [0, 5, 9, 10, 11], H.basis (WindowFieldCosts.prefixLoanPort i) = false := fun i hi => by
    rw [← run_preserves_outside W4_Hosted450Facts.encode85 [] H _ (W4_Mul450Return.loans_avoid i hi)]
    exact first.2.2.2.2.1 i hi
  have usedH : regValue WindowFieldCosts.p0Sites H.basis ∈ TagPack1542.used7 := by
    rw [← W4_Mul450Return.p0_kept H []]
    exact first.2.2.2.2.2.1
  have second := W4_Mul450Cut20.restore_cut85 F.x good _ _ _ r20 _ rec20 mS match85 fit20 saved20 frames20 win20 code
  obtain ⟨fitB, oddB, -, savedB, -, -, -⟩ := second
  have hVP6_eq : N1KM.rowPull (run N1KM.VP6 m o) =
      run (W4_Q1518_Walk380.signBracketPay pay85OpenExt24) mS H := by
    rw [rowPull_eq_pullIn_local, vp6_split_local, run_append, hmPre, hmPack, run_append N1Mul.throughXps10N1,
        ht10, hmR, ha10, ha19, archPackets_split_local, StairField13V3Clean.liftF_append,
        run_append (StairField2V3Entry.liftF N1Row450.reverseThroughBanks24), hmB, hmHS, ha86,
        StairField2V3RecScratch.pullIn_liftF, run_append (hostedPacket85Ext24 false), hmH, hmS, hH]
  obtain ⟨st, hst⟩ : ∃ z, N1KM.rowPull (run N1KM.VP6 m o) = z := ⟨_, rfl⟩
  rw [hst] at hsup6 hVP6_eq
  obtain ⟨out, hout⟩ : ∃ z, run (W3_Walk395.signBracketPay (W3_Walk395.signPayUpTo 89)) mS (run W4_Hosted450Facts.encode85 [] H) = z := ⟨_, rfl⟩
  rw [hout] at fitB savedB
  have hBracket : run W4_Hosted450Facts.encode85 [] st = out := by
    have hwordE : W4_Packet85Codec.wordAt H (MeasuredCodec5.bitRun PackCutTrip.E138 x85) := by
      rw [(W4_Packet85SignParity.word_parity x85 hx85 hl85).1, ← hH]
      exact word85
    rw [hVP6_eq, ← hout, N1Div.A2.pay85Open_eq, N1Div.Clear24.signBracketPay_eq]
    exact W4_Mul450Return.bracket_open_encode H mS [] x85 hx85 hl85 hwordE cleanH usedH
  have hSt_out : ∀ q ∈ checkWiresMul ++ port88Wires, st.basis q = out.basis q := by
    intro q hq
    have hne : q ∉ wires W4_Hosted450Facts.encode85 :=
      mask_avoid_sound mul450_wire_checks.2.2.1 (by
        rcases List.mem_append.mp hq with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_append_left _ h))
    rw [← run_preserves_outside W4_Hosted450Facts.encode85 [] st q hne, hBracket]
  obtain ⟨b, hb⟩ : ∃ z, run (StairField13V3.cut (StairField13V3Clean.xps k) 20) tape s = z := ⟨_, rfl⟩
  rw [hb] at fitB oddB
  have agreeRY := (OddStockLockstep.pullIn_agreeRY oddB.1).2
  have hSt_b : ∀ q ∈ checkWiresMul, st.basis q = (StairField2V3Seg.pullIn b).basis q := by
    intro q hq
    rw [hSt_out q (List.mem_append_left _ hq)]
    have hnb : q ∉ WindowFieldMask.allBanks := fun hb =>
      not_mem_of_mask_and_zero mul450_wire_checks.1 hq
        (List.mem_append_left _
          (W4_Bank450Join.archives_lit ▸ (ExteriorPorts.whole_iff q).mp hb))
    have hnex : q ∉ W4_Bank450Join.extraPorts := fun hex => by
      have hm : q ∈ extraPortsList := by
        unfold W4_Bank450Join.extraPorts at hex
        rcases Finset.mem_union.mp hex with h86 | h88
        · obtain ⟨i, rfl⟩ := (W4_Bank450Boundary.stored_iff 86 q).mp h86
          exact List.mem_append_left _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
        · obtain ⟨i, rfl⟩ := (W4_Bank450Boundary.stored_iff 88 q).mp h88
          exact List.mem_append_right _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
      exact not_mem_of_mask_and_zero mul450_wire_checks.1 hq (List.mem_append_right _ hm)
    have hnry : q ∉ OddStockLockstep.ryWires :=
      (OddStockLockstep.notRY_iff q).mp (List.all_eq_true.mp mul450_wire_checks.2.1 q hq)
    have hV := (fitB.outside q hnb).trans (agreeRY q hnry)
    have hm : (WindowFieldMask.mask W4_Bank450Join.extraPorts
        (StairField2V3Seg.pullIn (W3_ContractsB3.setRowSign r20 (b.basis W3_ContractsB3.rowSignWire))) out).basis q =
        out.basis q := by
      unfold WindowFieldMask.mask; dsimp only; rw [if_neg hnex]
    rw [hm] at hV
    exact hV
  obtain ⟨_, _, hs1, _, hs3⟩ := W4_Mul450InvKey.stock20 k F tape
  have hstock := W3_ContractsB3.mulStockPin20 k F tape
  rw [hb] at hs1 hs3 hstock
  have hrest : RestState450Full
      (StairBridgeDomain.realNatState F.x ECDSAAdd.p 450).u
      (StairBridgeDomain.realNatState F.x ECDSAAdd.p 450).v
      (StairBridgeDomain.realSign F.x ECDSAAdd.p 450)
      st.basis :=
    restState450Full_of_stock62 F.x_pos F.x_lt hstock hs1 hs3 (fun q hq => hSt_b q (List.mem_append_left _ hq))
  have hextra0 : ∀ q ∈ extraCleanWiresMul, st.basis q = false := by
    intro q hq
    rw [hSt_b q (List.mem_append_right _ hq)]
    have hall := List.all_eq_true.mp mul450_wire_checks.2.2.2.2.2 q hq
    simp only [Bool.or_eq_true] at hall
    rcases hall with hep | hsc
    · exact zero_of_endpointCheck62M hstock hep
    · exact hs3 q (of_decide_eq_true ((StairLoan.testBit_maskOf _ q).symm.trans hsc))
  have hcleanExtra : ∀ q ∈ stash87 ++ move12Dst87, st.basis q = false :=
    fun q hq => hextra0 q (List.mem_append_left _ hq)
  have hrest88 : ∀ i : Fin 157, 16 ≤ i.val →
      rowSwap24B 87 (TailB2.ArchiveSeg88.codePorts i) ∉ W4_ShadowCodec.reg layout450Q1518.A 6 →
      st.basis (rowSwap24B 87 (TailB2.ArchiveSeg88.codePorts i)) = false := by
    intro i hi hnotA
    apply hextra0
    apply List.mem_append_right
    unfold codePortsRest88
    rw [List.mem_filter]
    refine ⟨?_, ?_⟩
    · refine List.mem_map.mpr ⟨i.val, List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, decide_eq_true hi⟩, ?_⟩
      rfl
    · simp [List.contains_iff_mem, hnotA]
  -- Now prove `SimAt (run N1KM.VP6 m o) S6_Codec450 N1KM.V6`!
  exact simAt_of_field_eq (run N1KM.VP6 m o) (fun m6 => by
    rw [hst]
    exact seg450_codec450_field_eq
      (StairBridgeDomain.realNatState F.x ECDSAAdd.p 450).u
      (StairBridgeDomain.realNatState F.x ECDSAAdd.p 450).v
      (StairBridgeDomain.realSign F.x ECDSAAdd.p 450)
      (skywalkAny450 F.x F.x_pos F.x_lt)
      (Shadow20.MixedChain425_h31.row88_h31 F.x ECDSAAdd.p)
      (Shadow20.MixedChain425_h31.key88_h31_saved F.x good).1
      st m6 hrest hcleanExtra (fun i => by
        rw [port88_eq_rowSwap87 i,
            ← run_preserves_outside W4_Hosted450Facts.encode85 [] st _ (port88_not_encode85 i),
            hBracket, savedB.bytes88 i, code_true_eq_startCols])
      hrest88 hsup6.w440)

attribute [local irreducible]
  N1KM.S0 N1KM.S1 N1KM.S2 N1KM.S3 N1KM.S4 N1KM.S5 S6_Codec450 N1KM.S7 N1KM.S8 N1KM.S9
  N1KM.V0 N1KM.V1 N1KM.V2 N1KM.V3 N1KM.V4 N1KM.V5 N1KM.V6 N1KM.V7 N1KM.V8 N1KM.V9
  N1KM.cA0 N1KM.cA1 N1KM.cA6 N1KM.cA9 N1KM.cA10
  N1KM.mulRawV1a N1Skel.mulRawN1 mulRawCodec450 mulRawNoRS_Codec450 in
private theorem simAt_frame_Codec450 {k : Nat} {o : State} (ho : N1KM.MulInit k o) :
    N1KM.SimAt o (mulRawNoRS_Codec450 k) (N1KM.frame N1KM.V0 N1KM.V1 N1KM.V2 N1KM.V3 N1KM.V4 N1KM.V5 N1KM.V6 N1KM.V7 N1KM.V8 N1KM.V9 k) := by
  unfold mulRawNoRS_Codec450 N1KM.frame
  refine N1KM.SimAt.snoc_same ?_ _
  refine N1KM.SimAt.snoc ?_ (fun m _ => N1KM.win9_local _ (N1KM.sup9 k o ho m))
  refine N1KM.SimAt.snoc_same ?_ _
  refine N1KM.SimAt.snoc ?_ (fun m _ => N1KM.win8_local _ (N1KM.sup8 k o ho m))
  refine N1KM.SimAt.snoc ?_ (fun m _ => N1KM.win7 k o ho m)
  refine N1KM.SimAt.snoc ?_ (fun m _ => win6_Codec450 k o ho m)
  refine N1KM.SimAt.snoc_same ?_ _
  refine N1KM.SimAt.snoc ?_ (fun m _ => N1KM.win5 k o ho m)
  refine N1KM.SimAt.snoc ?_ (fun m _ => N1KM.win4 k o ho m)
  refine N1KM.SimAt.snoc ?_ (fun m _ => N1KM.win3 k o ho m)
  refine N1KM.SimAt.snoc ?_ (fun m _ => N1KM.win2 k o ho m)
  refine N1KM.SimAt.snoc ?_ (fun m _ => N1KM.win1_proved k o ho m)
  refine N1KM.SimAt.snoc_same ?_ _
  refine N1KM.SimAt.snoc ?_ (fun m _ => N1KM.win0 k o ho m)
  exact N1KM.SimAt.refl o _

private theorem mulRawV1a_eq_skel_local (k : Nat) :
    N1KM.mulRawV1a k = N1Skel.mulRawN1 N1Skel.VS k := by
  unfold N1KM.mulRawV1a N1Skel.mulRawN1 N1Skel.mulRawOf N1Skel.walkT380R N1Skel.VS; rfl

attribute [local irreducible] N1KM.mulRawV1a N1Skel.mulRawN1 mulRawCodec450 mulRawNoRS_Codec450 in
theorem mulRunEq_Codec450
    (hUnl : N1KDd.Sim (renameProgram TailB2.phiSeg87' unleaveXE5_S)
      (renameProgram TailB2.phiSeg87' (ccxToCxAt 168 false (ccxToCxAt 82 true Shadow20.MergeCut_h31.unleaveXE5_h31))))
    (hE45R : N1KDd.Sim (renameProgram TailB2.phiSeg87' edge45P_newR_S.flatten)
      (renameProgram TailB2.phiSeg87' Shadow20.MergeCut_h31.edge45P_h31.newR.flatten))
    (k : Nat) :
    N1Skel.MulRunEq k (mulRawCodec450 k) (N1Skel.mulRawN1 N1Skel.VS k) := by
  have hRS : N1Skel.MulRunEq k (mulRawCodec450 k) (mulRawNoRS_Codec450 k) :=
    N1KDd.mulRunEq_of_sim (mulRawCodec450_sim_noRS hUnl hE45R k)
  have hNoRS : N1Skel.MulRunEq k (mulRawNoRS_Codec450 k) (N1Skel.mulRawN1 N1Skel.VS k) := by
    intro s o F ag hv m
    obtain ⟨m', _, e⟩ := simAt_frame_Codec450 (k := k) (o := o) ⟨s, F, ag, hv⟩ m
    refine ⟨m', ?_⟩
    rw [← mulRawV1a_eq_skel_local k, N1KM.mulRawV1a_frame]
    exact e
  intro s o F ag hv m
  obtain ⟨m1, e1⟩ := hRS F ag hv m
  obtain ⟨m2, e2⟩ := hNoRS F ag hv m1
  exact ⟨m2, e1.trans e2⟩

/-! ## 5. Stage 2.3: Division Semantic Proof (`divRunEq_Codec450`) -/

/-- `Main.lean`-internal private lemmas passed as a bundle in standalone tests
    (instantiated directly inside `Main.lean`). -/
structure DivMainHooks : Prop where
  hE45F : N1KDd.Sim (renameProgram TailB2.phiSeg87' edge45P_newF_S.flatten)
    (renameProgram TailB2.phiSeg87' Shadow20.MergeCut_h31.edge45P_h31.newF.flatten)
  hLvE5 : N1KDd.Sim (renameProgram TailB2.phiSeg87' leaveXE5_S)
    (renameProgram TailB2.phiSeg87' (ccxToCxAt 2299 false Shadow20.MergeCut_h31.leaveXE5_h31))
  hCore380 : ∀ m s, s.basis 733 = false →
    run N1KDc.core380To410F_noRS m s = run (renameProgram phiSeg132' core380To410F_Opt) m s
  hMc380 : measurementCount N1KDc.core380To410F_noRS =
    measurementCount (renameProgram phiSeg132' core380To410F_Opt)
  hCore410 : ∀ m s, s.basis 733 = false →
    run N1KDc.core410To425F_noRS m s = run (renameProgram phiSeg102' core410To425F_PC) m s
  hMc410 : measurementCount N1KDc.core410To425F_noRS =
    measurementCount (renameProgram phiSeg102' core410To425F_PC)
  hP733_380 : ∀ m s, s.basis 733 = false → (run (unpack380BodyG0_S ++ moveF3_380_in) m s).basis 733 = false
  hP733_410 : ∀ m s, s.basis 733 = false → (run unpack410BodyG0_S m s).basis 733 = false
  hP733_425 : ∀ m s, s.basis 733 = false → (run unpack425BodyG0 m s).basis 733 = false
  hRow82 : ∀ {o s : State} (F : StairConcreteAssembly.EntryFrame s)
    (ag : OddStockLockstep.AgreeOutsideR o s)
    (hR : regValue OddStockLockstep.fieldR o.basis = P1Life.oddWord (F.Y / 2))
    (m0 t : List Bool),
    ∃ t', run N1KDPruned.cutRow410Div_PCOnly t (StairField2V3Seg.pullIn (run N1SeamADiv.divPre m0 o)) =
          run cutRow410Div_Opt t' (StairField2V3Seg.pullIn (run N1SeamADiv.divPre m0 o))
  hRelPre : Shadow20.MergeCut.Rel 28 N1KDPackCut.divPre_Opt N1SeamADiv.divPre
  hRowIn : N1D1.RowInputD1
  hDeHead : ∀ (m : List Bool) (s : State), s.basis StairPhysicalLayout.zeroWire = false →
    run (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87'
        (TailB3.dropCtl 440 (Shadow7.portalP 425) ++
          Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e4))) m s =
      run (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87'
        (TailB3.dropCtl 440 (Shadow20.MixedFredCut425.portalC 425) ++
          TailB3.dropCtl 440 (Shadow20.MixedFredCut425.enter15EC Shadow20.MixedWindow425.e4)))) m s
  hZeroU87 : ∀ (u v : Nat) (σ : Bool), W4_Q1518_ShadowSpec.SkywalkAny 87 51 u v σ →
    ∀ (a : State) (m : List Bool), N1SeamACodec.RestState425Full u v σ a.basis →
    a.basis StairPhysicalLayout.zeroWire = false →
    (run (renameProgram rowSwapPerm24C87 (checkpointPrimitives.unpack 87)) m a).basis
      StairPhysicalLayout.zeroWire = false
  hC87Eq : ∀ (P : Program), (∀ q ∈ wires P, q ∉ W4_Q1518_Row87.spareLow87 ++ W4_Q1518_Row87.spareLetters87) →
    renameProgram rowSwapPerm24C87 P = renameProgram (rowSwapPerm24 87) P
  hAvCore : ∀ q ∈ wires (renameProgram TailB2.phiSeg87' TailB3_h31.core450FY_h31),
    q ∉ W4_Q1518_Row87.spareLow87 ++ W4_Q1518_Row87.spareLetters87
  hAvOri : ∀ q ∈ wires (checkpointPrimitives.orient 450),
    q ∉ W4_Q1518_Row87.spareLow87 ++ W4_Q1518_Row87.spareLetters87
  hAvLoad : ∀ q ∈ wires TailB2.ArchiveSeg88.loadP,
    q ∉ W4_Q1518_Row87.spareLow87 ++ W4_Q1518_Row87.spareLetters87
  hCoreSplit : TailB3_h31.core450FY_h31 =
    (TailB3.dropCtl 440 (Shadow20.MixedFredCut425.portalC 425) ++
      TailB3.dropCtl 440 (Shadow20.MixedFredCut425.enter15EC Shadow20.MixedWindow425.e4)) ++
      (TailB3_h31.coreL450FY_h31.drop 2).flatten

/-! ### 5.1 Division Intermediate Programs (`NoRS`, `PC_PD`, `PC`, `divTo90`) -/

def preCore450Div_noRS : Program :=
  let mid : Program :=
    ((TailB3_h31.coreL450FY_h31.drop 2).take 2 ++ Shadow20.MergeCut_h31.edge45P_h31.newF ++
      (TailB3_h31.coreL450FY_h31.drop 7).take 2).flatten
  let parkP : Program := TailB3_h31.coreL450FY_h31.getD 10 []
  dropCtlW 440 (Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e4) ++
    mid ++ ccxToCxAt 2299 false Shadow20.MergeCut_h31.leaveXE5_h31 ++ parkP

def preCore450Div_Opt : Program :=
  Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e4 ++
    ((TailB3_h31.coreL450FY_h31.drop 2).take 7).flatten ++
    Shadow20.MergeCut_h31.leaveXE5_h31 ++
    TailB3_h31.coreL450FY_h31[10]!

def archiveSeg450Ext24Div_Codec450_noRS : Program :=
  unpack425BodyG0 ++
    renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' preCore450Div_noRS) ++
    newDiv450Core ++ e138Placed450

def archiveSeg450Ext24Div_Codec450_Opt : Program :=
  unpack425BodyG0 ++
    renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' preCore450Div_Opt) ++
    newDiv450Core ++ e138Placed450

def entryTailPrefix_Codec450_noRS : Program :=
  group75SignExt24 true ++ N1KDc.cutRow380Div_noRS ++ N1KDc.cutRow410Div_noRS ++
    (archiveSeg450Ext24Div_Codec450_noRS ++ archivePacketsExt24F) ++
    cutRowHighDiv_PC 62 47 450 465 90 3 ++ cutRowHighDiv_PC 47 32 465 480 93 3 ++
    cutRowHighDiv_PC 32 22 480 490 96 2 ++ cutRowHighDiv_PC 22 12 490 500 98 2 ++
    forwardLastExt24_PC

def entryFieldHosted_Codec450_noRS : Program :=
  StairSchedule.fieldRename
    (firstPacketQ1518 true ++ FourScratchWindow.clearProgram ++
      renameProgram Prefix1590.borrow entryTailPrefix_Codec450_noRS) ++
    setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename entryLowSuffix_Stack ++
    StairSchedule.hostedX ++ WindowFieldParity.setup

def divRawNoRS_Codec450 : Program :=
  N1KDc.divHeadOf walkTrue380F_Opt entryFieldHosted_Codec450_noRS ++ N1KDc.divTailNoRS

def entryTailPrefix_Codec450_PC_PD : Program :=
  group75SignExt24 true ++ N1KDPruned.cutRow380Div_PD ++ N1KDPruned.cutRow410Div_PC_PD ++
    (archiveSeg450Ext24Div_Codec450_Opt ++ archivePacketsExt24F) ++
    cutRowHighDiv_PC 62 47 450 465 90 3 ++ cutRowHighDiv_PC 47 32 465 480 93 3 ++
    cutRowHighDiv_PC 32 22 480 490 96 2 ++ cutRowHighDiv_PC 22 12 490 500 98 2 ++
    forwardLastExt24_PC

def entryFieldHosted_Codec450_PC_PD : Program :=
  StairSchedule.fieldRename
    (firstPacketQ1518 true ++ FourScratchWindow.clearProgram ++
      renameProgram Prefix1590.borrow entryTailPrefix_Codec450_PC_PD) ++
    setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename entryLowSuffix_Stack ++
    StairSchedule.hostedX ++ WindowFieldParity.setup

def divRawPC_PD_Codec450 : Program :=
  N1KDPruned.divHeadOf walkTrue380F_Opt entryFieldHosted_Codec450_PC_PD ++ N1KDPruned.divTail

def entryTailPrefix_Codec450_PC : Program :=
  group75SignExt24 true ++ cutRow380Div_Opt ++ N1KDPruned.cutRow410Div_PCOnly ++
    (archiveSeg450Ext24Div_Codec450_Opt ++ archivePacketsExt24F) ++
    cutRowHighDiv_PC 62 47 450 465 90 3 ++ cutRowHighDiv_PC 47 32 465 480 93 3 ++
    cutRowHighDiv_PC 32 22 480 490 96 2 ++ cutRowHighDiv_PC 22 12 490 500 98 2 ++
    forwardLastExt24_PC

def entryFieldHosted_Codec450_PC : Program :=
  StairSchedule.fieldRename
    (firstPacketQ1518 true ++ FourScratchWindow.clearProgram ++
      renameProgram Prefix1590.borrow entryTailPrefix_Codec450_PC) ++
    setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename entryLowSuffix_Stack ++
    StairSchedule.hostedX ++ WindowFieldParity.setup

def divRawPC_Codec450 : Program :=
  N1KDPruned.divHeadOf walkTrue380F_Opt entryFieldHosted_Codec450_PC ++ N1KDPruned.divTail

def innerTailPC_Codec450 : Program :=
  renameProgram phiSeg102' core410To425F_PC ++ move102To87Full ++ pack425BodyG0 ++ row410PacketsDiv_PC ++
    (archiveSeg450Ext24Div_Codec450_Opt ++ archivePacketsExt24F) ++
    cutRowHighDiv_PC 62 47 450 465 90 3 ++ cutRowHighDiv_PC 47 32 465 480 93 3 ++
    cutRowHighDiv_PC 32 22 480 490 96 2 ++ cutRowHighDiv_PC 22 12 490 500 98 2 ++
    forwardLastExt24_PC

def outerTailPC_Codec450 : Program :=
  setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename entryLowSuffix_Stack ++
    StairSchedule.hostedX ++ WindowFieldParity.setup ++
    renameProgram Rolling1588Lifetime.phaseHost Stair44Outer.reverseEnd ++ N1KDPruned.divTail

def divTo90PC_Codec450 : Program :=
  N1KDPackCut.divTo90Of walkTrue380F_Opt cutRow380Div_Opt N1KDPruned.cutRow410Div_PCOnly
    archiveSeg450Ext24Div_Codec450_Opt

def divTo90V1a_Codec450 : Program :=
  N1KDPackCut.divTo90Of walkTrue380F_Opt cutRow380Div_Opt cutRow410Div_Opt
    archiveSeg450Ext24Div_Codec450_Opt

/-! ### 5.2 Small Static Wire Checks for Division Proof (all < 0.2s) -/

private def diff5Idx : List (Fin 157) :=
  (List.finRange 157).filter (fun i =>
    let w := TailB2.ArchiveSeg88.codePorts i
    rowSwap24B 87 w != N1SeamACodec.rowSwap24C87B w)

private theorem div450_wire_checks_fast :
    (List.finRange 157).all (fun i => decide (TailB2.ArchiveSeg88.codePorts i < base 4000)) = true ∧
    diff5Idx.all (fun i =>
      decide (23 ≤ i.val) &&
      (rowSwap24B 87 (TailB2.ArchiveSeg88.codePorts i) == TailB2.ArchiveSeg88.codePorts i) &&
      (W4_Q1518_Row87.spareLow87 ++ W4_Q1518_Row87.spareLetters87).contains (TailB2.ArchiveSeg88.codePorts i) &&
      N1Div.D2A4.swapSites24.contains (TailB2.ArchiveSeg88.codePorts i) &&
      !N1SeamACodec.mSites425.testBit (TailB2.ArchiveSeg88.codePorts i)) = true ∧
    (let dm := StairLoan.maskOf (diff5Idx.map TailB2.ArchiveSeg88.codePorts)
     Shadow10End_h31.e5DomList.all (fun v => !dm.testBit (TailB2.phiSeg87' v))) = true ∧
    (let mvM := StairLoan.maskOf mv12SitesDiv
     StairWireCheck.allSites (fun q => mvM.testBit q && OddStockLockstep.notRY q) move12_87_62 &&
     b62SitesDiv.all OddStockLockstep.notRY) = true := by
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

private theorem div450_wire_checks :
    (List.finRange 157).all (fun i => decide (TailB2.ArchiveSeg88.codePorts i < base 4000)) = true ∧
    diff5Idx.all (fun i =>
      decide (23 ≤ i.val) &&
      (rowSwap24B 87 (TailB2.ArchiveSeg88.codePorts i) == TailB2.ArchiveSeg88.codePorts i) &&
      (W4_Q1518_Row87.spareLow87 ++ W4_Q1518_Row87.spareLetters87).contains (TailB2.ArchiveSeg88.codePorts i) &&
      N1Div.D2A4.swapSites24.contains (TailB2.ArchiveSeg88.codePorts i) &&
      !N1SeamACodec.mSites425.testBit (TailB2.ArchiveSeg88.codePorts i)) = true ∧
    (let dm := StairLoan.maskOf (diff5Idx.map TailB2.ArchiveSeg88.codePorts)
     Shadow10End_h31.e5DomList.all (fun v => !dm.testBit (TailB2.phiSeg87' v))) = true ∧
    (let bm := StairLoan.maskOf (checkWiresMul ++ (b62SitesDiv ++ mv12SitesDiv))
     StairWireCheck.allSites (fun q => !bm.testBit q) e138Placed450) = true ∧
    (let mvM := StairLoan.maskOf mv12SitesDiv
     StairWireCheck.allSites (fun q => mvM.testBit q && OddStockLockstep.notRY q) move12_87_62 &&
     b62SitesDiv.all OddStockLockstep.notRY) = true :=
  ⟨div450_wire_checks_fast.1, div450_wire_checks_fast.2.1, div450_wire_checks_fast.2.2.1,
    e138Placed450_avoid_check, div450_wire_checks_fast.2.2.2⟩

/-! ### 5.3 Steps 1–3: `KD-d` (`NoRS`), `KD-c` (`PC_PD`), `KD-b` (`PC`) -/

private theorem divRawCodec450_sim_noRS (H : DivMainHooks) :
    N1KDd.Sim divRawCodec450 divRawNoRS_Codec450 := by
  have hTail : N1KDd.Sim N1Skel.divTailS N1KDc.divTailNoRS := by
    have heq : N1KDc.divTailNoRS = N1KDd.divTailNoRS := by
      unfold N1KDc.divTailNoRS N1KDd.divTailNoRS N1KDc.walkFalse450Ext24R_noRS N1KDd.walkFalse450Ext24R_noRS
        N1KDc.mixedFalse450Ext24R_noRS N1KDd.mixedFalse450Ext24R_noRS
        N1KDc.reversePrefix450P_noRS N1KDd.reversePrefix450P_noRS
        N1KDc.headNew450R_noRS N1KDd.headNew450R_noRS
      rfl
    rw [heq]
    unfold N1Skel.divTailS N1KDd.divTailNoRS
    exact N1KDd.Sim.rename_inj _ (Equiv.injective _) ((N1KDd.walkFalse450Ext24R_S_sim 55).app (N1KDd.Sim.refl _))
  have hc380 : N1KDc.cutRow380Div_noRS = N1KDd.cutRow380Div_noRS := by
    unfold N1KDc.cutRow380Div_noRS N1KDd.cutRow380Div_noRS
      N1KDc.core380To410F_noRS N1KDd.core380To410F_noRS
    rfl
  have hc410 : N1KDc.cutRow410Div_noRS = N1KDd.cutRow410Div_noRS := by
    unfold N1KDc.cutRow410Div_noRS N1KDd.cutRow410Div_noRS
      N1KDc.core410To425F_noRS N1KDd.core410To425F_noRS row410PacketsDiv_PC
    rfl
  have hPre450 : N1KDd.Sim
      (renameProgram TailB2.phiSeg87' preCore450Div_S)
      (renameProgram TailB2.phiSeg87' preCore450Div_noRS) := by
    unfold preCore450Div_S preCore450Div_noRS
    dsimp only
    simp only [renameProgram_app, List.flatten_append]
    refine (((N1KDd.Sim.refl _).app ?_).app H.hLvE5).app (N1KDd.Sim.refl _)
    exact (((N1KDd.Sim.refl _).app H.hE45F).app (N1KDd.Sim.refl _))
  have hSeg450 : N1KDd.Sim archiveSeg450Ext24Div_Codec450 archiveSeg450Ext24Div_Codec450_noRS := by
    unfold archiveSeg450Ext24Div_Codec450 archiveSeg450Ext24Div_Codec450_noRS
    exact ((((N1KDd.Sim.refl _).app (N1KDd.Sim.rename_inj _ (Equiv.injective _) hPre450)).app
      (N1KDd.Sim.refl _)).app (N1KDd.Sim.refl _))
  unfold divRawCodec450 divRawNoRS_Codec450 divHeadCodec450 N1Skel.divHeadOf N1KDc.divHeadOf
  refine N1KDd.Sim.app ?_ hTail
  refine (N1KDd.Sim.app
    (N1KDd.Sim.rename_inj _ (Equiv.injective _)
      (((N1KDd.Sim.refl _).app N1KDd.walkTrue380F_S_sim).app (N1KDd.Sim.refl _))) ?_).app (N1KDd.Sim.refl _)
  unfold entryFieldHosted_Codec450 entryFieldHosted_Codec450_noRS
  refine (((((((N1KDd.Sim.fieldRename ?_).app (N1KDd.Sim.refl _)).app (N1KDd.Sim.refl _)).app
    (N1KDd.Sim.refl _)).app (N1KDd.Sim.refl _)).app (N1KDd.Sim.refl _)).app (N1KDd.Sim.refl _))
  refine (N1KDd.Sim.refl _).app (N1KDd.Sim.rename_inj _ (Equiv.injective _) ?_)
  unfold entryTailPrefix_Codec450 entryTailPrefix_Codec450_noRS archiveRow450Ext24Div_Codec450
  rw [hc380, hc410]
  have h380 : N1KDd.Sim cutRow380Div_S N1KDd.cutRow380Div_noRS := by
    unfold cutRow380Div_S N1KDd.cutRow380Div_noRS
    exact (((((N1KDd.Sim.refl _).app N1KDd.core380To410F_S_sim).app (N1KDd.Sim.refl _)).app
      (N1KDd.Sim.refl _)).app (N1KDd.Sim.refl _))
  have h410 : N1KDd.Sim cutRow410Div_PC N1KDd.cutRow410Div_noRS := by
    unfold cutRow410Div_PC N1KDd.cutRow410Div_noRS
    exact (((((N1KDd.Sim.refl _).app N1KDd.core410To425F_S_sim).app (N1KDd.Sim.refl _)).app
      (N1KDd.Sim.refl _)).app (N1KDd.Sim.refl _))
  exact (((((((((N1KDd.Sim.refl _).app h380).app h410).app (hSeg450.app (N1KDd.Sim.refl _))).app
    (N1KDd.Sim.refl _)).app (N1KDd.Sim.refl _)).app (N1KDd.Sim.refl _)).app (N1KDd.Sim.refl _)).app
    (N1KDd.Sim.refl _))

private theorem mid450F_eq_local :
    ((TailB3_h31.coreL450FY_h31.drop 2).take 2 ++ Shadow20.MergeCut_h31.edge45P_h31.newF ++
      (TailB3_h31.coreL450FY_h31.drop 7).take 2).flatten =
    ((TailB3_h31.coreL450FY_h31.drop 2).take 7).flatten := by
  have h1 : (TailB3_h31.coreL450FY_h31.drop 2).take 2 ++ Shadow20.MergeCut_h31.edge45P_h31.newF ++
      (TailB3_h31.coreL450FY_h31.drop 7).take 2 = (TailB3_h31.coreL450FY_h31.drop 2).take 7 := rfl
  rw [h1]

private theorem park450F_eq_local :
    TailB3_h31.coreL450FY_h31.getD 10 [] = TailB3_h31.coreL450FY_h31[10]! := rfl

attribute [local irreducible]
  walkTrue380F_Opt walkFalse450Ext24R_h31 FrontierEntry1591NativeH.inverse
  cutRow380Div_Opt cutRow410Div_Opt N1KDPruned.cutRow410Div_PCOnly
  N1KDPruned.cutRow380Div_PD N1KDPruned.cutRow410Div_PC_PD
  N1KDc.core380To410F_noRS N1KDc.core410To425F_noRS
  core380To410F_Opt core410To425F_PC row410PacketsDiv_PC
  e138Placed450 TailB3_h31.coreL450FY_h31
  Shadow15End.EnterJ15E.enterP15E Shadow20.MergeCut_h31.leaveXE5_h31
  portalInvC450_cut23 orient450_cut31 TailB2.ArchiveSeg88.loadP
  StairSchedule.forwardSegment StairPhysicalPrimitives.pack StairPhysicalPrimitives.unpack StairPhysicalPrimitives.orient
  W4_NativeBridge450.legacyForward W4_NativeBridge450.nativeForward
  N1D1.divTo84D1 N1SeamADiv.divPre N1KDPackCut.divPre_Opt
  N1KDPackCut.post90_PC N1KDPackCut.post90_V0 N1Div.Div2.packets24 in
private theorem preCore450Div_noRS_run_eq (m : List Bool) (s : State) (h733 : s.basis 733 = false) :
    run (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' preCore450Div_noRS)) m s =
    run (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' preCore450Div_Opt)) m s := by
  have hL : renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' preCore450Div_noRS) =
      renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' (dropCtlW 440 (Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e4))) ++
      (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' ((TailB3_h31.coreL450FY_h31.drop 2).take 7).flatten) ++
        (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' (ccxToCxAt 2299 false Shadow20.MergeCut_h31.leaveXE5_h31)) ++
          renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' TailB3_h31.coreL450FY_h31[10]!))) := by
    unfold preCore450Div_noRS; dsimp only
    rw [mid450F_eq_local, park450F_eq_local]
    simp only [renameProgram_app, List.append_assoc]
  have hR : renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' preCore450Div_Opt) =
      renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' (Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e4)) ++
      (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' ((TailB3_h31.coreL450FY_h31.drop 2).take 7).flatten) ++
        (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' Shadow20.MergeCut_h31.leaveXE5_h31) ++
          renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' TailB3_h31.coreL450FY_h31[10]!))) := by
    unfold preCore450Div_Opt
    simp only [renameProgram_app, List.append_assoc]
  rw [hL, hR]
  have hmc1 : measurementCount (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87'
      (dropCtlW 440 (Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e4)))) =
      measurementCount (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87'
      (Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e4))) := by
    rw [(renameProgram_counts _ _).2, (renameProgram_counts _ _).2,
        (renameProgram_counts _ _).2, (renameProgram_counts _ _).2, N1KM.dropCtlW_mc]
  have hmc2 : measurementCount (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87'
      (ccxToCxAt 2299 false Shadow20.MergeCut_h31.leaveXE5_h31))) =
      measurementCount (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87'
      Shadow20.MergeCut_h31.leaveXE5_h31)) := by
    rw [(renameProgram_counts _ _).2, (renameProgram_counts _ _).2,
        (renameProgram_counts _ _).2, (renameProgram_counts _ _).2, mc_ccxToCxAt_local]
  rw [run_append (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' (dropCtlW 440 _))),
      run_append (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' (Shadow15End.EnterJ15E.enterP15E _))),
      hmc1, N1KDc.run_enterP15E_e4_dropCtlW _ s h733]
  rw [run_append (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' ((TailB3_h31.coreL450FY_h31.drop 2).take 7).flatten)),
      run_append (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' ((TailB3_h31.coreL450FY_h31.drop 2).take 7).flatten))]
  rw [run_append (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' (ccxToCxAt 2299 false _))),
      run_append (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' Shadow20.MergeCut_h31.leaveXE5_h31)),
      hmc2, N1KDc.run_leaveXE5_ccx2011_mapped]

private theorem mc_preCore450Div_noRS_eq :
    measurementCount (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' preCore450Div_noRS)) =
    measurementCount (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' preCore450Div_Opt)) := by
  rw [(renameProgram_counts _ _).2, (renameProgram_counts _ _).2,
      (renameProgram_counts _ _).2, (renameProgram_counts _ _).2]
  unfold preCore450Div_noRS preCore450Div_Opt; dsimp only
  rw [mid450F_eq_local, park450F_eq_local]
  simp only [measurementCount_append, N1KM.dropCtlW_mc, mc_ccxToCxAt_local]

private theorem run_chain_733 {A B1 B2 R1 R2 : Program}
    (hA : ∀ m s, (run A m s).basis 733 = false)
    (hB : ∀ m s, s.basis 733 = false → run B1 m s = run B2 m s)
    (hmc : measurementCount B1 = measurementCount B2)
    (hR : ∀ m s, run R1 m s = run R2 m s) :
    ∀ m s, run (A ++ (B1 ++ R1)) m s = run (A ++ (B2 ++ R2)) m s := fun m s => by
  rw [run_append A, run_append A, run_append B1, run_append B2, hmc, hB _ _ (hA _ s), hR]

attribute [local irreducible]
  walkTrue380F_Opt walkFalse450Ext24R_h31 FrontierEntry1591NativeH.inverse
  cutRow380Div_Opt cutRow410Div_Opt N1KDPruned.cutRow410Div_PCOnly
  N1KDPruned.cutRow380Div_PD N1KDPruned.cutRow410Div_PC_PD
  N1KDc.core380To410F_noRS N1KDc.core410To425F_noRS
  core380To410F_Opt core410To425F_PC row410PacketsDiv_PC
  e138Placed450 TailB3_h31.coreL450FY_h31
  Shadow15End.EnterJ15E.enterP15E Shadow20.MergeCut_h31.leaveXE5_h31
  portalInvC450_cut23 orient450_cut31 TailB2.ArchiveSeg88.loadP
  StairSchedule.forwardSegment StairPhysicalPrimitives.pack StairPhysicalPrimitives.unpack StairPhysicalPrimitives.orient
  W4_NativeBridge450.legacyForward W4_NativeBridge450.nativeForward
  N1D1.divTo84D1 N1SeamADiv.divPre N1KDPackCut.divPre_Opt
  N1KDPackCut.post90_PC N1KDPackCut.post90_V0 N1Div.Div2.packets24
  preCore450Div_noRS preCore450Div_Opt

private theorem divRawNoRS_Codec450_run_eq (H : DivMainHooks) (m : List Bool) (s : State) :
    run divRawNoRS_Codec450 m s = run divRawPC_PD_Codec450 m s := by
  have hA1 : ∀ m0 s0, (run (group75SignExt24 true ++ (unpack380BodyG0_S ++ moveF3_380_in)) m0 s0).basis 733 = false :=
    fun m0 s0 => by rw [run_append]; exact H.hP733_380 _ _ (N1KDc.basis_733_false_after_group75 _ s0)
  have hA2 : ∀ m0 s0, (run ((move132To102Full ++ pack410BodyG0 ++ row380PacketsDiv) ++ unpack410BodyG0_S) m0 s0).basis 733 = false :=
    fun m0 s0 => by
      rw [run_append, run_append (move132To102Full ++ pack410BodyG0)]
      exact H.hP733_410 _ _ (N1KDc.basis_733_false_after_row380PacketsDiv _ _)
  have hA3 : ∀ m0 s0, (run ((move102To87Full ++ pack425BodyG0 ++ row410PacketsDiv_PC) ++ unpack425BodyG0) m0 s0).basis 733 = false :=
    fun m0 s0 => by
      rw [run_append, run_append (move102To87Full ++ pack425BodyG0)]
      exact H.hP733_425 _ _ (N1KDc.basis_733_false_after_row410PacketsDiv_PC _ _)
  let tail450 : Program :=
    newDiv450Core ++ e138Placed450 ++ archivePacketsExt24F ++
    cutRowHighDiv_PC 62 47 450 465 90 3 ++ cutRowHighDiv_PC 47 32 465 480 93 3 ++
    cutRowHighDiv_PC 32 22 480 490 96 2 ++ cutRowHighDiv_PC 22 12 490 500 98 2 ++
    forwardLastExt24_PC
  have hPref : ∀ m0 s0, run entryTailPrefix_Codec450_noRS m0 s0 = run entryTailPrefix_Codec450_PC_PD m0 s0 := by
    have hL : entryTailPrefix_Codec450_noRS =
        (group75SignExt24 true ++ (unpack380BodyG0_S ++ moveF3_380_in)) ++
        (N1KDc.core380To410F_noRS ++
          (((move132To102Full ++ pack410BodyG0 ++ row380PacketsDiv) ++ unpack410BodyG0_S) ++
            (N1KDc.core410To425F_noRS ++
              (((move102To87Full ++ pack425BodyG0 ++ row410PacketsDiv_PC) ++ unpack425BodyG0) ++
                (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' preCore450Div_noRS) ++ tail450))))) := by
      unfold entryTailPrefix_Codec450_noRS N1KDc.cutRow380Div_noRS N1KDc.cutRow410Div_noRS
        archiveSeg450Ext24Div_Codec450_noRS
      dsimp only [tail450]; simp only [List.append_assoc]
    have hR : entryTailPrefix_Codec450_PC_PD =
        (group75SignExt24 true ++ (unpack380BodyG0_S ++ moveF3_380_in)) ++
        (renameProgram phiSeg132' core380To410F_Opt ++
          (((move132To102Full ++ pack410BodyG0 ++ row380PacketsDiv) ++ unpack410BodyG0_S) ++
            (renameProgram phiSeg102' core410To425F_PC ++
              (((move102To87Full ++ pack425BodyG0 ++ row410PacketsDiv_PC) ++ unpack425BodyG0) ++
                (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' preCore450Div_Opt) ++ tail450))))) := by
      unfold entryTailPrefix_Codec450_PC_PD N1KDPruned.cutRow380Div_PD N1KDPruned.cutRow410Div_PC_PD
        archiveSeg450Ext24Div_Codec450_Opt
      dsimp only [tail450]; simp only [List.append_assoc]
    intro m0 s0; rw [hL, hR]
    exact run_chain_733 hA1 H.hCore380 H.hMc380
      (run_chain_733 hA2 H.hCore410 H.hMc410
        (run_chain_733 hA3 preCore450Div_noRS_run_eq mc_preCore450Div_noRS_eq (fun _ _ => rfl))) m0 s0
  have hMcPref : measurementCount entryTailPrefix_Codec450_noRS = measurementCount entryTailPrefix_Codec450_PC_PD := by
    unfold entryTailPrefix_Codec450_noRS entryTailPrefix_Codec450_PC_PD
      N1KDc.cutRow380Div_noRS N1KDPruned.cutRow380Div_PD
      N1KDc.cutRow410Div_noRS N1KDPruned.cutRow410Div_PC_PD
      archiveSeg450Ext24Div_Codec450_noRS archiveSeg450Ext24Div_Codec450_Opt
    simp only [measurementCount_append, H.hMc380, H.hMc410, mc_preCore450Div_noRS_eq]
  have hLift : ∀ m0 s0,
      run (StairField2V3Entry.liftF entryTailPrefix_Codec450_noRS) m0 s0 =
      run (StairField2V3Entry.liftF entryTailPrefix_Codec450_PC_PD) m0 s0 := fun m0 s0 =>
    W3_ContractsB3.liftsEqOfRun entryTailPrefix_Codec450_noRS entryTailPrefix_Codec450_PC_PD m0 s0 (hPref m0 _)
  have hMcLift : measurementCount (StairField2V3Entry.liftF entryTailPrefix_Codec450_noRS) =
      measurementCount (StairField2V3Entry.liftF entryTailPrefix_Codec450_PC_PD) := by
    unfold StairField2V3Entry.liftF StairSchedule.fieldRename StairSchedule.parityRename
    simp only [(renameProgram_counts _ _).2]
    exact hMcPref
  have hHead : ∀ m0 s0,
      run (N1KDc.divHeadOf walkTrue380F_Opt entryFieldHosted_Codec450_noRS) m0 s0 =
      run (N1KDPruned.divHeadOf walkTrue380F_Opt entryFieldHosted_Codec450_PC_PD) m0 s0 := by
    have hL_eq : ∀ {A1 A2 B : Program}, (∀ m s, run A1 m s = run A2 m s) →
        measurementCount A1 = measurementCount A2 → ∀ m s, run (A1 ++ B) m s = run (A2 ++ B) m s := by
      intro A1 A2 B hA hmc m s; rw [run_append A1, run_append A2, hmc, hA]
    have hR_eq : ∀ {A B1 B2 : Program}, (∀ m s, run B1 m s = run B2 m s) →
        ∀ m s, run (A ++ B1) m s = run (A ++ B2) m s := by
      intro A B1 B2 hB m s; rw [run_append A, run_append A, hB]
    intro m0 s0
    unfold N1KDc.divHeadOf N1KDPruned.divHeadOf entryFieldHosted_Codec450_noRS entryFieldHosted_Codec450_PC_PD
    simp only [fieldRename_app, List.append_assoc]
    have hbor : ∀ P : Program, StairSchedule.fieldRename (renameProgram Prefix1590.borrow P) = StairField2V3Entry.liftF P :=
      fun _ => rfl
    simp only [hbor]
    exact hR_eq (hR_eq (hR_eq (hL_eq hLift hMcLift))) m0 s0
  have hMcHead : measurementCount (N1KDc.divHeadOf walkTrue380F_Opt entryFieldHosted_Codec450_noRS) =
      measurementCount (N1KDPruned.divHeadOf walkTrue380F_Opt entryFieldHosted_Codec450_PC_PD) := by
    unfold N1KDc.divHeadOf N1KDPruned.divHeadOf entryFieldHosted_Codec450_noRS entryFieldHosted_Codec450_PC_PD
    have hbor : ∀ P : Program, StairSchedule.fieldRename (renameProgram Prefix1590.borrow P) = StairField2V3Entry.liftF P :=
      fun _ => rfl
    simp only [fieldRename_app, hbor, measurementCount_append, hMcLift]
  have hTailEq : N1KDPruned.divTail = N1KDc.divTail := by
    unfold N1KDPruned.divTail N1KDc.divTail; rfl
  unfold divRawNoRS_Codec450 divRawPC_PD_Codec450
  rw [run_append, run_append, hMcHead, hHead, hTailEq]
  exact N1KDc.run_divTailNoRS_eq _ _

private theorem divRawPC_PD_Codec450_run_eq
    {o s : State} (F : StairConcreteAssembly.EntryFrame s)
    (ag : OddStockLockstep.AgreeOutsideR o s)
    (hR : regValue OddStockLockstep.fieldR o.basis = P1Life.oddWord (F.Y / 2))
    (m : List Bool) :
    run divRawPC_PD_Codec450 m o = run divRawPC_Codec450 m o := by
  have hL : divRawPC_PD_Codec450 =
      N1KDPruned.divWithPruned unpack380BodyG0_S unpack410BodyG0_S innerTailPC_Codec450 outerTailPC_Codec450 := by
    unfold divRawPC_PD_Codec450 N1KDPruned.divHeadOf entryFieldHosted_Codec450_PC_PD entryTailPrefix_Codec450_PC_PD
      N1KDPruned.cutRow380Div_PD N1KDPruned.cutRow410Div_PC_PD N1KDPruned.divWithPruned
      innerTailPC_Codec450 outerTailPC_Codec450
    simp only [renameProgram_app, fieldRename_app, List.append_assoc]
  have hR' : divRawPC_Codec450 =
      N1KDPruned.divWithPruned unpack380BodyG0 unpack410BodyG0 innerTailPC_Codec450 outerTailPC_Codec450 := by
    unfold divRawPC_Codec450 N1KDPruned.divHeadOf entryFieldHosted_Codec450_PC entryTailPrefix_Codec450_PC
      cutRow380Div_Opt N1KDPruned.cutRow410Div_PCOnly N1KDPruned.divWithPruned
      innerTailPC_Codec450 outerTailPC_Codec450
    simp only [renameProgram_app, fieldRename_app, List.append_assoc]
  rw [hL, hR']
  exact N1KDPruned.divWithPruned_run_eq innerTailPC_Codec450 outerTailPC_Codec450 F ag hR m

/-! ### 5.4 Step 4: Local `div450_core_eq` Bridge (`divTo90V1a_Codec450` ↔ `N1KDPackCut.divTo90V1a`) -/

private theorem frame88_of_legacyForward (x : Nat) (good : WideReference.Bounds x ECDSAAdd.p)
    (u0 : State) (mB2 : List Bool)
    (hdec : StairFirstTickV3.Decoded 87 x ECDSAAdd.p u0.basis)
    (hs60 : ∀ q ∈ TailB2.scrImageE5, u0.basis q = false) :
    ArchivePortAction.Frame TailB2.ArchiveSeg88.codePorts (ArchivePortAction.startCols false true)
      (Shadow20.MixedChain425_h31.row88_h31 x ECDSAAdd.p)
      (run W4_NativeBridge450.legacyForward mB2 u0) := by
  obtain ⟨oB, hoB⟩ : ∃ s : State, s = run W4_NativeBridge450.legacyForward mB2 u0 := ⟨_, rfl⟩
  rw [← hoB]
  have hnodS := StairPhysicalLayout.segmentMap_pool_nodup 87 (by decide)
  have hrow88 := W4_Core450Codec.row88_spec x good
  obtain ⟨uS, huS⟩ : ∃ s : State,
      s = run ((List.range' 425 25).flatMap (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87))) [] u0 := ⟨_, rfl⟩
  have hSspan := W4_Core450Compare.span_stage_n (StairPhysicalLayout.segmentMap 87) hnodS x good u0 [] 25 (le_refl _) hdec
  rw [← huS] at hSspan
  obtain ⟨_, hSst⟩ := hSspan
  obtain ⟨u1, hu1⟩ : ∃ s : State, s = run (renameProgram TailB2.phiSeg87' TailB2_h31.core450FX_h31) mB2 u0 := ⟨_, rfl⟩
  have hcvs := W4_Core450Compare.core_vs_stock x good u0 mB2 hdec hs60
  rw [← hu1, ← huS] at hcvs
  obtain ⟨mO, hmO⟩ : ∃ m : List Bool, m = mB2.drop (measurementCount (renameProgram TailB2.phiSeg87' TailB2_h31.core450FX_h31)) := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ s : State, s = run (checkpointPrimitives.orient 450) mO u1 := ⟨_, rfl⟩
  obtain ⟨mL, hmL⟩ : ∃ m : List Bool, m = mO.drop (measurementCount (checkpointPrimitives.orient 450)) := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ s : State, s = ⟨u2.phase, fun q => u2.basis (W4_Core450Compare.ρ88 q)⟩ := ⟨_, rfl⟩
  have houtB2 : oB = run TailB2.ArchiveSeg88.loadCore mL v2 := by
    rw [hoB]
    have hp : W4_NativeBridge450.legacyForward = renameProgram TailB2.phiSeg87' TailB2_h31.core450FX_h31 ++
        (checkpointPrimitives.orient 450 ++ TailB2.ArchiveSeg88.loadP) := by
      simp only [W4_NativeBridge450.legacyForward, List.append_assoc]
    rw [hp, run_append, run_take, run_append, run_take, ← hu1, ← hmO, ← hu2, ← hmL, TailB2.ArchiveSeg88.loadP_run, ← hv2]
  have hbase := W4_Core450Join.core450F_base_spec x good (W4_Core450Compare.raw425V u0) mB2
    (W4_Core450Compare.raw425V_stage x u0 hdec) (W4_Core450Compare.raw425V_1797 u0)
  dsimp only at hbase
  obtain ⟨hu1F, _, hpool⟩ := W4_Core450Compare.core_pool x u0 mB2 hdec hs60
  rw [← hu1F, ← hu1] at hpool
  have hfl : ∀ i : Fin 3, u1.basis (TailB2.ArchiveSeg88.segFlags.getD i.val 0) =
      Shadow20.MixedChain425_h31.key88_h31 x ECDSAAdd.p (20 + i.val) := by
    obtain ⟨k1, k2, k3⟩ := W4_Core450Codec.key88_flags x
    have t1 : (run TailB2_h31.core450F_h31 mB2 (pullState (OB5.sig 424) (W4_Core450Compare.raw425V u0))).basis 849 =
        Shadow20.MixedChain425_h31.key88_h31 x ECDSAAdd.p 20 := hbase.2.2.2.2.1.trans k1.symm
    have t2 : (run TailB2_h31.core450F_h31 mB2 (pullState (OB5.sig 424) (W4_Core450Compare.raw425V u0))).basis 850 =
        Shadow20.MixedChain425_h31.key88_h31 x ECDSAAdd.p 21 := hbase.2.2.2.2.2.1.trans k2.symm
    have t3 : (run TailB2_h31.core450F_h31 mB2 (pullState (OB5.sig 424) (W4_Core450Compare.raw425V u0))).basis 851 =
        Shadow20.MixedChain425_h31.key88_h31 x ECDSAAdd.p 22 := hbase.2.2.2.2.2.2.1.trans k3.symm
    intro i
    obtain ⟨-, -, -, -, hphi, hdom⟩ := W4_Core450Codec.table_rawFlags i
    rw [← hphi, hpool _ hdom]
    match i with
    | ⟨0, h0⟩ =>
      have e1 : (849 + (⟨0, h0⟩ : Fin 3).val) = 849 := rfl
      have e2 : (20 + (⟨0, h0⟩ : Fin 3).val) = 20 := rfl
      rw [e1, e2]; exact t1
    | ⟨1, h0⟩ =>
      have e1 : (849 + (⟨1, h0⟩ : Fin 3).val) = 850 := rfl
      have e2 : (20 + (⟨1, h0⟩ : Fin 3).val) = 21 := rfl
      rw [e1, e2]; exact t2
    | ⟨2, h0⟩ =>
      have e1 : (849 + (⟨2, h0⟩ : Fin 3).val) = 851 := rfl
      have e2 : (20 + (⟨2, h0⟩ : Fin 3).val) = 22 := rfl
      rw [e1, e2]; exact t3
  have hscr := W4_Core450Codec.stock_scratch_zero x good u0 uS hs60 huS hSst
  have hframe := W4_Core450Codec.frame88 x good u1 uS mO hSst hcvs.1 hcvs.2 hscr.1 hfl
  rw [← hu2, ← hv2] at hframe
  have hload := TailB2.ArchiveSeg88.load_run (Shadow20.MixedChain425_h31.row88_h31 x ECDSAAdd.p) hrow88.1 v2 mL hframe
  dsimp only at hload
  rw [← houtB2] at hload
  have hcols : ArchivePortAction.endCols true true = ArchivePortAction.startCols false true := by
    unfold ArchivePortAction.endCols ArchivePortAction.startCols; rfl
  rw [← hcols]
  exact hload.2.1

private theorem scratch87_zero_of_record {x : Nat} {b : State}
    (record : W3_ContractsB3.Bridge425Record x 87 b) :
    ∀ q ∈ StairField2V3Seg.scratchT 87 62, (StairField2V3Seg.pullIn b).basis q = false := by
  obtain ⟨rec, frame, agree, -⟩ := record
  obtain ⟨origin, X, Y, ref, ctx, _, _, cutFrame, refAgree⟩ := frame
  intro q hq
  have outside : q ∉ StairPhysicalLayout.futurePayload 87 :=
    of_decide_eq_true (List.mem_filter.mp hq).2
  have facts := StairField2V3RecScratch.recFacts0 q hq
  have same : (StairField2V3Seg.pullIn b).basis q = (StairField2V3Seg.pullIn rec).basis q := by
    change b.basis (StairOuterPlacement.fieldPlace q) = rec.basis (StairOuterPlacement.fieldPlace q)
    apply agree.2
    simp only [StairField2V3Delta.Δv, List.mem_toFinset, List.mem_map]
    rintro ⟨w, hw, eq⟩
    exact outside (StairOuterPlacement.fieldPlace_injective eq ▸ hw)
  rw [same, refAgree q (StairField2V3RecScratch.off_of_not_EP q facts.1)]
  have hz := StairField2V3RecScratch.frame_zero 85 origin ctx X Y (pullState (OB5.sig 511) ref) cutFrame _ facts.2
  simpa only [pullState, OB5.sig_invol 511 (by decide)] using hz

private def pre450DivOpt : Program :=
  unpack425BodyG0 ++ renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' preCore450Div_Opt)

private def A_old_div : Program :=
  renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' portalInvC450_cut23 ++ orient450_cut31)

private def L_arch_div : Program :=
  renameProgram (rowSwapPerm24 87) TailB2.ArchiveSeg88.loadP

private def B_old_div : Program :=
  move12_87_62 ++ renameProgram (rowSwapPerm24 62) (checkpointPrimitives.pack 62)

private def P85_div : Program :=
  e138Placed450 ++ W4_Hosted450Facts.encode85

private theorem hAL_eq_div : A_old_div ++ L_arch_div = renameProgram (rowSwapPerm24 87)
    (renameProgram TailB2.phiSeg87' portalInvC450_cut23 ++ orient450_cut31 ++ TailB2.ArchiveSeg88.loadP) := by
  unfold A_old_div L_arch_div; simp only [renameProgram_app, List.append_assoc]

private theorem hOldSplit_div : oldDiv450Core = (A_old_div ++ L_arch_div) ++ B_old_div := by
  unfold oldDiv450Core A_old_div L_arch_div B_old_div
  simp only [renameProgram_app, List.append_assoc]

private theorem hCoreOptEq_div : preCore450Div_Opt ++ portalInvC450_cut23 = core450FY_Opt_h31 false := by
  unfold preCore450Div_Opt core450FY_Opt_h31; rfl

private theorem hPreAL_eq_div : pre450DivOpt ++ (A_old_div ++ L_arch_div) =
    unpack425BodyG0 ++ renameProgram (rowSwapPerm24 87)
      (renameProgram TailB2.phiSeg87' (core450FY_Opt_h31 false) ++ orient450_cut31 ++ TailB2.ArchiveSeg88.loadP) := by
  unfold pre450DivOpt A_old_div L_arch_div
  rw [← hCoreOptEq_div]
  simp only [renameProgram_app, List.append_assoc]

private theorem hPackAfter_eq_div : N1Div.Arch24.packAfter450_24 = B_old_div ++ e138Placed450 := by
  unfold N1Div.Arch24.packAfter450_24 W4_Bridge450RowShape.packet85Enter e138Placed450 B_old_div; rfl

attribute [local irreducible] pre450DivOpt A_old_div L_arch_div B_old_div P85_div

private theorem pullState_basis_local (f : Wire → Wire) (st : State) (q : Wire) :
    (pullState f st).basis q = st.basis (f q) := rfl

private theorem placedOutput24_eq_local (s : State) (m : List Bool) :
    N1Div.D2A4.placedOutput24 s m =
    pullState rowSwapPerm24C87 (run (renameProgram rowSwapPerm24C87 W4_Bridge450RowShape.nativePrefix) m s) := rfl

private theorem placedOutput24_basis (s : State) (m : List Bool) (q : Wire) :
    (N1Div.D2A4.placedOutput24 s m).basis q =
    (run (renameProgram rowSwapPerm24C87 W4_Bridge450RowShape.nativePrefix) m s).basis (rowSwapPerm24C87 q) := by
  rw [placedOutput24_eq_local, pullState_basis_local]

private theorem div_seg450_local_both (H : DivMainHooks)
    {o s : State} (F : StairConcreteAssembly.EntryFrame s)
    (ag : OddStockLockstep.AgreeOutsideR o s)
    (hR : regValue OddStockLockstep.fieldR o.basis = P1Life.oddWord (F.Y / 2))
    (m84 mPre mCore : List Bool) :
    (∃ m', run newDiv450Core mCore (run pre450DivOpt mPre (StairField2V3Seg.pullIn (run N1D1.divTo84D1 m84 o))) =
      run oldDiv450Core m' (run pre450DivOpt mPre (StairField2V3Seg.pullIn (run N1D1.divTo84D1 m84 o)))) ∧
    (∃ s_out : State,
      (∀ mC, run newDiv450Core mC (run pre450DivOpt mPre (StairField2V3Seg.pullIn (run N1D1.divTo84D1 m84 o))) = s_out) ∧
      (∀ mO, run oldDiv450Core mO (run pre450DivOpt mPre (StairField2V3Seg.pullIn (run N1D1.divTo84D1 m84 o))) = s_out) ∧
      RestState450
        (StairBridgeDomain.realNatState F.x ECDSAAdd.p 450).u
        (StairBridgeDomain.realNatState F.x ECDSAAdd.p 450).v
        (StairBridgeDomain.realSign F.x ECDSAAdd.p 450) s_out.basis) := by
  obtain ⟨a, ha⟩ : ∃ z, run N1D1.divTo84D1 m84 o = z := ⟨_, rfl⟩
  rw [ha]
  obtain ⟨s_in, hs_in⟩ : ∃ z, run pre450DivOpt mPre (StairField2V3Seg.pullIn a) = z := ⟨_, rfl⟩
  rw [hs_in]
  obtain ⟨u_stk, r, fit, rel, frames, record⟩ := H.hRowIn F ag hR m84
  rw [ha] at fit
  obtain ⟨b87, hb87⟩ : ∃ z, run (StairField13V3.cut StairField13V3Clean.eps 4) u_stk s = z := ⟨_, rfl⟩
  rw [hb87] at rel record
  have hPacked : N1SeamADiv.Packed87 (StairField2V3Seg.pullIn a).basis := by
    have hp := N1SeamADiv.packed87_of_divPre_cut410 F ag hR m84
    rw [← N1SeamADiv.divTo84_eq, ha] at hp
    exact hp
  obtain ⟨u425, v425, σ425, hSky425, hRest425, hZero425⟩ := hPacked
  have hRelInner : Shadow20.MergeCut.Rel 62
      (renameProgram (rowSwapPerm24 87)
        (renameProgram TailB2.phiSeg87' (core450FY_Opt_h31 false) ++ orient450_cut31 ++ TailB2.ArchiveSeg88.loadP))
      (renameProgram (rowSwapPerm24 87)
        (renameProgram TailB2.phiSeg87' N1Cuts404.core450FY_A ++ checkpointPrimitives.orient 450 ++
          TailB2.ArchiveSeg88.loadP)) :=
    N1Cuts404.rel395_rename_op _ (rowSwapPerm24 87).injective N1RelC.relInner_div
  have hCoreA_eq : N1Cuts404.core450FY_A =
      Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e4 ++
        (TailB3_h31.coreL450FY_h31.drop 2).flatten := rfl
  -- Key Bridge: for ANY `mL`, `run (A_old_div ++ L_arch_div) mL s_in` equals BOTH
  -- (a) the `core450FY_A` run on `pullIn a` (for `diff5` wire preservation), AND
  -- (b) `run (renameProgram rowSwapPerm24C87 nativePrefix) (joinTapes (ren C87 (unpack 87)) [] m_tail) (pullIn a)`!
  have hBridge : ∀ mL : List Bool, ∃ m_tail : List Bool,
      let m_nat := WindowFieldJourney.joinTapes
        (renameProgram rowSwapPerm24C87 (checkpointPrimitives.unpack 87)) [] m_tail
      run (A_old_div ++ L_arch_div) mL s_in =
        run (renameProgram rowSwapPerm24C87 W4_Bridge450RowShape.nativePrefix) m_nat (StairField2V3Seg.pullIn a) ∧
      run (A_old_div ++ L_arch_div) mL s_in =
        run (unpack425BodyG0 ++ renameProgram (rowSwapPerm24 87)
          (renameProgram TailB2.phiSeg87' N1Cuts404.core450FY_A ++ checkpointPrimitives.orient 450 ++
            TailB2.ArchiveSeg88.loadP)) (WindowFieldJourney.joinTapes pre450DivOpt mPre mL) (StairField2V3Seg.pullIn a) := by
    intro mL
    let tJ := WindowFieldJourney.joinTapes pre450DivOpt mPre mL
    have hStep0 : run (A_old_div ++ L_arch_div) mL s_in =
        run (pre450DivOpt ++ (A_old_div ++ L_arch_div)) tJ (StairField2V3Seg.pullIn a) := by
      rw [← hs_in]; simp only [tJ, WindowFieldJourney.joined]
    have hStep1 : run (pre450DivOpt ++ (A_old_div ++ L_arch_div)) tJ (StairField2V3Seg.pullIn a) =
        run (unpack425BodyG0 ++ renameProgram (rowSwapPerm24 87)
          (renameProgram TailB2.phiSeg87' N1Cuts404.core450FY_A ++ checkpointPrimitives.orient 450 ++
            TailB2.ArchiveSeg88.loadP)) tJ (StairField2V3Seg.pullIn a) := by
      rw [hPreAL_eq_div, run_append unpack425BodyG0, run_append unpack425BodyG0, hRelInner.run_eq]
    let mU := tJ.take (measurementCount unpack425BodyG0)
    let mTail := tJ.drop (measurementCount unpack425BodyG0)
    let P_por := renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' (TailB3.dropCtl 440 (Shadow7.portalP 425)))
    let P_e4 := renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' (Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e4))
    let P_headC := renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87'
      (TailB3.dropCtl 440 (Shadow20.MixedFredCut425.portalC 425) ++
        TailB3.dropCtl 440 (Shadow20.MixedFredCut425.enter15EC Shadow20.MixedWindow425.e4)))
    let P_rest := renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' (TailB3_h31.coreL450FY_h31.drop 2).flatten ++
      checkpointPrimitives.orient 450 ++ TailB2.ArchiveSeg88.loadP)
    let m_e4 := mTail.take (measurementCount P_e4)
    let m_rest := mTail.drop (measurementCount P_e4)
    let m_pe := WindowFieldJourney.joinTapes P_por [] m_e4
    refine ⟨WindowFieldJourney.joinTapes P_headC m_pe m_rest, ?_, hStep0.trans hStep1⟩
    rw [hStep0, hStep1, run_append unpack425BodyG0]
    have hUnp := N1SeamACodec.unpack425BodyG0_eq_stock u425 v425 σ425 hSky425
      (StairField2V3Seg.pullIn a) mU [] hRest425
    rw [hUnp, run_append (renameProgram rowSwapPerm24C87 (checkpointPrimitives.unpack 87))]
    obtain ⟨u87, hu87⟩ : ∃ z, run (renameProgram rowSwapPerm24C87 (checkpointPrimitives.unpack 87))
        (([] : List Bool).take (measurementCount (renameProgram rowSwapPerm24C87 (checkpointPrimitives.unpack 87))))
        (StairField2V3Seg.pullIn a) = z := ⟨_, rfl⟩
    rw [hu87]
    have hu87_zero : u87.basis StairPhysicalLayout.zeroWire = false := by
      rw [← hu87]; exact H.hZeroU87 u425 v425 σ425 hSky425 _ _ hRest425 hZero425
    have hBodySplit : renameProgram (rowSwapPerm24 87)
        (renameProgram TailB2.phiSeg87' N1Cuts404.core450FY_A ++ checkpointPrimitives.orient 450 ++
          TailB2.ArchiveSeg88.loadP) = P_e4 ++ P_rest := by
      rw [hCoreA_eq]; simp only [P_e4, P_rest, renameProgram_app, List.append_assoc]
    have hNatSplit : renameProgram rowSwapPerm24C87 W4_Bridge450RowShape.nativePrefix =
        renameProgram rowSwapPerm24C87 (checkpointPrimitives.unpack 87) ++ (P_headC ++ P_rest) := by
      unfold W4_Bridge450RowShape.nativePrefix W4_NativeBridge450.nativeForward
      simp only [renameProgram_app]
      rw [H.hC87Eq _ H.hAvCore, H.hC87Eq _ H.hAvOri, H.hC87Eq _ H.hAvLoad, H.hCoreSplit]
      simp only [P_headC, P_rest, renameProgram_app, List.append_assoc]
    have hu87_nil : run (renameProgram rowSwapPerm24C87 (checkpointPrimitives.unpack 87)) []
        (StairField2V3Seg.pullIn a) = u87 := by
      rw [← hu87, List.take_nil]
    have hPE : renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87'
          (TailB3.dropCtl 440 (Shadow7.portalP 425) ++ Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e4)) =
        P_por ++ P_e4 := by
      simp only [P_por, P_e4, renameProgram_app]
    rw [hNatSplit, WindowFieldJourney.joined, hu87_nil, WindowFieldJourney.joined, hBodySplit, run_append P_e4]
    have hHeadEq : run P_e4 m_e4 (run P_por (([] : List Bool).drop (measurementCount (renameProgram rowSwapPerm24C87 (checkpointPrimitives.unpack 87)))) u87) =
        run P_headC m_pe u87 := by
      rw [List.drop_nil, ← WindowFieldJourney.joined P_por P_e4 [] m_e4 u87, ← hPE]
      exact H.hDeHead m_pe u87 hu87_zero
    exact congrArg (run P_rest m_rest) hHeadEq
  -- Helper: `stockTape (joinTapes (ren C87 (unpack 87)) [] m_tail)` is constant!
  have hStockTape_const : ∀ m_tail : List Bool,
      W4_Compare450Full.stockTape (WindowFieldJourney.joinTapes
        (renameProgram rowSwapPerm24C87 (checkpointPrimitives.unpack 87)) [] m_tail) =
      W4_Compare450Full.stockTape [] := by
    intro m_tail
    unfold W4_Compare450Full.stockTape WindowFieldJourney.joinTapes
    have hmc : measurementCount (renameProgram rowSwapPerm24C87 (checkpointPrimitives.unpack 87)) =
        measurementCount (checkpointPrimitives.unpack 87) := (renameProgram_counts _ _).2
    rw [hmc]
    have hpfx : ∀ n (xs : List Bool),
        FlagEntry.pfx n (List.take n ([] ++ List.replicate n false) ++ xs) = FlagEntry.pfx n [] := by
      intro n xs
      unfold FlagEntry.pfx
      have h1 : List.take n ([] ++ List.replicate n false) = List.replicate n false := by
        simp [List.take_replicate]
      rw [h1, List.append_assoc, List.take_left' List.length_replicate]
    rw [hpfx]
  have good := StockWalkEndpoints.bounds F.x F.x_pos F.x_lt
  -- Stage 1 tape independence: `∀ mL, run (A_old_div ++ L_arch_div) mL s_in = run (A_old_div ++ L_arch_div) [] s_in`
  obtain ⟨m_tail0, hmNat0, hmA0⟩ := hBridge []
  let m_nat0 := WindowFieldJourney.joinTapes
    (renameProgram rowSwapPerm24C87 (checkpointPrimitives.unpack 87)) [] m_tail0
  obtain ⟨s_post0, hs_post0⟩ : ∃ z, run (A_old_div ++ L_arch_div) [] s_in = z := ⟨_, rfl⟩
  rw [hs_post0] at hmNat0 hmA0
  have hcuF : W4_Lift450Prefix.clippedUnpacked = fun (st : State) (mm : List Bool) =>
      run (checkpointPrimitives.unpack 87) mm
        (StairField2V3SegSpec.zeroHigh (pullState (W3_Walk395.rowSwapPerm 87) st)) := rfl
  have hTransDec : ∀ (s1 s2 : State), s1 = s2 →
      (StairFirstTickV3.Decoded 87 F.x ECDSAAdd.p s1.basis ∧
        (∀ q ∈ TailB2.scrImageE5, s1.basis q = false) ∧
        s1.basis StairPhysicalLayout.zeroWire = false) →
      (StairFirstTickV3.Decoded 87 F.x ECDSAAdd.p s2.basis ∧
        (∀ q ∈ TailB2.scrImageE5, s2.basis q = false) ∧
        s2.basis StairPhysicalLayout.zeroWire = false) := by
    rintro s1 _ rfl h; exact h
  have hPostInd : ∀ mL : List Bool, run (A_old_div ++ L_arch_div) mL s_in = s_post0 := by
    intro mL
    obtain ⟨m_tail, hmNat, -⟩ := hBridge mL
    let m_nat := WindowFieldJourney.joinTapes
      (renameProgram rowSwapPerm24C87 (checkpointPrimitives.unpack 87)) [] m_tail
    obtain ⟨sp, hsp⟩ : ∃ z, run (A_old_div ++ L_arch_div) mL s_in = z := ⟨_, rfl⟩
    rw [hsp] at hmNat ⊢
    have hdec1_24 := N1Div.D2A4.rr_decoded_clipped24 F.x_pos F.x_lt fit rel record m_nat
    have hdec0_24 := N1Div.D2A4.rr_decoded_clipped24 F.x_pos F.x_lt fit rel record m_nat0
    have hcmp1 := N1Div.D2A4.placed_native_prefix24 F.x good (StairField2V3Seg.pullIn a) m_nat hdec1_24
    have hcmp0 := N1Div.D2A4.placed_native_prefix24 F.x good (StairField2V3Seg.pullIn a) m_nat0 hdec0_24
    have hdec1 := hTransDec _ _ (congrFun (congrFun hcuF (StairField2V3Seg.pullIn a)) m_nat).symm
      (W4_ActualBridge450Input.actual_decoded87 F.x_pos F.x_lt fit rel record m_nat)
    have hdec0 := hTransDec _ _ (congrFun (congrFun hcuF (StairField2V3Seg.pullIn a)) m_nat0).symm
      (W4_ActualBridge450Input.actual_decoded87 F.x_pos F.x_lt fit rel record m_nat0)
    have hmask1 := N1D2A3.native_prefix_mask24 fit rel record good m_nat hdec1
    have hmask0 := N1D2A3.native_prefix_mask24 fit rel record good m_nat0 hdec0
    dsimp only at hmask1 hmask0
    rw [← hmNat, hStockTape_const m_tail] at hmask1
    rw [← hmNat0, hStockTape_const m_tail0] at hmask0
    apply State.extensionality
    · have hp1 := congrArg State.phase hmask1
      have hp0 := congrArg State.phase hmask0
      exact hp1.trans hp0.symm
    · funext q
      by_cases hex : q ∈ W4_Bank450Join.extraPorts
      · have hfix := N1Div.D2A4.fixed_archive_ports24 q hex
        have hpq1 : sp.basis q = (N1Div.D2A4.placedOutput24 (StairField2V3Seg.pullIn a) m_nat).basis q := by
          rw [placedOutput24_basis, ← hmNat, hfix]
        have hpq0 : s_post0.basis q = (N1Div.D2A4.placedOutput24 (StairField2V3Seg.pullIn a) m_nat0).basis q := by
          rw [placedOutput24_basis, ← hmNat0, hfix]
        rw [hpq1, hpq0]
        unfold W4_Bank450Join.extraPorts at hex
        rcases Finset.mem_union.mp hex with h86 | h88
        · obtain ⟨i, rfl⟩ := (W4_Bank450Boundary.stored_iff 86 q).mp h86
          rw [(W4_Actual450Packing.native_ports i).1, hcmp1.archive86 i, hcmp0.archive86 i]
        · obtain ⟨i, rfl⟩ := (W4_Bank450Boundary.stored_iff 88 q).mp h88
          rw [(W4_Actual450Packing.native_ports i).2, hcmp1.archive88 i, hcmp0.archive88 i]
      · have hb1 := congrFun (congrArg State.basis hmask1) q
        have hb0 := congrFun (congrArg State.basis hmask0) q
        simp only [WindowFieldMask.mask, if_neg hex] at hb1 hb0
        exact hb1.trans hb0.symm
  -- Precondition 3: `ArchivePortAction.Frame` on `pullState (rowSwapPerm24 87) s_post0`
  have hFramePost : ArchivePortAction.Frame TailB2.ArchiveSeg88.codePorts
      (ArchivePortAction.startCols false true) (Shadow20.MixedChain425_h31.row88_h31 F.x ECDSAAdd.p)
      (pullState (rowSwapPerm24 87) s_post0) := by
    have hdec0_24 := N1Div.D2A4.rr_decoded_clipped24 F.x_pos F.x_lt fit rel record m_nat0
    have hon := N1Div.D2A4.on_clipped24 (StairField2V3Seg.pullIn a) m_nat0 hdec0_24.2.2
    have hfr := frame88_of_legacyForward F.x good
      (N1Div.D2A4.clippedUnpacked24 (StairField2V3Seg.pullIn a) m_nat0)
      (W4_Lift450Prefix.nativeTape m_nat0) hdec0_24.1 hdec0_24.2.1
    intro i
    let w := TailB2.ArchiveSeg88.codePorts i
    by_cases hsame : rowSwap24B 87 w == N1SeamACodec.rowSwap24C87B w
    · have hswEq : rowSwapPerm24 87 w = rowSwapPerm24C87 w := by
        rw [rowSwapPerm24_eqB, N1SeamACodec.rowSwapPerm24C87_eqB]
        exact beq_iff_eq.mp hsame
      have hlt : w < base 4000 :=
        of_decide_eq_true (List.all_eq_true.mp div450_wire_checks.1 i (List.mem_finRange i))
      change s_post0.basis (rowSwapPerm24 87 w) = _
      rw [hswEq]
      have hpo : s_post0.basis (rowSwapPerm24C87 w) =
          (N1Div.D2A4.placedOutput24 (StairField2V3Seg.pullIn a) m_nat0).basis w := by
        rw [placedOutput24_basis, ← hmNat0]
      rw [hpo, hon.2 w hlt]
      exact hfr i
    · have hdiff : i ∈ diff5Idx := List.mem_filter.mpr ⟨List.mem_finRange i, by
        simp only [w, bne_iff_ne]; exact fun e => hsame (beq_iff_eq.mpr e)⟩
      have hinfo := List.all_eq_true.mp div450_wire_checks.2.1 i hdiff
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem] at hinfo
      obtain ⟨⟨⟨⟨hi23, hfix87⟩, hsp⟩, hsw24⟩, hnot425⟩ := hinfo
      have hrhs : (CodecBitSliceVerify.get (ArchivePortAction.startCols false true) i.val).testBit
          (Shadow20.MixedChain425_h31.row88_h31 F.x ECDSAAdd.p) = false := by
        rw [(ArchivePortAction.blank false true i hi23).1]; exact Nat.zero_testBit _
      rw [hrhs]
      have hfix : rowSwapPerm24 87 w = w := by rw [rowSwapPerm24_eqB]; exact hfix87
      change s_post0.basis (rowSwapPerm24 87 w) = false
      rw [hfix, hmA0, run_append unpack425BodyG0]
      have hwMemDm : (StairLoan.maskOf (diff5Idx.map TailB2.ArchiveSeg88.codePorts)).testBit w = true :=
        (StairLoan.testBit_maskOf _ w).trans (decide_eq_true (List.mem_map.mpr ⟨i, hdiff, rfl⟩))
      have hNotBody : w ∉ wires (renameProgram (rowSwapPerm24 87)
          (renameProgram TailB2.phiSeg87' N1Cuts404.core450FY_A ++ checkpointPrimitives.orient 450 ++
            TailB2.ArchiveSeg88.loadP)) := by
        intro hw
        rw [renameProgram_support, Finset.mem_image] at hw
        obtain ⟨u, hu, heq⟩ := hw
        have huw : u = w := (rowSwapPerm24 87).injective (heq.trans hfix.symm)
        subst huw
        rw [hCoreA_eq, renameProgram_app, wires_append, wires_append, wires_append,
            Finset.mem_union, Finset.mem_union, Finset.mem_union] at hu
        rcases hu with ((hE4 | hDrop) | hOri) | hLd
        · rw [renameProgram_support, Finset.mem_image] at hE4
          obtain ⟨v, hv, hveq⟩ := hE4
          have hvDom : v ∈ Shadow10End_h31.e5DomList := by
            have he4 := TailB2_h31.e4_scope_h31.1
            have hflatE4 : TailB2_h31.coreLE4F_h31.flatten =
                Shadow7.portalP 425 ++
                (Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e4 ++
                  (Shadow15End.routed15E Shadow20.MixedWindow425.e4 0 1 ++
                    (Shadow15End.routed15E Shadow20.MixedWindow425.e4 1 14 ++
                      Shadow15End.E4_h31.leaveE4_h31))) := by
              simp only [TailB2_h31.coreLE4F_h31, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
            rw [hflatE4, wires_append, wires_append] at he4
            exact List.mem_toFinset.mp (((Finset.subset_union_left.trans Finset.subset_union_right).trans he4) hv)
          have h := List.all_eq_true.mp div450_wire_checks.2.2.1 v hvDom
          rw [hveq, hwMemDm] at h; exact Bool.noConfusion h
        · have hsub : wires (renameProgram TailB2.phiSeg87' (TailB3_h31.coreL450FY_h31.drop 2).flatten) ⊆
              wires (renameProgram TailB2.phiSeg87' TailB3_h31.core450FY_h31) := by
            rw [H.hCoreSplit, renameProgram_app, wires_append]; exact Finset.subset_union_right
          exact H.hAvCore w (hsub hDrop) hsp
        · exact H.hAvOri w hOri hsp
        · exact H.hAvLoad w hLd hsp
      have hNotS425 : w ∉ N1SeamACodec.sites425BodyG0 := fun hm => by
        have htb : N1SeamACodec.mSites425.testBit w = true := by
          rw [← N1SeamACodec.mask_sites425, StairLoan.testBit_maskOf]; exact decide_eq_true hm
        rw [hnot425] at htb; exact Bool.noConfusion htb
      rw [run_preserves_outside _ _ _ w hNotBody,
          (N1SeamACodec.unpack425BodyG0_spec u425 v425 σ425 hSky425 _ _ hRest425.rest).2.2.2 w hNotS425]
      have hdom := N1Div.D2A4.swap24_domain w hsw24
      exact (N1Div.D2A4.source_agreement24 fit rel w hdom.1 hdom.2.1).trans
        (N1Div.D2A4.swap24_endpoint_clean record w hsw24)
  -- Stage 2: Use `N1D2A3.cut85_24` + `StairField2V3SegSpec.segSpec 87 62` for BOTH `hind` AND `s_out` specs!
  let t85 := WindowFieldJourney.joinTapes e138Placed450 [] []
  have hB_avoids_P85 : ∀ q ∈ wires P85_div, q ∉ wires B_old_div := by
    intro q hq hB
    have hmem : q ∈ b62SitesDiv ++ mv12SitesDiv := by
      unfold B_old_div at hB
      rw [wires_append, Finset.mem_union] at hB
      rcases hB with hmv | hpk
      · have h5 := (Bool.and_eq_true _ _).mp div450_wire_checks.2.2.2.2
        have h := ((Bool.and_eq_true _ _).mp (StairWireCheck.allSites_sound _ _ h5.1 q hmv)).1
        exact List.mem_append_right _ (of_decide_eq_true ((StairLoan.testBit_maskOf _ q).symm.trans h))
      · rw [renameProgram_support, Finset.mem_image] at hpk
        obtain ⟨v, hv, rfl⟩ := hpk
        have hv62 : v ∈ StairPhysicalLayout.rowSites 62 := StairPhysicalPhase.pack_inside 62 (by decide) v hv
        rw [rowSwapPerm24_eqB]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨v, hv62, rfl⟩)
    unfold P85_div at hq
    rw [wires_append, Finset.mem_union] at hq
    rcases hq with hE | hEnc
    · exact mask_avoid_sound div450_wire_checks.2.2.2.1 (List.mem_append_right checkWiresMul hmem) hE
    · exact mask_avoid_sound mul450_wire_checks.2.2.1
        (List.mem_append_right checkWiresMul (List.mem_append_right port88Wires hmem)) hEnc
  have hB_avoids_ry : ∀ q ∈ OddStockLockstep.ryWires, q ∉ wires B_old_div := by
    intro q hry hB
    have h5 := (Bool.and_eq_true _ _).mp div450_wire_checks.2.2.2.2
    have hnot : OddStockLockstep.notRY q = true := by
      unfold B_old_div at hB
      rw [wires_append, Finset.mem_union] at hB
      rcases hB with hmv | hpk
      · exact ((Bool.and_eq_true _ _).mp (StairWireCheck.allSites_sound _ _ h5.1 q hmv)).2
      · rw [renameProgram_support, Finset.mem_image] at hpk
        obtain ⟨v, hv, rfl⟩ := hpk
        have hv62 : v ∈ StairPhysicalLayout.rowSites 62 := StairPhysicalPhase.pack_inside 62 (by decide) v hv
        rw [rowSwapPerm24_eqB]
        exact List.all_eq_true.mp h5.2 _ (List.mem_map.mpr ⟨v, hv62, rfl⟩)
    exact (OddStockLockstep.notRY_iff q).mp hnot hry
  -- Extract `origin` with `TraceOK F.x origin` from `record` for `segSpec 87 62`!
  have hStockSeg : ∀ n : List Bool,
      let u' := run (W3_ContractsB3.bridge425Stock true) n (StairField2V3Seg.pullIn b87)
      u'.phase = (StairField2V3Seg.pullIn b87).phase ∧
      (∀ r, r ∉ StairPhysicalLayout.futurePayload 87 → r ∉ StairField2V3Seg.scratchT 87 62 →
        u'.basis r = (StairField2V3Seg.pullIn b87).basis r) ∧
      (∀ r ∈ StairField2V3Seg.scratchT 87 62, u'.basis r = false) ∧
      (∀ r ∈ StairPhysicalLayout.futurePayload 62, u'.basis r = StairField2V3Seg.cmpBits 62 F.x r) ∧
      (∀ r ∈ StairPhysicalLayout.futurePayload 87, r ∉ StairPhysicalLayout.futurePayload 62 →
        ∃ bVal : Bool, ∀ n2, (run (W3_ContractsB3.bridge425Stock true) n2 (StairField2V3Seg.pullIn b87)).basis r = bVal) := by
    have hscr87 := scratch87_zero_of_record record
    obtain ⟨rec0, frame0, _, _, _, cmp87⟩ := record
    obtain ⟨origin, _, _, _, _, _, htr, _, _⟩ := frame0
    have hpay87 : ∀ q ∈ StairPhysicalLayout.futurePayload 87,
        (StairField2V3Seg.pullIn b87).basis q = StairField2V3Seg.cmpBits 87 F.x q :=
      fun q hq => (cmp87 q hq).2
    intro n
    have hsp := StairField2V3SegSpec.segSpec 87 62 (by decide) F.x origin htr (StairField2V3Seg.pullIn b87) hpay87 hscr87 n
    have hPeq : W3_ContractsB3.bridge425Stock true =
        StairSchedule.forwardSegment StairV3Primitives.primitives 87 62 (StairPhysicalLayout.startFor 87) (StairPhysicalLayout.startFor 62) := by
      unfold W3_ContractsB3.bridge425Stock; rfl
    rw [hPeq]
    refine ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, fun r hr hnf => ⟨StairField2V3Seg.recVal origin r, fun n2 => ?_⟩⟩
    exact (StairField2V3SegSpec.segSpec 87 62 (by decide) F.x origin htr (StairField2V3Seg.pullIn b87) hpay87 hscr87 n2).2.2.2.2 r hr hnf
  have hStockInd : ∀ n1 n2 : List Bool,
      run (W3_ContractsB3.bridge425Stock true) n1 (StairField2V3Seg.pullIn b87) =
      run (W3_ContractsB3.bridge425Stock true) n2 (StairField2V3Seg.pullIn b87) := by
    intro n1 n2
    have h1 := hStockSeg n1
    have h2 := hStockSeg n2
    apply State.extensionality
    · exact h1.1.trans h2.1.symm
    · funext q
      by_cases hsc : q ∈ StairField2V3Seg.scratchT 87 62
      · exact (h1.2.2.1 q hsc).trans (h2.2.2.1 q hsc).symm
      · by_cases hfp62 : q ∈ StairPhysicalLayout.futurePayload 62
        · exact (h1.2.2.2.1 q hfp62).trans (h2.2.2.2.1 q hfp62).symm
        · by_cases hfp87 : q ∈ StairPhysicalLayout.futurePayload 87
          · obtain ⟨bv, hbv⟩ := h1.2.2.2.2 q hfp87 hfp62
            exact (hbv n1).trans (hbv n2).symm
          · exact (h1.2.1 q hfp87 hsc).trans (h2.2.1 q hfp87 hsc).symm
  -- Apply `cut85_24` for any `mB : List Bool`!
  have hCut85 : ∀ mB : List Bool, ∃ (n : List Bool) (next : State),
      WindowFieldMask.Fits (ExteriorPorts.fieldRows (StockRowVector.rows F.x ECDSAAdd.p))
        (W3_ContractsB3.lateRowsCode true)
        (WindowFieldMask.mask W4_Bank450Join.extraPorts (StairField2V3Seg.pullIn next)
          (run P85_div t85 (run B_old_div mB s_post0)))
        (StairField2V3Seg.pullIn next) ∧
      OddStockLockstep.OddRel P1Life.oddWord P1Life.oddWord next
        (run (StairField13V3.cut StairField13V3Clean.eps 5)
          (WindowFieldJourney.joinTapes (StairField13V3.cut StairField13V3Clean.eps 4) u_stk n) s) ∧
      (∀ q ∈ W4_Bank450Join.extraPorts, (run P85_div t85 (run B_old_div mB s_post0)).basis q = s_post0.basis q) := by
    intro mB
    let packing := WindowFieldJourney.joinTapes B_old_div mB []
    have hNewEq : run N1Div.Arch24.encode85_24 [] (run N1Div.Arch24.packAfter450_24 packing s_post0) =
        run P85_div t85 (run B_old_div mB s_post0) := by
      have henc : N1Div.Arch24.encode85_24 = W4_Hosted450Facts.encode85 := N1D2A3.encode85_24_eq
      rw [hPackAfter_eq_div, henc, WindowFieldJourney.joined]
      unfold P85_div
      simp only [t85, WindowFieldJourney.joined]
    have hcut := N1D2A3.cut85_24 F _ _ a r u_stk m_nat0 packing [] fit frames (hb87 ▸ rel)
    dsimp only at hcut
    rw [← hmNat0, hNewEq] at hcut
    obtain ⟨n, next, hfit, hodd, -⟩ := hcut
    have hdec0 := hTransDec _ _ (congrFun (congrFun hcuF (StairField2V3Seg.pullIn a)) m_nat0).symm
      (W4_ActualBridge450Input.actual_decoded87 F.x_pos F.x_lt fit rel record m_nat0)
    have hencM := N1D2A3.encoded_prefix_matches24 fit rel record good m_nat0 packing [] hdec0
    dsimp only at hencM
    rw [← hmNat0, hNewEq] at hencM
    refine ⟨n, next, hfit, hodd, fun q hex => ?_⟩
    have hb := congrFun (congrArg State.basis hencM) q
    simpa only [WindowFieldMask.mask, if_pos hex] using hb
  -- Prove `hind : ∀ m0, run oldDiv450Core m0 s_in = run oldDiv450Core [] s_in`
  have hBind : ∀ mB : List Bool, run B_old_div mB s_post0 = run B_old_div [] s_post0 := by
    intro mB
    obtain ⟨sB, hsB⟩ : ∃ z, run B_old_div mB s_post0 = z := ⟨_, rfl⟩
    obtain ⟨s0, hs0⟩ : ∃ z, run B_old_div [] s_post0 = z := ⟨_, rfl⟩
    rw [hsB, hs0]
    obtain ⟨n1, next1, hfit1, hodd1, hex1⟩ := hCut85 mB
    obtain ⟨n0, next0, hfit0, hodd0, hex0⟩ := hCut85 []
    rw [hsB] at hfit1 hex1
    rw [hs0] at hfit0 hex0
    have hCut5_eq : ∀ n, StairField2V3Seg.pullIn
        (run (StairField13V3.cut StairField13V3Clean.eps 5)
          (WindowFieldJourney.joinTapes (StairField13V3.cut StairField13V3Clean.eps 4) u_stk n) s) =
        run (W3_ContractsB3.bridge425Stock true) n (StairField2V3Seg.pullIn b87) := fun n => by
      rw [W3_ContractsB3.bridge425DivisionCut, WindowFieldJourney.joined, hb87, StairField2V3RecScratch.pullIn_liftF]
    have hAgreeP85 : ∀ q ∈ wires P85_div, sB.basis q = s0.basis q := fun q hq => by
      rw [← hsB, ← hs0, run_preserves_outside B_old_div mB s_post0 q (hB_avoids_P85 q hq),
          run_preserves_outside B_old_div [] s_post0 q (hB_avoids_P85 q hq)]
    have hLoc := Arithmetic.run_local_increment P85_div sB s0 t85 hAgreeP85
    have hPhNew : (run P85_div t85 sB).phase = (run P85_div t85 s0).phase := by
      have hp1 : (run P85_div t85 sB).phase = (StairField2V3Seg.pullIn next1).phase := hfit1.phase
      have hp0 : (run P85_div t85 s0).phase = (StairField2V3Seg.pullIn next0).phase := hfit0.phase
      rw [hp1, hp0]
      have h1 := (OddStockLockstep.pullIn_agreeRY hodd1.1).1
      have h0 := (OddStockLockstep.pullIn_agreeRY hodd0.1).1
      rw [h1, h0, hCut5_eq n1, hCut5_eq n0, hStockInd n1 n0]
    apply State.extensionality
    · have hph := hLoc.1
      rw [hPhNew] at hph
      have hxor : ∀ (a b c : Bool), (a ^^ b) = (a ^^ c) → b = c := by decide
      exact hxor _ _ _ hph
    · funext q
      by_cases hwp : q ∈ wires P85_div
      · exact hAgreeP85 q hwp
      · by_cases hry : q ∈ OddStockLockstep.ryWires
        · rw [← hsB, ← hs0, run_preserves_outside B_old_div mB s_post0 q (hB_avoids_ry q hry),
              run_preserves_outside B_old_div [] s_post0 q (hB_avoids_ry q hry)]
        · rw [← run_preserves_outside P85_div t85 sB q hwp, ← run_preserves_outside P85_div t85 s0 q hwp]
          by_cases hex : q ∈ W4_Bank450Join.extraPorts
          · exact (hex1 q hex).trans (hex0 q hex).symm
          · have hm1 : (WindowFieldMask.mask W4_Bank450Join.extraPorts (StairField2V3Seg.pullIn next1)
                (run P85_div t85 sB)).basis q = (run P85_div t85 sB).basis q := by
              simp only [WindowFieldMask.mask, if_neg hex]
            have hm0 : (WindowFieldMask.mask W4_Bank450Join.extraPorts (StairField2V3Seg.pullIn next0)
                (run P85_div t85 s0)).basis q = (run P85_div t85 s0).basis q := by
              simp only [WindowFieldMask.mask, if_neg hex]
            rw [← hm1, ← hm0]
            by_cases hbk : q ∈ WindowFieldMask.allBanks
            · unfold WindowFieldMask.allBanks at hbk
              rw [Finset.mem_biUnion] at hbk
              obtain ⟨j, hj, hqbj⟩ := hbk
              unfold WindowFieldMask.bank at hqbj
              rw [Finset.mem_image] at hqbj
              obtain ⟨k, hk, rfl⟩ := hqbj
              exact (hfit1.bytes j hj k hk).trans (hfit0.bytes j hj k hk).symm
            · rw [hfit1.outside q hbk, hfit0.outside q hbk,
                  (OddStockLockstep.pullIn_agreeRY hodd1.1).2 q hry,
                  (OddStockLockstep.pullIn_agreeRY hodd0.1).2 q hry,
                  hCut5_eq n1, hCut5_eq n0, hStockInd n1 n0]
  have hind : ∀ m0, run oldDiv450Core m0 s_in = run oldDiv450Core [] s_in := fun m0 => by
    rw [hOldSplit_div, run_append (A_old_div ++ L_arch_div), run_append (A_old_div ++ L_arch_div), hPostInd, hPostInd, List.drop_nil]
    exact hBind _
  -- Preconditions 1 & 2 on `s_out := run oldDiv450Core [] s_in = run B_old_div [] s_post0`
  obtain ⟨s_out, hs_out⟩ : ∃ z, run oldDiv450Core [] s_in = z := ⟨_, rfl⟩
  have hs_out_B : s_out = run B_old_div [] s_post0 := by
    rw [← hs_out, hOldSplit_div, run_append (A_old_div ++ L_arch_div), List.take_nil, List.drop_nil, hs_post0]
  obtain ⟨n0, next0, hfit0, hodd0, -⟩ := hCut85 []
  rw [← hs_out_B] at hfit0
  obtain ⟨b62, hb62⟩ : ∃ z, run (StairField13V3.cut StairField13V3Clean.eps 5)
      (WindowFieldJourney.joinTapes (StairField13V3.cut StairField13V3Clean.eps 4) u_stk n0) s = z := ⟨_, rfl⟩
  rw [hb62] at hodd0
  have hb62_pull : StairField2V3Seg.pullIn b62 = run (W3_ContractsB3.bridge425Stock true) n0 (StairField2V3Seg.pullIn b87) := by
    rw [← hb62, W3_ContractsB3.bridge425DivisionCut, WindowFieldJourney.joined, hb87, StairField2V3RecScratch.pullIn_liftF]
  have hstock62 : W3_ContractsB3.Bridge425Record F.x 62 b62 := by
    rw [← hb62]
    obtain ⟨rec, fr, ag', cv, -⟩ := W3_ContractsB3.divStockPin5 F
      (WindowFieldJourney.joinTapes (StairField13V3.cut StairField13V3Clean.eps 4) u_stk n0)
    exact ⟨rec, fr, ag', cv⟩
  have hOutEqB62 : ∀ q ∈ checkWiresMul, s_out.basis q = (StairField2V3Seg.pullIn b62).basis q := by
    intro q hq
    have hNotE138 : q ∉ wires e138Placed450 :=
      mask_avoid_sound div450_wire_checks.2.2.2.1 (List.mem_append_left (b62SitesDiv ++ mv12SitesDiv) hq)
    have hNotEnc85 : q ∉ wires W4_Hosted450Facts.encode85 :=
      mask_avoid_sound mul450_wire_checks.2.2.1 (List.mem_append_left _ hq)
    have hNotP85 : q ∉ wires P85_div := by
      intro hp
      unfold P85_div at hp
      rw [wires_append, Finset.mem_union] at hp
      rcases hp with h | h
      · exact hNotE138 h
      · exact hNotEnc85 h
    have hnb : q ∉ WindowFieldMask.allBanks := fun hb =>
      not_mem_of_mask_and_zero mul450_wire_checks.1 hq
        (List.mem_append_left _ (W4_Bank450Join.archives_lit ▸ (ExteriorPorts.whole_iff q).mp hb))
    have hnex : q ∉ W4_Bank450Join.extraPorts := fun hex => by
      have hm : q ∈ extraPortsList := by
        unfold W4_Bank450Join.extraPorts at hex
        rcases Finset.mem_union.mp hex with h86 | h88
        · obtain ⟨i, rfl⟩ := (W4_Bank450Boundary.stored_iff 86 q).mp h86
          exact List.mem_append_left _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
        · obtain ⟨i, rfl⟩ := (W4_Bank450Boundary.stored_iff 88 q).mp h88
          exact List.mem_append_right _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
      exact not_mem_of_mask_and_zero mul450_wire_checks.1 hq (List.mem_append_right _ hm)
    have hnry : q ∉ OddStockLockstep.ryWires :=
      (OddStockLockstep.notRY_iff q).mp (List.all_eq_true.mp mul450_wire_checks.2.1 q hq)
    have hfitOut := hfit0.outside q hnb
    simp only [WindowFieldMask.mask, if_neg hnex] at hfitOut
    rw [← run_preserves_outside P85_div t85 s_out q hNotP85, hfitOut,
        (OddStockLockstep.pullIn_agreeRY hodd0.1).2 q hnry]
  have hs1 : ∀ r ∈ StairPhysicalLayout.futurePayload 62,
      (StairField2V3Seg.pullIn b62).basis r = StairField2V3Seg.cmpBits 62 F.x r := by
    rw [hb62_pull]; exact (hStockSeg n0).2.2.2.1
  have hs3 : ∀ r ∈ StairField2V3Seg.scratchT 87 62,
      (StairField2V3Seg.pullIn b62).basis r = false := by
    rw [hb62_pull]; exact (hStockSeg n0).2.2.1
  have hRestOut : RestState450Full
      (StairBridgeDomain.realNatState F.x ECDSAAdd.p 450).u
      (StairBridgeDomain.realNatState F.x ECDSAAdd.p 450).v
      (StairBridgeDomain.realSign F.x ECDSAAdd.p 450)
      s_out.basis :=
    restState450Full_of_stock62 F.x_pos F.x_lt hstock62 hs1 hs3
      (fun q hq => hOutEqB62 q (List.mem_append_left _ hq))
  have hCleanOut : ∀ q ∈ stash87 ++ move12Dst87, s_out.basis q = false := by
    intro q hq
    have hqMul : q ∈ extraCleanWiresMul := List.mem_append_left _ hq
    rw [hOutEqB62 q (List.mem_append_right _ hqMul)]
    have hall := List.all_eq_true.mp mul450_wire_checks.2.2.2.2.2 q hqMul
    simp only [Bool.or_eq_true] at hall
    rcases hall with hep | hsc
    · exact zero_of_endpointCheck62M hstock62 hep
    · exact hs3 q (of_decide_eq_true ((StairLoan.testBit_maskOf _ q).symm.trans hsc))
  -- Apply `div450_core_eq`!
  have hCond :
      RestState450Full
        (StairBridgeDomain.realNatState F.x ECDSAAdd.p 450).u
        (StairBridgeDomain.realNatState F.x ECDSAAdd.p 450).v
        (StairBridgeDomain.realSign F.x ECDSAAdd.p 450) s_out.basis ∧
      (∀ q ∈ stash87 ++ move12Dst87, s_out.basis q = false) ∧
      ArchivePortAction.Frame TailB2.ArchiveSeg88.codePorts (ArchivePortAction.startCols false true)
        (Shadow20.MixedChain425_h31.row88_h31 F.x ECDSAAdd.p)
        (pullState (rowSwapPerm24 87) (run (A_old_div ++ L_arch_div) [] s_in)) := by
    rw [hs_post0]
    exact ⟨hRestOut, hCleanOut, hFramePost⟩
  have hCoreAll : ∀ mC, ∃ m', run newDiv450Core mC s_in = run oldDiv450Core m' s_in := fun mC =>
    div450_core_eq
      (StairBridgeDomain.realNatState F.x ECDSAAdd.p 450).u
      (StairBridgeDomain.realNatState F.x ECDSAAdd.p 450).v
      (StairBridgeDomain.realSign F.x ECDSAAdd.p 450)
      (skywalkAny450 F.x F.x_pos F.x_lt)
      (Shadow20.MixedChain425_h31.row88_h31 F.x ECDSAAdd.p)
      (Shadow20.MixedChain425_h31.key88_h31_saved F.x good).1
      s_in mC hind
      (by
        dsimp only
        rw [← hAL_eq_div, hs_out]
        exact hCond)
  refine ⟨hCoreAll mCore, s_out, fun mC => ?_, fun mO => (hind mO).trans hs_out, hRestOut.rest⟩
  obtain ⟨m', hm'⟩ := hCoreAll mC
  exact (hm'.trans (hind m')).trans hs_out

private theorem div_seg450_local_eq (H : DivMainHooks)
    {o s : State} (F : StairConcreteAssembly.EntryFrame s)
    (ag : OddStockLockstep.AgreeOutsideR o s)
    (hR : regValue OddStockLockstep.fieldR o.basis = P1Life.oddWord (F.Y / 2))
    (m84 mPre mCore : List Bool) :
    ∃ m', run newDiv450Core mCore (run pre450DivOpt mPre (StairField2V3Seg.pullIn (run N1D1.divTo84D1 m84 o))) =
      run oldDiv450Core m' (run pre450DivOpt mPre (StairField2V3Seg.pullIn (run N1D1.divTo84D1 m84 o))) :=
  (div_seg450_local_both H F ag hR m84 mPre mCore).1

theorem div_seg450_local_out_spec (H : DivMainHooks)
    {o s : State} (F : StairConcreteAssembly.EntryFrame s)
    (ag : OddStockLockstep.AgreeOutsideR o s)
    (hR : regValue OddStockLockstep.fieldR o.basis = P1Life.oddWord (F.Y / 2))
    (m84 mPre : List Bool) :
    ∃ s_out : State,
      (∀ mC, run newDiv450Core mC (run pre450DivOpt mPre (StairField2V3Seg.pullIn (run N1D1.divTo84D1 m84 o))) = s_out) ∧
      (∀ mO, run oldDiv450Core mO (run pre450DivOpt mPre (StairField2V3Seg.pullIn (run N1D1.divTo84D1 m84 o))) = s_out) ∧
      RestState450
        (StairBridgeDomain.realNatState F.x ECDSAAdd.p 450).u
        (StairBridgeDomain.realNatState F.x ECDSAAdd.p 450).v
        (StairBridgeDomain.realSign F.x ECDSAAdd.p 450) s_out.basis :=
  (div_seg450_local_both H F ag hR m84 mPre []).2

private theorem divTo90PC_Codec450_to_V1a (H : DivMainHooks)
    {o s : State} (F : StairConcreteAssembly.EntryFrame s)
    (ag : OddStockLockstep.AgreeOutsideR o s)
    (hR : regValue OddStockLockstep.fieldR o.basis = P1Life.oddWord (F.Y / 2))
    (m : List Bool) :
    ∃ m', run divTo90PC_Codec450 m o = run N1KDPackCut.divTo90V1a m' o := by
  -- Step 4a: `divTo90PC_Codec450` → `divTo90V1a_Codec450` (Row 82 PackCut)
  have hSplitPC : divTo90PC_Codec450 = N1KDPackCut.divPre_Opt ++
      (StairField2V3Entry.liftF N1KDPruned.cutRow410Div_PCOnly ++
        (StairField2V3Entry.liftF (archiveSeg450Ext24Div_Codec450_Opt ++ N1Div.Div2.packets24) ++
          StairField2V3Entry.liftF (W4_Q1518_Walk380.signBracketPay (W4_Q1518_Walk380.signPayUpTo 89)))) := by
    unfold divTo90PC_Codec450 N1KDPackCut.divTo90Of N1KDPackCut.divPre_Opt
    simp only [StairField13V3Clean.liftF_append, List.append_assoc]
  have hSplitV1aC : divTo90V1a_Codec450 = N1KDPackCut.divPre_Opt ++
      (StairField2V3Entry.liftF cutRow410Div_Opt ++
        (StairField2V3Entry.liftF (archiveSeg450Ext24Div_Codec450_Opt ++ N1Div.Div2.packets24) ++
          StairField2V3Entry.liftF (W4_Q1518_Walk380.signBracketPay (W4_Q1518_Walk380.signPayUpTo 89)))) := by
    unfold divTo90V1a_Codec450 N1KDPackCut.divTo90Of N1KDPackCut.divPre_Opt
    simp only [StairField13V3Clean.liftF_append, List.append_assoc]
  obtain ⟨m1, hm1⟩ : ∃ m1, run divTo90PC_Codec450 m o = run divTo90V1a_Codec450 m1 o := by
    rw [hSplitPC, hSplitV1aC]
    refine N1SeamACodec.runEq_mid N1KDPackCut.divPre_Opt N1KDPruned.cutRow410Div_PCOnly cutRow410Div_Opt _ m o (fun t => ?_)
    rw [H.hRelPre.run_eq]
    exact H.hRow82 F ag hR m t
  -- Step 4b: `divTo90V1a_Codec450` → `N1KDPackCut.divTo90V1a` (`newDiv450Core` → `oldDiv450Core`)
  let suf450 := StairField2V3Entry.liftF (e138Placed450 ++ N1Div.Div2.packets24 ++
    W4_Q1518_Walk380.signBracketPay (W4_Q1518_Walk380.signPayUpTo 89))
  have hArchOld : archiveSeg450Ext24Div_Opt_h31 false = pre450DivOpt ++ oldDiv450Core ++ e138Placed450 := by
    unfold archiveSeg450Ext24Div_Opt_h31 oldDiv450Core e138Placed450 pre450DivOpt
    rw [← hCoreOptEq_div]
    simp only [Bool.false_eq_true, ↓reduceIte, renameProgram_app, List.append_assoc]
  have hSplitNew : divTo90V1a_Codec450 =
      (N1KDPackCut.divPre_Opt ++ StairField2V3Entry.liftF cutRow410Div_Opt ++ StairField2V3Entry.liftF pre450DivOpt) ++
        (StairField2V3Entry.liftF newDiv450Core ++ suf450) := by
    unfold divTo90V1a_Codec450 N1KDPackCut.divTo90Of N1KDPackCut.divPre_Opt archiveSeg450Ext24Div_Codec450_Opt pre450DivOpt
    dsimp only [suf450]
    simp only [StairField13V3Clean.liftF_append, List.append_assoc]
  have hSplitOld : N1KDPackCut.divTo90V1a =
      (N1KDPackCut.divPre_Opt ++ StairField2V3Entry.liftF cutRow410Div_Opt ++ StairField2V3Entry.liftF pre450DivOpt) ++
        (StairField2V3Entry.liftF oldDiv450Core ++ suf450) := by
    unfold N1KDPackCut.divTo90V1a N1KDPackCut.divTo90Of N1KDPackCut.divPre_Opt
    rw [hArchOld]
    dsimp only [suf450]
    simp only [StairField13V3Clean.liftF_append, List.append_assoc]
  obtain ⟨m2, hm2⟩ : ∃ m2, run divTo90V1a_Codec450 m1 o = run N1KDPackCut.divTo90V1a m2 o := by
    rw [hSplitNew, hSplitOld]
    refine N1SeamACodec.runEq_mid
      (N1KDPackCut.divPre_Opt ++ StairField2V3Entry.liftF cutRow410Div_Opt ++ StairField2V3Entry.liftF pre450DivOpt)
      newDiv450Core oldDiv450Core suf450 m1 o (fun mCore => ?_)
    -- Convert `divPre_Opt ++ liftF cutRow410Div_Opt` to `N1D1.divTo84D1` on some tape `m84`!
    let m12 := m1.take (measurementCount (N1KDPackCut.divPre_Opt ++ StairField2V3Entry.liftF cutRow410Div_Opt ++ StairField2V3Entry.liftF pre450DivOpt))
    let m84_opt := m12.take (measurementCount (N1KDPackCut.divPre_Opt ++ StairField2V3Entry.liftF cutRow410Div_Opt))
    let mPre := m12.drop (measurementCount (N1KDPackCut.divPre_Opt ++ StairField2V3Entry.liftF cutRow410Div_Opt))
    let m0 := m84_opt.take (measurementCount N1KDPackCut.divPre_Opt)
    let t410 := m84_opt.drop (measurementCount N1KDPackCut.divPre_Opt)
    have hDX : N1SeamADiv.DXStockSpec :=
      N1SeamADiv.dxStockSpec_of N1SeamADivCore.dxSeamCore_proved N1SeamADivDisch.dxStockDischarge_proved
    obtain ⟨t410', ht410'⟩ := N1SeamADiv.dx_seg_on_divPre_of hDX F ag hR m0 t410
    obtain ⟨m0', hm0_len, hm0_run⟩ := N1SeamACodec.run_fit N1SeamADiv.divPre m0 o
    have h84Eq : StairField2V3Seg.pullIn
        (run (N1KDPackCut.divPre_Opt ++ StairField2V3Entry.liftF cutRow410Div_Opt ++ StairField2V3Entry.liftF pre450DivOpt) m1 o) =
        run pre450DivOpt mPre (StairField2V3Seg.pullIn (run N1D1.divTo84D1 (m0' ++ t410') o)) := by
      rw [← run_take, run_append (N1KDPackCut.divPre_Opt ++ StairField2V3Entry.liftF cutRow410Div_Opt),
          StairField2V3RecScratch.pullIn_liftF,
          run_append N1KDPackCut.divPre_Opt, StairField2V3RecScratch.pullIn_liftF,
          H.hRelPre.run_eq, ht410', N1SeamADiv.divTo84_eq, run_append N1SeamADiv.divPre,
          show (m0' ++ t410').take (measurementCount N1SeamADiv.divPre) = m0' by rw [← hm0_len, List.take_left],
          show (m0' ++ t410').drop (measurementCount N1SeamADiv.divPre) = t410' by rw [← hm0_len, List.drop_left],
          hm0_run, StairField2V3RecScratch.pullIn_liftF]
    rw [h84Eq]
    exact div_seg450_local_eq H F ag hR (m0' ++ t410') mPre mCore
  exact ⟨m2, hm1.trans hm2⟩

private theorem run_head_step_local (Pre1 Pre2 Post1 Post2 Tail : Program) (o : State) (m : List Bool)
    (hPre : ∀ m1, ∃ m1', run Pre1 m1 o = run Pre2 m1' o)
    (hPost : ∀ m1 m2, ∃ m2', run Post1 m2 (run Pre2 m1 o) = run Post2 m2' (run Pre2 m1 o)) :
    ∃ m', run ((Pre1 ++ Post1) ++ Tail) m o = run ((Pre2 ++ Post2) ++ Tail) m' o := by
  let m12 := m.take (measurementCount (Pre1 ++ Post1))
  let m3 := m.drop (measurementCount (Pre1 ++ Post1))
  let m1 := m12.take (measurementCount Pre1)
  let m2 := m12.drop (measurementCount Pre1)
  rcases hPre m1 with ⟨m1', hm1'⟩
  rcases hPost m1' m2 with ⟨m2', hm2'⟩
  refine ⟨WindowFieldJourney.joinTapes (Pre2 ++ Post2) (WindowFieldJourney.joinTapes Pre2 m1' m2') m3, ?_⟩
  rw [run_append (Pre1 ++ Post1), run_append Pre1, WindowFieldJourney.joined, WindowFieldJourney.joined, hm1', hm2']

private theorem divRawPC_Codec450_to_V1a (H : DivMainHooks) :
    N1Skel.HeadRunEq divRawPC_Codec450 (N1Skel.divRawN1 N1Skel.VS) := by
  intro o s F ag hR m
  have h1 : divRawPC_Codec450 = (divTo90PC_Codec450 ++ N1KDPackCut.post90_PC) ++ N1KDPackCut.divTail := by
    have hHead : N1KDPruned.divHeadOf walkTrue380F_Opt entryFieldHosted_Codec450_PC =
        divTo90PC_Codec450 ++ N1KDPackCut.post90_PC := by
      have hbor : ∀ P : Program,
          StairSchedule.fieldRename (renameProgram Prefix1590.borrow P) = StairField2V3Entry.liftF P :=
        fun _ => rfl
      unfold N1KDPruned.divHeadOf entryFieldHosted_Codec450_PC entryTailPrefix_Codec450_PC entryLowSuffix_Stack
      simp only [archivePacketsExt24F, fieldRename_app, hbor, StairField13V3Clean.liftF_append, List.append_assoc]
      unfold divTo90PC_Codec450 N1KDPackCut.divTo90Of N1Div.Div2.packets24 N1KDPackCut.post90_PC
        N1KDPackCut.row100Tail_PC N1KDPackCut.postRow100Div N1KDPackCut.upperDivision24_PC
        N1Ends24.divisionEndpoint24' W3_ContractsB3.divisionEndTail W3_ContractsB3.divisionEndClear
        StairPacket.ExteriorDivPieces.post
      simp only [StairField13V3Clean.liftF_append, List.append_assoc]
    unfold divRawPC_Codec450
    have ht : N1KDPruned.divTail = N1KDPackCut.divTail := by
      unfold N1KDPruned.divTail N1KDPackCut.divTail; rfl
    rw [hHead, ht]
  have h2 : N1Skel.divRawN1 N1Skel.VS = (N1KDPackCut.divTo90V1a ++ N1KDPackCut.post90_V0) ++ N1KDPackCut.divTail := by
    have hv : N1Skel.divRawN1 N1Skel.VS = N1KDPackCut.divRawV1a := by
      unfold N1KDPackCut.divRawV1a N1KDPackCut.divHeadV1a N1KDPackCut.divHeadOf N1KDPackCut.divTail
        N1Skel.divRawN1 N1Skel.divHeadN1 N1Skel.divHeadOf N1Skel.divTail N1Skel.walkT380F N1Skel.VS
      rfl
    rw [hv]
    unfold N1KDPackCut.divRawV1a
    rw [N1KDPackCut.divHeadV1a_split_90]
  rw [h1, h2]
  exact run_head_step_local divTo90PC_Codec450 N1KDPackCut.divTo90V1a
    N1KDPackCut.post90_PC N1KDPackCut.post90_V0 N1KDPackCut.divTail o m
    (fun m1 => divTo90PC_Codec450_to_V1a H F ag hR m1)
    (fun m1 m2 => by
      rcases N1KDPackCut.seamTo90_proved F ag hR m1 with ⟨m1', e⟩
      rw [e]
      exact N1KDPackCut.post90_PC_step F ag hR m1' m2)

theorem divRunEq_Codec450 (H : DivMainHooks) :
    N1Skel.HeadRunEq divRawCodec450 (N1Skel.divRawN1 N1Skel.VS) := by
  have h1 : N1Skel.HeadRunEq divRawCodec450 divRawNoRS_Codec450 :=
    N1KDd.headRunEq_of_sim (divRawCodec450_sim_noRS H)
  have h2 : N1Skel.HeadRunEq divRawNoRS_Codec450 divRawPC_PD_Codec450 :=
    fun _ _ _ m => ⟨m, divRawNoRS_Codec450_run_eq H m _⟩
  have h3 : N1Skel.HeadRunEq divRawPC_PD_Codec450 divRawPC_Codec450 :=
    fun F ag hR m => ⟨m, divRawPC_PD_Codec450_run_eq F ag hR m⟩
  have h4 : N1Skel.HeadRunEq divRawPC_Codec450 (N1Skel.divRawN1 N1Skel.VS) :=
    divRawPC_Codec450_to_V1a H
  intro o s F ag hR m
  obtain ⟨m1, e1⟩ := h1 F ag hR m
  obtain ⟨m2, e2⟩ := h2 F ag hR m1
  obtain ⟨m3, e3⟩ := h3 F ag hR m2
  obtain ⟨m4, e4⟩ := h4 F ag hR m3
  exact ⟨m4, ((e1.trans e2).trans e3).trans e4⟩

/-! ## 6. Stage 2.4: Final Certificate (`certificateCodec450`, `T = 2,022,526`, Score `3,070,194,468`) -/

theorem divisionKernelCodec450 (H : DivMainHooks) :
    SqOddContract.EntryCorrectOddNC divRawCodec450 :=
  N1Skel.entryCorrect_of_runEq (divRunEq_Codec450 H) N1Skel.divisionKernelN1

theorem multiplicationKernelCodec450
    (hUnl : N1KDd.Sim (renameProgram TailB2.phiSeg87' unleaveXE5_S)
      (renameProgram TailB2.phiSeg87' (ccxToCxAt 168 false (ccxToCxAt 82 true Shadow20.MergeCut_h31.unleaveXE5_h31))))
    (hE45R : N1KDd.Sim (renameProgram TailB2.phiSeg87' edge45P_newR_S.flatten)
      (renameProgram TailB2.phiSeg87' Shadow20.MergeCut_h31.edge45P_h31.newR.flatten))
    (k : Nat) (hk : k < ECDSAAdd.p) :
    SqOddContract.ExitMatchesOddNC (renameProgram Stair44Kernel.outMap.symm (mulRawCodec450 k)) k :=
  W4_MulKernel450.contractFromWhole k hk (mulRawCodec450 k)
    (N1Skel.mulWhole_of_runEq (mulRunEq_Codec450 hUnl hE45R k) (N1Skel.mulWholeN1 k hk))

theorem semanticCodec450_raw (H : DivMainHooks)
    (hUnl : N1KDd.Sim (renameProgram TailB2.phiSeg87' unleaveXE5_S)
      (renameProgram TailB2.phiSeg87' (ccxToCxAt 168 false (ccxToCxAt 82 true Shadow20.MergeCut_h31.unleaveXE5_h31))))
    (hE45R : N1KDd.Sim (renameProgram TailB2.phiSeg87' edge45P_newR_S.flatten)
      (renameProgram TailB2.phiSeg87' Shadow20.MergeCut_h31.edge45P_h31.newR.flatten))
    (sqP : Fp → Program) (hSq : ∀ k : Fp, SqOddContract.SquareOddNC (sqP k) k)
    (C : Point) (b : Bool) (R : Point) :
    Triple (encodes b R) (N1Routed.programOfP divide_Stack_Codec450 multiply_Stack_Codec450_raw sqP C)
      (encodes b (if b then R + C else R)) :=
  fun s fresh hs =>
    match C with
    | .zero =>
      AboveFieldPointDevelop.program_correct_Q .zero b R s fresh hs
    | @WeierstrassCurve.Affine.Point.some _ _ _ _ _ hc =>
      match N1RoutedV1a.routedGenP_of divide_Stack_Codec450 multiply_Stack_Codec450_raw sqP hSq
          divRawCodec450 mulRawCodec450 mulBodyCodec450
          (divisionKernelCodec450 H)
          (multiplicationKernelCodec450 hUnl hE45R)
          divSites_Codec450 mulSites_Codec450 division_shape_Codec450
          multiply_eq_body_exit_Codec450 mulSplit_Codec450 mulBody_avoids_omit24_Codec450
          hc b R s fresh hs with
      | ⟨old, eq⟩ =>
        let spec := AboveFieldPointDevelop.program_correct_Q (.some hc) b R s old hs
        Eq.mp
          (congrArg
            (fun st : State => st.phase = s.phase ∧
              encodes b (if b then R + (.some hc) else R) st.basis)
            eq.symm)
          spec

theorem contractsCodec450_raw (H : DivMainHooks)
    (hUnl : N1KDd.Sim (renameProgram TailB2.phiSeg87' unleaveXE5_S)
      (renameProgram TailB2.phiSeg87' (ccxToCxAt 168 false (ccxToCxAt 82 true Shadow20.MergeCut_h31.unleaveXE5_h31))))
    (hE45R : N1KDd.Sim (renameProgram TailB2.phiSeg87' edge45P_newR_S.flatten)
      (renameProgram TailB2.phiSeg87' Shadow20.MergeCut_h31.edge45P_h31.newR.flatten))
    (sqP : Fp → Program) (hSq : ∀ k : Fp, SqOddContract.SquareOddNC (sqP k) k) :
    N1CertV1aT4.ContractsP divide_Stack_Codec450 multiply_Stack_Codec450_raw sqP 19344 22778 15446611 where
  div_pieceOK := div_pieceOK_Codec450
  mul_pieceOK := mul_pieceOK_Codec450
  div_physical := div_physical_Codec450
  mul_physical := mul_physical_Codec450
  div_mul_counts := div_mul_counts_Codec450
  semantic := semanticCodec450_raw H hUnl hE45R sqP hSq

theorem contractsCodec450 (H : DivMainHooks)
    (hUnl : N1KDd.Sim (renameProgram TailB2.phiSeg87' unleaveXE5_S)
      (renameProgram TailB2.phiSeg87' (ccxToCxAt 168 false (ccxToCxAt 82 true Shadow20.MergeCut_h31.unleaveXE5_h31))))
    (hE45R : N1KDd.Sim (renameProgram TailB2.phiSeg87' edge45P_newR_S.flatten)
      (renameProgram TailB2.phiSeg87' Shadow20.MergeCut_h31.edge45P_h31.newR.flatten))
    (sqP : Fp → Program) (hSq : ∀ k : Fp, SqOddContract.SquareOddNC (sqP k) k) :
    N1CertV1aT4.ContractsP divide_Stack_Codec450 multiply_Stack_Codec450 sqP 19343 22778 15446611 :=
  KCutStack.contractsP_of_cutM (by decide) (contractsCodec450_raw H hUnl hE45R sqP hSq)
    (ReadoutCut.CutM.refl divide_Stack_Codec450) multiply_Stack_Codec450_cut_spec

def entryCodec450 : Challenge.Entry :=
  N1CertV1aT4.entryOfP divide_Stack_Codec450 multiply_Stack_Codec450 OptSquare.squareCut

def boundsCodec450 : Challenge.Bounds := ⟨2020627, 1513616, 1518, 72000000⟩

theorem certificateCodec450 (H : DivMainHooks)
    (hUnl : N1KDd.Sim (renameProgram TailB2.phiSeg87' unleaveXE5_S)
      (renameProgram TailB2.phiSeg87' (ccxToCxAt 168 false (ccxToCxAt 82 true Shadow20.MergeCut_h31.unleaveXE5_h31))))
    (hE45R : N1KDd.Sim (renameProgram TailB2.phiSeg87' edge45P_newR_S.flatten)
      (renameProgram TailB2.phiSeg87' Shadow20.MergeCut_h31.edge45P_h31.newR.flatten)) :
    Challenge.Certificate entryCodec450 boundsCodec450 :=
  N1CertV1aT4.certificateP_of divide_Stack_Codec450 multiply_Stack_Codec450
    OptSquare.squareCut N1CertRung4.sqOpt
    (contractsCodec450 H hUnl hE45R OptSquare.squareCut N1CertRung4.sqOpt.odd_ok)
    boundsCodec450 (by decide) (by decide) (by decide) (by decide)


private theorem divMainHooks : DivMainHooks where
  hE45F := N1KDd.ren_edge45P_F_sim
  hLvE5 := N1KDd.ren_leaveXE5_sim
  hCore380 := N1KDc.core380_noRS_run_eq
  hMc380 := N1KDc.mc_core380_noRS_eq
  hCore410 := N1KDc.core410_noRS_run_eq
  hMc410 := N1KDc.mc_core410_noRS_eq
  hP733_380 := N1KDc.basis_733_preserved_unpack380_move
  hP733_410 := N1KDc.basis_733_preserved_unpack410
  hP733_425 := N1KDc.basis_733_preserved_unpack425
  hRow82 := fun F ag hR m0 t => by
    have hPC : N1KDPruned.cutRow410Div_PCOnly = N1KDPackCut.cutRow410Div_PCOnly := by
      unfold N1KDPruned.cutRow410Div_PCOnly N1KDPackCut.cutRow410Div_PCOnly; rfl
    rw [hPC]
    exact N1KDPackCut.row82_PC_step F ag hR m0 t
  hRelPre := N1KDPackCut.rel_divPre_Opt
  hRowIn := N1SeamADiv.rowInputV0_proved
  hDeHead := N1SeamADiv.de_head87
  hZeroU87 := N1SeamADiv.zeroWire_after_stockUnpack
  hC87Eq := N1SeamADiv.C87_eq_R87_of_avoid
  hAvCore := N1SeamADiv.av_core450FY
  hAvOri := N1SeamADiv.av_orient450
  hAvLoad := N1SeamADiv.av_loadP
  hCoreSplit := N1SeamADiv.core450FY_head_split

theorem certificateCodec450_main : Challenge.Certificate entryCodec450 boundsCodec450 :=
  certificateCodec450 divMainHooks N1KDd.ren_unleaveXE5_sim N1KDd.ren_edge45P_R_sim

end ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire
end


section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.W4_Q1518_SweepConstGeWire

open private
  ECDSAAdd.Entrant.W3_ContractsB3.multiplicationRow84Sign
  actualInitialFrame
  fieldOpeningInput
  from ECDSAAdd.Submission.Entrant.Wave3InitialPart1

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge W4_Q1518_Assembly
open W4_Q1518_Late450 W4_Q1518_Late450_Stack Rolling1588Lifetime
open W4_Q1518_ShadowCodec450 W4_Q1518_ShadowCodec450Bridge W4_Q1518_ShadowCodec450Core W4_Q1518_ShadowCodec450Wire
open W4_Q1518_ShadowSpec W4_N1_Total N1SeamACodec

section PartC

/-! ## Part C: End-to-End Integration of All 14 `SweepConstGe` Sites (`-76 T, -74 M`) -/

/-! ### C.1 Program Definitions (`_Z` variants of all 14 checkpoint sites) -/

def newDiv450Core_Z : Program :=
  renameProgram (rowSwapPerm24 87)
    (orient450_cut32 ++ parkFlags450Seg ++ TailB2.ArchiveSeg88.loadP) ++
  move87To62Full ++
  pack450BodyG0_Z

def newMul450Core_Z : Program :=
  unpack450BodyG0_Z ++
  move62To87Full ++
  renameProgram (rowSwapPerm24 87)
    (TailB2.ArchiveSeg88.restoreP ++ unparkFlags450Seg ++ orientR450_cut32 ++ d26M450)

def cutRow380Div_Z : Program :=
  unpack380BodyG0_Z ++ moveF3_380_in ++ core380To410F_S ++
    move132To102Full ++ pack410BodyG0_Z ++ row380PacketsDiv

def cutRow410Div_Z : Program :=
  unpack410BodyG0_Z ++ core410To425F_S ++ move102To87Full ++ pack425BodyG0_Z ++
    (signErasePay (signPayUpToOpen 84 82) ++
      hostedPacket24NoDp (hosts1518 87 false) (depth1518 87 false) 82 ++
      oten87_24 83 false ++
      signBracketPay (signPayUpTo 84))

def archiveSeg450Ext24Div_Z : Program :=
  unpack425BodyG0_Z ++
    renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' preCore450Div_S) ++
    newDiv450Core_Z ++
    e138Placed450

def archiveRow450Ext24Div_Z : Program :=
  archiveSeg450Ext24Div_Z ++ archivePacketsExt24F

def entryTailPrefix_Z : Program :=
  group75SignExt24 true ++
    cutRow380Div_Z ++
    cutRow410Div_Z ++
    archiveRow450Ext24Div_Z ++
    cutRowHighDiv_PC 62 47 450 465 90 3 ++
    cutRowHighDiv_PC 47 32 465 480 93 3 ++
    cutRowHighDiv_PC 32 22 480 490 96 2 ++
    cutRowHighDiv_PC 22 12 490 500 98 2 ++
    forwardLastExt24_PC

def entryFieldHosted_Z : Program :=
  StairSchedule.fieldRename
    (firstPacketQ1518 true ++ FourScratchWindow.clearProgram ++
      renameProgram Prefix1590.borrow entryTailPrefix_Z) ++
    setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename entryLowSuffix_Stack ++
    StairSchedule.hostedX ++ WindowFieldParity.setup

def archiveSeg450Ext24Mul_Z : Program :=
  newMul450Core_Z ++
    renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' postCore450Mul_S) ++
    pack425BodyG0_Z

def archiveRow450Ext24Mul_Z : Program :=
  archivePacketsExt24R ++ archiveSeg450Ext24Mul_Z

def cutRow410Mul_Z : Program :=
  (signErasePay (signPayUpTo 84) ++
    oten87_24 83 true ++
    hostedPacket24NoEp (hosts1518 87 false) (depth1518 87 false) 82 ++
    signBracketPay (signPayUpToOpen 84 82)) ++
    unpack425BodyG0_Z ++ move87To102Full ++ core410To425R_S ++ pack410BodyG0_Z

def cutRow380Mul_Z : Program :=
  row380PacketsMul ++ unpack410BodyG0_Z ++ move102To132Full ++
    core380To410R_S ++ moveF3_380_out ++ pack380BodyG0_Z

def exitHeadSuffix_Z : Program :=
  reverseLastExt24_PC ++
    cutRowHighMul_PC 22 12 490 500 98 2 ++
    cutRowHighMul_PC 32 22 480 490 96 2 ++
    cutRowHighMul_PC 47 32 465 480 93 3 ++
    cutRowHighMul_PC 62 47 450 465 90 3 ++
    archiveRow450Ext24Mul_Z ++
    cutRow410Mul_Z ++
    cutRow380Mul_Z ++
    group75SignExt24 false

def exitFieldHosted_Z : Program :=
  WindowFieldParity.setup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename exitLowPrefix_Stack ++
    setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename
      (renameProgram Prefix1590.borrow exitHeadSuffix_Z ++
        FourScratchWindow.unprefix ++ firstPacketQ1518 false)

def divide_Stack_Z : Program :=
  phasePlace walkTrue380F_S ++
    phasePlace firstPack380Tail_Z ++
    kernelPlace entryFieldHosted_Z ++
    phasePlace reverseEnd ++
    phasePlace (walkFalse450Ext24R_S 55) ++
    phasePlace (renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base))

def multiply_Stack_Z_raw (k : Nat) : Program :=
  phasePlace (walkFalse450Ext24F_S 54) ++
    phasePlace forwardEnd ++
    kernelPlace exitFieldHosted_Z ++
    phasePlace firstUnpack380Head_Z ++
    phasePlace walkTrue380R_S ++
    exitX1518 k

def mulBody_Z : Program :=
  phasePlace (walkFalse450Ext24F_S 54) ++ phasePlace Stair44Outer.forwardEnd ++
    kernelPlace exitFieldHosted_Z ++ phasePlace firstUnpack380Head_Z ++ phasePlace walkTrue380R_S

def divHead_Z : Program :=
  renameProgram phaseHost (Stair44Kernel.firstR ++ walkTrue380F_S ++ firstPack380Tail_Z) ++
    entryFieldHosted_Z ++ renameProgram phaseHost Stair44Outer.reverseEnd

def divRaw_Z : Program :=
  divHead_Z ++ N1Skel.divTailS

def mulRaw_Z (k : Nat) : Program :=
  renameProgram phaseHost (Stair44Kernel.firstR ++ walkFalse450Ext24F_S 54 ++ Stair44Outer.forwardEnd) ++
    exitFieldHosted_Z ++ renameProgram phaseHost (firstUnpack380Head_Z ++ walkTrue380R_S ++
      renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k))

def mulAfterExit_Z (k : Nat) : Program :=
  phasePlace (renameProgram Stair44WalkMap.rest (Shadow7.exitLoadP 450 false ++ Rolling1588TickGap.forward false 451 54)) ++
  phasePlace forwardEnd ++
  kernelPlace exitFieldHosted_Z ++
  phasePlace firstUnpack380Head_Z ++
  phasePlace walkTrue380R_S ++
  exitX1518 k

def multiply_Stack_Z (k : Nat) : Program :=
  KCutStack.mulBeforeExit ++ KCutStack.tinyMulExit_cut ++ mulAfterExit_Z k

/-! ### C.2 Generic Congruence Helpers for Wires, Physicality, Counts, `PieceOK` -/

private theorem renameProgram_app_z (f : Wire → Wire) (A B : Program) :
    renameProgram f (A ++ B) = renameProgram f A ++ renameProgram f B := List.map_append

private theorem fieldRename_app_z (A B : Program) :
    StairSchedule.fieldRename (A ++ B) = StairSchedule.fieldRename A ++ StairSchedule.fieldRename B := by
  simp only [StairSchedule.fieldRename, StairSchedule.parityRename, renameProgram, List.map_append]

private theorem kernelPlace_app_z (A B : Program) :
    kernelPlace (A ++ B) = kernelPlace A ++ kernelPlace B := by
  simp only [kernelPlace, renameProgram, List.map_append]

private theorem phasePlace_app_z (A B : Program) :
    phasePlace (A ++ B) = phasePlace A ++ phasePlace B := by
  simp only [phasePlace, kernelPlace, renameProgram, List.map_append]

private theorem wires_app_sub {A1 A2 B1 B2 : Program}
    (hA : wires A1 ⊆ wires A2) (hB : wires B1 ⊆ wires B2) :
    wires (A1 ++ B1) ⊆ wires (A2 ++ B2) := by
  intro q hq; rw [wires_append, Finset.mem_union] at hq ⊢
  exact hq.elim (fun h => Or.inl (hA h)) (fun h => Or.inr (hB h))

private theorem wires_ren_sub (f : Wire → Wire) {A B : Program} (h : wires A ⊆ wires B) :
    wires (renameProgram f A) ⊆ wires (renameProgram f B) := by
  intro q hq
  rw [renameProgram_support, Finset.mem_image] at hq ⊢
  obtain ⟨u, hu, rfl⟩ := hq
  exact ⟨u, h hu, rfl⟩

private theorem pieceOK_of_wires_sub {H : List Wire} {f : Wire → Wire} {P Q : Program}
    (hsub : wires P ⊆ wires Q) (hQ : PieceOK H f Q) : PieceOK H f P :=
  ⟨fun q hq => hQ.1 q (hsub hq), fun q hq => hQ.2 q (hsub hq)⟩

private theorem gatePhysical_of_rename_sub {f : Wire → Wire} (hf : Function.Injective f)
    {P Q : Program} (hP : GatePhysical P) : GatePhysical (renameProgram f P) :=
  gatePhysical_rename f hf P hP

private theorem gatePhysical_app_cong {A1 A2 B1 B2 : Program}
    (h : GatePhysical (A2 ++ B2))
    (hA : GatePhysical A2 → GatePhysical A1)
    (hB : GatePhysical B2 → GatePhysical B1) :
    GatePhysical (A1 ++ B1) := by
  rw [gatePhysical_append] at h ⊢
  exact ⟨hA h.1, hB h.2⟩

private theorem gatePhysical_ren_cong {f : Wire → Wire} (hf : Function.Injective f)
    {A1 A2 : Program} (h : GatePhysical (renameProgram f A2))
    (hA : GatePhysical A2 → GatePhysical A1) :
    GatePhysical (renameProgram f A1) :=
  gatePhysical_rename f hf A1 (hA (by
    intro g hg
    have hmem : renameInstr f g ∈ renameProgram f A2 := List.mem_map_of_mem hg
    have hp := h _ hmem
    cases g with
    | X _ => trivial
    | CX a b => exact fun e => hp (congrArg f e)
    | CCX a b c => exact ⟨fun e => hp.1 (congrArg f e), fun e => hp.2 (congrArg f e)⟩
    | measureX _ _ _ => trivial))

private theorem wires_fieldRename_sub {A B : Program} (h : wires A ⊆ wires B) :
    wires (StairSchedule.fieldRename A) ⊆ wires (StairSchedule.fieldRename B) := by
  unfold StairSchedule.fieldRename StairSchedule.parityRename
  exact wires_ren_sub _ (wires_ren_sub _ h)

private theorem gatePhysical_fieldRename_cong {A1 A2 : Program}
    (h : GatePhysical (StairSchedule.fieldRename A2))
    (hA : GatePhysical A2 → GatePhysical A1) :
    GatePhysical (StairSchedule.fieldRename A1) := by
  unfold StairSchedule.fieldRename StairSchedule.parityRename at h ⊢
  exact gatePhysical_ren_cong (Equiv.injective _) h (fun h' =>
    gatePhysical_ren_cong HostOB5.hostSwap_injective h' hA)

private theorem gatePhysical_ren_injOn {f : Wire → Wire} {D : Finset Wire}
    (hf : ∀ a ∈ D, ∀ b ∈ D, f a = f b → a = b)
    {P : Program} (hP : GatePhysical P) (hW : wires P ⊆ D) :
    GatePhysical (renameProgram f P) := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨i, hi, rfl⟩
  have hpi := hP i hi
  have hsub : Instr.wires i ⊆ D := fun q hq => hW (by
    clear hg hP hpi hf hW
    induction P with
    | nil => cases hi
    | cons a t ih =>
      simp only [wires, List.foldr_cons, Finset.mem_union]
      rcases List.mem_cons.mp hi with rfl | ht
      · exact Or.inl hq
      · exact Or.inr (ih ht))
  cases i with
  | X _ => trivial
  | CX a b =>
    intro e
    exact hpi (hf a (hsub (by simp [Instr.wires])) b (hsub (by simp [Instr.wires])) e)
  | CCX a b c =>
    have ha : a ∈ D := hsub (by simp [Instr.wires])
    have hb : b ∈ D := hsub (by simp [Instr.wires])
    have hc : c ∈ D := hsub (by simp [Instr.wires])
    exact ⟨fun e => hpi.1 (hf a ha c hc e), fun e => hpi.2 (hf b hb c hc e)⟩
  | measureX _ _ _ => trivial

private theorem gatePhysical_kernelPlace_cong {A1 A2 : Program}
    (h : GatePhysical (kernelPlace A2))
    (hsub : wires A1 ⊆ wires A2) (hdom : wires A2 ⊆ StairSemanticFinal.callerDomain)
    (hA : GatePhysical A2 → GatePhysical A1) :
    GatePhysical (kernelPlace A1) := by
  unfold kernelPlace at h ⊢
  have hinj := StairSemanticFinal.wireFn2_injOn_caller layout layout_widths layout_nodup
  have hA2 : GatePhysical A2 := by
    intro g hg
    have hp := h _ (List.mem_map_of_mem hg)
    cases g with
    | X _ => trivial
    | CX a b => exact fun e => hp (congrArg _ e)
    | CCX a b c => exact ⟨fun e => hp.1 (congrArg _ e), fun e => hp.2 (congrArg _ e)⟩
    | measureX _ _ _ => trivial
  exact gatePhysical_ren_injOn hinj (hA hA2) (hsub.trans hdom)

private theorem gatePhysical_phasePlace_cong {A1 A2 : Program}
    (h : GatePhysical (phasePlace A2))
    (hsub : wires A1 ⊆ wires A2) (hdom : wires (renameProgram phaseHost A2) ⊆ StairSemanticFinal.callerDomain)
    (hA : GatePhysical A2 → GatePhysical A1) :
    GatePhysical (phasePlace A1) := by
  unfold phasePlace at h ⊢
  exact gatePhysical_kernelPlace_cong h (wires_ren_sub _ hsub) hdom
    (fun h' => gatePhysical_ren_cong (Equiv.injective _) h' hA)

/-! ### C.3 Static Contracts for `divide_Stack_Z` & `multiply_Stack_Z` -/

attribute [local irreducible]
  ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
  Challenge.gateSlots GatePhysical
  pack380BodyG0 unpack380BodyG0_S pack410BodyG0 unpack410BodyG0_S
  pack425BodyG0 unpack425BodyG0 pack450BodyG0 unpack450BodyG0
  pack380BodyG0_Z unpack380BodyG0_Z pack410BodyG0_Z unpack410BodyG0_Z
  pack425BodyG0_Z unpack425BodyG0_Z pack450BodyG0_Z unpack450BodyG0_Z
  group75SignExt24 moveF3_380_in moveF3_380_out core380To410F_S core380To410R_S
  move132To102Full move102To132Full row380PacketsDiv row380PacketsMul
  core410To425F_S core410To425R_S move102To87Full move87To102Full
  preCore450Div_S postCore450Mul_S move87To62Full move62To87Full
  e138Placed450 archivePacketsExt24F archivePacketsExt24R
  cutRowHighDiv_PC cutRowHighMul_PC forwardLastExt24_PC reverseLastExt24_PC
  firstPacketQ1518 FourScratchWindow.clearProgram FourScratchWindow.unprefix
  setupOpen100 StairSchedule.hostedX WindowParityCaller.signWin
  entryLowSuffix_Stack exitLowPrefix_Stack WindowFieldParity.setup
  walkTrue380F_S walkTrue380R_S walkFalse450Ext24R_S
  phaseBMove132Full phaseBReturn132Full reverseEnd forwardEnd exitX1518
  Stair44Kernel.firstR N1Skel.divTailS
  signErasePay hostedPacket24NoDp hostedPacket24NoEp oten87_24 signBracketPay
  orient450_cut32 parkFlags450Seg unparkFlags450Seg orientR450_cut32 d26M450
  TailB2.ArchiveSeg88.loadP TailB2.ArchiveSeg88.restoreP

private theorem wires_newDiv450Core_Z : wires newDiv450Core_Z ⊆ wires newDiv450Core := by
  unfold newDiv450Core_Z newDiv450Core; simp only [List.append_assoc]
  exact wires_app_sub (Finset.Subset.refl _) (wires_app_sub (Finset.Subset.refl _) pack450BodyG0_Z_wires_sub)

private theorem wires_newMul450Core_Z : wires newMul450Core_Z ⊆ wires newMul450Core := by
  unfold newMul450Core_Z newMul450Core; simp only [List.append_assoc]
  exact wires_app_sub unpack450BodyG0_Z_wires_sub (Finset.Subset.refl _)

private theorem wires_cutRow380Div_Z : wires cutRow380Div_Z ⊆ wires cutRow380Div_S := by
  unfold cutRow380Div_Z cutRow380Div_S; simp only [List.append_assoc]
  exact wires_app_sub unpack380BodyG0_Z_wires_sub (wires_app_sub (Finset.Subset.refl _)
    (wires_app_sub (Finset.Subset.refl _) (wires_app_sub (Finset.Subset.refl _)
      (wires_app_sub pack410BodyG0_Z_wires_sub (Finset.Subset.refl _)))))

private theorem wires_cutRow410Div_Z : wires cutRow410Div_Z ⊆ wires cutRow410Div_PC := by
  unfold cutRow410Div_Z cutRow410Div_PC; simp only [List.append_assoc]
  exact wires_app_sub unpack410BodyG0_Z_wires_sub (wires_app_sub (Finset.Subset.refl _)
    (wires_app_sub (Finset.Subset.refl _) (wires_app_sub pack425BodyG0_Z_wires_sub (Finset.Subset.refl _))))

private theorem wires_archiveSeg450Div_Z : wires archiveSeg450Ext24Div_Z ⊆ wires archiveSeg450Ext24Div_Codec450 := by
  unfold archiveSeg450Ext24Div_Z archiveSeg450Ext24Div_Codec450; simp only [List.append_assoc]
  exact wires_app_sub unpack425BodyG0_Z_wires_sub (wires_app_sub (Finset.Subset.refl _)
    (wires_app_sub wires_newDiv450Core_Z (Finset.Subset.refl _)))

private theorem wires_entryTailPrefix_Z : wires entryTailPrefix_Z ⊆ wires entryTailPrefix_Codec450 := by
  unfold entryTailPrefix_Z entryTailPrefix_Codec450 archiveRow450Ext24Div_Z archiveRow450Ext24Div_Codec450
  simp only [List.append_assoc]
  exact wires_app_sub (Finset.Subset.refl _) (wires_app_sub wires_cutRow380Div_Z
    (wires_app_sub wires_cutRow410Div_Z (wires_app_sub wires_archiveSeg450Div_Z (Finset.Subset.refl _))))

private theorem wires_entryFieldHosted_Z : wires entryFieldHosted_Z ⊆ wires entryFieldHosted_Codec450 := by
  unfold entryFieldHosted_Z entryFieldHosted_Codec450; simp only [List.append_assoc]
  exact wires_app_sub
    (wires_fieldRename_sub (wires_app_sub (Finset.Subset.refl _) (wires_app_sub (Finset.Subset.refl _)
      (wires_ren_sub _ wires_entryTailPrefix_Z))))
    (Finset.Subset.refl _)

private theorem wires_archiveSeg450Mul_Z : wires archiveSeg450Ext24Mul_Z ⊆ wires archiveSeg450Ext24Mul_Codec450 := by
  unfold archiveSeg450Ext24Mul_Z archiveSeg450Ext24Mul_Codec450; simp only [List.append_assoc]
  exact wires_app_sub wires_newMul450Core_Z (wires_app_sub (Finset.Subset.refl _) pack425BodyG0_Z_wires_sub)

private theorem wires_cutRow410Mul_Z : wires cutRow410Mul_Z ⊆ wires cutRow410Mul_PC := by
  unfold cutRow410Mul_Z cutRow410Mul_PC; simp only [List.append_assoc]
  exact wires_app_sub (Finset.Subset.refl _) (wires_app_sub (Finset.Subset.refl _)
    (wires_app_sub (Finset.Subset.refl _) (wires_app_sub (Finset.Subset.refl _)
      (wires_app_sub unpack425BodyG0_Z_wires_sub (wires_app_sub (Finset.Subset.refl _)
        (wires_app_sub (Finset.Subset.refl _) pack410BodyG0_Z_wires_sub))))))

private theorem wires_cutRow380Mul_Z : wires cutRow380Mul_Z ⊆ wires cutRow380Mul_S := by
  unfold cutRow380Mul_Z cutRow380Mul_S; simp only [List.append_assoc]
  exact wires_app_sub (Finset.Subset.refl _) (wires_app_sub unpack410BodyG0_Z_wires_sub
    (wires_app_sub (Finset.Subset.refl _) (wires_app_sub (Finset.Subset.refl _)
      (wires_app_sub (Finset.Subset.refl _) pack380BodyG0_Z_wires_sub))))

private theorem wires_exitHeadSuffix_Z : wires exitHeadSuffix_Z ⊆ wires exitHeadSuffix_Codec450 := by
  unfold exitHeadSuffix_Z exitHeadSuffix_Codec450 archiveRow450Ext24Mul_Z archiveRow450Ext24Mul_Codec450
  simp only [List.append_assoc]
  exact wires_app_sub (Finset.Subset.refl _) (wires_app_sub (Finset.Subset.refl _)
    (wires_app_sub (Finset.Subset.refl _) (wires_app_sub (Finset.Subset.refl _)
      (wires_app_sub (Finset.Subset.refl _) (wires_app_sub (Finset.Subset.refl _)
        (wires_app_sub wires_archiveSeg450Mul_Z
          (wires_app_sub wires_cutRow410Mul_Z (wires_app_sub wires_cutRow380Mul_Z (Finset.Subset.refl _)))))))))

private theorem wires_exitFieldHosted_Z : wires exitFieldHosted_Z ⊆ wires exitFieldHosted_Codec450 := by
  unfold exitFieldHosted_Z exitFieldHosted_Codec450; simp only [List.append_assoc]
  exact wires_app_sub (Finset.Subset.refl _) (wires_app_sub (Finset.Subset.refl _)
    (wires_app_sub (Finset.Subset.refl _) (wires_app_sub (Finset.Subset.refl _)
      (wires_app_sub (Finset.Subset.refl _) (wires_app_sub (Finset.Subset.refl _)
        (wires_fieldRename_sub (wires_app_sub (wires_ren_sub _ wires_exitHeadSuffix_Z) (Finset.Subset.refl _))))))))

private theorem wires_firstPack380Tail_Z : wires firstPack380Tail_Z ⊆ wires firstPack380Tail := by
  unfold firstPack380Tail_Z firstPack380Tail
  exact wires_app_sub (Finset.Subset.refl _) (wires_ren_sub _ pack380BodyG0_Z_wires_sub)

private theorem wires_firstUnpack380Head_Z : wires firstUnpack380Head_Z ⊆ wires firstUnpack380Head_S := by
  unfold firstUnpack380Head_Z firstUnpack380Head_S
  exact wires_app_sub (wires_ren_sub _ unpack380BodyG0_Z_wires_sub) (Finset.Subset.refl _)

theorem wires_divide_Stack_Z : wires divide_Stack_Z ⊆ wires divide_Stack_Codec450 := by
  unfold divide_Stack_Z divide_Stack_Codec450; simp only [List.append_assoc]
  exact wires_app_sub (Finset.Subset.refl _) (wires_app_sub
    (wires_ren_sub _ (wires_ren_sub _ wires_firstPack380Tail_Z))
    (wires_app_sub (wires_ren_sub _ wires_entryFieldHosted_Z) (Finset.Subset.refl _)))

theorem wires_multiply_Stack_Z_raw (k : Nat) :
    wires (multiply_Stack_Z_raw k) ⊆ wires (multiply_Stack_Codec450_raw k) := by
  unfold multiply_Stack_Z_raw multiply_Stack_Codec450_raw; simp only [List.append_assoc]
  exact wires_app_sub (Finset.Subset.refl _) (wires_app_sub (Finset.Subset.refl _)
    (wires_app_sub (wires_ren_sub _ wires_exitFieldHosted_Z)
      (wires_app_sub (wires_ren_sub _ (wires_ren_sub _ wires_firstUnpack380Head_Z)) (Finset.Subset.refl _))))

theorem wires_divRaw_Z : wires divRaw_Z ⊆ wires divRawCodec450 := by
  unfold divRaw_Z divRawCodec450 divHead_Z divHeadCodec450 N1Skel.divHeadOf
  simp only [renameProgram_app_z, List.append_assoc]
  exact wires_app_sub (Finset.Subset.refl _) (wires_app_sub (Finset.Subset.refl _)
    (wires_app_sub (wires_ren_sub _ wires_firstPack380Tail_Z)
      (wires_app_sub wires_entryFieldHosted_Z (Finset.Subset.refl _))))

theorem wires_mulRaw_Z (k : Nat) : wires (mulRaw_Z k) ⊆ wires (mulRawCodec450 k) := by
  unfold mulRaw_Z mulRawCodec450
  simp only [renameProgram_app_z, List.append_assoc]
  exact wires_app_sub (Finset.Subset.refl _) (wires_app_sub (Finset.Subset.refl _)
    (wires_app_sub (Finset.Subset.refl _) (wires_app_sub wires_exitFieldHosted_Z
      (wires_app_sub (wires_ren_sub _ wires_firstUnpack380Head_Z) (Finset.Subset.refl _)))))

theorem div_pieceOK_Z : PieceOK W4_Q1518_SquareB.holes68 UG divide_Stack_Z :=
  pieceOK_of_wires_sub wires_divide_Stack_Z div_pieceOK_Codec450

theorem mul_pieceOK_Z (k : Nat) : PieceOK W4_Q1518_SquareB.holes68 UG (multiply_Stack_Z_raw k) :=
  pieceOK_of_wires_sub (wires_multiply_Stack_Z_raw k) (mul_pieceOK_Codec450 k)

theorem divSites_Z : wires divRaw_Z ⊆ StairSemanticFinal.callerDomain :=
  wires_divRaw_Z.trans divSites_Codec450

theorem mulSites_Z (k : Nat) : wires (mulRaw_Z k) ⊆ StairSemanticFinal.callerDomain :=
  (wires_mulRaw_Z k).trans (mulSites_Codec450 k)

theorem div_physical_Z : GatePhysical divide_Stack_Z := by
  have hold := div_physical_Codec450
  have hds := divSites_Codec450
  have hb := bodies_Z_physical
  unfold divRawCodec450 divHeadCodec450 N1Skel.divHeadOf at hds
  have hdom_fp : wires (renameProgram phaseHost firstPack380Tail) ⊆ StairSemanticFinal.callerDomain := fun q hq => by
    apply hds
    simp only [renameProgram_app_z, List.append_assoc, wires_append, Finset.mem_union]
    exact Or.inr (Or.inr (Or.inl hq))
  have hdom_ef : wires entryFieldHosted_Codec450 ⊆ StairSemanticFinal.callerDomain := fun q hq => by
    apply hds
    simp only [renameProgram_app_z, List.append_assoc, wires_append, Finset.mem_union]
    exact Or.inr (Or.inr (Or.inr (Or.inl hq)))
  have h_p380 : GatePhysical firstPack380Tail → GatePhysical firstPack380Tail_Z := fun h => by
    unfold firstPack380Tail at h; unfold firstPack380Tail_Z
    simp only [List.append_assoc, gatePhysical_append] at h ⊢
    exact ⟨h.1, gatePhysical_rename _ StairPhysicalV3.phaseRelabel_injective _ hb.1⟩
  have h_c380 : GatePhysical cutRow380Div_S → GatePhysical cutRow380Div_Z := fun h => by
    unfold cutRow380Div_S at h; unfold cutRow380Div_Z
    simp only [List.append_assoc, gatePhysical_append] at h ⊢
    exact ⟨hb.2.1, h.2.1, h.2.2.1, h.2.2.2.1, hb.2.2.1, h.2.2.2.2.2⟩
  have h_c410 : GatePhysical cutRow410Div_PC → GatePhysical cutRow410Div_Z := fun h => by
    unfold cutRow410Div_PC at h; unfold cutRow410Div_Z
    simp only [List.append_assoc, gatePhysical_append] at h ⊢
    exact ⟨hb.2.2.2.1, h.2.1, h.2.2.1, hb.2.2.2.2.1, h.2.2.2.2⟩
  have h_nd450 : GatePhysical newDiv450Core → GatePhysical newDiv450Core_Z := fun h => by
    unfold newDiv450Core at h; unfold newDiv450Core_Z
    simp only [List.append_assoc, gatePhysical_append] at h ⊢
    exact ⟨h.1, h.2.1, hb.2.2.2.2.2.2.1⟩
  have h_as450 : GatePhysical archiveSeg450Ext24Div_Codec450 → GatePhysical archiveSeg450Ext24Div_Z := fun h => by
    unfold archiveSeg450Ext24Div_Codec450 at h; unfold archiveSeg450Ext24Div_Z
    simp only [List.append_assoc, gatePhysical_append] at h ⊢
    exact ⟨hb.2.2.2.2.2.1, h.2.1, h_nd450 h.2.2.1, h.2.2.2⟩
  have h_etp : GatePhysical entryTailPrefix_Codec450 → GatePhysical entryTailPrefix_Z := fun h => by
    unfold entryTailPrefix_Codec450 archiveRow450Ext24Div_Codec450 at h
    unfold entryTailPrefix_Z archiveRow450Ext24Div_Z
    simp only [List.append_assoc, gatePhysical_append] at h ⊢
    exact ⟨h.1, h_c380 h.2.1, h_c410 h.2.2.1, h_as450 h.2.2.2.1, h.2.2.2.2⟩
  have h_ef : GatePhysical entryFieldHosted_Codec450 → GatePhysical entryFieldHosted_Z := fun h => by
    unfold entryFieldHosted_Codec450 at h; unfold entryFieldHosted_Z
    simp only [List.append_assoc, gatePhysical_append] at h ⊢
    refine ⟨gatePhysical_fieldRename_cong h.1 (fun h1 => by
      simp only [List.append_assoc, gatePhysical_append] at h1 ⊢
      exact ⟨h1.1, h1.2.1, gatePhysical_ren_cong (Equiv.injective _) h1.2.2 h_etp⟩), h.2⟩
  unfold divide_Stack_Codec450 at hold; unfold divide_Stack_Z
  simp only [List.append_assoc, gatePhysical_append] at hold ⊢
  exact ⟨hold.1,
    gatePhysical_phasePlace_cong hold.2.1 wires_firstPack380Tail_Z hdom_fp h_p380,
    gatePhysical_kernelPlace_cong hold.2.2.1 wires_entryFieldHosted_Z hdom_ef h_ef,
    hold.2.2.2⟩

theorem mul_physical_Z (k : Nat) : GatePhysical (multiply_Stack_Z_raw k) := by
  have hold := mul_physical_Codec450 k
  have hms := mulSites_Codec450 k
  have hb := bodies_Z_physical
  unfold mulRawCodec450 at hms
  have hdom_ef : wires exitFieldHosted_Codec450 ⊆ StairSemanticFinal.callerDomain := fun q hq => by
    apply hms
    simp only [renameProgram_app_z, List.append_assoc, wires_append, Finset.mem_union]
    exact Or.inr (Or.inr (Or.inr (Or.inl hq)))
  have hdom_fu : wires (renameProgram phaseHost firstUnpack380Head_S) ⊆ StairSemanticFinal.callerDomain := fun q hq => by
    apply hms
    simp only [renameProgram_app_z, List.append_assoc, wires_append, Finset.mem_union]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq))))
  have h_nm450 : GatePhysical newMul450Core → GatePhysical newMul450Core_Z := fun h => by
    unfold newMul450Core at h; unfold newMul450Core_Z
    simp only [List.append_assoc, gatePhysical_append] at h ⊢
    exact ⟨hb.2.2.2.2.2.2.2, h.2⟩
  have h_as450 : GatePhysical archiveSeg450Ext24Mul_Codec450 → GatePhysical archiveSeg450Ext24Mul_Z := fun h => by
    unfold archiveSeg450Ext24Mul_Codec450 at h; unfold archiveSeg450Ext24Mul_Z
    simp only [List.append_assoc, gatePhysical_append] at h ⊢
    exact ⟨h_nm450 h.1, h.2.1, hb.2.2.2.2.1⟩
  have h_c410 : GatePhysical cutRow410Mul_PC → GatePhysical cutRow410Mul_Z := fun h => by
    unfold cutRow410Mul_PC at h; unfold cutRow410Mul_Z
    simp only [List.append_assoc, gatePhysical_append] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hb.2.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, hb.2.2.1⟩
  have h_c380 : GatePhysical cutRow380Mul_S → GatePhysical cutRow380Mul_Z := fun h => by
    unfold cutRow380Mul_S at h; unfold cutRow380Mul_Z
    simp only [List.append_assoc, gatePhysical_append] at h ⊢
    exact ⟨h.1, hb.2.2.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hb.1⟩
  have h_ehs : GatePhysical exitHeadSuffix_Codec450 → GatePhysical exitHeadSuffix_Z := fun h => by
    unfold exitHeadSuffix_Codec450 archiveRow450Ext24Mul_Codec450 at h
    unfold exitHeadSuffix_Z archiveRow450Ext24Mul_Z
    simp only [List.append_assoc, gatePhysical_append] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h_as450 h.2.2.2.2.2.2.1, h_c410 h.2.2.2.2.2.2.2.1, h_c380 h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩
  have h_ef : GatePhysical exitFieldHosted_Codec450 → GatePhysical exitFieldHosted_Z := fun h => by
    unfold exitFieldHosted_Codec450 at h; unfold exitFieldHosted_Z
    simp only [List.append_assoc, gatePhysical_append] at h ⊢
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      gatePhysical_fieldRename_cong h.2.2.2.2.2.2 (fun h1 => by
        simp only [List.append_assoc, gatePhysical_append] at h1 ⊢
        exact ⟨gatePhysical_ren_cong (Equiv.injective _) h1.1 h_ehs, h1.2⟩)⟩
  have h_u380 : GatePhysical firstUnpack380Head_S → GatePhysical firstUnpack380Head_Z := fun h => by
    unfold firstUnpack380Head_S at h; unfold firstUnpack380Head_Z
    simp only [List.append_assoc, gatePhysical_append] at h ⊢
    exact ⟨gatePhysical_rename _ StairPhysicalV3.phaseRelabel_injective _ hb.2.1, h.2⟩
  unfold multiply_Stack_Codec450_raw at hold; unfold multiply_Stack_Z_raw
  simp only [List.append_assoc, gatePhysical_append] at hold ⊢
  exact ⟨hold.1, hold.2.1,
    gatePhysical_kernelPlace_cong hold.2.2.1 wires_exitFieldHosted_Z hdom_ef h_ef,
    gatePhysical_phasePlace_cong hold.2.2.2.1 wires_firstUnpack380Head_Z hdom_fu h_u380,
    hold.2.2.2.2⟩

private theorem ren_tm_s (f : Wire → Wire) (P : Program) :
    toffoliCount (renameProgram f P) = toffoliCount P ∧
    measurementCount (renameProgram f P) = measurementCount P ∧
    Challenge.gateSlots (renameProgram f P) = Challenge.gateSlots P :=
  ⟨(renameProgram_counts f P).1, (renameProgram_counts f P).2, Baselines.rename_gateSlots f P⟩

private theorem fld_tm_s (P : Program) :
    toffoliCount (StairSchedule.fieldRename P) = toffoliCount P ∧
    measurementCount (StairSchedule.fieldRename P) = measurementCount P ∧
    Challenge.gateSlots (StairSchedule.fieldRename P) = Challenge.gateSlots P := by
  unfold StairSchedule.fieldRename StairSchedule.parityRename
  exact ⟨(ren_tm_s _ _).1.trans (ren_tm_s _ P).1, (ren_tm_s _ _).2.1.trans (ren_tm_s _ P).2.1,
    (ren_tm_s _ _).2.2.trans (ren_tm_s _ P).2.2⟩

private def CountDelta (P Q : Program) (dT dM dS : Nat) : Prop :=
  toffoliCount P + dT = toffoliCount Q ∧
  measurementCount P + dM = measurementCount Q ∧
  Challenge.gateSlots P + dS = Challenge.gateSlots Q

private theorem CountDelta.refl (P : Program) : CountDelta P P 0 0 0 :=
  ⟨Nat.add_zero _, Nat.add_zero _, Nat.add_zero _⟩

private theorem CountDelta.app {A1 A2 B1 B2 : Program} {t1 m1 s1 t2 m2 s2 : Nat}
    (hA : CountDelta A1 A2 t1 m1 s1) (hB : CountDelta B1 B2 t2 m2 s2) :
    CountDelta (A1 ++ B1) (A2 ++ B2) (t1 + t2) (m1 + m2) (s1 + s2) := by
  unfold CountDelta at hA hB ⊢
  simp only [toffoliCount_append, measurementCount_append, Challenge.gateSlots_append]
  exact ⟨by omega, by omega, by omega⟩

private theorem CountDelta.ren (f : Wire → Wire) {A1 A2 : Program} {t m s : Nat}
    (h : CountDelta A1 A2 t m s) : CountDelta (renameProgram f A1) (renameProgram f A2) t m s := by
  unfold CountDelta at h ⊢
  rw [(ren_tm_s f A1).1, (ren_tm_s f A2).1, (ren_tm_s f A1).2.1, (ren_tm_s f A2).2.1,
      (ren_tm_s f A1).2.2, (ren_tm_s f A2).2.2]
  exact h

private theorem CountDelta.fld {A1 A2 : Program} {t m s : Nat}
    (h : CountDelta A1 A2 t m s) : CountDelta (StairSchedule.fieldRename A1) (StairSchedule.fieldRename A2) t m s := by
  unfold StairSchedule.fieldRename StairSchedule.parityRename
  exact (h.ren _).ren _

private theorem CountDelta.kp {A1 A2 : Program} {t m s : Nat}
    (h : CountDelta A1 A2 t m s) : CountDelta (kernelPlace A1) (kernelPlace A2) t m s :=
  h.ren _

private theorem CountDelta.pp {A1 A2 : Program} {t m s : Nat}
    (h : CountDelta A1 A2 t m s) : CountDelta (phasePlace A1) (phasePlace A2) t m s :=
  (h.ren _).kp

private theorem CountDelta.cast {A1 A2 : Program} {t1 m1 s1 t2 m2 s2 : Nat}
    (h : CountDelta A1 A2 t1 m1 s1) (ht : t1 = t2) (hm : m1 = m2) (hs : s1 = s2) :
    CountDelta A1 A2 t2 m2 s2 := by
  subst ht; subst hm; subst hs; exact h

private theorem CountDelta.elim {P Q : Program} {dT dM dS : Nat} (h : CountDelta P Q dT dM dS) :
    toffoliCount P + dT = toffoliCount Q ∧
    measurementCount P + dM = measurementCount Q ∧
    Challenge.gateSlots P + dS = Challenge.gateSlots Q := h

attribute [local irreducible] CountDelta

theorem div_counts_Z_delta :
    toffoliCount divide_Stack_Z + 38 = toffoliCount divide_Stack_Codec450 ∧
    measurementCount divide_Stack_Z + 37 = measurementCount divide_Stack_Codec450 ∧
    Challenge.gateSlots divide_Stack_Z + 289 = Challenge.gateSlots divide_Stack_Codec450 := by
  apply CountDelta.elim
  have hp380 : CountDelta pack380BodyG0_Z pack380BodyG0 6 6 57 := by unfold CountDelta; exact pack380BodyG0_Z_counts
  have hu380 : CountDelta unpack380BodyG0_Z unpack380BodyG0_S 7 6 52 := by unfold CountDelta; exact unpack380BodyG0_Z_counts
  have hp410 : CountDelta pack410BodyG0_Z pack410BodyG0 4 4 21 := by unfold CountDelta; exact pack410BodyG0_Z_counts
  have hu410 : CountDelta unpack410BodyG0_Z unpack410BodyG0_S 4 4 21 := by unfold CountDelta; exact unpack410BodyG0_Z_counts
  have hp425 : CountDelta pack425BodyG0_Z pack425BodyG0 6 6 47 := by unfold CountDelta; exact pack425BodyG0_Z_counts
  have hu425 : CountDelta unpack425BodyG0_Z unpack425BodyG0 6 6 47 := by unfold CountDelta; exact unpack425BodyG0_Z_counts
  have hp450 : CountDelta pack450BodyG0_Z pack450BodyG0 5 5 44 := by unfold CountDelta; exact pack450BodyG0_Z_counts
  have h1 : CountDelta newDiv450Core_Z newDiv450Core 5 5 44 := by
    unfold newDiv450Core_Z newDiv450Core; simp only [List.append_assoc]
    exact ((CountDelta.refl _).app ((CountDelta.refl _).app hp450)).cast rfl rfl rfl
  have h2 : CountDelta archiveSeg450Ext24Div_Z archiveSeg450Ext24Div_Codec450 11 11 91 := by
    unfold archiveSeg450Ext24Div_Z archiveSeg450Ext24Div_Codec450; simp only [List.append_assoc]
    exact (hu425.app ((CountDelta.refl _).app (h1.app (CountDelta.refl _)))).cast rfl rfl rfl
  have h3 : CountDelta cutRow380Div_Z cutRow380Div_S 11 10 73 := by
    unfold cutRow380Div_Z cutRow380Div_S; simp only [List.append_assoc]
    exact (hu380.app ((CountDelta.refl _).app ((CountDelta.refl _).app
      ((CountDelta.refl _).app (hp410.app (CountDelta.refl _)))))).cast rfl rfl rfl
  have h4 : CountDelta cutRow410Div_Z cutRow410Div_PC 10 10 68 := by
    unfold cutRow410Div_Z cutRow410Div_PC; simp only [List.append_assoc]
    exact (hu410.app ((CountDelta.refl _).app ((CountDelta.refl _).app
      (hp425.app (CountDelta.refl _))))).cast rfl rfl rfl
  have h5 : CountDelta entryTailPrefix_Z entryTailPrefix_Codec450 32 31 232 := by
    unfold entryTailPrefix_Z entryTailPrefix_Codec450 archiveRow450Ext24Div_Z archiveRow450Ext24Div_Codec450
    simp only [List.append_assoc]
    exact ((CountDelta.refl _).app (h3.app (h4.app (h2.app (CountDelta.refl _))))).cast rfl rfl rfl
  have h6 : CountDelta entryFieldHosted_Z entryFieldHosted_Codec450 32 31 232 := by
    unfold entryFieldHosted_Z entryFieldHosted_Codec450; simp only [List.append_assoc]
    exact ((((CountDelta.refl _).app ((CountDelta.refl _).app (h5.ren _))).fld).app
      (CountDelta.refl _)).cast rfl rfl rfl
  have h7 : CountDelta firstPack380Tail_Z firstPack380Tail 6 6 57 := by
    unfold firstPack380Tail_Z firstPack380Tail
    exact ((CountDelta.refl _).app (hp380.ren _)).cast rfl rfl rfl
  unfold divide_Stack_Z divide_Stack_Codec450; simp only [List.append_assoc]
  exact ((CountDelta.refl _).app (h7.pp.app (h6.kp.app (CountDelta.refl _)))).cast rfl rfl rfl

theorem mul_counts_Z_delta (k : Nat) :
    toffoliCount (multiply_Stack_Z_raw k) + 38 = toffoliCount (multiply_Stack_Codec450_raw k) ∧
    measurementCount (multiply_Stack_Z_raw k) + 37 = measurementCount (multiply_Stack_Codec450_raw k) ∧
    Challenge.gateSlots (multiply_Stack_Z_raw k) + 289 = Challenge.gateSlots (multiply_Stack_Codec450_raw k) := by
  apply CountDelta.elim
  have hp380 : CountDelta pack380BodyG0_Z pack380BodyG0 6 6 57 := by unfold CountDelta; exact pack380BodyG0_Z_counts
  have hu380 : CountDelta unpack380BodyG0_Z unpack380BodyG0_S 7 6 52 := by unfold CountDelta; exact unpack380BodyG0_Z_counts
  have hp410 : CountDelta pack410BodyG0_Z pack410BodyG0 4 4 21 := by unfold CountDelta; exact pack410BodyG0_Z_counts
  have hu410 : CountDelta unpack410BodyG0_Z unpack410BodyG0_S 4 4 21 := by unfold CountDelta; exact unpack410BodyG0_Z_counts
  have hp425 : CountDelta pack425BodyG0_Z pack425BodyG0 6 6 47 := by unfold CountDelta; exact pack425BodyG0_Z_counts
  have hu425 : CountDelta unpack425BodyG0_Z unpack425BodyG0 6 6 47 := by unfold CountDelta; exact unpack425BodyG0_Z_counts
  have hu450 : CountDelta unpack450BodyG0_Z unpack450BodyG0 5 5 44 := by unfold CountDelta; exact unpack450BodyG0_Z_counts
  have h1 : CountDelta newMul450Core_Z newMul450Core 5 5 44 := by
    unfold newMul450Core_Z newMul450Core; simp only [List.append_assoc]
    exact (hu450.app (CountDelta.refl _)).cast rfl rfl rfl
  have h2 : CountDelta archiveSeg450Ext24Mul_Z archiveSeg450Ext24Mul_Codec450 11 11 91 := by
    unfold archiveSeg450Ext24Mul_Z archiveSeg450Ext24Mul_Codec450; simp only [List.append_assoc]
    exact (h1.app ((CountDelta.refl _).app hp425)).cast rfl rfl rfl
  have h3 : CountDelta cutRow410Mul_Z cutRow410Mul_PC 10 10 68 := by
    unfold cutRow410Mul_Z cutRow410Mul_PC; simp only [List.append_assoc]
    exact ((CountDelta.refl _).app ((CountDelta.refl _).app ((CountDelta.refl _).app ((CountDelta.refl _).app
      (hu425.app ((CountDelta.refl _).app ((CountDelta.refl _).app hp410))))))).cast rfl rfl rfl
  have h4 : CountDelta cutRow380Mul_Z cutRow380Mul_S 10 10 78 := by
    unfold cutRow380Mul_Z cutRow380Mul_S; simp only [List.append_assoc]
    exact ((CountDelta.refl _).app (hu410.app ((CountDelta.refl _).app
      ((CountDelta.refl _).app ((CountDelta.refl _).app hp380))))).cast rfl rfl rfl
  have h5 : CountDelta exitHeadSuffix_Z exitHeadSuffix_Codec450 31 31 237 := by
    unfold exitHeadSuffix_Z exitHeadSuffix_Codec450 archiveRow450Ext24Mul_Z archiveRow450Ext24Mul_Codec450
    simp only [List.append_assoc]
    exact ((CountDelta.refl _).app ((CountDelta.refl _).app ((CountDelta.refl _).app
      ((CountDelta.refl _).app ((CountDelta.refl _).app ((CountDelta.refl _).app
        (h2.app (h3.app (h4.app (CountDelta.refl _)))))))))).cast rfl rfl rfl
  have h6 : CountDelta exitFieldHosted_Z exitFieldHosted_Codec450 31 31 237 := by
    unfold exitFieldHosted_Z exitFieldHosted_Codec450; simp only [List.append_assoc]
    exact ((CountDelta.refl _).app ((CountDelta.refl _).app ((CountDelta.refl _).app
      ((CountDelta.refl _).app ((CountDelta.refl _).app ((CountDelta.refl _).app
        (((h5.ren _).app (CountDelta.refl _)).fld))))))).cast rfl rfl rfl
  have h7 : CountDelta firstUnpack380Head_Z firstUnpack380Head_S 7 6 52 := by
    unfold firstUnpack380Head_Z firstUnpack380Head_S
    exact ((hu380.ren _).app (CountDelta.refl _)).cast rfl rfl rfl
  unfold multiply_Stack_Z_raw multiply_Stack_Codec450_raw; simp only [List.append_assoc]
  exact ((CountDelta.refl _).app ((CountDelta.refl _).app (h6.kp.app (h7.pp.app (CountDelta.refl _))))).cast rfl rfl rfl

theorem div_mul_counts_Z (k : Nat) :
    toffoliCount divide_Stack_Z + toffoliCount (multiply_Stack_Z_raw k) ≤
      toffoliCount StairPacket.WindowParityCaller.divideNC +
        toffoliCount (StairPacket.WindowParityCaller.multiplyNC k) + 19268 ∧
    measurementCount divide_Stack_Z + measurementCount (multiply_Stack_Z_raw k) ≤
      measurementCount StairPacket.WindowParityCaller.divideNC +
        measurementCount (StairPacket.WindowParityCaller.multiplyNC k) + 22704 ∧
    Challenge.gateSlots divide_Stack_Z + Challenge.gateSlots (multiply_Stack_Z_raw k) ≤
      Challenge.gateSlots Stair44Outer.divide + Challenge.gateSlots (Stair44Outer.multiply k) + 15446033 := by
  have hC := div_mul_counts_Codec450 k
  have hD := div_counts_Z_delta
  have hM := mul_counts_Z_delta k
  exact ⟨by omega, by omega, by omega⟩

theorem division_shape_Z :
    FrontierEntry1591Callers.entry divRaw_Z layout = Stair44Splits.tick ++ divide_Stack_Z := by
  change kernelPlace divRaw_Z = _
  simp only [divRaw_Z, divHead_Z, N1Skel.divTailS, divide_Stack_Z,
    kernelPlace, phasePlace, Six505.rename_append, List.append_assoc]
  change phasePlace Stair44Kernel.firstR ++ _ = Stair44Splits.tick ++ _
  rw [Stair44Splits.tick_eq]

theorem multiply_eq_body_exit_Z (k : Nat) :
    multiply_Stack_Z_raw k = mulBody_Z ++ exitX1518 k := by
  unfold multiply_Stack_Z_raw mulBody_Z
  simp only [List.append_assoc]

theorem mulSplit_Z (k : Nat) :
    FrontierEntry1591Callers.exit (mulRaw_Z k) layout =
      Stair44Splits.tick ++ (mulBody_Z ++ Stair44PointMap.switchX (phasePlace (ParityXExitInverse23Kernel.x1N k))) := by
  change kernelPlace (mulRaw_Z k) = _
  simp only [mulRaw_Z, mulBody_Z, kernelPlace, phasePlace, Six505.rename_append, List.append_assoc]
  change phasePlace Stair44Kernel.firstR ++ _ = Stair44Splits.tick ++ _
  rw [Stair44Splits.tick_eq]
  have hsw : Stair44PointMap.switchX (phasePlace (ParityXExitInverse23Kernel.x1N k)) =
      phasePlace (renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k)) :=
    (Stair44Splits.placeMove Stair44Kernel.rawX Stair44PointMap.duringX
      (fun q => (Stair44Placement.maps q).2.1) _).symm
  simp only [phasePlace, kernelPlace] at hsw
  rw [hsw]

theorem mulBody_avoids_omit24_Z :
    ∀ q ∈ omit24Phys, q ∉ wires mulBody_Z := by
  have hmul := mul_pieceOK_Z 0
  rw [multiply_eq_body_exit_Z] at hmul
  intro q hq hw
  have hno := hmul.2 q (by rw [wires_append, Finset.mem_union]; exact Or.inl hw)
  rw [N1Routed.omit24_fix_UG q hq] at hno
  exact hno (List.mem_append_right _ hq)

theorem multiply_Stack_Z_raw_split (k : Nat) :
    multiply_Stack_Z_raw k = KCutStack.mulBeforeExit ++ KCutStack.tinyMulExit ++ mulAfterExit_Z k := by
  simp only [multiply_Stack_Z_raw, walkFalse450Ext24F_S, mixedFalse450Ext24F_S, forwardSuffix450P_S, exitNew450F_S,
    KCutStack.mulBeforeExit, KCutStack.tinyMulExit, mulAfterExit_Z,
    phasePlace_app_z, renameProgram_app_z, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

theorem multiply_Stack_Z_cut_spec (k : Nat) :
    ReadoutCut.CutM (multiply_Stack_Z k) (multiply_Stack_Z_raw k) 1 := by
  rw [multiply_Stack_Z_raw_split k]
  exact (((ReadoutCut.CutM.refl _).app (KCut.cutM_absorb KCutStack.okTinyMul)).app
    (ReadoutCut.CutM.refl _)).cast (by omega)

/-! ### C.4 Generic Semantic Combinators -/

theorem runEq_mid_any (A P1 P2 B : Program) (m : List Bool) (s : State)
    (hmid : ∀ mA mP, ∃ mP', run P1 mP (run A mA s) = run P2 mP' (run A mA s)) :
    ∃ m', run (A ++ P1 ++ B) m s = run (A ++ P2 ++ B) m' s := by
  let mA := m.take (measurementCount A)
  let mR := m.drop (measurementCount A)
  let mP := mR.take (measurementCount P1)
  let mB := mR.drop (measurementCount P1)
  obtain ⟨mP', hmP'⟩ := hmid mA mP
  refine ⟨WindowFieldJourney.joinTapes A mA (WindowFieldJourney.joinTapes P2 mP' mB), ?_⟩
  rw [List.append_assoc A P1 B, run_append A, run_append P1]
  rw [List.append_assoc A P2 B, WindowFieldJourney.joined, WindowFieldJourney.joined, hmP']

theorem runEq_rename_inj {f : Wire → Wire} (hf : Function.Injective f)
    {P1 P2 : Program} {s : State} {m : List Bool}
    (h : ∃ m', run P1 m (pullState f s) = run P2 m' (pullState f s)) :
    ∃ m', run (renameProgram f P1) m s = run (renameProgram f P2) m' s := by
  obtain ⟨m', hm'⟩ := h
  refine ⟨m', ?_⟩
  apply State.extensionality
  · have h1 := congrArg State.phase (run_rename f hf P1 m s)
    have h2 := congrArg State.phase (run_rename f hf P2 m' s)
    dsimp only [pullState] at h1 h2 ⊢
    exact h1.trans ((congrArg State.phase hm').trans h2.symm)
  · funext w
    by_cases hw : ∃ u, f u = w
    · obtain ⟨u, rfl⟩ := hw
      have h1 := congrFun (congrArg State.basis (run_rename f hf P1 m s)) u
      have h2 := congrFun (congrArg State.basis (run_rename f hf P2 m' s)) u
      dsimp only [pullState] at h1 h2 ⊢
      exact h1.trans ((congrFun (congrArg State.basis hm') u).trans h2.symm)
    · have hnot1 : w ∉ wires (renameProgram f P1) := by
        rw [renameProgram_support, Finset.mem_image]; rintro ⟨u, _, hu⟩; exact hw ⟨u, hu⟩
      have hnot2 : w ∉ wires (renameProgram f P2) := by
        rw [renameProgram_support, Finset.mem_image]; rintro ⟨u, _, hu⟩; exact hw ⟨u, hu⟩
      rw [run_preserves_outside _ m s w hnot1, run_preserves_outside _ m' s w hnot2]

theorem runEq_liftF {P1 P2 : Program} {s : State} {m : List Bool}
    (h : ∃ m', run P1 m (StairField2V3Seg.pullIn s) = run P2 m' (StairField2V3Seg.pullIn s)) :
    ∃ m', run (StairField2V3Entry.liftF P1) m s = run (StairField2V3Entry.liftF P2) m' s := by
  obtain ⟨m', hm'⟩ := h
  refine ⟨m', ?_⟩
  rw [StairField2V3Seg.liftF_run, StairField2V3Seg.liftF_run]
  exact congrArg StairField2V3Seg.pullOut hm'

theorem runEq_of_local_agree_ex {P1 P2 : Program} (hsub : wires P1 ⊆ wires P2)
    {s1 s2 : State} {m : List Bool}
    (hag : ∀ q ∈ wires P2, s1.basis q = s2.basis q)
    (h : ∃ m', run P1 m s2 = run P2 m' s2) :
    ∃ m', run P1 m s1 = run P2 m' s1 := by
  obtain ⟨m', hm'⟩ := h
  refine ⟨m', ?_⟩
  have h1 := Arithmetic.run_local_increment P1 s1 s2 m (fun q hq => hag q (hsub hq))
  have h2 := Arithmetic.run_local_increment P2 s1 s2 m' hag
  apply State.extensionality
  · have hp := h1.1
    rw [hm'] at hp
    have hph := hp.trans h2.1.symm
    have hxor : ∀ a b c : Bool, (a ^^ c) = (b ^^ c) → a = b := by decide
    have hxor2 : ∀ a b c d : Bool, (a ^^ c) = (b ^^ d) → c = d → a = b := by decide
    have h1' : ((run P1 m s1).phase ^^ s1.phase) = ((run P2 m' s1).phase ^^ s1.phase) := by
      have : ((run P2 m' s2).phase ^^ s2.phase) = ((run P2 m' s1).phase ^^ s1.phase) := h2.1.symm
      exact hp.trans this
    exact hxor _ _ _ h1'
  · funext q
    by_cases hq2 : q ∈ wires P2
    · by_cases hq1 : q ∈ wires P1
      · rw [h1.2 q hq1, hm', ← h2.2 q hq2]
      · rw [run_preserves_outside P1 m s1 q hq1, hag q hq2,
            ← run_preserves_outside P1 m s2 q hq1, hm', ← h2.2 q hq2]
    · have hq1 : q ∉ wires P1 := fun h => hq2 (hsub h)
      rw [run_preserves_outside P1 m s1 q hq1, run_preserves_outside P2 m' s1 q hq2]


end PartC

section PartD0

/-! ## Part D.0: Universal `pack425`/`pack450` Reversibility & `SimAt` Helpers -/

theorem pack_all_phys :
    GatePhysical pack380BodyG0 ∧ GatePhysical pack410BodyG0 ∧
    GatePhysical pack425BodyG0 ∧ GatePhysical pack450BodyG0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, p380, _, p410, _, p425, _⟩ :=
    W4_Q1518_ShadowBridge.checkpoint_bodies_physical
  have h := W4_Q1518_ShadowCodec450Core.newDiv450Core_phys
  unfold newDiv450Core at h
  rw [gatePhysical_append] at h
  exact ⟨p380, p410, p425, h.2⟩

theorem pack425_pack450_phys :
    GatePhysical pack425BodyG0 ∧ GatePhysical pack450BodyG0 :=
  ⟨pack_all_phys.2.2.1, pack_all_phys.2.2.2⟩

private theorem regValue_bit_eq {ws : List Wire} {b1 b2 : BasisState}
    (h : ECDSAAdd.regValue ws b1 = ECDSAAdd.regValue ws b2) :
    ∀ i (hi : i < ws.length), b1 (ws[i]) = b2 (ws[i]) := by
  induction ws with
  | nil => intro i hi; cases hi
  | cons w rest ih =>
    intro i hi
    change (if b1 w = true then 1 else 0) + 2 * ECDSAAdd.regValue rest b1 =
           (if b2 w = true then 1 else 0) + 2 * ECDSAAdd.regValue rest b2 at h
    have hmod : b1 w = b2 w ∧ ECDSAAdd.regValue rest b1 = ECDSAAdd.regValue rest b2 := by
      cases hb1 : b1 w <;> cases hb2 : b2 w <;> simp only [hb1, hb2, ↓reduceIte, Bool.false_eq_true] at h ⊢
      · exact ⟨trivial, by omega⟩
      · omega
      · omega
      · exact ⟨trivial, by omega⟩
    cases i with
    | zero => exact hmod.1
    | succ j => exact ih hmod.2 j (Nat.lt_of_succ_lt_succ hi)

theorem restState380_eq_on_sites {u v : Nat} {σ : Bool} {b1 b2 : BasisState}
    (h1 : RestState380 u v σ b1) (h2 : RestState380 u v σ b2) :
    ∀ q ∈ sites380All, q ≠ letter380F → b1 q = b2 q := by
  intro q hq hne
  unfold sites380All at hq
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with ((((rfl | rfl | rfl | rfl) | hS) | hD) | hC) | hA
  · exact absurd rfl hne
  · exact h1.hF3.trans h2.hF3.symm
  · exact h1.hF4.trans h2.hF4.symm
  · exact h1.hFN.trans h2.hFN.symm
  · simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range] at hS
    obtain ⟨i, hi, rfl⟩ := hS
    by_cases hi130 : i < 130
    · have hb := regValue_bit_eq (h1.hS.trans h2.hS.symm) i (by simp [StairCodec.reg, hi130])
      simpa only [StairCodec.reg, List.getElem_map, List.getElem_range] using hb
    · by_cases hi131 : i = 130
      · subst hi131; exact h1.hSign.trans h2.hSign.symm
      · have : i = 131 := by omega
        subst this; exact h1.hS131.trans h2.hS131.symm
  · exact (h1.hD0 q hD).trans (h2.hD0 q hD).symm
  · exact (h1.hC0 q hC).trans (h2.hC0 q hC).symm
  · simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range] at hA
    obtain ⟨i, hi, rfl⟩ := hA
    have hb := regValue_bit_eq (h1.hA.trans h2.hA.symm) i (by simp [StairCodec.reg, hi])
    simpa only [StairCodec.reg, List.getElem_map, List.getElem_range] using hb

theorem restState410_eq_on_sites {u v : Nat} {σ : Bool} {b1 b2 : BasisState}
    (h1 : RestState410 u v σ b1) (h2 : RestState410 u v σ b2) :
    ∀ q ∈ sites410All, q ≠ letter410F → b1 q = b2 q := by
  intro q hq hne
  unfold sites410All at hq
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with ((((rfl | rfl | rfl | rfl) | hS) | hD) | hC) | hA
  · exact absurd rfl hne
  · exact h1.hF3.trans h2.hF3.symm
  · exact h1.hF4.trans h2.hF4.symm
  · exact h1.hFN.trans h2.hFN.symm
  · simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range] at hS
    obtain ⟨i, hi, rfl⟩ := hS
    by_cases hi100 : i < 100
    · have hb := regValue_bit_eq (h1.hS.trans h2.hS.symm) i (by simp [StairCodec.reg, hi100])
      simpa only [StairCodec.reg, List.getElem_map, List.getElem_range] using hb
    · by_cases hi101 : i = 100
      · subst hi101; exact h1.hSign.trans h2.hSign.symm
      · have : i = 101 := by omega
        subst this; exact h1.hS101.trans h2.hS101.symm
  · exact (h1.hD0 q hD).trans (h2.hD0 q hD).symm
  · exact (h1.hC0 q hC).trans (h2.hC0 q hC).symm
  · simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range] at hA
    obtain ⟨i, hi, rfl⟩ := hA
    have hb := regValue_bit_eq (h1.hA.trans h2.hA.symm) i (by simp [StairCodec.reg, hi])
    simpa only [StairCodec.reg, List.getElem_map, List.getElem_range] using hb

attribute [local irreducible] ECDSAAdd.run pack380BodyG0 unpack380BodyG0 pack380BodyG0_Z
  pack410BodyG0 unpack410BodyG0 pack410BodyG0_Z in
theorem pack380_Z_of_rest_out (u v : Nat) (σ : Bool) (h : SkywalkAny 132 73 u v σ)
    (s_pre s_out : State)
    (hrun : ∀ mP, run pack380BodyG0 mP s_pre = s_out)
    (hrest : RestState380 u v σ s_out.basis) (mP : List Bool) :
    ∃ mP', run pack380BodyG0_Z mP s_pre = run pack380BodyG0 mP' s_pre := by
  obtain ⟨s_canon, hs_canon⟩ : ∃ z, run unpack380BodyG0 [] s_out = z := ⟨_, rfl⟩
  have hunp := W4_Q1518_ShadowSpec.unpack380BodyG0_spec u v σ h s_out [] hrest
  dsimp only at hunp
  rw [hs_canon] at hunp
  have hcanon_run : ∀ t, run pack380BodyG0 t s_canon = s_out := by
    intro t
    have hpk := W4_Q1518_ShadowSpec.pack380BodyG0_spec u v σ h s_canon t hunp.2.1 hunp.2.2.1
    dsimp only at hpk
    apply State.extensionality _ _ (hpk.1.trans hunp.1)
    funext q
    by_cases hlet : q = letter380F
    · subst hlet
      rw [run_preserves_outside pack380BodyG0 t s_canon letter380F W4_Q1518_Rejoin380.letter380F_avoid.1,
          ← hs_canon, run_preserves_outside unpack380BodyG0 [] s_out letter380F W4_Q1518_Rejoin380.letter380F_avoid.2]
    · by_cases hq : q ∈ sites380All
      · exact restState380_eq_on_sites hpk.2.1 hrest q hq hlet
      · exact (hpk.2.2 q hq).trans (hunp.2.2.2 q hq)
  have heq : s_pre = s_canon :=
    N1SeamACodec.run_forall_tape_inj pack380BodyG0 pack_all_phys.1 s_pre s_canon
      (fun t => (hrun t).trans (hcanon_run t).symm)
  rw [heq]
  exact pack380BodyG0_Z_eq u v σ h s_canon mP hunp.2.1 hunp.2.2.1

theorem pack380_Z_of_prefix_rest_out (Pre : Program) (u v : Nat) (σ : Bool)
    (h : SkywalkAny 132 73 u v σ) (s_in s_out : State)
    (hrun : ∀ m, run (Pre ++ pack380BodyG0) m s_in = s_out)
    (hrest : RestState380 u v σ s_out.basis) (m : List Bool) :
    ∃ m', run (Pre ++ pack380BodyG0_Z) m s_in = run (Pre ++ pack380BodyG0) m' s_in := by
  let mPre := m.take (measurementCount Pre)
  let mP := m.drop (measurementCount Pre)
  have hsuf : ∀ t, run pack380BodyG0 t (run Pre mPre s_in) = s_out :=
    N1SeamAMul.run_suffix_all Pre pack380BodyG0 s_in s_out hrun mPre
  obtain ⟨mP', hmP'⟩ := pack380_Z_of_rest_out u v σ h (run Pre mPre s_in) s_out hsuf hrest mP
  refine ⟨WindowFieldJourney.joinTapes Pre mPre mP', ?_⟩
  rw [run_append Pre pack380BodyG0_Z, WindowFieldJourney.joined, hmP']

attribute [local irreducible] ECDSAAdd.run pack380BodyG0 unpack380BodyG0 pack380BodyG0_Z
  pack410BodyG0 unpack410BodyG0 pack410BodyG0_Z in
theorem pack410_Z_of_rest_out (u v : Nat) (σ : Bool) (h : SkywalkAny 102 58 u v σ)
    (s_pre s_out : State)
    (hrun : ∀ mP, run pack410BodyG0 mP s_pre = s_out)
    (hrest : RestState410 u v σ s_out.basis) (mP : List Bool) :
    ∃ mP', run pack410BodyG0_Z mP s_pre = run pack410BodyG0 mP' s_pre := by
  obtain ⟨s_canon, hs_canon⟩ : ∃ z, run unpack410BodyG0 [] s_out = z := ⟨_, rfl⟩
  have hunp := W4_Q1518_ShadowSpec.unpack410BodyG0_spec u v σ h s_out [] hrest
  dsimp only at hunp
  rw [hs_canon] at hunp
  have hcanon_run : ∀ t, run pack410BodyG0 t s_canon = s_out := by
    intro t
    have hpk := W4_Q1518_ShadowSpec.pack410BodyG0_spec u v σ h s_canon t hunp.2.1 hunp.2.2.1
    dsimp only at hpk
    apply State.extensionality _ _ (hpk.1.trans hunp.1)
    funext q
    by_cases hlet : q = letter410F
    · subst hlet
      rw [run_preserves_outside pack410BodyG0 t s_canon letter410F W4_Q1518_Rejoin380.letter410F_avoid.1,
          ← hs_canon, run_preserves_outside unpack410BodyG0 [] s_out letter410F W4_Q1518_Rejoin380.letter410F_avoid.2]
    · by_cases hq : q ∈ sites410All
      · exact restState410_eq_on_sites hpk.2.1 hrest q hq hlet
      · exact (hpk.2.2 q hq).trans (hunp.2.2.2 q hq)
  have heq : s_pre = s_canon :=
    N1SeamACodec.run_forall_tape_inj pack410BodyG0 pack_all_phys.2.1 s_pre s_canon
      (fun t => (hrun t).trans (hcanon_run t).symm)
  rw [heq]
  exact pack410BodyG0_Z_eq u v σ h s_canon mP hunp.2.1 hunp.2.2.1

theorem pack410_Z_of_prefix_rest_out (Pre : Program) (u v : Nat) (σ : Bool)
    (h : SkywalkAny 102 58 u v σ) (s_in s_out : State)
    (hrun : ∀ m, run (Pre ++ pack410BodyG0) m s_in = s_out)
    (hrest : RestState410 u v σ s_out.basis) (m : List Bool) :
    ∃ m', run (Pre ++ pack410BodyG0_Z) m s_in = run (Pre ++ pack410BodyG0) m' s_in := by
  let mPre := m.take (measurementCount Pre)
  let mP := m.drop (measurementCount Pre)
  have hsuf : ∀ t, run pack410BodyG0 t (run Pre mPre s_in) = s_out :=
    N1SeamAMul.run_suffix_all Pre pack410BodyG0 s_in s_out hrun mPre
  obtain ⟨mP', hmP'⟩ := pack410_Z_of_rest_out u v σ h (run Pre mPre s_in) s_out hsuf hrest mP
  refine ⟨WindowFieldJourney.joinTapes Pre mPre mP', ?_⟩
  rw [run_append Pre pack410BodyG0_Z, WindowFieldJourney.joined, hmP']

theorem restState450_eq_on_sites {u v : Nat} {σ : Bool} {b1 b2 : BasisState}
    (h1 : RestState450 u v σ b1) (h2 : RestState450 u v σ b2) :
    ∀ q ∈ sites450BodyG0, b1 q = b2 q := by
  intro q hq
  unfold sites450BodyG0 at hq
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with ((((rfl | rfl | rfl) | hS) | hD) | hC) | hA
  · exact h1.hF3.trans h2.hF3.symm
  · exact h1.hF4.trans h2.hF4.symm
  · exact h1.hFN.trans h2.hFN.symm
  · simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range] at hS
    obtain ⟨i, hi, rfl⟩ := hS
    by_cases hi60 : i < 60
    · have hb := regValue_bit_eq (h1.hS.trans h2.hS.symm) i (by simp [StairCodec.reg, hi60])
      simp only [StairCodec.reg, List.getElem_map, List.getElem_range] at hb
      have hSe : codecLayout450.S = layout450Q1518.S := by rw [codecLayout450.eq_def]
      rw [hSe] at hb; exact hb
    · by_cases hi61 : i = 60
      · subst hi61; exact h1.hSign.trans h2.hSign.symm
      · have : i = 61 := by omega
        subst this; exact h1.hS61.trans h2.hS61.symm
  · exact (h1.hD0 q hD).trans (h2.hD0 q hD).symm
  · exact (h1.hC0 q hC).trans (h2.hC0 q hC).symm
  · simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range] at hA
    obtain ⟨i, hi, rfl⟩ := hA
    have hb := regValue_bit_eq (h1.hA.trans h2.hA.symm) i (by simp [StairCodec.reg, hi])
    simp only [StairCodec.reg, List.getElem_map, List.getElem_range] at hb
    have hAe : codecLayout450.A = layout450Q1518.A := by rw [codecLayout450.eq_def]
    rw [hAe] at hb; exact hb

attribute [local irreducible] ECDSAAdd.run pack425BodyG0 unpack425BodyG0 pack425BodyG0_Z
  pack450BodyG0 unpack450BodyG0 pack450BodyG0_Z in
theorem pack425_Z_of_rest_out (u v : Nat) (σ : Bool) (h : SkywalkAny 87 51 u v σ)
    (s_pre s_out : State)
    (hrun : ∀ mP, run pack425BodyG0 mP s_pre = s_out)
    (hrest : RestState425 u v σ s_out.basis) (mP : List Bool) :
    ∃ mP', run pack425BodyG0_Z mP s_pre = run pack425BodyG0 mP' s_pre := by
  obtain ⟨s_canon, hs_canon⟩ : ∃ z, run unpack425BodyG0 [] s_out = z := ⟨_, rfl⟩
  have hunp := N1SeamACodec.unpack425BodyG0_spec u v σ h s_out [] hrest
  dsimp only at hunp
  rw [hs_canon] at hunp
  have hcanon_run : ∀ t, run pack425BodyG0 t s_canon = s_out := by
    intro t
    have hpk := N1SeamACodec.pack425BodyG0_spec u v σ h s_canon t hunp.2.1 hunp.2.2.1
    dsimp only at hpk
    apply State.extensionality _ _ (hpk.1.trans hunp.1)
    funext q
    by_cases hq : q ∈ N1SeamACodec.sites425BodyG0
    · exact N1SeamACodec.restState425_eq_on_sites hpk.2.1 hrest q hq
    · exact (hpk.2.2 q hq).trans (hunp.2.2.2 q hq)
  have heq : s_pre = s_canon :=
    N1SeamACodec.run_forall_tape_inj pack425BodyG0 pack425_pack450_phys.1 s_pre s_canon
      (fun t => (hrun t).trans (hcanon_run t).symm)
  rw [heq]
  exact pack425BodyG0_Z_eq u v σ h s_canon mP hunp.2.1 hunp.2.2.1

theorem pack425_Z_of_prefix_rest_out (Pre : Program) (u v : Nat) (σ : Bool)
    (h : SkywalkAny 87 51 u v σ) (s_in s_out : State)
    (hrun : ∀ m, run (Pre ++ pack425BodyG0) m s_in = s_out)
    (hrest : RestState425 u v σ s_out.basis) (m : List Bool) :
    ∃ m', run (Pre ++ pack425BodyG0_Z) m s_in = run (Pre ++ pack425BodyG0) m' s_in := by
  let mPre := m.take (measurementCount Pre)
  let mP := m.drop (measurementCount Pre)
  have hsuf : ∀ t, run pack425BodyG0 t (run Pre mPre s_in) = s_out :=
    N1SeamAMul.run_suffix_all Pre pack425BodyG0 s_in s_out hrun mPre
  obtain ⟨mP', hmP'⟩ := pack425_Z_of_rest_out u v σ h (run Pre mPre s_in) s_out hsuf hrest mP
  refine ⟨WindowFieldJourney.joinTapes Pre mPre mP', ?_⟩
  rw [run_append Pre pack425BodyG0_Z, WindowFieldJourney.joined, hmP']

attribute [local irreducible] ECDSAAdd.run pack425BodyG0 unpack425BodyG0 pack425BodyG0_Z
  pack450BodyG0 unpack450BodyG0 pack450BodyG0_Z in
theorem pack450_Z_of_rest_out (u v : Nat) (σ : Bool) (h : SkywalkAny 62 39 u v σ)
    (s_pre s_out : State)
    (hrun : ∀ mP, run pack450BodyG0 mP s_pre = s_out)
    (hrest : RestState450 u v σ s_out.basis) (mP : List Bool) :
    ∃ mP', run pack450BodyG0_Z mP s_pre = run pack450BodyG0 mP' s_pre := by
  obtain ⟨s_canon, hs_canon⟩ : ∃ z, run unpack450BodyG0 [] s_out = z := ⟨_, rfl⟩
  have hunp := W4_Q1518_ShadowCodec450.unpack450BodyG0_spec u v σ h s_out [] hrest
  dsimp only at hunp
  rw [hs_canon] at hunp
  have hcanon_run : ∀ t, run pack450BodyG0 t s_canon = s_out := by
    intro t
    have hpk := W4_Q1518_ShadowCodec450.pack450BodyG0_spec u v σ h s_canon t hunp.2.1 hunp.2.2.1
    dsimp only at hpk
    apply State.extensionality _ _ (hpk.1.trans hunp.1)
    funext q
    by_cases hq : q ∈ sites450BodyG0
    · exact restState450_eq_on_sites hpk.2.1 hrest q hq
    · exact (hpk.2.2 q hq).trans (hunp.2.2.2 q hq)
  have heq : s_pre = s_canon :=
    N1SeamACodec.run_forall_tape_inj pack450BodyG0 pack425_pack450_phys.2 s_pre s_canon
      (fun t => (hrun t).trans (hcanon_run t).symm)
  rw [heq]
  exact pack450BodyG0_Z_eq u v σ h s_canon mP hunp.2.1 hunp.2.2.1

theorem pack450_Z_of_prefix_rest_out (Pre : Program) (u v : Nat) (σ : Bool)
    (h : SkywalkAny 62 39 u v σ) (s_in s_out : State)
    (hrun : ∀ m, run (Pre ++ pack450BodyG0) m s_in = s_out)
    (hrest : RestState450 u v σ s_out.basis) (m : List Bool) :
    ∃ m', run (Pre ++ pack450BodyG0_Z) m s_in = run (Pre ++ pack450BodyG0) m' s_in := by
  let mPre := m.take (measurementCount Pre)
  let mP := m.drop (measurementCount Pre)
  have hsuf : ∀ t, run pack450BodyG0 t (run Pre mPre s_in) = s_out :=
    N1SeamAMul.run_suffix_all Pre pack450BodyG0 s_in s_out hrun mPre
  obtain ⟨mP', hmP'⟩ := pack450_Z_of_rest_out u v σ h (run Pre mPre s_in) s_out hsuf hrest mP
  refine ⟨WindowFieldJourney.joinTapes Pre mPre mP', ?_⟩
  rw [run_append Pre pack450BodyG0_Z, WindowFieldJourney.joined, hmP']

theorem simAt_of_ex {t : State} {P Q : Program}
    (h : ∀ m, ∃ m', run P m t = run Q m' t) : N1KM.SimAt t P Q := by
  intro m
  obtain ⟨m1, hm1⟩ := h m
  obtain ⟨m2, hlen, hrun⟩ := N1KM.exists_tape_len Q m1 t
  exact ⟨m2, hlen, hm1.trans hrun⟩

theorem simAt_trans_z {t : State} {P Q R : Program}
    (h1 : N1KM.SimAt t P Q) (h2 : N1KM.SimAt t Q R) : N1KM.SimAt t P R := by
  intro m
  obtain ⟨m1, _, e1⟩ := h1 m
  obtain ⟨m2, hlen, e2⟩ := h2 m1
  exact ⟨m2, hlen, e1.trans e2⟩

theorem simAt_row_z {t : State} {P Q : Program}
    (h : ∀ m, ∃ m', run P m (N1KM.rowPull t) = run Q m' (N1KM.rowPull t)) :
    N1KM.SimAt t (N1KM.rowP P) (N1KM.rowP Q) := by
  apply simAt_of_ex
  intro m
  obtain ⟨m', hm'⟩ := h m
  refine ⟨m', ?_⟩
  have hP : N1KM.rowP P = StairField2V3Entry.liftF P := rfl
  have hQ : N1KM.rowP Q = StairField2V3Entry.liftF Q := rfl
  have hPull : N1KM.rowPull t = StairField2V3Seg.pullIn t :=
    State.extensionality _ _ rfl (funext fun _ => rfl)
  rw [hP, hQ, StairField2V3Seg.liftF_run, StairField2V3Seg.liftF_run, ← hPull, hm']


end PartD0

section PartDMul

/-! ## Part D.1: Multiply Semantic Proof (`mulRunEq_Z`, 7 sites = `-38 T, -37 M`) -/

def archiveSeg450Ext24Mul_Z_noRS : Program :=
  newMul450Core_Z ++
    renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' postCore450Mul_noRS) ++
    pack425BodyG0_Z

def cutRow410Mul_Z_noRS : Program :=
  (signErasePay (signPayUpTo 84) ++
    oten87_24 83 true ++
    hostedPacket24NoEp (hosts1518 87 false) (depth1518 87 false) 82 ++
    signBracketPay (signPayUpToOpen 84 82)) ++
    unpack425BodyG0_Z ++ move87To102Full ++ N1KM.core410To425R_noRS ++ pack410BodyG0_Z

def cutRow380Mul_Z_noRS : Program :=
  row380PacketsMul ++ unpack410BodyG0_Z ++ move102To132Full ++
    N1KM.core380To410R_noRS ++ moveF3_380_out ++ pack380BodyG0_Z

def S6_Z : Program := N1KM.rowP archiveSeg450Ext24Mul_Z_noRS
def S7_Z : Program := N1KM.rowP cutRow410Mul_Z_noRS
def S8_Z : Program := N1KM.rowP cutRow380Mul_Z_noRS
def S9_Z : Program := renameProgram phaseHost firstUnpack380Head_Z

def mulRawNoRS_Z (k : Nat) : Program :=
  N1KM.frame N1KM.S0 N1KM.S1 N1KM.S2 N1KM.S3 N1KM.S4 N1KM.S5 S6_Z S7_Z S8_Z S9_Z k

private theorem pullState_basis_z (f : Wire → Wire) (st : State) (q : Wire) :
    (pullState f st).basis q = st.basis (f q) := rfl

private theorem ren_app_m (f : Wire → Wire) (A B : Program) :
    renameProgram f (A ++ B) = renameProgram f A ++ renameProgram f B := List.map_append

private theorem fld_app_m (A B : Program) :
    StairSchedule.fieldRename (A ++ B) = StairSchedule.fieldRename A ++ StairSchedule.fieldRename B := by
  simp only [StairSchedule.fieldRename, StairSchedule.parityRename, renameProgram, List.map_append]

/-! ### Step 1: `mulRaw_Z k` → `mulRawNoRS_Z k` (`N1KDd.Sim`) -/

private theorem archiveSeg450Mul_Z_sim
    (hUnl : N1KDd.Sim (renameProgram TailB2.phiSeg87' unleaveXE5_S)
      (renameProgram TailB2.phiSeg87' (ccxToCxAt 168 false (ccxToCxAt 82 true Shadow20.MergeCut_h31.unleaveXE5_h31))))
    (hE45R : N1KDd.Sim (renameProgram TailB2.phiSeg87' edge45P_newR_S.flatten)
      (renameProgram TailB2.phiSeg87' Shadow20.MergeCut_h31.edge45P_h31.newR.flatten)) :
    N1KDd.Sim archiveSeg450Ext24Mul_Z archiveSeg450Ext24Mul_Z_noRS := by
  unfold archiveSeg450Ext24Mul_Z archiveSeg450Ext24Mul_Z_noRS postCore450Mul_S postCore450Mul_noRS
  refine ((N1KDd.Sim.refl _).app ?_).app (N1KDd.Sim.refl _)
  apply N1KDd.Sim.rename_inj _ (Equiv.injective _)
  simp only [Six505.rename_append]
  refine (((N1KDd.Sim.refl _).app hUnl).app ?_).app (N1KDd.Sim.refl _)
  simp only [List.flatten_append, Six505.rename_append]
  exact ((N1KDd.Sim.refl _).app hE45R).app (N1KDd.Sim.refl _)

theorem mulRaw_Z_sim_noRS
    (hUnl : N1KDd.Sim (renameProgram TailB2.phiSeg87' unleaveXE5_S)
      (renameProgram TailB2.phiSeg87' (ccxToCxAt 168 false (ccxToCxAt 82 true Shadow20.MergeCut_h31.unleaveXE5_h31))))
    (hE45R : N1KDd.Sim (renameProgram TailB2.phiSeg87' edge45P_newR_S.flatten)
      (renameProgram TailB2.phiSeg87' Shadow20.MergeCut_h31.edge45P_h31.newR.flatten))
    (k : Nat) :
    N1KDd.Sim (mulRaw_Z k) (mulRawNoRS_Z k) := by
  have hen : N1KDd.exitNew450F_noRS = N1KM.exitNew450F_noRS := by
    unfold N1KDd.exitNew450F_noRS N1KM.exitNew450F_noRS; rfl
  have hfs : N1KDd.forwardSuffix450P_noRS = N1KM.forwardSuffix450P_noRS := by
    unfold N1KDd.forwardSuffix450P_noRS N1KM.forwardSuffix450P_noRS; rw [hen]
  have hmix : N1KDd.mixedFalse450Ext24F_noRS = N1KM.mixedFalse450Ext24F_noRS := by
    unfold N1KDd.mixedFalse450Ext24F_noRS N1KM.mixedFalse450Ext24F_noRS; rw [hfs]
  have hS0 : N1KM.S0 = renameProgram phaseHost (N1KDd.walkFalse450Ext24F_noRS 54) := by
    unfold N1KM.S0 N1KM.walkFalse450Ext24F_noRS N1KDd.walkFalse450Ext24F_noRS; rw [hmix]
  have hc410 : N1KDd.core410To425R_noRS = N1KM.core410To425R_noRS := by
    unfold N1KDd.core410To425R_noRS N1KM.core410To425R_noRS; rfl
  have hc380 : N1KDd.core380To410R_noRS = N1KM.core380To410R_noRS := by
    unfold N1KDd.core380To410R_noRS N1KM.core380To410R_noRS; rfl
  have hframe : mulRawNoRS_Z k =
      renameProgram phaseHost (Stair44Kernel.firstR ++ N1KDd.walkFalse450Ext24F_noRS 54 ++ Stair44Outer.forwardEnd) ++
      (WindowFieldParity.setup ++ StairSchedule.hostedX ++
        StairSchedule.fieldRename exitLowPrefix_Stack ++
        setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
        StairSchedule.fieldRename
          (renameProgram Prefix1590.borrow
            (reverseLastExt24_PC ++
              cutRowHighMul_PC 22 12 490 500 98 2 ++
              cutRowHighMul_PC 32 22 480 490 96 2 ++
              cutRowHighMul_PC 47 32 465 480 93 3 ++
              cutRowHighMul_PC 62 47 450 465 90 3 ++
              (archivePacketsExt24R ++ archiveSeg450Ext24Mul_Z_noRS) ++
              cutRow410Mul_Z_noRS ++
              cutRow380Mul_Z_noRS ++
              group75SignExt24 false) ++
            FourScratchWindow.unprefix ++ firstPacketQ1518 false)) ++
      renameProgram phaseHost (firstUnpack380Head_Z ++ walkTrue380R_Opt ++
        renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k)) := by
    unfold mulRawNoRS_Z N1KM.frame
    rw [hS0]
    unfold N1KM.S1 N1KM.S2 N1KM.S3 N1KM.S4 N1KM.S5 S6_Z S7_Z S8_Z S9_Z
      N1KM.cA0 N1KM.cA1 N1KM.cA6 N1KM.cA9 N1KM.cA10 N1KM.win1 N1KM.rowP
    simp only [exitLowPrefix_Stack, ren_app_m, fld_app_m, List.append_assoc]
  rw [hframe]
  unfold mulRaw_Z exitFieldHosted_Z exitHeadSuffix_Z archiveRow450Ext24Mul_Z
  refine (N1KDd.Sim.app (N1KDd.Sim.rename_inj _ (Equiv.injective _)
      (((N1KDd.Sim.refl _).app (N1KDd.walkFalse450Ext24F_S_sim 54)).app (N1KDd.Sim.refl _)))
    ?_).app (N1KDd.Sim.rename_inj _ (Equiv.injective _)
      (((N1KDd.Sim.refl _).app N1KDd.walkTrue380R_S_sim).app (N1KDd.Sim.refl _)))
  refine (N1KDd.Sim.refl _).app (N1KDd.Sim.fieldRename
    ((((N1KDd.Sim.rename_inj _ (Equiv.injective _) ?_).app (N1KDd.Sim.refl _)).app (N1KDd.Sim.refl _))))
  refine (((((N1KDd.Sim.refl _).app ((N1KDd.Sim.refl _).app (archiveSeg450Mul_Z_sim hUnl hE45R))).app ?_).app ?_).app
    (N1KDd.Sim.refl _))
  · unfold cutRow410Mul_Z cutRow410Mul_Z_noRS; rw [← hc410]
    exact ((N1KDd.Sim.refl _).app N1KDd.core410To425R_S_sim).app (N1KDd.Sim.refl _)
  · unfold cutRow380Mul_Z cutRow380Mul_Z_noRS; rw [← hc380]
    exact (((N1KDd.Sim.refl _).app N1KDd.core380To410R_S_sim).app (N1KDd.Sim.refl _)).app (N1KDd.Sim.refl _)

/-! ### Step 2: Window 9 (`win9_Z`, M7: `unpack380BodyG0_Z`, `-7 T`) -/

theorem win9_Z (k : Nat) : N1KM.WinOK k N1KM.VP9 S9_Z N1KM.V9 := by
  intro o ho m
  obtain ⟨u, v, σ, hsky, hrest⟩ := N1KM.sup9 k o ho m
  apply simAt_of_ex
  intro m9
  unfold S9_Z N1KM.V9
  apply runEq_rename_inj Rolling1588Lifetime.phaseHost.injective
  have h1 : ∃ m1, run firstUnpack380Head_Z m9 (pullState phaseHost (run N1KM.VP9 m o)) =
      run firstUnpack380Head_S m1 (pullState phaseHost (run N1KM.VP9 m o)) := by
    unfold firstUnpack380Head_Z firstUnpack380Head_S
    have hZ := runEq_mid_any [] (renameProgram phaseRelabel unpack380BodyG0_Z)
      (renameProgram phaseRelabel unpack380BodyG0_S) phaseBReturn132Full m9
      (pullState phaseHost (run N1KM.VP9 m o)) (fun _ mP => by
        exact runEq_rename_inj StairPhysicalV3.phaseRelabel_injective
          (unpack380BodyG0_Z_eq u v σ hsky _ mP hrest))
    simpa only [List.nil_append] using hZ
  obtain ⟨m1, hm1⟩ := h1
  exact ⟨m1, hm1.trans (W4_N1_Total.run_firstUnpack380Head_S_eq u v σ hsky _ m1 hrest)⟩

/-! ### Step 3: Window 8 (`win8_Z`, M5: `unpack410BodyG0_Z` `-4 T` + M6: `pack380BodyG0_Z` `-6 T`) -/

private theorem cut380Pre_eq_from_pre8 (s : State) (h : N1KM.Pre8 s) (m : List Bool) :
    ∃ m', run (row380PacketsMul ++ unpack410BodyG0_Z ++ move102To132Full ++
        N1KM.core380To410R_noRS ++ moveF3_380_out) m s =
      run (row380PacketsMul ++ unpack410BodyG0 ++ move102To132Full ++
        renameProgram phiSeg132' core380To410R_Opt ++ moveF3_380_out) m' s := by
  -- Step 8a (M5): `unpack410BodyG0_Z` -> `unpack410BodyG0_S`
  have hS1 : ∃ m1,
      run (row380PacketsMul ++ unpack410BodyG0_Z ++
        (move102To132Full ++ N1KM.core380To410R_noRS ++ moveF3_380_out)) m s =
      run (row380PacketsMul ++ unpack410BodyG0_S ++
        (move102To132Full ++ N1KM.core380To410R_noRS ++ moveF3_380_out)) m1 s :=
    runEq_mid_any row380PacketsMul unpack410BodyG0_Z unpack410BodyG0_S _ m s (fun m1 mP => by
      obtain ⟨u, v, σ, hsky, hrest⟩ := h.rest m1
      exact unpack410BodyG0_Z_eq u v σ hsky _ mP hrest)
  obtain ⟨m1, hm1⟩ := hS1
  -- Step 8b: `N1KM.cut380_eqFrom` prefix (`unpack410BodyG0_S` -> `unpack410BodyG0`, `core380To410R_noRS` -> `core380To410R_Opt`)
  have hEq : N1KM.EqFrom s
      (row380PacketsMul ++ unpack410BodyG0_S ++ move102To132Full ++ N1KM.core380To410R_noRS ++ moveF3_380_out)
      (row380PacketsMul ++ unpack410BodyG0 ++ move102To132Full ++ renameProgram phiSeg132' core380To410R_Opt ++ moveF3_380_out) := by
    rw [N1KM.core380R_split.1, N1KM.core380R_split.2]
    refine N1KM.EqFrom.app_same ?_ _
    refine N1KM.EqFrom.app (N1KM.EqFrom.app_same (N1KM.EqFrom.app (N1KM.EqFrom.refl _ _) N1KM.unpack410BodyG0_S_mc ?_) _) ?_ ?_
    · intro mA mU
      obtain ⟨u, v, σ, hsky, hrest⟩ := h.rest mA
      exact W4_N1_Total.run_unpack410BodyG0_S_eq u v σ hsky _ mU hrest
    · simp only [measurementCount_append, (renameProgram_counts _ _).2, N1KM.dropCtlW_mc]
    · intro mA mE
      rw [run_append (renameProgram phiSeg132' N1KM.head380R), run_append (renameProgram phiSeg132' N1KM.head380R)]
      apply W4_N1_Total.run_enterInvP15E_e1_dropCtlW
      rw [run_append (row380PacketsMul ++ unpack410BodyG0), run_append row380PacketsMul]
      exact h.zero _ _ _ _
  refine ⟨m1, ?_⟩
  simp only [List.append_assoc] at hm1 ⊢
  rw [hm1]
  have h2 := hEq.2 m1
  simp only [List.append_assoc] at h2
  exact h2

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.measurementCount renameProgram
  StairField13V3.cut N1Mul.before21N1 W4_Q1518_Assembly.cutRow410Mul
  W4_Q1518_Assembly.row410PacketsMul N1Mul.cut410WalkR W4_Q1518_Assembly.row380PacketsMul
  N1Mul.uAfter380Walk N1Mul.open380 N1KM.VP8 N1KM.rowPull
  unpack410BodyG0 unpack410BodyG0_S unpack410BodyG0_Z
  pack380BodyG0 pack380BodyG0_Z move102To132Full moveF3_380_out
  N1KM.core380To410R_noRS core380To410R_Opt core380To410R'
  N1Mul.cut380WalkR cutRow380Mul_Z_noRS cutRow380Mul_Opt in
theorem win8_Z (k : Nat) : N1KM.WinOK k N1KM.VP8 S8_Z N1KM.V8 := by
  intro o ho m
  have hsup8 := N1KM.sup8 k o ho m
  obtain ⟨s, F, ag, hv⟩ := ho
  obtain ⟨t1, m410, hvp8⟩ := ECDSAAdd.Entrant.N1KM.vp8_run_eq ⟨s, F, ag, hv⟩ m
  obtain ⟨u21, r21, fit21, rel21⟩ := N1Mul.mulN1_cut21 N1Row450.row450N1_proved k F ag hv t1
  obtain ⟨u0, pair0⟩ := N1Mul.opening24_pair k F ag []
  obtain ⟨rb, hist⟩ := ExteriorEntryCut.history (W4_Opening450StockPair.old_opening_pair k F ag u0 pair0).labels
  obtain ⟨raw0, stage0, matched0⟩ := W3_ContractsB3.multiplicationStockPackedWitness k F []
  obtain ⟨a21, ha21⟩ : ∃ z, run N1Mul.before21N1 t1 o = z := ⟨_, rfl⟩
  rw [ha21] at fit21 hvp8
  have I : N1Walk380.TransferIn k F a21 r21 raw0 u21 [] := ⟨rb, hist, fit21, rel21, stage0, matched0⟩
  have good := StockWalkEndpoints.bounds F.x F.x_pos F.x_lt
  have norm := StockNativeCompare.normalized true F.x good
  have hclear01 := W3_ContractsB3.stage45_clear01 F.x raw0 stage0
  let mP := m410.take (measurementCount W4_Q1518_Assembly.row410PacketsMul)
  let mW := m410.drop (measurementCount W4_Q1518_Assembly.row410PacketsMul)
  have hpull : N1KM.rowPull (run N1KM.VP8 m o) =
      run N1Mul.cut410WalkR mW (run W4_Q1518_Assembly.row410PacketsMul mP (StairField2V3Seg.pullIn a21)) := by
    rw [ECDSAAdd.Entrant.N1KM.rowPull_eq_pullIn, hvp8, StairField2V3RecScratch.pullIn_liftF, N1Walk380.cutRow410_split, run_append]
  have hp2 : ∀ (m1 : List Bool) (q : Wire), N1Walk380.classW2 q = true →
      (run row380PacketsMul m1 (N1KM.rowPull (run N1KM.VP8 m o))).basis q =
        (N1Mul.uAfter380Walk [] [] raw0).basis (StairPhysicalLayout.phaseRelabel q) := by
    intro m1 q hq
    rw [hpull]
    exact N1Walk380.atP2Outlet W4_N1_Walk410Mul.walk410MulN1 N1Row410.row410StepSpec_proved
      N1AfterP2.afterP2H ECDSAAdd.Entrant.N1KM.walk410ScratchN1 N1Walk380Act.bank77 ECDSAAdd.Entrant.N1KM.inletOwnN1 ECDSAAdd.Entrant.N1KM.raw410N1
      k F a21 r21 raw0 u21 [] mP mW m1 I q hq
  unfold S8_Z N1KM.V8
  apply simAt_row_z
  intro m8
  obtain ⟨preZ, hpreZ⟩ : ∃ P, row380PacketsMul ++ unpack410BodyG0_Z ++ move102To132Full ++ N1KM.core380To410R_noRS ++ moveF3_380_out = P := ⟨_, rfl⟩
  obtain ⟨preOpt, hpreOpt⟩ : ∃ P, row380PacketsMul ++ unpack410BodyG0 ++ move102To132Full ++ renameProgram phiSeg132' core380To410R_Opt ++ moveF3_380_out = P := ⟨_, rfl⟩
  have hsplitZ : cutRow380Mul_Z_noRS = preZ ++ pack380BodyG0_Z := by
    rw [← hpreZ]; unfold cutRow380Mul_Z_noRS; rfl
  have hsplitOpt : cutRow380Mul_Opt = preOpt ++ pack380BodyG0 := by
    rw [← hpreOpt]; unfold cutRow380Mul_Opt; rfl
  rw [hsplitZ, hsplitOpt, run_append preZ]
  obtain ⟨mPre', hmPre'⟩ := cut380Pre_eq_from_pre8 (N1KM.rowPull (run N1KM.VP8 m o)) hsup8 (m8.take (measurementCount preZ))
  rw [hpreZ, hpreOpt] at hmPre'
  rw [hmPre']
  -- Now replace `pack380BodyG0_Z` -> `pack380BodyG0` on `run preOpt mPre' (rowPull (run VP8 m o))`!
  obtain ⟨wPreOpt, hwPreOpt⟩ : ∃ P, unpack410BodyG0 ++ move102To132Full ++ renameProgram phiSeg132' core380To410R_Opt ++ moveF3_380_out = P := ⟨_, rfl⟩
  obtain ⟨wPre, hwPre⟩ : ∃ P, unpack410BodyG0 ++ move102To132Full ++ renameProgram phiSeg132' core380To410R' ++ moveF3_380_out = P := ⟨_, rfl⟩
  have hRelPre : Shadow20.MergeCut.Rel 14 wPreOpt wPre := by
    rw [← hwPreOpt, ← hwPre]
    exact N1Cuts404.Rel_cong_left
      (N1Cuts404.Rel_cong_last (N1Cuts404.rel395_renameOn_op _ N1Cuts404.rel_core380R N1Cuts404.phi_core380R'))
  have hpreOptSplit : preOpt = row380PacketsMul ++ wPreOpt := by
    rw [← hpreOpt, ← hwPreOpt]; simp only [List.append_assoc]
  have hwalkRSplit : N1Mul.cut380WalkR = wPre ++ pack380BodyG0 := by
    rw [← hwPre]; unfold N1Mul.cut380WalkR; rfl
  obtain ⟨mRow, hmRow⟩ : ∃ t, mPre'.take (measurementCount row380PacketsMul) = t := ⟨_, rfl⟩
  obtain ⟨mWalk, hmWalk⟩ : ∃ t, mPre'.drop (measurementCount row380PacketsMul) = t := ⟨_, rfl⟩
  obtain ⟨mPk, hmPk⟩ : ∃ t, m8.drop (measurementCount preZ) = t := ⟨_, rfl⟩
  rw [hmPk]
  obtain ⟨stRow, hstRow⟩ : ∃ z, run row380PacketsMul mRow (N1KM.rowPull (run N1KM.VP8 m o)) = z := ⟨_, rfl⟩
  obtain ⟨stU, hstU⟩ : ∃ z, pullState StairPhysicalLayout.phaseRelabel (N1Mul.uAfter380Walk [] [] raw0) = z := ⟨_, rfl⟩
  have hstPre : run preOpt mPre' (N1KM.rowPull (run N1KM.VP8 m o)) = run wPre mWalk stRow := by
    rw [hpreOptSplit, run_append row380PacketsMul, hmRow, hmWalk, hstRow, hRelPre.run_eq]
  have hAgreeWalk : ∀ q ∈ wires N1Mul.cut380WalkR, stRow.basis q = stU.basis q := fun q hq => by
    rw [← hstRow, ← hstU, pullState_basis_z]
    exact hp2 mRow q (N1Walk380.w2_classW2 q hq)
  have hAgreePre : ∀ q ∈ wires wPre, stRow.basis q = stU.basis q := fun q hq =>
    hAgreeWalk q (by rw [hwalkRSplit, wires_append, Finset.mem_union]; exact Or.inl hq)
  have hAgreePk : ∀ q ∈ wires pack380BodyG0, (run wPre mWalk stRow).basis q = (run wPre mWalk stU).basis q := by
    intro q hq
    by_cases hw : q ∈ wires wPre
    · exact (Arithmetic.run_local_increment wPre stRow stU mWalk hAgreePre).2 q hw
    · rw [run_preserves_outside wPre mWalk stRow q hw, run_preserves_outside wPre mWalk stU q hw]
      exact hAgreeWalk q (by rw [hwalkRSplit, wires_append, Finset.mem_union]; exact Or.inr hq)
  -- Stock `cut380WalkR` on `stU` = `pullState phaseRelabel (open380 raw0)` (which satisfies `RestState380`)!
  have hStockRun : ∀ mR, run (wPre ++ pack380BodyG0) mR stU =
      pullState StairPhysicalLayout.phaseRelabel (N1Mul.open380 raw0) := by
    intro mR
    rw [← hwalkRSplit, ← hstU]
    have hO := N1Walk380Act.walk380Mul_of_rejoin F.x good raw0 stage0 norm hclear01 [] [] mR
    have hren := run_rename StairPhysicalLayout.phaseRelabel StairPhysicalV3.phaseRelabel_injective
      N1Mul.cut380WalkR mR (N1Mul.uAfter380Walk [] [] raw0)
    unfold N1Mul.open380
    exact hren.symm.trans (congrArg (pullState StairPhysicalLayout.phaseRelabel) hO)
  obtain ⟨u380, v380, σ380, hSky380, hRest380⟩ := ECDSAAdd.Entrant.N1KM.open380_rest380 F.x good raw0 stage0 norm
  have hPkU : ∃ mPk', run pack380BodyG0_Z mPk (run wPre mWalk stU) =
      run pack380BodyG0 mPk' (run wPre mWalk stU) :=
    pack380_Z_of_rest_out u380 v380 σ380 hSky380 (run wPre mWalk stU)
      (pullState StairPhysicalLayout.phaseRelabel (N1Mul.open380 raw0))
      (N1SeamAMul.run_suffix_all wPre pack380BodyG0 stU _ hStockRun mWalk) hRest380 mPk
  obtain ⟨mPk', hmPk'⟩ := runEq_of_local_agree_ex pack380BodyG0_Z_wires_sub hAgreePk hPkU
  refine ⟨WindowFieldJourney.joinTapes preOpt mPre' mPk', ?_⟩
  rw [WindowFieldJourney.joined, hstPre, hmPk']

/-! ### Step 4: Window 7 (`win7_Z`, M3: `unpack425BodyG0_Z` `-6 T` + M4: `pack410BodyG0_Z` `-4 T`) -/

private def M2_7_Z : Program :=
  unpack425BodyG0_Z ++ move87To102Full ++ renameProgram phiSeg102' (Shadow7.exitRestoreP 425 true)

private def B7_Z_noRS : Program :=
  ECDSAAdd.Entrant.N1KM.B7_mid ++
    renameProgram phiSeg102' (dropCtlW 425 (Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e3)) ++
    pack410BodyG0_Z

private def cutRow410Mul_Z_dropOnly : Program :=
  ECDSAAdd.Entrant.N1KM.A7 ++ ECDSAAdd.Entrant.N1KM.E7 ++ ECDSAAdd.Entrant.N1KM.M1_7 ++
    ECDSAAdd.Entrant.N1KM.xorInto7 WindowFieldCosts.signHost (signPayUpTo 84) ++
    M2_7_Z ++ ECDSAAdd.Entrant.N1KM.D7 ++ B7_Z_noRS

private def cutRow410Mul_Z_mid : Program :=
  (row410PacketsMul ++ unpack425BodyG0 ++ move87To102Full ++
    renameProgram phiSeg102' ECDSAAdd.Entrant.N1KM.preListR425.flatten) ++
  renameProgram phiSeg102' (dropCtlW 425 (Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e3)) ++
  pack410BodyG0_Z

private theorem wires_M2_7_Z_sub : wires M2_7_Z ⊆ wires ECDSAAdd.Entrant.N1KM.M2_7 := by
  unfold M2_7_Z ECDSAAdd.Entrant.N1KM.M2_7
  intro q hq
  simp only [wires_append, Finset.mem_union] at hq ⊢
  rcases hq with (h1 | h2) | h3
  · exact Or.inl (Or.inl (unpack425BodyG0_Z_wires_sub h1))
  · exact Or.inl (Or.inr h2)
  · exact Or.inr h3

private theorem cutRow410Mul_Z_noRS_split :
    cutRow410Mul_Z_noRS =
      ECDSAAdd.Entrant.N1KM.A7 ++ ECDSAAdd.Entrant.N1KM.M1_7 ++
        ECDSAAdd.Entrant.N1KM.xorInto7 WindowFieldCosts.signHost (signPayUpToOpen 84 82) ++
        M2_7_Z ++ B7_Z_noRS := by
  unfold cutRow410Mul_Z_noRS N1KM.core410To425R_noRS signBracketPay
    ECDSAAdd.Entrant.N1KM.A7 ECDSAAdd.Entrant.N1KM.M1_7 M2_7_Z B7_Z_noRS ECDSAAdd.Entrant.N1KM.B7_mid
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
    ECDSAAdd.Entrant.N1KM.ren_appAux_p_w4n1kmw, ← ECDSAAdd.Entrant.N1KM.xorInto7_signHost, List.append_assoc]

private theorem cutRow410Mul_Z_dropOnly_eq_pre :
    cutRow410Mul_Z_dropOnly =
      row410PacketsMul ++ unpack425BodyG0_Z ++
        (move87To102Full ++ renameProgram phiSeg102' ECDSAAdd.Entrant.N1KM.preListR425.flatten ++
          renameProgram phiSeg102' (dropCtlW 425 (Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e3)) ++
          pack410BodyG0_Z) := by
  unfold cutRow410Mul_Z_dropOnly
  rw [← ECDSAAdd.Entrant.N1KM.row410PacketsMul_eq_AE7]
  unfold M2_7_Z ECDSAAdd.Entrant.N1KM.D7 B7_Z_noRS ECDSAAdd.Entrant.N1KM.B7_mid ECDSAAdd.Entrant.N1KM.preListR425
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
    ECDSAAdd.Entrant.N1KM.ren_appAux_p_w4n1kmw, List.append_assoc]
  rw [ECDSAAdd.Entrant.N1KM.unpackW425_415_split]
  simp only [List.append_assoc]

private theorem cutRow410Mul_Z_mid_eq_pre :
    cutRow410Mul_Z_mid =
      row410PacketsMul ++ unpack425BodyG0 ++
        (move87To102Full ++ renameProgram phiSeg102' ECDSAAdd.Entrant.N1KM.preListR425.flatten ++
          renameProgram phiSeg102' (dropCtlW 425 (Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e3)) ++
          pack410BodyG0_Z) := by
  unfold cutRow410Mul_Z_mid
  simp only [List.append_assoc]

private theorem stock410In_rest425 (x : Nat) (good : WideReference.Bounds x ECDSAAdd.p) (raw : State)
    (stage : Rolling1588.Integer.Stage base true x ECDSAAdd.p 45 raw.basis)
    (norm : StockWalkWindow.NewNormalized true x)
    (hclear01 : raw.basis (base (Placement5.H 0)) = false ∧
      raw.basis (base (Placement5.H 1)) = false) :
    RestState425
      (StairBridgeDomain.realNatState x ECDSAAdd.p 425).u
      (StairBridgeDomain.realNatState x ECDSAAdd.p 425).v
      (StairBridgeDomain.realSign x ECDSAAdd.p 425)
      (N1SeamAMul.stock410In raw).basis := by
  have hsky := N1SeamACodec.skywalkAny425 x good.nonzero good.small
  have hstk := ECDSAAdd.Entrant.N1SeamAMulStock.front425_stock87 x good raw stage norm hclear01
  have hpk := N1SeamACodec.stockPack87C_spec _ _ _ hsky _ [] hstk
  dsimp only at hpk
  rw [N1SeamACodec.cp_pack_eq, ← ECDSAAdd.Entrant.N1SeamAMulStock.front425_pack x good raw stage norm hclear01] at hpk
  exact hpk.2.1.rest

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.measurementCount renameProgram
  unpack425BodyG0 unpack425BodyG0_Z move87To102Full N1SeamAMul.stock410In in
private theorem stock410In_M2_7_Z_zero_1657 (x : Nat) (good : WideReference.Bounds x ECDSAAdd.p) (raw : State)
    (stage : Rolling1588.Integer.Stage base true x ECDSAAdd.p 45 raw.basis)
    (norm : StockWalkWindow.NewNormalized true x)
    (hclear01 : raw.basis (base (Placement5.H 0)) = false ∧
      raw.basis (base (Placement5.H 1)) = false)
    (m2 : List Bool) :
    (run M2_7_Z m2 (N1SeamAMul.stock410In raw)).basis 1657 = false := by
  have hrest := stock410In_rest425 x good raw stage norm hclear01
  have hsky := N1SeamACodec.skywalkAny425 x good.nonzero good.small
  have hZ : ∃ m2', run M2_7_Z m2 (N1SeamAMul.stock410In raw) =
      run ECDSAAdd.Entrant.N1KM.M2_7 m2' (N1SeamAMul.stock410In raw) := by
    unfold M2_7_Z ECDSAAdd.Entrant.N1KM.M2_7
    rw [List.append_assoc unpack425BodyG0_Z, List.append_assoc unpack425BodyG0,
        run_append unpack425BodyG0_Z]
    obtain ⟨mU', hmU'⟩ := unpack425BodyG0_Z_eq _ _ _ hsky (N1SeamAMul.stock410In raw)
      (m2.take (measurementCount unpack425BodyG0_Z)) hrest
    refine ⟨WindowFieldJourney.joinTapes unpack425BodyG0 mU' (m2.drop (measurementCount unpack425BodyG0_Z)), ?_⟩
    rw [WindowFieldJourney.joined, hmU']
  obtain ⟨m2', hm2'⟩ := hZ
  rw [hm2']
  exact ECDSAAdd.Entrant.N1KM.stock410In_M2_7_zero_1657 x good raw stage norm hclear01 m2'

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.measurementCount renameProgram
  N1Mul.before21N1 N1KM.VP7 N1KM.rowPull S7_Z N1KM.V7
  cutRow410Mul_Z_noRS cutRow410Mul_Opt cutRow410Mul_Z_dropOnly cutRow410Mul_Z_mid
  row410PacketsMul unpack425BodyG0 unpack425BodyG0_Z move87To102Full
  pack410BodyG0 pack410BodyG0_Z ECDSAAdd.Entrant.N1KM.preListR425
  ECDSAAdd.Entrant.N1KM.A7 ECDSAAdd.Entrant.N1KM.E7 ECDSAAdd.Entrant.N1KM.D7
  ECDSAAdd.Entrant.N1KM.M1_7 ECDSAAdd.Entrant.N1KM.M2_7 M2_7_Z B7_Z_noRS ECDSAAdd.Entrant.N1KM.B7_mid
  oten87_24 hostedPacket24NoEp signErasePay signBracketPay
  N1SeamAMul.meVA N1SeamAMul.meV0 N1SeamAMul.stock410In
  W3_ContractsB3.multiplicationPacked425 core410To425R_Opt N1Mul.cut410WalkR in
theorem win7_Z (k : Nat) : N1KM.WinOK k N1KM.VP7 S7_Z N1KM.V7 := by
  intro o ho m
  obtain ⟨s, F, ag, hv⟩ := ho
  have hvp7 := ECDSAAdd.Entrant.N1KM.vp7_run_eq ⟨s, F, ag, hv⟩ m
  obtain ⟨u21, r21, fit21, rel21⟩ := N1Mul.mulN1_cut21 N1Row450.row450N1_proved k F ag hv m
  obtain ⟨u0, pair0⟩ := N1Mul.opening24_pair k F ag []
  obtain ⟨rb, hist⟩ := ExteriorEntryCut.history (W4_Opening450StockPair.old_opening_pair k F ag u0 pair0).labels
  obtain ⟨raw0, stage0, matched0⟩ := W3_ContractsB3.multiplicationStockPackedWitness k F []
  obtain ⟨a21, ha21⟩ : ∃ z, run N1Mul.before21N1 m o = z := ⟨_, rfl⟩
  rw [ha21] at fit21 hvp7
  have I : N1Walk380.TransferIn k F a21 r21 raw0 u21 [] := ⟨rb, hist, fit21, rel21, stage0, matched0⟩
  have good := StockWalkEndpoints.bounds F.x F.x_pos F.x_lt
  have norm := StockNativeCompare.normalized true F.x good
  have hclear01 := W3_ContractsB3.stage45_clear01 F.x raw0 stage0
  obtain ⟨origin, ctx, en, tr, cut85, tag85, ready85, _⟩ :=
    W3_ContractsB3.multiplicationStockCut21Ready k F r21 u21 rel21
  have sign84 := ECDSAAdd.Entrant.W3_ContractsB3.multiplicationRow84Sign F.x _ rb hist origin ctx tr
    (StairField2V3Seg.pullIn a21) (StairField2V3Seg.pullIn r21) fit21 cut85.ocut ready85
  rw [S7_Z, N1KM.V7, hvp7]
  apply simAt_row_z
  rw [ECDSAAdd.Entrant.N1KM.rowPull_eq_pullIn]
  -- Stage 7A: PackCut on packet 82 (`cutRow410Mul_Z_noRS` -> `cutRow410Mul_Z_dropOnly`)
  have hwordA : ∀ tA : List Bool, ∃ y < 1024, MeasuredCodec5.legalNat y = true ∧
      W4_Mul450StageWord.wordF ECDSAAdd.Entrant.N1KM.f82
        (run ECDSAAdd.Entrant.N1KM.A7 tA (StairField2V3Seg.pullIn a21))
        (MeasuredCodec5.bitRun PackCutExit.E138x y) := by
    intro tA
    have hA_split : ECDSAAdd.Entrant.N1KM.A7 = (signErasePay (signPayUpTo 84) ++ oten87_24 83 true) ++
        hostedPacket24NoEp (hosts1518 87 false) (depth1518 87 false) 82 := by
      unfold ECDSAAdd.Entrant.N1KM.A7; rfl
    rw [hA_split, run_append]
    obtain ⟨tA1, htA1⟩ : ∃ t, tA.take (measurementCount (signErasePay (signPayUpTo 84) ++ oten87_24 83 true)) = t := ⟨_, rfl⟩
    obtain ⟨tA2, htA2⟩ : ∃ t, tA.drop (measurementCount (signErasePay (signPayUpTo 84) ++ oten87_24 83 true)) = t := ⟨_, rfl⟩
    rw [htA1, htA2]
    obtain ⟨n1, hfit1, hcut1, hsign1⟩ := ECDSAAdd.Entrant.N1KM.oten87_step_83 F.x _ rb origin ctx en tr hist
      tA1 (StairField2V3Seg.pullIn a21) (StairField2V3Seg.pullIn r21) fit21 cut85 sign84 tag85
    exact ECDSAAdd.Entrant.N1KM.hosted82_word _ _ origin ctx en _ _ tA2 hfit1 hcut1 hsign1
  have hStage7A : N1KM.SimAt (StairField2V3Seg.pullIn a21) cutRow410Mul_Z_noRS cutRow410Mul_Z_dropOnly := by
    have hdrop_def : cutRow410Mul_Z_dropOnly =
        ECDSAAdd.Entrant.N1KM.A7 ++ ECDSAAdd.Entrant.N1KM.E7 ++ ECDSAAdd.Entrant.N1KM.M1_7 ++
          ECDSAAdd.Entrant.N1KM.xorInto7 WindowFieldCosts.signHost (signPayUpTo 84) ++
          M2_7_Z ++ ECDSAAdd.Entrant.N1KM.D7 ++ B7_Z_noRS := by
      unfold cutRow410Mul_Z_dropOnly; rfl
    rw [cutRow410Mul_Z_noRS_split, hdrop_def]
    refine ECDSAAdd.Entrant.N1KM.row_cut_xor_m2z5 WindowFieldCosts.signHost
      ECDSAAdd.Entrant.N1KM.A7 ECDSAAdd.Entrant.N1KM.E7 ECDSAAdd.Entrant.N1KM.M1_7
      M2_7_Z ECDSAAdd.Entrant.N1KM.D7 B7_Z_noRS ECDSAAdd.Entrant.N1KM.W82 1657
      ECDSAAdd.Entrant.N1KM.mem_1657_W82 (signPayUpTo 84) (signPayUpToOpen 84 82)
      ECDSAAdd.Entrant.N1KM.wires_E7_sub ECDSAAdd.Entrant.N1KM.wires_D7_sub
      ECDSAAdd.Entrant.N1KM.M1_7_avoids_W82
      (fun q hq hne hw => ECDSAAdd.Entrant.N1KM.M2_7_avoids_W82No5 q hq hne (wires_M2_7_Z_sub hw))
      ECDSAAdd.Entrant.N1KM.signHost_not_W82 ECDSAAdd.Entrant.N1KM.signHost_not_pay84
      ECDSAAdd.Entrant.N1KM.signHost_not_pay84Open (StairField2V3Seg.pullIn a21) ?_ ?_ ?_ ?_
    · intro tA me
      obtain ⟨y, hy, hl, hw⟩ := hwordA tA
      exact (ECDSAAdd.Entrant.N1KM.word_packCut_conseq82 _ y hy hl hw me []).1
    · intro tA me m1 m2 hlenA hlenE hlen1
      have hmP : run (ECDSAAdd.Entrant.N1KM.xorInto7 WindowFieldCosts.signHost (signPayUpTo 84)) []
          (run ECDSAAdd.Entrant.N1KM.M1_7 m1
            (run ECDSAAdd.Entrant.N1KM.E7 me (run ECDSAAdd.Entrant.N1KM.A7 tA (StairField2V3Seg.pullIn a21)))) =
          run row410PacketsMul (tA ++ (me ++ (m1 ++ []))) (StairField2V3Seg.pullIn a21) := by
        rw [ECDSAAdd.Entrant.N1KM.row410PacketsMul_eq_AE7]
        simp only [List.append_assoc]
        rw [ECDSAAdd.Entrant.N1KM.run_append_exact ECDSAAdd.Entrant.N1KM.A7 _ tA _ _ hlenA,
            ECDSAAdd.Entrant.N1KM.run_append_exact ECDSAAdd.Entrant.N1KM.E7 _ me _ _ hlenE,
            ECDSAAdd.Entrant.N1KM.run_append_exact ECDSAAdd.Entrant.N1KM.M1_7 _ m1 _ _ hlen1]
      rw [hmP]
      have hat := N1Walk380.at410Inlet_cls N1Row410.row410StepSpec_proved k F a21 r21 raw0 u21 []
        (tA ++ (me ++ (m1 ++ []))) I
      have hag : (run M2_7_Z m2 (run row410PacketsMul (tA ++ (me ++ (m1 ++ []))) (StairField2V3Seg.pullIn a21))).basis 1657 =
          (run M2_7_Z m2 (N1SeamAMul.stock410In raw0)).basis 1657 :=
        W4_Mul450StageWord.run_agree_at M2_7_Z _ (N1SeamAMul.stock410In raw0) m2
          (fun q hq => by
            rw [ECDSAAdd.Entrant.N1KM.stock410In_basis]
            exact hat q (N1SeamAMulCov.meCover_proved q (ECDSAAdd.Entrant.N1KM.wires_M2_7_sub_meVA (wires_M2_7_Z_sub hq))))
          1657 (by rw [ECDSAAdd.Entrant.N1KM.stock410In_basis]; exact hat 1657 ECDSAAdd.Entrant.N1KM.f82_facts.2.2.2.2.2.1)
      rw [hag]
      exact stock410In_M2_7_Z_zero_1657 F.x good raw0 stage0 norm hclear01 m2
    · intro tA me md
      obtain ⟨y, hy, hl, hw⟩ := hwordA tA
      exact (ECDSAAdd.Entrant.N1KM.word_packCut_conseq82 _ y hy hl hw me md).2.1
    · intro tA me m1
      obtain ⟨y, hy, hl, hw⟩ := hwordA tA
      have hcon := (ECDSAAdd.Entrant.N1KM.word_packCut_conseq82 _ y hy hl hw me []).2.2
      obtain ⟨xA, hxA⟩ : ∃ z, run ECDSAAdd.Entrant.N1KM.A7 tA (StairField2V3Seg.pullIn a21) = z := ⟨_, rfl⟩
      rw [hxA] at hcon ⊢
      have hlocM1 := Arithmetic.run_local_increment ECDSAAdd.Entrant.N1KM.M1_7
        (run ECDSAAdd.Entrant.N1KM.E7 me xA) xA m1 (fun q hq =>
        run_preserves_outside ECDSAAdd.Entrant.N1KM.E7 me xA q (fun h =>
          ECDSAAdd.Entrant.N1KM.M1_7_avoids_W82 q (ECDSAAdd.Entrant.N1KM.wires_E7_sub h) hq))
      have hout : ∀ q, q ∉ ECDSAAdd.Entrant.N1KM.W82 →
          (run ECDSAAdd.Entrant.N1KM.M1_7 m1 (run ECDSAAdd.Entrant.N1KM.E7 me xA)).basis q =
          (run ECDSAAdd.Entrant.N1KM.M1_7 m1 xA).basis q := by
        intro q hq
        by_cases hm : q ∈ wires ECDSAAdd.Entrant.N1KM.M1_7
        · exact hlocM1.2 q hm
        · rw [run_preserves_outside ECDSAAdd.Entrant.N1KM.M1_7 m1 (run ECDSAAdd.Entrant.N1KM.E7 me xA) q hm,
              run_preserves_outside ECDSAAdd.Entrant.N1KM.M1_7 m1 xA q hm,
              run_preserves_outside ECDSAAdd.Entrant.N1KM.E7 me xA q (fun h => hq (ECDSAAdd.Entrant.N1KM.wires_E7_sub h))]
      unfold signPayUpTo signPayUpToOpen
      apply ECDSAAdd.Entrant.N1KM.parity_flatMap_swap7
      intro j hj
      by_cases h82 : j = 82
      · subst h82
        rw [if_pos rfl, ECDSAAdd.Entrant.N1KM.signPkSites82_eq, ECDSAAdd.Entrant.N1KM.open8_82_eq]
        have hL : (ECDSAAdd.Entrant.N1KM.closedIdx82.map ECDSAAdd.Entrant.N1KM.f82).map
              (run ECDSAAdd.Entrant.N1KM.M1_7 m1 (run ECDSAAdd.Entrant.N1KM.E7 me xA)).basis =
            ECDSAAdd.Entrant.N1KM.closedIdx82.map (fun i =>
              (run ECDSAAdd.Entrant.N1KM.E7 me xA).basis (ECDSAAdd.Entrant.N1KM.f82 i)) := by
          simp only [List.map_map, Function.comp_def]
          exact List.map_congr_left (fun i _ =>
            run_preserves_outside ECDSAAdd.Entrant.N1KM.M1_7 m1 (run ECDSAAdd.Entrant.N1KM.E7 me xA)
              (ECDSAAdd.Entrant.N1KM.f82 i)
              (ECDSAAdd.Entrant.N1KM.M1_7_avoids_W82 _ ((ECDSAAdd.Entrant.N1KM.mem_W82_iff _).mpr ⟨i, rfl⟩)))
        have hR : (ECDSAAdd.Entrant.N1KM.openIdx82.map ECDSAAdd.Entrant.N1KM.f82).map
              (run ECDSAAdd.Entrant.N1KM.M1_7 m1 xA).basis =
            ECDSAAdd.Entrant.N1KM.openIdx82.map (fun i => xA.basis (ECDSAAdd.Entrant.N1KM.f82 i)) := by
          simp only [List.map_map, Function.comp_def]
          exact List.map_congr_left (fun i _ =>
            run_preserves_outside ECDSAAdd.Entrant.N1KM.M1_7 m1 xA (ECDSAAdd.Entrant.N1KM.f82 i)
              (ECDSAAdd.Entrant.N1KM.M1_7_avoids_W82 _ ((ECDSAAdd.Entrant.N1KM.mem_W82_iff _).mpr ⟨i, rfl⟩)))
        rw [hL, hR]; exact hcon
      · rw [if_neg h82]
        exact congrArg TraceParity5.parity (List.map_congr_left (fun q hq =>
          hout q (ECDSAAdd.Entrant.N1KM.pay84_disj_W82 hj h82 hq)))
  -- Stage 7A2 (M3): `unpack425BodyG0_Z` -> `unpack425BodyG0` (`cutRow410Mul_Z_dropOnly` -> `cutRow410Mul_Z_mid`)
  have hStage7A2 : N1KM.SimAt (StairField2V3Seg.pullIn a21) cutRow410Mul_Z_dropOnly cutRow410Mul_Z_mid := by
    apply simAt_of_ex
    intro mD
    rw [cutRow410Mul_Z_dropOnly_eq_pre, cutRow410Mul_Z_mid_eq_pre]
    refine runEq_mid_any row410PacketsMul unpack425BodyG0_Z unpack425BodyG0 _ mD (StairField2V3Seg.pullIn a21) (fun mA mU => ?_)
    have hat := N1Walk380.at410Inlet_cls N1Row410.row410StepSpec_proved k F a21 r21 raw0 u21 [] mA I
    have hag : ∀ q ∈ wires unpack425BodyG0,
        (run row410PacketsMul mA (StairField2V3Seg.pullIn a21)).basis q = (N1SeamAMul.stock410In raw0).basis q := by
      intro q hq
      rw [ECDSAAdd.Entrant.N1KM.stock410In_basis]
      have hm2 : q ∈ wires ECDSAAdd.Entrant.N1KM.M2_7 := by
        unfold ECDSAAdd.Entrant.N1KM.M2_7; simp only [wires_append, Finset.mem_union]; exact Or.inl (Or.inl hq)
      exact hat q (N1SeamAMulCov.meCover_proved q (ECDSAAdd.Entrant.N1KM.wires_M2_7_sub_meVA hm2))
    exact runEq_of_local_agree_ex unpack425BodyG0_Z_wires_sub hag
      (unpack425BodyG0_Z_eq _ _ _ (N1SeamACodec.skywalkAny425 F.x good.nonzero good.small) _ mU
        (stock410In_rest425 F.x good raw0 stage0 norm hclear01))
  -- Stage 7B: `dropCtlW 425` (`cutRow410Mul_Z_mid` -> `row410PacketsMul ++ mePre ++ pack410BodyG0_Z`)
  obtain ⟨mePre, hmePre⟩ : ∃ P, unpack425BodyG0 ++ move87To102Full ++ renameProgram phiSeg102' core410To425R_Opt = P := ⟨_, rfl⟩
  have hStage7B : N1KM.SimAt (StairField2V3Seg.pullIn a21) cutRow410Mul_Z_mid (row410PacketsMul ++ mePre ++ pack410BodyG0_Z) := by
    have hRsplit : row410PacketsMul ++ mePre ++ pack410BodyG0_Z =
        (row410PacketsMul ++ unpack425BodyG0 ++ move87To102Full ++
          renameProgram phiSeg102' ECDSAAdd.Entrant.N1KM.preListR425.flatten) ++
        renameProgram phiSeg102' (Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e3) ++
        pack410BodyG0_Z := by
      rw [← hmePre]
      unfold core410To425R_Opt ECDSAAdd.Entrant.N1KM.preListR425
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
        ECDSAAdd.Entrant.N1KM.ren_appAux_p_w4n1kmw, List.append_assoc]
    rw [hRsplit]
    unfold cutRow410Mul_Z_mid
    apply N1KM.SimAt.of_eqFrom
    refine N1KM.EqFrom.app_same ?_ pack410BodyG0_Z
    refine N1KM.EqFrom.app (N1KM.EqFrom.refl _ _) ?_ ?_
    · rw [(renameProgram_counts _ _).2, (renameProgram_counts _ _).2, N1KM.dropCtlW_mc]
    · intro mPre mE
      have hzw_pre : (run (row410PacketsMul ++ unpack425BodyG0 ++ move87To102Full ++
          renameProgram phiSeg102' ECDSAAdd.Entrant.N1KM.preListR425.flatten) mPre (StairField2V3Seg.pullIn a21)).basis zeroWire = false := by
        rw [run_append (row410PacketsMul ++ unpack425BodyG0 ++ move87To102Full),
            run_append (row410PacketsMul ++ unpack425BodyG0),
            run_append row410PacketsMul]
        apply ECDSAAdd.Entrant.N1KM.ren_preListR425_preserves_zw
        apply W4_N1_Total.basis_false_preserved_of_writesNot zeroWire move87To102Full _ _ _ ECDSAAdd.Entrant.N1KM.wnz_move87To102
        apply W4_N1_Total.zeroWire_preserved_unpack425
        have hzw733 : zeroWire = 733 := rfl
        have hperm733 : rowSwapPerm24C87 (StairPhysicalLayout.phaseRelabel 733) = 733 := by
          rw [StairPhysicalV3.phaseRelabel_eqB]
          change W4_Q1518_Walk380.swapPerm rowSwapPairs24C87 _ = 733
          rw [W4_Q1518_Walk380.swapPerm_eqB]
          exact ECDSAAdd.Entrant.N1KM.f82_facts.2.2.2.2.2.2.2.2.2
        rw [hzw733, N1Walk380.at410Inlet_cls N1Row410.row410StepSpec_proved k F a21 r21 raw0 u21 [] _ I 733
              ECDSAAdd.Entrant.N1KM.f82_facts.2.2.2.2.2.2.1, hperm733]
        exact N1Walk380.packed425Zero F.x good raw0 stage0 733
          (Or.inr (List.contains_iff_mem.mp ECDSAAdd.Entrant.N1KM.f82_facts.2.2.2.2.2.2.2.1))
      exact W4_N1_Total.run_enterInvP15E_e3_dropCtlW _ mE hzw_pre
  -- Stage 7C (M4): `pack410BodyG0_Z` -> `pack410BodyG0` (`row410PacketsMul ++ mePre ++ pack410BodyG0_Z` -> `cutRow410Mul_Opt`)
  have hStage7C : N1KM.SimAt (StairField2V3Seg.pullIn a21) (row410PacketsMul ++ mePre ++ pack410BodyG0_Z) cutRow410Mul_Opt := by
    have hOptSplit : cutRow410Mul_Opt = row410PacketsMul ++ (mePre ++ pack410BodyG0) := by
      rw [← hmePre]; unfold cutRow410Mul_Opt; simp only [List.append_assoc]
    have hmeVA : N1SeamAMul.meVA = mePre ++ pack410BodyG0 := by
      rw [← hmePre]; unfold N1SeamAMul.meVA; simp only [List.append_assoc]
    apply simAt_of_ex
    intro mC
    rw [List.append_assoc row410PacketsMul mePre pack410BodyG0_Z, hOptSplit]
    obtain ⟨mA, hmA⟩ : ∃ t, mC.take (measurementCount row410PacketsMul) = t := ⟨_, rfl⟩
    obtain ⟨mB, hmB⟩ : ∃ t, mC.drop (measurementCount row410PacketsMul) = t := ⟨_, rfl⟩
    rw [run_append row410PacketsMul, hmA, hmB]
    obtain ⟨stRow, hstRow⟩ : ∃ z, run row410PacketsMul mA (StairField2V3Seg.pullIn a21) = z := ⟨_, rfl⟩
    rw [hstRow]
    obtain ⟨stIn, hstIn⟩ : ∃ z, N1SeamAMul.stock410In raw0 = z := ⟨_, rfl⟩
    have hat := N1Walk380.at410Inlet_cls N1Row410.row410StepSpec_proved k F a21 r21 raw0 u21 [] mA I
    have hagVA : ∀ q ∈ wires N1SeamAMul.meVA, stRow.basis q = stIn.basis q := fun q hq => by
      rw [← hstRow, ← hstIn, ECDSAAdd.Entrant.N1KM.stock410In_basis]
      exact hat q (N1SeamAMulCov.meCover_proved q hq)
    have hsubZ : wires (mePre ++ pack410BodyG0_Z) ⊆ wires (mePre ++ pack410BodyG0) := by
      intro q hq; simp only [wires_append, Finset.mem_union] at hq ⊢
      exact hq.elim Or.inl (fun h => Or.inr (pack410BodyG0_Z_wires_sub h))
    -- On `stIn`: `mePre ++ pack410BodyG0 = meVA` runs identically to `pullState phaseRelabel (run (ren phaseRelabel pack410BodyG0) [] (s3Canon raw0))`!
    obtain ⟨sOut410, hsOut410⟩ : ∃ z,
        pullState StairPhysicalLayout.phaseRelabel
          (run (renameProgram StairPhysicalLayout.phaseRelabel pack410BodyG0) [] (W4_N1_Walk410Scratch.s3Canon raw0)) = z := ⟨_, rfl⟩
    have hRunOut : ∀ mR, run (mePre ++ pack410BodyG0) mR stIn = sOut410 := by
      intro mR
      obtain ⟨mR', hmR'⟩ := N1SeamAMulStock.meStock_proved F.x good raw0 stage0 norm hclear01 mR
      rw [← hmeVA, ← hstIn, hmR']
      unfold N1SeamAMul.meV0 N1SeamAMul.stock410In
      have h410eq : N1Mul.cut410WalkR = W4_Q1518_Sem410.cut410WalkR := by
        unfold N1Mul.cut410WalkR W4_Q1518_Sem410.cut410WalkR; rfl
      rw [h410eq]
      have hren := run_rename StairPhysicalLayout.phaseRelabel StairPhysicalV3.phaseRelabel_injective
        W4_Q1518_Sem410.cut410WalkR mR' (pullState rowSwapPerm24C87 (W3_ContractsB3.multiplicationPacked425 [] raw0))
      have hw410 := W4_N1_Walk410Scratch.walk410Rev_eq_pack_s3Canon F.x good raw0 stage0 norm hclear01 [] mR'
      exact hren.symm.trans ((congrArg (pullState StairPhysicalLayout.phaseRelabel) hw410).trans hsOut410)
    obtain ⟨hsky410, hsh410, hA410⟩ := W4_N1_Walk410Scratch.s3Canon_oriented F.x good raw0 stage0
    have hRestOut : RestState410
        (WideReference.unsigned 410 F.x ECDSAAdd.p).u
        (WideReference.unsigned 410 F.x ECDSAAdd.p).v
        (StairBridgeDomain.realSign F.x ECDSAAdd.p 410) sOut410.basis := by
      rw [← hsOut410]
      have hren := run_rename StairPhysicalLayout.phaseRelabel StairPhysicalV3.phaseRelabel_injective
        pack410BodyG0 [] (W4_N1_Walk410Scratch.s3Canon raw0)
      rw [hren]
      exact (W4_Q1518_ShadowSpec.pack410BodyG0_spec _ _ _ hsky410 _ [] hsh410
        (fun q hq => by rw [pullState_basis_z]; exact hA410 q hq)).2.1
    have hOnIn : ∃ mB', run (mePre ++ pack410BodyG0_Z) mB stIn = run (mePre ++ pack410BodyG0) mB' stIn :=
      pack410_Z_of_prefix_rest_out mePre _ _ _ hsky410 stIn sOut410 hRunOut hRestOut mB
    obtain ⟨mB', hmB'⟩ := runEq_of_local_agree_ex hsubZ (by rw [← hmeVA]; exact hagVA) hOnIn
    refine ⟨WindowFieldJourney.joinTapes row410PacketsMul mA mB', ?_⟩
    rw [WindowFieldJourney.joined, hstRow, hmB']
  intro m7
  obtain ⟨m1, _, e1⟩ := hStage7A m7
  obtain ⟨m2, _, e2⟩ := hStage7A2 m1
  obtain ⟨m3, _, e3⟩ := hStage7B m2
  obtain ⟨m4, _, e4⟩ := hStage7C m3
  exact ⟨m4, ((e1.trans e2).trans e3).trans e4⟩

/-! ### Step 5: Window 6 (`win6_Z`, M1: `unpack450BodyG0_Z` `-5 T` + M2: `pack425BodyG0_Z` `-6 T`) -/

private theorem pullState_eq_self_z {f : Wire → Wire} {st : State}
    (h : ∀ q, st.basis (f q) = st.basis q) : pullState f st = st :=
  State.extensionality _ _ rfl (funext h)

private theorem swapPermB_basis_eq (ps : List (Wire × Wire)) (b : BasisState)
    (hp : ∀ p ∈ ps, b p.1 = false ∧ b p.2 = false) (q : Wire) :
    b (W4_Q1518_Walk380.swapPermB ps q) = b q := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨hp1, hp2⟩ := hp p (List.mem_cons_self ..)
    have hih := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    unfold W4_Q1518_Walk380.swapPermB StairPlaceFast.swB
    cases h1 : Nat.beq (W4_Q1518_Walk380.swapPermB rest q) p.1 <;> simp only [cond_true, cond_false]
    · cases h2 : Nat.beq (W4_Q1518_Walk380.swapPermB rest q) p.2 <;> simp only [cond_true, cond_false]
      · exact hih
      · rw [hp1, ← hih, Nat.eq_of_beq_eq_true h2, hp2]
    · rw [hp2, ← hih, Nat.eq_of_beq_eq_true h1, hp1]

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.measurementCount renameProgram
  W3_ContractsB3.bridge425Stock StairField13V3.cut in
private theorem outV_restState425 (k : Nat) {s : State} (F : StairConcreteAssembly.ExitFrame k s)
    (v r : State) (tape : List Bool) (c : W4_Mul450Join.Cut20 k F v r tape) :
    RestState425
      (StairBridgeDomain.realNatState F.x ECDSAAdd.p 425).u
      (StairBridgeDomain.realNatState F.x ECDSAAdd.p 425).v
      (StairBridgeDomain.realSign F.x ECDSAAdd.p 425)
      (run (W3_ContractsB3.bridge425Stock false) [] (W4_Mul450Inverse.virtual v r)).basis := by
  obtain ⟨outV, houtV⟩ : ∃ z, run (W3_ContractsB3.bridge425Stock false) [] (W4_Mul450Inverse.virtual v r) = z := ⟨_, rfl⟩
  rw [houtV]
  have exit := W3_ContractsB3.mulStockPin21 k F (WindowFieldJourney.joinTapes (StairField13V3.cut (StairField13V3Clean.xps k) 20) tape [])
  rw [W3_ContractsB3.bridge425MultiplicationCut, WindowFieldJourney.joined] at exit
  obtain ⟨clear, notRY⟩ := W3_ContractsB3.bridge425Support false
  have avoidsBanks : WindowFieldMask.avoids (W3_ContractsB3.bridge425Stock false) WindowFieldMask.allBanks :=
    fun q mem => clear q ((ExteriorPorts.whole_iff q).mp mem)
  have fitStock := WindowFieldMask.plain (W3_ContractsB3.bridge425Stock false) _ _ []
    (W4_Mul450Inverse.virtual v r) (StairField2V3Seg.pullIn r) c.fit avoidsBanks
  rw [houtV] at fitStock
  have relStock := OddStockLockstep.oddRel_disjoint (StairField2V3Entry.liftF (W3_ContractsB3.bridge425Stock false))
    (OddStockLockstep.disjoint_ryWires_liftF notRY) c.odd []
  obtain ⟨b21, hb21⟩ : ∃ z, run (StairField2V3Entry.liftF (W3_ContractsB3.bridge425Stock false)) []
      (run (StairField13V3.cut (StairField13V3Clean.xps k) 20) tape s) = z := ⟨_, rfl⟩
  rw [hb21] at exit relStock
  have hEqB21 : ∀ q, q ∉ WindowFieldMask.allBanks → q ∉ OddStockLockstep.ryWires →
      outV.basis q = (StairField2V3Seg.pullIn b21).basis q := fun q hnb hnry => by
    exact (fitStock.outside q hnb).trans
      ((congrArg (fun X => X.basis q) (StairField2V3RecScratch.pullIn_liftF (W3_ContractsB3.bridge425Stock false) [] r)).symm.trans
        ((OddStockLockstep.pullIn_agreeRY relStock.1).2 q hnry))
  have oPay : ∀ r ∈ StairPhysicalLayout.futurePayload 87, outV.basis r = StairField2V3Seg.cmpBits 87 F.x r := by
    intro q hq
    obtain ⟨hnb, hnry⟩ := W4_Mul450InvKey.rowClear q (Or.inl hq)
    rw [hEqB21 q hnb hnry]
    obtain ⟨_, _, _, _, _, hcmp⟩ := exit
    exact (hcmp q hq).2
  have oScr : ∀ r ∈ StairPhysicalLayout.rowSites 87 ++ StairField2V3Seg.allBC,
      r ∉ StairPhysicalLayout.futurePayload 87 → outV.basis r = false := by
    intro q hq hnf
    have hsc : q ∈ StairField2V3Seg.scratchT 87 62 := by
      unfold StairField2V3Seg.scratchT
      rw [List.mem_filter]
      refine ⟨?_, decide_eq_true hnf⟩
      rcases List.mem_append.mp hq with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
    obtain ⟨hnb, hnry⟩ := W4_Mul450InvKey.rowClear q (Or.inr (Or.inr hsc))
    rw [hEqB21 q hnb hnry]
    exact ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.scratch87_zero_of_record exit q hsc
  have outClean : ∀ q ∈ N1Row450.swapIn24, outV.basis q = false := by
    intro q hq
    obtain ⟨hnb, hnry⟩ := ECDSAAdd.Entrant.N1Row450.wiresSafe24 q hq
    rw [hEqB21 q hnb hnry]
    exact N1Row450.endpointClean24 (Or.inl rfl) exit q hq
  have hFull := N1SeamACodec.restState425Full_of_cmpBits_pull F.x F.x_pos F.x_lt outV oPay oScr
  rw [N1SeamAMul.pull_C87_eq_R87 outV (N1SeamAMul.u_spare_clean F.x outV oPay oScr)] at hFull
  have hFix : pullState (rowSwapPerm24 87).symm outV = outV := by
    have hPairs : ∀ p ∈ W4_Q1518_Walk380.rowSwapPairs24 87, outV.basis p.1 = false ∧ outV.basis p.2 = false := by
      intro p hp
      have hm := List.of_mem_zip (show p ∈ rowOmit24.zip (W4_Q1518_Roles.rowTargets24 87) from hp)
      exact ⟨outClean p.1 (by unfold N1Row450.swapIn24; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl hm.1))),
             outClean p.2 (by unfold N1Row450.swapIn24; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr hm.2)))⟩
    apply pullState_eq_self_z
    intro q
    have hsym : (rowSwapPerm24 87).symm q = rowSwapPerm24 87 q :=
      (Equiv.symm_apply_eq _).mpr (ECDSAAdd.Entrant.W4_Q1518_Sem410.rowSwap24_87_invol q).symm
    rw [hsym, rowSwapPerm24_eqB, rowSwap24B]
    exact swapPermB_basis_eq _ outV.basis hPairs q
  rw [hFix] at hFull
  exact hFull.rest

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.measurementCount renameProgram
  postCore450Mul_noRS archiveSeg450Ext24Mul_Z_noRS archiveSeg450Ext24Mul_Opt_h31
  newMul450Core newMul450Core_Z unpack450BodyG0 unpack450BodyG0_Z
  pack425BodyG0 pack425BodyG0_Z W4_N1_Total.archiveSeg450MulPrefix
  N1KM.head450V Shadow15End.EnterJ15E.enterInvP15E
  N1KM.VP6 S6_Z N1KM.V6 StairField2V3Entry.liftF N1KM.rowP
  N1Cuts404.archiveSeg450Mul_A N1Row450.returnSeam24 N1Row450.returnMiddle24
  N1Row450.reverseThroughBanks24 archivePacketsExt24R N1SeamAMul.afterA
  N1SeamAMul.inverseTail24_A N1SeamAMul.core450RY_A hostedPacket85Ext24 W4_Hosted450Facts.encode85
  W3_Walk395.signBracketPay W4_Q1518_Walk380.signBracketPay
  W4_Packet85Codec.returnCodec move12_62_87 TailB2.ArchiveSeg88.restoreP
  W3_ContractsB3.bridge425Stock Rolling1588.codeDecodeAt in
theorem win6_Z (k : Nat) : N1KM.WinOK k N1KM.VP6 S6_Z N1KM.V6 := by
  intro o ho m
  have hsup6 : N1KM.Pre6 (N1KM.rowPull (run N1KM.VP6 m o)) := N1KM.sup6 k o ho m
  obtain ⟨s, F, ag, hv⟩ := ho
  obtain ⟨mPre, hmPre⟩ : ∃ t, m.take (measurementCount (N1Mul.throughXps10N1 ++ StairField2V3Entry.liftF N1Mul.reverseThrough90N1)) = t := ⟨_, rfl⟩
  obtain ⟨mPack, hmPack⟩ : ∃ t, m.drop (measurementCount (N1Mul.throughXps10N1 ++ StairField2V3Entry.liftF N1Mul.reverseThrough90N1)) = t := ⟨_, rfl⟩
  obtain ⟨t10, ht10⟩ : ∃ t, mPre.take (measurementCount N1Mul.throughXps10N1) = t := ⟨_, rfl⟩
  obtain ⟨mR, hmR⟩ : ∃ t, mPre.drop (measurementCount N1Mul.throughXps10N1) = t := ⟨_, rfl⟩
  obtain ⟨a10, ha10⟩ : ∃ z, run N1Mul.throughXps10N1 t10 o = z := ⟨_, rfl⟩
  obtain ⟨u10, n10, fit10, frames10, rel10, saved10, parity10⟩ := N1Mul.mulN1_at10 k F ag hv t10
  rw [ha10] at fit10 saved10 parity10
  obtain ⟨u19, r19, fit19, rel19, frames19, saved19⟩ :=
    N1Mul.mulN1_10_to_19 k F (Shadow20.MixedGeo425.fieldRows (StockRowVector.rows F.x ECDSAAdd.p))
      (StairField2V3Seg.pullIn a10) _ u10 mR fit10 frames10 rel10 saved10 parity10
  obtain ⟨a19, ha19⟩ : ∃ z, run (StairField2V3Entry.liftF N1Mul.reverseThrough90N1) mR a10 = z := ⟨_, rfl⟩
  have pull19 : StairField2V3Seg.pullIn a19 = run N1Mul.reverseThrough90N1 mR (StairField2V3Seg.pullIn a10) := by
    rw [← ha19]; exact StairField2V3RecScratch.pullIn_liftF _ _ _
  rw [← pull19] at fit19 saved19
  obtain ⟨mB, hmB⟩ : ∃ t, mPack.take (measurementCount (StairField2V3Entry.liftF N1Row450.reverseThroughBanks24)) = t := ⟨_, rfl⟩
  obtain ⟨mHS, hmHS⟩ : ∃ t, mPack.drop (measurementCount (StairField2V3Entry.liftF N1Row450.reverseThroughBanks24)) = t := ⟨_, rfl⟩
  obtain ⟨tSpan, r86, rec, match86, fit86, vals86, frames86, win86⟩ :=
    N1Row450.reverse_cut86_24 k F a19 r19 u19 mB fit19 frames19 rel19 saved19
  obtain ⟨a86, ha86⟩ : ∃ z, run (StairField2V3Entry.liftF N1Row450.reverseThroughBanks24) mB a19 = z := ⟨_, rfl⟩
  rw [ha86] at fit86 vals86
  obtain ⟨mH, hmH⟩ : ∃ t, mHS.take (measurementCount (hostedPacket85Ext24 false)) = t := ⟨_, rfl⟩
  obtain ⟨mS, hmS⟩ : ∃ t, mHS.drop (measurementCount (hostedPacket85Ext24 false)) = t := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ st : State, run (hostedPacket85Ext24 false) mH (StairField2V3Seg.pullIn a86) = st := ⟨_, rfl⟩
  obtain ⟨x85, hx85, hl85, word85⟩ :=
    N1Row450.hosted_of_ref24 N1Row450.ref_hosted_spec24 k F a86 r86 rec u19 tSpan mH match86 fit86 vals86 frames86 win86
  obtain ⟨m', hm'⟩ : ∃ t, WindowFieldJourney.joinTapes (hostedPacket85Ext24 false) mH [] = t := ⟨_, rfl⟩
  obtain ⟨tape, r20, rec20, match85, fit20, saved20, frames20, win20⟩ :=
    N1Row450.packet85_step24 k F a86 r86 rec u19 tSpan m' match86 fit86 vals86 frames86 win86
  have hA' : StairField2V3Seg.pullIn (run (StairField2V3Entry.liftF (N1Div.A2.fullPacket24 false)) m' a86) =
      run W4_Hosted450Facts.encode85 [] H := by
    rw [StairField2V3RecScratch.pullIn_liftF, N1Row450.fullPacket24_split_reverse, ← hm', WindowFieldJourney.joined, hH]
  have good := StockWalkEndpoints.bounds F.x F.x_pos F.x_lt
  have code (j : Nat) (_ : j ∈ WindowFieldMask.bankIds) :
      (W3_ContractsB3.lateRowsCode false j).take 16 = (ArchivePortAction.code false).take 16 :=
    WindowFieldView.initial_signCode false j
  rw [hA'] at fit20 saved20
  have first := W4_Mul450Cut20.restore_cut85 F.x good _ _ _ r20 _ rec20 [] match85 fit20 saved20 frames20 win20 code
  have cleanH : ∀ i ∈ [0, 5, 9, 10, 11], H.basis (WindowFieldCosts.prefixLoanPort i) = false := fun i hi => by
    rw [← run_preserves_outside W4_Hosted450Facts.encode85 [] H _ (W4_Mul450Return.loans_avoid i hi)]
    exact first.2.2.2.2.1 i hi
  have usedH : regValue WindowFieldCosts.p0Sites H.basis ∈ TagPack1542.used7 := by
    rw [← W4_Mul450Return.p0_kept H []]
    exact first.2.2.2.2.2.1
  have second := W4_Mul450Cut20.restore_cut85 F.x good _ _ _ r20 _ rec20 mS match85 fit20 saved20 frames20 win20 code
  obtain ⟨fitB, oddB, -, savedB, -, -, -⟩ := second
  have hVP6_eq : N1KM.rowPull (run N1KM.VP6 m o) =
      run (W4_Q1518_Walk380.signBracketPay pay85OpenExt24) mS H := by
    rw [ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.rowPull_eq_pullIn_local,
        ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.vp6_split_local,
        run_append, hmPre, hmPack, run_append N1Mul.throughXps10N1,
        ht10, hmR, ha10, ha19,
        ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.archPackets_split_local,
        StairField13V3Clean.liftF_append,
        run_append (StairField2V3Entry.liftF N1Row450.reverseThroughBanks24), hmB, hmHS, ha86,
        StairField2V3RecScratch.pullIn_liftF, run_append (hostedPacket85Ext24 false), hmH, hmS, hH]
  obtain ⟨st, hst⟩ : ∃ z, N1KM.rowPull (run N1KM.VP6 m o) = z := ⟨_, rfl⟩
  rw [hst] at hsup6 hVP6_eq
  obtain ⟨out, hout⟩ : ∃ z, run (W3_Walk395.signBracketPay (W3_Walk395.signPayUpTo 89)) mS (run W4_Hosted450Facts.encode85 [] H) = z := ⟨_, rfl⟩
  rw [hout] at fitB savedB
  have hBracket : run W4_Hosted450Facts.encode85 [] st = out := by
    have hwordE : W4_Packet85Codec.wordAt H (MeasuredCodec5.bitRun PackCutTrip.E138 x85) := by
      rw [(W4_Packet85SignParity.word_parity x85 hx85 hl85).1, ← hH]
      exact word85
    rw [hVP6_eq, ← hout, N1Div.A2.pay85Open_eq, N1Div.Clear24.signBracketPay_eq]
    exact W4_Mul450Return.bracket_open_encode H mS [] x85 hx85 hl85 hwordE cleanH usedH
  have hSt_out : ∀ q ∈ checkWiresMul ++ port88Wires, st.basis q = out.basis q := by
    intro q hq
    have hne : q ∉ wires W4_Hosted450Facts.encode85 :=
      ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.mask_avoid_sound
        ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.mul450_wire_checks.2.2.1 (by
        rcases List.mem_append.mp hq with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_append_left _ h))
    rw [← run_preserves_outside W4_Hosted450Facts.encode85 [] st q hne, hBracket]
  obtain ⟨b, hb⟩ : ∃ z, run (StairField13V3.cut (StairField13V3Clean.xps k) 20) tape s = z := ⟨_, rfl⟩
  rw [hb] at fitB oddB
  have agreeRY := (OddStockLockstep.pullIn_agreeRY oddB.1).2
  have hSt_b : ∀ q ∈ checkWiresMul, st.basis q = (StairField2V3Seg.pullIn b).basis q := by
    intro q hq
    rw [hSt_out q (List.mem_append_left _ hq)]
    have hnb : q ∉ WindowFieldMask.allBanks := fun hb =>
      ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.not_mem_of_mask_and_zero
        ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.mul450_wire_checks.1 hq
        (List.mem_append_left _
          (W4_Bank450Join.archives_lit ▸ (ExteriorPorts.whole_iff q).mp hb))
    have hnex : q ∉ W4_Bank450Join.extraPorts := fun hex => by
      have hm : q ∈ ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.extraPortsList := by
        unfold W4_Bank450Join.extraPorts at hex
        rcases Finset.mem_union.mp hex with h86 | h88
        · obtain ⟨i, rfl⟩ := (W4_Bank450Boundary.stored_iff 86 q).mp h86
          exact List.mem_append_left _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
        · obtain ⟨i, rfl⟩ := (W4_Bank450Boundary.stored_iff 88 q).mp h88
          exact List.mem_append_right _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
      exact ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.not_mem_of_mask_and_zero
        ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.mul450_wire_checks.1 hq (List.mem_append_right _ hm)
    have hnry : q ∉ OddStockLockstep.ryWires :=
      (OddStockLockstep.notRY_iff q).mp (List.all_eq_true.mp ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.mul450_wire_checks.2.1 q hq)
    have hV := (fitB.outside q hnb).trans (agreeRY q hnry)
    have hm : (WindowFieldMask.mask W4_Bank450Join.extraPorts
        (StairField2V3Seg.pullIn (W3_ContractsB3.setRowSign r20 (b.basis W3_ContractsB3.rowSignWire))) out).basis q =
        out.basis q := by
      unfold WindowFieldMask.mask; dsimp only; rw [if_neg hnex]
    rw [hm] at hV
    exact hV
  obtain ⟨_, _, hs1, _, hs3⟩ := W4_Mul450InvKey.stock20 k F tape
  have hstock := W3_ContractsB3.mulStockPin20 k F tape
  rw [hb] at hs1 hs3 hstock
  have hrest : RestState450Full
      (StairBridgeDomain.realNatState F.x ECDSAAdd.p 450).u
      (StairBridgeDomain.realNatState F.x ECDSAAdd.p 450).v
      (StairBridgeDomain.realSign F.x ECDSAAdd.p 450)
      st.basis :=
    ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.restState450Full_of_stock62 F.x_pos F.x_lt hstock hs1 hs3 (fun q hq => hSt_b q (List.mem_append_left _ hq))
  have hextra0 : ∀ q ∈ extraCleanWiresMul, st.basis q = false := by
    intro q hq
    rw [hSt_b q (List.mem_append_right _ hq)]
    have hall := List.all_eq_true.mp ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.mul450_wire_checks.2.2.2.2.2 q hq
    simp only [Bool.or_eq_true] at hall
    rcases hall with hep | hsc
    · exact ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.zero_of_endpointCheck62M hstock hep
    · exact hs3 q (of_decide_eq_true ((StairLoan.testBit_maskOf _ q).symm.trans hsc))
  have hcleanExtra : ∀ q ∈ stash87 ++ move12Dst87, st.basis q = false :=
    fun q hq => hextra0 q (List.mem_append_left _ hq)
  have hrest88 : ∀ i : Fin 157, 16 ≤ i.val →
      rowSwap24B 87 (TailB2.ArchiveSeg88.codePorts i) ∉ W4_ShadowCodec.reg layout450Q1518.A 6 →
      st.basis (rowSwap24B 87 (TailB2.ArchiveSeg88.codePorts i)) = false := by
    intro i hi hnotA
    apply hextra0
    apply List.mem_append_right
    unfold codePortsRest88
    rw [List.mem_filter]
    refine ⟨?_, ?_⟩
    · refine List.mem_map.mpr ⟨i.val, List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, decide_eq_true hi⟩, ?_⟩
      rfl
    · simp [List.contains_iff_mem, hnotA]
  have hbank88 : ∀ i : Fin 16,
      st.basis (rowSwap24B 87 (TailB2.ArchiveSeg88.codePorts ⟨i.val, by omega⟩)) =
        (CodecBitSliceVerify.get (ArchivePortAction.startCols false true) i.val).testBit
          (Shadow20.MixedChain425_h31.row88_h31 F.x ECDSAAdd.p) := fun i => by
    rw [ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.port88_eq_rowSwap87 i,
        ← run_preserves_outside W4_Hosted450Facts.encode85 [] st _
          (ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.port88_not_encode85 i),
        hBracket, savedB.bytes88 i, ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.code_true_eq_startCols]
  -- Now prove `SimAt (run N1KM.VP6 m o) S6_Z N1KM.V6`!
  unfold S6_Z N1KM.V6
  apply simAt_row_z
  intro m6
  rw [hst]
  -- Step 6a (M1) + Bridge: replace `newMul450Core_Z ++ ren postCore450Mul_noRS` with `preMul425Opt`!
  obtain ⟨preMul425Opt, hpreMul425Opt⟩ : ∃ P,
      W4_N1_Total.archiveSeg450MulPrefix ++
        renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87'
          (N1KM.head450V ++ Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e4)) = P := ⟨_, rfl⟩
  have hOptSplit : archiveSeg450Ext24Mul_Opt_h31 = preMul425Opt ++ pack425BodyG0 := by
    rw [← hpreMul425Opt, N1KM.seg450_split.2]
  have hZSplit : archiveSeg450Ext24Mul_Z_noRS =
      (newMul450Core_Z ++ renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' postCore450Mul_noRS)) ++
      pack425BodyG0_Z := by
    unfold archiveSeg450Ext24Mul_Z_noRS; rfl
  rw [hZSplit, run_append (newMul450Core_Z ++ renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' postCore450Mul_noRS))]
  obtain ⟨m12, hm12⟩ : ∃ t, m6.take (measurementCount (newMul450Core_Z ++ renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' postCore450Mul_noRS))) = t := ⟨_, rfl⟩
  obtain ⟨mPk, hmPk⟩ : ∃ t, m6.drop (measurementCount (newMul450Core_Z ++ renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' postCore450Mul_noRS))) = t := ⟨_, rfl⟩
  rw [hm12, hmPk]
  -- M1: `newMul450Core_Z` -> `newMul450Core` on `st`
  have hM1 : ∀ mC, ∃ mC', run newMul450Core_Z mC st = run newMul450Core mC' st := by
    intro mC
    unfold newMul450Core_Z newMul450Core
    rw [List.append_assoc unpack450BodyG0_Z, List.append_assoc unpack450BodyG0, run_append unpack450BodyG0_Z]
    obtain ⟨mU', hmU'⟩ := unpack450BodyG0_Z_eq _ _ _ (W4_Q1518_ShadowCodec450.skywalkAny450 F.x F.x_pos F.x_lt) st
      (mC.take (measurementCount unpack450BodyG0_Z)) hrest.rest
    refine ⟨WindowFieldJourney.joinTapes unpack450BodyG0 mU' (mC.drop (measurementCount unpack450BodyG0_Z)), ?_⟩
    rw [WindowFieldJourney.joined, hmU']
  -- Combine M1 + `mul450_core_eq` + `seg450_codec450_post_core` -> `run preMul425Opt mPreOpt st`
  have hPreToOpt : ∃ mPreOpt,
      run (newMul450Core_Z ++ renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' postCore450Mul_noRS)) m12 st =
      run preMul425Opt mPreOpt st := by
    rw [run_append newMul450Core_Z]
    obtain ⟨m1', hm1'⟩ := hM1 (m12.take (measurementCount newMul450Core_Z))
    rw [hm1']
    obtain ⟨m2', hm2'⟩ := mul450_core_eq _ _ _ (W4_Q1518_ShadowCodec450.skywalkAny450 F.x F.x_pos F.x_lt)
      (Shadow20.MixedChain425_h31.row88_h31 F.x ECDSAAdd.p)
      (Shadow20.MixedChain425_h31.key88_h31_saved F.x good).1
      st m1' hrest hcleanExtra hbank88 hrest88
    rw [hm2', ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.oldMul450Core_cut24_split,
        run_append W4_N1_Total.archiveSeg450MulPrefix]
    obtain ⟨mA, hmA⟩ : ∃ t, m2'.take (measurementCount W4_N1_Total.archiveSeg450MulPrefix) = t := ⟨_, rfl⟩
    obtain ⟨mP, hmP⟩ : ∃ t, m2'.drop (measurementCount W4_N1_Total.archiveSeg450MulPrefix) = t := ⟨_, rfl⟩
    rw [hmA, hmP]
    obtain ⟨xMid, hxMid⟩ : ∃ z, run W4_N1_Total.archiveSeg450MulPrefix mA st = z := ⟨_, rfl⟩
    rw [hxMid]
    have hComb : run (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' postCore450Mul_noRS))
          (m12.drop (measurementCount newMul450Core_Z))
          (run (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' portalC450_cut24)) mP xMid) =
        run (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' (portalC450_cut24 ++ postCore450Mul_noRS)))
          (WindowFieldJourney.joinTapes (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' portalC450_cut24)) mP
            (m12.drop (measurementCount newMul450Core_Z)))
          xMid := by
      rw [ren_app_m, ren_app_m, WindowFieldJourney.joined]
    rw [hComb, ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.seg450_codec450_post_core xMid _ (by rw [← hxMid]; exact hsup6.w440 mA)]
    refine ⟨WindowFieldJourney.joinTapes W4_N1_Total.archiveSeg450MulPrefix mA
      (WindowFieldJourney.joinTapes (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' portalC450_cut24)) mP
        (m12.drop (measurementCount newMul450Core_Z))), ?_⟩
    rw [← hpreMul425Opt, WindowFieldJourney.joined, hxMid]
  obtain ⟨mPreOpt, hmPreOpt⟩ := hPreToOpt
  rw [hmPreOpt]
  -- Step 6b (M2): `pack425BodyG0_Z` -> `pack425BodyG0` on `s_pre := run preMul425Opt mPreOpt st`!
  obtain ⟨s_pre, hs_pre⟩ : ∃ z, run preMul425Opt mPreOpt st = z := ⟨_, rfl⟩
  rw [hs_pre]
  -- Express `run pack425BodyG0 t s_pre` via `returnSeam24 ++ afterA` and `keyEq24_A_proved`!
  obtain ⟨seamTail, hseamTail⟩ : ∃ P,
      renameProgram (rowSwapPerm24 62) (checkpointPrimitives.unpack 62) ++
        move12_62_87 ++
        renameProgram rowSwapPerm24C87 (TailB2.ArchiveSeg88.restoreP ++ checkpointPrimitives.orientR 450) ++
        W4_Packet85Codec.returnCodec = P := ⟨_, rfl⟩
  obtain ⟨afterPre, hafterPre⟩ : ∃ P,
      renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' N1SeamAMul.core450RY_A) = P := ⟨_, rfl⟩
  have hArchA_split : N1Cuts404.archiveSeg450Mul_A = (seamTail ++ afterPre) ++ pack425BodyG0 := by
    have hms := N1SeamAMul.multiply_shapeA
    have h0 : N1SeamAMul.archiveRow450A = archivePacketsExt24R ++ N1Cuts404.archiveSeg450Mul_A := by
      unfold N1SeamAMul.archiveRow450A N1SeamAMul.archiveSeg450Mul_A N1Cuts404.archiveSeg450Mul_A
        N1SeamAMul.core450RY_A N1Cuts404.core450RY_A
      rfl
    have h1 : N1Row450.returnSeam24 =
        hostedPacket85Ext24 false ++ W4_Q1518_Walk380.signBracketPay pay85OpenExt24 ++ seamTail := by
      rw [← hseamTail]; unfold N1Row450.returnSeam24 N1Row450.returnMiddle24; simp only [List.append_assoc]
    have h2 : N1SeamAMul.afterA = afterPre ++ pack425BodyG0 := by
      rw [← hafterPre]; unfold N1SeamAMul.afterA; rfl
    rw [h0, ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.archPackets_split_local, h1, h2] at hms
    simp only [List.append_assoc] at hms ⊢
    exact List.append_cancel_left (List.append_cancel_left (List.append_cancel_left hms))
  have hSeamEq : N1Row450.returnSeam24 =
      hostedPacket85Ext24 false ++ W4_Q1518_Walk380.signBracketPay pay85OpenExt24 ++ seamTail := by
    rw [← hseamTail]; unfold N1Row450.returnSeam24 N1Row450.returnMiddle24; simp only [List.append_assoc]
  have hAfterEq : N1SeamAMul.afterA = afterPre ++ pack425BodyG0 := by
    rw [← hafterPre]; unfold N1SeamAMul.afterA; rfl
  -- Compare `measurementCount preMul425Opt` and `measurementCount (seamTail ++ afterPre)`:
  have hRelFull : ∀ m, run (preMul425Opt ++ pack425BodyG0) m st = run ((seamTail ++ afterPre) ++ pack425BodyG0) m st := by
    intro m'
    rw [← hOptSplit, ← hArchA_split]
    exact N1RelC.relSeg_mul.run_eq m' st
  have hMcEq : measurementCount preMul425Opt = measurementCount (seamTail ++ afterPre) := by
    have h1 : measurementCount (preMul425Opt ++ pack425BodyG0) = measurementCount ((seamTail ++ afterPre) ++ pack425BodyG0) := by
      rw [← hOptSplit, ← hArchA_split]; exact N1RelC.relSeg_mul.mc_eq
    simp only [measurementCount_append] at h1 ⊢; omega
  obtain ⟨mPreFit, hmPreFit_len, hmPreFit_run⟩ := N1SeamACodec.run_fit preMul425Opt mPreOpt st
  have hPreEq : ∀ t, run pack425BodyG0 t s_pre =
      run pack425BodyG0 t (run (seamTail ++ afterPre) mPreFit st) := by
    intro t
    have h1 := hRelFull (mPreFit ++ t)
    rw [run_append preMul425Opt, run_append (seamTail ++ afterPre),
        show (mPreFit ++ t).take (measurementCount preMul425Opt) = mPreFit by rw [← hmPreFit_len, List.take_left],
        show (mPreFit ++ t).drop (measurementCount preMul425Opt) = t by rw [← hmPreFit_len, List.drop_left],
        ← hMcEq,
        show (mPreFit ++ t).take (measurementCount preMul425Opt) = mPreFit by rw [← hmPreFit_len, List.take_left],
        show (mPreFit ++ t).drop (measurementCount preMul425Opt) = t by rw [← hmPreFit_len, List.drop_left],
        hmPreFit_run, hs_pre] at h1
    exact h1
  -- Now fix `mHead` (for `seamTail`) and `mAfterPre` (for `afterPre`) from `mPreFit`:
  obtain ⟨mHead, hmHead⟩ : ∃ t, mPreFit.take (measurementCount seamTail) = t := ⟨_, rfl⟩
  obtain ⟨mAfterPre, hmAfterPre⟩ : ∃ t, mPreFit.drop (measurementCount seamTail) = t := ⟨_, rfl⟩
  obtain ⟨mSeam, hmSeam⟩ : ∃ t, WindowFieldJourney.joinTapes (hostedPacket85Ext24 false) mH
      (WindowFieldJourney.joinTapes (W4_Q1518_Walk380.signBracketPay pay85OpenExt24) mS mHead) = t := ⟨_, rfl⟩
  have hSeamRunH : run (hostedPacket85Ext24 false) mSeam (StairField2V3Seg.pullIn a86) = H := by
    have hnil : ∀ (t : List Bool) (x : State), run [] t x = x := fun _ _ => by unfold run; rfl
    have h1 := WindowFieldJourney.joined (hostedPacket85Ext24 false) [] mH
      (WindowFieldJourney.joinTapes (W4_Q1518_Walk380.signBracketPay pay85OpenExt24) mS mHead)
      (StairField2V3Seg.pullIn a86)
    rw [List.append_nil, hnil, hmSeam] at h1
    exact h1.trans hH
  have hWordSeam : W4_Packet85Codec.wordAt (run (hostedPacket85Ext24 false) mSeam (StairField2V3Seg.pullIn a86))
      (MeasuredCodec5.bitRun PackCutExit.E138x x85) := by
    rw [hSeamRunH, ← hH]; exact word85
  obtain ⟨mb, t1, t2, t3, hshape⟩ := N1SeamAMul.return_shape_state (StairField2V3Seg.pullIn a86) mSeam [] []
    x85 hx85 hl85 hWordSeam (by rw [hSeamRunH]; exact cleanH) (by rw [hSeamRunH]; exact usedH)
  have hPhys : run (N1Div.A2.fullPacket24 false) (WindowFieldJourney.joinTapes (hostedPacket85Ext24 false) mSeam []) (StairField2V3Seg.pullIn a86) =
      run W4_Hosted450Facts.encode85 [] H := by
    rw [N1Row450.fullPacket24_split_reverse, WindowFieldJourney.joined, hSeamRunH]
  rw [hPhys] at hshape
  have secondB := W4_Mul450Cut20.restore_cut85 F.x good _ _ _ r20 _ rec20 mb match85 fit20 saved20 frames20 win20 code
  obtain ⟨fitB2, oddB2, framesB2, savedB2, -, -, -⟩ := secondB
  have hClosed : W4_Packet85Codec.wordAt
      (run (W3_Walk395.signBracketPay (W3_Walk395.signPayUpTo 89)) mb (run W4_Hosted450Facts.encode85 [] H))
      (MeasuredCodec5.bitRun (Rolling1588.codeEncode true) x85) := by
    have e138 : W4_Packet85Codec.wordAt H (MeasuredCodec5.bitRun PackCutTrip.E138 x85) := by
      rw [(W4_Packet85SignParity.word_parity x85 hx85 hl85).1, ← hH]
      exact word85
    exact ECDSAAdd.Entrant.N1Row450.closed_bracket_word24 _ _ _ (W4_Packet85OpenSign.closed_word H [] x85 hx85 hl85 e138)
  obtain ⟨V2, hV2⟩ : ∃ z, run (W3_Walk395.signBracketPay (W3_Walk395.signPayUpTo 89)) mb (run W4_Hosted450Facts.encode85 [] H) = z := ⟨_, rfl⟩
  rw [hV2] at hshape fitB2 savedB2 hClosed
  obtain ⟨rSigned, hrSigned⟩ : ∃ z, W3_ContractsB3.setRowSign r20 (b.basis W3_ContractsB3.rowSignWire) = z := ⟨_, rfl⟩
  rw [hb, hrSigned] at fitB2 framesB2
  rw [hb, hrSigned, ← hb] at oddB2
  have hCut20 : W4_Mul450Join.Cut20 k F V2 rSigned tape :=
    ⟨fitB2, oddB2, framesB2, savedB2, ⟨x85, hx85, hl85, hClosed⟩⟩
  obtain ⟨outV, houtV⟩ : ∃ z, run (W3_ContractsB3.bridge425Stock false) [] (W4_Mul450Inverse.virtual V2 rSigned) = z := ⟨_, rfl⟩
  have hSeamOut : run seamTail mHead st =
      run (renameProgram rowSwapPerm24C87 (TailB2.ArchiveSeg88.restoreP ++ checkpointPrimitives.orientR 450)) t3
        (run move12_62_87 t2 (run (renameProgram (rowSwapPerm24 62) (checkpointPrimitives.unpack 62)) t1
          (run (Rolling1588.codeDecodeAt true W4_Packet85Codec.port) [] V2))) := by
    rw [← hshape, hSeamEq, List.append_assoc (hostedPacket85Ext24 false), ← hmSeam,
        WindowFieldJourney.joined, WindowFieldJourney.joined, hH, ← hVP6_eq]
  have hRunPackOut : ∀ t, run pack425BodyG0 t s_pre = outV := by
    intro t
    rw [hPreEq t, run_append seamTail afterPre, hmHead, hmAfterPre, hSeamOut]
    have hJ : run pack425BodyG0 t (run afterPre mAfterPre
        (run (renameProgram rowSwapPerm24C87 (TailB2.ArchiveSeg88.restoreP ++ checkpointPrimitives.orientR 450)) t3
          (run move12_62_87 t2 (run (renameProgram (rowSwapPerm24 62) (checkpointPrimitives.unpack 62)) t1
            (run (Rolling1588.codeDecodeAt true W4_Packet85Codec.port) [] V2))))) =
      run N1SeamAMul.inverseTail24_A
        (WindowFieldJourney.joinTapes (Rolling1588.codeDecodeAt true W4_Packet85Codec.port) []
          (WindowFieldJourney.joinTapes (renameProgram (rowSwapPerm24 62) (checkpointPrimitives.unpack 62)) t1
            (WindowFieldJourney.joinTapes move12_62_87 t2
              (WindowFieldJourney.joinTapes (renameProgram rowSwapPerm24C87 (TailB2.ArchiveSeg88.restoreP ++ checkpointPrimitives.orientR 450)) t3
                (WindowFieldJourney.joinTapes afterPre mAfterPre t))))) V2 := by
      unfold N1SeamAMul.inverseTail24_A
      rw [WindowFieldJourney.joined, WindowFieldJourney.joined, WindowFieldJourney.joined, WindowFieldJourney.joined,
          hAfterEq, WindowFieldJourney.joined]
    rw [hJ, N1SeamAMul.keyEq24_A_proved k F V2 rSigned tape _ hCut20, houtV]
  have hRest425Out : RestState425
      (StairBridgeDomain.realNatState F.x ECDSAAdd.p 425).u
      (StairBridgeDomain.realNatState F.x ECDSAAdd.p 425).v
      (StairBridgeDomain.realSign F.x ECDSAAdd.p 425) outV.basis := by
    rw [← houtV]; exact outV_restState425 k F V2 rSigned tape hCut20
  obtain ⟨mPk', hmPk'⟩ := pack425_Z_of_rest_out _ _ _ (N1SeamACodec.skywalkAny425 F.x F.x_pos F.x_lt)
    s_pre outV hRunPackOut hRest425Out mPk
  refine ⟨WindowFieldJourney.joinTapes preMul425Opt mPreOpt mPk', ?_⟩
  rw [hOptSplit, WindowFieldJourney.joined, hs_pre, hmPk']

/-! ### Step 6: `simAt_frame_Z` & `mulRunEq_Z` (ALL 7 Multiply Sites = `-38 T, -37 M`) -/

attribute [local irreducible]
  N1KM.S0 N1KM.S1 N1KM.S2 N1KM.S3 N1KM.S4 N1KM.S5 S6_Z S7_Z S8_Z S9_Z
  N1KM.V0 N1KM.V1 N1KM.V2 N1KM.V3 N1KM.V4 N1KM.V5 N1KM.V6 N1KM.V7 N1KM.V8 N1KM.V9
  N1KM.cA0 N1KM.cA1 N1KM.cA6 N1KM.cA9 N1KM.cA10
  N1KM.mulRawV1a N1Skel.mulRawN1 mulRaw_Z mulRawNoRS_Z in
theorem simAt_frame_Z {k : Nat} {o : State} (ho : N1KM.MulInit k o) :
    N1KM.SimAt o (mulRawNoRS_Z k) (N1KM.frame N1KM.V0 N1KM.V1 N1KM.V2 N1KM.V3 N1KM.V4 N1KM.V5 N1KM.V6 N1KM.V7 N1KM.V8 N1KM.V9 k) := by
  unfold mulRawNoRS_Z N1KM.frame
  refine N1KM.SimAt.snoc_same ?_ _
  refine N1KM.SimAt.snoc ?_ (fun m _ => win9_Z k o ho m)
  refine N1KM.SimAt.snoc_same ?_ _
  refine N1KM.SimAt.snoc ?_ (fun m _ => win8_Z k o ho m)
  refine N1KM.SimAt.snoc ?_ (fun m _ => win7_Z k o ho m)
  refine N1KM.SimAt.snoc ?_ (fun m _ => win6_Z k o ho m)
  refine N1KM.SimAt.snoc_same ?_ _
  refine N1KM.SimAt.snoc ?_ (fun m _ => N1KM.win5 k o ho m)
  refine N1KM.SimAt.snoc ?_ (fun m _ => N1KM.win4 k o ho m)
  refine N1KM.SimAt.snoc ?_ (fun m _ => N1KM.win3 k o ho m)
  refine N1KM.SimAt.snoc ?_ (fun m _ => N1KM.win2 k o ho m)
  refine N1KM.SimAt.snoc ?_ (fun m _ => N1KM.win1_proved k o ho m)
  refine N1KM.SimAt.snoc_same ?_ _
  refine N1KM.SimAt.snoc ?_ (fun m _ => N1KM.win0 k o ho m)
  exact N1KM.SimAt.refl o _

attribute [local irreducible] N1KM.mulRawV1a N1Skel.mulRawN1 mulRaw_Z mulRawNoRS_Z in
theorem mulRunEq_Z
    (hUnl : N1KDd.Sim (renameProgram TailB2.phiSeg87' unleaveXE5_S)
      (renameProgram TailB2.phiSeg87' (ccxToCxAt 168 false (ccxToCxAt 82 true Shadow20.MergeCut_h31.unleaveXE5_h31))))
    (hE45R : N1KDd.Sim (renameProgram TailB2.phiSeg87' edge45P_newR_S.flatten)
      (renameProgram TailB2.phiSeg87' Shadow20.MergeCut_h31.edge45P_h31.newR.flatten))
    (k : Nat) :
    N1Skel.MulRunEq k (mulRaw_Z k) (N1Skel.mulRawN1 N1Skel.VS k) := by
  have hRS : N1Skel.MulRunEq k (mulRaw_Z k) (mulRawNoRS_Z k) :=
    N1KDd.mulRunEq_of_sim (mulRaw_Z_sim_noRS hUnl hE45R k)
  have hNoRS : N1Skel.MulRunEq k (mulRawNoRS_Z k) (N1Skel.mulRawN1 N1Skel.VS k) := by
    intro s o F ag hv m
    obtain ⟨m', _, e⟩ := simAt_frame_Z (k := k) (o := o) ⟨s, F, ag, hv⟩ m
    refine ⟨m', ?_⟩
    rw [← ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.mulRawV1a_eq_skel_local k, N1KM.mulRawV1a_frame]
    exact e
  intro s o F ag hv m
  obtain ⟨m1, e1⟩ := hRS F ag hv m
  obtain ⟨m2, e2⟩ := hNoRS F ag hv m1
  exact ⟨m2, e1.trans e2⟩


end PartDMul

section PartDDiv

/-! ## Part D.2: Division Semantics (`divRunEq_Z`, All 7 Sites `D1..D7`, `-38 T, -37 M`) -/

private theorem fieldRename_app_d (A B : Program) :
    StairSchedule.fieldRename (A ++ B) = StairSchedule.fieldRename A ++ StairSchedule.fieldRename B := by
  simp only [StairSchedule.fieldRename, StairSchedule.parityRename, renameProgram, List.map_append]

private theorem renameProgram_app_d (f : Wire → Wire) (A B : Program) :
    renameProgram f (A ++ B) = renameProgram f A ++ renameProgram f B := List.map_append

/-! ### Step 1: Basis `733 = false` Preservation through `unpack*_Z` -/

private theorem not_mem_733_toggles :
    733 ∉ wires (toggleCtrl flagF380 codecLayout380.z flagU380) ∧
    733 ∉ wires (toggleUncond codecLayout410.z flagU410) ∧
    733 ∉ wires (toggleUncond codecLayout425.z flagU425) := by
  refine ⟨by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel),
          by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel),
          by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)⟩

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.measurementCount renameProgram
  unrelocate132 unrelocate102 unrelocate87Eff moveF3_380_in
  unpackDecFused132 unpackDecFused high132Program high102Program StairCodec.highProgram
  W4_ShadowCodecBridge.shadowUnpackPostG0 W4_ShadowCodecBridge.shadowUnpack0bPostG0 in
theorem basis_733_preserved_unpack380_Z_move (m : List Bool) (s : State) (h0 : s.basis 733 = false) :
    (run (unpack380BodyG0_Z ++ moveF3_380_in) m s).basis 733 = false := by
  rw [unpack380BodyG0_Z.eq_def]
  simp only [List.append_assoc, run_append]
  apply ECDSAAdd.Entrant.N1KDc.basis_false_preserved_of_writesNot 733 moveF3_380_in _ _ _ ECDSAAdd.Entrant.N1KDc.unpack_pre_writesNot_733.2.2.1
  apply ECDSAAdd.Entrant.N1KDc.basis_false_preserved_of_not_mem 733 _ ECDSAAdd.Entrant.N1KDc.not_mem_unpack380_tail.2
  have h733 : 733 ∉ wires (unpackDecFused132 codecLayout380 74 (high132Program codecLayout380)
      (toggleCtrl flagF380 codecLayout380.z flagU380)) := fun hm => by
    rcases Finset.mem_union.mp (ECDSAAdd.Entrant.W4_Q1518_SweepConstGeWire.unpackDecFused132_wires_sub_old _ _ _ hm) with h1 | h2
    · exact ECDSAAdd.Entrant.N1KDc.not_mem_unpack380_tail.1 h1
    · exact not_mem_733_toggles.1 h2
  apply ECDSAAdd.Entrant.N1KDc.basis_false_preserved_of_not_mem 733 _ h733
  exact ECDSAAdd.Entrant.N1KDc.basis_false_preserved_of_writesNot 733 _ _ s h0 ECDSAAdd.Entrant.N1KDc.unpack_pre_writesNot_733.1

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.measurementCount renameProgram
  unrelocate132 unrelocate102 unrelocate87Eff moveF3_380_in
  unpackDecFused132 unpackDecFused high132Program high102Program StairCodec.highProgram
  W4_ShadowCodecBridge.shadowUnpackPostG0 W4_ShadowCodecBridge.shadowUnpack0bPostG0 in
theorem basis_733_preserved_unpack410_Z (m : List Bool) (s : State) (h0 : s.basis 733 = false) :
    (run unpack410BodyG0_Z m s).basis 733 = false := by
  rw [unpack410BodyG0_Z.eq_def]
  simp only [List.append_assoc, run_append]
  apply ECDSAAdd.Entrant.N1KDc.basis_false_preserved_of_not_mem 733 _ ECDSAAdd.Entrant.N1KDc.not_mem_unpack410_tail.2
  have h733 : 733 ∉ wires (unpackDecFused codecLayout410 102 60 (high102Program codecLayout410)
      (toggleUncond codecLayout410.z flagU410)) := fun hm => by
    rw [unpackDecFused_wires codecLayout410 102 60 _ _ (by decide) (by decide), Finset.mem_union] at hm
    rcases hm with h1 | h2
    · exact ECDSAAdd.Entrant.N1KDc.not_mem_unpack410_tail.1 h1
    · exact not_mem_733_toggles.2.1 h2
  apply ECDSAAdd.Entrant.N1KDc.basis_false_preserved_of_not_mem 733 _ h733
  exact ECDSAAdd.Entrant.N1KDc.basis_false_preserved_of_writesNot 733 _ _ s h0 ECDSAAdd.Entrant.N1KDc.unpack_pre_writesNot_733.2.2.2.1

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.measurementCount renameProgram
  unrelocate132 unrelocate102 unrelocate87Eff moveF3_380_in
  unpackDecFused132 unpackDecFused high132Program high102Program StairCodec.highProgram
  W4_ShadowCodecBridge.shadowUnpackPostG0 W4_ShadowCodecBridge.shadowUnpack0bPostG0 in
theorem basis_733_preserved_unpack425_Z (m : List Bool) (s : State) (h0 : s.basis 733 = false) :
    (run unpack425BodyG0_Z m s).basis 733 = false := by
  rw [unpack425BodyG0_Z.eq_def, unrelocate87Eff.eq_def]
  simp only [List.append_assoc, run_append]
  apply ECDSAAdd.Entrant.N1KDc.basis_false_preserved_of_not_mem 733 _ ECDSAAdd.Entrant.N1KDc.not_mem_unpack425_tail.2
  have h733 : 733 ∉ wires (unpackDecFused codecLayout425 87 53 (StairCodec.highProgram codecLayout425 87)
      (toggleUncond codecLayout425.z flagU425)) := fun hm => by
    rw [unpackDecFused_wires codecLayout425 87 53 _ _ (by decide) (by decide), Finset.mem_union] at hm
    rcases hm with h1 | h2
    · exact ECDSAAdd.Entrant.N1KDc.not_mem_unpack425_tail.1 h1
    · exact not_mem_733_toggles.2.2 h2
  apply ECDSAAdd.Entrant.N1KDc.basis_false_preserved_of_not_mem 733 _ h733
  apply ECDSAAdd.Entrant.N1KDc.basis_false_preserved_of_writesNot 733 _ _ s h0
  rw [ECDSAAdd.Entrant.N1KDc.writesNot_rename_perm, ECDSAAdd.Entrant.N1KDc.unpack_pre_writesNot_733.2.2.2.2.2.2.2]
  exact ECDSAAdd.Entrant.N1KDc.unpack_pre_writesNot_733.2.2.2.2.2.1

/-! ### Step 2: Intermediate Division Programs & Stages 1–2 (`divRaw_Z` → `divRawNoRS_Z` → `divRawPC_PD_Z`) -/

def cutRow380Div_Z_noRS : Program :=
  unpack380BodyG0_Z ++ moveF3_380_in ++ N1KDc.core380To410F_noRS ++
    move132To102Full ++ pack410BodyG0_Z ++ row380PacketsDiv

def cutRow410Div_Z_noRS : Program :=
  unpack410BodyG0_Z ++ N1KDc.core410To425F_noRS ++ move102To87Full ++ pack425BodyG0_Z ++
    row410PacketsDiv_PC

def archiveSeg450Ext24Div_Z_noRS : Program :=
  unpack425BodyG0_Z ++
    renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' preCore450Div_noRS) ++
    newDiv450Core_Z ++
    e138Placed450

def entryTailPrefix_Z_noRS : Program :=
  group75SignExt24 true ++
    cutRow380Div_Z_noRS ++
    cutRow410Div_Z_noRS ++
    archiveSeg450Ext24Div_Z_noRS ++ archivePacketsExt24F ++
    cutRowHighDiv_PC 62 47 450 465 90 3 ++
    cutRowHighDiv_PC 47 32 465 480 93 3 ++
    cutRowHighDiv_PC 32 22 480 490 96 2 ++
    cutRowHighDiv_PC 22 12 490 500 98 2 ++
    forwardLastExt24_PC

def entryFieldHosted_Z_noRS : Program :=
  StairSchedule.fieldRename
    (firstPacketQ1518 true ++ FourScratchWindow.clearProgram ++
      renameProgram Prefix1590.borrow entryTailPrefix_Z_noRS) ++
    setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename entryLowSuffix_Stack ++
    StairSchedule.hostedX ++ WindowFieldParity.setup

def divRawNoRS_Z : Program :=
  renameProgram phaseHost (Stair44Kernel.firstR ++ walkTrue380F_Opt ++ firstPack380Tail_Z) ++
    entryFieldHosted_Z_noRS ++ renameProgram phaseHost Stair44Outer.reverseEnd ++ N1KDc.divTailNoRS

def cutRow380Div_Z_PD : Program :=
  unpack380BodyG0_Z ++ moveF3_380_in ++ renameProgram phiSeg132' core380To410F_Opt ++
    move132To102Full ++ pack410BodyG0_Z ++ row380PacketsDiv

def cutRow380Div_Opt_P410Z : Program :=
  unpack380BodyG0 ++ moveF3_380_in ++ renameProgram phiSeg132' core380To410F_Opt ++
    move132To102Full ++ pack410BodyG0_Z ++ row380PacketsDiv

def cutRow410Div_Z_PC_PD : Program :=
  unpack410BodyG0_Z ++ renameProgram phiSeg102' core410To425F_PC ++
    move102To87Full ++ pack425BodyG0_Z ++ row410PacketsDiv_PC

def cutRow410Div_Z_PCOnly : Program :=
  unpack410BodyG0 ++ renameProgram phiSeg102' core410To425F_PC ++
    move102To87Full ++ pack425BodyG0_Z ++ row410PacketsDiv_PC

def cutRow410Div_Z_Opt : Program :=
  unpack410BodyG0 ++ renameProgram phiSeg102' core410To425F_Opt ++
    move102To87Full ++ pack425BodyG0_Z ++ row410PacketsDiv

def archiveSeg450Ext24Div_Z_Opt : Program :=
  unpack425BodyG0_Z ++
    renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' preCore450Div_Opt) ++
    newDiv450Core_Z ++
    e138Placed450

def archiveSeg450Ext24Div_P450Z_Opt : Program :=
  unpack425BodyG0 ++
    renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' preCore450Div_Opt) ++
    newDiv450Core_Z ++
    e138Placed450

def entryTailPrefix_Z_PC_PD : Program :=
  group75SignExt24 true ++
    cutRow380Div_Z_PD ++
    cutRow410Div_Z_PC_PD ++
    archiveSeg450Ext24Div_Z_Opt ++ archivePacketsExt24F ++
    cutRowHighDiv_PC 62 47 450 465 90 3 ++
    cutRowHighDiv_PC 47 32 465 480 93 3 ++
    cutRowHighDiv_PC 32 22 480 490 96 2 ++
    cutRowHighDiv_PC 22 12 490 500 98 2 ++
    forwardLastExt24_PC

def entryFieldHosted_Z_PC_PD : Program :=
  StairSchedule.fieldRename
    (firstPacketQ1518 true ++ FourScratchWindow.clearProgram ++
      renameProgram Prefix1590.borrow entryTailPrefix_Z_PC_PD) ++
    setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename entryLowSuffix_Stack ++
    StairSchedule.hostedX ++ WindowFieldParity.setup

def divRawPC_PD_Z : Program :=
  renameProgram phaseHost (Stair44Kernel.firstR ++ walkTrue380F_Opt ++ firstPack380Tail_Z) ++
    entryFieldHosted_Z_PC_PD ++ renameProgram phaseHost Stair44Outer.reverseEnd ++ N1KDPruned.divTail

def entryTailPrefix_Z_PC : Program :=
  group75SignExt24 true ++
    cutRow380Div_Opt ++
    cutRow410Div_Z_PCOnly ++
    archiveSeg450Ext24Div_Z_Opt ++ archivePacketsExt24F ++
    cutRowHighDiv_PC 62 47 450 465 90 3 ++
    cutRowHighDiv_PC 47 32 465 480 93 3 ++
    cutRowHighDiv_PC 32 22 480 490 96 2 ++
    cutRowHighDiv_PC 22 12 490 500 98 2 ++
    forwardLastExt24_PC

def entryFieldHosted_Z_PC : Program :=
  StairSchedule.fieldRename
    (firstPacketQ1518 true ++ FourScratchWindow.clearProgram ++
      renameProgram Prefix1590.borrow entryTailPrefix_Z_PC) ++
    setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename entryLowSuffix_Stack ++
    StairSchedule.hostedX ++ WindowFieldParity.setup

def divRawPC_Z : Program :=
  N1KDPruned.divHeadOf walkTrue380F_Opt entryFieldHosted_Z_PC ++ N1KDPruned.divTail

def divTo90PC_Z : Program :=
  N1KDPackCut.divTo90Of walkTrue380F_Opt cutRow380Div_Opt cutRow410Div_Z_PCOnly archiveSeg450Ext24Div_Z_Opt

def divTo90V1a_Z : Program :=
  N1KDPackCut.divTo90Of walkTrue380F_Opt cutRow380Div_Opt cutRow410Div_Z_Opt archiveSeg450Ext24Div_Z_Opt

def divTo90V1a_D6_Z : Program :=
  N1KDPackCut.divTo90Of walkTrue380F_Opt cutRow380Div_Opt cutRow410Div_Opt archiveSeg450Ext24Div_Z_Opt

def divTo90V1a_D7_Z : Program :=
  N1KDPackCut.divTo90Of walkTrue380F_Opt cutRow380Div_Opt cutRow410Div_Opt archiveSeg450Ext24Div_P450Z_Opt

def dxVA_Z : Program :=
  unpack410BodyG0 ++ renameProgram phiSeg102' core410To425F_Opt ++ move102To87Full ++ pack425BodyG0_Z

def DXStockSpec_Z : Prop :=
  ∀ (x : Nat) (good : WideReference.Bounds x ECDSAAdd.p) (raw : State)
    (stage : Rolling1588.Integer.Stage base true x ECDSAAdd.p 45 raw.basis)
    (norm : StockWalkWindow.NewNormalized true x)
    (hclear01 : raw.basis (base (Placement5.H 0)) = false ∧
      raw.basis (base (Placement5.H 1)) = false)
    (m1 m2 t : List Bool),
    ∃ t',
      run dxVA_Z t (pullState phaseRelabel (W4_Q1518_Sem410.uAfter380Walk m1 m2 raw)) =
      run N1SeamADiv.dxVA t' (pullState phaseRelabel (W4_Q1518_Sem410.uAfter380Walk m1 m2 raw))

def Seg450DivSpec_Z : Prop :=
  ∀ {o s : State} (F : StairConcreteAssembly.EntryFrame s)
    (ag : OddStockLockstep.AgreeOutsideR o s)
    (hR : regValue OddStockLockstep.fieldR o.basis = P1Life.oddWord (F.Y / 2))
    (m84 mPre mCore : List Bool),
    ∃ m',
      run newDiv450Core_Z mCore (run ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.pre450DivOpt mPre
        (StairField2V3Seg.pullIn (run N1D1.divTo84D1 m84 o))) =
      run oldDiv450Core m' (run ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.pre450DivOpt mPre
        (StairField2V3Seg.pullIn (run N1D1.divTo84D1 m84 o)))

attribute [local irreducible]
  ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.measurementCount renameProgram
  walkTrue380F_S walkTrue380F_Opt W4_Q1518_Assembly.walkTrue380F
  firstPack380Tail_Z firstPack380Tail phaseBMove132Full
  unpack380BodyG0 unpack380BodyG0_S unpack380BodyG0_Z pack380BodyG0 pack380BodyG0_Z
  pack410BodyG0 pack410BodyG0_Z unpack410BodyG0 unpack410BodyG0_S unpack410BodyG0_Z
  pack425BodyG0 pack425BodyG0_Z unpack425BodyG0 unpack425BodyG0_Z
  pack450BodyG0 pack450BodyG0_Z newDiv450Core newDiv450Core_Z oldDiv450Core
  moveF3_380_in move132To102Full move102To87Full move87To62Full
  core380To410F_S core410To425F_S N1KDc.core380To410F_noRS N1KDc.core410To425F_noRS
  core380To410F_Opt core410To425F_PC core410To425F_Opt
  row380PacketsDiv row410PacketsDiv row410PacketsDiv_PC
  preCore450Div_noRS preCore450Div_Opt e138Placed450 archivePacketsExt24F
  group75SignExt24 firstPacketQ1518 FourScratchWindow.clearProgram
  setupOpen100 StairSchedule.hostedX WindowParityCaller.signWin
  entryLowSuffix_Stack WindowFieldParity.setup Stair44Outer.reverseEnd Stair44Kernel.firstR
  cutRowHighDiv_PC forwardLastExt24_PC N1Skel.divTailS N1KDc.divTailNoRS N1KDPruned.divTail
  N1KDPackCut.divTail N1KDPackCut.post90_PC N1KDPackCut.post90_V0 N1Div.Div2.packets24
  ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.pre450DivOpt

theorem divRaw_Z_sim_noRS (H : DivMainHooks) : N1KDd.Sim divRaw_Z divRawNoRS_Z := by
  have hTail : N1KDd.Sim N1Skel.divTailS N1KDc.divTailNoRS := by
    unfold N1Skel.divTailS N1KDc.divTailNoRS
    exact N1KDd.Sim.rename_inj _ (Equiv.injective _)
      ((N1KDd.walkFalse450Ext24R_S_sim 55).app (N1KDd.Sim.refl _))
  have hc380 : N1KDc.core380To410F_noRS = N1KDd.core380To410F_noRS := by
    unfold N1KDc.core380To410F_noRS N1KDd.core380To410F_noRS; rfl
  have hc410 : N1KDc.core410To425F_noRS = N1KDd.core410To425F_noRS := by
    unfold N1KDc.core410To425F_noRS N1KDd.core410To425F_noRS; rfl
  have hPre450 : N1KDd.Sim
      (renameProgram TailB2.phiSeg87' preCore450Div_S)
      (renameProgram TailB2.phiSeg87' preCore450Div_noRS) := by
    unfold preCore450Div_S preCore450Div_noRS; dsimp only
    simp only [renameProgram_app_d, List.flatten_append]
    refine (((N1KDd.Sim.refl _).app ?_).app H.hLvE5).app (N1KDd.Sim.refl _)
    exact (((N1KDd.Sim.refl _).app H.hE45F).app (N1KDd.Sim.refl _))
  have hSeg450 : N1KDd.Sim archiveSeg450Ext24Div_Z archiveSeg450Ext24Div_Z_noRS := by
    unfold archiveSeg450Ext24Div_Z archiveSeg450Ext24Div_Z_noRS
    exact ((((N1KDd.Sim.refl _).app (N1KDd.Sim.rename_inj _ (Equiv.injective _) hPre450)).app
      (N1KDd.Sim.refl _)).app (N1KDd.Sim.refl _))
  have h380 : N1KDd.Sim cutRow380Div_Z cutRow380Div_Z_noRS := by
    unfold cutRow380Div_Z cutRow380Div_Z_noRS; rw [hc380]
    exact (((((N1KDd.Sim.refl _).app (N1KDd.Sim.refl _)).app N1KDd.core380To410F_S_sim).app
      (N1KDd.Sim.refl _)).app (N1KDd.Sim.refl _)).app (N1KDd.Sim.refl _)
  have h410 : N1KDd.Sim cutRow410Div_Z cutRow410Div_Z_noRS := by
    unfold cutRow410Div_Z cutRow410Div_Z_noRS row410PacketsDiv_PC; rw [hc410]
    exact ((((N1KDd.Sim.refl _).app N1KDd.core410To425F_S_sim).app (N1KDd.Sim.refl _)).app
      (N1KDd.Sim.refl _)).app (N1KDd.Sim.refl _)
  unfold divRaw_Z divRawNoRS_Z divHead_Z
  refine N1KDd.Sim.app ?_ hTail
  refine (N1KDd.Sim.app
    (N1KDd.Sim.rename_inj _ (Equiv.injective _)
      (((N1KDd.Sim.refl _).app N1KDd.walkTrue380F_S_sim).app (N1KDd.Sim.refl _))) ?_).app (N1KDd.Sim.refl _)
  unfold entryFieldHosted_Z entryFieldHosted_Z_noRS
  refine (((((((N1KDd.Sim.fieldRename ?_).app (N1KDd.Sim.refl _)).app (N1KDd.Sim.refl _)).app
    (N1KDd.Sim.refl _)).app (N1KDd.Sim.refl _)).app (N1KDd.Sim.refl _)).app (N1KDd.Sim.refl _))
  refine ((N1KDd.Sim.refl _).app (N1KDd.Sim.refl _)).app (N1KDd.Sim.rename_inj _ (Equiv.injective _) ?_)
  unfold entryTailPrefix_Z entryTailPrefix_Z_noRS archiveRow450Ext24Div_Z
  simp only [List.append_assoc]
  exact (N1KDd.Sim.refl _).app (h380.app (h410.app (hSeg450.app (N1KDd.Sim.refl _))))

theorem divRawNoRS_Z_run_eq (H : DivMainHooks) (m : List Bool) (s : State) :
    run divRawNoRS_Z m s = run divRawPC_PD_Z m s := by
  have hA1 : ∀ m0 s0, (run (group75SignExt24 true ++ (unpack380BodyG0_Z ++ moveF3_380_in)) m0 s0).basis 733 = false :=
    fun m0 s0 => by rw [run_append]; exact basis_733_preserved_unpack380_Z_move _ _ (ECDSAAdd.Entrant.N1KDc.basis_733_false_after_group75 _ s0)
  have hA2 : ∀ m0 s0, (run ((move132To102Full ++ pack410BodyG0_Z ++ row380PacketsDiv) ++ unpack410BodyG0_Z) m0 s0).basis 733 = false :=
    fun m0 s0 => by
      rw [run_append, run_append (move132To102Full ++ pack410BodyG0_Z)]
      exact basis_733_preserved_unpack410_Z _ _ (ECDSAAdd.Entrant.N1KDc.basis_733_false_after_row380PacketsDiv _ _)
  have hA3 : ∀ m0 s0, (run ((move102To87Full ++ pack425BodyG0_Z ++ row410PacketsDiv_PC) ++ unpack425BodyG0_Z) m0 s0).basis 733 = false :=
    fun m0 s0 => by
      rw [run_append, run_append (move102To87Full ++ pack425BodyG0_Z)]
      exact basis_733_preserved_unpack425_Z _ _ (ECDSAAdd.Entrant.N1KDc.basis_733_false_after_row410PacketsDiv_PC _ _)
  let tail450 : Program :=
    newDiv450Core_Z ++ e138Placed450 ++ archivePacketsExt24F ++
    cutRowHighDiv_PC 62 47 450 465 90 3 ++ cutRowHighDiv_PC 47 32 465 480 93 3 ++
    cutRowHighDiv_PC 32 22 480 490 96 2 ++ cutRowHighDiv_PC 22 12 490 500 98 2 ++
    forwardLastExt24_PC
  have hPref : ∀ m0 s0, run entryTailPrefix_Z_noRS m0 s0 = run entryTailPrefix_Z_PC_PD m0 s0 := by
    have hL : entryTailPrefix_Z_noRS =
        (group75SignExt24 true ++ (unpack380BodyG0_Z ++ moveF3_380_in)) ++
        (N1KDc.core380To410F_noRS ++
          (((move132To102Full ++ pack410BodyG0_Z ++ row380PacketsDiv) ++ unpack410BodyG0_Z) ++
            (N1KDc.core410To425F_noRS ++
              (((move102To87Full ++ pack425BodyG0_Z ++ row410PacketsDiv_PC) ++ unpack425BodyG0_Z) ++
                (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' preCore450Div_noRS) ++ tail450))))) := by
      unfold entryTailPrefix_Z_noRS cutRow380Div_Z_noRS cutRow410Div_Z_noRS archiveSeg450Ext24Div_Z_noRS
      dsimp only [tail450]; simp only [List.append_assoc]
    have hR : entryTailPrefix_Z_PC_PD =
        (group75SignExt24 true ++ (unpack380BodyG0_Z ++ moveF3_380_in)) ++
        (renameProgram phiSeg132' core380To410F_Opt ++
          (((move132To102Full ++ pack410BodyG0_Z ++ row380PacketsDiv) ++ unpack410BodyG0_Z) ++
            (renameProgram phiSeg102' core410To425F_PC ++
              (((move102To87Full ++ pack425BodyG0_Z ++ row410PacketsDiv_PC) ++ unpack425BodyG0_Z) ++
                (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' preCore450Div_Opt) ++ tail450))))) := by
      unfold entryTailPrefix_Z_PC_PD cutRow380Div_Z_PD cutRow410Div_Z_PC_PD archiveSeg450Ext24Div_Z_Opt
      dsimp only [tail450]; simp only [List.append_assoc]
    intro m0 s0; rw [hL, hR]
    exact ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.run_chain_733 hA1 H.hCore380 H.hMc380
      (ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.run_chain_733 hA2 H.hCore410 H.hMc410
        (ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.run_chain_733 hA3
          ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.preCore450Div_noRS_run_eq
          ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.mc_preCore450Div_noRS_eq
          (fun _ _ => rfl))) m0 s0
  have hMcPref : measurementCount entryTailPrefix_Z_noRS = measurementCount entryTailPrefix_Z_PC_PD := by
    unfold entryTailPrefix_Z_noRS entryTailPrefix_Z_PC_PD cutRow380Div_Z_noRS cutRow380Div_Z_PD
      cutRow410Div_Z_noRS cutRow410Div_Z_PC_PD archiveSeg450Ext24Div_Z_noRS archiveSeg450Ext24Div_Z_Opt
    simp only [measurementCount_append, H.hMc380, H.hMc410,
      ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.mc_preCore450Div_noRS_eq]
  have hLift : ∀ m0 s0,
      run (StairField2V3Entry.liftF entryTailPrefix_Z_noRS) m0 s0 =
      run (StairField2V3Entry.liftF entryTailPrefix_Z_PC_PD) m0 s0 := fun m0 s0 =>
    W3_ContractsB3.liftsEqOfRun entryTailPrefix_Z_noRS entryTailPrefix_Z_PC_PD m0 s0 (hPref m0 _)
  have hMcLift : measurementCount (StairField2V3Entry.liftF entryTailPrefix_Z_noRS) =
      measurementCount (StairField2V3Entry.liftF entryTailPrefix_Z_PC_PD) := by
    unfold StairField2V3Entry.liftF StairSchedule.fieldRename StairSchedule.parityRename
    simp only [(renameProgram_counts _ _).2]; exact hMcPref
  have hHead : ∀ m0 s0,
      run (renameProgram phaseHost (Stair44Kernel.firstR ++ walkTrue380F_Opt ++ firstPack380Tail_Z) ++
        entryFieldHosted_Z_noRS ++ renameProgram phaseHost Stair44Outer.reverseEnd) m0 s0 =
      run (renameProgram phaseHost (Stair44Kernel.firstR ++ walkTrue380F_Opt ++ firstPack380Tail_Z) ++
        entryFieldHosted_Z_PC_PD ++ renameProgram phaseHost Stair44Outer.reverseEnd) m0 s0 := by
    have hL_eq : ∀ {A1 A2 B : Program}, (∀ m s, run A1 m s = run A2 m s) →
        measurementCount A1 = measurementCount A2 → ∀ m s, run (A1 ++ B) m s = run (A2 ++ B) m s := by
      intro A1 A2 B hA hmc m s; rw [run_append A1, run_append A2, hmc, hA]
    have hR_eq : ∀ {A B1 B2 : Program}, (∀ m s, run B1 m s = run B2 m s) →
        ∀ m s, run (A ++ B1) m s = run (A ++ B2) m s := by
      intro A B1 B2 hB m s; rw [run_append A, run_append A, hB]
    intro m0 s0
    unfold entryFieldHosted_Z_noRS entryFieldHosted_Z_PC_PD
    simp only [fieldRename_app_d, List.append_assoc]
    have hbor : ∀ P : Program, StairSchedule.fieldRename (renameProgram Prefix1590.borrow P) = StairField2V3Entry.liftF P :=
      fun _ => rfl
    simp only [hbor]
    exact hR_eq (hR_eq (hR_eq (hL_eq hLift hMcLift))) m0 s0
  have hMcHead : measurementCount (renameProgram phaseHost (Stair44Kernel.firstR ++ walkTrue380F_Opt ++ firstPack380Tail_Z) ++
        entryFieldHosted_Z_noRS ++ renameProgram phaseHost Stair44Outer.reverseEnd) =
      measurementCount (renameProgram phaseHost (Stair44Kernel.firstR ++ walkTrue380F_Opt ++ firstPack380Tail_Z) ++
        entryFieldHosted_Z_PC_PD ++ renameProgram phaseHost Stair44Outer.reverseEnd) := by
    unfold entryFieldHosted_Z_noRS entryFieldHosted_Z_PC_PD
    have hbor : ∀ P : Program, StairSchedule.fieldRename (renameProgram Prefix1590.borrow P) = StairField2V3Entry.liftF P :=
      fun _ => rfl
    simp only [fieldRename_app_d, hbor, measurementCount_append, hMcLift]
  have hTailEq : N1KDPruned.divTail = N1KDc.divTail := by
    unfold N1KDPruned.divTail N1KDc.divTail; rfl
  unfold divRawNoRS_Z divRawPC_PD_Z
  rw [run_append (renameProgram phaseHost (Stair44Kernel.firstR ++ walkTrue380F_Opt ++ firstPack380Tail_Z) ++
        entryFieldHosted_Z_noRS ++ renameProgram phaseHost Stair44Outer.reverseEnd),
      run_append (renameProgram phaseHost (Stair44Kernel.firstR ++ walkTrue380F_Opt ++ firstPack380Tail_Z) ++
        entryFieldHosted_Z_PC_PD ++ renameProgram phaseHost Stair44Outer.reverseEnd),
      hMcHead, hHead, hTailEq]
  exact ECDSAAdd.Entrant.N1KDc.run_divTailNoRS_eq _ _

/-! ### Step 3: D1 (`pack380BodyG0_Z`), D2 (`unpack380BodyG0_Z`), D3 (`pack410BodyG0_Z`), D4 (`unpack410BodyG0_Z`) -/

private theorem firstPack380Tail_Z_rest_fixed :
    renameProgram Stair44WalkMap.rest firstPack380Tail_Z = firstPack380Tail_Z := by
  apply (renameProgram_congr_support _ id _ ?_).trans (StairField2V3Win.renameProgram_id' _)
  intro q used
  have hsub : wires firstPack380Tail_Z ⊆ wires firstPack380Tail := by
    unfold firstPack380Tail_Z firstPack380Tail
    intro w hw; rw [wires_append, Finset.mem_union] at hw ⊢
    exact hw.elim Or.inl (fun h => Or.inr (by
      rw [renameProgram_support, Finset.mem_image] at h ⊢
      obtain ⟨u, hu, rfl⟩ := h; exact ⟨u, pack380BodyG0_Z_wires_sub hu, rfl⟩))
  exact of_decide_eq_true (StairWireCheck.allSites_sound _ _ N1Open380.tail380Checked q (hsub used))

private theorem cut380OpeningShape_Z :
    W4_Q1518_Assembly.walkTrue380F ++ firstPack380Tail_Z =
      StockWalkPrefix.first true ++ renameProgram Stair44WalkMap.rest
        (W4_Q1518_Assembly.mixedTrue380F ++ firstPack380Tail_Z) := by
  unfold W4_Q1518_Assembly.walkTrue380F StockWalkPrefix.first Stair44WalkRun.forward
  simp only [Six505.rename_append, firstPack380Tail_Z_rest_fixed, List.append_assoc]

theorem opening380_Z_to_opt
    {o s : State} (F : StairConcreteAssembly.EntryFrame s)
    (ag : OddStockLockstep.AgreeOutsideR o s) (m : List Bool) :
    ∃ m',
      run (renameProgram phaseHost (Stair44Kernel.firstR ++ walkTrue380F_Opt ++ firstPack380Tail_Z)) m o =
      run (renameProgram phaseHost (Stair44Kernel.firstR ++ walkTrue380F_Opt ++ firstPack380Tail)) m' o := by
  -- 1. Replace `walkTrue380F_Opt` -> `walkTrue380F` on both sides via `N1Cuts404.rel_walk380F`
  have hRelWalkZ : Shadow20.MergeCut.Rel 14
      (renameProgram phaseHost (Stair44Kernel.firstR ++ walkTrue380F_Opt ++ firstPack380Tail_Z))
      (renameProgram phaseHost (Stair44Kernel.firstR ++ W4_Q1518_Assembly.walkTrue380F ++ firstPack380Tail_Z)) :=
    N1Cuts404.rel395_rename_op _ phaseHost.injective (N1Cuts404.Rel_cong_mid N1Cuts404.rel_walk380F)
  rw [hRelWalkZ.run_eq]
  suffices h : ∃ m',
      run (renameProgram phaseHost (Stair44Kernel.firstR ++ W4_Q1518_Assembly.walkTrue380F ++ firstPack380Tail_Z)) m o =
      run N1D1.opening380 m' o by
    obtain ⟨m', hm'⟩ := h
    refine ⟨m', hm'.trans (ECDSAAdd.Entrant.N1KDPruned.opening380_Opt_eq_run m' o).symm⟩
  have hFormZ : renameProgram phaseHost (Stair44Kernel.firstR ++ W4_Q1518_Assembly.walkTrue380F ++ firstPack380Tail_Z) =
      renameProgram phaseHost (Stair44Kernel.firstR ++ (W4_Q1518_Assembly.walkTrue380F ++ firstPack380Tail_Z)) := by
    rw [List.append_assoc]
  have hForm0 : N1D1.opening380 =
      renameProgram phaseHost (Stair44Kernel.firstR ++ (W4_Q1518_Assembly.walkTrue380F ++ firstPack380Tail)) := by
    unfold N1D1.opening380; rw [List.append_assoc]
  rw [hFormZ, hForm0]
  apply runEq_rename_inj phaseHost.injective
  rw [(fieldOpeningInput F ag).2]
  obtain ⟨t0, ht0⟩ : ∃ z, m.take (measurementCount Stair44Kernel.firstR) = z := ⟨_, rfl⟩
  obtain ⟨t1, ht1⟩ : ∃ z, m.drop (measurementCount Stair44Kernel.firstR) = z := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, run Stair44Kernel.firstR t0 o = z := ⟨_, rfl⟩
  rw [run_append Stair44Kernel.firstR, ht0, ht1, hz]
  obtain ⟨tF, htF⟩ : ∃ z, t1.take (measurementCount (StockWalkPrefix.first true)) = z := ⟨_, rfl⟩
  obtain ⟨tM, htM⟩ : ∃ z, t1.drop (measurementCount (StockWalkPrefix.first true)) = z := ⟨_, rfl⟩
  obtain ⟨raw, stage, pin⟩ := actualInitialFrame F ag t0 tF z hz
  have good := StockWalkEndpoints.bounds F.x F.x_pos F.x_lt
  have norm := StockNativeCompare.normalized true F.x good
  have hStep : ∃ tM',
      run (renameProgram Stair44WalkMap.rest (W4_Q1518_Assembly.mixedTrue380F ++ firstPack380Tail_Z)) tM
          (run (StockWalkPrefix.first true) tF z) =
      run (renameProgram Stair44WalkMap.rest (W4_Q1518_Assembly.mixedTrue380F ++ firstPack380Tail)) tM'
          (run (StockWalkPrefix.first true) tF z) := by
    apply runEq_rename_inj Stair44WalkMap.rest.injective
    rw [pin]
    have hSplitZ : run (W4_Q1518_Assembly.mixedTrue380F ++ firstPack380Tail_Z) tM (pullState (OB5.sig 44) raw) =
        run (renameProgram StairPhysicalLayout.phaseRelabel pack380BodyG0_Z)
          (tM.drop (measurementCount W4_Q1518_Assembly.mixedTrue380F)) (W4_Q1518_Rejoin380.sbm380 raw tM) := by
      rw [run_append W4_Q1518_Assembly.mixedTrue380F, firstPack380Tail_Z,
          run_append phaseBMove132Full, W4_Q1518_Rejoin380.phaseBMove132Full_meas0,
          List.take_zero, List.drop_zero]
      rfl
    rw [hSplitZ]
    obtain ⟨⟨u, v, σ, h380, hsh380, hA380⟩, -, -, -⟩ := W4_Q1518_B1cN1.ex380_bundle F.x good raw stage norm tM
    obtain ⟨mP', hmP'⟩ := runEq_rename_inj StairPhysicalV3.phaseRelabel_injective
      (pack380BodyG0_Z_eq u v σ h380 (pullState StairPhysicalLayout.phaseRelabel (W4_Q1518_Rejoin380.sbm380 raw tM))
        (tM.drop (measurementCount W4_Q1518_Assembly.mixedTrue380F)) hsh380
        (fun q hq => by rw [W4_Q1518_Rejoin380.pull_basis380]; exact hA380 q hq))
    refine ⟨WindowFieldJourney.joinTapes W4_Q1518_Assembly.mixedTrue380F
        (tM.take (measurementCount W4_Q1518_Assembly.mixedTrue380F)) mP', ?_⟩
    rw [hmP', WindowFieldJourney.joined W4_Q1518_Assembly.mixedTrue380F firstPack380Tail,
        firstPack380Tail, run_append phaseBMove132Full,
        W4_Q1518_Rejoin380.phaseBMove132Full_meas0, List.take_zero, List.drop_zero]
    unfold W4_Q1518_Rejoin380.sbm380
    rfl
  obtain ⟨tM', htM'⟩ := hStep
  refine ⟨WindowFieldJourney.joinTapes Stair44Kernel.firstR t0
      (WindowFieldJourney.joinTapes (StockWalkPrefix.first true) tF tM'), ?_⟩
  rw [cut380OpeningShape_Z, run_append (StockWalkPrefix.first true), htF, htM, htM']
  rw [WindowFieldJourney.joined Stair44Kernel.firstR, hz, N1Open380.cut380OpeningShape,
      WindowFieldJourney.joined (StockWalkPrefix.first true)]

private def cut380WalkF_pre : Program :=
  unpack380BodyG0 ++ moveF3_380_in ++ renameProgram phiSeg132' W4_Q1518_Assembly.core380To410F' ++ move132To102Full

private def cut380WalkF_Opt_pre : Program :=
  unpack380BodyG0 ++ moveF3_380_in ++ renameProgram phiSeg132' core380To410F_Opt ++ move132To102Full

attribute [local irreducible] cut380WalkF_pre cut380WalkF_Opt_pre in
private theorem cut380WalkF_pack410_Z_eq (x : Nat) (good : WideReference.Bounds x ECDSAAdd.p) (raw : State)
    (stage : Rolling1588.Integer.Stage base true x ECDSAAdd.p 45 raw.basis)
    (norm : StockWalkWindow.NewNormalized true x) (t m : List Bool) :
    ∃ m',
      run (cut380WalkF_pre ++ pack410BodyG0_Z) m (pullState phaseRelabel (N1Open380.openingPacked380 t raw)) =
      run W4_Q1518_Sem380.cut380WalkF m' (pullState phaseRelabel (N1Open380.openingPacked380 t raw)) := by
  have hCutEq : W4_Q1518_Sem380.cut380WalkF = cut380WalkF_pre ++ pack410BodyG0 := by
    unfold W4_Q1518_Sem380.cut380WalkF cut380WalkF_pre; simp only [List.append_assoc]
  rw [hCutEq]
  have hPreRen : renameProgram phaseRelabel cut380WalkF_pre =
      renameProgram phaseRelabel unpack380BodyG0 ++
        renameProgram phaseRelabel moveF3_380_in ++
        W4_Q1518_Rejoin380.coreF380R ++
        renameProgram phaseRelabel move132To102Full := by
    unfold cut380WalkF_pre W4_Q1518_Rejoin380.coreF380R
    simp only [renameProgram_app_d, List.append_assoc]
  have hPreEq : ∃ (X : State),
      run cut380WalkF_pre (m.take (measurementCount cut380WalkF_pre))
          (pullState phaseRelabel (N1Open380.openingPacked380 t raw)) = pullState phaseRelabel X ∧
      X.basis = (W4_Q1518_Rejoin380.s3Of380 (W4_Q1518_Rejoin380.sbm380 raw t)).basis := by
    obtain ⟨mPre, hmPre⟩ : ∃ z, m.take (measurementCount cut380WalkF_pre) = z := ⟨_, rfl⟩
    rw [hmPre]
    obtain ⟨X, hX⟩ : ∃ z, run (renameProgram phaseRelabel cut380WalkF_pre) mPre (N1Open380.openingPacked380 t raw) = z := ⟨_, rfl⟩
    refine ⟨X, ?_, ?_⟩
    · rw [← hX, run_rename phaseRelabel StairPhysicalV3.phaseRelabel_injective]
    · rw [← hX, N1Exit380.openingPacked380_eq_pack t raw, hPreRen]
      obtain ⟨⟨u, v, σ, h380, hsh380, hA380⟩, -, -, -⟩ := W4_Q1518_B1cN1.ex380_bundle x good raw stage norm t
      simp only [List.append_assoc]
      rw [run_append (renameProgram phaseRelabel unpack380BodyG0),
          W4_Q1518_Rejoin380.unpack380_pack380_rel u v σ h380 _ hsh380 hA380,
          run_append (renameProgram phaseRelabel moveF3_380_in),
          W4_Q1518_Rejoin380.run_meas0_380 _
            (W4_Q1518_Rejoin380.ren_meas0_380 _ W4_Q1518_Rejoin380.moveF3_in_meas0) (List.take _ _)]
      have hs1 : run (renameProgram phaseRelabel moveF3_380_in) [] (W4_Q1518_Rejoin380.sbm380 raw t) =
          W4_Q1518_Rejoin380.s1Of380 (W4_Q1518_Rejoin380.sbm380 raw t) := rfl
      rw [hs1, run_append W4_Q1518_Rejoin380.coreF380R,
          W4_Q1518_Rejoin380.run_meas0_380 _
            (W4_Q1518_Rejoin380.ren_meas0_380 _ W4_Q1518_Rejoin380.move132To102Full_meas0)]
      exact Arithmetic.run_basis_records _ _ _ _ _ (W4_Q1518_Rejoin380.core_basis380 _ _)
  obtain ⟨X, hXeq, hXbasis⟩ := hPreEq
  obtain ⟨hsh410, hA410, -, -, -⟩ := N1Stock410.s3_concrete_facts x good raw stage norm t
  have hpb : (pullState phaseRelabel X).basis =
      (pullState phaseRelabel (W4_Q1518_Rejoin380.s3Of380 (W4_Q1518_Rejoin380.sbm380 raw t))).basis := by
    funext q; exact congrFun hXbasis (phaseRelabel q)
  rw [← hpb] at hsh410
  have hA410' : ∀ q ∈ W4_ShadowCodec.reg layout410Aligned.A 7, (pullState phaseRelabel X).basis q = false := by
    intro q hq; rw [hpb, W4_Q1518_Rejoin380.pull_basis380]; exact hA410 q hq
  rw [run_append cut380WalkF_pre pack410BodyG0_Z, hXeq]
  obtain ⟨mP', hmP'⟩ := pack410BodyG0_Z_eq _ _ _ (W4_Q1518_B1cN1.skywalk410 x good)
    (pullState phaseRelabel X) (m.drop (measurementCount cut380WalkF_pre)) hsh410 hA410'
  refine ⟨WindowFieldJourney.joinTapes cut380WalkF_pre (m.take (measurementCount cut380WalkF_pre)) mP', ?_⟩
  rw [WindowFieldJourney.joined cut380WalkF_pre pack410BodyG0, hXeq, hmP']

/-! ### Step 3b: D2 + D3 + D4 (`divSteps_380_410_Z`) -/

private theorem divSteps_of_cut76_Z
    {o s : State} (F : StairConcreteAssembly.EntryFrame s)
    (ag : OddStockLockstep.AgreeOutsideR o s)
    (t0 n : List Bool) (rows : Nat → Nat)
    (rb : ∀ j ∈ WindowFieldMask.bankIds, rows j < 63145)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (en : origin (base 2400) = true) (tr : StairField2V3Seg.TraceOK F.x origin)
    (hist : ∀ j ∈ WindowFieldMask.bankIds,
      StairPacket.ArchiveStockRows.Chronology (5 * j - 5) F.x ECDSAAdd.p (rows j))
    (a76 r : State)
    (hinit425 : WindowFieldMask.Fits rows (WindowFieldJourney.initialCode true)
      (StairField2V3Seg.pullIn (run ExteriorDivReady.beginW t0 o))
      (StairField2V3Seg.pullIn (run (StairField13V3.cut StairField13V3Clean.eps 1) n o)))
    (fit76 : N1G75V3.Fits75V3 rows (W4_Q1518_SemKernel.midCode75 true) (StairField2V3Seg.pullIn a76) r)
    (cut76 : W3_ContractsB3a.OCutExt 76 origin r)
    (tag76 : regValue WindowFieldCosts.p0Sites r.basis ∈ TagPack1542.used7)
    (kept : ∀ q ∈ W4_Q1518_SemKernel.diff380,
      (StairField2V3Seg.pullIn a76).basis q = (StairField2V3Seg.pullIn (run N1D1.opening380 t0 o)).basis q ∧
        r.basis q = (StairField2V3Seg.pullIn (run (StairField13V3.cut StairField13V3Clean.eps 1) n o)).basis q)
    (kf3 : (StairField2V3Seg.pullIn a76).basis W4_Q1518_Walk380.f3Host132 =
      (StairField2V3Seg.pullIn (run N1D1.opening380 t0 o)).basis W4_Q1518_Walk380.f3Host132)
    (hf3r : r.basis W4_Q1518_Walk380.f3Host132 =
      (StairField2V3Seg.pullIn (run (StairField13V3.cut StairField13V3Clean.eps 1) n o)).basis
        W4_Q1518_Walk380.f3Host132)
    (hpre76 : WindowFieldCosts.prefixParityValue (regValue WindowFieldCosts.p0Sites r.basis) =
      TraceParity5.xorRange 5 (TraceParity5.rawS F.x)) :
    (∀ mU : List Bool, ∃ mU',
      run (StairField2V3Entry.liftF unpack380BodyG0_Z) mU a76 =
        run (StairField2V3Entry.liftF unpack380BodyG0) mU' a76) ∧
    (∀ mRow : List Bool, ∃ mRow',
      run (StairField2V3Entry.liftF cutRow380Div_Opt_P410Z) mRow a76 =
        run (StairField2V3Entry.liftF cutRow380Div_Opt) mRow' a76) ∧
    (∀ mRow mU2 : List Bool, ∃ mU2',
      run (StairField2V3Entry.liftF unpack410BodyG0_Z) mU2
        (run (StairField2V3Entry.liftF cutRow380Div_Opt) mRow a76) =
      run (StairField2V3Entry.liftF unpack410BodyG0) mU2'
        (run (StairField2V3Entry.liftF cutRow380Div_Opt) mRow a76)) := by
  obtain ⟨a, ha⟩ : ∃ z, StairField2V3Seg.pullIn a76 = z := ⟨_, rfl⟩
  rw [ha] at fit76 kept kf3
  obtain ⟨raw, t, stage, hu, _⟩ := N1Open380.placedOpeningPair380 N1D1Act.open380Rest F ag t0
  have good := StockWalkEndpoints.bounds F.x F.x_pos F.x_lt
  have norm := StockNativeCompare.normalized true F.x good
  have hA1 : StairField2V3Seg.pullIn (run N1D1.opening380 t0 o) =
      pullState phaseRelabel (N1Open380.openingPacked380 t raw) :=
    N1DivWalk380Stock.pullIn_eq_pullState_relabel _ _ hu
  have hkeptA : ∀ q ∈ W4_Q1518_SemKernel.diff380,
      a.basis q = (StairField2V3Seg.pullIn (run N1D1.opening380 t0 o)).basis q := fun q hq => (kept q hq).1
  have hwalkA : ∀ q ∈ wires W4_Q1518_Sem380.cut380WalkF, q ∉ W4_Q1518_SemKernel.diff380 →
      a.basis q = (StairField2V3Seg.pullIn (run N1D1.opening380 t0 o)).basis q := by
    intro q hq hd
    by_cases hf : q = W4_Q1518_Walk380.f3Host132
    · rw [hf]; exact kf3
    · rw [N1DivCuts2.a_walk_zero ctx fit76 cut76 hq hd hf]
      exact (N1DivCuts2.a1_walk_zero F ag t0 hq hd hf).symm
  have hAgree : ∀ q ∈ wires W4_Q1518_Sem380.cut380WalkF,
      a.basis q = (StairField2V3Seg.pullIn (run N1D1.opening380 t0 o)).basis q := by
    intro q hq
    by_cases hd : q ∈ W4_Q1518_SemKernel.diff380
    · exact hkeptA q hd
    · exact hwalkA q hq hd
  refine ⟨?_, ?_, ?_⟩
  · -- D2: `unpack380BodyG0_Z` -> `unpack380BodyG0` at `a76`
    intro mU
    apply runEq_liftF
    rw [ha]
    obtain ⟨u380, v380, σ380, hSky380, hRest380⟩ := ECDSAAdd.Entrant.N1KDPruned.openingPacked380_restState F.x good raw stage norm t
    obtain ⟨op380, hop380⟩ : ∃ z, N1Open380.openingPacked380 t raw = z := ⟨_, rfl⟩
    rw [hop380] at hRest380 hA1
    have hRef380 : ∃ m', run unpack380BodyG0_Z mU (StairField2V3Seg.pullIn (run N1D1.opening380 t0 o)) =
        run unpack380BodyG0 m' (StairField2V3Seg.pullIn (run N1D1.opening380 t0 o)) := by
      rw [hA1]
      obtain ⟨m', hm'⟩ := unpack380BodyG0_Z_eq u380 v380 σ380 hSky380 _ mU hRest380
      exact ⟨m', hm'.trans (W4_N1_Total.run_unpack380BodyG0_S_eq u380 v380 σ380 hSky380 _ m' hRest380)⟩
    have hsub380 : wires unpack380BodyG0_Z ⊆ wires unpack380BodyG0 :=
      unpack380BodyG0_Z_wires_sub.trans ECDSAAdd.Entrant.N1KDPruned.unpack380BodyG0_S_wires_sub
    exact runEq_of_local_agree_ex hsub380 (fun q hq => hAgree q (ECDSAAdd.Entrant.N1KDPruned.unpack380_wires_sub_cut380WalkF hq)) hRef380
  · -- D3: `cutRow380Div_Opt_P410Z` -> `cutRow380Div_Opt` at `a76`
    intro mRow
    apply runEq_liftF
    rw [ha]
    have hSplitZ : cutRow380Div_Opt_P410Z = (cut380WalkF_Opt_pre ++ pack410BodyG0_Z) ++ row380PacketsDiv := by
      unfold cutRow380Div_Opt_P410Z cut380WalkF_Opt_pre; simp only [List.append_assoc]
    have hSplit0 : cutRow380Div_Opt = (cut380WalkF_Opt_pre ++ pack410BodyG0) ++ row380PacketsDiv := by
      unfold cutRow380Div_Opt cut380WalkF_Opt_pre; simp only [List.append_assoc]
    have hRelPre : Shadow20.MergeCut.Rel 14 cut380WalkF_Opt_pre cut380WalkF_pre := by
      unfold cut380WalkF_Opt_pre cut380WalkF_pre
      exact N1Cuts404.Rel_cong_left (N1Cuts404.Rel_cong_last
        (N1Cuts404.rel395_renameOn_op _ N1Cuts404.rel_core380F N1Cuts404.phi_core380F'))
    rw [hSplitZ, hSplit0]
    refine N1SeamACodec.runEq_suffix row380PacketsDiv mRow a (fun mW => ?_)
    have hOptToPreZ : run (cut380WalkF_Opt_pre ++ pack410BodyG0_Z) mW a =
        run (cut380WalkF_pre ++ pack410BodyG0_Z) mW a := by
      rw [run_append cut380WalkF_Opt_pre, run_append cut380WalkF_pre, hRelPre.mc_eq, hRelPre.run_eq]
    have hPreToOpt0 : ∀ mW', run (cut380WalkF_pre ++ pack410BodyG0) mW' a =
        run (cut380WalkF_Opt_pre ++ pack410BodyG0) mW' a := fun mW' => by
      rw [run_append cut380WalkF_pre, run_append cut380WalkF_Opt_pre, hRelPre.mc_eq, hRelPre.run_eq]
    have hCutEq : cut380WalkF_pre ++ pack410BodyG0 = W4_Q1518_Sem380.cut380WalkF := by
      unfold cut380WalkF_pre W4_Q1518_Sem380.cut380WalkF; simp only [List.append_assoc]
    have hSubW : wires (cut380WalkF_pre ++ pack410BodyG0_Z) ⊆ wires W4_Q1518_Sem380.cut380WalkF := by
      rw [← hCutEq]; intro q hq; rw [wires_append, Finset.mem_union] at hq ⊢
      exact hq.elim Or.inl (fun h => Or.inr (pack410BodyG0_Z_wires_sub h))
    rw [hOptToPreZ]
    have hOnA1 : ∃ mW', run (cut380WalkF_pre ++ pack410BodyG0_Z) mW (StairField2V3Seg.pullIn (run N1D1.opening380 t0 o)) =
        run W4_Q1518_Sem380.cut380WalkF mW' (StairField2V3Seg.pullIn (run N1D1.opening380 t0 o)) := by
      rw [hA1]; exact cut380WalkF_pack410_Z_eq F.x good raw stage norm t mW
    obtain ⟨mW', hmW'⟩ := runEq_of_local_agree_ex hSubW hAgree hOnA1
    refine ⟨mW', hmW'.trans ?_⟩
    rw [← hCutEq, hPreToOpt0]
  · -- D4: `unpack410BodyG0_Z` -> `unpack410BodyG0` after `cutRow380Div_Opt`
    intro mRow mU2
    apply runEq_liftF
    have hPullRow : StairField2V3Seg.pullIn (run (StairField2V3Entry.liftF cutRow380Div_Opt) mRow a76) =
        run W4_Q1518_Assembly.row380PacketsDiv
          (mRow.drop (measurementCount W4_Q1518_Sem380.cut380WalkF))
          (run W4_Q1518_Sem380.cut380WalkF
            (mRow.take (measurementCount W4_Q1518_Sem380.cut380WalkF)) a) := by
      rw [StairField2V3RecScratch.pullIn_liftF, ha, N1Cuts404.rel_cutRow380Div.run_eq,
        W4_Q1518_Sem380.cutRow380Div_split, run_append]
    rw [hPullRow]
    obtain ⟨m1, hm1⟩ : ∃ z, mRow.take (measurementCount W4_Q1518_Sem380.cut380WalkF) = z := ⟨_, rfl⟩
    obtain ⟨m2, hm2⟩ : ∃ z, mRow.drop (measurementCount W4_Q1518_Sem380.cut380WalkF) = z := ⟨_, rfl⟩
    rw [hm1, hm2]
    have hfutA : ∀ q ∈ W4_Q1518_Roles.rowFutHosts1518 102, q ∉ wires W4_Q1518_Sem380.cut380WalkF →
        a.basis q = false := by
      intro q hq hw
      rcases N1DivCuts2.fut_cls hq with hh | hf | ⟨hb, hd, hf, hz⟩
      · exact fit76.hostsClean q hh
      · exact absurd (by rw [hf]; exact N1DivCuts2.f3_mem_walk380) hw
      · rw [fit76.outside q (fun h75 => hb (N1DivCuts.banks75_sub h75)) hd hf]
        rcases hz with rz | sc
        · exact N1Walk380.recordedZero cut76 q rz
        · exact N1Walk380.scratchZero ctx cut76.ocut q sc
    have R := N1DivS1W.divS1W_of W4_N1_Walk410Mul.walk410MulN1 F ag t0 m1 a hkeptA kf3 hwalkA hfutA
    have hU := N1DivWalk380Stock.divWalk380Stock_of W4_N1_Walk410Mul.walk410MulN1 F ag t0 m1
    obtain ⟨_, hbZ⟩ := N1DivWalk410Stock.divWalk410Stock_of_div N1Walk410Div.walk410DivN1 F ag t0 m1 []
    obtain ⟨b, hb⟩ : ∃ z, StairField2V3Seg.pullIn (run ExteriorDivReady.beginW t0 o) = z := ⟨_, rfl⟩
    rw [hb] at R hinit425 hU hbZ
    obtain ⟨U, hUdef⟩ : ∃ z, run W4_Q1518_Sem380.cut380WalkF m1
        (StairField2V3Seg.pullIn (run N1D1.opening380 t0 o)) = z := ⟨_, rfl⟩
    rw [hUdef] at hU
    have hLoc := (Arithmetic.run_local_increment W4_Q1518_Sem380.cut380WalkF a _ m1 hAgree).2
    rw [hUdef] at hLoc
    obtain ⟨a2, ha2⟩ : ∃ z, run W4_Q1518_Sem380.cut380WalkF m1 a = z := ⟨_, rfl⟩
    rw [ha2] at R hLoc
    have a2U : ∀ q ∈ W4_Q1518_SemKernel.diff380, a2.basis q = U.basis q := by
      intro q hq
      by_cases hw : q ∈ wires W4_Q1518_Sem380.cut380WalkF
      · exact hLoc q hw
      · rw [← ha2, ← hUdef, run_preserves_outside _ m1 a q hw, run_preserves_outside _ m1 _ q hw]
        exact hkeptA q hq
    obtain ⟨n76, _, out3, _, cut82m, fut3, _⟩ := N1DivCuts2.s2_outlet2 F.x rows rb origin ctx en tr hist m2
      (N1DivSpecs.virt425 b a) a2 r
      (N1DivCuts.virt_fits fit76 hinit425 (fun q hq => (kept q hq).2) hf3r) cut76 tag76 hpre76 R
    obtain ⟨R82, hR82⟩ : ∃ z, run (WindowFieldCosts.ogroup true 76 6) n76 r = z := ⟨_, rfl⟩
    have hmix : run (WindowFieldCosts.ogroup true 76 6) n76 (N1Bridge.mixRef N1Mul.S93 a2 r) =
        N1Bridge.mixRef N1Mul.S93 a2 R82 := by
      rw [← hR82]; exact N1Bridge.run_mixRef N1Mul.S93 a2 _ N1DivCuts.g76_6_avoids_S93_true n76 r
    rw [hmix] at out3 cut82m
    have cut82 : W3_ContractsB3a.OCutExt 82 origin R82 := N1MulCuts.ocutExt_unmix cut82m
    obtain ⟨a3, ha3⟩ : ∃ z, run W4_Q1518_Assembly.row380PacketsDiv m2 a2 = z := ⟨_, rfl⟩
    rw [ha3] at out3 fut3
    have a3S93 : ∀ q ∈ N1Mul.S93, a3.basis q = U.basis q := by
      intro q hS
      have hnb : q ∉ WindowFieldMask.allBanks := fun hb => N1MulCuts.allBanks_not_S93 hb hS
      rw [out3 q hnb (N1DivCuts2.S93_not_surf hS), N1Bridge.mixRef_on _ _ _ q hS]
      exact a2U q (N1DivCuts2.S93_diff hS)
    have a3X22 : ∀ q ∈ N1P2Sup.X22, a3.basis q = U.basis q := by
      intro q hX
      rw [← ha3, run_preserves_outside _ m2 a2 q (N1P2SupDiv.X22_off_row380PacketsDiv q hX)]
      exact a2U q (N1MulCuts.X22_diff380 hX)
    have a3tag : ∀ q ∈ ([1648, 1646] : List Wire), a3.basis q = U.basis q := by
      intro q hT
      rw [fut3 q (N1AfterP2.tag_fut q hT), hU.fut102 q (N1DivCuts2.tag_fut102 hT)]
    have a3walk : ∀ q ∈ wires W4_Q1518_Sem410.cut410WalkF, a3.basis q = U.basis q := by
      intro q hq
      by_cases hS : q ∈ N1Mul.S93
      · exact a3S93 q hS
      by_cases hX : q ∈ N1P2Sup.X22
      · exact a3X22 q hX
      by_cases hT : q ∈ ([1648, 1646] : List Wire)
      · exact a3tag q hT
      rcases N1DivClass.divClass_spec (N1DivClass.w410_support hq) with h | h | h | ⟨hnb, hz, hnu⟩
      · exact absurd h hS
      · exact absurd h hX
      · exact absurd h hT
      · rw [out3 q hnb hnu, N1Bridge.mixRef_off _ _ _ q hS, hU.outside q hS (N1DivCuts2.not_b83 hnb) hnu,
          hbZ q hq hS hX hT]
        rcases hz with rz | sc
        · exact N1Walk380.recordedZero cut82 q rz
        · exact N1Walk380.scratchZero ctx cut82.ocut q sc
    have hU_eq : U = pullState phaseRelabel (N1Mul.uAfter380Walk t m1 raw) := by
      rw [← hUdef, hA1, N1DivWalk380Stock.cut380WalkF_sem380_eq,
        ← run_rename _ StairPhysicalV3.phaseRelabel_injective,
        N1DivWalk380Stock.uAfter380Walk_of_open380]
    obtain ⟨hRest410, -⟩ := N1Stock410.uAfter380Walk_pack410_spec F.x good raw stage norm t m1
    obtain ⟨u410, hu410⟩ : ∃ z, N1Mul.uAfter380Walk t m1 raw = z := ⟨_, rfl⟩
    rw [hu410] at hRest410 hU_eq
    have hRef410 : ∃ m', run unpack410BodyG0_Z mU2 U = run unpack410BodyG0 m' U := by
      rw [hU_eq]
      obtain ⟨m', hm'⟩ := unpack410BodyG0_Z_eq _ _ _ (W4_Q1518_B1cN1.skywalk410 F.x good) (pullState phaseRelabel u410) mU2 hRest410
      exact ⟨m', hm'.trans (W4_N1_Total.run_unpack410BodyG0_S_eq _ _ _ (W4_Q1518_B1cN1.skywalk410 F.x good) (pullState phaseRelabel u410) m' hRest410)⟩
    have hsub410 : wires unpack410BodyG0_Z ⊆ wires unpack410BodyG0 :=
      unpack410BodyG0_Z_wires_sub.trans ECDSAAdd.Entrant.N1KDPruned.unpack410BodyG0_S_wires_sub
    rw [ha2, ha3]
    exact runEq_of_local_agree_ex hsub410 (fun q hq => a3walk q (ECDSAAdd.Entrant.N1KDPruned.unpack410_wires_sub_cut410WalkF hq)) hRef410

private theorem divSteps_380_410_Z
    {o s : State} (F : StairConcreteAssembly.EntryFrame s)
    (ag : OddStockLockstep.AgreeOutsideR o s)
    (hR : regValue OddStockLockstep.fieldR o.basis = P1Life.oddWord (F.Y / 2))
    (t0 t1 t2 t3 : List Bool) :
    let a76 := run (StairField2V3Entry.liftF (group75SignExt24 true)) t3
      (run (StairSchedule.fieldRename FourScratchWindow.clearProgram) t2
        (run (StairSchedule.fieldRename (firstPacketQ1518 true)) t1
          (run N1D1.opening380 t0 o)))
    (∀ mU : List Bool, ∃ mU', run (StairField2V3Entry.liftF unpack380BodyG0_Z) mU a76 =
      run (StairField2V3Entry.liftF unpack380BodyG0) mU' a76) ∧
    (∀ mRow : List Bool, ∃ mRow', run (StairField2V3Entry.liftF cutRow380Div_Opt_P410Z) mRow a76 =
      run (StairField2V3Entry.liftF cutRow380Div_Opt) mRow' a76) ∧
    (∀ mRow mU2 : List Bool, ∃ mU2',
      run (StairField2V3Entry.liftF unpack410BodyG0_Z) mU2 (run (StairField2V3Entry.liftF cutRow380Div_Opt) mRow a76) =
      run (StairField2V3Entry.liftF unpack410BodyG0) mU2' (run (StairField2V3Entry.liftF cutRow380Div_Opt) mRow a76)) := by
  let rows := StairPacket.ExteriorPorts.fieldRows (StairPacket.StockRowVector.rows F.x ECDSAAdd.p)
  have hOpenSpec : N1D1.Opening380SpecV3D1 :=
    N1Open380.opening380V3_D1
      (N1Open380.opening380V3_of N1D1Act.open380Rest N1Exit380.exit380N1
        (N1Out380.outside380_of (N1Rejoin410.rejoin410Basis_of W4_N1_Walk410Mul.walk410MulN1)
          N1D1Act.open380ZeroC))
  obtain ⟨n, rb, hist, hinit425⟩ := W3_ContractsB3.divisionRecordedOpening F ag t0
  obtain ⟨ph, sign1, hosts, roles, ext⟩ := hOpenSpec F ag t0
  have fit1 := N1D1.initialFits75V3_from425 rows _ _ _ _ hinit425 ph ext hosts roles
  obtain ⟨n3, nG, origin, ctx, en, tr, rel3, cut1, tag, ready, fit76, cut76, kept, kf3, hf3r⟩ :=
    N1D1V4.divisionThroughGroup75PV4 F (run N1D1.opening380 t0 o) rows rb hist n t1 t2 t3 ag hR fit1 sign1
  have coord : StairField2V3Seg.pullIn (run (StairField2V3Entry.liftF (WindowFieldCosts.ogroup true 1 75)) nG
      (run (StairSchedule.fieldRename FourScratchWindow.clearProgram) t2
        (run (StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf true)) t1
          (run (StairField13V3.cut StairField13V3Clean.eps 1) n o)))) =
      run (WindowFieldCosts.ogroup true 1 75) nG (StairField2V3Seg.pullIn
        (run (StairSchedule.fieldRename FourScratchWindow.clearProgram) t2
          (run (StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf true)) t1
            (run (StairField13V3.cut StairField13V3Clean.eps 1) n o)))) :=
    StairField2V3RecScratch.pullIn_liftF _ _ _
  have cut76' := cut76.ocut
  rw [coord] at cut76'
  obtain ⟨tag76, _⟩ := N1D1.divisionRow76Ready F.x origin ctx tr _ nG cut1 ready tag cut76'
  rw [← coord] at tag76
  have hpre76 := N1D1V4.pre76_of_rel3 F _ n3 nG rel3
  exact divSteps_of_cut76_Z F ag t0 n rows rb origin ctx en tr hist _ _ hinit425 fit76 cut76 tag76 kept kf3 hf3r hpre76

theorem divRawPC_PD_Z_to_PC_Z
    {o s : State} (F : StairConcreteAssembly.EntryFrame s)
    (ag : OddStockLockstep.AgreeOutsideR o s)
    (hR : regValue OddStockLockstep.fieldR o.basis = P1Life.oddWord (F.Y / 2))
    (m : List Bool) :
    ∃ m', run divRawPC_PD_Z m o = run divRawPC_Z m' o := by
  let tailInner : Program :=
    renameProgram phiSeg102' core410To425F_PC ++ move102To87Full ++ pack425BodyG0_Z ++ row410PacketsDiv_PC ++
      archiveSeg450Ext24Div_Z_Opt ++ archivePacketsExt24F ++
      cutRowHighDiv_PC 62 47 450 465 90 3 ++ cutRowHighDiv_PC 47 32 465 480 93 3 ++
      cutRowHighDiv_PC 32 22 480 490 96 2 ++ cutRowHighDiv_PC 22 12 490 500 98 2 ++
      forwardLastExt24_PC
  let tailOuter : Program :=
    setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
      StairSchedule.fieldRename entryLowSuffix_Stack ++
      StairSchedule.hostedX ++ WindowFieldParity.setup ++
      renameProgram phaseHost Stair44Outer.reverseEnd ++ N1KDPruned.divTail
  let mid75 : Program :=
    StairSchedule.fieldRename (firstPacketQ1518 true) ++
      StairSchedule.fieldRename FourScratchWindow.clearProgram ++
      StairField2V3Entry.liftF (group75SignExt24 true)
  let rest380 : Program :=
    StairField2V3Entry.liftF (moveF3_380_in ++ renameProgram phiSeg132' core380To410F_Opt ++
      move132To102Full ++ pack410BodyG0_Z ++ row380PacketsDiv)
  have hbor : ∀ P : Program, StairSchedule.fieldRename (renameProgram Prefix1590.borrow P) = StairField2V3Entry.liftF P :=
    fun _ => rfl
  have hL : divRawPC_PD_Z =
      renameProgram phaseHost (Stair44Kernel.firstR ++ walkTrue380F_Opt ++ firstPack380Tail_Z) ++
        (mid75 ++ StairField2V3Entry.liftF unpack380BodyG0_Z ++ rest380 ++
          StairField2V3Entry.liftF unpack410BodyG0_Z ++ (StairField2V3Entry.liftF tailInner ++ tailOuter)) := by
    unfold divRawPC_PD_Z entryFieldHosted_Z_PC_PD entryTailPrefix_Z_PC_PD cutRow380Div_Z_PD cutRow410Div_Z_PC_PD
    dsimp only [mid75, rest380, tailInner, tailOuter]
    simp only [fieldRename_app_d, hbor, StairField13V3Clean.liftF_append, List.append_assoc]
  have hR' : divRawPC_Z =
      renameProgram phaseHost (Stair44Kernel.firstR ++ walkTrue380F_Opt ++ firstPack380Tail) ++
        (mid75 ++ StairField2V3Entry.liftF cutRow380Div_Opt ++
          StairField2V3Entry.liftF unpack410BodyG0 ++ (StairField2V3Entry.liftF tailInner ++ tailOuter)) := by
    unfold divRawPC_Z N1KDPruned.divHeadOf entryFieldHosted_Z_PC entryTailPrefix_Z_PC cutRow410Div_Z_PCOnly
    dsimp only [mid75, tailInner, tailOuter]
    simp only [fieldRename_app_d, hbor, StairField13V3Clean.liftF_append, List.append_assoc]
  rw [hL, hR']
  -- Step 3.1 (D1): `firstPack380Tail_Z` -> `firstPack380Tail`
  obtain ⟨m1, hm1⟩ : ∃ m1,
      run (renameProgram phaseHost (Stair44Kernel.firstR ++ walkTrue380F_Opt ++ firstPack380Tail_Z) ++
        (mid75 ++ StairField2V3Entry.liftF unpack380BodyG0_Z ++ rest380 ++
          StairField2V3Entry.liftF unpack410BodyG0_Z ++ (StairField2V3Entry.liftF tailInner ++ tailOuter))) m o =
      run (renameProgram phaseHost (Stair44Kernel.firstR ++ walkTrue380F_Opt ++ firstPack380Tail) ++
        (mid75 ++ StairField2V3Entry.liftF unpack380BodyG0_Z ++ rest380 ++
          StairField2V3Entry.liftF unpack410BodyG0_Z ++ (StairField2V3Entry.liftF tailInner ++ tailOuter))) m1 o :=
    N1SeamACodec.runEq_suffix _ m o (fun t => opening380_Z_to_opt F ag t)
  rw [hm1]
  -- Step 3.2 (D2): `unpack380BodyG0_Z` -> `unpack380BodyG0`
  let pre75 : Program := renameProgram phaseHost (Stair44Kernel.firstR ++ walkTrue380F_Opt ++ firstPack380Tail) ++ mid75
  have hPre75_a76 : ∀ mP, ∃ t0 t1 t2 t3,
      run pre75 mP o =
        run (StairField2V3Entry.liftF (group75SignExt24 true)) t3
          (run (StairSchedule.fieldRename FourScratchWindow.clearProgram) t2
            (run (StairSchedule.fieldRename (firstPacketQ1518 true)) t1
              (run N1D1.opening380 t0 o))) := fun mP => by
    dsimp only [pre75, mid75]
    rw [run_append (renameProgram phaseHost (Stair44Kernel.firstR ++ walkTrue380F_Opt ++ firstPack380Tail)),
        ECDSAAdd.Entrant.N1KDPruned.opening380_Opt_eq_run,
        run_append (StairSchedule.fieldRename (firstPacketQ1518 true) ++ StairSchedule.fieldRename FourScratchWindow.clearProgram),
        run_append (StairSchedule.fieldRename (firstPacketQ1518 true))]
    exact ⟨_, _, _, _, rfl⟩
  have hS2 : ∃ m2,
      run (pre75 ++ StairField2V3Entry.liftF unpack380BodyG0_Z ++
        (rest380 ++ StairField2V3Entry.liftF unpack410BodyG0_Z ++ (StairField2V3Entry.liftF tailInner ++ tailOuter))) m1 o =
      run (pre75 ++ StairField2V3Entry.liftF unpack380BodyG0 ++
        (rest380 ++ StairField2V3Entry.liftF unpack410BodyG0_Z ++ (StairField2V3Entry.liftF tailInner ++ tailOuter))) m2 o := by
    refine runEq_mid_any pre75 _ _ _ m1 o (fun mP mU => ?_)
    obtain ⟨t0, t1, t2, t3, heq⟩ := hPre75_a76 mP
    rw [heq]; exact (divSteps_380_410_Z F ag hR t0 t1 t2 t3).1 mU
  -- Step 3.3 (D3): `cutRow380Div_Opt_P410Z` -> `cutRow380Div_Opt`
  have hMerge : StairField2V3Entry.liftF unpack380BodyG0 ++ rest380 =
      StairField2V3Entry.liftF cutRow380Div_Opt_P410Z := by
    unfold cutRow380Div_Opt_P410Z; dsimp only [rest380]
    simp only [StairField13V3Clean.liftF_append, List.append_assoc]
  have hS3 : ∀ m2, ∃ m3,
      run (pre75 ++ StairField2V3Entry.liftF cutRow380Div_Opt_P410Z ++
        (StairField2V3Entry.liftF unpack410BodyG0_Z ++ (StairField2V3Entry.liftF tailInner ++ tailOuter))) m2 o =
      run (pre75 ++ StairField2V3Entry.liftF cutRow380Div_Opt ++
        (StairField2V3Entry.liftF unpack410BodyG0_Z ++ (StairField2V3Entry.liftF tailInner ++ tailOuter))) m3 o := fun m2 => by
    refine runEq_mid_any pre75 _ _ _ m2 o (fun mP mRow => ?_)
    obtain ⟨t0, t1, t2, t3, heq⟩ := hPre75_a76 mP
    rw [heq]; exact (divSteps_380_410_Z F ag hR t0 t1 t2 t3).2.1 mRow
  -- Step 3.4 (D4): `unpack410BodyG0_Z` -> `unpack410BodyG0`
  have hS4 : ∀ m3, ∃ m4,
      run ((pre75 ++ StairField2V3Entry.liftF cutRow380Div_Opt) ++ StairField2V3Entry.liftF unpack410BodyG0_Z ++
        (StairField2V3Entry.liftF tailInner ++ tailOuter)) m3 o =
      run ((pre75 ++ StairField2V3Entry.liftF cutRow380Div_Opt) ++ StairField2V3Entry.liftF unpack410BodyG0 ++
        (StairField2V3Entry.liftF tailInner ++ tailOuter)) m4 o := fun m3 => by
    refine runEq_mid_any (pre75 ++ StairField2V3Entry.liftF cutRow380Div_Opt) _ _ _ m3 o (fun mPR mU2 => ?_)
    rw [run_append pre75]
    obtain ⟨t0, t1, t2, t3, heq⟩ := hPre75_a76 (mPR.take (measurementCount pre75))
    rw [heq]; exact (divSteps_380_410_Z F ag hR t0 t1 t2 t3).2.2 _ mU2
  have hA1 : renameProgram phaseHost (Stair44Kernel.firstR ++ walkTrue380F_Opt ++ firstPack380Tail) ++
        (mid75 ++ StairField2V3Entry.liftF unpack380BodyG0_Z ++ rest380 ++
          StairField2V3Entry.liftF unpack410BodyG0_Z ++ (StairField2V3Entry.liftF tailInner ++ tailOuter)) =
      pre75 ++ StairField2V3Entry.liftF unpack380BodyG0_Z ++
        (rest380 ++ StairField2V3Entry.liftF unpack410BodyG0_Z ++ (StairField2V3Entry.liftF tailInner ++ tailOuter)) := by
    dsimp only [pre75]; simp only [List.append_assoc]
  have hA2 : pre75 ++ StairField2V3Entry.liftF unpack380BodyG0 ++
        (rest380 ++ StairField2V3Entry.liftF unpack410BodyG0_Z ++ (StairField2V3Entry.liftF tailInner ++ tailOuter)) =
      pre75 ++ StairField2V3Entry.liftF cutRow380Div_Opt_P410Z ++
        (StairField2V3Entry.liftF unpack410BodyG0_Z ++ (StairField2V3Entry.liftF tailInner ++ tailOuter)) := by
    rw [← hMerge]; simp only [List.append_assoc]
  have hA3 : pre75 ++ StairField2V3Entry.liftF cutRow380Div_Opt ++
        (StairField2V3Entry.liftF unpack410BodyG0_Z ++ (StairField2V3Entry.liftF tailInner ++ tailOuter)) =
      (pre75 ++ StairField2V3Entry.liftF cutRow380Div_Opt) ++ StairField2V3Entry.liftF unpack410BodyG0_Z ++
        (StairField2V3Entry.liftF tailInner ++ tailOuter) := by
    simp only [List.append_assoc]
  have hA4 : (pre75 ++ StairField2V3Entry.liftF cutRow380Div_Opt) ++ StairField2V3Entry.liftF unpack410BodyG0 ++
        (StairField2V3Entry.liftF tailInner ++ tailOuter) =
      renameProgram phaseHost (Stair44Kernel.firstR ++ walkTrue380F_Opt ++ firstPack380Tail) ++
        (mid75 ++ StairField2V3Entry.liftF cutRow380Div_Opt ++
          StairField2V3Entry.liftF unpack410BodyG0 ++ (StairField2V3Entry.liftF tailInner ++ tailOuter)) := by
    dsimp only [pre75]; simp only [List.append_assoc]
  obtain ⟨m2, hm2⟩ := hS2
  obtain ⟨m3, hm3⟩ := hS3 m2
  obtain ⟨m4, hm4⟩ := hS4 m3
  refine ⟨m4, ?_⟩
  rw [hA1, hm2, hA2, hm3, hA3, hm4, hA4]

/-! ### Step 4: D5a (`pack425BodyG0_Z_zero_1657` + `row82_PC_step_Z`), D5b (`dx_seg_on_divPre_Z`), D6 (`unpack425BodyG0_Z`), D7 (`pack450BodyG0_Z`) -/

private def M1_82_Z : Program :=
  renameProgram phiSeg102' (Shadow7.exitLoadP 425 true) ++ move102To87Full ++ pack425BodyG0_Z

private theorem M1_82_Z_wires_sub : wires M1_82_Z ⊆ wires N1KDPackCut.M1_82 := by
  unfold M1_82_Z N1KDPackCut.M1_82
  intro q hq; simp only [wires_append, Finset.mem_union] at hq ⊢
  rcases hq with (h1 | h2) | h3
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr h2)
  · exact Or.inr (pack425BodyG0_Z_wires_sub h3)

private theorem M1_82_Z_avoids_no5 (q : Wire) (hq : q ∈ ECDSAAdd.Entrant.N1KDPackCut.W82) (hne : q ≠ 1657) :
    q ∉ wires M1_82_Z :=
  fun hm => ECDSAAdd.Entrant.N1KDPackCut.M1_82_avoids_no5 q hq hne (M1_82_Z_wires_sub hm)

private theorem wires_movePairs_sub_z : ∀ (ps : List (Wire × Wire)) (q : Wire),
    q ∈ wires (ps.flatMap (fun p => moveWire p.1 p.2)) → q ∈ ps.flatMap (fun p => [p.1, p.2])
  | [], _, h => by simp [wires] at h
  | p :: rest, q, h => by
      simp only [List.flatMap_cons, wires_append, Finset.mem_union, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h1 | h2
      · unfold moveWire at h1
        simp only [wires, List.foldr_cons, List.foldr_nil, Instr.wires, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at h1
        exact Or.inl (by tauto)
      · exact Or.inr (wires_movePairs_sub_z rest q h2)

attribute [local irreducible]
  shadowPack0bPreG0 packDecHi toggleUncond StairCodec.lowDecoder StairCodec.highDecoder
  StairCodec.packStep StairCodec.PackA.eraseDecoderA W4_ShadowCodecBridge.constGeUncond relPairs87 in
private theorem pack425BodyG0_Z_zero_1657 (m : List Bool) (s : State) :
    (run pack425BodyG0_Z m s).basis 1657 = false := by
  let ld := StairCodec.lowDecoder codecLayout425 87
  let hd := StairCodec.highDecoder codecLayout425 87
  let step4 := StairCodec.packStep codecLayout425 87 4
  let midPartZ : Program :=
    step4.drop 11 ++
    ([3, 2, 1, 0].flatMap (StairCodec.packStep codecLayout425 87)) ++
    [Instr.measureX codecLayout425.z []
      [Correction.CZ (StairCodec.outAt hd 0 codecLayout425.z)
                     (StairCodec.outAt ld 0 codecLayout425.z)]] ++
    StairCodec.PackA.eraseDecoderA hd ++
    StairCodec.PackA.eraseDecoderA ld
  let relPre : Program := (relPairs87.take 81).flatMap (fun p => moveWire p.1 p.2)
  let relPost : Program := (relPairs87.drop 82).flatMap (fun p => moveWire p.1 p.2)
  have hDropSplit : (List.range 85).reverse.drop 33 =
      (((List.range 47).map (· + 5)).reverse ++ [4]) ++ [3, 2, 1, 0] := by decide
  have hsplit : pack425BodyG0_Z =
      (shadowPack0bPreG0 layout425Q1518 87 51 flagF425 flagU425 flagN425 ++
        packDecHi codecLayout425 87 53 ++
        toggleUncond codecLayout425.z flagU425 ++
        (((List.range 47).map (· + 5)).reverse.flatMap (StairCodec.packStep codecLayout425 87)) ++
        step4.take 10) ++
      [Instr.measureX 522 [] [Correction.CZ 1071 1053]] ++
      (midPartZ ++ relPre) ++
      [Instr.CX 1657 522, Instr.CX 522 1657] ++ relPost := by
    unfold pack425BodyG0_Z packDecFused packDecLo
    rw [show 87 - 2 = 85 by decide, show 87 - 1 - 53 = 33 by decide, hDropSplit,
        List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
        ECDSAAdd.Entrant.N1KDPackCut.pack425_step4_and_reloc_b.2.1, N1SeamACodec.relocate87Eff_eq_pairs.1]
    conv_lhs =>
      arg 2
      rw [ECDSAAdd.Entrant.N1KDPackCut.pack425_step4_and_reloc_b.2.2.1, List.flatMap_append, List.flatMap_append,
        List.flatMap_singleton]
    simp only [midPartZ, relPre, relPost, ld, hd, step4, moveWire, List.append_assoc]
  have hMb : (522 : Wire) ∉ wires (midPartZ ++ relPre) := by
    rw [wires_append, Finset.mem_union]
    rintro (h1 | h2)
    · have h1' : 522 ∈ wires (midPartZ ++ W4_ShadowCodecBridge.constGeUncond layout425Q1518 87 51 flagU425) := by
        rw [wires_append]; exact Finset.mem_union_left _ h1
      have hc := StairWireCheck.allSites_sound _ _ ECDSAAdd.Entrant.N1KDPackCut.pack425_step4_and_reloc_b.2.2.2.1 522 h1'
      simp at hc
    · have hm := wires_movePairs_sub_z (relPairs87.take 81) 522 h2
      rw [List.mem_flatMap] at hm
      obtain ⟨p, hp, hmem⟩ := hm
      have ha := List.all_eq_true.mp ECDSAAdd.Entrant.N1KDPackCut.pack425_step4_and_reloc_b.2.2.2.2.1 p hp
      simp only [Bool.and_eq_true, bne_iff_ne] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h
      · exact ha.1 h.symm
      · exact ha.2 h.symm
  have hTa : (1657 : Wire) ∉ wires relPost := by
    intro h2
    have hm := wires_movePairs_sub_z (relPairs87.drop 82) 1657 h2
    rw [List.mem_flatMap] at hm
    obtain ⟨p, hp, hmem⟩ := hm
    have ha := List.all_eq_true.mp ECDSAAdd.Entrant.N1KDPackCut.pack425_step4_and_reloc_b.2.2.2.2.2 p hp
    simp only [Bool.and_eq_true, bne_iff_ne] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h
    · exact ha.1 h.symm
    · exact ha.2 h.symm
  rw [hsplit]
  exact ECDSAAdd.Entrant.N1KDPackCut.run_measureX_move_zero _ (midPartZ ++ relPre) relPost []
    [Correction.CZ 1071 1053] 1657 522 (by decide) hMb hTa m s

attribute [local irreducible] M1_82_Z in
private theorem M1_82_Z_zero_1657 (m1 : List Bool) (s : State) :
    (run M1_82_Z m1 s).basis 1657 = false := by
  have heq : M1_82_Z = (renameProgram phiSeg102' (Shadow7.exitLoadP 425 true) ++ move102To87Full) ++ pack425BodyG0_Z := by
    unfold M1_82_Z; rfl
  rw [heq, run_append]
  exact pack425BodyG0_Z_zero_1657 _ _

private theorem cutRow410Div_Z_PCOnly_split82 :
    cutRow410Div_Z_PCOnly =
      (ECDSAAdd.Entrant.N1KDPackCut.pre82 ++ renameProgram (MeasuredCodec5.label ECDSAAdd.Entrant.N1KDPackCut.f82) PackCutTrip.E138) ++
      M1_82_Z ++ N1KDPackCut.xorInto WindowFieldCosts.signHost (signPayUpToOpen 84 82) ++
      WindowFieldCosts.placedPrefix true ++ ECDSAAdd.Entrant.N1KDPackCut.B82 := by
  have hE138 : renameProgram phiSeg102' packW425_415_PC =
      renameProgram (MeasuredCodec5.label ECDSAAdd.Entrant.N1KDPackCut.f82) PackCutTrip.E138 :=
    ECDSAAdd.Entrant.N1KDPackCut.rename_phi102_sig425_h410 PackCutTrip.E138 PackCutTrip.supp.1
  unfold cutRow410Div_Z_PCOnly core410To425F_PC row410PacketsDiv_PC signErasePay
    ECDSAAdd.Entrant.N1KDPackCut.pre82 M1_82_Z ECDSAAdd.Entrant.N1KDPackCut.B82
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, Six505.rename_append, hE138,
    ← ECDSAAdd.Entrant.N1KDPackCut.xorInto_signHost, List.append_assoc]

private theorem cutRow410Div_Z_Opt_split82 :
    cutRow410Div_Z_Opt =
      (ECDSAAdd.Entrant.N1KDPackCut.pre82 ++ renameProgram (MeasuredCodec5.label ECDSAAdd.Entrant.N1KDPackCut.f82) PackCutTrip.E138) ++
      renameProgram (MeasuredCodec5.label ECDSAAdd.Entrant.N1KDPackCut.f82) Rolling1588.ep ++
      M1_82_Z ++ N1KDPackCut.xorInto WindowFieldCosts.signHost (signPayUpTo 84) ++
      WindowFieldCosts.placedPrefix true ++
      renameProgram (MeasuredCodec5.label ECDSAAdd.Entrant.N1KDPackCut.f82) Rolling1588.dp ++
      ECDSAAdd.Entrant.N1KDPackCut.B82 := by
  have hE138 : renameProgram phiSeg102' packW425_415_PC =
      renameProgram (MeasuredCodec5.label ECDSAAdd.Entrant.N1KDPackCut.f82) PackCutTrip.E138 :=
    ECDSAAdd.Entrant.N1KDPackCut.rename_phi102_sig425_h410 PackCutTrip.E138 PackCutTrip.supp.1
  have hep : renameProgram phiSeg102'
        (renameProgram (OB5.sig 425)
          (renameProgram (MeasuredCodec5.label (History5.historyMap base 410)) Rolling1588.ep)) =
      renameProgram (MeasuredCodec5.label ECDSAAdd.Entrant.N1KDPackCut.f82) Rolling1588.ep :=
    ECDSAAdd.Entrant.N1KDPackCut.rename_phi102_sig425_h410 Rolling1588.ep PackCutTrip.supp.2.1
  have hdx : dxVA_Z = ECDSAAdd.Entrant.N1KDPackCut.pre82 ++
      renameProgram phiSeg102' (Shadow20.MixedWindow.packW true 425 415) ++ M1_82_Z := by
    unfold dxVA_Z core410To425F_Opt ECDSAAdd.Entrant.N1KDPackCut.pre82 M1_82_Z
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, Six505.rename_append, List.append_assoc]
  have h1 : cutRow410Div_Z_Opt = dxVA_Z ++ row410PacketsDiv := rfl
  rw [h1, hdx, ECDSAAdd.Entrant.N1KDPackCut.packW425_415_reinsert, Six505.rename_append, hE138, hep]
  unfold row410PacketsDiv signErasePay ECDSAAdd.Entrant.N1KDPackCut.B82
  rw [ECDSAAdd.Entrant.N1KDPackCut.rowGroup82_split, ← ECDSAAdd.Entrant.N1KDPackCut.xorInto_signHost]
  simp only [List.append_assoc]

attribute [local irreducible] M1_82_Z ECDSAAdd.Entrant.N1KDPackCut.pre82 ECDSAAdd.Entrant.N1KDPackCut.B82
  cutRow410Div_Z_PCOnly cutRow410Div_Z_Opt WindowFieldCosts.placedPrefix
  PackCutTrip.E138 Rolling1588.ep Rolling1588.dp signPayUpTo signPayUpToOpen
  N1SeamADiv.divPre in
theorem row82_PC_step_Z {o s : State} (F : StairConcreteAssembly.EntryFrame s)
    (ag : OddStockLockstep.AgreeOutsideR o s)
    (hR : regValue OddStockLockstep.fieldR o.basis = P1Life.oddWord (F.Y / 2))
    (m0 t : List Bool) :
    ∃ t', run cutRow410Div_Z_PCOnly t (StairField2V3Seg.pullIn (run N1SeamADiv.divPre m0 o)) =
          run cutRow410Div_Z_Opt t' (StairField2V3Seg.pullIn (run N1SeamADiv.divPre m0 o)) := by
  obtain ⟨a, ha⟩ : ∃ z, z = StairField2V3Seg.pullIn (run N1SeamADiv.divPre m0 o) := ⟨_, rfl⟩
  rw [← ha]
  let E138p := renameProgram (MeasuredCodec5.label ECDSAAdd.Entrant.N1KDPackCut.f82) PackCutTrip.E138
  let E82 := renameProgram (MeasuredCodec5.label ECDSAAdd.Entrant.N1KDPackCut.f82) Rolling1588.ep
  let D82 := renameProgram (MeasuredCodec5.label ECDSAAdd.Entrant.N1KDPackCut.f82) Rolling1588.dp
  have hE : wires E82 ⊆ ECDSAAdd.Entrant.N1KDPackCut.W82 := by
    intro q hq; rw [renameProgram_support, Finset.mem_image] at hq
    obtain ⟨v, hv, rfl⟩ := hq; exact Finset.mem_image.mpr ⟨v, PackCutTrip.supp.2.1 hv, rfl⟩
  have hD : wires D82 ⊆ ECDSAAdd.Entrant.N1KDPackCut.W82 := by
    intro q hq; rw [renameProgram_support, Finset.mem_image] at hq
    obtain ⟨v, hv, rfl⟩ := hq; exact Finset.mem_image.mpr ⟨v, PackCutTrip.supp.2.2 hv, rfl⟩
  have htgtW : WindowFieldCosts.signHost ∉ ECDSAAdd.Entrant.N1KDPackCut.W82 := fun hm => by
    have hc := ECDSAAdd.Entrant.N1KDPackCut.f82Lit_facts.2.2.2.2.2.2.2.2.2.2
    rw [ECDSAAdd.Entrant.N1KDPackCut.mW82_testBit_of_mem hm] at hc; exact Bool.noConfusion hc
  have hleg_a : ∀ tP : List Bool, MeasuredCodec5.legalAt ECDSAAdd.Entrant.N1KDPackCut.f82
      (run ECDSAAdd.Entrant.N1KDPackCut.pre82 tP a).basis := fun tP => by
    rw [ha]; exact ECDSAAdd.Entrant.N1KDPackCut.row82_pre_legal F ag hR m0 tP
  have hfacts : ∀ (tA me : List Bool),
      let xS := run (ECDSAAdd.Entrant.N1KDPackCut.pre82 ++ E138p) tA a
      let yS := run E82 me xS
      TraceParity5.parity (ECDSAAdd.Entrant.N1KDPackCut.closedIdx.map (fun i => yS.basis (ECDSAAdd.Entrant.N1KDPackCut.f82 i))) =
        TraceParity5.parity (ECDSAAdd.Entrant.N1KDPackCut.openIdx.map (fun i => xS.basis (ECDSAAdd.Entrant.N1KDPackCut.f82 i))) ∧
      xS.basis 1657 = false ∧ yS.basis 1657 = false := by
    intro tA me
    have hleg := hleg_a (tA.take (measurementCount ECDSAAdd.Entrant.N1KDPackCut.pre82))
    dsimp only; rw [run_append ECDSAAdd.Entrant.N1KDPackCut.pre82 E138p tA a]
    have hf := ECDSAAdd.Entrant.N1KDPackCut.placed_E138_and_ep_facts ECDSAAdd.Entrant.N1KDPackCut.f82
      ECDSAAdd.Entrant.N1KDPackCut.f82_inj _ hleg (tA.drop (measurementCount ECDSAAdd.Entrant.N1KDPackCut.pre82)) me
    rw [ECDSAAdd.Entrant.N1KDPackCut.f82_basic.2.2.2.2] at hf; exact hf
  have htrip : ∀ (tA me md : List Bool),
      run D82 md (run E82 me (run (ECDSAAdd.Entrant.N1KDPackCut.pre82 ++ E138p) tA a)) =
      run (ECDSAAdd.Entrant.N1KDPackCut.pre82 ++ E138p) tA a := by
    intro tA me md
    have hleg := hleg_a (tA.take (measurementCount ECDSAAdd.Entrant.N1KDPackCut.pre82))
    rw [run_append ECDSAAdd.Entrant.N1KDPackCut.pre82 E138p tA a]
    exact PackCutTrip.placed_trip ECDSAAdd.Entrant.N1KDPackCut.f82 ECDSAAdd.Entrant.N1KDPackCut.f82_inj _ hleg _ me md
  have hpar : ∀ (tA me m1 : List Bool),
      TraceParity5.parity ((signPayUpTo 84).map (run M1_82_Z m1 (run E82 me (run (ECDSAAdd.Entrant.N1KDPackCut.pre82 ++ E138p) tA a))).basis) =
      TraceParity5.parity ((signPayUpToOpen 84 82).map (run M1_82_Z m1 (run (ECDSAAdd.Entrant.N1KDPackCut.pre82 ++ E138p) tA a)).basis) := by
    intro tA me m1
    obtain ⟨xS, hxS⟩ : ∃ z, z = run (ECDSAAdd.Entrant.N1KDPackCut.pre82 ++ E138p) tA a := ⟨_, rfl⟩
    obtain ⟨yS, hyS⟩ : ∃ z, z = run E82 me xS := ⟨_, rfl⟩
    have hfx : TraceParity5.parity (ECDSAAdd.Entrant.N1KDPackCut.closedIdx.map (fun i => yS.basis (ECDSAAdd.Entrant.N1KDPackCut.f82 i))) =
        TraceParity5.parity (ECDSAAdd.Entrant.N1KDPackCut.openIdx.map (fun i => xS.basis (ECDSAAdd.Entrant.N1KDPackCut.f82 i))) ∧
        xS.basis 1657 = false ∧ yS.basis 1657 = false := by
      rw [hyS, hxS]; exact hfacts tA me
    rw [← hxS, ← hyS]
    have hxy_M1 : ∀ q ∈ wires M1_82_Z, yS.basis q = xS.basis q := by
      intro q hq
      by_cases hW : q ∈ ECDSAAdd.Entrant.N1KDPackCut.W82
      · by_cases h5 : q = 1657
        · subst h5; exact hfx.2.2.trans hfx.2.1.symm
        · exact absurd hq (M1_82_Z_avoids_no5 q hW h5)
      · rw [hyS]; exact run_preserves_outside E82 me xS q (fun h => hW (hE h))
    have hloc := (Arithmetic.run_local_increment M1_82_Z yS xS m1 hxy_M1).2
    have hxy_out : ∀ q, q ∉ ECDSAAdd.Entrant.N1KDPackCut.W82 → (run M1_82_Z m1 yS).basis q = (run M1_82_Z m1 xS).basis q := by
      intro q hq
      by_cases hw : q ∈ wires M1_82_Z
      · exact hloc q hw
      · rw [run_preserves_outside M1_82_Z m1 yS q hw, run_preserves_outside M1_82_Z m1 xS q hw, hyS]
        exact run_preserves_outside E82 me xS q (fun h => hq (hE h))
    unfold signPayUpTo signPayUpToOpen
    apply ECDSAAdd.Entrant.N1KDPackCut.parity_flatMap_swap (List.range' 1 84)
    intro k hk
    by_cases hk82 : k = 82
    · subst hk82
      rw [if_pos rfl, ECDSAAdd.Entrant.N1KDPackCut.signPkSites82_eq, ECDSAAdd.Entrant.N1KDPackCut.open8_82_eq,
          List.map_map, List.map_map]
      have hcl : ∀ i ∈ ECDSAAdd.Entrant.N1KDPackCut.closedIdx,
          (run M1_82_Z m1 yS).basis (ECDSAAdd.Entrant.N1KDPackCut.f82 i) = yS.basis (ECDSAAdd.Entrant.N1KDPackCut.f82 i) := fun i hi =>
        run_preserves_outside M1_82_Z m1 yS (ECDSAAdd.Entrant.N1KDPackCut.f82 i)
          (M1_82_Z_avoids_no5 (ECDSAAdd.Entrant.N1KDPackCut.f82 i) ((ECDSAAdd.Entrant.N1KDPackCut.mem_W82_iff _).mpr ⟨i, rfl⟩) (by
            intro e
            have h5 : i = ⟨5, by decide⟩ := ECDSAAdd.Entrant.N1KDPackCut.f82_inj (e.trans ECDSAAdd.Entrant.N1KDPackCut.f82_basic.2.2.2.2.symm)
            subst h5; exact absurd hi (by decide)))
      have hop : ∀ i ∈ ECDSAAdd.Entrant.N1KDPackCut.openIdx,
          (run M1_82_Z m1 xS).basis (ECDSAAdd.Entrant.N1KDPackCut.f82 i) = xS.basis (ECDSAAdd.Entrant.N1KDPackCut.f82 i) := fun i hi =>
        run_preserves_outside M1_82_Z m1 xS (ECDSAAdd.Entrant.N1KDPackCut.f82 i)
          (M1_82_Z_avoids_no5 (ECDSAAdd.Entrant.N1KDPackCut.f82 i) ((ECDSAAdd.Entrant.N1KDPackCut.mem_W82_iff _).mpr ⟨i, rfl⟩) (by
            intro e
            have h5 : i = ⟨5, by decide⟩ := ECDSAAdd.Entrant.N1KDPackCut.f82_inj (e.trans ECDSAAdd.Entrant.N1KDPackCut.f82_basic.2.2.2.2.symm)
            subst h5; exact absurd hi (by decide)))
      simp only [Function.comp_def]
      rw [List.map_congr_left hcl, List.map_congr_left hop]
      exact hfx.1
    · rw [if_neg hk82]
      apply congrArg TraceParity5.parity
      apply List.map_congr_left
      intro q hq
      exact hxy_out q (ECDSAAdd.Entrant.N1KDPackCut.pay84_disj_W82 hk hk82 hq)
  rw [cutRow410Div_Z_PCOnly_split82, cutRow410Div_Z_Opt_split82]
  exact ECDSAAdd.Entrant.N1KDPackCut.row_cut_xor_target_z5 WindowFieldCosts.signHost
    (ECDSAAdd.Entrant.N1KDPackCut.pre82 ++ E138p) E82 M1_82_Z
    (WindowFieldCosts.placedPrefix true) D82 ECDSAAdd.Entrant.N1KDPackCut.B82
    ECDSAAdd.Entrant.N1KDPackCut.W82 1657 (signPayUpTo 84) (signPayUpToOpen 84 82)
    hE hD M1_82_Z_avoids_no5 ECDSAAdd.Entrant.N1KDPackCut.M2_82_avoids htgtW
    ECDSAAdd.Entrant.N1KDPackCut.signHost_not_pay84 ECDSAAdd.Entrant.N1KDPackCut.signHost_not_pay84Open a t
    (fun tA me => (hfacts tA me).2) (fun tA m1 => M1_82_Z_zero_1657 m1 _) htrip hpar

theorem dx_seg_on_divPre_Z (hDX_Z : DXStockSpec_Z) {o s : State}
    (F : StairConcreteAssembly.EntryFrame s) (ag : OddStockLockstep.AgreeOutsideR o s)
    (hR : regValue OddStockLockstep.fieldR o.basis = P1Life.oddWord (F.Y / 2)) (m0 t : List Bool) :
    ∃ t', run cutRow410Div_Z_Opt t (StairField2V3Seg.pullIn (run N1SeamADiv.divPre m0 o)) =
          run cutRow410Div_Opt t' (StairField2V3Seg.pullIn (run N1SeamADiv.divPre m0 o)) := by
  obtain ⟨raw, tRaw, m1, stage, hag⟩ := N1SeamADiv.divPre_agree_stock_U F ag hR m0
  have good := StockWalkEndpoints.bounds F.x F.x_pos F.x_lt
  have norm := StockNativeCompare.normalized true F.x good
  have c01 := W3_ContractsB3.stage45_clear01 F.x raw stage
  have hSplitZ : cutRow410Div_Z_Opt = dxVA_Z ++ row410PacketsDiv := by
    unfold cutRow410Div_Z_Opt dxVA_Z; rfl
  rw [hSplitZ, N1SeamADiv.cutRow410Div_Opt_split]
  refine N1SeamACodec.runEq_suffix row410PacketsDiv t _ (fun t0 => ?_)
  have hSubVA : wires dxVA_Z ⊆ wires N1SeamADiv.dxVA := by
    unfold dxVA_Z N1SeamADiv.dxVA; intro q hq
    simp only [wires_append, Finset.mem_union] at hq ⊢
    rcases hq with ((h1 | h2) | h3) | h4
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr h2))
    · exact Or.inl (Or.inr h3)
    · exact Or.inr (pack425BodyG0_Z_wires_sub h4)
  have hagVA : ∀ q ∈ wires N1SeamADiv.dxVA,
      (StairField2V3Seg.pullIn (run N1SeamADiv.divPre m0 o)).basis q =
      (pullState phaseRelabel (W4_Q1518_Sem410.uAfter380Walk tRaw m1 raw)).basis q :=
    fun q hq => hag q (N1SeamADiv.dxCover_proved.1 q hq) (N1SeamADiv.dxCover_proved.2 q hq)
  exact runEq_of_local_agree_ex hSubVA hagVA (hDX_Z F.x good raw stage norm c01 tRaw m1 t0)

attribute [local irreducible]
  divTo90PC_Z divTo90V1a_Z divTo90V1a_D6_Z divTo90V1a_D7_Z
  N1KDPackCut.divPre_Opt N1KDPackCut.divTo90V1a N1D1.divTo84D1 N1SeamADiv.divPre
  archiveSeg450Ext24Div_Z_Opt archiveSeg450Ext24Div_P450Z_Opt archiveSeg450Ext24Div_Opt_h31
  cutRow410Div_Z_PCOnly cutRow410Div_Z_Opt cutRow410Div_Opt dxVA_Z N1SeamADiv.dxVA in
theorem divTo90PC_Z_to_V1a (hDX_Z : DXStockSpec_Z) (hSeg450_Z : Seg450DivSpec_Z)
    {o s : State} (F : StairConcreteAssembly.EntryFrame s)
    (ag : OddStockLockstep.AgreeOutsideR o s)
    (hR : regValue OddStockLockstep.fieldR o.basis = P1Life.oddWord (F.Y / 2))
    (m : List Bool) :
    ∃ m', run divTo90PC_Z m o = run N1KDPackCut.divTo90V1a m' o := by
  -- Step 4a (D5a): `divTo90PC_Z` -> `divTo90V1a_Z`
  have hSplitPC : divTo90PC_Z = N1KDPackCut.divPre_Opt ++
      (StairField2V3Entry.liftF cutRow410Div_Z_PCOnly ++
        (StairField2V3Entry.liftF (archiveSeg450Ext24Div_Z_Opt ++ N1Div.Div2.packets24) ++
          StairField2V3Entry.liftF (W4_Q1518_Walk380.signBracketPay (W4_Q1518_Walk380.signPayUpTo 89)))) := by
    unfold divTo90PC_Z N1KDPackCut.divTo90Of N1KDPackCut.divPre_Opt
    simp only [StairField13V3Clean.liftF_append, List.append_assoc]
  have hSplitV1aZ : divTo90V1a_Z = N1KDPackCut.divPre_Opt ++
      (StairField2V3Entry.liftF cutRow410Div_Z_Opt ++
        (StairField2V3Entry.liftF (archiveSeg450Ext24Div_Z_Opt ++ N1Div.Div2.packets24) ++
          StairField2V3Entry.liftF (W4_Q1518_Walk380.signBracketPay (W4_Q1518_Walk380.signPayUpTo 89)))) := by
    unfold divTo90V1a_Z N1KDPackCut.divTo90Of N1KDPackCut.divPre_Opt
    simp only [StairField13V3Clean.liftF_append, List.append_assoc]
  have hSplitD6 : divTo90V1a_D6_Z = N1KDPackCut.divPre_Opt ++
      (StairField2V3Entry.liftF cutRow410Div_Opt ++
        (StairField2V3Entry.liftF (archiveSeg450Ext24Div_Z_Opt ++ N1Div.Div2.packets24) ++
          StairField2V3Entry.liftF (W4_Q1518_Walk380.signBracketPay (W4_Q1518_Walk380.signPayUpTo 89)))) := by
    unfold divTo90V1a_D6_Z N1KDPackCut.divTo90Of N1KDPackCut.divPre_Opt
    simp only [StairField13V3Clean.liftF_append, List.append_assoc]
  obtain ⟨m1, hm1⟩ : ∃ m1, run divTo90PC_Z m o = run divTo90V1a_Z m1 o := by
    rw [hSplitPC, hSplitV1aZ]
    refine N1SeamACodec.runEq_mid N1KDPackCut.divPre_Opt cutRow410Div_Z_PCOnly cutRow410Div_Z_Opt _ m o (fun t => ?_)
    rw [ECDSAAdd.Entrant.N1KDPackCut.rel_divPre_Opt.run_eq]
    exact row82_PC_step_Z F ag hR m t
  -- Step 4b (D5b): `divTo90V1a_Z` -> `divTo90V1a_D6_Z` (`pack425BodyG0_Z` -> `pack425BodyG0`)
  obtain ⟨m2, hm2⟩ : ∃ m2, run divTo90V1a_Z m1 o = run divTo90V1a_D6_Z m2 o := by
    rw [hSplitV1aZ, hSplitD6]
    refine N1SeamACodec.runEq_mid N1KDPackCut.divPre_Opt cutRow410Div_Z_Opt cutRow410Div_Opt _ m1 o (fun t => ?_)
    rw [ECDSAAdd.Entrant.N1KDPackCut.rel_divPre_Opt.run_eq]
    exact dx_seg_on_divPre_Z hDX_Z F ag hR m1 t
  -- Step 4c (D6): `divTo90V1a_D6_Z` -> `divTo90V1a_D7_Z` (`unpack425BodyG0_Z` -> `unpack425BodyG0`)
  have hDX : N1SeamADiv.DXStockSpec :=
    N1SeamADiv.dxStockSpec_of N1SeamADivCore.dxSeamCore_proved N1SeamADivDisch.dxStockDischarge_proved
  let sufD6 := StairField2V3Entry.liftF
    (renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' preCore450Div_Opt) ++
      newDiv450Core_Z ++ e138Placed450 ++ N1Div.Div2.packets24 ++
      W4_Q1518_Walk380.signBracketPay (W4_Q1518_Walk380.signPayUpTo 89))
  have hSplitD6_u : divTo90V1a_D6_Z =
      (N1KDPackCut.divPre_Opt ++ StairField2V3Entry.liftF cutRow410Div_Opt) ++
      (StairField2V3Entry.liftF unpack425BodyG0_Z ++ sufD6) := by
    unfold divTo90V1a_D6_Z N1KDPackCut.divTo90Of N1KDPackCut.divPre_Opt archiveSeg450Ext24Div_Z_Opt
    dsimp only [sufD6]; simp only [StairField13V3Clean.liftF_append, List.append_assoc]
  have hSplitD7_u : divTo90V1a_D7_Z =
      (N1KDPackCut.divPre_Opt ++ StairField2V3Entry.liftF cutRow410Div_Opt) ++
      (StairField2V3Entry.liftF unpack425BodyG0 ++ sufD6) := by
    unfold divTo90V1a_D7_Z N1KDPackCut.divTo90Of N1KDPackCut.divPre_Opt archiveSeg450Ext24Div_P450Z_Opt
    dsimp only [sufD6]; simp only [StairField13V3Clean.liftF_append, List.append_assoc]
  obtain ⟨m3, hm3⟩ : ∃ m3, run divTo90V1a_D6_Z m2 o = run divTo90V1a_D7_Z m3 o := by
    rw [hSplitD6_u, hSplitD7_u]
    refine N1SeamACodec.runEq_mid (N1KDPackCut.divPre_Opt ++ StairField2V3Entry.liftF cutRow410Div_Opt)
      unpack425BodyG0_Z unpack425BodyG0 sufD6 m2 o (fun mU => ?_)
    let m84_opt := m2.take (measurementCount (N1KDPackCut.divPre_Opt ++ StairField2V3Entry.liftF cutRow410Div_Opt))
    let m0 := m84_opt.take (measurementCount N1KDPackCut.divPre_Opt)
    let t410 := m84_opt.drop (measurementCount N1KDPackCut.divPre_Opt)
    obtain ⟨t410', ht410'⟩ := N1SeamADiv.dx_seg_on_divPre_of hDX F ag hR m0 t410
    obtain ⟨m0', hm0_len, hm0_run⟩ := N1SeamACodec.run_fit N1SeamADiv.divPre m0 o
    have h84Eq : StairField2V3Seg.pullIn (run (N1KDPackCut.divPre_Opt ++ StairField2V3Entry.liftF cutRow410Div_Opt) m2 o) =
        StairField2V3Seg.pullIn (run N1D1.divTo84D1 (m0' ++ t410') o) := by
      rw [← run_take, run_append N1KDPackCut.divPre_Opt, StairField2V3RecScratch.pullIn_liftF,
          ECDSAAdd.Entrant.N1KDPackCut.rel_divPre_Opt.run_eq, ht410', N1SeamADiv.divTo84_eq,
          run_append N1SeamADiv.divPre,
          show (m0' ++ t410').take (measurementCount N1SeamADiv.divPre) = m0' by rw [← hm0_len, List.take_left],
          show (m0' ++ t410').drop (measurementCount N1SeamADiv.divPre) = t410' by rw [← hm0_len, List.drop_left],
          hm0_run, StairField2V3RecScratch.pullIn_liftF]
    rw [h84Eq]
    have hPacked := N1SeamADiv.packed87_of_divPre_cut410 F ag hR (m0' ++ t410')
    rw [← N1SeamADiv.divTo84_eq] at hPacked
    obtain ⟨u425, v425, σ425, hSky425, hRest425, -⟩ := hPacked
    exact unpack425BodyG0_Z_eq u425 v425 σ425 hSky425 _ mU hRest425.rest
  -- Step 4d (D7): `divTo90V1a_D7_Z` -> `N1KDPackCut.divTo90V1a` (`newDiv450Core_Z` -> `oldDiv450Core`)
  let suf450 := StairField2V3Entry.liftF (e138Placed450 ++ N1Div.Div2.packets24 ++
    W4_Q1518_Walk380.signBracketPay (W4_Q1518_Walk380.signPayUpTo 89))
  have hArchOld : archiveSeg450Ext24Div_Opt_h31 false =
      ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.pre450DivOpt ++ oldDiv450Core ++ e138Placed450 := by
    unfold archiveSeg450Ext24Div_Opt_h31 oldDiv450Core e138Placed450
      ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.pre450DivOpt
    rw [← ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.hCoreOptEq_div]
    simp only [Bool.false_eq_true, ↓reduceIte, renameProgram_app_d, List.append_assoc]
  have hSplitNew : divTo90V1a_D7_Z =
      (N1KDPackCut.divPre_Opt ++ StairField2V3Entry.liftF cutRow410Div_Opt ++
        StairField2V3Entry.liftF ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.pre450DivOpt) ++
      (StairField2V3Entry.liftF newDiv450Core_Z ++ suf450) := by
    unfold divTo90V1a_D7_Z N1KDPackCut.divTo90Of N1KDPackCut.divPre_Opt archiveSeg450Ext24Div_P450Z_Opt
      ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.pre450DivOpt
    dsimp only [suf450]; simp only [StairField13V3Clean.liftF_append, List.append_assoc]
  have hSplitOld : N1KDPackCut.divTo90V1a =
      (N1KDPackCut.divPre_Opt ++ StairField2V3Entry.liftF cutRow410Div_Opt ++
        StairField2V3Entry.liftF ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.pre450DivOpt) ++
      (StairField2V3Entry.liftF oldDiv450Core ++ suf450) := by
    unfold N1KDPackCut.divTo90V1a N1KDPackCut.divTo90Of N1KDPackCut.divPre_Opt
    rw [hArchOld]; dsimp only [suf450]
    simp only [StairField13V3Clean.liftF_append, List.append_assoc]
  obtain ⟨m4, hm4⟩ : ∃ m4, run divTo90V1a_D7_Z m3 o = run N1KDPackCut.divTo90V1a m4 o := by
    rw [hSplitNew, hSplitOld]
    refine N1SeamACodec.runEq_mid
      (N1KDPackCut.divPre_Opt ++ StairField2V3Entry.liftF cutRow410Div_Opt ++
        StairField2V3Entry.liftF ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.pre450DivOpt)
      newDiv450Core_Z oldDiv450Core suf450 m3 o (fun mCore => ?_)
    let m12 := m3.take (measurementCount (N1KDPackCut.divPre_Opt ++ StairField2V3Entry.liftF cutRow410Div_Opt ++
      StairField2V3Entry.liftF ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.pre450DivOpt))
    let m84_opt := m12.take (measurementCount (N1KDPackCut.divPre_Opt ++ StairField2V3Entry.liftF cutRow410Div_Opt))
    let mPre := m12.drop (measurementCount (N1KDPackCut.divPre_Opt ++ StairField2V3Entry.liftF cutRow410Div_Opt))
    let m0 := m84_opt.take (measurementCount N1KDPackCut.divPre_Opt)
    let t410 := m84_opt.drop (measurementCount N1KDPackCut.divPre_Opt)
    obtain ⟨t410', ht410'⟩ := N1SeamADiv.dx_seg_on_divPre_of hDX F ag hR m0 t410
    obtain ⟨m0', hm0_len, hm0_run⟩ := N1SeamACodec.run_fit N1SeamADiv.divPre m0 o
    have h84Eq : StairField2V3Seg.pullIn
        (run (N1KDPackCut.divPre_Opt ++ StairField2V3Entry.liftF cutRow410Div_Opt ++
          StairField2V3Entry.liftF ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.pre450DivOpt) m3 o) =
        run ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.pre450DivOpt mPre
          (StairField2V3Seg.pullIn (run N1D1.divTo84D1 (m0' ++ t410') o)) := by
      rw [← run_take, run_append (N1KDPackCut.divPre_Opt ++ StairField2V3Entry.liftF cutRow410Div_Opt),
          StairField2V3RecScratch.pullIn_liftF,
          run_append N1KDPackCut.divPre_Opt, StairField2V3RecScratch.pullIn_liftF,
          ECDSAAdd.Entrant.N1KDPackCut.rel_divPre_Opt.run_eq, ht410', N1SeamADiv.divTo84_eq,
          run_append N1SeamADiv.divPre,
          show (m0' ++ t410').take (measurementCount N1SeamADiv.divPre) = m0' by rw [← hm0_len, List.take_left],
          show (m0' ++ t410').drop (measurementCount N1SeamADiv.divPre) = t410' by rw [← hm0_len, List.drop_left],
          hm0_run, StairField2V3RecScratch.pullIn_liftF]
    rw [h84Eq]
    exact hSeg450_Z F ag hR (m0' ++ t410') mPre mCore
  exact ⟨m4, ((hm1.trans hm2).trans hm3).trans hm4⟩

theorem divRawPC_Z_to_V1a (hDX_Z : DXStockSpec_Z) (hSeg450_Z : Seg450DivSpec_Z) :
    N1Skel.HeadRunEq divRawPC_Z (N1Skel.divRawN1 N1Skel.VS) := by
  intro o s F ag hR m
  have h1 : divRawPC_Z = (divTo90PC_Z ++ N1KDPackCut.post90_PC) ++ N1KDPackCut.divTail := by
    have hHead : N1KDPruned.divHeadOf walkTrue380F_Opt entryFieldHosted_Z_PC =
        divTo90PC_Z ++ N1KDPackCut.post90_PC := by
      have hbor : ∀ P : Program,
          StairSchedule.fieldRename (renameProgram Prefix1590.borrow P) = StairField2V3Entry.liftF P :=
        fun _ => rfl
      unfold N1KDPruned.divHeadOf entryFieldHosted_Z_PC entryTailPrefix_Z_PC entryLowSuffix_Stack
      simp only [archivePacketsExt24F, fieldRename_app_d, hbor, StairField13V3Clean.liftF_append, List.append_assoc]
      unfold divTo90PC_Z N1KDPackCut.divTo90Of N1Div.Div2.packets24 N1KDPackCut.post90_PC
        N1KDPackCut.row100Tail_PC N1KDPackCut.postRow100Div N1KDPackCut.upperDivision24_PC
        N1Ends24.divisionEndpoint24' W3_ContractsB3.divisionEndTail W3_ContractsB3.divisionEndClear
        StairPacket.ExteriorDivPieces.post
      simp only [StairField13V3Clean.liftF_append, List.append_assoc]
    unfold divRawPC_Z
    have ht : N1KDPruned.divTail = N1KDPackCut.divTail := by
      unfold N1KDPruned.divTail N1KDPackCut.divTail; rfl
    rw [hHead, ht]
  have h2 : N1Skel.divRawN1 N1Skel.VS = (N1KDPackCut.divTo90V1a ++ N1KDPackCut.post90_V0) ++ N1KDPackCut.divTail := by
    have hv : N1Skel.divRawN1 N1Skel.VS = N1KDPackCut.divRawV1a := by
      unfold N1KDPackCut.divRawV1a N1KDPackCut.divHeadV1a N1KDPackCut.divHeadOf N1KDPackCut.divTail
        N1Skel.divRawN1 N1Skel.divHeadN1 N1Skel.divHeadOf N1Skel.divTail N1Skel.walkT380F N1Skel.VS
      rfl
    rw [hv]; unfold N1KDPackCut.divRawV1a; rw [N1KDPackCut.divHeadV1a_split_90]
  rw [h1, h2]
  exact ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.run_head_step_local divTo90PC_Z N1KDPackCut.divTo90V1a
    N1KDPackCut.post90_PC N1KDPackCut.post90_V0 N1KDPackCut.divTail o m
    (fun m1 => divTo90PC_Z_to_V1a hDX_Z hSeg450_Z F ag hR m1)
    (fun m1 m2 => by
      rcases N1KDPackCut.seamTo90_proved F ag hR m1 with ⟨m1', e⟩
      rw [e]
      exact N1KDPackCut.post90_PC_step F ag hR m1' m2)

theorem divRunEq_Z (H : DivMainHooks) (hDX_Z : DXStockSpec_Z) (hSeg450_Z : Seg450DivSpec_Z) :
    N1Skel.HeadRunEq divRaw_Z (N1Skel.divRawN1 N1Skel.VS) := by
  have h1 : N1Skel.HeadRunEq divRaw_Z divRawNoRS_Z :=
    N1KDd.headRunEq_of_sim (divRaw_Z_sim_noRS H)
  have h2 : N1Skel.HeadRunEq divRawNoRS_Z divRawPC_PD_Z :=
    fun _ _ _ m => ⟨m, divRawNoRS_Z_run_eq H m _⟩
  have h3 : N1Skel.HeadRunEq divRawPC_PD_Z divRawPC_Z :=
    fun F ag hR m => divRawPC_PD_Z_to_PC_Z F ag hR m
  have h4 : N1Skel.HeadRunEq divRawPC_Z (N1Skel.divRawN1 N1Skel.VS) :=
    divRawPC_Z_to_V1a hDX_Z hSeg450_Z
  intro o s F ag hR m
  obtain ⟨m1, e1⟩ := h1 F ag hR m
  obtain ⟨m2, e2⟩ := h2 F ag hR m1
  obtain ⟨m3, e3⟩ := h3 F ag hR m2
  obtain ⟨m4, e4⟩ := h4 F ag hR m3
  exact ⟨m4, ((e1.trans e2).trans e3).trans e4⟩

/-! ### Step 5: Final Certificate (`certificateSweepConstGe`, Score `3,067,196,418`) -/

theorem divisionKernelSweepConstGe (H : DivMainHooks) (hDX_Z : DXStockSpec_Z) (hSeg450_Z : Seg450DivSpec_Z) :
    SqOddContract.EntryCorrectOddNC divRaw_Z :=
  N1Skel.entryCorrect_of_runEq (divRunEq_Z H hDX_Z hSeg450_Z) N1Skel.divisionKernelN1

theorem multiplicationKernelSweepConstGe
    (hUnl : N1KDd.Sim (renameProgram TailB2.phiSeg87' unleaveXE5_S)
      (renameProgram TailB2.phiSeg87' (ccxToCxAt 168 false (ccxToCxAt 82 true Shadow20.MergeCut_h31.unleaveXE5_h31))))
    (hE45R : N1KDd.Sim (renameProgram TailB2.phiSeg87' edge45P_newR_S.flatten)
      (renameProgram TailB2.phiSeg87' Shadow20.MergeCut_h31.edge45P_h31.newR.flatten))
    (k : Nat) (hk : k < ECDSAAdd.p) :
    SqOddContract.ExitMatchesOddNC (renameProgram Stair44Kernel.outMap.symm (mulRaw_Z k)) k :=
  W4_MulKernel450.contractFromWhole k hk (mulRaw_Z k)
    (N1Skel.mulWhole_of_runEq (mulRunEq_Z hUnl hE45R k) (N1Skel.mulWholeN1 k hk))

theorem semanticSweepConstGe_raw (H : DivMainHooks) (hDX_Z : DXStockSpec_Z) (hSeg450_Z : Seg450DivSpec_Z)
    (hUnl : N1KDd.Sim (renameProgram TailB2.phiSeg87' unleaveXE5_S)
      (renameProgram TailB2.phiSeg87' (ccxToCxAt 168 false (ccxToCxAt 82 true Shadow20.MergeCut_h31.unleaveXE5_h31))))
    (hE45R : N1KDd.Sim (renameProgram TailB2.phiSeg87' edge45P_newR_S.flatten)
      (renameProgram TailB2.phiSeg87' Shadow20.MergeCut_h31.edge45P_h31.newR.flatten))
    (sqP : Fp → Program) (hSq : ∀ k : Fp, SqOddContract.SquareOddNC (sqP k) k)
    (C : Point) (b : Bool) (R : Point) :
    Triple (encodes b R) (N1Routed.programOfP divide_Stack_Z multiply_Stack_Z_raw sqP C)
      (encodes b (if b then R + C else R)) :=
  fun s fresh hs =>
    match C with
    | .zero =>
      AboveFieldPointDevelop.program_correct_Q .zero b R s fresh hs
    | @WeierstrassCurve.Affine.Point.some _ _ _ _ _ hc =>
      match N1RoutedV1a.routedGenP_of divide_Stack_Z multiply_Stack_Z_raw sqP hSq
          divRaw_Z mulRaw_Z mulBody_Z
          (divisionKernelSweepConstGe H hDX_Z hSeg450_Z)
          (multiplicationKernelSweepConstGe hUnl hE45R)
          divSites_Z mulSites_Z division_shape_Z
          multiply_eq_body_exit_Z mulSplit_Z mulBody_avoids_omit24_Z
          hc b R s fresh hs with
      | ⟨old, eq⟩ =>
        let spec := AboveFieldPointDevelop.program_correct_Q (.some hc) b R s old hs
        Eq.mp
          (congrArg
            (fun st : State => st.phase = s.phase ∧
              encodes b (if b then R + (.some hc) else R) st.basis)
            eq.symm)
          spec

theorem contractsSweepConstGe_raw (H : DivMainHooks) (hDX_Z : DXStockSpec_Z) (hSeg450_Z : Seg450DivSpec_Z)
    (hUnl : N1KDd.Sim (renameProgram TailB2.phiSeg87' unleaveXE5_S)
      (renameProgram TailB2.phiSeg87' (ccxToCxAt 168 false (ccxToCxAt 82 true Shadow20.MergeCut_h31.unleaveXE5_h31))))
    (hE45R : N1KDd.Sim (renameProgram TailB2.phiSeg87' edge45P_newR_S.flatten)
      (renameProgram TailB2.phiSeg87' Shadow20.MergeCut_h31.edge45P_h31.newR.flatten))
    (sqP : Fp → Program) (hSq : ∀ k : Fp, SqOddContract.SquareOddNC (sqP k) k) :
    N1CertV1aT4.ContractsP divide_Stack_Z multiply_Stack_Z_raw sqP 19268 22704 15446033 where
  div_pieceOK := div_pieceOK_Z
  mul_pieceOK := mul_pieceOK_Z
  div_physical := div_physical_Z
  mul_physical := mul_physical_Z
  div_mul_counts := div_mul_counts_Z
  semantic := semanticSweepConstGe_raw H hDX_Z hSeg450_Z hUnl hE45R sqP hSq

theorem contractsSweepConstGe (H : DivMainHooks) (hDX_Z : DXStockSpec_Z) (hSeg450_Z : Seg450DivSpec_Z)
    (hUnl : N1KDd.Sim (renameProgram TailB2.phiSeg87' unleaveXE5_S)
      (renameProgram TailB2.phiSeg87' (ccxToCxAt 168 false (ccxToCxAt 82 true Shadow20.MergeCut_h31.unleaveXE5_h31))))
    (hE45R : N1KDd.Sim (renameProgram TailB2.phiSeg87' edge45P_newR_S.flatten)
      (renameProgram TailB2.phiSeg87' Shadow20.MergeCut_h31.edge45P_h31.newR.flatten))
    (sqP : Fp → Program) (hSq : ∀ k : Fp, SqOddContract.SquareOddNC (sqP k) k) :
    N1CertV1aT4.ContractsP divide_Stack_Z multiply_Stack_Z sqP 19267 22704 15446033 :=
  KCutStack.contractsP_of_cutM (by decide) (contractsSweepConstGe_raw H hDX_Z hSeg450_Z hUnl hE45R sqP hSq)
    (ReadoutCut.CutM.refl divide_Stack_Z) multiply_Stack_Z_cut_spec

def entrySweepConstGe : Challenge.Entry :=
  N1CertV1aT4.entryOfP divide_Stack_Z multiply_Stack_Z OptSquare.squareCut

def boundsSweepConstGe : Challenge.Bounds := ⟨2020551, 1513542, 1518, 72000000⟩

theorem certificateSweepConstGe (H : DivMainHooks) (hDX_Z : DXStockSpec_Z) (hSeg450_Z : Seg450DivSpec_Z)
    (hUnl : N1KDd.Sim (renameProgram TailB2.phiSeg87' unleaveXE5_S)
      (renameProgram TailB2.phiSeg87' (ccxToCxAt 168 false (ccxToCxAt 82 true Shadow20.MergeCut_h31.unleaveXE5_h31))))
    (hE45R : N1KDd.Sim (renameProgram TailB2.phiSeg87' edge45P_newR_S.flatten)
      (renameProgram TailB2.phiSeg87' Shadow20.MergeCut_h31.edge45P_h31.newR.flatten)) :
    Challenge.Certificate entrySweepConstGe boundsSweepConstGe :=
  N1CertV1aT4.certificateP_of divide_Stack_Z multiply_Stack_Z
    OptSquare.squareCut N1CertRung4.sqOpt
    (contractsSweepConstGe H hDX_Z hSeg450_Z hUnl hE45R OptSquare.squareCut N1CertRung4.sqOpt.odd_ok)
    boundsSweepConstGe (by decide) (by decide) (by decide) (by decide)



end PartDDiv

section DischargeHooks
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.measurementCount renameProgram
  dxVA_Z N1SeamADiv.dxVA N1SeamADiv.dxPrefix410 N1SeamADiv.dxTailVA
  N1SeamADiv.tail425SeamRaw move102To87Full pack425BodyG0 pack425BodyG0_Z
  newDiv450Core newDiv450Core_Z oldDiv450Core pack450BodyG0 pack450BodyG0_Z
  ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.pre450DivOpt N1D1.divTo84D1

theorem dxStockSpec_Z_proved : DXStockSpec_Z := by
  intro x good raw stage norm hclear01 m1 m2 t
  have hSplitZ : dxVA_Z = N1SeamADiv.dxPrefix410 ++
      (renameProgram phiSeg102' N1SeamADiv.tail425SeamRaw ++ move102To87Full ++ pack425BodyG0_Z) := by
    unfold dxVA_Z N1SeamADiv.dxPrefix410 N1SeamADiv.tail425SeamRaw N1SeamADiv.core410MidF core410To425F_Opt
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, Six505.rename_append, List.append_assoc]
  rw [hSplitZ, N1SeamADiv.dxVA_split]
  refine N1SeamACodec.runEq_prefix N1SeamADiv.dxPrefix410 t
    (pullState phaseRelabel (W4_Q1518_Sem410.uAfter380Walk m1 m2 raw)) (fun tTail => ?_)
  exact N1SeamADivCore.tail425_seam_eq_Z _ _ _ (N1SeamACodec.skywalkAny425 x good.nonzero good.small) _ tTail
    (N1SeamADivDisch.dxStockDischarge_proved x good raw stage norm hclear01 m1 m2 _ tTail)

theorem seg450DivSpec_Z_proved : Seg450DivSpec_Z := by
  intro o s F ag hR m84 mPre mCore
  obtain ⟨s_out, hNew, hOld, hRest⟩ :=
    W4_Q1518_ShadowCodec450Wire.div_seg450_local_out_spec
      ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.divMainHooks F ag hR m84 mPre
  obtain ⟨s_in, hs_in⟩ : ∃ z, run ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.pre450DivOpt mPre
      (StairField2V3Seg.pullIn (run N1D1.divTo84D1 m84 o)) = z := ⟨_, rfl⟩
  rw [hs_in] at hNew hOld ⊢
  have hNewDef : newDiv450Core =
      (renameProgram (rowSwapPerm24 87) (orient450_cut32 ++ parkFlags450Seg ++ TailB2.ArchiveSeg88.loadP) ++ move87To62Full) ++
        pack450BodyG0 := by
    unfold newDiv450Core; rfl
  have hNewSplit : ∀ mC, run ((renameProgram (rowSwapPerm24 87)
      (orient450_cut32 ++ parkFlags450Seg ++ TailB2.ArchiveSeg88.loadP) ++ move87To62Full) ++ pack450BodyG0) mC s_in = s_out := by
    intro mC; rw [← hNewDef]; exact hNew mC
  obtain ⟨mCore', hmCore'⟩ := pack450_Z_of_prefix_rest_out
    (renameProgram (rowSwapPerm24 87) (orient450_cut32 ++ parkFlags450Seg ++ TailB2.ArchiveSeg88.loadP) ++ move87To62Full)
    _ _ _ (W4_Q1518_ShadowCodec450.skywalkAny450 F.x F.x_pos F.x_lt) s_in s_out hNewSplit hRest mCore
  refine ⟨[], ?_⟩
  have hZdef : newDiv450Core_Z =
      (renameProgram (rowSwapPerm24 87) (orient450_cut32 ++ parkFlags450Seg ++ TailB2.ArchiveSeg88.loadP) ++ move87To62Full) ++
        pack450BodyG0_Z := by
    unfold newDiv450Core_Z; rfl
  rw [hZdef, hmCore']
  exact (hNewSplit mCore').trans (hOld []).symm

theorem certificateSweepConstGe_main : Challenge.Certificate entrySweepConstGe boundsSweepConstGe :=
  certificateSweepConstGe
    ECDSAAdd.Entrant.W4_Q1518_ShadowCodec450Wire.divMainHooks
    dxStockSpec_Z_proved
    seg450DivSpec_Z_proved
    N1KDd.ren_unleaveXE5_sim
    N1KDd.ren_edge45P_R_sim
end DischargeHooks

end ECDSAAdd.Entrant.W4_Q1518_SweepConstGeWire
end

section
-- Wave4Certificate (late450 + ShadowCodec450 + SweepConstGeWire: 14 sites, -76 T, -74 M)
namespace ECDSAAdd.Entrant

def entry : Challenge.Entry := ECDSAAdd.Entrant.W4_Q1518_SweepConstGeWire.entrySweepConstGe
def bounds : Challenge.Bounds := ECDSAAdd.Entrant.W4_Q1518_SweepConstGeWire.boundsSweepConstGe
theorem certificate : Challenge.Certificate entry bounds := ECDSAAdd.Entrant.W4_Q1518_SweepConstGeWire.certificateSweepConstGe_main

end ECDSAAdd.Entrant
end
