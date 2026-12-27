import ECDSAAdd.Submission.Entrant.CutsUEC

/-! Divide-side `Sym6Opt` readout cuts on the UEC stack: the Arch450 window (`div450Mid_compU`, the
`edge45P_newF_UEC` / `leaveXE5_UEC` middle of `preCore450Div_UEC`) and the divide row 410 window
(`winD410u`, ending at the `CCX 440 1051 441` 16,969 gates into `core410To425F_UEC`). Kernel chunk
certificates live in `ArchCertU` and `DivRow410CertUa` / `DivRow410CertUb`.
`divide_U4_cut_spec : CutM divide_U4 divide_UEC 2`. -/

set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

namespace ECDSAAdd.Entrant.CutsUEC2

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge W4_Q1518_Assembly
open W4_Q1518_Late450 W4_Q1518_Late450_Stack Rolling1588Lifetime
open W4_Q1518_ShadowCodec450 W4_Q1518_ShadowCodec450Bridge W4_Q1518_ShadowCodec450Core W4_Q1518_ShadowCodec450Wire
open W4_Q1518_SweepConstGeWire
open ECDSAAdd.Entrant.UnifiedEraseChain
open ECDSAAdd.Entrant.UECWire
open ECDSAAdd.Entrant.CutsUEC
open private wires_ren_sub wires_fieldRename_sub wires_exitFieldHosted_Z wires_entryFieldHosted_Z
  from ECDSAAdd.Submission.Entrant.MainCoreB
open private cutRow380Div_UEC cutRow410Div_UEC archiveSeg450Ext24Div_UEC entryTailPrefix_UEC
  entryFieldHosted_UEC entryFieldHosted_UEC_ref preCore450Div_UEC edge45P_newF_UEC leaveXE5_UEC
  core410To425F_UEC core380To410F_UEC walkTrue380F_UEC walkFalse450Ext24R_UEC
  core410To425R_UEC core380To410R_UEC walkTrue380R_UEC archiveSeg450Ext24Mul_UEC
  exitHeadSuffix_UEC exitFieldHosted_UEC exitFieldHosted_UEC_ref cutRow410Mul_UEC cutRow380Mul_UEC
  from ECDSAAdd.Submission.Entrant.MainCore
open private cutM_fieldRename cutM_kernelPlace from ECDSAAdd.Submission.Entrant.CutsUEC

/-! Keep the elaborator from evaluating the (very large) stack programs during unification
(same local irreducibility set as the frontier's `W4_Q1518_SweepConstGeWire` section). -/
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
  core410To425R_UEC core380To410R_UEC walkTrue380R_UEC archiveSeg450Ext24Mul_UEC
  exitHeadSuffix_UEC exitFieldHosted_UEC
  entryTailPrefix_UEC entryFieldHosted_UEC
  core410To425F_UEC core380To410F_UEC preCore450Div_UEC cutRow380Div_UEC cutRow410Div_UEC
  archiveSeg450Ext24Div_UEC walkTrue380F_UEC walkFalse450Ext24R_UEC edge45P_newF_UEC leaveXE5_UEC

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


/-! ## Arch450 window on the UEC stack -/

private def div450Pre_U : Program :=
  dropCtlW 440 (Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e4) ++
    ((TailB3_h31.coreL450FY_h31.drop 2).take 2).flatten

private def div450Mid_U : Program :=
  (edge45P_newF_UEC ++ (TailB3_h31.coreL450FY_h31.drop 7).take 2).flatten ++ leaveXE5_UEC

private def div450Post_U : Program :=
  TailB3_h31.coreL450FY_h31.getD 10 []

private theorem preCore450Div_U_split :
    preCore450Div_UEC = div450Pre_U ++ div450Mid_U ++ div450Post_U := by
  unfold preCore450Div_UEC div450Pre_U div450Mid_U div450Post_U
  dsimp only
  simp only [List.flatten_append, List.append_assoc]

def div450Mid_compU : Program :=
  renameProgram (rowSwap24B 87) (renameProgram TailB2.phiSeg87' div450Mid_U)

private def divPreCore450_rawU : Program :=
  renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' preCore450Div_UEC)

private def divPreCore450_headU : Program :=
  renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' div450Pre_U)

private def divPreCore450_tailU : Program :=
  renameProgram (rowSwapPerm24 87) (renameProgram TailB2.phiSeg87' div450Post_U)

private theorem divPreCore450_rawU_split :
    divPreCore450_rawU = divPreCore450_headU ++ div450Mid_compU ++ divPreCore450_tailU := by
  unfold divPreCore450_rawU divPreCore450_headU divPreCore450_tailU
  rw [preCore450Div_U_split]
  simp only [renameProgram_app_z, List.append_assoc]
  have hfn : (rowSwapPerm24 87 : Wire → Wire) = rowSwap24B 87 := funext (rowSwapPerm24_eqB 87)
  rw [hfn]
  rfl


/-! ## Divide row 410 window on the UEC stack -/

private def fwLoan24 (d : Nat) : Program := forwardLoan24 d (Q6EndpointCell.ports base (base 2409))

private def cellHeadT42 (d j k : Nat) : Program :=
  [.CX (Rolling1588.g j 4) (base 2409), .CX (base 2409) (Rolling1588.g j 4)] ++
  renameProgram (Equiv.swap (packetCarryExt24 j) (Rolling1588.g j 4))
    (renameProgram (Equiv.swap (base 719) (Rolling1588.s j 2)) ([.X (base 2409)] ++ (fwLoan24 d).take k))

private def cellTailT42 (d j k : Nat) : Program :=
  renameProgram (Equiv.swap (packetCarryExt24 j) (Rolling1588.g j 4))
    (renameProgram (Equiv.swap (base 719) (Rolling1588.s j 2)) ((fwLoan24 d).drop k ++ [.X (base 2409)])) ++
  [.CX (base 2409) (Rolling1588.g j 4), .measureX (base 2409) [] [.Z (Rolling1588.g j 4)]] ++
  SW.selW (Rolling1588.s j 4) (base 2409) FrontierSW1591.swapBody

private def midHead81 (k : Nat) : Program :=
  cellExt24 true (W4_Q1518_Walk380.depth1518 102 true) 81 3 2 ++ cellExt24 true (W4_Q1518_Walk380.depth1518 102 true) 81 4 2 ++
  Rolling1588.onPacket 81 Rolling1588.bridge7 ++ cellExt24 true (W4_Q1518_Walk380.depth1518 102 true) 81 4 2 ++
  cellExt24 true (W4_Q1518_Walk380.depth1518 102 true) 81 3 2 ++ Rolling1588.onPacket 81 Rolling1588.bridge5 ++
  cellHeadT42 (W4_Q1518_Walk380.depth1518 102 true) 81 k

private def C2Head (k : Nat) : Program := W4_Q1518_Walk380.AHF.pkPiece24 (exclusiveRoles68.drop (W4_Q1518_Walk380.depth1518 102 true)) (hosts1518 102 true) 81 (midHead81 k)
private def C2Tail (k : Nat) : Program := W4_Q1518_Walk380.AHF.pkPiece24 (exclusiveRoles68.drop (W4_Q1518_Walk380.depth1518 102 true)) (hosts1518 102 true) 81 (cellTailT42 (W4_Q1518_Walk380.depth1518 102 true) 81 k)

private def port80 : Nat → Wire :=
  W4_Q1518_Walk380.AHF.portF W4_Q1518_Walk380.tagHost102 80
    (W4_Q1518_Walk380.AHF.zw (W4_Q1518_Walk380.AHF.pkH24 (exclusiveRoles68.drop (W4_Q1518_Walk380.depth1518 102 true)) (hosts1518 102 true) 80) 0) (W4_Q1518_Walk380.AHF.zw (W4_Q1518_Walk380.AHF.pkH24 (exclusiveRoles68.drop (W4_Q1518_Walk380.depth1518 102 true)) (hosts1518 102 true) 81) 0)
    (W4_Q1518_Walk380.AHF.zw (W4_Q1518_Walk380.AHF.pkH24 (exclusiveRoles68.drop (W4_Q1518_Walk380.depth1518 102 true)) (hosts1518 102 true) 80) 3) (W4_Q1518_Walk380.AHF.zw (W4_Q1518_Walk380.AHF.pkH24 (exclusiveRoles68.drop (W4_Q1518_Walk380.depth1518 102 true)) (hosts1518 102 true) 81) 3)

private def otenPre80 (k : Nat) : Program :=
  renameProgram port80 FS2gFrame.enter0F ++ W4_Q1518_Walk380.AHF.pkC24 (exclusiveRoles68.drop (W4_Q1518_Walk380.depth1518 102 true)) (hosts1518 102 true) true (W4_Q1518_Walk380.depth1518 102 true) 80 ++
  renameProgram port80 FS2gFrame.switch0FA ++ C2Head k
private def leave80 : Program := renameProgram port80 FS2gFrame.leave0F

def trkD410u (w : Wire) : Bool := w == 426 || w == 427 || w == 428 || w == 429 || w == 430 || w == 431 || w == 432 || w == 433 || w == 434 || w == 435 || w == 436 || w == 437 || w == 438 || w == 439 || w == 440 || w == 441 || w == 1051 || w == 1570 || w == 1645 || w == 1646 || w == 1647 || w == 1648 || w == 1649 || w == 1650 || w == 1651 || w == 1652 || w == 1653 || w == 1654 || w == 1655 || w == 1656 || w == 1657 || w == 1658 || w == 1659

def sD410u_1 : Program := C2Tail 12878
def sD410u_2 : Program := leave80
def sD410u_3 : Program := signBracketPay (signPayUpTo 81) ++ unpack410BodyG0_Z
def sD410u_4 : Program := core410To425F_UEC.take 3000
def sD410u_5 : Program := (core410To425F_UEC.drop 3000).take 3000
def sD410u_6 : Program := (core410To425F_UEC.drop 6000).take 3000
def sD410u_7 : Program := (core410To425F_UEC.drop 9000).take 3000
def sD410u_8 : Program := (core410To425F_UEC.drop 12000).take 3000
def sD410u_9 : Program := (core410To425F_UEC.drop 15000).take 1970
def winD410u : Program :=
  sD410u_1 ++ (sD410u_2 ++ (sD410u_3 ++ (sD410u_4 ++ (sD410u_5 ++ (sD410u_6 ++ (sD410u_7 ++ (sD410u_8 ++ sD410u_9)))))))

private def preD410u : Program :=
  unpack380BodyG0_Z ++ moveF3_380_in ++ core380To410F_UEC ++ move132To102Full ++ pack410BodyG0_Z ++
  (signErasePay (signPayUpTo 81) ++ rowGroupExt24 true 102 false 76 1 ++ oten102 77 false ++
   rowGroupExt24 true 102 false 79 1 ++ otenPre80 12878)
private def postD410u : Program :=
  core410To425F_UEC.drop 16970 ++ move102To87Full ++ pack425BodyG0_Z ++
  (signErasePay (signPayUpToOpen 84 82) ++
   hostedPacket24NoDp (hosts1518 87 false) (depth1518 87 false) 82 ++
   oten87_24 83 false ++ signBracketPay (signPayUpTo 84))

private theorem take_split (l : Program) (m i j : Nat) (h : m = i + j) :
    l.take m = l.take i ++ (l.drop i).take j := by
  subst h; exact List.take_add

private theorem takeSplit16970 (l : Program) :
    l.take 16970 = l.take 3000 ++ ((l.drop 3000).take 3000 ++ ((l.drop 6000).take 3000 ++ ((l.drop 9000).take 3000 ++ ((l.drop 12000).take 3000 ++ ((l.drop 15000).take 1970))))) := by
  rw [take_split l 16970 3000 13970 rfl]
  rw [take_split (l.drop 3000) 13970 3000 10970 rfl]; simp only [List.drop_drop, Nat.reduceAdd]
  rw [take_split (l.drop 6000) 10970 3000 7970 rfl]; simp only [List.drop_drop, Nat.reduceAdd]
  rw [take_split (l.drop 9000) 7970 3000 4970 rfl]; simp only [List.drop_drop, Nat.reduceAdd]
  rw [take_split (l.drop 12000) 4970 3000 1970 rfl]; simp only [List.drop_drop, Nat.reduceAdd]

private theorem cellExt24_splitT42 (d j k : Nat) :
    cellExt24 true d j 4 2 = cellHeadT42 d j k ++ cellTailT42 d j k := by
  have hfw : forwardLoan24 d (Q6EndpointCell.ports base (base 2409)) =
      (fwLoan24 d).take k ++ (fwLoan24 d).drop k := (List.take_append_drop k (fwLoan24 d)).symm
  simp only [cellExt24, halfWindowExt24, ControlLoan1589.loanWindow, half760OddLoan24,
    cellHeadT42, cellTailT42, ↓reduceIte, renameProgram_app_z, List.append_assoc]
  rw [hfw]
  simp only [renameProgram_app_z, List.append_assoc]

private theorem mid81_split (k : Nat) :
    W4_Q1518_Walk380.AHF.midExt24 true (W4_Q1518_Walk380.depth1518 102 true) 81 = midHead81 k ++ cellTailT42 (W4_Q1518_Walk380.depth1518 102 true) 81 k := by
  unfold W4_Q1518_Walk380.AHF.midExt24 midHead81
  simp only [↓reduceIte]
  rw [cellExt24_splitT42 (W4_Q1518_Walk380.depth1518 102 true) 81 k]
  simp only [List.append_assoc]

private theorem pkC24_81_split (k : Nat) :
    W4_Q1518_Walk380.AHF.pkC24 (exclusiveRoles68.drop (W4_Q1518_Walk380.depth1518 102 true)) (hosts1518 102 true) true (W4_Q1518_Walk380.depth1518 102 true) 81 = C2Head k ++ C2Tail k := by
  unfold W4_Q1518_Walk380.AHF.pkC24 C2Head C2Tail W4_Q1518_Walk380.AHF.pkPiece24 W4_Q1518_Walk380.AHF.pkI24
  rw [mid81_split k]
  simp only [renameProgram_app_z, ECDSAAdd.Entrant.OddStockLockstep.rebindMany_append]

private theorem oten80_split (k : Nat) : oten102 80 false = otenPre80 k ++ C2Tail k ++ leave80 := by
  have hz : W4_Q1518_Walk380.AHF.sharedZ 80 = false := by decide
  unfold oten102 W4_Q1518_Walk380.AHF.otenP24
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  rw [pkC24_81_split k]
  unfold W4_Q1518_Walk380.AHF.otenF otenPre80 leave80 port80
  simp only [hz, Bool.false_eq_true, ↓reduceIte, List.append_assoc]

private theorem rows_splitD410u : cutRow380Div_UEC ++ cutRow410Div_UEC = preD410u ++ winD410u ++ postD410u := by
  unfold cutRow380Div_UEC cutRow410Div_UEC row380PacketsDiv preD410u winD410u postD410u
    sD410u_1 sD410u_2 sD410u_3 sD410u_4 sD410u_5 sD410u_6 sD410u_7 sD410u_8 sD410u_9
  rw [oten80_split 12878]
  conv_lhs => rw [← List.take_append_drop 16970 core410To425F_UEC, takeSplit16970 core410To425F_UEC]
  simp only [List.append_assoc]


/-! ## Assembly -/

private def divPreCore450_optU : Program :=
  divPreCore450_headU ++ optProg trkArch450_min div450Mid_compU ++ divPreCore450_tailU

attribute [local irreducible] divPreCore450_headU div450Mid_compU divPreCore450_tailU optProg in
private theorem divPreCore450_optU_cut
    (hArch : ECDSAAdd.Entrant.Sym6Opt.optMeta trkArch450_min div450Mid_compU [] 0 0 0 0 = (1, 0, 0)) :
    ReadoutCut.CutM divPreCore450_optU divPreCore450_rawU 1 := by
  rw [divPreCore450_rawU_split]
  unfold divPreCore450_optU
  exact (((ReadoutCut.CutM.refl _).app (cutM_optProg _ _ 1 0 0 hArch (by omega))).app
    (ReadoutCut.CutM.refl _)).cast (by omega)

private def archiveSeg450_U4 : Program :=
  unpack425BodyG0_Z ++ divPreCore450_optU ++ newDiv450Core_Z ++ e138Placed450

private theorem archiveSeg450Ext24Div_UEC_eq :
    archiveSeg450Ext24Div_UEC = unpack425BodyG0_Z ++ divPreCore450_rawU ++ newDiv450Core_Z ++ e138Placed450 := by
  unfold archiveSeg450Ext24Div_UEC divPreCore450_rawU
  rfl

attribute [local irreducible] divPreCore450_optU divPreCore450_rawU in
private theorem archiveSeg450_U4_cut
    (hArch : ECDSAAdd.Entrant.Sym6Opt.optMeta trkArch450_min div450Mid_compU [] 0 0 0 0 = (1, 0, 0)) :
    ReadoutCut.CutM archiveSeg450_U4 archiveSeg450Ext24Div_UEC 1 := by
  rw [archiveSeg450Ext24Div_UEC_eq]
  unfold archiveSeg450_U4
  exact ((((ReadoutCut.CutM.refl _).app (divPreCore450_optU_cut hArch)).app (ReadoutCut.CutM.refl _)).app
    (ReadoutCut.CutM.refl _)).cast (by omega)

-- rows
private def divRowsRawU : Program := group75SignExt24 true ++ cutRow380Div_UEC ++ cutRow410Div_UEC
private def divRowsOptU : Program :=
  group75SignExt24 true ++ (preD410u ++ optProg trkD410u winD410u ++ postD410u)

private theorem divRowsRawU_eq :
    divRowsRawU = group75SignExt24 true ++ (preD410u ++ winD410u ++ postD410u) := by
  unfold divRowsRawU
  rw [List.append_assoc (group75SignExt24 true) cutRow380Div_UEC cutRow410Div_UEC, rows_splitD410u]

attribute [local irreducible] preD410u winD410u postD410u optProg in
private theorem divRowsOptU_cut
    (hA : ECDSAAdd.Entrant.Sym6Opt.optMeta trkD410u winD410u [] 0 0 0 0 = (1, 0, 0)) :
    ReadoutCut.CutM divRowsOptU divRowsRawU 1 := by
  rw [divRowsRawU_eq]
  unfold divRowsOptU
  exact ((ReadoutCut.CutM.refl _).app
    (((ReadoutCut.CutM.refl _).app (cutM_optProg _ _ 1 0 0 hA (by omega))).app (ReadoutCut.CutM.refl _))).cast (by omega)

private def entryTailPrefix_U4 : Program :=
  divRowsOptU ++ (archiveSeg450_U4 ++ archivePacketsExt24F) ++
    cutRowHighDiv_PC 62 47 450 465 90 3 ++ cutRowHighDiv_PC 47 32 465 480 93 3 ++
    cutRowHighDiv_PC 32 22 480 490 96 2 ++ cutRowHighDiv_PC 22 12 490 500 98 2 ++
    forwardLastExt24_PC

private theorem entryTailPrefix_UEC_eq :
    entryTailPrefix_UEC = divRowsRawU ++ (archiveSeg450Ext24Div_UEC ++ archivePacketsExt24F) ++
      cutRowHighDiv_PC 62 47 450 465 90 3 ++ cutRowHighDiv_PC 47 32 465 480 93 3 ++
      cutRowHighDiv_PC 32 22 480 490 96 2 ++ cutRowHighDiv_PC 22 12 490 500 98 2 ++
      forwardLastExt24_PC := by
  unfold entryTailPrefix_UEC divRowsRawU
  rfl

attribute [local irreducible] divRowsRawU divRowsOptU archiveSeg450_U4 in
private theorem entryTailPrefix_U4_cut
    (hArch : ECDSAAdd.Entrant.Sym6Opt.optMeta trkArch450_min div450Mid_compU [] 0 0 0 0 = (1, 0, 0))
    (hA : ECDSAAdd.Entrant.Sym6Opt.optMeta trkD410u winD410u [] 0 0 0 0 = (1, 0, 0)) :
    ReadoutCut.CutM entryTailPrefix_U4 entryTailPrefix_UEC 2 := by
  rw [entryTailPrefix_UEC_eq]
  unfold entryTailPrefix_U4
  exact (((((((divRowsOptU_cut hA).app ((archiveSeg450_U4_cut hArch).app (ReadoutCut.CutM.refl _))).app
    (ReadoutCut.CutM.refl _)).app (ReadoutCut.CutM.refl _)).app (ReadoutCut.CutM.refl _)).app
    (ReadoutCut.CutM.refl _)).app (ReadoutCut.CutM.refl _)).cast (by omega)

private def entryFieldHosted_U4 : Program :=
  StairSchedule.fieldRename
    (firstPacketQ1518 true ++ FourScratchWindow.clearProgram ++
      renameProgram Prefix1590.borrow entryTailPrefix_U4) ++
    setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename entryLowSuffix_Stack ++
    StairSchedule.hostedX ++ WindowFieldParity.setup

private theorem entryFieldHosted_UEC_eq :
    entryFieldHosted_UEC = StairSchedule.fieldRename
      (firstPacketQ1518 true ++ FourScratchWindow.clearProgram ++
        renameProgram Prefix1590.borrow entryTailPrefix_UEC) ++
      setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
      StairSchedule.fieldRename entryLowSuffix_Stack ++
      StairSchedule.hostedX ++ WindowFieldParity.setup := by
  unfold entryFieldHosted_UEC
  rfl

attribute [local irreducible] entryTailPrefix_U4 in
private theorem entryFieldHosted_U4_cut
    (hArch : ECDSAAdd.Entrant.Sym6Opt.optMeta trkArch450_min div450Mid_compU [] 0 0 0 0 = (1, 0, 0))
    (hA : ECDSAAdd.Entrant.Sym6Opt.optMeta trkD410u winD410u [] 0 0 0 0 = (1, 0, 0)) :
    ReadoutCut.CutM entryFieldHosted_U4 entryFieldHosted_UEC 2 := by
  rw [entryFieldHosted_UEC_eq]
  unfold entryFieldHosted_U4
  have h : ReadoutCut.CutM
      (StairSchedule.fieldRename (firstPacketQ1518 true ++ FourScratchWindow.clearProgram ++
        renameProgram Prefix1590.borrow entryTailPrefix_U4))
      (StairSchedule.fieldRename (firstPacketQ1518 true ++ FourScratchWindow.clearProgram ++
        renameProgram Prefix1590.borrow entryTailPrefix_UEC)) 2 :=
    cutM_fieldRename ((((ReadoutCut.CutM.refl _).app (ReadoutCut.CutM.refl _)).app
      ((entryTailPrefix_U4_cut hArch hA).rename _ (Equiv.injective _))).cast (by omega))
  exact ((((((h.app (ReadoutCut.CutM.refl _)).app (ReadoutCut.CutM.refl _)).app (ReadoutCut.CutM.refl _)).app
    (ReadoutCut.CutM.refl _)).app (ReadoutCut.CutM.refl _)).app (ReadoutCut.CutM.refl _)).cast (by omega)

private theorem hdom_entryFieldHosted_UEC :
    wires entryFieldHosted_UEC ⊆ StairSemanticFinal.callerDomain := by
  intro q hq
  have h3 : q ∈ wires entryFieldHosted_Codec450 := wires_entryFieldHosted_Z (entryFieldHosted_UEC_ref.wsub hq)
  have hds := divSites_Codec450
  unfold divRawCodec450 divHeadCodec450 N1Skel.divHeadOf at hds
  apply hds
  simp only [renameProgram_app_z, List.append_assoc, wires_append, Finset.mem_union]
  tauto

def divide_U4 : Program :=
  phasePlace walkTrue380F_UEC ++
    phasePlace firstPack380Tail_Z ++
    kernelPlace entryFieldHosted_U4 ++
    phasePlace reverseEnd ++
    phasePlace (walkFalse450Ext24R_UEC 55) ++
    phasePlace (renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base))

private theorem divide_UEC_eq :
    divide_UEC = phasePlace walkTrue380F_UEC ++
      phasePlace firstPack380Tail_Z ++
      kernelPlace entryFieldHosted_UEC ++
      phasePlace reverseEnd ++
      phasePlace (walkFalse450Ext24R_UEC 55) ++
      phasePlace (renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base)) := by
  unfold divide_UEC
  rfl

attribute [local irreducible] entryFieldHosted_U4 in
theorem divide_U4_cut_spec
    (hArch : ECDSAAdd.Entrant.Sym6Opt.optMeta trkArch450_min div450Mid_compU [] 0 0 0 0 = (1, 0, 0))
    (hA : ECDSAAdd.Entrant.Sym6Opt.optMeta trkD410u winD410u [] 0 0 0 0 = (1, 0, 0)) :
    ReadoutCut.CutM divide_U4 divide_UEC 2 := by
  rw [divide_UEC_eq]
  unfold divide_U4
  have hk : ReadoutCut.CutM (kernelPlace entryFieldHosted_U4) (kernelPlace entryFieldHosted_UEC) 2 :=
    cutM_kernelPlace (entryFieldHosted_U4_cut hArch hA) hdom_entryFieldHosted_UEC
  exact ((((((ReadoutCut.CutM.refl _).app (ReadoutCut.CutM.refl _)).app hk).app (ReadoutCut.CutM.refl _)).app
    (ReadoutCut.CutM.refl _)).app (ReadoutCut.CutM.refl _)).cast (by omega)

end ECDSAAdd.Entrant.CutsUEC2
