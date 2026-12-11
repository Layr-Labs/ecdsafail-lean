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
/-!
Derived from submission 49924f52's `ECDSAAdd/Submission/Entrant/Main.lean` (kaankolcu; Q = 1,518 N1 / W4_Q1518 stack),
licensed under the Apache License 2.0. Changed by terrapinelf (Dec 7, 2026) for kaankolcu's h31 e4/e5 frame
(`hE5 34 -> 31`, `hEnterE5 29 -> 26`, from his 7d2e9d93; the `_h31` objects are in `MainH31.lean`): the late450 rows,
walks and band/site facts of the N1 stack are re-pointed at the h31 pieces (h31 copies of MainW3's Late450 walk and
row definitions, suffix `_h31`), the 450 archive-row junction merge cancels 31 / 32 orient pairs instead of 28 / 29,
and the stack's cost certificate is restated for the cheaper pieces.
Ported ercumentyildirim's 786ace0d square package for jungjipdo's Toom-4 core from 8e2ce1db. `toom4U` takes kaankolcu's
1,005-wire pool `cleanPool1005` again (wires 5515 and 5655 added back), and the square and stack literals are
restated for the core on that pool: core 45,034 T, square 46,056 T, credit 2,448; bounds (2025265, 1514558, 1518,
72000000).
Three measurement-based cleanups in the Toom-4 core (decrement-bank borrows, the subtraction high borrow and the odd
leaf first carry) lower the core to 45,020 T and the square to 46,042 T, credit 2,462; bounds (2025251, 1514570, 1518, 72000000).
-/
set_option linter.constructorNameAsVariable false

-- ==== room: Main lines 29609..29629 ====
namespace ECDSAAdd.Entrant
end ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.W4_LateWalk480A
end ECDSAAdd.Entrant.W4_LateWalk480A
namespace ECDSAAdd.Entrant.W4_LateWalk480A.LateBarrelQ2
end ECDSAAdd.Entrant.W4_LateWalk480A.LateBarrelQ2
namespace ECDSAAdd.Entrant.W4_Q1524Cut450Hosted
end ECDSAAdd.Entrant.W4_Q1524Cut450Hosted
namespace ECDSAAdd.Entrant.W4_Hosted450Facts
end ECDSAAdd.Entrant.W4_Hosted450Facts
namespace ECDSAAdd.Entrant.W4_Bank450Hooks
end ECDSAAdd.Entrant.W4_Bank450Hooks
namespace ECDSAAdd.Entrant.W4_Bank450Stock
end ECDSAAdd.Entrant.W4_Bank450Stock
namespace ECDSAAdd.Entrant.W4_Stock450Record
end ECDSAAdd.Entrant.W4_Stock450Record
namespace ECDSAAdd.Entrant.W4_Stock450RoleGeometry
end ECDSAAdd.Entrant.W4_Stock450RoleGeometry
namespace ECDSAAdd.Entrant.W4_Stock450Clean
end ECDSAAdd.Entrant.W4_Stock450Clean
namespace ECDSAAdd.Entrant.W4_Stock450Hosted
end ECDSAAdd.Entrant.W4_Stock450Hosted
namespace ECDSAAdd.Entrant.W4_Stock450Matched
end ECDSAAdd.Entrant.W4_Stock450Matched
namespace ECDSAAdd.Entrant.W4_Stock450BankView
end ECDSAAdd.Entrant.W4_Stock450BankView
namespace ECDSAAdd.Entrant.W4_Stock450Tag
end ECDSAAdd.Entrant.W4_Stock450Tag
namespace ECDSAAdd.Entrant.W4_Bank450Stages
end ECDSAAdd.Entrant.W4_Bank450Stages
namespace ECDSAAdd.Entrant.W4_Bank450Held
end ECDSAAdd.Entrant.W4_Bank450Held
namespace ECDSAAdd.Entrant.W4_Bank450Boundary
end ECDSAAdd.Entrant.W4_Bank450Boundary
namespace ECDSAAdd.Entrant.W4_Bank450Replay
end ECDSAAdd.Entrant.W4_Bank450Replay
namespace ECDSAAdd.Entrant.W4_Bank450MaskedReplay
end ECDSAAdd.Entrant.W4_Bank450MaskedReplay
namespace ECDSAAdd.Entrant.W4_Stock450BankRun
end ECDSAAdd.Entrant.W4_Stock450BankRun
namespace ECDSAAdd.Entrant.W4_LateWalk480B
end ECDSAAdd.Entrant.W4_LateWalk480B
namespace ECDSAAdd.Entrant.W4_EarlyWalk25
end ECDSAAdd.Entrant.W4_EarlyWalk25
namespace ECDSAAdd.Entrant.W4_EarlyWalk25.EarlyBarrel
end ECDSAAdd.Entrant.W4_EarlyWalk25.EarlyBarrel
namespace ECDSAAdd.Entrant.W4_Shadow10Proofs
end ECDSAAdd.Entrant.W4_Shadow10Proofs
namespace ECDSAAdd.Entrant.W4_Shadow10Proofs.LateBarrelProof
end ECDSAAdd.Entrant.W4_Shadow10Proofs.LateBarrelProof
namespace ECDSAAdd.Entrant.W4_Shadow10Proofs.Omit18Proof
end ECDSAAdd.Entrant.W4_Shadow10Proofs.Omit18Proof
namespace ECDSAAdd.Entrant.W4_450Holes
end ECDSAAdd.Entrant.W4_450Holes
namespace ECDSAAdd.Entrant.W4_Paired450
end ECDSAAdd.Entrant.W4_Paired450
namespace ECDSAAdd.Entrant.W4_Bank450Join
end ECDSAAdd.Entrant.W4_Bank450Join
namespace ECDSAAdd.Entrant.W4_Archive450Cross
end ECDSAAdd.Entrant.W4_Archive450Cross
namespace ECDSAAdd.Entrant.W4_Archive450Transition
end ECDSAAdd.Entrant.W4_Archive450Transition
namespace ECDSAAdd.Entrant.W4_Archive450BankStep
end ECDSAAdd.Entrant.W4_Archive450BankStep
namespace ECDSAAdd.Entrant.W4_Archive450Pair
end ECDSAAdd.Entrant.W4_Archive450Pair
namespace ECDSAAdd.Entrant.W4_Core450E4
end ECDSAAdd.Entrant.W4_Core450E4
namespace ECDSAAdd.Entrant.W4_Core450E5
end ECDSAAdd.Entrant.W4_Core450E5
namespace ECDSAAdd.Entrant.W4_Core450Join
end ECDSAAdd.Entrant.W4_Core450Join
namespace ECDSAAdd.Entrant.W4_Core450Tick
end ECDSAAdd.Entrant.W4_Core450Tick
namespace ECDSAAdd.Entrant.W4_Core450Compare
end ECDSAAdd.Entrant.W4_Core450Compare
namespace ECDSAAdd.Entrant.W4_Core450StockSteps
end ECDSAAdd.Entrant.W4_Core450StockSteps
namespace ECDSAAdd.Entrant.W4_Core450Codec
end ECDSAAdd.Entrant.W4_Core450Codec
namespace ECDSAAdd.Entrant.W4_Archive450Span
end ECDSAAdd.Entrant.W4_Archive450Span
namespace ECDSAAdd.Entrant.W4_Bank450Parity
end ECDSAAdd.Entrant.W4_Bank450Parity
namespace ECDSAAdd.Entrant.W4_Archive450SignFit
end ECDSAAdd.Entrant.W4_Archive450SignFit
namespace ECDSAAdd.Entrant.W4_Division450SignState
end ECDSAAdd.Entrant.W4_Division450SignState
namespace ECDSAAdd.Entrant.W4_Packet85Codec
end ECDSAAdd.Entrant.W4_Packet85Codec
namespace ECDSAAdd.Entrant.W4_Packet85SignParity
end ECDSAAdd.Entrant.W4_Packet85SignParity
namespace ECDSAAdd.Entrant.W4_Packet85OpenSign
end ECDSAAdd.Entrant.W4_Packet85OpenSign
namespace ECDSAAdd.Entrant.W4_Packet85Seam
end ECDSAAdd.Entrant.W4_Packet85Seam
namespace ECDSAAdd.Entrant.W4_ArchiveSignMask
end ECDSAAdd.Entrant.W4_ArchiveSignMask
namespace ECDSAAdd.Entrant.W4_Extra450Transport
end ECDSAAdd.Entrant.W4_Extra450Transport
namespace ECDSAAdd.Entrant.W4_Packet85Storage
end ECDSAAdd.Entrant.W4_Packet85Storage
namespace ECDSAAdd.Entrant.W4_Stock450First
end ECDSAAdd.Entrant.W4_Stock450First
namespace ECDSAAdd.Entrant.W4_Division450BankInlet
end ECDSAAdd.Entrant.W4_Division450BankInlet
namespace ECDSAAdd.Entrant.W4_Core450Bridge
end ECDSAAdd.Entrant.W4_Core450Bridge
namespace ECDSAAdd.Entrant.W4_NativeBridge450
end ECDSAAdd.Entrant.W4_NativeBridge450
namespace ECDSAAdd.Entrant.W4_Native450Scope
end ECDSAAdd.Entrant.W4_Native450Scope
namespace ECDSAAdd.Entrant.W4_Bridge450RowShape
end ECDSAAdd.Entrant.W4_Bridge450RowShape
namespace ECDSAAdd.Entrant.W4_Lift450Prefix
end ECDSAAdd.Entrant.W4_Lift450Prefix
namespace ECDSAAdd.Entrant.W4_Stock450Shape
end ECDSAAdd.Entrant.W4_Stock450Shape
namespace ECDSAAdd.Entrant.W4_Compare450Full
end ECDSAAdd.Entrant.W4_Compare450Full
namespace ECDSAAdd.Entrant.W4_Archive450Prepare
end ECDSAAdd.Entrant.W4_Archive450Prepare
namespace ECDSAAdd.Entrant.W4_Archive450PrefixTransport
end ECDSAAdd.Entrant.W4_Archive450PrefixTransport
namespace ECDSAAdd.Entrant.W4_Stock450Retape
end ECDSAAdd.Entrant.W4_Stock450Retape
namespace ECDSAAdd.Entrant.W4_Stock450PlacedRetape
end ECDSAAdd.Entrant.W4_Stock450PlacedRetape
namespace ECDSAAdd.Entrant.W4_Archive450EncodedPrefix
end ECDSAAdd.Entrant.W4_Archive450EncodedPrefix
namespace ECDSAAdd.Entrant.W4_Rebound450Frame
end ECDSAAdd.Entrant.W4_Rebound450Frame
namespace ECDSAAdd.Entrant.W4_Rebound450Join
end ECDSAAdd.Entrant.W4_Rebound450Join
namespace ECDSAAdd.Entrant.W4_Walk450Replay
end ECDSAAdd.Entrant.W4_Walk450Replay
namespace ECDSAAdd.Entrant.W4_Carry450
end ECDSAAdd.Entrant.W4_Carry450
namespace ECDSAAdd.Entrant.W4_Continuation450
end ECDSAAdd.Entrant.W4_Continuation450
namespace ECDSAAdd.Entrant.W4_Stock451Clear
end ECDSAAdd.Entrant.W4_Stock451Clear
namespace ECDSAAdd.Entrant.W4_Outer450
end ECDSAAdd.Entrant.W4_Outer450
namespace ECDSAAdd.Entrant.W4_Outer450Reverse
end ECDSAAdd.Entrant.W4_Outer450Reverse
namespace ECDSAAdd.Entrant.W4_Division450Outer
end ECDSAAdd.Entrant.W4_Division450Outer
namespace ECDSAAdd.Entrant.W4_Field450Splits
end ECDSAAdd.Entrant.W4_Field450Splits
namespace ECDSAAdd.Entrant.W4_ActualDivision84
end ECDSAAdd.Entrant.W4_ActualDivision84
namespace ECDSAAdd.Entrant.W4_Bridge450InputSupport
end ECDSAAdd.Entrant.W4_Bridge450InputSupport
namespace ECDSAAdd.Entrant.W4_ActualBridge450Input
end ECDSAAdd.Entrant.W4_ActualBridge450Input
namespace ECDSAAdd.Entrant.W4_Division450Cut85
end ECDSAAdd.Entrant.W4_Division450Cut85
namespace ECDSAAdd.Entrant.W4_Actual450Native
end ECDSAAdd.Entrant.W4_Actual450Native
namespace ECDSAAdd.Entrant.W4_Stock450Admission
end ECDSAAdd.Entrant.W4_Stock450Admission
namespace ECDSAAdd.Entrant.W4_Actual450Admission
end ECDSAAdd.Entrant.W4_Actual450Admission
namespace ECDSAAdd.Entrant.W4_Actual450Packing
end ECDSAAdd.Entrant.W4_Actual450Packing
namespace ECDSAAdd.Entrant.W4_Actual450BeforeBanks
end ECDSAAdd.Entrant.W4_Actual450BeforeBanks
namespace ECDSAAdd.Entrant.W4_Actual450At90
end ECDSAAdd.Entrant.W4_Actual450At90
namespace ECDSAAdd.Entrant.W4_Stock450Tracking
end ECDSAAdd.Entrant.W4_Stock450Tracking
namespace ECDSAAdd.Entrant.W4_Actual450At90Tracked
end ECDSAAdd.Entrant.W4_Actual450At90Tracked
namespace ECDSAAdd.Entrant.W4_Archive450MaskReplay
end ECDSAAdd.Entrant.W4_Archive450MaskReplay
namespace ECDSAAdd.Entrant.W4_Cut90SignRestore
end ECDSAAdd.Entrant.W4_Cut90SignRestore
namespace ECDSAAdd.Entrant.W4_Segment450Clear
end ECDSAAdd.Entrant.W4_Segment450Clear
namespace ECDSAAdd.Entrant.W4_Suffix450ClearFast
end ECDSAAdd.Entrant.W4_Suffix450ClearFast
namespace ECDSAAdd.Entrant.W4_Upper450ParityReplay
end ECDSAAdd.Entrant.W4_Upper450ParityReplay
namespace ECDSAAdd.Entrant.W4_Upper450Division
end ECDSAAdd.Entrant.W4_Upper450Division
namespace ECDSAAdd.Entrant.W4_Terminal450Clear
end ECDSAAdd.Entrant.W4_Terminal450Clear
namespace ECDSAAdd.Entrant.W4_Actual450Late
end ECDSAAdd.Entrant.W4_Actual450Late
namespace ECDSAAdd.Entrant.W4_Actual450LateParity
end ECDSAAdd.Entrant.W4_Actual450LateParity
namespace ECDSAAdd.Entrant.W4_Final450Parity
end ECDSAAdd.Entrant.W4_Final450Parity
namespace ECDSAAdd.Entrant.W4_Actual450Multiplication
end ECDSAAdd.Entrant.W4_Actual450Multiplication
namespace ECDSAAdd.Entrant.W4_Reverse450Prefix
end ECDSAAdd.Entrant.W4_Reverse450Prefix
namespace ECDSAAdd.Entrant.W4_Closed450
end ECDSAAdd.Entrant.W4_Closed450
namespace ECDSAAdd.Entrant.W4_Actual450Head
end ECDSAAdd.Entrant.W4_Actual450Head
namespace ECDSAAdd.Entrant.W4_Hosted450Packets
end ECDSAAdd.Entrant.W4_Hosted450Packets
namespace ECDSAAdd.Entrant.W4_Hosted450Primitives
end ECDSAAdd.Entrant.W4_Hosted450Primitives
namespace ECDSAAdd.Entrant.W4_Hosted450Rows
end ECDSAAdd.Entrant.W4_Hosted450Rows
namespace ECDSAAdd.Entrant.W4_Hosted450CostBase
end ECDSAAdd.Entrant.W4_Hosted450CostBase
namespace ECDSAAdd.Entrant.W4_Hosted450LoanCosts
end ECDSAAdd.Entrant.W4_Hosted450LoanCosts
namespace ECDSAAdd.Entrant.W4_Hosted450PacketCosts
end ECDSAAdd.Entrant.W4_Hosted450PacketCosts
namespace ECDSAAdd.Entrant.W4_Hosted450CoreCosts
end ECDSAAdd.Entrant.W4_Hosted450CoreCosts
namespace ECDSAAdd.Entrant.W4_Hosted450StockCosts
end ECDSAAdd.Entrant.W4_Hosted450StockCosts
namespace ECDSAAdd.Entrant.W4_Hosted450RowCosts
end ECDSAAdd.Entrant.W4_Hosted450RowCosts
namespace ECDSAAdd.Entrant.W4_Swap450
end ECDSAAdd.Entrant.W4_Swap450
namespace ECDSAAdd.Entrant.W4_Stock450NativeStep
end ECDSAAdd.Entrant.W4_Stock450NativeStep
namespace ECDSAAdd.Entrant.W4_StockNative450
end ECDSAAdd.Entrant.W4_StockNative450
namespace ECDSAAdd.Entrant.W4_Opening450StockPair
end ECDSAAdd.Entrant.W4_Opening450StockPair
namespace ECDSAAdd.Entrant.W3_ContractsB3
end ECDSAAdd.Entrant.W3_ContractsB3
namespace ECDSAAdd.Entrant.W4_Mul450At10
end ECDSAAdd.Entrant.W4_Mul450At10
namespace ECDSAAdd.Entrant.W4_Upper450Reverse
end ECDSAAdd.Entrant.W4_Upper450Reverse
namespace ECDSAAdd.Entrant.W4_Reverse450UpperField
end ECDSAAdd.Entrant.W4_Reverse450UpperField
namespace ECDSAAdd.Entrant.W4_Reverse450To86
end ECDSAAdd.Entrant.W4_Reverse450To86
namespace ECDSAAdd.Entrant.W4_Mul450Join
end ECDSAAdd.Entrant.W4_Mul450Join
namespace ECDSAAdd.Entrant.W4_Reverse450Reference85
end ECDSAAdd.Entrant.W4_Reverse450Reference85
namespace ECDSAAdd.Entrant.W4_Mul450Return
end ECDSAAdd.Entrant.W4_Mul450Return
namespace ECDSAAdd.Entrant.W4_Mul450Cut20
end ECDSAAdd.Entrant.W4_Mul450Cut20
namespace ECDSAAdd.Entrant.W4_Mul450StageWord
end ECDSAAdd.Entrant.W4_Mul450StageWord
namespace ECDSAAdd.Entrant.W4_Mul450Row86
end ECDSAAdd.Entrant.W4_Mul450Row86
namespace ECDSAAdd.Entrant.W4_Mul450Inverse
end ECDSAAdd.Entrant.W4_Mul450Inverse
namespace ECDSAAdd.Entrant.W4_Mul450InvChain
end ECDSAAdd.Entrant.W4_Mul450InvChain
namespace ECDSAAdd.Entrant.W4_Mul450InvCore
end ECDSAAdd.Entrant.W4_Mul450InvCore
namespace ECDSAAdd.Entrant.W4_Mul450InvKey
end ECDSAAdd.Entrant.W4_Mul450InvKey
namespace ECDSAAdd.Entrant.W4_Mul450Final
end ECDSAAdd.Entrant.W4_Mul450Final
namespace ECDSAAdd.Entrant.W4_MulKernel450
end ECDSAAdd.Entrant.W4_MulKernel450
namespace ECDSAAdd.Entrant.W4_Sites450
end ECDSAAdd.Entrant.W4_Sites450
namespace ECDSAAdd.Entrant.W3_Assembly
end ECDSAAdd.Entrant.W3_Assembly
namespace ECDSAAdd.Entrant.W4_L12Twin450
end ECDSAAdd.Entrant.W4_L12Twin450
namespace ECDSAAdd.Entrant.W3_ContractsC
end ECDSAAdd.Entrant.W3_ContractsC
set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000

-- ===== h31 plain copies of MainW3 `W4_Q1518_Late450` (Q, Dec 7) =====
-- Same definitions as MainW3 l.27715-28040 with the h34 450 pieces replaced by their MainH31 `_h31`
-- versions (forward/reversePrefix450P, TailB3.coreL450FY/RY, TailB3.core450FY/RY, leaveXE5/unleaveXE5) and
-- every copied name suffixed `_h31`. h-independent pieces (packets, rebound banks, 380/410 cuts, portal/orient cuts)
-- are shared with MainW3.
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_Late450

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge W4_Q1518_Assembly

open private
  ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut.InteriorEdge.newR
  from ECDSAAdd.Submission.Entrant.MainM0

def mixedFalse450Ext24F_h31 : Program :=
  (Shadow20.MergeCut.interiorPrefixF false ++
    edgesPreMid.flatMap (fun e => e.newF ++ Shadow20.MergeCut.interiorBodyF false e.right)).flatten ++
  rebindShadow7Mid24 (midSpan24RawF false) ++
  ([Shadow7.routed ⟨6, by decide⟩ 1 14] ++
    edgesPostMid24To425.flatMap (fun e => e.newF ++ Shadow20.MergeCut.interiorBodyF false e.right) ++
    Shadow20.MergeCut_h31.forwardSuffix450P_h31).flatten

def mixedFalse450Ext24R_h31 : Program :=
  (Shadow20.MergeCut_h31.reversePrefix450P_h31 ++
    [Shadow15End.TickCut15E.unrouted15EHigh Shadow20.MixedWindow425.e3 1 14,
     Shadow15End.archiveRestoreP15E ⟨2, by decide⟩ false,
     Shadow20.MixedWindow.unpackW false 410 400] ++
    edgesPost67To425.reverse.flatMap (fun e => e.newR ++ Shadow20.MergeCut.interiorBodyR false e.left) ++
    edge67.newR ++ [StairPacket.TickCut.Hosted.unroutedHigh ⟨6, by decide⟩ 1 14]).flatten ++
  rebindShadow7Mid24 (midSpan24RawR_exact false) ++
  (Shadow20.MergeCut.interiorBodyR false (.short 1) ++
    edgesPreMid.reverse.flatMap (fun e => e.newR ++ Shadow20.MergeCut.interiorBodyR false e.left) ++
    Shadow20.MergeCut.interiorSuffixR).flatten

def walkFalse450Ext24F_h31 (tail : Nat) : Program :=
  renameProgram Stair44WalkMap.first (Rolling1588TickGap.forward false 1 15) ++
  renameProgram Stair44WalkMap.rest (Rolling1588TickGap.forward false 16 29 ++
    mixedFalse450Ext24F_h31 ++ Rolling1588TickGap.forward false 451 tail)

def walkFalse450Ext24R_h31 (tail : Nat) : Program :=
  renameProgram Stair44WalkMap.rest (Rolling1588.reverse false 451 tail ++
    mixedFalse450Ext24R_h31 ++ Rolling1588.reverse false 16 29) ++
  renameProgram Stair44WalkMap.first (Rolling1588.reverse false 1 15)

def archiveSeg450Ext24Div_V0_h31 : Program :=
  let cp := checkpointPrimitives
  let w := StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf 426)
  let f := History5.historyMap w 425
  renameProgram rowSwapPerm24C87
    (cp.unpack 87 ++ renameProgram TailB2.phiSeg87' TailB3_h31.core450FY_h31 ++ cp.orient 450 ++
      TailB2.ArchiveSeg88.loadP) ++
    move12_87_62 ++
    renameProgram (rowSwapPerm24 62) (cp.pack 62) ++
    renameProgram (MeasuredCodec5.label f) PackCutTrip.E138

def archiveSeg450Ext24Mul_V0_h31 : Program :=
  let cp := checkpointPrimitives
  let w := PackCutExitRows.segW 425
  let f := History5.historyMap w 425
  renameProgram (rowSwapPerm24 62) (cp.unpack 62) ++
    move12_62_87 ++
    renameProgram rowSwapPerm24C87
      (TailB2.ArchiveSeg88.restoreP ++ cp.orientR 450 ++
        renameProgram (MeasuredCodec5.label f) PackCutExit.D26 ++
        renameProgram TailB2.phiSeg87' TailB3_h31.core450RY_h31 ++ cp.pack 87)

def archiveRow450Ext24Div_V0_h31 : Program := archiveSeg450Ext24Div_V0_h31 ++ archivePacketsExt24F

def archiveRow450Ext24Mul_V0_h31 : Program := archivePacketsExt24R ++ archiveSeg450Ext24Mul_V0_h31

/-- h31 orient cuts for the C1 + C2 junction at tick 450 (the junction is kaankolcu's, ef719e7a; the h31 8-pair
    re-lift follows terrapinelf's `Junction450`; J, Dec 7). The e5 leave block now ends with the 8 pairs
    `MergeCut_h31.ps88 = (497..504, 817..824)` (h34: 5), so 3 more pairs per column cancel: every column of
    `orient 450` (3 x 62 gates, then the tail `CX 528 1752; measureX 528`) and of `orientR 450` (3 x 63 gates) keeps
    pairs 0..30. Division `.v1a`: 31 pairs dropped, tail kept. Cost (T, M, slots) = (30, 1, 96). -/
def orient450_cut31 : Program :=
  let o := checkpointPrimitives.orient 450
  o.take 31 ++ (o.drop 62).take 31 ++ (o.drop 124).take 31 ++ o.drop 186

/-- Division `.v1b` (`drop24 = true`): `orient450_cut31` without the tail. Cost (30, 0, 93). -/
def orient450_cut32 : Program :=
  let o := checkpointPrimitives.orient 450
  o.take 31 ++ (o.drop 62).take 31 ++ (o.drop 124).take 31

/-- Multiplication: `orientR 450` without its last 32 pairs per column (8 leave, 23 portal, `(528, 1752)`).
    Cost (30, 0, 93). -/
def orientR450_cut32 : Program :=
  let o := checkpointPrimitives.orientR 450
  o.take 31 ++ (o.drop 63).take 31 ++ (o.drop 126).take 31

def core450FY_Opt_h31 (drop24 : Bool) : Program :=
  let mid : Program := ((TailB3_h31.coreL450FY_h31.drop 2).take 7).flatten
  let parkP : Program := TailB3_h31.coreL450FY_h31[10]!
  Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e4 ++
    mid ++ Shadow20.MergeCut_h31.leaveXE5_h31 ++ parkP ++
    (if drop24 then portalInvC450_cut24 else portalInvC450_cut23)

def core450RY_Opt_h31 : Program :=
  let parkInvP : Program := TailB3_h31.coreL450RY_h31[1]!
  let mid : Program := ((TailB3_h31.coreL450RY_h31.drop 3).take 7).flatten
  portalC450_cut24 ++ parkInvP ++ Shadow20.MergeCut_h31.unleaveXE5_h31 ++ mid ++
    Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e4

def archiveSeg450Ext24Div_Opt_h31 (drop24 : Bool) : Program :=
  let cp := checkpointPrimitives
  let w := StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf 426)
  let f := History5.historyMap w 425
  unpack425BodyG0 ++
    renameProgram (rowSwapPerm24 87)
      (renameProgram TailB2.phiSeg87' (core450FY_Opt_h31 drop24) ++
        (if drop24 then orient450_cut32 else orient450_cut31) ++
        TailB2.ArchiveSeg88.loadP) ++
    move12_87_62 ++
    renameProgram (rowSwapPerm24 62) (cp.pack 62) ++
    renameProgram (MeasuredCodec5.label f) PackCutTrip.E138

def archiveSeg450Ext24Mul_Opt_h31 : Program :=
  let cp := checkpointPrimitives
  let w := PackCutExitRows.segW 425
  let f := History5.historyMap w 425
  renameProgram (rowSwapPerm24 62) (cp.unpack 62) ++
    move12_62_87 ++
    renameProgram (rowSwapPerm24 87)
      (TailB2.ArchiveSeg88.restoreP ++ orientR450_cut32 ++
        renameProgram (MeasuredCodec5.label f) PackCutExit.D26 ++
        renameProgram TailB2.phiSeg87' core450RY_Opt_h31) ++
    pack425BodyG0

def archiveRow450Ext24Div_Opt_h31 (drop24 : Bool) : Program := archiveSeg450Ext24Div_Opt_h31 drop24 ++ archivePacketsExt24F

def archiveRow450Ext24Mul_Opt_h31 : Program := archivePacketsExt24R ++ archiveSeg450Ext24Mul_Opt_h31

def entryTailPrefixQ1518_450_h31 (v : Variant) : Program :=
  group75SignExt24 true ++
    (match v with | .v0 => cutRow380Div | _ => cutRow380Div_Opt) ++
    (match v with | .v0 => cutRow410Div | _ => cutRow410Div_Opt) ++
    (match v with
     | .v0  => archiveRow450Ext24Div_V0_h31
     | .v1a => archiveRow450Ext24Div_Opt_h31 false
     | .v1b => archiveRow450Ext24Div_Opt_h31 true) ++
    cutRowHighDiv 62 47 450 465 90 3 ++
    cutRowHighDiv 47 32 465 480 93 3 ++
    cutRowHighDiv 32 22 480 490 96 2 ++
    cutRowHighDiv 22 12 490 500 98 2 ++
    forwardLastExt24

def entryFieldHostedQ1518_450_h31 (v : Variant) : Program :=
  StairSchedule.fieldRename
    (firstPacketQ1518 true ++ FourScratchWindow.clearProgram ++
      renameProgram Prefix1590.borrow (entryTailPrefixQ1518_450_h31 v)) ++
    WindowFieldParity.setup ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename entryLowSuffixQ1518 ++
    StairSchedule.hostedX ++ WindowFieldParity.setup

def exitHeadSuffixQ1518_450_h31 (v : Variant) : Program :=
  reverseLastExt24 ++
    cutRowHighMul 22 12 490 500 98 2 ++
    cutRowHighMul 32 22 480 490 96 2 ++
    cutRowHighMul 47 32 465 480 93 3 ++
    cutRowHighMul 62 47 450 465 90 3 ++
    (match v with | .v0 => archiveRow450Ext24Mul_V0_h31 | _ => archiveRow450Ext24Mul_Opt_h31) ++
    (match v with | .v0 => cutRow410Mul | _ => cutRow410Mul_Opt) ++
    (match v with | .v0 => cutRow380Mul | _ => cutRow380Mul_Opt) ++
    group75SignExt24 false

def exitFieldHostedQ1518_450_h31 (v : Variant) : Program :=
  WindowFieldParity.setup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename exitLowPrefixQ1518 ++
    WindowFieldParity.setup ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename
      (renameProgram Prefix1590.borrow (exitHeadSuffixQ1518_450_h31 v) ++
        FourScratchWindow.unprefix ++ firstPacketQ1518 false)

def divideQ1518_450_h31 (v : Variant) : Program :=
  phasePlace (match v with | .v0 => walkTrue380F | _ => walkTrue380F_Opt) ++
    phasePlace firstPack380Tail ++
    kernelPlace (entryFieldHostedQ1518_450_h31 v) ++
    phasePlace reverseEnd ++
    phasePlace (walkFalse450Ext24R_h31 55) ++
    phasePlace (renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base))

def multiplyQ1518_450_h31 (v : Variant) (k : Nat) : Program :=
  phasePlace (walkFalse450Ext24F_h31 54) ++
    phasePlace forwardEnd ++
    kernelPlace (exitFieldHostedQ1518_450_h31 v) ++
    phasePlace firstUnpack380Head ++
    phasePlace (match v with | .v0 => walkTrue380R | _ => walkTrue380R_Opt) ++
    exitX1518 k
end ECDSAAdd.Entrant.W4_Q1518_Late450
end
-- ===== end h31 plain copies =====

section
-- pasted module N1_Lits.lean

/-!
# `N1_Lits`: shared site masks for repeated whole-program scans (integrator, n1, 6 Dec 19:0xZ)

Several N+1 modules run a kernel `decide` of `allSites c P` over the SAME big concrete programs (`unpack380BodyG0`,
`pack/unpack410BodyG0`, `pack 87`, ...) with different predicates `c`. The kernel re-reduces `P` every time.

Each program is scanned ONCE (in its own module `N1_Scan*`, 20:0xZ split) against a bit-mask literal `N` of its sites:
`allSites (fun q => N.testBit q) P = true` (kernel `decide`; `Nat.testBit` is GMP-accelerated, and `List.all` runs as a
loop). `N` was computed offline and only has to be a superset. Every later check `allSites c P` then becomes a mask
scan, `(List.range B).all (fun q => !N.testBit q || c q)`, in which `c` is evaluated only on the bits of `N`.

No mask is BUILT in the kernel: a fold over ~10^4 sites would nest `Nat.lor` that deep.
-/


namespace ECDSAAdd.Entrant.N1Lits

open ECDSAAdd

theorem corrWs_eq : ∀ cs : List Correction, StairSiteAvoidance.corrWs cs = StairWireCheck.corrWs cs
  | [] => rfl
  | .Z t :: cs => by simp only [StairSiteAvoidance.corrWs, StairWireCheck.corrWs, corrWs_eq cs]
  | .CZ a b :: cs => by simp only [StairSiteAvoidance.corrWs, StairWireCheck.corrWs, corrWs_eq cs]

theorem instrWs_eq (i : Instr) : StairSiteAvoidance.instrWs i = StairWireCheck.instrWs i := by
  cases i <;> simp only [StairSiteAvoidance.instrWs, StairWireCheck.instrWs, corrWs_eq]

theorem lt_of_testBit {N B q : Nat} (hB : N < 2 ^ B) (h : N.testBit q = true) : q < B := by
  refine Nat.lt_of_not_le fun hq => ?_
  have hlt : N < 2 ^ q := Nat.lt_of_lt_of_le hB (Nat.pow_le_pow_right (by decide) hq)
  rw [Nat.testBit_lt_two_pow hlt] at h
  exact Bool.noConfusion h

theorem check_of_mask {c : Wire → Bool} {N B : Nat} (hB : N < 2 ^ B)
    (h : (List.range B).all (fun q => !N.testBit q || c q) = true) {q : Wire} (hq : N.testBit q = true) :
    c q = true := by
  have hm := List.all_eq_true.mp h q (List.mem_range.mpr (lt_of_testBit hB hq))
  rw [hq] at hm
  simpa using hm

/-- `StairWireCheck.allSites c P` from the one-time scan `hP` of `P` against the mask `N`. -/
theorem wc_allSites_of_mask {c : Wire → Bool} {P : Program} {N : Nat}
    (hP : StairWireCheck.allSites (fun q => N.testBit q) P = true) (B : Nat)
    (hB : N < 2 ^ B) (h : (List.range B).all (fun q => !N.testBit q || c q) = true) :
    StairWireCheck.allSites c P = true := by
  unfold StairWireCheck.allSites at hP ⊢
  refine List.all_eq_true.mpr fun i hi => List.all_eq_true.mpr fun q hq => ?_
  exact check_of_mask hB h (List.all_eq_true.mp (List.all_eq_true.mp hP i hi) q hq)

/-- `StairSiteAvoidance.allSites c P` from the same one-time scan (the two `instrWs` agree). -/
theorem sa_allSites_of_mask {c : Wire → Bool} {P : Program} {N : Nat}
    (hP : StairWireCheck.allSites (fun q => N.testBit q) P = true) (B : Nat)
    (hB : N < 2 ^ B) (h : (List.range B).all (fun q => !N.testBit q || c q) = true) :
    StairSiteAvoidance.allSites c P = true := by
  unfold StairWireCheck.allSites at hP
  unfold StairSiteAvoidance.allSites
  refine List.all_eq_true.mpr fun i hi => List.all_eq_true.mpr fun q hq => ?_
  rw [instrWs_eq] at hq
  exact check_of_mask hB h (List.all_eq_true.mp (List.all_eq_true.mp hP i hi) q hq)

/-- `l.all c` from the one-time scan of the wire list `l` against `N`. -/
theorem all_of_mask {c : Wire → Bool} {l : List Wire} {N : Nat} (hl : l.all (fun q => N.testBit q) = true)
    (B : Nat) (hB : N < 2 ^ B) (h : (List.range B).all (fun q => !N.testBit q || c q) = true) :
    l.all c = true :=
  List.all_eq_true.mpr fun q hq => check_of_mask hB h (List.all_eq_true.mp hl q hq)

/-- `w ∉ wires P` from the one-time scan of `P` and one bit of `N`. -/
theorem not_mem_wires_of_mask {P : Program} {N : Nat}
    (hP : StairWireCheck.allSites (fun q => N.testBit q) P = true) {w : Wire} (hw : N.testBit w = false) :
    w ∉ wires P := fun h => by
  have := StairWireCheck.allSites_sound _ P hP w h
  rw [hw] at this
  exact Bool.noConfusion this

/-- `w ∉ l` from the one-time scan of the list `l` and one bit of `N`. -/
theorem not_mem_of_mask {l : List Wire} {N : Nat} (hl : l.all (fun q => N.testBit q) = true) {w : Wire}
    (hw : N.testBit w = false) : w ∉ l := fun h => by
  have := List.all_eq_true.mp hl w h
  rw [hw] at this
  exact Bool.noConfusion this

section U380
open Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField StairPhysicalLayout StairSiteAvoidance StairConcreteAssembly StairPacket W4_Q1518_Walk380 W4_Q1518_ShadowBridge

/-- `decSites` with the `S` register cut to `B - 1`: `unpackDecOpt` never touches `S (B - 1)`. -/
def decSitesU (L : StairCodec.Layout) (B : Nat) : List Wire :=
  StairCodec.reg L.S (B - 1) ++ StairCodec.reg L.D B ++
  StairCodec.reg L.A (StairCodec.bitWidth B) ++
  [L.z, L.t] ++ (StairCodec.lowDecoder L B).sites ++ (StairCodec.highDecoder L B).sites

theorem u380_flatMap_wires {α : Type} (xs : List α) (f : α → Program) (q : Wire) :
    q ∈ wires (xs.flatMap f) ↔ ∃ x ∈ xs, q ∈ wires (f x) := by
  induction xs with
  | nil => simp [wires]
  | cons x xs ih =>
    simp only [List.flatMap_cons, wires_append, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨y, hy, hqy⟩)
      · exact ⟨x, Or.inl rfl, h⟩
      · exact ⟨y, Or.inr hy, hqy⟩
    · rintro ⟨y, rfl | hy, hqy⟩
      · exact Or.inl hqy
      · exact Or.inr ⟨y, hy, hqy⟩

theorem u380_decoderInit_sub (d : StairCodec.Decoder) (bits : List Wire) :
    wires (StairCodec.decoderInit d bits) ⊆ d.sites.toFinset := by
  have hxOn : ∀ (xs : List Wire), wires (xs.map Instr.X) ⊆ xs.toFinset := by
    intro xs; induction xs with
    | nil => simp [wires]
    | cons x xs ih =>
      intro q hq
      simp only [List.map_cons, wires, Instr.wires, Finset.mem_union, Finset.mem_singleton] at hq
      rcases hq with rfl | hq
      · simp
      · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (ih hq)))
  intro q hq
  have hm := List.mem_toFinset.mp (hxOn _ hq)
  exact List.mem_toFinset.mpr (List.mem_of_mem_filter hm)

/-- Generic support of `unpackDecOpt` (no program evaluation): `W4_Q1518_ShadowBridge.unpackDecOpt_wires_sub` with
    the `S` register cut to `B - 1`. -/
theorem unpackDecOpt_wires_subU (L : StairCodec.Layout) (B : Nat) (hB : 3 ≤ B) :
    wires (unpackDecOpt L B) ⊆ (decSitesU L B).toFinset := by
  have hlowS : ∀ q ∈ (StairCodec.lowDecoder L B).sites, q ∈ decSitesU L B := fun q hq => by
    simp only [decSitesU, List.mem_append]; exact Or.inl (Or.inr hq)
  have hhighS : ∀ q ∈ (StairCodec.highDecoder L B).sites, q ∈ decSitesU L B := fun q hq => by
    simp only [decSitesU, List.mem_append]; exact Or.inr hq
  have hA : ∀ q ∈ StairCodec.reg L.A (StairCodec.bitWidth B), q ∈ decSitesU L B := fun q hq => by
    simp only [decSitesU, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr hq)))
  have hS : ∀ q ∈ StairCodec.reg L.S (B - 1), q ∈ decSitesU L B := fun q hq => by
    simp only [decSitesU, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq))))
  have hD : ∀ q ∈ StairCodec.reg L.D B, q ∈ decSitesU L B := fun q hq => by
    simp only [decSitesU, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hq))))
  have hzD : L.z ∈ decSitesU L B :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  have htD : L.t ∈ decSitesU L B :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hlowB : ∀ q ∈ StairCodec.lowBits L B, q ∈ decSitesU L B := fun q hq =>
    hA q (by simpa only [StairCodec.lowBits] using List.mem_of_mem_take hq)
  have hhighB : ∀ q ∈ StairCodec.highBits L B, q ∈ decSitesU L B := fun q hq =>
    hA q (by simpa only [StairCodec.highBits] using List.mem_of_mem_drop hq)
  have houtL : ∀ k, StairCodec.outAt (StairCodec.lowDecoder L B) k L.z ∈ decSitesU L B := fun k => by
    by_cases hk : k < (StairCodec.lowDecoder L B).outputs.length
    · have hm : StairCodec.outAt (StairCodec.lowDecoder L B) k L.z ∈ (StairCodec.lowDecoder L B).outputs := by
        unfold StairCodec.outAt; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      rcases List.mem_append.mp ((StairCodec.oneHot_structural _ _).2.1 _ hm) with hb | hs
      · exact hlowB _ hb
      · exact hlowS _ hs
    · have : StairCodec.outAt (StairCodec.lowDecoder L B) k L.z = L.z := by
        unfold StairCodec.outAt; exact List.getD_eq_default _ _ (Nat.le_of_not_lt hk)
      rw [this]; exact hzD
  have houtH : ∀ k, StairCodec.outAt (StairCodec.highDecoder L B) k L.z ∈ decSitesU L B := fun k => by
    by_cases hk : k < (StairCodec.highDecoder L B).outputs.length
    · have hm : StairCodec.outAt (StairCodec.highDecoder L B) k L.z ∈ (StairCodec.highDecoder L B).outputs := by
        unfold StairCodec.outAt; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      rcases List.mem_append.mp ((StairCodec.oneHot_structural _ _).2.1 _ hm) with hb | hs
      · exact hhighB _ hb
      · exact hhighS _ hs
    · have : StairCodec.outAt (StairCodec.highDecoder L B) k L.z = L.z := by
        unfold StairCodec.outAt; exact List.getD_eq_default _ _ (Nat.le_of_not_lt hk)
      rw [this]; exact hzD
  have hld : wires (StairCodec.lowDecoder L B).program ⊆ (decSitesU L B).toFinset := fun q hq => by
    have hm := StairCodec.oneHot_program_support (StairCodec.lowBits L B) L.lowWork hq
    rcases List.mem_append.mp (List.mem_toFinset.mp hm) with ha | hw
    · exact List.mem_toFinset.mpr (hlowB q ha)
    · exact List.mem_toFinset.mpr (hlowS q hw)
  have hhd : wires (StairCodec.highProgram L B) ⊆ (decSitesU L B).toFinset := fun q hq => by
    have hm := StairCodec.oneHot_program_support (StairCodec.highBits L B) L.highWork (StairCodec.highProgram_wires L B hq)
    rcases List.mem_append.mp (List.mem_toFinset.mp hm) with ha | hw
    · exact List.mem_toFinset.mpr (hhighB q ha)
    · exact List.mem_toFinset.mpr (hhighS q hw)
  have hus : ∀ q ∈ StairCodec.unpackSweepSites L B, q ∈ decSitesU L B := by
    intro q hq
    simp only [StairCodec.unpackSweepSites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (((((h | h) | h) | (rfl | rfl)) | h) | h)
    · exact hA q h
    · exact hD q (StairCodec.reg_mem_mono L.D (B - 1) B (by omega) h)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have hi' := List.mem_range.mp hi
      exact hS _ (StairCodec.reg_mem L.S (B - 1) (i + 1) (by omega))
    · exact hzD
    · exact htD
    · exact hlowS q h
    · exact hhighS q h
  have hstep : ∀ j < B - 2, wires (unpackStepOpt L B j) ⊆ (decSitesU L B).toFinset := by
    intro j hj q hq
    have hht : (StairCodec.unpackStep L B j).tail = .CX L.t L.z :: (StairCodec.unpackStep L B j).tail.tail := rfl
    rw [unpackStepOpt, hht] at hq
    have hw := StairCodec.unpackCutFront_wires L B j _ _ hq
    rw [← StairCodec.unpackStep_cons] at hw
    simp only [Finset.mem_insert] at hw
    rcases hw with rfl | rfl | hw
    · exact List.mem_toFinset.mpr (houtL _)
    · exact List.mem_toFinset.mpr (houtL _)
    · exact List.mem_toFinset.mpr (hus q (List.mem_toFinset.mp (StairCodec.unpackStep_support_active L B j (by omega) hw)))
  have hlast : wires (StairCodec.unpackLastStep L B) ⊆ (decSitesU L B).toFinset := fun q hq =>
    List.mem_toFinset.mpr (hus q (List.mem_toFinset.mp (StairCodec.unpackStep_support_active L B (B - 2) (by omega)
      (StairCodec.unpackLastStep_wires L B hq))))
  have hcln : wires (unpackCleanupNoX L B) ⊆ (decSitesU L B).toFinset := by
    intro q hq
    unfold unpackCleanupNoX at hq
    simp only [wires_append, Finset.mem_union] at hq
    rcases hq with (h | h) | h
    · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at h
      subst h; exact List.mem_toFinset.mpr hzD
    · exact List.mem_toFinset.mpr (hlowS q (List.mem_toFinset.mp (u380_decoderInit_sub _ _ h)))
    · exact List.mem_toFinset.mpr (hhighS q (List.mem_toFinset.mp (u380_decoderInit_sub _ _ h)))
  intro q hq
  unfold unpackDecOpt unpackDecOptWithHigh unpackSweepPrefixOptWithHigh at hq
  simp only [wires_append, Finset.mem_union] at hq
  rcases hq with (((((h | h) | h) | h) | h) | h)
  · exact hld h
  · exact hhd h
  · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact List.mem_toFinset.mpr (houtH 0)
    · exact List.mem_toFinset.mpr (houtL 0)
    · exact List.mem_toFinset.mpr hzD
  · rw [u380_flatMap_wires] at h
    obtain ⟨j, hj, hqj⟩ := h
    exact hstep j (List.mem_range.mp hj) hqj
  · exact hlast h
  · exact hcln h

end U380

section P410
open Arithmetic StairPhysicalLayout StairConcreteAssembly StairPacket W4_Q1518_Walk380 W4_Q1518_ShadowBridge

/-- `packStep L B j` reads `L.S` only at `B - 2 - j` (and only for `j < B - 2`). -/
theorem packStep_S_irrel (L : StairCodec.Layout) (B j : Nat) (S' : Nat → Wire)
    (h : j < B - 2 → S' (B - 2 - j) = L.S (B - 2 - j)) :
    StairCodec.packStep { L with S := S' } B j = StairCodec.packStep L B j := by
  cases L with
  | mk S D A C z t lw hw =>
    simp only at h
    unfold StairCodec.packStep
    by_cases hj : j < B - 2
    · simp only [hj, ↓reduceIte, h hj]
      rfl
    · simp only [hj, ↓reduceIte]
      rfl

/-- `packDec L B` reads `L.S` only at `1 .. B - 2`: it never touches `S 0` or `S (B - 1)`. -/
theorem packDec_S_irrel (L : StairCodec.Layout) (B : Nat) (S' : Nat → Wire)
    (h : ∀ i, 1 ≤ i → i ≤ B - 2 → S' i = L.S i) :
    packDec { L with S := S' } B = packDec L B := by
  have hstep : StairCodec.packStep { L with S := S' } B = StairCodec.packStep L B :=
    funext fun j => packStep_S_irrel L B j S' (fun hj => h _ (by omega) (by omega))
  unfold packDec StairCodec.packFirstStep
  rw [hstep]
  rfl

end P410

end ECDSAAdd.Entrant.N1Lits
end

section
-- pasted module N1_ScanU380.lean

/-! # `N1_ScanU380`: one shared kernel scan for the literal pass (integrator n1, 6 Dec 20:0xZ).
Split out of `N1_Lits` so that a module moved to another replay task drags only the scans it uses. The names stay in
namespace `N1Lits`. -/


namespace ECDSAAdd.Entrant.N1Lits

open ECDSAAdd

/-- Site mask of `W4_Q1518_ShadowBridge.unpack380BodyG0` (1813 bits). -/
def NU380 : Nat :=
  377616046155208946379624604033889383739317258498281515422734438463495323414787969767170516108353983121264069954753092509347864843643641972971312132396739881311071809245836375148737121864045549891222217240528244837382815120419428957446352383831436875332574374026462762364911026873177698929872164070742883141558060359951161083728147546141598192856670427027644909135018406836132828327714812154113577137820949475761461196606859732417056781031870316274049983726257720932307634524264873009417640480752684229712316579264227604353422587420482164760772608

theorem bndU380 : NU380 < 2 ^ 1813 := by decide +kernel

set_option maxHeartbeats 0 in
theorem scanU380 : StairWireCheck.allSites (fun q => NU380.testBit q) W4_Q1518_ShadowBridge.unpack380BodyG0 = true := by
  have h1 : StairWireCheck.allSites (fun q => NU380.testBit q) W4_Q1518_Walk380.unrelocate132 = true := by
    decide +kernel
  have h2 : StairWireCheck.allSites (fun q => NU380.testBit q)
      (W4_ShadowCodec.constGeToggle W4_Q1518_Walk380.layout380Aligned 132 73
        W4_Q1518_ShadowBridge.flagF380 W4_Q1518_ShadowBridge.flagU380) = true := by
    decide +kernel
  have h3s : (decSitesU W4_Q1518_ShadowBridge.codecLayout380 132).all (fun q => NU380.testBit q) = true := by
    decide +kernel
  have h4 : StairWireCheck.allSites (fun q => NU380.testBit q)
      (W4_ShadowCodecBridge.shadowUnpackPostG0 W4_Q1518_Walk380.layout380Aligned 132 73
        W4_Q1518_ShadowBridge.flagU380 W4_Q1518_ShadowBridge.flagN380) = true := by
    decide +kernel
  have h3 : StairWireCheck.allSites (fun q => NU380.testBit q)
      (W4_Q1518_ShadowBridge.unpackDecOpt W4_Q1518_ShadowBridge.codecLayout380 132) = true := by
    refine List.all_eq_true.mpr fun i hi => List.all_eq_true.mpr fun q hq => ?_
    exact List.all_eq_true.mp h3s q (List.mem_toFinset.mp (unpackDecOpt_wires_subU _ 132 (by decide)
      ((StairWireCheck.mem_wires q _).mpr ⟨i, hi, hq⟩)))
  unfold W4_Q1518_ShadowBridge.unpack380BodyG0
  simp only [StairWireCheck.allSites, List.all_append, Bool.and_eq_true] at *
  exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

end ECDSAAdd.Entrant.N1Lits
end

section
-- pasted module N1_ScanP410.lean

/-! # `N1_ScanP410`: one shared kernel scan for the literal pass (integrator n1, 6 Dec 20:0xZ).
Split out of `N1_Lits` so that a module moved to another replay task drags only the scans it uses. The names stay in
namespace `N1Lits`. -/


namespace ECDSAAdd.Entrant.N1Lits

open ECDSAAdd

/-- Site mask of `W4_Q1518_ShadowBridge.pack410BodyG0` (1813 bits). -/
def NP410 : Nat :=
  377616046155208946379624604033947099209502384162990959615871380560061323936685000163749281365353317609119571433405267852664515487342831481966437654889430928773214300057758155750742679633947610287690279909176196312825384863419306094741843660699646611832753881768969823250955545110924592512076076527723503823726388479061794717977892878589099622096420286383316679588610940174602345959159205983344080990571855952856562725152175550945490243181680781212701346662471201234167430465731371618314690781398120204000955309357218120745573968490325530952859648

theorem bndP410 : NP410 < 2 ^ 1813 := by decide +kernel

set_option maxHeartbeats 0 in
theorem scanP410 : StairWireCheck.allSites (fun q => NP410.testBit q) W4_Q1518_ShadowBridge.pack410BodyG0 = true := by
  have h1 : StairWireCheck.allSites (fun q => NP410.testBit q)
      (W4_Q1518_ShadowBridge.shadowPack0bPreG0 W4_Q1518_Walk380.layout410Aligned 102 58
        W4_Q1518_ShadowBridge.flagF410 W4_Q1518_ShadowBridge.flagU410 W4_Q1518_ShadowBridge.flagN410) = true := by
    decide +kernel
  have h3 : StairWireCheck.allSites (fun q => NP410.testBit q)
      (W4_ShadowCodecBridge.constGeUncond W4_Q1518_Walk380.layout410Aligned 102 58
        W4_Q1518_ShadowBridge.flagU410) = true := by
    decide +kernel
  have h4 : StairWireCheck.allSites (fun q => NP410.testBit q) W4_Q1518_Walk380.relocate102 = true := by
    decide +kernel
  have hnd : (W4_Q1518_ShadowBridge.decSites { W4_Q1518_ShadowBridge.codecLayout410 with S := fun i => if i = 101 then 1570 else W4_Q1518_ShadowBridge.codecLayout410.S i } 102).Nodup :=
    PeakNodup.nodup_of_mask _ (by decide +kernel)
  have hall : (W4_Q1518_ShadowBridge.decSites { W4_Q1518_ShadowBridge.codecLayout410 with S := fun i => if i = 101 then 1570 else W4_Q1518_ShadowBridge.codecLayout410.S i } 102).all
      (fun q => NP410.testBit q) = true := by
    decide +kernel
  have h2 : StairWireCheck.allSites (fun q => NP410.testBit q)
      (W4_Q1518_ShadowBridge.packDec W4_Q1518_ShadowBridge.codecLayout410 102) = true := by
    refine List.all_eq_true.mpr fun i hi => List.all_eq_true.mpr fun q hq => ?_
    have hw : q ∈ wires (W4_Q1518_ShadowBridge.packDec W4_Q1518_ShadowBridge.codecLayout410 102) :=
      (StairWireCheck.mem_wires q _).mpr ⟨i, hi, hq⟩
    rw [← packDec_S_irrel _ _ (fun i => if i = 101 then 1570 else W4_Q1518_ShadowBridge.codecLayout410.S i)
      (fun i _ h2 => if_neg (by omega))] at hw
    exact List.all_eq_true.mp hall q (List.mem_toFinset.mp (W4_Q1518_ShadowBridge.packDec_wires_sub _ 102 (by decide) hnd hw))
  unfold W4_Q1518_ShadowBridge.pack410BodyG0
  simp only [StairWireCheck.allSites, List.all_append, Bool.and_eq_true] at *
  exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

end ECDSAAdd.Entrant.N1Lits
end

section
-- pasted module N1_ScanU410.lean

/-! # `N1_ScanU410`: one shared kernel scan for the literal pass (integrator n1, 6 Dec 20:0xZ).
Split out of `N1_Lits` so that a module moved to another replay task drags only the scans it uses. The names stay in
namespace `N1Lits`. -/


namespace ECDSAAdd.Entrant.N1Lits

open ECDSAAdd

/-- Site mask of `W4_Q1518_ShadowBridge.unpack410BodyG0` (1813 bits). -/
def NU410 : Nat :=
  377616046155208946379624604033947099209502384162990959615871380560061323936685000163749281365353317609119571433405267852664515487342831481966437654889430928773214300057758155750742679633947610287690279909176196312825384863419306094741843660699646611832753881768969823250955545110924592512076076527723503823726388479061794717977892878589099622096420286383316679588610940174602345959159205983344080990571855952856562725152175550945490243181680781212701346662471201234167430465731371618314690781398120204000955309357218120745573968490325530952859648

theorem bndU410 : NU410 < 2 ^ 1813 := by decide +kernel

set_option maxHeartbeats 0 in
theorem scanU410 : StairWireCheck.allSites (fun q => NU410.testBit q) W4_Q1518_ShadowBridge.unpack410BodyG0 = true := by
  have h1 : StairWireCheck.allSites (fun q => NU410.testBit q) W4_Q1518_Walk380.unrelocate102 = true := by
    decide +kernel
  have h2 : StairWireCheck.allSites (fun q => NU410.testBit q)
      (W4_ShadowCodecBridge.constGeUncond W4_Q1518_Walk380.layout410Aligned 102 58
        W4_Q1518_ShadowBridge.flagU410) = true := by
    decide +kernel
  have h3s : (decSitesU W4_Q1518_ShadowBridge.codecLayout410 102).all (fun q => NU410.testBit q) = true := by
    decide +kernel
  have h4 : StairWireCheck.allSites (fun q => NU410.testBit q)
      (W4_ShadowCodecBridge.shadowUnpack0bPostG0 W4_Q1518_Walk380.layout410Aligned 102 58
        W4_Q1518_ShadowBridge.flagF410 W4_Q1518_ShadowBridge.flagU410 W4_Q1518_ShadowBridge.flagN410) = true := by
    decide +kernel
  have h3 : StairWireCheck.allSites (fun q => NU410.testBit q)
      (W4_Q1518_ShadowBridge.unpackDecOpt W4_Q1518_ShadowBridge.codecLayout410 102) = true := by
    refine List.all_eq_true.mpr fun i hi => List.all_eq_true.mpr fun q hq => ?_
    exact List.all_eq_true.mp h3s q (List.mem_toFinset.mp (unpackDecOpt_wires_subU _ 102 (by decide)
      ((StairWireCheck.mem_wires q _).mpr ⟨i, hi, hq⟩)))
  unfold W4_Q1518_ShadowBridge.unpack410BodyG0
  simp only [StairWireCheck.allSites, List.all_append, Bool.and_eq_true] at *
  exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

end ECDSAAdd.Entrant.N1Lits
end

section
-- pasted module N1_ScanPk87.lean

/-! # `N1_ScanPk87`: one shared kernel scan for the literal pass (integrator n1, 6 Dec 20:0xZ).
Split out of `N1_Lits` so that a module moved to another replay task drags only the scans it uses. The names stay in
namespace `N1Lits`. -/


namespace ECDSAAdd.Entrant.N1Lits

open ECDSAAdd

/-- Site mask of `StairPhysicalPrimitives.pack 87` (2426 bits). -/
def NPk87 : Nat :=
  9948084948989955582843722883544859848095646805691482918475146529530722608824741258024603265498029502586824841868917310691143746717537982821397849369494618533445238233522085197121642777579913273960145210791761631373223345821802128483038334930205248395575982608375073356361540403910267693514978083524184837680444585825770827839050063960569120988645199554605066066151013366934492820473085278662893173329483246865958316432480020618669527297331990025404340273613928636162793993409718627828917165466756252539088242326491352074814318721322872789612284882090663293945909994546669973129916771058428916451845040050869788852313310676732353658691891906920673392719619689282648784216308387273932218942183262636800608122061126067818735501049856

theorem bndPk87 : NPk87 < 2 ^ 2426 := by decide +kernel

set_option maxHeartbeats 0 in
theorem scanPk87 : StairWireCheck.allSites (fun q => NPk87.testBit q) (StairPhysicalPrimitives.pack 87) = true := by
  have hD : (StairCodec.declaredSites (StairPhysicalLayout.physicalLayout 87) 87).all
      (fun q => NPk87.testBit q) = true := by
    decide +kernel
  have hU : StairWireCheck.allSites (fun q => NPk87.testBit q)
      (StairPhysicalPrimitives.signExt 87 ++ StairPhysicalLayout.relocate 87) = true := by
    decide +kernel
  have hgen : ∀ (P Q R : Program) (S : List Wire) (f : Wire → Bool),
      StairWireCheck.allSites f (P ++ R) = true →
      wires Q ⊆ S.toFinset →
      S.all f = true →
      StairWireCheck.allSites f (P ++ Q ++ R) = true := by
    intro P Q R S f hPR hQS hS
    refine List.all_eq_true.mpr fun i hi => List.all_eq_true.mpr fun q hq => ?_
    have hw : q ∈ wires (P ++ Q ++ R) := (StairWireCheck.mem_wires q (P ++ Q ++ R)).mpr ⟨i, hi, hq⟩
    rw [wires_append, wires_append, Finset.mem_union, Finset.mem_union] at hw
    rcases hw with (hP | hQ) | hR
    · exact StairWireCheck.allSites_sound _ _ hPR q (by rw [wires_append]; exact Finset.mem_union_left _ hP)
    · exact List.all_eq_true.mp hS q (List.mem_toFinset.mp (hQS hQ))
    · exact StairWireCheck.allSites_sound _ _ hPR q (by rw [wires_append]; exact Finset.mem_union_right _ hR)
  have heq : ∀ B, StairPhysicalPrimitives.pack B =
      StairPhysicalPrimitives.signExt B ++
        StairCodec.pack (StairPhysicalLayout.physicalLayout B) B ++
        StairPhysicalLayout.relocate B := fun _ => rfl
  rw [heq 87]
  exact hgen (StairPhysicalPrimitives.signExt 87)
    (StairCodec.pack (StairPhysicalLayout.physicalLayout 87) 87)
    (StairPhysicalLayout.relocate 87)
    (StairCodec.declaredSites (StairPhysicalLayout.physicalLayout 87) 87)
    (fun q => NPk87.testBit q)
    hU (StairCodec.pack_support (StairPhysicalLayout.physicalLayout 87) 87 (by decide)) hD

end ECDSAAdd.Entrant.N1Lits
end

section
-- pasted module N1_ScanFT.lean

/-! # `N1_ScanFT`: one shared kernel scan for the literal pass (integrator n1, 6 Dec 20:0xZ).
Split out of `N1_Lits` so that a module moved to another replay task drags only the scans it uses. The names stay in
namespace `N1Lits`. -/


namespace ECDSAAdd.Entrant.N1Lits

open ECDSAAdd

/-- Site mask of `W4_Q1518_Assembly.firstPack380Tail` (1813 bits). -/
def NFT : Nat :=
  377616046155208946379624604033889383739317258498281515422734438463495323414787969767170516108353983121264069954753092509347864843643641972971312132396739881311071809245836375148737121864045549891222217240528244837382815120419428957446352383831436875332574374026462762615299575631788016184208435194239718514649951269683149863140586701678408227975612630107013796183110572317113006037987101209280141846212744211871172807032400072284889091898007204435161797825421723378156018653156564946478229363034318529615354503341496242284660498523622151202799616

theorem bndFT : NFT < 2 ^ 1813 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem scanFT : StairWireCheck.allSites (fun q => NFT.testBit q) W4_Q1518_Assembly.firstPack380Tail = true := by
  have hB : StairWireCheck.allSites (fun q => NFT.testBit q) W4_Q1518_ShadowBridge.phaseBMove132Full = true := by
    decide +kernel
  have h1 : StairWireCheck.allSites (fun q => NFT.testBit (StairPhysicalLayout.phaseRelabel q))
      (W4_Q1518_ShadowBridge.shadowPackPreG0 W4_Q1518_Walk380.layout380Aligned 132 73
        W4_Q1518_ShadowBridge.flagU380 W4_Q1518_ShadowBridge.flagN380) = true := by
    decide +kernel
  have h3 : StairWireCheck.allSites (fun q => NFT.testBit (StairPhysicalLayout.phaseRelabel q))
      (W4_ShadowCodec.constGeToggle W4_Q1518_Walk380.layout380Aligned 132 73
        W4_Q1518_ShadowBridge.flagF380 W4_Q1518_ShadowBridge.flagU380) = true := by
    decide +kernel
  have h4 : StairWireCheck.allSites (fun q => NFT.testBit (StairPhysicalLayout.phaseRelabel q))
      W4_Q1518_Walk380.relocate132 = true := by
    decide +kernel
  have hnd : (W4_Q1518_ShadowBridge.decSites { W4_Q1518_ShadowBridge.codecLayout380 with S := fun i => if i = 131 then 786 else W4_Q1518_ShadowBridge.codecLayout380.S i } 132).Nodup :=
    PeakNodup.nodup_of_mask _ (by decide +kernel)
  have hall : (W4_Q1518_ShadowBridge.decSites { W4_Q1518_ShadowBridge.codecLayout380 with S := fun i => if i = 131 then 786 else W4_Q1518_ShadowBridge.codecLayout380.S i } 132).all
      (fun q => NFT.testBit (StairPhysicalLayout.phaseRelabel q)) = true := by
    decide +kernel
  have h2 : StairWireCheck.allSites (fun q => NFT.testBit (StairPhysicalLayout.phaseRelabel q))
      (W4_Q1518_ShadowBridge.packDec W4_Q1518_ShadowBridge.codecLayout380 132) = true := by
    refine List.all_eq_true.mpr fun i hi => List.all_eq_true.mpr fun q hq => ?_
    have hw : q ∈ wires (W4_Q1518_ShadowBridge.packDec W4_Q1518_ShadowBridge.codecLayout380 132) :=
      (StairWireCheck.mem_wires q _).mpr ⟨i, hi, hq⟩
    rw [← packDec_S_irrel _ _ (fun i => if i = 131 then 786 else W4_Q1518_ShadowBridge.codecLayout380.S i)
      (fun i _ h2 => if_neg (by omega))] at hw
    exact List.all_eq_true.mp hall q (List.mem_toFinset.mp (W4_Q1518_ShadowBridge.packDec_wires_sub _ 132 (by decide) hnd hw))
  have hR : StairWireCheck.allSites (fun q => NFT.testBit (StairPhysicalLayout.phaseRelabel q))
      W4_Q1518_ShadowBridge.pack380BodyG0 = true := by
    unfold W4_Q1518_ShadowBridge.pack380BodyG0
    simp only [StairWireCheck.allSites, List.all_append, Bool.and_eq_true] at *
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  refine List.all_eq_true.mpr fun i hi => List.all_eq_true.mpr fun q hq => ?_
  have hw : q ∈ wires W4_Q1518_Assembly.firstPack380Tail := (StairWireCheck.mem_wires q _).mpr ⟨i, hi, hq⟩
  rw [W4_Q1518_Assembly.firstPack380Tail, wires_append, Finset.mem_union, renameProgram_support,
    Finset.mem_image] at hw
  rcases hw with hw | ⟨v, hv, rfl⟩
  · exact StairWireCheck.allSites_sound _ _ hB _ hw
  · exact StairWireCheck.allSites_sound _ _ hR v hv

end ECDSAAdd.Entrant.N1Lits
end

section
-- pasted module N1_ScanS81.lean

/-! # `N1_ScanS81`: one shared kernel scan for the literal pass (integrator n1, 6 Dec 20:0xZ).
Split out of `N1_Lits` so that a module moved to another replay task drags only the scans it uses. The names stay in
namespace `N1Lits`. -/


namespace ECDSAAdd.Entrant.N1Lits

open ECDSAAdd

/-- Site mask of `W4_Q1518_Walk380.signPayUpTo 81` (1812 bits). -/
def NS81 : Nat :=
  207688825385364920508793532218670904565226311223014174591983496406812403022903085910558288155731444512688771356240885665392461861402745019811944768458242344694864852531744221615543386479816098760314084693745628611396411552015300014606037265652804475599149079571338822983399278146073958770713328802250043061351922430003259002968541324906849852429044188170182231893822225204881478842215042849834332864547210122756708754443379699232880235455998129590956501360882704026705378927441860349867846297085128804448916573160791054770558296341848645894668288

theorem bndS81 : NS81 < 2 ^ 1812 := by decide +kernel

set_option maxHeartbeats 0 in
theorem scanS81 : (W4_Q1518_Walk380.signPayUpTo 81).all (fun q => NS81.testBit q) = true := by
  have hraw : W4_Q1518_Walk380.signPayUpTo 81 = (List.range' 1 81).flatMap W3_ContractsB3a.rawPkSitesOf :=
    List.flatMap_congr (fun j hj => by
      have h := List.mem_range'_1.mp hj
      unfold W4_Q1518_Walk380.signPkSitesOf
      rw [if_pos (show j ≤ 84 by omega)]
      exact W3_ContractsB3a.pkSitesOf_eq_raw j h.1 (by omega))
  rw [hraw]
  decide +kernel

end ECDSAAdd.Entrant.N1Lits
end

section
-- pasted module W4_N1_Cuts404.lean

/-!
# N+1 cuts: Fredkin² = I at 380 and 410 (Breakthrough B), −28 T each direction

`State.basis` is an `abbrev`. Every cancellation is a `MergeCut.Eqv` / `Rel` built by
`List.append_assoc` from `cs_sq` (one controlled swap run twice) and a commute past a
short neighbour. Nothing here is `rfl` or `decide` of a whole head, of `leaveP15E`, or
of `orient 450`.

Breakthrough A is not a gate-list identity (codec `pack425BodyG0` versus stock `pack 87`).
Breakthrough C is not the same gate list under `phiSeg87'` or `rowSwapPerm24 87`.
The 24th-pair `measureX 528` is not the inverse of `fE 465 [(528, 848)]`; V1b's extra
−1 T is not claimed. The exported `Rel`s are the B-only ones (`k = 14` per site, `k = 28`
on a head that changes the 380 walk and the 380 row and keeps the VA archive).
-/

set_option maxRecDepth 4096
set_option allowUnsafeReducibility true

open private ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut.InteriorEdge.newR
  from ECDSAAdd.Submission.Entrant.MainM0

namespace ECDSAAdd.Entrant.N1Cuts404

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField Baselines ControlledPointLayout CompressedPointDialog StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer StairConcreteAssembly StairPacket StairPacket.Partial StairPacket.GateMirror StairPacket.Shadow15End StairPacket.Shadow20 StairPacket.Shadow20.MergeCut StairPacket.Shadow20.MixedWindow StairPacket.Shadow20.MixedWindow425 StairPacket.Shadow20.MixedFredCut425 W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge W4_Q1518_Assembly W4_Q1518_Late450 W3_Assembly Rolling1588Lifetime StairSchedule Prefix1590 HostOB5 ECDSAAdd.Entrant.W4_ShadowCodec

/-! ## One controlled swap, squared -/

/-- `cs c a b`, run twice, is the identity. Phase is untouched and the basis swap is an involution. -/
theorem cs_sq (c a b : Wire) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    Eqv (cs c a b ++ cs c a b) [] := by
  intro m s
  simp only [run_append, cs_measure, List.take_zero, List.drop_zero]
  rw [cs_run c a b hca hcb hab, cs_run c a b hca hcb hab]
  apply State.extensionality
  · rfl
  · funext q
    have e1 := hca.symm
    have e2 := hcb.symm
    have e3 := hab.symm
    by_cases hc : s.basis c
    · by_cases hqa : q = a
      · subst hqa
        simp [run, hc, hca, hcb, hab, e1, e2, e3]
      · by_cases hqb : q = b
        · subst hqb
          simp [run, hc, hca, hcb, hab, e1, e2, e3, hqa]
        · simp [run, hc, hca, hcb, hqa, hqb]
    · simp [run, hc, hca, hcb]

theorem fE_one (c a b : Wire) : fE c [(a, b)] = cs c b a := by
  simp [fE, cs]

theorem fE_sq1 (c a b : Wire) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    Eqv (fE c [(a, b)] ++ fE c [(a, b)]) [] := by
  simp only [fE_one]
  exact cs_sq c b a hcb hca (Ne.symm hab)

theorem eqv_square {A B : Program} (hA : Eqv (A ++ A) []) (hB : Eqv (B ++ B) [])
    (hBA : Eqv (B ++ A) (A ++ B)) (gA : GateOnly A) (gB : GateOnly B) :
    Eqv ((A ++ B) ++ (A ++ B)) [] := by
  have gBA : GateOnly (B ++ A) := (gate_app).2 ⟨gB, gA⟩
  have gAB : GateOnly (A ++ B) := (gate_app).2 ⟨gA, gB⟩
  have gAA : GateOnly (A ++ A) := (gate_app).2 ⟨gA, gA⟩
  have gnil : GateOnly [] := by intro i hi; simp at hi
  rw [show (A ++ B) ++ (A ++ B) = A ++ ((B ++ A) ++ B) by simp [List.append_assoc]]
  apply Eqv.trans (Eqv.appR (Eqv.appL hBA gBA gAB))
  rw [show A ++ ((A ++ B) ++ B) = (A ++ A) ++ (B ++ B) by simp [List.append_assoc]]
  have hnil : Eqv ((A ++ A) ++ (B ++ B)) ([] ++ []) :=
    Eqv.app hA hB gAA gnil
  simpa using hnil

/-- Run of `[g, g]` for a same-control Fredkin list: `fE c ps ++ fE c ps` acts as the identity. -/
theorem fE_sq (c : Wire) (ps : List (Wire × Wire)) (h : MergeCut.Good [c] ps) :
    Eqv (fE c ps ++ fE c ps) [] := by
  induction ps with
  | nil =>
    simp only [fE, List.flatMap_nil]
    exact Eqv.refl []
  | cons p ps ih =>
    obtain ⟨hca, hcb, hab, _, _, _⟩ := good1 h
    have hA := fE_sq1 c p.1 p.2 hca hcb hab
    have hB := ih (good_tail h)
    have hcomm := commP (fE c ps) (fE c [p]) (gate_ce _ _) (gate_ce _ _) (nonint_fE_fE h)
    have e : fE c (p :: ps) = fE c [p] ++ fE c ps := by simp [fE]
    rw [e]
    exact eqv_square hA hB hcomm (gate_ce _ _) (gate_ce _ _)

theorem fE_list_rev (c : Wire) (ps : List (Wire × Wire)) :
    (fE c ps).reverse = fE c ps.reverse := by
  induction ps with
  | nil => simp [fE]
  | cons p ps ih =>
    have htri : ([.CX p.1 p.2, .CCX c p.2 p.1, .CX p.1 p.2] : Program).reverse =
        [.CX p.1 p.2, .CCX c p.2 p.1, .CX p.1 p.2] := by simp
    have hone : (fE c [p]).reverse = fE c [p] := by simp [fE, htri]
    calc (fE c (p :: ps)).reverse
        = (fE c ps).reverse ++ (fE c [p]).reverse := by simp [fE, List.reverse_append]
      _ = fE c ps.reverse ++ fE c [p] := by rw [ih, hone]
      _ = fE c (ps.reverse ++ [p]) := by
          simp [fE, List.flatMap_append, List.flatMap_singleton, List.append_nil]
      _ = fE c (p :: ps).reverse := by simp [List.reverse_cons]

theorem tc_fE (c : Wire) (ps : List (Wire × Wire)) : toffoliCount (fE c ps) = ps.length := by
  induction ps with
  | nil => simp [fE, toffoliCount]
  | cons p ps ih =>
    have hsplit : fE c (p :: ps) = fE c [p] ++ fE c ps := by simp [fE]
    have h1 : toffoliCount (fE c [p]) = 1 := by simp [fE, toffoliCount]
    rw [hsplit, toffoliCount_append, h1, ih, List.length_cons]
    omega

theorem mc_fE (c : Wire) (ps : List (Wire × Wire)) : measurementCount (fE c ps) = 0 :=
  gate_mc (gate_ce c ps)

/-! ## Pair ranges and `swapRegs` -/

def pairRange (a b n : Nat) : List (Wire × Wire) :=
  (List.range' 0 n).map fun i => (a + i, b + i)

theorem pairRange_succ (a b n : Nat) :
    pairRange a b (n + 1) = (a, b) :: pairRange (a + 1) (b + 1) n := by
  unfold pairRange
  rw [List.range'_succ]
  simp only [List.map_cons, Nat.add_zero, Nat.zero_add]
  congr 1
  rw [List.range'_succ_left]
  simp only [List.map_map]
  congr 1
  funext i
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem fE_cons (c : Wire) (p : Wire × Wire) (ps : List (Wire × Wire)) :
    fE c (p :: ps) = [.CX p.1 p.2, .CCX c p.2 p.1, .CX p.1 p.2] ++ fE c ps := by
  simp [fE]

theorem swapRegs_fE (c a0 b0 : Nat) :
    ∀ n, swapRegs c (List.range' a0 n) (List.range' b0 n) = fE c (pairRange a0 b0 n)
  | 0 => by simp [swapRegs, fE, pairRange]
  | n + 1 => by
      rw [List.range'_succ, List.range'_succ, swapRegs, swapRegs_fE c (a0 + 1) (b0 + 1) n,
        pairRange_succ, fE_cons]

theorem swapRegs_append (c : Wire) :
    ∀ (xs1 ys1 xs2 ys2 : List Wire),
      xs1.length = ys1.length → xs2.length = ys2.length →
      swapRegs c (xs1 ++ xs2) (ys1 ++ ys2) = swapRegs c xs1 ys1 ++ swapRegs c xs2 ys2
  | [], [], _, _, _, _ => by simp [swapRegs]
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | x :: xs, y :: ys, xs2, ys2, h1, h2 => by
      simp only [List.cons_append, swapRegs, List.append_assoc]
      have h1' : xs.length = ys.length := by simpa using h1
      rw [swapRegs_append c xs ys xs2 ys2 h1' h2]

theorem low_split (c xs0 ys0 m a0 b0 : Nat) (hxs : xs0 + m = a0) (hys : ys0 + m = b0) :
    swapRegs c (List.range' xs0 (m + 7)) (List.range' ys0 (m + 7)) =
      swapRegs c (List.range' xs0 m) (List.range' ys0 m) ++ fE c (pairRange a0 b0 7) := by
  have hx : List.range' xs0 (m + 7) = List.range' xs0 m ++ List.range' a0 7 := by
    simpa [hxs] using (List.range'_append_1 (s := xs0) (m := m) (n := 7)).symm
  have hy : List.range' ys0 (m + 7) = List.range' ys0 m ++ List.range' b0 7 := by
    simpa [hys] using (List.range'_append_1 (s := ys0) (m := m) (n := 7)).symm
  rw [hx, hy, swapRegs_append c _ _ _ _ (by simp) (by simp), swapRegs_fE, swapRegs_fE]

theorem fE_len (c : Wire) (ps : List (Wire × Wire)) : (fE c ps).length = 3 * ps.length := by
  induction ps with
  | nil => simp [fE]
  | cons p ps ih =>
    rw [fE_cons, List.length_append, ih, List.length_cons]
    simp
    omega

theorem fE_len7 (c a b : Nat) : (fE c (pairRange a b 7)).length = 21 := by
  simp only [fE_len, pairRange, List.length_map, List.length_range']

theorem tc_fE7 (c a b : Nat) : toffoliCount (fE c (pairRange a b 7)) = 7 := by
  simp only [tc_fE, pairRange, List.length_map, List.length_range']

/-! ## Nat parameters (no program). -/

theorem nat_e0 :
    start15E e0 = 365 ∧ lows15E (start15E e0) = 9 ∧ start15E e0 + 30 = 395 ∧
      a015E (start15E e0) - 1 = 462 ∧ b015E (start15E e0) - 1 = 852 := by
  simp only [start15E, e0, lows15E, a015E, b015E, sb15E]
  decide

theorem nat_e2 :
    start15E e2 = 395 ∧ lows15E (start15E e2) = 9 ∧ start15E e2 + 30 = 425 ∧
      a015E (start15E e2) - 1 = 477 ∧ b015E (start15E e2) - 1 = 837 := by
  simp only [start15E, e2, lows15E, a015E, b015E, sb15E]
  decide

theorem good380 : MergeCut.Good [395] (pairRange 462 852 7) := by
  unfold MergeCut.Good pw pairRange; decide

theorem good410 : MergeCut.Good [425] (pairRange 477 837 7) := by
  unfold MergeCut.Good pw pairRange; decide

theorem low380_split :
    lowOrientCutWalk380 =
      lowOrientCutWalk380_66 ++ fE 395 (pairRange 462 852 7) := by
  unfold lowOrientCutWalk380 lowOrientCutWalk380_66
  exact low_split 395 396 786 66 462 852 (by omega) (by omega)

theorem low410_split :
    lowOrientCut410Seg =
      lowOrientCut410Seg_51 ++ fE 425 (pairRange 477 837 7) := by
  unfold lowOrientCut410Seg lowOrientCut410Seg_51
  exact low_split 425 426 786 51 477 837 (by omega) (by omega)

/-! ## The 7 cswaps at the end of `revV` / `leaveLowClose` (`lows = 9`) -/

theorem inv_app (a b : List Gate) : GateMirror.inverse (a ++ b) = GateMirror.inverse b ++ GateMirror.inverse a := by
  simp [GateMirror.inverse, List.map_append, List.reverse_append]

theorem inv_cswap (c a b : Wire) :
    GateMirror.inverse (cswapG c a b) = (GateMirror.forward (cswapG c a b)).reverse := by
  simp [cswapG, GateMirror.inverse, GateMirror.forward, GateMirror.front, GateMirror.back]

theorem forward_cswaps (c a0 b0 n : Nat) :
    GateMirror.forward ((List.range n).flatMap fun i => cswapG c (b0 + i) (a0 + i)) =
      fE c (pairRange a0 b0 n) := by
  induction n with
  | zero => simp [GateMirror.forward, pairRange, fE, List.range_zero]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hsplit :
        GateMirror.forward
            ((List.range n).flatMap (fun i => cswapG c (b0 + i) (a0 + i)) ++
              cswapG c (b0 + n) (a0 + n)) =
          GateMirror.forward ((List.range n).flatMap fun i => cswapG c (b0 + i) (a0 + i)) ++
            GateMirror.forward (cswapG c (b0 + n) (a0 + n)) := by
      simp [GateMirror.forward, List.map_append]
    rw [hsplit, ih]
    have hp : pairRange a0 b0 (n + 1) = pairRange a0 b0 n ++ [(a0 + n, b0 + n)] := by
      unfold pairRange
      have happ : List.range' 0 (n + 1) = List.range' 0 n ++ List.range' n 1 := by
        simpa using (List.range'_append_1 (s := 0) (m := n) (n := 1)).symm
      simp [happ, List.map_append, List.range'_one]
    rw [hp]
    unfold fE
    rw [List.flatMap_append, List.flatMap_singleton]
    simp [cswapG, GateMirror.front, GateMirror.forward]

theorem inv_cswaps (c a0 b0 n : Nat) :
    GateMirror.inverse ((List.range n).flatMap fun i => cswapG c (b0 + i) (a0 + i)) =
      (GateMirror.forward ((List.range n).flatMap fun i => cswapG c (b0 + i) (a0 + i))).reverse := by
  induction n with
  | zero => simp [GateMirror.inverse, GateMirror.forward, List.range_zero]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, inv_app, ih]
    simp [GateMirror.forward, List.map_append, List.reverse_append, inv_cswap]

theorem after_suffix (s : Nat) :
    afterRow15E s =
      (tailD0_15E s ++ tailD1_15ESel s ++ [.cx (e015E s + 4) 1559] ++ tailE0_15E s ++
        [.cx (a015E s + lows15E s - 2) 1559] ++ chainMid15E s ++
        [.cx (a015E s + lows15E s - 2) 1559] ++
        (let L := lows15E s; let top := a015E s + L - 2; let H := liveW15E s - L
         let hi := (List.range H).map fun i => bankW15E s (L + i)
         let seq2 := (List.range (L - 1)).map (b015E s - 1 + ·)
         xsG hi.reverse ++ [.x top, .x 1558, .make 1556 1557 1558, .x 1558] ++ xsG seq2 ++
         chainG (1558 + ·) (b015E s - 1 + ·) [.cx (1558 + (L - 1)) 1556, .x 1556] 0 (L - 1) ++
         xsG seq2.reverse ++ [.x 1558])) ++
      (leaveLowClose15E s ++ leaveClose15E s) := by
  unfold afterRow15E tailE1_15E
  simp only [List.append_assoc]

theorem range_split_low (s : Nat) (hL : 2 ≤ lows15E s) :
    List.range (lows15E s) =
      List.range (lows15E s - 2) ++ [lows15E s - 2, lows15E s - 1] := by
  have e : lows15E s = (lows15E s - 2) + 1 + 1 := by omega
  conv_lhs => rw [e, List.range_succ, List.range_succ]
  rw [List.append_assoc]
  simp only [List.singleton_append, show lows15E s - 2 + 1 = lows15E s - 1 by omega]

/-- `leaveLowClose = head ++ cswaps7 ++ lastTwo` when `lows = 9`. The last two are `Eblk`. -/
theorem lowClose_cswaps (s : Nat) (h9 : lows15E s = 9) :
    leaveLowClose15E s =
      (xsG ((List.range 15).map (s + 16 + ·)) ++
        ((List.range (lows15E s)).map fun i => Gate.cx (e015E s + 5) (b015E s - 1 + i)) ++
        ((List.range 7).flatMap fun i =>
          cswapG (s + 30) (b015E s - 1 + i) (a015E s - 1 + i))) ++
      (cswapG (s + 30) (b015E s - 1 + (lows15E s - 2)) (a015E s - 1 + (lows15E s - 2)) ++
        cswapG (s + 30) (b015E s - 1 + (lows15E s - 1)) (a015E s - 1 + (lows15E s - 1))) := by
  unfold leaveLowClose15E
  rw [h9]
  dsimp only
  have hflat :
      (List.range 9).flatMap (fun i => cswapG (s + 30) (b015E s - 1 + i) (a015E s - 1 + i)) =
        ((List.range 7).flatMap fun i => cswapG (s + 30) (b015E s - 1 + i) (a015E s - 1 + i)) ++
          (cswapG (s + 30) (b015E s - 1 + 7) (a015E s - 1 + 7) ++
            cswapG (s + 30) (b015E s - 1 + 8) (a015E s - 1 + 8)) := by
    have hr : (List.range 9 : List Nat) = List.range 7 ++ [7, 8] := by decide
    rw [hr]
    simp [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_assoc]
  rw [hflat]
  simp only [List.append_assoc]

theorem revV_cswaps (s : Nat) (h9 : lows15E s = 9) :
    revV15E s =
      (xsG ((List.range 15).map (s + 16 + ·)) ++
        ((List.range (lows15E s)).map fun i => Gate.cx (e015E s + 5) (b015E s - 1 + i))) ++
      ((List.range 7).flatMap fun i =>
        cswapG (s + 30) (b015E s - 1 + i) (a015E s - 1 + i)) := by
  unfold revV15E
  rw [h9]

theorem cut_mid (L X E M : Program) (hE : E.length = 21) (hL : L = X ++ (E ++ M)) :
    L.take (L.length - M.length - 21) ++ L.drop (L.length - M.length) = X ++ M := by
  rw [hL]
  simp only [List.length_append, hE]
  rw [show X.length + (21 + M.length) - M.length - 21 = X.length by omega,
    show X.length + (21 + M.length) - M.length = X.length + 21 by omega,
    List.take_left' rfl, ← List.append_assoc, List.drop_left' (by simp [hE])]

theorem cut_pref (L M D R : Program) (hD : D.length = 21) (hL : L = M ++ (D ++ R)) :
    L.take M.length ++ L.drop (M.length + 21) = M ++ R := by
  rw [hL, List.take_left' rfl, show M.length + 21 = (M ++ D).length by simp [hD],
    ← List.append_assoc, List.drop_left' rfl]

/-- `List.append_assoc` as an opaque rewrite, so a use on a long program does not induct in the kernel. -/
theorem append_assoc_op {α : Type} (a b c : List α) : (a ++ b) ++ c = a ++ (b ++ c) :=
  List.append_assoc a b c

attribute [irreducible] append_assoc_op

theorem fwd_append (a b : List Gate) :
    GateMirror.forward (a ++ b) = GateMirror.forward a ++ GateMirror.forward b := by
  simp [GateMirror.forward, List.map_append]

attribute [irreducible] fwd_append

attribute [irreducible] cut_mid cut_pref

theorem k_inv (j : Fin 5) :
    (GateMirror.inverse (leaveClose15E (start15E j))).length = K15E j := by
  simp only [K15E, GateMirror.inverse, GateMirror.forward, List.length_reverse, List.length_map]

/-- Forward leave: the 21 gates in front of the close are `fE`, and the 7-cut deletes exactly them. -/
theorem leave_fred (j : Fin 5) (h9 : lows15E (start15E j) = 9) :
    let s := start15E j
    let F := fE (s + 30) (pairRange (a015E s - 1) (b015E s - 1) 7)
    let C := GateMirror.forward (leaveClose15E s)
    ∃ Y, leave15EC j = Y ++ (F ++ C) := by
  intro s
  let head := xsG ((List.range 15).map (s + 16 + ·)) ++
    ((List.range (lows15E s)).map fun i => Gate.cx (e015E s + 5) (b015E s - 1 + i))
  let cswaps := (List.range 7).flatMap fun i =>
    cswapG (s + 30) (b015E s - 1 + i) (a015E s - 1 + i)
  let lastTwo :=
    cswapG (s + 30) (b015E s - 1 + (lows15E s - 2)) (a015E s - 1 + (lows15E s - 2)) ++
    cswapG (s + 30) (b015E s - 1 + (lows15E s - 1)) (a015E s - 1 + (lows15E s - 1))
  have hLow := lowClose_cswaps s h9
  have hSuf := after_suffix s
  have hP : leaveP15E j =
      (GateMirror.forward (beforeRow15E s) ++ barrel15E s false ++
        GateMirror.forward (tailD0_15E s ++ tailD1_15ESel s ++ [.cx (e015E s + 4) 1559] ++ tailE0_15E s ++
          [.cx (a015E s + lows15E s - 2) 1559] ++ chainMid15E s ++
          [.cx (a015E s + lows15E s - 2) 1559] ++
          (let L := lows15E s; let top := a015E s + L - 2; let H := liveW15E s - L
           let hi := (List.range H).map fun i => bankW15E s (L + i)
           let seq2 := (List.range (L - 1)).map (b015E s - 1 + ·)
           xsG hi.reverse ++ [.x top, .x 1558, .make 1556 1557 1558, .x 1558] ++ xsG seq2 ++
           chainG (1558 + ·) (b015E s - 1 + ·) [.cx (1558 + (L - 1)) 1556, .x 1556] 0 (L - 1) ++
           xsG seq2.reverse ++ [.x 1558])) ++
        GateMirror.forward head) ++
      (GateMirror.forward cswaps ++ (GateMirror.forward lastTwo ++ GateMirror.forward (leaveClose15E s))) := by
    unfold leaveP15E
    rw [hSuf, hLow]
    dsimp only
    repeat rw (config := { transparency := .reducible }) [fwd_append]
    repeat rw (config := { transparency := .reducible }) [append_assoc_op]
  have hEblk : Eblk15E s = GateMirror.forward lastTwo := rfl
  have hX : leaveP15E j =
      ((GateMirror.forward (beforeRow15E s) ++ barrel15E s false ++
        GateMirror.forward (tailD0_15E s ++ tailD1_15ESel s ++ [.cx (e015E s + 4) 1559] ++ tailE0_15E s ++
          [.cx (a015E s + lows15E s - 2) 1559] ++ chainMid15E s ++
          [.cx (a015E s + lows15E s - 2) 1559] ++
          (let L := lows15E s; let top := a015E s + L - 2; let H := liveW15E s - L
           let hi := (List.range H).map fun i => bankW15E s (L + i)
           let seq2 := (List.range (L - 1)).map (b015E s - 1 + ·)
           xsG hi.reverse ++ [.x top, .x 1558, .make 1556 1557 1558, .x 1558] ++ xsG seq2 ++
           chainG (1558 + ·) (b015E s - 1 + ·) [.cx (1558 + (L - 1)) 1556, .x 1556] 0 (L - 1) ++
           xsG seq2.reverse ++ [.x 1558])) ++
        GateMirror.forward head) ++ GateMirror.forward cswaps) ++
      (Eblk15E s ++ GateMirror.forward (leaveClose15E s)) := by
    rw [hP, hEblk]
    repeat rw (config := { transparency := .reducible }) [append_assoc_op]
  have hEC := leave15EC_eq j _ hX
  refine ⟨(GateMirror.forward (beforeRow15E s) ++ barrel15E s false ++
      GateMirror.forward (tailD0_15E s ++ tailD1_15ESel s ++ [.cx (e015E s + 4) 1559] ++ tailE0_15E s ++
        [.cx (a015E s + lows15E s - 2) 1559] ++ chainMid15E s ++
        [.cx (a015E s + lows15E s - 2) 1559] ++
        (let L := lows15E s; let top := a015E s + L - 2; let H := liveW15E s - L
         let hi := (List.range H).map fun i => bankW15E s (L + i)
         let seq2 := (List.range (L - 1)).map (b015E s - 1 + ·)
         xsG hi.reverse ++ [.x top, .x 1558, .make 1556 1557 1558, .x 1558] ++ xsG seq2 ++
         chainG (1558 + ·) (b015E s - 1 + ·) [.cx (1558 + (L - 1)) 1556, .x 1556] 0 (L - 1) ++
         xsG seq2.reverse ++ [.x 1558])) ++
      GateMirror.forward head), ?_⟩
  rw [hEC, forward_cswaps]
  dsimp only
  repeat rw (config := { transparency := .reducible }) [append_assoc_op]

/-- Reverse leave: `unleave` starts `closeInv ++ fE.reverse`, and the 7-cut deletes exactly that block. -/
theorem unleave_fred (j : Fin 5) (h9 : lows15E (start15E j) = 9) :
    let s := start15E j
    let F := fE (s + 30) (pairRange (a015E s - 1) (b015E s - 1) 7)
    let C := inverse (leaveClose15E s)
    ∃ T, unleave15EC j = C ++ (F.reverse ++ T) := by
  have hL : 2 ≤ lows15E (start15E j) := by rw [h9]; omega
  obtain ⟨Rest, hInv⟩ := unleave15E_revV j hL
  let s := start15E j
  rw [revV_cswaps s h9, inv_app, inv_cswaps, forward_cswaps] at hInv
  refine ⟨inverse (xsG ((List.range 15).map (s + 16 + ·)) ++
      ((List.range (lows15E s)).map fun i => Gate.cx (e015E s + 5) (b015E s - 1 + i))) ++ Rest, ?_⟩
  have hR : leaveInvP15E j =
      inverse (leaveClose15E s) ++
        (Dblk15E s ++
          ((fE (s + 30) (pairRange (a015E s - 1) (b015E s - 1) 7)).reverse ++
            (inverse (xsG ((List.range 15).map (s + 16 + ·)) ++
              ((List.range (lows15E s)).map fun i => Gate.cx (e015E s + 5) (b015E s - 1 + i))) ++
              Rest))) := by
    simpa [List.append_assoc] using hInv
  simpa [List.append_assoc] using unleave15EC_eq j _ hR

theorem leave_e0_split :
    ∃ Y, leave15EC e0 = Y ++ (fE 395 (pairRange 462 852 7) ++ GateMirror.forward (leaveClose15E (start15E e0))) ∧
      leave15EC_e0_cut7 = Y ++ GateMirror.forward (leaveClose15E (start15E e0)) := by
  have hn := nat_e0
  obtain ⟨Y, hEC⟩ := leave_fred e0 hn.2.1
  have hEC' : leave15EC e0 =
      Y ++ (fE 395 (pairRange 462 852 7) ++ GateMirror.forward (leaveClose15E (start15E e0))) := by
    simpa [hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2] using hEC
  refine ⟨Y, hEC', ?_⟩
  unfold leave15EC_e0_cut7
  have hK : K15E e0 = (GateMirror.forward (leaveClose15E (start15E e0))).length := rfl
  rw [hK]
  exact cut_mid _ Y _ _ (fE_len7 395 462 852) hEC'

theorem leave_e2_split :
    ∃ Y, leave15EC e2 = Y ++ (fE 425 (pairRange 477 837 7) ++ GateMirror.forward (leaveClose15E (start15E e2))) ∧
      leave15EC_e2_cut7 = Y ++ GateMirror.forward (leaveClose15E (start15E e2)) := by
  have hn := nat_e2
  obtain ⟨Y, hEC⟩ := leave_fred e2 hn.2.1
  have hEC' : leave15EC e2 =
      Y ++ (fE 425 (pairRange 477 837 7) ++ GateMirror.forward (leaveClose15E (start15E e2))) := by
    simpa [hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2] using hEC
  refine ⟨Y, hEC', ?_⟩
  unfold leave15EC_e2_cut7
  have hK : K15E e2 = (GateMirror.forward (leaveClose15E (start15E e2))).length := rfl
  rw [hK]
  exact cut_mid _ Y _ _ (fE_len7 425 477 837) hEC'

theorem unleave_e0_split :
    ∃ T, unleave15EC e0 =
        inverse (leaveClose15E (start15E e0)) ++
          ((fE 395 (pairRange 462 852 7)).reverse ++ T) ∧
      unleave15EC_e0_cut7 =
        inverse (leaveClose15E (start15E e0)) ++ T := by
  have hn := nat_e0
  obtain ⟨T, hU⟩ := unleave_fred e0 hn.2.1
  have hU' : unleave15EC e0 =
      inverse (leaveClose15E (start15E e0)) ++
        ((fE 395 (pairRange 462 852 7)).reverse ++ T) := by
    simpa [hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2] using hU
  refine ⟨T, hU', ?_⟩
  unfold unleave15EC_e0_cut7
  rw [← k_inv e0]
  exact cut_pref _ _ _ _ (by simp [fE_len7, List.length_reverse]) hU'

theorem unleave_e2_split :
    ∃ T, unleave15EC e2 =
        inverse (leaveClose15E (start15E e2)) ++
          ((fE 425 (pairRange 477 837 7)).reverse ++ T) ∧
      unleave15EC_e2_cut7 =
        inverse (leaveClose15E (start15E e2)) ++ T := by
  have hn := nat_e2
  obtain ⟨T, hU⟩ := unleave_fred e2 hn.2.1
  have hU' : unleave15EC e2 =
      inverse (leaveClose15E (start15E e2)) ++
        ((fE 425 (pairRange 477 837 7)).reverse ++ T) := by
    simpa [hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2] using hU
  refine ⟨T, hU', ?_⟩
  unfold unleave15EC_e2_cut7
  rw [← k_inv e2]
  exact cut_pref _ _ _ _ (by simp [fE_len7, List.length_reverse]) hU'

/-! ## Commute a Fredkin block past its neighbour, then square it -/

theorem mc_comm (A B : Program) :
    measurementCount (A ++ B) = measurementCount (B ++ A) := by
  rw [measurementCount_append, measurementCount_append]; omega

theorem cancel_past (F M : Program) (hcomm : Eqv (F ++ M) (M ++ F)) (hSq : Eqv (F ++ F) [])
    (mF : measurementCount F = 0) : Eqv (F ++ (M ++ F)) M := by
  have step1 : Eqv (F ++ (M ++ F)) ((M ++ F) ++ F) := by
    simpa [List.append_assoc] using Eqv.appLm hcomm (mc_comm F M)
  apply Eqv.trans step1
  have step2 : Eqv ((M ++ F) ++ F) (M ++ (F ++ F)) := by
    simpa [List.append_assoc] using Eqv.refl (M ++ (F ++ F))
  apply Eqv.trans step2
  have step3 : Eqv (M ++ (F ++ F)) (M ++ []) := Eqv.appR hSq
  simpa using step3

theorem cancel_past_rev (F Fr M : Program) (hFr : Eqv Fr F) (hm : measurementCount Fr = measurementCount F)
    (hcomm : Eqv (F ++ M) (M ++ F)) (hSq : Eqv (F ++ F) []) (mF : measurementCount F = 0) :
    Eqv (F ++ (M ++ Fr)) M := by
  have step0 : Eqv (F ++ (M ++ Fr)) (F ++ (M ++ F)) := Eqv.appR (Eqv.appR hFr)
  exact step0.trans (cancel_past F M hcomm hSq mF)

theorem gate_of_ni {p q : Program} (h : niMask p q = true) : GateOnly p ∧ GateOnly q := by
  simp only [niMask, Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨fun i hi => (List.all_eq_true.mp h.1.1.1 i hi),
         fun j hj => (List.all_eq_true.mp h.1.1.2 j hj)⟩

set_option maxHeartbeats 16000000 in
theorem ni_e0_low : niMask (fE 395 (pairRange 462 852 7))
    (ParkEndpoint380.parkP380 ++ lowOrientCutWalk380_66) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem avoid_e0_close : avoidB (fE 395 (pairRange 462 852 7))
    (GateMirror.forward (leaveClose15E (start15E e0))) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem ni_e0_rev : niMask (fE 395 (pairRange 462 852 7))
    (ParkEndpoint380.parkInvP380 ++ inverse (leaveClose15E (start15E e0))) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem ni_e2_low : niMask (fE 425 (pairRange 477 837 7))
    (ParkEndpoint410.parkP410 ++ lowOrientCut410Seg_51) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem avoid_e2_close : avoidB (fE 425 (pairRange 477 837 7))
    (GateMirror.forward (leaveClose15E (start15E e2))) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem ni_e2_rev : niMask (fE 425 (pairRange 477 837 7))
    (ParkEndpoint410.parkInvP410 ++ inverse (leaveClose15E (start15E e2))) = true := by
  decide +kernel

theorem cancel_fwd_two (F C N : Program) (hC : Eqv (F ++ C) (C ++ F))
    (hN : Eqv (F ++ N) (N ++ F)) (hSq : Eqv (F ++ F) []) (mF : measurementCount F = 0) :
    Eqv (F ++ (C ++ (N ++ F))) (C ++ N) := by
  have s1 : Eqv (F ++ (C ++ (N ++ F))) ((C ++ F) ++ (N ++ F)) := by
    simpa [List.append_assoc] using Eqv.appLm hC (mc_comm F C)
  apply Eqv.trans s1
  have s2 : Eqv ((C ++ F) ++ (N ++ F)) (C ++ (F ++ (N ++ F))) := by
    simpa [List.append_assoc] using Eqv.refl (C ++ (F ++ (N ++ F)))
  apply Eqv.trans s2
  have s3 : Eqv (F ++ (N ++ F)) (N ++ F ++ F) := by
    simpa [List.append_assoc] using Eqv.appLm hN (mc_comm F N)
  have s3' : Eqv (C ++ (F ++ (N ++ F))) (C ++ ((N ++ F) ++ F)) := Eqv.appR s3
  apply Eqv.trans s3'
  have s4 : Eqv (C ++ ((N ++ F) ++ F)) (C ++ (N ++ (F ++ F))) := by
    simpa [List.append_assoc] using Eqv.refl (C ++ (N ++ (F ++ F)))
  apply Eqv.trans s4
  have s5 : Eqv (C ++ (N ++ (F ++ F))) (C ++ (N ++ [])) := Eqv.appR (Eqv.appR hSq)
  simpa using s5

theorem cancel_e0 :
    let F := fE 395 (pairRange 462 852 7)
    Eqv (F ++ (GateMirror.forward (leaveClose15E (start15E e0)) ++
        ((ParkEndpoint380.parkP380 ++ lowOrientCutWalk380_66) ++ F)))
      (GateMirror.forward (leaveClose15E (start15E e0)) ++
        (ParkEndpoint380.parkP380 ++ lowOrientCutWalk380_66)) := by
  have mF := mc_fE 395 (pairRange 462 852 7)
  exact cancel_fwd_two _ _ _ (eqv_comm_disj _ _ mF (disj_of _ _ avoid_e0_close))
    (commP _ _ (gate_ce _ _) (gate_of_ni ni_e0_low).2 (niMask_sound _ _ ni_e0_low))
    (fE_sq _ _ good380) mF

theorem cancel_e2 :
    let F := fE 425 (pairRange 477 837 7)
    Eqv (F ++ (GateMirror.forward (leaveClose15E (start15E e2)) ++
        ((ParkEndpoint410.parkP410 ++ lowOrientCut410Seg_51) ++ F)))
      (GateMirror.forward (leaveClose15E (start15E e2)) ++
        (ParkEndpoint410.parkP410 ++ lowOrientCut410Seg_51)) := by
  have mF := mc_fE 425 (pairRange 477 837 7)
  exact cancel_fwd_two _ _ _ (eqv_comm_disj _ _ mF (disj_of _ _ avoid_e2_close))
    (commP _ _ (gate_ce _ _) (gate_of_ni ni_e2_low).2 (niMask_sound _ _ ni_e2_low))
    (fE_sq _ _ good410) mF

theorem cancel_e0_rev :
    let F := fE 395 (pairRange 462 852 7)
    let M := ParkEndpoint380.parkInvP380 ++ inverse (leaveClose15E (start15E e0))
    Eqv (F ++ (M ++ F.reverse)) M := by
  have mF := mc_fE 395 (pairRange 462 852 7)
  have hFr : Eqv (fE 395 (pairRange 462 852 7)).reverse (fE 395 (pairRange 462 852 7)) := by
    rw [fE_list_rev]; exact fE_rev _ _ good380
  have hm : measurementCount (fE 395 (pairRange 462 852 7)).reverse = 0 := by
    rw [fE_list_rev, mc_fE]
  exact cancel_past_rev _ _ _ hFr (hm.trans mF.symm)
    (commP _ _ (gate_ce _ _) (gate_of_ni ni_e0_rev).2 (niMask_sound _ _ ni_e0_rev))
    (fE_sq _ _ good380) mF

theorem cancel_e2_rev :
    let F := fE 425 (pairRange 477 837 7)
    let M := ParkEndpoint410.parkInvP410 ++ inverse (leaveClose15E (start15E e2))
    Eqv (F ++ (M ++ F.reverse)) M := by
  have mF := mc_fE 425 (pairRange 477 837 7)
  have hFr : Eqv (fE 425 (pairRange 477 837 7)).reverse (fE 425 (pairRange 477 837 7)) := by
    rw [fE_list_rev]; exact fE_rev _ _ good410
  have hm : measurementCount (fE 425 (pairRange 477 837 7)).reverse = 0 := by
    rw [fE_list_rev, mc_fE]
  exact cancel_past_rev _ _ _ hFr (hm.trans mF.symm)
    (commP _ _ (gate_ce _ _) (gate_of_ni ni_e2_rev).2 (niMask_sound _ _ ni_e2_rev))
    (fE_sq _ _ good410) mF

/-! ## `Rel 14` from a squared block. `P` is the shorter program. -/

theorem rel_of_sq (Pre M F Post : Program) (hE : Eqv (F ++ (M ++ F)) M)
    (mF : measurementCount F = 0) (tF : toffoliCount F = 7) (gF : GateOnly F) :
    Rel 14 (Pre ++ (M ++ Post)) (Pre ++ ((F ++ (M ++ F)) ++ Post)) where
  run_eq m s := by
    have hmE : measurementCount (F ++ (M ++ F)) = measurementCount M := by
      simp only [measurementCount_append, mF]; omega
    have hRun : Eqv (Pre ++ ((F ++ (M ++ F)) ++ Post)) (Pre ++ (M ++ Post)) := by
      simpa [List.append_assoc] using Eqv.appR (Eqv.appLm hE hmE)
    exact (hRun m s).symm
  mc_eq := by
    simp only [measurementCount_append, mF]
    omega
  tc_eq := by
    simp only [toffoliCount_append, tF]
    omega
  wires_sub := by
    intro q hq
    rw [wires_append, Finset.mem_union] at hq
    rcases hq with h | h
    · rw [wires_append]
      exact Finset.mem_union_left _ h
    · rw [wires_append, Finset.mem_union] at h
      rcases h with h | h
      · rw [wires_append]
        apply Finset.mem_union_right
        rw [wires_append]
        apply Finset.mem_union_left
        rw [wires_append]
        apply Finset.mem_union_right
        rw [wires_append]
        exact Finset.mem_union_left _ h
      · rw [wires_append]
        apply Finset.mem_union_right
        rw [wires_append]
        exact Finset.mem_union_right _ h
  slots_le := by
    simp only [gateSlots_append]
    omega
  phys h := by
    simp only [gatePhysical_append] at h ⊢
    obtain ⟨hPre, hRest⟩ := h
    obtain ⟨hFM, hPost⟩ := hRest
    obtain ⟨_, hMF⟩ := hFM
    obtain ⟨hM, _⟩ := hMF
    exact ⟨hPre, ⟨hM, hPost⟩⟩

theorem rel_of_sq_rev (Pre M F Fr Post : Program) (hE : Eqv (F ++ (M ++ Fr)) M)
    (mF : measurementCount F = 0) (mR : measurementCount Fr = 0)
    (tF : toffoliCount F = 7) (tR : toffoliCount Fr = 7) :
    Rel 14 (Pre ++ (M ++ Post)) (Pre ++ ((F ++ (M ++ Fr)) ++ Post)) where
  run_eq m s := by
    have hmE : measurementCount (F ++ (M ++ Fr)) = measurementCount M := by
      simp only [measurementCount_append, mF, mR]; omega
    have hRun : Eqv (Pre ++ ((F ++ (M ++ Fr)) ++ Post)) (Pre ++ (M ++ Post)) := by
      simpa [List.append_assoc] using Eqv.appR (Eqv.appLm hE hmE)
    exact (hRun m s).symm
  mc_eq := by
    simp only [measurementCount_append, mF, mR]
    omega
  tc_eq := by
    simp only [toffoliCount_append, tF, tR]
    omega
  wires_sub := by
    intro q hq
    rw [wires_append, Finset.mem_union] at hq
    rcases hq with h | h
    · rw [wires_append]
      exact Finset.mem_union_left _ h
    · rw [wires_append, Finset.mem_union] at h
      rcases h with h | h
      · rw [wires_append]
        apply Finset.mem_union_right
        rw [wires_append]
        apply Finset.mem_union_left
        rw [wires_append]
        apply Finset.mem_union_right
        rw [wires_append]
        exact Finset.mem_union_left _ h
      · rw [wires_append]
        apply Finset.mem_union_right
        rw [wires_append]
        exact Finset.mem_union_right _ h
  slots_le := by
    simp only [gateSlots_append]
    omega
  phys h := by
    simp only [gatePhysical_append] at h ⊢
    obtain ⟨hPre, hRest⟩ := h
    obtain ⟨hFM, hPost⟩ := hRest
    obtain ⟨_, hMF⟩ := hFM
    obtain ⟨hM, _⟩ := hMF
    exact ⟨hPre, ⟨hM, hPost⟩⟩

attribute [irreducible] rel_of_sq rel_of_sq_rev

/-- Forward Fredkin² in the leaf order `Pre, Y, F, C, park, low, F, flags, pack, exit`. -/
theorem rel_shaped_fwd (Pre Y C P L F A B D : Program)
    (hE : Eqv (F ++ (C ++ ((P ++ L) ++ F))) (C ++ (P ++ L)))
    (mF : measurementCount F = 0) (tF : toffoliCount F = 7) (gF : GateOnly F) :
    Rel 14
      (Pre ++ (Y ++ (C ++ (P ++ (L ++ (A ++ (B ++ D)))))))
      (Pre ++ (Y ++ (F ++ (C ++ (P ++ (L ++ (F ++ (A ++ (B ++ D))))))))) := by
  have hM : F ++ (C ++ ((P ++ L) ++ F)) = F ++ ((C ++ (P ++ L)) ++ F) := by
    rw [← append_assoc_op C (P ++ L) F]
  have hE' : Eqv (F ++ ((C ++ (P ++ L)) ++ F)) (C ++ (P ++ L)) := hM ▸ hE
  have h := rel_of_sq (Pre ++ Y) (C ++ (P ++ L)) F (A ++ (B ++ D)) hE' mF tF gF
  simpa [List.append_assoc] using h

/-- Reverse Fredkin² in the leaf order `Pre atoms, F, M atoms, Fr, Post atoms`. -/
theorem rel_shaped_rev (E U N L P C F Fr T Tail : Program)
    (hE : Eqv (F ++ ((P ++ C) ++ Fr)) (P ++ C))
    (mF : measurementCount F = 0) (mR : measurementCount Fr = 0)
    (tF : toffoliCount F = 7) (tR : toffoliCount Fr = 7) :
    Rel 14
      (E ++ (U ++ (N ++ (L ++ (P ++ (C ++ (T ++ Tail)))))))
      (E ++ (U ++ (N ++ (L ++ (F ++ (P ++ (C ++ (Fr ++ (T ++ Tail))))))))) := by
  have h := rel_of_sq_rev (E ++ (U ++ (N ++ L))) (P ++ C) F Fr (T ++ Tail) hE mF mR tF tR
  simpa [List.append_assoc] using h

attribute [irreducible] rel_shaped_fwd rel_shaped_rev

theorem tc_rev7 (c a b : Nat) : toffoliCount (fE c (pairRange a b 7)).reverse = 7 := by
  rw [fE_list_rev, tc_fE, List.length_reverse, pairRange, List.length_map, List.length_range']

/-! ## Walk 380 and core 380, GateMirror.forward and reverse -/

def mixed380Pre : Program :=
  (interiorPrefixF true ++
    W4_Q1518_Assembly.edgesPreMid.flatMap (fun e => e.newF ++ interiorBodyF true e.right)).flatten ++
  rebindShadow7Mid24 (midSpan24RawF true) ++
  ([Shadow7.routed ⟨6, by decide⟩ 1 14] ++
    edgesPostMid24To380.flatMap (fun e => e.newF ++ interiorBodyF true e.right)).flatten

theorem mixedF_stock :
    mixedTrue380F = mixed380Pre ++
      (leave15EC e0 ++ (ParkEndpoint380.parkP380 ++ (lowOrientCutWalk380 ++
        (parkFlags380Walk ++ (packW true 380 370 ++ Shadow7.exitLoadP 380 true))))) := by
  unfold mixedTrue380F mixed380Pre
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc]

theorem mixedF_opt :
    mixedTrue380F_Opt = mixed380Pre ++
      (leave15EC_e0_cut7 ++ (ParkEndpoint380.parkP380 ++ (lowOrientCutWalk380_66 ++
        (parkFlags380Walk ++ (packW true 380 370 ++ Shadow7.exitLoadP 380 true))))) := by
  unfold mixedTrue380F_Opt mixed380Pre
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc]

theorem rel_mixed380F : Rel 14 mixedTrue380F_Opt mixedTrue380F := by
  obtain ⟨Y, hL, hC⟩ := leave_e0_split
  rw [mixedF_stock, mixedF_opt, hL, hC, low380_split]
  repeat rw (config := { transparency := .reducible }) [append_assoc_op]
  exact rel_shaped_fwd mixed380Pre Y
    (GateMirror.forward (leaveClose15E (start15E e0)))
    ParkEndpoint380.parkP380 lowOrientCutWalk380_66
    (fE 395 (pairRange 462 852 7))
    parkFlags380Walk (packW true 380 370) (Shadow7.exitLoadP 380 true)
    cancel_e0 (mc_fE _ _) (tc_fE7 _ _ _) (gate_ce _ _)

def mixed380RTail : Program :=
  (interiorBodyR true (.end15 0) ++
    edgesPost67To380.reverse.flatMap (fun e => e.newR ++ interiorBodyR true e.left) ++
    edge67.newR ++ [TickCut.Hosted.unroutedHigh ⟨6, by decide⟩ 1 14]).flatten ++
  rebindShadow7Mid24 (midSpan24RawR_exact true) ++
  (interiorBodyR true (.short 1) ++
    W4_Q1518_Assembly.edgesPreMid.reverse.flatMap (fun e => e.newR ++ interiorBodyR true e.left) ++
    interiorSuffixR).flatten

theorem mixedR_stock :
    mixedTrue380R =
      (Shadow7.exitRestoreP 380 true ++ (unpackW true 380 370 ++ (unparkFlags380Walk ++
        (lowOrientCutWalk380 ++ (ParkEndpoint380.parkInvP380 ++ unleave15EC e0))))) ++
      mixed380RTail := by
  unfold mixedTrue380R mixed380RTail
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc]

theorem mixedR_opt :
    mixedTrue380R_Opt =
      (Shadow7.exitRestoreP 380 true ++ (unpackW true 380 370 ++ (unparkFlags380Walk ++
        (lowOrientCutWalk380_66 ++ (ParkEndpoint380.parkInvP380 ++ unleave15EC_e0_cut7))))) ++
      mixed380RTail := by
  unfold mixedTrue380R_Opt mixed380RTail
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc]

theorem rel_mixed380R : Rel 14 mixedTrue380R_Opt mixedTrue380R := by
  obtain ⟨T, hU, hC⟩ := unleave_e0_split
  rw [mixedR_stock, mixedR_opt, hU, hC, low380_split]
  repeat rw (config := { transparency := .reducible }) [append_assoc_op]
  exact rel_shaped_rev (Shadow7.exitRestoreP 380 true) (unpackW true 380 370)
    unparkFlags380Walk lowOrientCutWalk380_66
    ParkEndpoint380.parkInvP380 (inverse (leaveClose15E (start15E e0)))
    (fE 395 (pairRange 462 852 7)) (fE 395 (pairRange 462 852 7)).reverse
    T mixed380RTail
    cancel_e0_rev (mc_fE _ _) (by rw [fE_list_rev, mc_fE]) (tc_fE7 _ _ _) (tc_rev7 _ _ _)

/-! ## Opaque `Rel` spine. The induction in `Rel.app` and `rel395_rename` stays on variables. -/

theorem Rel_app_op {a b : Nat} {P Q P' Q' : Program} (h1 : Rel a P Q) (h2 : Rel b P' Q') :
    Rel (a + b) (P ++ P') (Q ++ Q') :=
  Rel.app h1 h2

theorem rel395_rename_op {k : Nat} {P Q : Program} (f : Wire → Wire) (hf : Function.Injective f)
    (h : Rel k P Q) : Rel k (renameProgram f P) (renameProgram f Q) :=
  rel395_rename f hf h

theorem rel395_renameOn_op {k : Nat} {P Q : Program} (f : Wire → Wire) (h : Rel k P Q)
    (hf : ∀ a ∈ wires Q, ∀ b ∈ wires Q, f a = f b → a = b) :
    Rel k (renameProgram f P) (renameProgram f Q) :=
  rel395_renameOn f h hf

attribute [irreducible] Rel_app_op rel395_rename_op rel395_renameOn_op

theorem Rel_cong_left {k : Nat} {P Q C : Program} (h : Rel k P Q) : Rel k (P ++ C) (Q ++ C) :=
  (Rel_app_op h (Rel.refl C)).cast (by omega)

theorem Rel_cong_last {k : Nat} {A M N : Program} (h : Rel k M N) : Rel k (A ++ M) (A ++ N) :=
  (Rel_app_op (Rel.refl A) h).cast (Nat.zero_add k)

theorem Rel_cong_mid {k : Nat} {A M N C : Program} (h : Rel k M N) :
    Rel k ((A ++ M) ++ C) ((A ++ N) ++ C) :=
  (Rel_app_op (Rel_app_op (Rel.refl A) h) (Rel.refl C)).cast (by omega)

theorem Rel_cong_head {k : Nat} {P Q C D : Program} (h : Rel k P Q) :
    Rel k ((P ++ C) ++ D) ((Q ++ C) ++ D) :=
  (Rel_app_op (Rel_app_op h (Rel.refl C)) (Rel.refl D)).cast (by omega)

attribute [irreducible] Rel_cong_left Rel_cong_last Rel_cong_mid Rel_cong_head

theorem rel_walk380F : Rel 14 walkTrue380F_Opt walkTrue380F := by
  unfold walkTrue380F_Opt walkTrue380F
  exact Rel_cong_last
    (rel395_rename_op _ Stair44WalkMap.rest.injective (Rel_cong_last rel_mixed380F))

theorem rel_walk380R : Rel 14 walkTrue380R_Opt walkTrue380R := by
  unfold walkTrue380R_Opt walkTrue380R
  exact Rel_cong_left
    (rel395_rename_op _ Stair44WalkMap.rest.injective (Rel_cong_left rel_mixed380R))

def core380Pre : Program :=
  ([EnterJ15E.enterP15E e1, routed15E e1 0 1, routed15E e1 1 14] ++
    edge12.newF ++ interiorBodyF true (.end15 2)).flatten

theorem coreF_stock :
    core380To410F' = core380Pre ++
      (leave15EC e2 ++ (ParkEndpoint410.parkP410 ++ (lowOrientCut410Seg ++
        (parkFlags410Seg ++ (packW true 410 400 ++ Shadow7.exitLoadP 410 true))))) := by
  unfold core380To410F' core380To410FL' core380Pre
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc]

theorem coreF_opt :
    core380To410F_Opt = core380Pre ++
      (leave15EC_e2_cut7 ++ (ParkEndpoint410.parkP410 ++ (lowOrientCut410Seg_51 ++
        (parkFlags410Seg ++ (packW true 410 400 ++ Shadow7.exitLoadP 410 true))))) := by
  unfold core380To410F_Opt core380Pre
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc]

theorem rel_core380F : Rel 14 core380To410F_Opt core380To410F' := by
  obtain ⟨Y, hL, hC⟩ := leave_e2_split
  rw [coreF_stock, coreF_opt, hL, hC, low410_split]
  repeat rw (config := { transparency := .reducible }) [append_assoc_op]
  exact rel_shaped_fwd core380Pre Y
    (GateMirror.forward (leaveClose15E (start15E e2)))
    ParkEndpoint410.parkP410 lowOrientCut410Seg_51
    (fE 425 (pairRange 477 837 7))
    parkFlags410Seg (packW true 410 400) (Shadow7.exitLoadP 410 true)
    cancel_e2 (mc_fE _ _) (tc_fE7 _ _ _) (gate_ce _ _)

def core380RTail : Program :=
  (interiorBodyR true (.end15 2) ++ edge12.newR ++
    [TickCut15E.unrouted15EHigh e1 1 14, unrouted15E e1 0 1, EnterJ15E.enterInvP15E e1]).flatten

theorem coreR_stock :
    core380To410R' =
      (Shadow7.exitRestoreP 410 true ++ (unpackW true 410 400 ++ (unparkFlags410Seg ++
        (lowOrientCut410Seg ++ (ParkEndpoint410.parkInvP410 ++ unleave15EC e2))))) ++
      core380RTail := by
  unfold core380To410R' core380To410RL' core380RTail
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc]

theorem coreR_opt :
    core380To410R_Opt =
      (Shadow7.exitRestoreP 410 true ++ (unpackW true 410 400 ++ (unparkFlags410Seg ++
        (lowOrientCut410Seg_51 ++ (ParkEndpoint410.parkInvP410 ++ unleave15EC_e2_cut7))))) ++
      core380RTail := by
  unfold core380To410R_Opt core380RTail
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc]

theorem rel_core380R : Rel 14 core380To410R_Opt core380To410R' := by
  obtain ⟨T, hU, hC⟩ := unleave_e2_split
  rw [coreR_stock, coreR_opt, hU, hC, low410_split]
  repeat rw (config := { transparency := .reducible }) [append_assoc_op]
  exact rel_shaped_rev (Shadow7.exitRestoreP 410 true) (unpackW true 410 400)
    unparkFlags410Seg lowOrientCut410Seg_51
    ParkEndpoint410.parkInvP410 (inverse (leaveClose15E (start15E e2)))
    (fE 425 (pairRange 477 837 7)) (fE 425 (pairRange 477 837 7)).reverse
    T core380RTail
    cancel_e2_rev (mc_fE _ _) (by rw [fE_list_rev, mc_fE]) (tc_fE7 _ _ _) (tc_rev7 _ _ _)

/-! ## Rows. `phiSeg132'` is injective on the stock core, which adds only domain wires. -/

theorem dom132_mem {q : Nat}
    (h : (395 ≤ q ∧ q < 494) ∨ (786 ≤ q ∧ q < 919) ∨ (1556 ≤ q ∧ q < 1690)) :
    q ∈ coreDomList132.toFinset := by
  simp only [coreDomList132, List.mem_toFinset, List.mem_append, List.mem_range'_1]
  omega

theorem wires_low410_dom : wires lowOrientCut410Seg ⊆ coreDomList132.toFinset := by
  intro q hq
  have h := swapRegs_wires 425 (List.range' 426 58) (List.range' 786 58) q (by
    simpa [lowOrientCut410Seg] using hq)
  rcases h with rfl | hxs | hys
  · exact dom132_mem (Or.inl ⟨by omega, by omega⟩)
  · have hb := (List.mem_range'_1 (m := q) (s := 426) (n := 58)).1 hxs
    exact dom132_mem (Or.inl ⟨by omega, by omega⟩)
  · have hb := (List.mem_range'_1 (m := q) (s := 786) (n := 58)).1 hys
    exact dom132_mem (Or.inr (Or.inl ⟨by omega, by omega⟩))

theorem wires_flags410_dom : wires parkFlags410Seg ⊆ coreDomList132.toFinset := by
  have h : StairSiteAvoidance.allSites
      (fun q => (decide (395 ≤ q) && decide (q < 494)) ||
                (decide (786 ≤ q) && decide (q < 919)) ||
                (decide (1556 ≤ q) && decide (q < 1690)))
      parkFlags410Seg = true := by decide +kernel
  intro q hq
  have h0 := StairSiteAvoidance.allSites_sound h q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h0
  rcases h0 with (h1 | h2) | h3
  · exact dom132_mem (Or.inl h1)
  · exact dom132_mem (Or.inr (Or.inl h2))
  · exact dom132_mem (Or.inr (Or.inr h3))

theorem coreF_walk_split :
    core380To410F = core380Pre ++
      (leave15EC e2 ++ (ParkEndpoint410.parkP410 ++
        (packW true 410 400 ++ Shadow7.exitLoadP 410 true))) := by
  unfold core380To410F core380To410FL core380Pre
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc]

theorem wires_left {A B : Program} {S : Finset Wire}
    (h : wires (A ++ B) ⊆ S) : wires A ⊆ S := by
  intro q hq
  apply h
  rw [wires_append]
  exact Finset.mem_union_left _ hq

theorem wires_right {A B : Program} {S : Finset Wire}
    (h : wires (A ++ B) ⊆ S) : wires B ⊆ S := by
  intro q hq
  apply h
  rw [wires_append]
  exact Finset.mem_union_right _ hq

theorem mem_wires_or {q : Wire} {A B : Program} (h : q ∈ wires (A ++ B)) :
    q ∈ wires A ∨ q ∈ wires B := by
  rw [wires_append, Finset.mem_union] at h
  exact h

/-- Opaque `wires_append`: the kernel must not induct on a concrete program. -/
theorem wires_append_op (p q : Program) : wires (p ++ q) = wires p ∪ wires q :=
  wires_append p q

attribute [irreducible] wires_append_op

theorem mem_flat {ps : List Program} {q : Wire} (h : q ∈ wires ps.flatten) :
    ∃ X ∈ ps, q ∈ wires X := by
  induction ps with
  | nil => simp [wires] at h
  | cons X xs ih =>
    rw [List.flatten_cons, wires_append_op, Finset.mem_union] at h
    rcases h with h1 | h2
    · exact ⟨X, List.mem_cons_self, h1⟩
    · obtain ⟨Y, hY, hqY⟩ := ih h2
      exact ⟨Y, List.mem_cons_of_mem _ hY, hqY⟩

theorem sub_flat {X : Program} {ps : List Program} (hX : X ∈ ps) :
    wires X ⊆ wires ps.flatten := by
  intro q hq
  induction ps with
  | nil => cases hX
  | cons Y ys ih =>
    rw [List.flatten_cons, wires_append_op, Finset.mem_union]
    rcases List.mem_cons.mp hX with rfl | hX
    · exact Or.inl hq
    · exact Or.inr (ih hX)

attribute [irreducible] mem_flat sub_flat

section
attribute [local irreducible] wires

theorem wires_core380F' : wires core380To410F' ⊆ coreDomList132.toFinset := by
  intro q hq
  have hq' : q ∈ wires core380To410FL'.flatten := by
    unfold core380To410F' at hq
    exact hq
  obtain ⟨X, hX, hqX⟩ := mem_flat hq'
  have hbase : wires core380To410F ⊆ coreDomList132.toFinset := core_segments_dom.1
  by_cases hlow : X = lowOrientCut410Seg
  · subst hlow
    exact wires_low410_dom hqX
  by_cases hflag : X = parkFlags410Seg
  · subst hflag
    exact wires_flags410_dom hqX
  apply hbase
  have hX0 : X ∈ core380To410FL := by
    unfold core380To410FL' at hX
    unfold core380To410FL
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hX ⊢
    tauto
  exact sub_flat hX0 hqX

theorem phi_core380F' :
    ∀ a ∈ wires core380To410F', ∀ b ∈ wires core380To410F',
      phiSeg132' a = phiSeg132' b → a = b := by
  intro a ha b hb heq
  exact phiSeg132'_inj a (List.mem_toFinset.mp (wires_core380F' ha))
    b (List.mem_toFinset.mp (wires_core380F' hb)) heq

end

theorem rel_cutRow380Div : Rel 14 cutRow380Div_Opt cutRow380Div := by
  unfold cutRow380Div_Opt cutRow380Div
  exact Rel_cong_left (Rel_cong_left (Rel_cong_left
    (Rel_cong_last (rel395_renameOn_op _ rel_core380F phi_core380F'))))

/-! Reverse core domain, for the multiply row. -/

theorem coreR_walk_split :
    core380To410R =
      (Shadow7.exitRestoreP 410 true ++ (unpackW true 410 400 ++
        (ParkEndpoint410.parkInvP410 ++ unleave15EC e2))) ++
      core380RTail := by
  unfold core380To410R core380To410RL core380RTail
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc]

theorem wires_unpark410_dom : wires unparkFlags410Seg ⊆ coreDomList132.toFinset := by
  have h : StairSiteAvoidance.allSites
      (fun q => (decide (395 ≤ q) && decide (q < 494)) ||
                (decide (786 ≤ q) && decide (q < 919)) ||
                (decide (1556 ≤ q) && decide (q < 1690)))
      unparkFlags410Seg = true := by decide +kernel
  intro q hq
  have h0 := StairSiteAvoidance.allSites_sound h q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h0
  rcases h0 with (h1 | h2) | h3
  · exact dom132_mem (Or.inl h1)
  · exact dom132_mem (Or.inr (Or.inl h2))
  · exact dom132_mem (Or.inr (Or.inr h3))

theorem mem_skip2 {α : Type} {x a b : α} {pre post : List α}
    (h : x ∈ pre ++ ([a, b] ++ post)) (ha : ¬ x = a) (hb : ¬ x = b) :
    x ∈ pre ++ post := by
  rw [List.mem_append] at h
  rcases h with h | h
  · exact List.mem_append.mpr (Or.inl h)
  · rw [List.mem_append] at h
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd rfl ha
      · rcases List.mem_cons.mp h with rfl | h
        · exact absurd rfl hb
        · cases h
    · exact List.mem_append.mpr (Or.inr h)

section
attribute [local irreducible] wires

theorem wires_core380R' : wires core380To410R' ⊆ coreDomList132.toFinset := by
  intro q hq
  have hq' : q ∈ wires core380To410RL'.flatten := by
    unfold core380To410R' at hq
    exact hq
  obtain ⟨X, hX, hqX⟩ := mem_flat hq'
  have hbase : wires core380To410R ⊆ coreDomList132.toFinset := core_segments_dom.2.1
  by_cases hlow : X = lowOrientCut410Seg
  · subst hlow
    exact wires_low410_dom hqX
  by_cases hun : X = unparkFlags410Seg
  · subst hun
    exact wires_unpark410_dom hqX
  apply hbase
  have hX0 : X ∈ core380To410RL := by
    have hL' : core380To410RL' =
        [Shadow7.exitRestoreP 410 true, unpackW true 410 400] ++
        ([unparkFlags410Seg, lowOrientCut410Seg] ++
          ([ParkEndpoint410.parkInvP410, unleave15EC e2] ++
            (interiorBodyR true (.end15 2) ++
              (edge12.newR ++
                [TickCut15E.unrouted15EHigh e1 1 14, unrouted15E e1 0 1,
                  EnterJ15E.enterInvP15E e1])))) := by
      unfold core380To410RL'
      repeat rw (config := { transparency := .reducible }) [append_assoc_op]
      rfl
    have hL : core380To410RL =
        [Shadow7.exitRestoreP 410 true, unpackW true 410 400] ++
          ([ParkEndpoint410.parkInvP410, unleave15EC e2] ++
            (interiorBodyR true (.end15 2) ++
              (edge12.newR ++
                [TickCut15E.unrouted15EHigh e1 1 14, unrouted15E e1 0 1,
                  EnterJ15E.enterInvP15E e1]))) := by
      unfold core380To410RL
      repeat rw (config := { transparency := .reducible }) [append_assoc_op]
      rfl
    rw [hL'] at hX
    rw [hL]
    exact mem_skip2 hX hun hlow
  exact sub_flat hX0 hqX

theorem phi_core380R' :
    ∀ a ∈ wires core380To410R', ∀ b ∈ wires core380To410R',
      phiSeg132' a = phiSeg132' b → a = b := by
  intro a ha b hb heq
  exact phiSeg132'_inj a (List.mem_toFinset.mp (wires_core380R' ha))
    b (List.mem_toFinset.mp (wires_core380R' hb)) heq

end

theorem rel_cutRow380Mul : Rel 14 cutRow380Mul_Opt cutRow380Mul := by
  unfold cutRow380Mul_Opt cutRow380Mul
  exact Rel_cong_left (Rel_cong_left
    (Rel_cong_last (rel395_renameOn_op _ rel_core380R phi_core380R')))

/-! ## B-only heads. Archive stays the VA archive, so this is not skeleton `Rel 90` / `Rel 92` (h31 C1 + C2).

The VA builders are the skeleton bodies, so a later `exact` sees the same program. -/

def core450FY_A : Program :=
  Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e4 ++ (TailB3_h31.coreL450FY_h31.drop 2).flatten

def core450RY_A : Program :=
  (TailB3_h31.coreL450RY_h31.take 10).flatten ++ Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e4

def archiveSeg450Div_A : Program :=
  let cp := checkpointPrimitives
  let w := StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf 426)
  let f := History5.historyMap w 425
  unpack425BodyG0 ++
    renameProgram (rowSwapPerm24 87)
      (renameProgram TailB2.phiSeg87' core450FY_A ++ cp.orient 450 ++ TailB2.ArchiveSeg88.loadP) ++
    move12_87_62 ++
    renameProgram (rowSwapPerm24 62) (cp.pack 62) ++
    renameProgram (MeasuredCodec5.label f) PackCutTrip.E138

def archiveSeg450Mul_A : Program :=
  let cp := checkpointPrimitives
  let w := PackCutExitRows.segW 425
  let f := History5.historyMap w 425
  renameProgram (rowSwapPerm24 62) (cp.unpack 62) ++
    move12_62_87 ++
    renameProgram (rowSwapPerm24 87)
      (TailB2.ArchiveSeg88.restoreP ++ cp.orientR 450 ++
        renameProgram (MeasuredCodec5.label f) PackCutExit.D26 ++
        renameProgram TailB2.phiSeg87' core450RY_A) ++
    pack425BodyG0

def entryTailPrefixVA : Program :=
  group75SignExt24 true ++ cutRow380Div ++ cutRow410Div_Opt ++
    (archiveSeg450Div_A ++ archivePacketsExt24F) ++
    W4_Q1518_Assembly.cutRowHighDiv 62 47 450 465 90 3 ++
    W4_Q1518_Assembly.cutRowHighDiv 47 32 465 480 93 3 ++
    W4_Q1518_Assembly.cutRowHighDiv 32 22 480 490 96 2 ++
    W4_Q1518_Assembly.cutRowHighDiv 22 12 490 500 98 2 ++ forwardLastExt24

def entryFieldVA : Program :=
  StairSchedule.fieldRename
    (firstPacketQ1518 true ++ FourScratchWindow.clearProgram ++
      renameProgram Prefix1590.borrow entryTailPrefixVA) ++
    WindowFieldParity.setup ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename entryLowSuffixQ1518 ++
    StairSchedule.hostedX ++ WindowFieldParity.setup

def exitHeadSuffixVA : Program :=
  reverseLastExt24 ++
    W4_Q1518_Assembly.cutRowHighMul 22 12 490 500 98 2 ++
    W4_Q1518_Assembly.cutRowHighMul 32 22 480 490 96 2 ++
    W4_Q1518_Assembly.cutRowHighMul 47 32 465 480 93 3 ++
    W4_Q1518_Assembly.cutRowHighMul 62 47 450 465 90 3 ++
    (archivePacketsExt24R ++ archiveSeg450Mul_A) ++ cutRow410Mul_Opt ++ cutRow380Mul ++
    group75SignExt24 false

def exitFieldVA : Program :=
  WindowFieldParity.setup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename exitLowPrefixQ1518 ++
    WindowFieldParity.setup ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename
      (renameProgram Prefix1590.borrow exitHeadSuffixVA ++ FourScratchWindow.unprefix ++
        firstPacketQ1518 false)


def entryTailPrefixB : Program :=
  group75SignExt24 true ++ cutRow380Div_Opt ++ cutRow410Div_Opt ++
    (archiveSeg450Div_A ++ archivePacketsExt24F) ++
    W4_Q1518_Assembly.cutRowHighDiv 62 47 450 465 90 3 ++ W4_Q1518_Assembly.cutRowHighDiv 47 32 465 480 93 3 ++
    W4_Q1518_Assembly.cutRowHighDiv 32 22 480 490 96 2 ++ W4_Q1518_Assembly.cutRowHighDiv 22 12 490 500 98 2 ++ forwardLastExt24

def entryFieldB : Program :=
  StairSchedule.fieldRename
    (firstPacketQ1518 true ++ FourScratchWindow.clearProgram ++
      renameProgram Prefix1590.borrow entryTailPrefixB) ++
    WindowFieldParity.setup ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename entryLowSuffixQ1518 ++
    StairSchedule.hostedX ++ WindowFieldParity.setup

def exitHeadSuffixB : Program :=
  reverseLastExt24 ++
    W4_Q1518_Assembly.cutRowHighMul 22 12 490 500 98 2 ++ W4_Q1518_Assembly.cutRowHighMul 32 22 480 490 96 2 ++
    W4_Q1518_Assembly.cutRowHighMul 47 32 465 480 93 3 ++ W4_Q1518_Assembly.cutRowHighMul 62 47 450 465 90 3 ++
    (archivePacketsExt24R ++ archiveSeg450Mul_A) ++ cutRow410Mul_Opt ++ cutRow380Mul_Opt ++
    group75SignExt24 false

def exitFieldB : Program :=
  WindowFieldParity.setup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename exitLowPrefixQ1518 ++
    WindowFieldParity.setup ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename
      (renameProgram Prefix1590.borrow exitHeadSuffixB ++ FourScratchWindow.unprefix ++
        firstPacketQ1518 false)

def divHeadOf (walk entry : Program) : Program :=
  renameProgram phaseHost (Stair44Kernel.firstR ++ walk ++ firstPack380Tail) ++
    entry ++ renameProgram phaseHost Stair44Outer.reverseEnd

def divHeadVA : Program := divHeadOf walkTrue380F entryFieldVA
def divHeadB : Program := divHeadOf walkTrue380F_Opt entryFieldB

def mulRawOf (field walk : Program) (k : Nat) : Program :=
  renameProgram phaseHost (Stair44Kernel.firstR ++ walkFalse450Ext24F_h31 54 ++ Stair44Outer.forwardEnd) ++
    field ++ renameProgram phaseHost (firstUnpack380Head ++ walk ++
      renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k))

def mulRawVA (k : Nat) : Program := mulRawOf exitFieldVA walkTrue380R k
def mulRawB (k : Nat) : Program := mulRawOf exitFieldB walkTrue380R_Opt k

theorem rel_tail380 : Rel 14 entryTailPrefixB entryTailPrefixVA := by
  unfold entryTailPrefixB entryTailPrefixVA
  exact Rel_cong_left (Rel_cong_left (Rel_cong_left (Rel_cong_left (Rel_cong_left
    (Rel_cong_left (Rel_cong_left (Rel_cong_last rel_cutRow380Div)))))))

theorem rel_field {k : Nat} {P Q : Program} (h : Rel k P Q) :
    Rel k (fieldRename P) (fieldRename Q) := by
  unfold fieldRename parityRename
  exact rel395_rename_op _ (Equiv.injective (Equiv.swap FrontierEntry1591Field.work
      FrontierEntry1591Field.host))
    (rel395_rename_op _ hostSwap_injective h)

attribute [irreducible] rel_field

theorem rel_entry380 : Rel 14 entryFieldB entryFieldVA := by
  unfold entryFieldB entryFieldVA
  exact Rel_cong_left (Rel_cong_left (Rel_cong_left (Rel_cong_left (Rel_cong_left (Rel_cong_left
    (rel_field (Rel_cong_last (rel395_rename_op _ (Equiv.injective borrow) rel_tail380))))))))

theorem rel_divB : Rel 28 divHeadB divHeadVA := by
  unfold divHeadB divHeadVA divHeadOf
  have hEntry : Rel 14 (divHeadOf walkTrue380F_Opt entryFieldB)
      (divHeadOf walkTrue380F_Opt entryFieldVA) :=
    Rel_cong_mid rel_entry380
  have hWalk : Rel 14 (divHeadOf walkTrue380F_Opt entryFieldVA)
      (divHeadOf walkTrue380F entryFieldVA) :=
    Rel_cong_head (rel395_rename_op _ phaseHost.injective (Rel_cong_mid rel_walk380F))
  exact (hEntry.trans hWalk).cast (by omega)

theorem rel_tail380R : Rel 14 exitHeadSuffixB exitHeadSuffixVA := by
  unfold exitHeadSuffixB exitHeadSuffixVA
  exact Rel_cong_mid rel_cutRow380Mul

theorem rel_exit380 : Rel 14 exitFieldB exitFieldVA := by
  unfold exitFieldB exitFieldVA
  exact Rel_cong_last (rel_field (Rel_cong_head
    (rel395_rename_op _ (Equiv.injective borrow) rel_tail380R)))

theorem rel_mulB (k : Nat) : Rel 28 (mulRawB k) (mulRawVA k) := by
  unfold mulRawB mulRawVA mulRawOf
  have hField : Rel 14 (mulRawOf exitFieldB walkTrue380R_Opt k)
      (mulRawOf exitFieldVA walkTrue380R_Opt k) :=
    Rel_cong_mid rel_exit380
  have hWalk : Rel 14 (mulRawOf exitFieldVA walkTrue380R_Opt k)
      (mulRawOf exitFieldVA walkTrue380R k) :=
    Rel_cong_last (rel395_rename_op _ phaseHost.injective (Rel_cong_mid rel_walk380R))
  exact (hField.trans hWalk).cast (by omega)

/-! ## Exact T and M. Each site drops 14 T and 0 M; a B-only head drops 28 T and 0 M. -/

theorem walk380F_counts :
    toffoliCount walkTrue380F_Opt + 14 = toffoliCount walkTrue380F ∧
      measurementCount walkTrue380F_Opt = measurementCount walkTrue380F :=
  ⟨rel_walk380F.tc_eq, rel_walk380F.mc_eq⟩

theorem walk380R_counts :
    toffoliCount walkTrue380R_Opt + 14 = toffoliCount walkTrue380R ∧
      measurementCount walkTrue380R_Opt = measurementCount walkTrue380R :=
  ⟨rel_walk380R.tc_eq, rel_walk380R.mc_eq⟩

theorem core380F_counts :
    toffoliCount core380To410F_Opt + 14 = toffoliCount core380To410F' ∧
      measurementCount core380To410F_Opt = measurementCount core380To410F' :=
  ⟨rel_core380F.tc_eq, rel_core380F.mc_eq⟩

theorem core380R_counts :
    toffoliCount core380To410R_Opt + 14 = toffoliCount core380To410R' ∧
      measurementCount core380To410R_Opt = measurementCount core380To410R' :=
  ⟨rel_core380R.tc_eq, rel_core380R.mc_eq⟩

theorem cutRow380_counts :
    toffoliCount cutRow380Div_Opt + 14 = toffoliCount cutRow380Div ∧
      measurementCount cutRow380Div_Opt = measurementCount cutRow380Div ∧
      toffoliCount cutRow380Mul_Opt + 14 = toffoliCount cutRow380Mul ∧
      measurementCount cutRow380Mul_Opt = measurementCount cutRow380Mul :=
  ⟨rel_cutRow380Div.tc_eq, rel_cutRow380Div.mc_eq, rel_cutRow380Mul.tc_eq, rel_cutRow380Mul.mc_eq⟩

theorem divB_counts :
    toffoliCount divHeadB + 28 = toffoliCount divHeadVA ∧
      measurementCount divHeadB = measurementCount divHeadVA :=
  ⟨rel_divB.tc_eq, rel_divB.mc_eq⟩

theorem mulB_counts (k : Nat) :
    toffoliCount (mulRawB k) + 28 = toffoliCount (mulRawVA k) ∧
      measurementCount (mulRawB k) = measurementCount (mulRawVA k) :=
  ⟨(rel_mulB k).tc_eq, (rel_mulB k).mc_eq⟩

end ECDSAAdd.Entrant.N1Cuts404
end

section
-- pasted module W4_N1_RelC.lean

/-!
# N+1 Breakthrough C: Fredkin² = I at tick 450 (C1 + C2), division and multiplication heads

The C1 + C2 junction is kaankolcu's (ef719e7a). The h31 re-lift (8-pair C2, J, Dec 7) follows terrapinelf's
`Junction450` (`ps31u` / `ps32u`, `oH` / `oM1` / `oM2`, `jDiv_rel`, `jMul_rel`): the same pairs, in this file's frame.

h31 frame (`MainH31`, namespace `MergeCut_h31`): the e5 leave block ends with the 8 pairs
`ps88 = (497..504, 817..824)` (h34: 5 pairs `(500..504, 820..824)`), cut away in `leaveXE5_h31` / `unleaveXE5_h31`.
The orient cuts `orient450_cut31` (division `.v1a`) and `orientR450_cut32` keep pairs 0..30 of every column.
Exact sizes: the division head drops 62 T (23 + 8 portal/leave Fredkins and their 23 + 8 twins in `orient 450`),
the multiplication head 64 T (24 + 8 and twins in `orientR 450`). 0 M. Against the h34 junction (56 / 58 T) that
is 6 T more each way, 12 T in all.

Method (the MainM0 exit-425 template `physO` / `exitT_eqv`):
1. Walk frame: inside `core450FY_A` (`core450RY_A`) the 31 (32) cancelled Fredkins commute to the end (front),
   giving `Rel 0 (core450FY_Opt_h31 false ++ G) core450FY_A`.
2. `rel395_renameOn` lifts it by `phiSeg87'` (injective on `coreDomList'`). `phiSeg87'` of `G` is `fE 465 pk`.
3. Kernel frame: `orient 450` regroups column-major into `kept ++ passT 465 qD ++ tail`; `fE 465 pk` passes the
   kept part (read-only control 465) and cancels the `passT` block (`cancel_rev`).
4. `rowSwapPerm24 87` is a permutation; the rest is `Rel` congruence. Composed with n1-cuts404's `rel_divB` /
   `rel_mulB` this gives the skeleton's `Rel 90` / `Rel 92` (h34: 84 / 86).
No `rfl` / `decide` over a whole head, a walk, `leaveE5C` or the portals: `decide` runs only on `orient 450`,
`orientR 450`, the 138-gate `D26` copy and short pair lists.
-/

set_option maxRecDepth 8192

namespace ECDSAAdd.Entrant.N1RelC

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField Baselines ControlledPointLayout CompressedPointDialog StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer StairConcreteAssembly StairPacket StairPacket.Shadow20 StairPacket.Shadow20.MergeCut W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge W4_Q1518_Assembly W4_Q1518_Late450 W3_Assembly Rolling1588Lifetime StairSchedule Prefix1590

/-! ## Small generic helpers -/

theorem drop_front' {P : Program} (k : Eqv P []) (hP : GateOnly P) (X : Program) : Eqv (P ++ X) X := by
  have a := Eqv.appL (Q := X) k hP (by intro k hk; simp at hk)
  rwa [List.nil_append] at a

theorem fE_app' (c : Wire) (a b : List (Wire × Wire)) : fE c (a ++ b) = fE c a ++ fE c b := by
  simp [fE]

/-- Mirror of `cancel_rev` (the `fR` block first). -/
theorem cancel_fwd (c : Wire) (ps : List (Wire × Wire)) (h : MergeCut.Good [c] ps) :
    Eqv (ps.flatMap (fR c) ++ fE c ps.reverse) [] := by
  induction ps with
  | nil => exact Eqv.refl _
  | cons p ps ih =>
    obtain ⟨hca, hcb, hab, _, _, _⟩ := good1 h
    have rest := ih (good_tail h)
    have cs := cswap_cancel' c p.1 p.2 hca hcb hab
    have e1 : (p :: ps).flatMap (fR c) ++ fE c (p :: ps).reverse =
        fR c p ++ ((ps.flatMap (fR c) ++ fE c ps.reverse) ++ fE c [p]) := by
      simp [fE, List.flatMap_append, List.append_assoc]
    rw [e1]
    have gF : GateOnly (ps.flatMap (fR c) ++ fE c ps.reverse) :=
      gate_app.mpr ⟨gate_csl _ _, gate_ce _ _⟩
    have a1 : Eqv ((ps.flatMap (fR c) ++ fE c ps.reverse) ++ fE c [p]) (fE c [p]) :=
      drop_front' rest gF _
    refine (Eqv.appR a1).trans ?_
    exact cs

theorem rename_app (f : Wire → Wire) (p q : Program) :
    renameProgram f (p ++ q) = renameProgram f p ++ renameProgram f q := by
  simp [renameProgram]

theorem rename_fE (f : Wire → Wire) (c : Wire) (ps : List (Wire × Wire)) :
    renameProgram f (fE c ps) = fE (f c) (ps.map fun p => (f p.1, f p.2)) := by
  induction ps with
  | nil => simp [fE, renameProgram]
  | cons p ps ih =>
    have e : fE c (p :: ps) = [.CX p.1 p.2, .CCX c p.2 p.1, .CX p.1 p.2] ++ fE c ps := by simp [fE]
    have e' : fE (f c) ((p :: ps).map fun p => (f p.1, f p.2)) =
        [.CX (f p.1) (f p.2), .CCX (f c) (f p.2) (f p.1), .CX (f p.1) (f p.2)] ++
          fE (f c) (ps.map fun p => (f p.1, f p.2)) := by simp [fE]
    rw [e, e', rename_app, ih]
    rfl

/-! ## Kernel frame, division: `orient 450` and the 31 cancelled pairs

`orient 450` is column-major over 62 pairs: `CX b a` (0..61), `CCX 465 a b` (62..123, slot 62 is `CX 465 1051`),
`CX b a` (124..185), then `CX 528 1752; measureX 528`. `orient450_cut31` keeps pairs 0..30 of each column
(h31: slots 31..38 are the 8 leave pairs `qA`, slots 39..61 the 23 portal pairs `qB`). -/

/-- h31: the kernel images (`phiSeg87'`) of the 8 leave pairs `MergeCut_h31.ps88` (h34: the last 5 of these). -/
def qA : List (Wire × Wire) :=
  [(497, 1206), (498, 1211), (499, 1216), (500, 1221), (501, 1226), (502, 1231), (503, 1236), (504, 1241)]
def qB : List (Wire × Wire) :=
  [(505, 1246), (506, 1251), (507, 1256), (508, 1261), (509, 1266), (510, 1271), (511, 1276), (512, 1281),
   (513, 1286), (514, 1291), (515, 1296), (516, 1812), (517, 1807), (518, 1802), (519, 1797), (520, 1792),
   (521, 1787), (522, 1782), (523, 1777), (524, 1772), (525, 1767), (526, 1762), (2425, 1757)]
/-- The 31 pairs `orient 450` drops (slots 31..61 of each column), in `fR` orientation. -/
def qD : List (Wire × Wire) := qA ++ qB

def oK1 : Program := (checkpointPrimitives.orient 450).take 31
def oK2 : Program := ((checkpointPrimitives.orient 450).drop 62).take 31
def oK3 : Program := ((checkpointPrimitives.orient 450).drop 124).take 31
def oT : Program := (checkpointPrimitives.orient 450).drop 186
def oxD : Program := qD.map fun p => Instr.CX p.2 p.1
def oyD : Program := qD.map fun p => Instr.CCX 465 p.1 p.2
def oK : Program := oK1 ++ (oK2 ++ oK3)

theorem orientD_facts :
    checkpointPrimitives.orient 450 = oK1 ++ (oxD ++ (oK2 ++ (oyD ++ (oK3 ++ (oxD ++ oT))))) ∧
    niMask oxD oK2 = true ∧ niMask (oxD ++ oyD) oK3 = true ∧ oK.all isGate = true ∧
    niMask (fE 465 (qA ++ qB.reverse)) oK = true ∧
    niMask (fE 465 qA) (fE 465 qB.reverse) = true := by
  decide +kernel

theorem goodD : MergeCut.Good [465] qD ∧ MergeCut.Good [465] qA := by
  unfold MergeCut.Good; decide +kernel

theorem orientD_cut : orient450_cut31 = oK ++ oT := by
  unfold orient450_cut31 oK oK1 oK2 oK3 oT
  simp only [List.append_assoc]

theorem gate_oK : GateOnly oK := fun i hi => List.all_eq_true.mp orientD_facts.2.2.2.1 i hi

/-- Column-major regroup: `orient 450 ≡ kept ++ (31 swaps ++ tail)`. -/
theorem orientD_split : Eqv (checkpointPrimitives.orient 450) (oK ++ (qD.flatMap (fR 465) ++ oT)) := by
  obtain ⟨hO, n1, n2, _, _, _⟩ := orientD_facts
  have gX : GateOnly oxD := gate_map _ _ (fun _ => rfl)
  have gY : GateOnly oyD := gate_map _ _ (fun _ => rfl)
  have gK := gate_oK
  have gK2 : GateOnly oK2 := fun i hi => gK i (by unfold oK; simp [hi])
  have gK3 : GateOnly oK3 := fun i hi => gK i (by unfold oK; simp [hi])
  have c1 := commP oxD oK2 gX gK2 (niMask_sound _ _ n1)
  have c2 := commP (oxD ++ oyD) oK3 (gate_app.mpr ⟨gX, gY⟩) gK3 (niMask_sound _ _ n2)
  rw [hO]
  have s1 : Eqv (oK1 ++ (oxD ++ (oK2 ++ (oyD ++ (oK3 ++ (oxD ++ oT))))))
      (oK1 ++ (oK2 ++ ((oxD ++ oyD) ++ (oK3 ++ (oxD ++ oT))))) := by
    have e : oxD ++ (oK2 ++ (oyD ++ (oK3 ++ (oxD ++ oT)))) = (oxD ++ oK2) ++ (oyD ++ (oK3 ++ (oxD ++ oT))) := by
      simp only [List.append_assoc]
    have e' : oK2 ++ ((oxD ++ oyD) ++ (oK3 ++ (oxD ++ oT))) = (oK2 ++ oxD) ++ (oyD ++ (oK3 ++ (oxD ++ oT))) := by
      simp only [List.append_assoc]
    rw [e, e']
    exact Eqv.appR (Eqv.appL c1 (gate_app.mpr ⟨gX, gK2⟩) (gate_app.mpr ⟨gK2, gX⟩))
  have s2 : Eqv (oK1 ++ (oK2 ++ ((oxD ++ oyD) ++ (oK3 ++ (oxD ++ oT)))))
      (oK1 ++ (oK2 ++ (oK3 ++ (passT 465 qD ++ oT)))) := by
    have hT : passT 465 qD = (oxD ++ oyD) ++ oxD := rfl
    have e : (oxD ++ oyD) ++ (oK3 ++ (oxD ++ oT)) = ((oxD ++ oyD) ++ oK3) ++ (oxD ++ oT) := by
      simp only [List.append_assoc]
    have e' : oK3 ++ (passT 465 qD ++ oT) = (oK3 ++ (oxD ++ oyD)) ++ (oxD ++ oT) := by
      rw [hT]; simp only [List.append_assoc]
    rw [e, e']
    exact Eqv.appR (Eqv.appR (Eqv.appL c2 (gate_app.mpr ⟨gate_app.mpr ⟨gX, gY⟩, gK3⟩)
      (gate_app.mpr ⟨gK3, gate_app.mpr ⟨gX, gY⟩⟩)))
  have s3 : Eqv (oK1 ++ (oK2 ++ (oK3 ++ (passT 465 qD ++ oT)))) (oK ++ (qD.flatMap (fR 465) ++ oT)) := by
    have e : oK1 ++ (oK2 ++ (oK3 ++ (passT 465 qD ++ oT))) = oK ++ (passT 465 qD ++ oT) := by
      unfold oK; simp only [List.append_assoc]
    rw [e]
    exact Eqv.appR (Eqv.appL (passT_seq 465 qD goodD.1) (gate_passT _ _) (gate_csl _ _))
  exact s1.trans (s2.trans s3)

/-- The kernel-frame cancel: `fE 465 (qA ++ qB.reverse)` (the image of the walk-frame block) meets its twins. -/
theorem orientD_eqv :
    Eqv (fE 465 (qA ++ qB.reverse) ++ checkpointPrimitives.orient 450) orient450_cut31 := by
  obtain ⟨_, _, _, _, n3, n4⟩ := orientD_facts
  have gP : GateOnly (fE 465 (qA ++ qB.reverse)) := gate_ce _ _
  have gF : GateOnly (qD.flatMap (fR 465)) := gate_csl _ _
  refine (Eqv.appR orientD_split).trans ?_
  -- move the block past the kept part
  have c := commP (fE 465 (qA ++ qB.reverse)) oK gP gate_oK (niMask_sound _ _ n3)
  have s1 : Eqv (fE 465 (qA ++ qB.reverse) ++ (oK ++ (qD.flatMap (fR 465) ++ oT)))
      (oK ++ (fE 465 (qA ++ qB.reverse) ++ (qD.flatMap (fR 465) ++ oT))) := by
    have e : fE 465 (qA ++ qB.reverse) ++ (oK ++ (qD.flatMap (fR 465) ++ oT)) =
        (fE 465 (qA ++ qB.reverse) ++ oK) ++ (qD.flatMap (fR 465) ++ oT) := by simp only [List.append_assoc]
    have e' : oK ++ (fE 465 (qA ++ qB.reverse) ++ (qD.flatMap (fR 465) ++ oT)) =
        (oK ++ fE 465 (qA ++ qB.reverse)) ++ (qD.flatMap (fR 465) ++ oT) := by simp only [List.append_assoc]
    rw [e, e']
    exact Eqv.appL c (gate_app.mpr ⟨gP, gate_oK⟩) (gate_app.mpr ⟨gate_oK, gP⟩)
  refine s1.trans ?_
  -- reorder the block to `fE 465 qD.reverse`
  have hrev : Eqv (fE 465 (qA ++ qB.reverse)) (fE 465 qD.reverse) := by
    rw [fE_app', show qD.reverse = qB.reverse ++ qA.reverse by simp [qD]]
    rw [fE_app']
    have c4 := commP (fE 465 qA) (fE 465 qB.reverse) (gate_ce _ _) (gate_ce _ _) (niMask_sound _ _ n4)
    refine c4.trans ?_
    exact Eqv.appR (fE_rev 465 qA goodD.2).symm
  have s2 : Eqv (oK ++ (fE 465 (qA ++ qB.reverse) ++ (qD.flatMap (fR 465) ++ oT)))
      (oK ++ (fE 465 qD.reverse ++ (qD.flatMap (fR 465) ++ oT))) :=
    Eqv.appR (Eqv.appL hrev gP (gate_ce _ _))
  refine s2.trans ?_
  have k := cancel_rev 465 qD goodD.1
  have a := drop_front' k (gate_app.mpr ⟨gate_ce _ _, gF⟩) oT
  rw [List.append_assoc] at a
  rw [orientD_cut]
  exact Eqv.appR a

theorem relK_div : Rel 62 orient450_cut31 (fE 465 (qA ++ qB.reverse) ++ checkpointPrimitives.orient 450) where
  run_eq m s := (orientD_eqv m s).symm
  mc_eq := by decide +kernel
  tc_eq := by decide +kernel
  wires_sub := sub_mask _ _ (by decide +kernel)
  slots_le := by decide +kernel
  phys _ := physicalGateCheck_correct _ (by decide +kernel)

/-! ## Generic `Rel` glue (all atoms are variables, so no kernel unfolding) -/

theorem rel0_div_gen (X F Y T G W : Program)
    (hFY : Eqv (F ++ Y) (Y ++ F)) (hFT : Eqv (F ++ T) (T ++ F)) (hW : Eqv ((F ++ G) ++ W) (W ++ (F ++ G)))
    (mF : measurementCount F = 0) (gF : GateOnly F) (gT : GateOnly T) :
    Rel 0 (X ++ (Y ++ (T ++ (W ++ (F ++ G))))) (X ++ (F ++ (Y ++ (T ++ (G ++ W))))) where
  run_eq m s := by
    have s1 : Eqv (F ++ (Y ++ (T ++ (G ++ W)))) (Y ++ (F ++ (T ++ (G ++ W)))) := by
      have hm : measurementCount (F ++ Y) = measurementCount (Y ++ F) := by
        simp only [measurementCount_append]; omega
      have a := Eqv.appLm (Q := T ++ (G ++ W)) hFY hm
      simpa only [List.append_assoc] using a
    have s2 : Eqv (F ++ (T ++ (G ++ W))) (T ++ (F ++ (G ++ W))) := by
      have a := Eqv.appL (Q := G ++ W) hFT (gate_app.mpr ⟨gF, gT⟩) (gate_app.mpr ⟨gT, gF⟩)
      simpa only [List.append_assoc] using a
    have s3 : Eqv (F ++ (G ++ W)) (W ++ (F ++ G)) := by
      simpa only [List.append_assoc] using hW
    have h := (Eqv.appR (P := X) (s1.trans (Eqv.appR (P := Y) (s2.trans (Eqv.appR (P := T) s3)))))
    exact (h m s).symm
  mc_eq := by simp only [measurementCount_append]; omega
  tc_eq := by simp only [toffoliCount_append]; omega
  wires_sub := by
    intro q hq
    simp only [wires_append, Finset.mem_union] at hq ⊢
    tauto
  slots_le := by simp only [gateSlots_append]; omega
  phys h := by
    simp only [gatePhysical_append] at h ⊢
    tauto

theorem rel0_mul_gen (W D Y F Z : Program)
    (hYF : Eqv (Y ++ F) (F ++ Y)) (hDF : Eqv (D ++ F) (F ++ D)) (hWF : Eqv (W ++ F) (F ++ W))
    (hWD : Eqv (W ++ D) (D ++ W))
    (mF : measurementCount F = 0) (gF : GateOnly F) (gD : GateOnly D) (gW : GateOnly W) :
    Rel 0 ((F ++ D) ++ (W ++ (Y ++ Z))) (W ++ (D ++ (Y ++ (F ++ Z)))) where
  run_eq m s := by
    have s1 : Eqv (Y ++ (F ++ Z)) (F ++ (Y ++ Z)) := by
      have hm : measurementCount (Y ++ F) = measurementCount (F ++ Y) := by
        simp only [measurementCount_append]; omega
      have a := Eqv.appLm (Q := Z) hYF hm
      simpa only [List.append_assoc] using a
    have s2 : Eqv (D ++ (F ++ (Y ++ Z))) (F ++ (D ++ (Y ++ Z))) := by
      have a := Eqv.appL (Q := Y ++ Z) hDF (gate_app.mpr ⟨gD, gF⟩) (gate_app.mpr ⟨gF, gD⟩)
      simpa only [List.append_assoc] using a
    have s3 : Eqv (W ++ (F ++ (D ++ (Y ++ Z)))) (F ++ (W ++ (D ++ (Y ++ Z)))) := by
      have a := Eqv.appL (Q := D ++ (Y ++ Z)) hWF (gate_app.mpr ⟨gW, gF⟩) (gate_app.mpr ⟨gF, gW⟩)
      simpa only [List.append_assoc] using a
    have s4 : Eqv (W ++ (D ++ (Y ++ Z))) (D ++ (W ++ (Y ++ Z))) := by
      have a := Eqv.appL (Q := Y ++ Z) hWD (gate_app.mpr ⟨gW, gD⟩) (gate_app.mpr ⟨gD, gW⟩)
      simpa only [List.append_assoc] using a
    have h : Eqv (W ++ (D ++ (Y ++ (F ++ Z)))) ((F ++ D) ++ (W ++ (Y ++ Z))) := by
      refine (Eqv.appR (P := W) (Eqv.appR (P := D) s1)).trans ?_
      refine (Eqv.appR (P := W) s2).trans ?_
      refine s3.trans ?_
      have a := Eqv.appR (P := F) s4
      simpa only [List.append_assoc] using a
    exact (h m s).symm
  mc_eq := by simp only [measurementCount_append]; omega
  tc_eq := by simp only [toffoliCount_append]; omega
  wires_sub := by
    intro q hq
    simp only [wires_append, Finset.mem_union] at hq ⊢
    tauto
  slots_le := by simp only [gateSlots_append]; omega
  phys h := by
    simp only [gatePhysical_append] at h ⊢
    tauto

/-- Division glue: walk-frame `Rel 0` and kernel-frame `Rel k` around `orient`. -/
theorem glue_div {k : Nat} {O G A c o L : Program} (h0 : Rel 0 (O ++ G) A) (hk : Rel k c (G ++ o)) :
    Rel k (O ++ c ++ L) (A ++ o ++ L) := by
  have h1 : Rel k (O ++ c) (O ++ (G ++ o)) := (Rel.app (Rel.refl O) hk).cast (Nat.zero_add k)
  have h2 : Rel 0 ((O ++ G) ++ o) (A ++ o) := Rel.app h0 (Rel.refl o)
  rw [← List.append_assoc] at h1
  exact ((Rel.app (h1.trans h2) (Rel.refl L)).cast (by omega))

/-- Multiplication glue: kernel-frame `Rel k` on `orientR ++ D26'` and the walk-frame `Rel 0`. -/
theorem glue_mul {k : Nat} {R c o D G O A : Program} (h0 : Rel 0 (G ++ O) A) (hk : Rel k (c ++ D) (o ++ D ++ G)) :
    Rel k (R ++ c ++ D ++ O) (R ++ o ++ D ++ A) := by
  have h1 : Rel k ((c ++ D) ++ O) ((o ++ D ++ G) ++ O) := (Rel.app hk (Rel.refl O)).cast (by omega)
  have h2 : Rel 0 ((o ++ D) ++ (G ++ O)) ((o ++ D) ++ A) := (Rel.app (Rel.refl (o ++ D)) h0).cast rfl
  rw [List.append_assoc (o ++ D) G O] at h1
  have h3 := (h1.trans h2).cast (Nat.add_zero k)
  have h4 := (Rel.app (Rel.refl R) h3).cast (Nat.zero_add k)
  simpa only [List.append_assoc] using h4

theorem sub3 (A B C D : Program) : wires (A ++ (B ++ C)) ⊆ wires (A ++ (B ++ (C ++ D))) := by
  intro q hq
  simp only [wires_append, Finset.mem_union] at hq ⊢
  tauto

/-! ## Walk frame, division: `core450FY_A` against `core450FY_Opt_h31 false` -/

def midFY : Program := ((TailB3_h31.coreL450FY_h31.drop 2).take 7).flatten

theorem coreFY_drop9 :
    TailB3_h31.coreL450FY_h31.drop 9 =
      [MixedWindow450_h31.leaveE5C_h31, ParkEndpoint450.parkP450, MixedFredCut425.portalInvC 450] := rfl

theorem coreFY_10 : TailB3_h31.coreL450FY_h31[10]! = ParkEndpoint450.parkP450 := rfl

theorem coreFY_A_split :
    N1Cuts404.core450FY_A =
      Shadow15End.EnterJ15E.enterP15E MixedWindow425.e4 ++
        (midFY ++ (MixedWindow450_h31.leaveE5C_h31 ++ (ParkEndpoint450.parkP450 ++ MixedFredCut425.portalInvC 450))) := by
  have h : TailB3_h31.coreL450FY_h31.drop 2 = (TailB3_h31.coreL450FY_h31.drop 2).take 7 ++
      [MixedWindow450_h31.leaveE5C_h31, ParkEndpoint450.parkP450, MixedFredCut425.portalInvC 450] := by
    conv_lhs => rw [← List.take_append_drop 7 (TailB3_h31.coreL450FY_h31.drop 2)]
    rw [List.drop_drop]
    rfl
  unfold N1Cuts404.core450FY_A
  rw [h]
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

theorem coreFY_Opt_split :
    core450FY_Opt_h31 false =
      Shadow15End.EnterJ15E.enterP15E MixedWindow425.e4 ++ midFY ++ MergeCut_h31.leaveXE5_h31 ++
        ParkEndpoint450.parkP450 ++ portalInvC450_cut23 := by
  unfold core450FY_Opt_h31 midFY
  rw [coreFY_10]
  rfl

theorem portalInv_len : (MixedFredCut425.portalInvC 450).length = 424 := by decide +kernel

theorem portalInv_split4 :
    MixedFredCut425.portalInvC 450 =
      portalInvM450 ++ (fE 465 [topP450] ++ (fE 465 sharedF450.reverse ++ Wx450)) := by
  have dP : MixedFredCut425.portalInvC 450 = portalInvM450 ++ tlF450 := by
    rw [← pf1_450]; exact (List.take_append_drop _ _).symm
  rw [dP]
  unfold tlF450
  simp only [fE, List.flatMap_cons, List.append_assoc, List.flatMap_nil, List.append_nil]

theorem portalInvM_len : portalInvM450.length = 350 := by
  unfold portalInvM450; rw [List.length_take, portalInv_len]; rfl

theorem portalInv_cut23_split : portalInvC450_cut23 = portalInvM450 ++ (fE 465 [topP450] ++ Wx450) := by
  have h4 := portalInv_split4
  have l1 : (fE 465 [topP450]).length = 3 := by simp [fE]
  have l2 : (fE 465 sharedF450.reverse).length = 69 := by
    rw [N1Cuts404.fE_len]; simp [sharedF450]
  have hM := portalInvM_len
  unfold portalInvC450_cut23
  simp only []
  rw [h4]
  have e1 : portalInvM450 ++ (fE 465 [topP450] ++ (fE 465 sharedF450.reverse ++ Wx450)) =
      (portalInvM450 ++ fE 465 [topP450]) ++ (fE 465 sharedF450.reverse ++ Wx450) := by
    simp only [List.append_assoc]
  have e2 : portalInvM450 ++ (fE 465 [topP450] ++ (fE 465 sharedF450.reverse ++ Wx450)) =
      (portalInvM450 ++ fE 465 [topP450] ++ fE 465 sharedF450.reverse) ++ Wx450 := by
    simp only [List.append_assoc]
  rw [e1, List.take_left' (by simp only [List.length_append, hM, l1]), ← e1, e2,
    List.drop_left' (by simp only [List.length_append, hM, l1, l2])]
  simp only [List.append_assoc]

theorem walkD_small :
    niMask (fE 465 MergeCut_h31.ps88) (fE 465 [topP450]) = true ∧
    avoidB (fE 465 MergeCut_h31.ps88 ++ fE 465 sharedF450.reverse) Wx450 = true ∧
    Wx450.all isGate = true := by
  decide +kernel

/-- h31: the 8 leave swaps `fE 465 ps88` (`MergeCut_h31.leave_splitE5_h31`) and the 23 portal swaps move to the end. -/
theorem relW_div :
    Rel 0 (core450FY_Opt_h31 false ++ fE 465 (MergeCut_h31.ps88 ++ sharedF450.reverse)) N1Cuts404.core450FY_A := by
  obtain ⟨n1, a2, gW⟩ := walkD_small
  have hY : Disjoint (wires (fE 465 MergeCut_h31.ps88))
      (wires (MergeCut_h31.leaveBE5_h31 ++ (ParkEndpoint450.parkP450 ++ portalInvM450))) := by
    refine Finset.disjoint_of_subset_right ?_ MergeCut_h31.midY_disjE5_h31
    unfold MergeCut_h31.midYE5_h31
    exact sub3 _ _ _ _
  have hFY := eqv_comm_disj _ _ MergeCut_h31.mc_L88 hY
  have hFT := commP (fE 465 MergeCut_h31.ps88) (fE 465 [topP450]) (gate_ce _ _) (gate_ce _ _) (niMask_sound _ _ n1)
  have hW := eqv_comm_disj _ _ (gate_mc (gate_app.mpr ⟨gate_ce _ _, gate_ce _ _⟩)) (disj_of _ _ a2)
  have r := rel0_div_gen
    (Shadow15End.EnterJ15E.enterP15E MixedWindow425.e4 ++ (midFY ++ MergeCut_h31.leaveAE5_h31))
    (fE 465 MergeCut_h31.ps88) (MergeCut_h31.leaveBE5_h31 ++ (ParkEndpoint450.parkP450 ++ portalInvM450))
    (fE 465 [topP450]) (fE 465 sharedF450.reverse) Wx450 hFY hFT hW MergeCut_h31.mc_L88 (gate_ce _ _) (gate_ce _ _)
  rw [coreFY_A_split, coreFY_Opt_split, MergeCut_h31.leave_splitE5_h31, portalInv_split4, portalInv_cut23_split,
    fE_app']
  unfold MergeCut_h31.leaveXE5_h31
  simpa only [List.append_assoc] using r

/-! ## Lift by `phiSeg87'` and the division archive / head -/

theorem sub_mid (A B C : Program) : wires B ⊆ wires (A ++ (B ++ C)) := by
  intro q hq
  simp only [wires_append, Finset.mem_union]
  exact Or.inr (Or.inl hq)

theorem sub_right' (A B : Program) : wires B ⊆ wires (A ++ B) := by
  intro q hq
  simp only [wires_append, Finset.mem_union]
  exact Or.inr hq

theorem sub_left' (A B : Program) : wires A ⊆ wires (A ++ B) := by
  intro q hq
  simp only [wires_append, Finset.mem_union]
  exact Or.inl hq

theorem dom_of_e4 {P : Program} (h : wires P ⊆ TailB1.coreDomList.toFinset) :
    wires P ⊆ TailB2.coreDomList'.toFinset :=
  fun q hq => List.mem_toFinset.mpr (TailB2.coreDom_sub q (List.mem_toFinset.mp (h hq)))

theorem scope_FY_A : wires N1Cuts404.core450FY_A ⊆ TailB2.coreDomList'.toFinset := by
  unfold N1Cuts404.core450FY_A
  rw [wires_append]
  apply Finset.union_subset
  · have hE : wires (Shadow15End.EnterJ15E.enterP15E MixedWindow425.e4) ⊆ wires TailB2_h31.coreLE4F_h31.flatten := by
      simp only [TailB2_h31.coreLE4F_h31, List.flatten_cons, List.flatten_nil]
      exact sub_mid _ _ _
    exact dom_of_e4 (hE.trans TailB2_h31.e4_scope_h31.1)
  · have hD : wires (TailB3_h31.coreL450FY_h31.drop 2).flatten ⊆ wires TailB3_h31.core450FY_h31 := by
      have e : TailB3_h31.core450FY_h31 = (TailB3_h31.coreL450FY_h31.take 2).flatten ++ (TailB3_h31.coreL450FY_h31.drop 2).flatten := by
        rw [← List.flatten_append, List.take_append_drop]; rfl
      rw [e]; exact sub_right' _ _
    exact hD.trans TailB3_h31.core450Y_h31_scope.1

section
attribute [local irreducible] wires

theorem phi_inj_FY_A : ∀ a ∈ wires N1Cuts404.core450FY_A, ∀ b ∈ wires N1Cuts404.core450FY_A,
    TailB2.phiSeg87' a = TailB2.phiSeg87' b → a = b := by
  intro a ha b hb e
  exact TailB2.phiSeg87'_inj a (List.mem_toFinset.mp (scope_FY_A ha)) b (List.mem_toFinset.mp (scope_FY_A hb)) e

end

theorem phi_pairs_div :
    TailB2.phiSeg87' 465 = 465 ∧
    (MergeCut_h31.ps88 ++ sharedF450.reverse).map (fun p => (TailB2.phiSeg87' p.1, TailB2.phiSeg87' p.2)) =
      qA ++ qB.reverse := by
  decide +kernel

theorem relR_div :
    Rel 0 (renameProgram TailB2.phiSeg87' (core450FY_Opt_h31 false) ++ fE 465 (qA ++ qB.reverse))
      (renameProgram TailB2.phiSeg87' N1Cuts404.core450FY_A) := by
  have h := N1Cuts404.rel395_renameOn_op TailB2.phiSeg87' relW_div phi_inj_FY_A
  rw [rename_app, rename_fE, phi_pairs_div.1, phi_pairs_div.2] at h
  exact h

theorem relInner_div :
    Rel 62 (renameProgram TailB2.phiSeg87' (core450FY_Opt_h31 false) ++ orient450_cut31 ++ TailB2.ArchiveSeg88.loadP)
      (renameProgram TailB2.phiSeg87' N1Cuts404.core450FY_A ++ checkpointPrimitives.orient 450 ++
        TailB2.ArchiveSeg88.loadP) :=
  glue_div relR_div relK_div

theorem relSeg_div : Rel 62 (archiveSeg450Ext24Div_Opt_h31 false) N1Cuts404.archiveSeg450Div_A := by
  unfold archiveSeg450Ext24Div_Opt_h31 N1Cuts404.archiveSeg450Div_A
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact N1Cuts404.Rel_cong_left (N1Cuts404.Rel_cong_left (N1Cuts404.Rel_cong_left (N1Cuts404.Rel_cong_last
    (N1Cuts404.rel395_rename_op _ (rowSwapPerm24 87).injective relInner_div))))

theorem relTail_div : Rel 62 (entryTailPrefixQ1518_450_h31 .v1a) N1Cuts404.entryTailPrefixB := by
  unfold entryTailPrefixQ1518_450_h31 N1Cuts404.entryTailPrefixB archiveRow450Ext24Div_Opt_h31
  exact N1Cuts404.Rel_cong_left (N1Cuts404.Rel_cong_left (N1Cuts404.Rel_cong_left (N1Cuts404.Rel_cong_left
    (N1Cuts404.Rel_cong_left (N1Cuts404.Rel_cong_last (N1Cuts404.Rel_cong_left relSeg_div))))))

theorem relEntry_div : Rel 62 (entryFieldHostedQ1518_450_h31 .v1a) N1Cuts404.entryFieldB := by
  unfold entryFieldHostedQ1518_450_h31 N1Cuts404.entryFieldB
  exact N1Cuts404.Rel_cong_left (N1Cuts404.Rel_cong_left (N1Cuts404.Rel_cong_left (N1Cuts404.Rel_cong_left
    (N1Cuts404.Rel_cong_left (N1Cuts404.Rel_cong_left (N1Cuts404.rel_field (N1Cuts404.Rel_cong_last
      (N1Cuts404.rel395_rename_op _ (Equiv.injective borrow) relTail_div))))))))

/-- The skeleton's `divHeadN1 .v1a` body (`walkT380F .v1a = walkTrue380F_Opt`). -/
def divHeadC : Program := N1Cuts404.divHeadOf walkTrue380F_Opt (entryFieldHostedQ1518_450_h31 .v1a)

/-- Breakthrough C on the division head: `Rel 62` (h31; h34: 56) against n1-cuts404's B-only head. -/
theorem rel_divC : Rel 62 divHeadC N1Cuts404.divHeadB := by
  unfold divHeadC N1Cuts404.divHeadB N1Cuts404.divHeadOf
  exact N1Cuts404.Rel_cong_mid relEntry_div

/-- Skeleton leaf D4 (`rel_divHead`), body form: B (28, n1-cuts404) + C (62). -/
theorem rel_divHeadC : Rel 90 divHeadC N1Cuts404.divHeadVA :=
  (rel_divC.trans N1Cuts404.rel_divB).cast (by omega)

/-! ## Kernel frame, multiplication: `orientR 450` (63 pairs per column, 32 dropped, no tail) -/

def qT : Wire × Wire := (528, 1752)
/-- The 32 pairs `orientR 450` drops (slots 31..62 of each column), in `fR` orientation. -/
def qR : List (Wire × Wire) := qA ++ (qB ++ [qT])

def oR1 : Program := (checkpointPrimitives.orientR 450).take 31
def oR2 : Program := ((checkpointPrimitives.orientR 450).drop 63).take 31
def oR3 : Program := ((checkpointPrimitives.orientR 450).drop 126).take 31
def oxR : Program := qR.map fun p => Instr.CX p.2 p.1
def oyR : Program := qR.map fun p => Instr.CCX 465 p.1 p.2
def oKR : Program := oR1 ++ (oR2 ++ oR3)

theorem orientR_facts :
    checkpointPrimitives.orientR 450 = oR1 ++ (oxR ++ (oR2 ++ (oyR ++ (oR3 ++ oxR)))) ∧
    niMask oxR oR2 = true ∧ niMask (oxR ++ oyR) oR3 = true ∧ oKR.all isGate = true ∧
    niMask (fE 465 qA.reverse) (fE 465 (qB ++ [qT]).reverse) = true ∧
    toffoliCount orientR450_cut32 = 30 ∧ toffoliCount (checkpointPrimitives.orientR 450) = 62 ∧
    measurementCount orientR450_cut32 = 0 ∧ measurementCount (checkpointPrimitives.orientR 450) = 0 ∧
    gateSlots orientR450_cut32 ≤ gateSlots (checkpointPrimitives.orientR 450) ∧
    orientR450_cut32.all physicalGateCheck = true ∧
    (MixedFredCut425.wl orientR450_cut32).all (fun q =>
      (StairLoan.maskOf (MixedFredCut425.wl (checkpointPrimitives.orientR 450))).testBit q) = true := by
  decide +kernel

theorem goodR : MergeCut.Good [465] qR ∧ MergeCut.Good [465] (qB ++ [qT]) := by
  unfold MergeCut.Good; decide +kernel

theorem orientR_cut : orientR450_cut32 = oKR := by
  unfold orientR450_cut32 oKR oR1 oR2 oR3
  simp only [List.append_assoc]

theorem gate_oKR : GateOnly oKR := fun i hi => List.all_eq_true.mp orientR_facts.2.2.2.1 i hi

theorem orientR_split : Eqv (checkpointPrimitives.orientR 450) (oKR ++ qR.flatMap (fR 465)) := by
  obtain ⟨hO, n1, n2, _⟩ := orientR_facts
  have gX : GateOnly oxR := gate_map _ _ (fun _ => rfl)
  have gY : GateOnly oyR := gate_map _ _ (fun _ => rfl)
  have gK := gate_oKR
  have gK2 : GateOnly oR2 := fun i hi => gK i (by unfold oKR; simp [hi])
  have gK3 : GateOnly oR3 := fun i hi => gK i (by unfold oKR; simp [hi])
  have c1 := commP oxR oR2 gX gK2 (niMask_sound _ _ n1)
  have c2 := commP (oxR ++ oyR) oR3 (gate_app.mpr ⟨gX, gY⟩) gK3 (niMask_sound _ _ n2)
  rw [hO]
  have s1 : Eqv (oR1 ++ (oxR ++ (oR2 ++ (oyR ++ (oR3 ++ oxR)))))
      (oR1 ++ (oR2 ++ ((oxR ++ oyR) ++ (oR3 ++ oxR)))) := by
    have e : oxR ++ (oR2 ++ (oyR ++ (oR3 ++ oxR))) = (oxR ++ oR2) ++ (oyR ++ (oR3 ++ oxR)) := by
      simp only [List.append_assoc]
    have e' : oR2 ++ ((oxR ++ oyR) ++ (oR3 ++ oxR)) = (oR2 ++ oxR) ++ (oyR ++ (oR3 ++ oxR)) := by
      simp only [List.append_assoc]
    rw [e, e']
    exact Eqv.appR (Eqv.appL c1 (gate_app.mpr ⟨gX, gK2⟩) (gate_app.mpr ⟨gK2, gX⟩))
  have s2 : Eqv (oR1 ++ (oR2 ++ ((oxR ++ oyR) ++ (oR3 ++ oxR))))
      (oR1 ++ (oR2 ++ (oR3 ++ passT 465 qR))) := by
    have hT : passT 465 qR = (oxR ++ oyR) ++ oxR := rfl
    have e : (oxR ++ oyR) ++ (oR3 ++ oxR) = ((oxR ++ oyR) ++ oR3) ++ oxR := by
      simp only [List.append_assoc]
    have e' : oR3 ++ passT 465 qR = (oR3 ++ (oxR ++ oyR)) ++ oxR := by
      rw [hT]; simp only [List.append_assoc]
    rw [e, e']
    exact Eqv.appR (Eqv.appR (Eqv.appL c2 (gate_app.mpr ⟨gate_app.mpr ⟨gX, gY⟩, gK3⟩)
      (gate_app.mpr ⟨gK3, gate_app.mpr ⟨gX, gY⟩⟩)))
  have s3 : Eqv (oR1 ++ (oR2 ++ (oR3 ++ passT 465 qR))) (oKR ++ qR.flatMap (fR 465)) := by
    have e : oR1 ++ (oR2 ++ (oR3 ++ passT 465 qR)) = oKR ++ passT 465 qR := by
      unfold oKR; simp only [List.append_assoc]
    rw [e]
    exact Eqv.appR (passT_seq 465 qR goodR.1)
  exact s1.trans (s2.trans s3)

/-- `D` is the `D26` copy between `orientR 450` and the core; it only has to avoid the 32 swaps. -/
theorem orientR_eqv (D : Program) (hD : Disjoint (wires (qR.flatMap (fR 465))) (wires D)) :
    Eqv (checkpointPrimitives.orientR 450 ++ D ++ fE 465 (qA.reverse ++ (qB ++ [qT]))) (orientR450_cut32 ++ D) := by
  obtain ⟨_, _, _, _, n5, _⟩ := orientR_facts
  have gF : GateOnly (qR.flatMap (fR 465)) := gate_csl _ _
  have gO : GateOnly (checkpointPrimitives.orientR 450) := by
    intro i hi
    have h := orientR_facts.1 ▸ hi
    simp only [List.mem_append] at h
    have gX : GateOnly oxR := gate_map _ _ (fun _ => rfl)
    have gY : GateOnly oyR := gate_map _ _ (fun _ => rfl)
    rcases h with h | h | h | h | h | h
    · exact gate_oKR i (by unfold oKR; simp [h])
    · exact gX i h
    · exact gate_oKR i (by unfold oKR; simp [h])
    · exact gY i h
    · exact gate_oKR i (by unfold oKR; simp [h])
    · exact gX i h
  -- 1. regroup the orient
  have s1 : Eqv (checkpointPrimitives.orientR 450 ++ D ++ fE 465 (qA.reverse ++ (qB ++ [qT])))
      (oKR ++ (qR.flatMap (fR 465) ++ (D ++ fE 465 (qA.reverse ++ (qB ++ [qT]))))) := by
    have a := Eqv.appL (Q := D ++ fE 465 (qA.reverse ++ (qB ++ [qT]))) orientR_split gO
      (gate_app.mpr ⟨gate_oKR, gF⟩)
    simpa only [List.append_assoc] using a
  refine s1.trans ?_
  -- 2. the swaps pass `D`
  have c := eqv_comm_disj _ _ (gate_mc gF) hD
  have hm : measurementCount (qR.flatMap (fR 465) ++ D) = measurementCount (D ++ qR.flatMap (fR 465)) := by
    simp only [measurementCount_append]; omega
  have s2 : Eqv (oKR ++ (qR.flatMap (fR 465) ++ (D ++ fE 465 (qA.reverse ++ (qB ++ [qT])))))
      (oKR ++ (D ++ (qR.flatMap (fR 465) ++ fE 465 (qA.reverse ++ (qB ++ [qT]))))) := by
    have a := Eqv.appR (P := oKR) (Eqv.appLm (Q := fE 465 (qA.reverse ++ (qB ++ [qT]))) c hm)
    simpa only [List.append_assoc] using a
  refine s2.trans ?_
  -- 3. reorder the block and cancel
  have hrev : Eqv (fE 465 (qA.reverse ++ (qB ++ [qT]))) (fE 465 qR.reverse) := by
    rw [fE_app', show qR.reverse = (qB ++ [qT]).reverse ++ qA.reverse by simp [qR], fE_app']
    refine (Eqv.appR (fE_rev 465 (qB ++ [qT]) goodR.2).symm).trans ?_
    exact commP _ _ (gate_ce _ _) (gate_ce _ _) (niMask_sound _ _ n5)
  have k := cancel_fwd 465 qR goodR.1
  have s3 : Eqv (qR.flatMap (fR 465) ++ fE 465 (qA.reverse ++ (qB ++ [qT]))) [] :=
    (Eqv.appR hrev).trans k
  rw [orientR_cut]
  have a := Eqv.appR (P := oKR ++ D) s3
  simpa only [List.append_assoc, List.append_nil] using a

theorem relK_mul_gen (D : Program) (hD : Disjoint (wires (qR.flatMap (fR 465))) (wires D)) :
    Rel 64 (orientR450_cut32 ++ D) (checkpointPrimitives.orientR 450 ++ D ++ fE 465 (qA.reverse ++ (qB ++ [qT]))) where
  run_eq m s := ((orientR_eqv D hD) m s).symm
  mc_eq := by
    have h := orientR_facts
    simp only [measurementCount_append, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, N1Cuts404.mc_fE, Nat.add_zero]
  tc_eq := by
    have h := orientR_facts
    have t : toffoliCount (fE 465 (qA.reverse ++ (qB ++ [qT]))) = 32 := by
      rw [N1Cuts404.tc_fE]; rfl
    simp only [toffoliCount_append, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, t]
    omega
  wires_sub := by
    have h : wires orientR450_cut32 ⊆ wires (checkpointPrimitives.orientR 450) :=
      sub_mask _ _ orientR_facts.2.2.2.2.2.2.2.2.2.2.2
    intro q hq
    simp only [wires_append, Finset.mem_union] at hq ⊢
    rcases hq with h1 | h1
    · exact Or.inl (Or.inl (h h1))
    · exact Or.inl (Or.inr h1)
  slots_le := by
    have h := orientR_facts.2.2.2.2.2.2.2.2.2.1
    simp only [gateSlots_append]
    omega
  phys hp := by
    simp only [gatePhysical_append] at hp ⊢
    exact ⟨physicalGateCheck_correct _ orientR_facts.2.2.2.2.2.2.2.2.2.2.1, hp.1.2⟩

/-- The `D26` copy on the multiplication archive path. -/
def d26M : Program :=
  renameProgram (MeasuredCodec5.label (History5.historyMap (PackCutExitRows.segW 425) 425)) PackCutExit.D26

theorem d26_disj : avoidB (qR.flatMap (fR 465)) d26M = true := by
  unfold d26M; decide +kernel

/-! ## Walk frame, multiplication: `core450RY_A` against `core450RY_Opt_h31` -/

def midRY : Program := ((TailB3_h31.coreL450RY_h31.drop 3).take 7).flatten

theorem coreRY_1 : TailB3_h31.coreL450RY_h31[1]! = ParkEndpoint450.parkInvP450 := rfl

theorem coreRY_A_split :
    N1Cuts404.core450RY_A =
      MixedFredCut425.portalC 450 ++ (ParkEndpoint450.parkInvP450 ++ (MixedWindow450_h31.unleaveE5C_h31 ++
        (midRY ++ Shadow15End.EnterJ15E.enterInvP15E MixedWindow425.e4))) := by
  have h : TailB3_h31.coreL450RY_h31.take 10 =
      [MixedFredCut425.portalC 450, ParkEndpoint450.parkInvP450, MixedWindow450_h31.unleaveE5C_h31] ++
        (TailB3_h31.coreL450RY_h31.drop 3).take 7 := by
    rw [show (10 : Nat) = 3 + 7 from rfl, List.take_add]
    rfl
  unfold N1Cuts404.core450RY_A
  rw [h]
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rfl

theorem coreRY_Opt_split :
    core450RY_Opt_h31 =
      portalC450_cut24 ++ ParkEndpoint450.parkInvP450 ++ MergeCut_h31.unleaveXE5_h31 ++ midRY ++
        Shadow15End.EnterJ15E.enterInvP15E MixedWindow425.e4 := by
  unfold core450RY_Opt_h31 midRY
  rw [coreRY_1]

theorem portalC_split :
    MixedFredCut425.portalC 450 =
      Wr450 ++ (fE 465 (sharedF450 ++ [topP450]) ++ (MixedFredCut425.portalC 450).drop 74) := by
  have h := (List.take_append_drop 74 (MixedFredCut425.portalC 450)).symm
  rw [pr2_450] at h
  unfold tlR450 at h
  conv_lhs => rw [h]
  simp only [List.append_assoc]

theorem portalC_cut24_split : portalC450_cut24 = Wr450 ++ (MixedFredCut425.portalC 450).drop 74 := by
  unfold portalC450_cut24
  simp only []
  have h2 : (MixedFredCut425.portalC 450).take 2 = Wr450 := by
    have e : (MixedFredCut425.portalC 450).take 2 = ((MixedFredCut425.portalC 450).take 74).take 2 := by
      rw [List.take_take]; rfl
    rw [e, pr2_450]
    unfold tlR450 Wr450
    rfl
  rw [h2]

theorem portB_eq : portBE5 = (MixedFredCut425.portalC 450).drop 74 := by
  unfold portBE5 portalCM450
  have hl : (Wr450 ++ ([Instr.CX 465 466] ++ fE 466 (sharedF450 ++ [topP450]) ++ [Instr.CX 465 466])).length = 76 := by
    decide +kernel
  exact List.drop_left' hl

theorem walkM_small :
    niMask (fE 465 (sharedF450 ++ [topP450])) (fE 465 MergeCut_h31.ps88.reverse) = true ∧
    avoidB (fE 465 MergeCut_h31.ps88.reverse) Wr450 = true ∧
    avoidB (fE 465 sharedF450) Wr450 = true ∧
    Wr450.all isGate = true := by
  decide +kernel

theorem wr_D : Eqv (Wr450 ++ fE 465 (sharedF450 ++ [topP450])) (fE 465 (sharedF450 ++ [topP450]) ++ Wr450) := by
  obtain ⟨_, _, a3, gW⟩ := walkM_small
  have gWr : GateOnly Wr450 := fun i hi => List.all_eq_true.mp gW i hi
  have gS : GateOnly (fE 465 sharedF450) := gate_ce _ _
  have gT : GateOnly (fE 465 [topP450]) := gate_ce _ _
  have c1 := (eqv_comm_disj _ _ (gate_mc gS) (disj_of _ _ a3)).symm
  have c2 : Eqv (Wr450 ++ fE 465 [topP450]) (fE 465 [topP450] ++ Wr450) :=
    wswapX 465 848 528 1603 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [fE_app']
  have s1 : Eqv (Wr450 ++ (fE 465 sharedF450 ++ fE 465 [topP450])) (fE 465 sharedF450 ++ (Wr450 ++ fE 465 [topP450])) := by
    have a := Eqv.appL (Q := fE 465 [topP450]) c1 (gate_app.mpr ⟨gWr, gS⟩) (gate_app.mpr ⟨gS, gWr⟩)
    simpa only [List.append_assoc] using a
  refine s1.trans ?_
  have a := Eqv.appR (P := fE 465 sharedF450) c2
  simpa only [List.append_assoc] using a

/-- h31: the 8 unleave swaps `fE 465 ps88.reverse` (`MergeCut_h31.unleave_splitE5_h31`) and the 24 portal swaps
    move to the front. -/
theorem relW_mul :
    Rel 0 (fE 465 (MergeCut_h31.ps88.reverse ++ (sharedF450 ++ [topP450])) ++ core450RY_Opt_h31)
      N1Cuts404.core450RY_A := by
  obtain ⟨n1, a2, _, gW⟩ := walkM_small
  have gWr : GateOnly Wr450 := fun i hi => List.all_eq_true.mp gW i hi
  have hY : Disjoint (wires (fE 465 MergeCut_h31.ps88.reverse))
      (wires ((MixedFredCut425.portalC 450).drop 74 ++ (ParkEndpoint450.parkInvP450 ++ MergeCut_h31.unAE5_h31))) := by
    have h := disj_mask _ _ MergeCut_h31.rexit_factsE5_h31.2.2.1
    unfold MergeCut_h31.midRE5_h31 at h
    rw [portB_eq] at h
    exact h
  have hYF := (eqv_comm_disj _ _ (gate_mc (gate_ce _ _)) hY).symm
  have hDF := commP _ _ (gate_ce _ _) (gate_ce _ _) (niMask_sound _ _ n1)
  have hWF := (eqv_comm_disj _ _ (gate_mc (gate_ce _ _)) (disj_of _ _ a2)).symm
  have r := rel0_mul_gen Wr450 (fE 465 (sharedF450 ++ [topP450]))
    ((MixedFredCut425.portalC 450).drop 74 ++ (ParkEndpoint450.parkInvP450 ++ MergeCut_h31.unAE5_h31))
    (fE 465 MergeCut_h31.ps88.reverse)
    (MergeCut_h31.unBE5_h31 ++ (midRY ++ Shadow15End.EnterJ15E.enterInvP15E MixedWindow425.e4))
    hYF hDF hWF wr_D (gate_mc (gate_ce _ _)) (gate_ce _ _) (gate_ce _ _) gWr
  rw [coreRY_A_split, coreRY_Opt_split, MergeCut_h31.unleave_splitE5_h31, portalC_split, portalC_cut24_split,
    fE_app']
  unfold MergeCut_h31.unleaveXE5_h31
  simpa only [List.append_assoc] using r

theorem scope_RY_A : wires N1Cuts404.core450RY_A ⊆ TailB2.coreDomList'.toFinset := by
  unfold N1Cuts404.core450RY_A
  rw [wires_append]
  apply Finset.union_subset
  · have hD : wires (TailB3_h31.coreL450RY_h31.take 10).flatten ⊆ wires TailB3_h31.core450RY_h31 := by
      have e : TailB3_h31.core450RY_h31 = (TailB3_h31.coreL450RY_h31.take 10).flatten ++ (TailB3_h31.coreL450RY_h31.drop 10).flatten := by
        rw [← List.flatten_append, List.take_append_drop]; rfl
      rw [e]; exact sub_left' _ _
    exact hD.trans TailB3_h31.core450Y_h31_scope.2
  · have hE : wires (Shadow15End.EnterJ15E.enterInvP15E MixedWindow425.e4) ⊆ wires TailB2_h31.coreLE4R_h31.flatten := by
      simp only [TailB2_h31.coreLE4R_h31, List.flatten_cons, List.flatten_nil]
      intro q hq
      simp only [wires_append, Finset.mem_union]
      exact Or.inr (Or.inr (Or.inr (Or.inl hq)))
    exact dom_of_e4 (hE.trans TailB2_h31.e4_scope_h31.2)

section
attribute [local irreducible] wires

theorem phi_inj_RY_A : ∀ a ∈ wires N1Cuts404.core450RY_A, ∀ b ∈ wires N1Cuts404.core450RY_A,
    TailB2.phiSeg87' a = TailB2.phiSeg87' b → a = b := by
  intro a ha b hb e
  exact TailB2.phiSeg87'_inj a (List.mem_toFinset.mp (scope_RY_A ha)) b (List.mem_toFinset.mp (scope_RY_A hb)) e

end

theorem phi_pairs_mul :
    (MergeCut_h31.ps88.reverse ++ (sharedF450 ++ [topP450])).map (fun p => (TailB2.phiSeg87' p.1, TailB2.phiSeg87' p.2)) =
      qA.reverse ++ (qB ++ [qT]) := by
  decide +kernel

theorem relR_mul :
    Rel 0 (fE 465 (qA.reverse ++ (qB ++ [qT])) ++ renameProgram TailB2.phiSeg87' core450RY_Opt_h31)
      (renameProgram TailB2.phiSeg87' N1Cuts404.core450RY_A) := by
  have h := N1Cuts404.rel395_renameOn_op TailB2.phiSeg87' relW_mul phi_inj_RY_A
  rw [rename_app, rename_fE, phi_pairs_div.1, phi_pairs_mul] at h
  exact h

theorem relInner_mul :
    Rel 64 (TailB2.ArchiveSeg88.restoreP ++ orientR450_cut32 ++ d26M ++ renameProgram TailB2.phiSeg87' core450RY_Opt_h31)
      (TailB2.ArchiveSeg88.restoreP ++ checkpointPrimitives.orientR 450 ++ d26M ++
        renameProgram TailB2.phiSeg87' N1Cuts404.core450RY_A) :=
  glue_mul relR_mul (relK_mul_gen d26M (disj_of _ _ d26_disj))

theorem relSeg_mul : Rel 64 archiveSeg450Ext24Mul_Opt_h31 N1Cuts404.archiveSeg450Mul_A := by
  unfold archiveSeg450Ext24Mul_Opt_h31 N1Cuts404.archiveSeg450Mul_A
  simp only []
  exact N1Cuts404.Rel_cong_left (N1Cuts404.Rel_cong_last
    (N1Cuts404.rel395_rename_op _ (rowSwapPerm24 87).injective relInner_mul))

theorem relTail_mul : Rel 64 (exitHeadSuffixQ1518_450_h31 .v1a) N1Cuts404.exitHeadSuffixB := by
  unfold exitHeadSuffixQ1518_450_h31 N1Cuts404.exitHeadSuffixB archiveRow450Ext24Mul_Opt_h31
  exact N1Cuts404.Rel_cong_left (N1Cuts404.Rel_cong_left (N1Cuts404.Rel_cong_left
    (N1Cuts404.Rel_cong_last (N1Cuts404.Rel_cong_last relSeg_mul))))

theorem relExit_mul : Rel 64 (exitFieldHostedQ1518_450_h31 .v1a) N1Cuts404.exitFieldB := by
  unfold exitFieldHostedQ1518_450_h31 N1Cuts404.exitFieldB
  exact N1Cuts404.Rel_cong_last (N1Cuts404.rel_field (N1Cuts404.Rel_cong_head
    (N1Cuts404.rel395_rename_op _ (Equiv.injective borrow) relTail_mul)))

/-- The skeleton's `mulRawN1 .v1a k` body (`walkT380R .v1a = walkTrue380R_Opt`). -/
def mulRawC (k : Nat) : Program := N1Cuts404.mulRawOf (exitFieldHostedQ1518_450_h31 .v1a) walkTrue380R_Opt k

/-- Breakthrough C on the multiplication head: `Rel 64` (h31; h34: 58) against n1-cuts404's B-only head. -/
theorem rel_mulC (k : Nat) : Rel 64 (mulRawC k) (N1Cuts404.mulRawB k) := by
  unfold mulRawC N1Cuts404.mulRawB N1Cuts404.mulRawOf
  exact N1Cuts404.Rel_cong_mid relExit_mul

/-- Skeleton leaf M3 (`rel_mulRaw`), body form: B (28, n1-cuts404) + C (64). -/
theorem rel_mulRawC (k : Nat) : Rel 92 (mulRawC k) (N1Cuts404.mulRawVA k) :=
  ((rel_mulC k).trans (N1Cuts404.rel_mulB k)).cast (by omega)

/-! ## Exact counts (from the `Rel`s: `tc_eq` / `mc_eq`) -/

theorem divC_counts :
    toffoliCount divHeadC + 62 = toffoliCount N1Cuts404.divHeadB ∧
      measurementCount divHeadC = measurementCount N1Cuts404.divHeadB ∧
      toffoliCount divHeadC + 90 = toffoliCount N1Cuts404.divHeadVA ∧
      measurementCount divHeadC = measurementCount N1Cuts404.divHeadVA :=
  ⟨rel_divC.tc_eq, rel_divC.mc_eq, rel_divHeadC.tc_eq, rel_divHeadC.mc_eq⟩

theorem mulC_counts (k : Nat) :
    toffoliCount (mulRawC k) + 64 = toffoliCount (N1Cuts404.mulRawB k) ∧
      measurementCount (mulRawC k) = measurementCount (N1Cuts404.mulRawB k) ∧
      toffoliCount (mulRawC k) + 92 = toffoliCount (N1Cuts404.mulRawVA k) ∧
      measurementCount (mulRawC k) = measurementCount (N1Cuts404.mulRawVA k) :=
  ⟨(rel_mulC k).tc_eq, (rel_mulC k).mc_eq, (rel_mulRawC k).tc_eq, (rel_mulRawC k).mc_eq⟩

end ECDSAAdd.Entrant.N1RelC
end

section
-- pasted module W4_Q1518_Late450_Stack.lean


/-!
# `W4_Q1518_Late450_Stack`: Submission `N+1` Vehicle (`.v1a`: `1,518 × 2,028,400 = 3,079,111,200`; `.v1b`: `1,518 × 2,028,399 = 3,079,109,682`)

Stacks **five 100%-algebraic, pure-leaf Track B cuts (`-324 T, -60 M` vs frozen `2,028,723 T`; `-304 T, -60 M` vs `V1a/V1b + C2`)**
directly atop `W4_Q1518_Late450` (`drop24 : Bool` switch: `false` = `.v1a` keeping `measureX 528` & 24th Fredkin at `2,028,400 T / 1,468,730 M`;
`true` = `.v1b` at `2,028,399 T / 1,468,729 M`) with **ZERO edits to `Prelude..MainM0`** (`ΔQ = 0`, `Q = 1,518`), using ONLY
total, gadget-local list-level transforms (ZERO `while`, ZERO `partial`, ZERO `Array` / `HashMap`) and exporting
`dropCtlW_sub`/`dropCtlW_physical`, `readoutSwapAt_sub`/`readoutSwapAt_physical`, and `ccxToCxAt_sub`/`ccxToCxAt_physical` for K3/K4:

1. **Breakthrough C2 (`-20 T` already in `W4_Q1518_Late450` `V1b`: `2,028,723 -> 2,028,703`)**:
   `leaveE5C -> MainM0.leaveXE5` and `unleaveE5C -> MainM0.unleaveXE5` cancelling the 5 `ps55 = (500..504, 820..824)`
   `ctl = 465` Fredkins against `orient 450` / `orientR 450` indices `34..38`.
2. **`PackCutTrip` (`E138`) + `PackCutExit` (`D26`) on ALL SIX Open Cut Rows `82, 90, 93, 96, 98, AND 100` (`-156 T, -60 M`)**:
   Replaces `ep` (`6 T, 3 M`) + `dp` (`7 T, 2 M`) with `E138` (`3 T, 1 M`) + `D26` (`4 T, 0 M`) on the boundary packet of
   row `82` (`core410To425F/R_PC`, `row410PacketsDiv/Mul_PC`: `-26 T, -10 M`), rows `90, 93, 96, 98`
   (`4 × -26 T = -104 T, -40 M`), AND Packet `100` across `forwardLastExt24_PC <-> tail100*_PC <-> reverseLastExt24_PC`
   (`-26 T, -10 M`, updating `WindowFieldParity.setup[805]: CX 519 1559 -> CX 1565 1559`).
3. **Kernel-Proved Pruned 4-Bit High Decoders at `B = 132` (`11 -> 4 T`, `-14 T`) & `B = 102` (`11 -> 8 T`, `-6 T`) = `-20 T`**:
   `decoder132Pruned` (`k ∈ 0..8`, `decide +kernel`, axioms `[propext]`) and
   `decoder102Pruned` (`k ∈ 0..12`, `decide +kernel`, axioms `[propext]`).
4. **Syntactically Provable Known-Bit `|0>` / `|1>` Toffoli Elimination (`-28 T`: `-21 T` `dropCtlW` + `-7 T` `ccxToCxAt`)**:
   - `dropCtlW` on `zeroWire`-mapped controls `395` (`enterP15E`/`enterInvP15E e1`, `-7 T`),
     `425` (`e3`, `-7 T`), `440` (`e4`, `-7 T`) = `-21 T` (applied strictly to the 32/33-gate enter/enterInv gadgets).
   - `ccxToCxAt` on known-`|1>` post-`measureX` Toffolis in `leaveXE5` (`idx 2299`, `-1 T × 2`),
     `unleaveXE5` (`idx 85, 156`, `-2 T × 2`), and `portalC450_cut24` (`idx 70`, clean wire `528`, `-1 T`) = `-7 T`.
5. **Unconditional Gadget-Local `ReadoutSwap` (`100` sites across walks & cut cores = `-100 T, 0 M`)**:
   Total list-level `readoutSwapAt i j` on each tiny sub-gadget (`j < 970`; tail `p.drop (j + 1)` untouched):
   `walkTrue380F_S` (`-20`), `walkTrue380R_S` (`-19`), `walkFalse450Ext24F_S` (`-25`), `walkFalse450Ext24R_S` (`-25`),
   `core380To410F/R_S` (`-4`), `core410To425F/R_S` (`-2`), `archiveSeg450Ext24Div/Mul_S` (`-5`).
   Per-half deltas vs `V1b` (`2,028,703 T`): div `aD = 153, bD = 30`; mul `aM = 151, bM = 30`; sum `304 T / 60 M`.
-/

section
set_option maxRecDepth 40000

namespace ECDSAAdd.Entrant.W4_Q1518_Late450_Stack

open ECDSAAdd ECDSAAdd.Entrant Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField Baselines ControlledPointLayout CompressedPointDialog StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer StairConcreteAssembly StairPacket W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge W4_Q1518_Assembly W4_Q1518_Late450

open private
  ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut.InteriorEdge.newR
  from ECDSAAdd.Submission.Entrant.MainM0

/-! ## 1. Total Gadget-Local List-Level Rewrite Primitives -/

/-- Drop all `.CCX` gates controlled on wire `w` (used on clean `|0>` shadow controls `395/425/440`). -/
def dropCtlW (w : Wire) (p : Program) : Program :=
  p.filter fun
    | .CCX a b _ => a != w && b != w
    | _ => true

/-- Check whether `cs` is the single-element correction `[.CZ a b]` or `[.CZ b a]`. -/
def isCZPair (a b : Wire) : List Correction → Bool
  | [.CZ x y] => (x == a && y == b) || (x == b && y == a)
  | _ => false

/-- Keep every instruction except `.X d`. -/
def notXd (d : Wire) : Instr → Bool
  | .X x => x != d
  | _ => true

/-- Total single-site `ReadoutSwap` at indices `(i, j)` (`i + 3 ≤ j`):
    rewrites `CCX a b u; CX u d; measureX u [] [CZ a b]; mid; measureX d c0 c1`
    to `CX u d; measureX u [] []; flipGate; measureX d c0 (.CZ a b :: c1); midClean`
    while keeping `p.drop (j + 1)` as an untouched tail pointer. -/
def readoutSwapAt (i j : Nat) (p : Program) : Program :=
  match p.drop i with
  | .CCX a b u :: .CX u' d :: .measureX u'' [] c1u :: rest =>
      if u == u' && u == u'' && isCZPair a b c1u &&
         u != d && a != d && b != d && a != u && b != u && a != b then
        let span := j - (i + 3)
        match rest.drop span with
        | .measureX t c0d c1d :: suf =>
            if t == d then
              let mid := rest.take span
              let midClean := mid.filter (notXd d)
              let flips := mid.length - midClean.length
              let flipGate : Program := if flips % 2 == 1 then [.X d] else []
              p.take i ++ [.CX u d, .measureX u [] []] ++ flipGate ++
                [.measureX d c0d (.CZ a b :: c1d)] ++ midClean ++ suf
            else p
        | _ => p
      else p
  | _ => p

/-- Total single-gate known-`|1>` Toffoli simplification at index `idx`:
    replaces `p[idx] = .CCX a b t` with `.CX a t` (`keepFirst = true`) or `.CX b t` (`keepFirst = false`),
    keeping `p.drop (idx + 1)` as an untouched tail pointer. -/
def ccxToCxAt (idx : Nat) (keepFirst : Bool) (p : Program) : Program :=
  match p.drop idx with
  | .CCX a b t :: suf =>
      p.take idx ++ [if keepFirst then .CX a t else .CX b t] ++ suf
  | _ => p

/-- Every instruction in `dropCtlW w p` is an input instruction of `p`. -/
theorem dropCtlW_sub (w : Wire) (p : Program) : ∀ x ∈ dropCtlW w p, x ∈ p :=
  fun _ hx => List.mem_of_mem_filter hx

/-- `dropCtlW w` preserves `GatePhysical`. -/
theorem dropCtlW_physical (w : Wire) {p : Program} (h : GatePhysical p) :
    GatePhysical (dropCtlW w p) :=
  fun x hx => h x (dropCtlW_sub w p x hx)

/-- Every instruction in `readoutSwapAt i j p` is an input instruction of `p`, an `.X`, or a `.measureX`
    (the total list-level `readoutSwapPass_sub` contract for `n1-piece` K3/K4). -/
theorem readoutSwapAt_sub (i j : Nat) (p : Program) :
    ∀ x ∈ readoutSwapAt i j p,
      x ∈ p ∨ (∃ t, x = .X t) ∨ (∃ t c0 c1, x = .measureX t c0 c1) := by
  intro x hx
  unfold readoutSwapAt at hx
  cases hd : p.drop i with
  | nil => rw [hd] at hx; exact Or.inl hx
  | cons g0 r0 =>
    cases g0 with
    | X _ | CX _ _ | measureX _ _ _ => rw [hd] at hx; exact Or.inl hx
    | CCX a b u =>
      cases r0 with
      | nil => rw [hd] at hx; exact Or.inl hx
      | cons g1 r1 =>
        cases g1 with
        | X _ | CCX _ _ _ | measureX _ _ _ => rw [hd] at hx; exact Or.inl hx
        | CX u' d =>
          cases r1 with
          | nil => rw [hd] at hx; exact Or.inl hx
          | cons g2 rest =>
            cases g2 with
            | X _ | CX _ _ | CCX _ _ _ => rw [hd] at hx; exact Or.inl hx
            | measureX u'' c0u c1u =>
              cases c0u with
              | cons _ _ => rw [hd] at hx; exact Or.inl hx
              | nil =>
                rw [hd] at hx
                dsimp only at hx
                by_cases hc1 :
                    (u == u' && u == u'' && isCZPair a b c1u &&
                     u != d && a != d && b != d && a != u && b != u && a != b) = true
                · rw [if_pos hc1] at hx
                  have hpi : p = p.take i ++ (.CCX a b u :: .CX u' d :: .measureX u'' [] c1u :: rest) := by
                    rw [← hd, List.take_append_drop]
                  have hu : u = u' := by
                    simp only [Bool.and_eq_true, beq_iff_eq] at hc1
                    exact hc1.1.1.1.1.1.1.1.1
                  cases hr : rest.drop (j - (i + 3)) with
                  | nil => rw [hr] at hx; exact Or.inl hx
                  | cons gm suf =>
                    cases gm with
                    | X _ | CX _ _ | CCX _ _ _ => rw [hr] at hx; exact Or.inl hx
                    | measureX t c0d c1d =>
                      rw [hr] at hx
                      dsimp only at hx
                      by_cases ht : (t == d) = true
                      · rw [if_pos ht] at hx
                        have hrest : rest = rest.take (j - (i + 3)) ++ (.measureX t c0d c1d :: suf) := by
                          rw [← hr, List.take_append_drop]
                        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
                        rcases hx with (((((hx | (rfl | rfl)) | hx) | rfl) | hx) | hx)
                        · exact Or.inl (by rw [hpi]; exact List.mem_append_left _ hx)
                        · subst hu
                          exact Or.inl (by rw [hpi]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
                        · exact Or.inr (Or.inr ⟨u, [], [], rfl⟩)
                        · split_ifs at hx
                          · simp only [List.mem_singleton] at hx
                            exact Or.inr (Or.inl ⟨d, hx⟩)
                          · cases hx
                        · exact Or.inr (Or.inr ⟨d, c0d, .CZ a b :: c1d, rfl⟩)
                        · have hm : x ∈ rest.take (j - (i + 3)) := List.mem_of_mem_filter hx
                          have hmr : x ∈ rest := by rw [hrest]; exact List.mem_append_left _ hm
                          exact Or.inl (by rw [hpi]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmr))))
                        · have hmr : x ∈ rest := by rw [hrest]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
                          exact Or.inl (by rw [hpi]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmr))))
                      · rw [if_neg ht] at hx; exact Or.inl hx
                · rw [if_neg hc1] at hx; exact Or.inl hx

/-- `readoutSwapAt i j` preserves `GatePhysical`. -/
theorem readoutSwapAt_physical (i j : Nat) {p : Program} (h : GatePhysical p) :
    GatePhysical (readoutSwapAt i j p) := by
  intro x hx
  rcases readoutSwapAt_sub i j p x hx with hm | ⟨t, rfl⟩ | ⟨t, c0, c1, rfl⟩
  · exact h x hm
  · trivial
  · trivial

/-- Every instruction in `ccxToCxAt idx keepFirst p` is an input instruction of `p`, or `.CX a t` / `.CX b t`
    from an input `.CCX a b t ∈ p`. -/
theorem ccxToCxAt_sub (idx : Nat) (keepFirst : Bool) (p : Program) :
    ∀ x ∈ ccxToCxAt idx keepFirst p,
      x ∈ p ∨ ∃ a b t, Instr.CCX a b t ∈ p ∧ (x = .CX b t ∨ x = .CX a t) := by
  intro x hx
  unfold ccxToCxAt at hx
  cases hd : p.drop idx with
  | nil => rw [hd] at hx; exact Or.inl hx
  | cons g suf =>
    cases g with
    | X _ | CX _ _ | measureX _ _ _ => rw [hd] at hx; exact Or.inl hx
    | CCX a b t =>
      rw [hd] at hx
      have hp : p = p.take idx ++ (.CCX a b t :: suf) := by
        rw [← hd, List.take_append_drop]
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | rfl) | hx
      · exact Or.inl (by rw [hp]; exact List.mem_append_left _ hx)
      · have hccx : Instr.CCX a b t ∈ p := by
          rw [hp]; exact List.mem_append_right _ List.mem_cons_self
        cases keepFirst
        · exact Or.inr ⟨a, b, t, hccx, Or.inl rfl⟩
        · exact Or.inr ⟨a, b, t, hccx, Or.inr rfl⟩
      · exact Or.inl (by rw [hp]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))

/-- `ccxToCxAt idx keepFirst` preserves `GatePhysical`. -/
theorem ccxToCxAt_physical (idx : Nat) (keepFirst : Bool) {p : Program} (h : GatePhysical p) :
    GatePhysical (ccxToCxAt idx keepFirst p) := by
  intro x hx
  rcases ccxToCxAt_sub idx keepFirst p x hx with hm | ⟨a, b, t, hc, rfl | rfl⟩
  · exact h x hm
  · have := h _ hc
    simp only [RecordedQuantum.PhysicalInstr, ProperGate] at this ⊢
    exact this.2
  · have := h _ hc
    simp only [RecordedQuantum.PhysicalInstr, ProperGate] at this ⊢
    exact this.1

/-! ## 2. Kernel-Proved Pruned 4-Bit High Decoders at `B = 132` (`-14 T`) & `B = 102` (`-6 T`) -/

def decoder132Pruned : Program :=
  [.CX 32 0, .X 0,
   .CX 32 4, .CX 32 11, .CX 32 25,
   .CX 31 1,
   .CX 0 3, .CX 1 3,
   .CCX 30 3 5,
   .CX 30 6, .CX 5 6,
   .CX 3 9, .CX 5 9, .CX 1 10, .CX 6 10,
   .CCX 29 9 13, .CCX 29 5 14, .CCX 29 10 15,
   .CX 29 16, .CX 13 16, .CX 14 16, .CX 15 16,
   .CX 9 21, .CX 13 21, .CX 5 22, .CX 14 22, .CX 10 23, .CX 15 23, .CX 6 24, .CX 16 24]

theorem decoder132Pruned_checked :
    ∀ k : Fin 9, ∀ q : Fin 33,
      (run decoder132Pruned [] ⟨false, Decoder87.input k.val⟩).basis q =
        (run Decoder87.full [] ⟨false, Decoder87.input k.val⟩).basis q := by
  decide +kernel

theorem decoder132Pruned_counts :
    toffoliCount decoder132Pruned + 7 = toffoliCount Decoder87.full ∧
    measurementCount decoder132Pruned = 0 := by
  decide +kernel

def decoder102Pruned : Program :=
  [.CX 32 0, .X 0,
   .CCX 31 32 2,
   .CX 31 1, .CX 2 1,
   .CX 32 4, .CX 2 4,
   .CX 0 3, .CX 1 3,
   .CX 2 12, .CX 2 27,
   .CCX 30 3 5, .CCX 30 1 6,
   .CX 30 7, .CX 5 7, .CX 6 7,
   .CX 3 9, .CX 5 9, .CX 1 10, .CX 6 10, .CX 4 11, .CX 7 11,
   .CCX 29 9 13, .CCX 29 5 14, .CCX 29 10 15, .CCX 29 6 16, .CCX 29 11 17,
   .CX 29 18, .CX 13 18, .CX 14 18, .CX 15 18, .CX 16 18, .CX 17 18,
   .CX 9 21, .CX 13 21, .CX 5 22, .CX 14 22, .CX 10 23, .CX 15 23, .CX 6 24, .CX 16 24,
   .CX 11 25, .CX 17 25, .CX 7 26, .CX 18 26]

theorem decoder102Pruned_checked :
    ∀ k : Fin 13, ∀ q : Fin 33,
      (run decoder102Pruned [] ⟨false, Decoder87.input k.val⟩).basis q =
        (run Decoder87.full [] ⟨false, Decoder87.input k.val⟩).basis q := by
  decide +kernel

theorem decoder102Pruned_counts :
    toffoliCount decoder102Pruned + 3 = toffoliCount Decoder87.full ∧
    measurementCount decoder102Pruned = 0 := by
  decide +kernel

def high132Map (L : StairCodec.Layout) (q : Wire) : Wire :=
  if q < 29 then L.highWork q else L.A (4 + (q - 29))

def high132Program (L : StairCodec.Layout) : Program :=
  renameProgram (high132Map L) decoder132Pruned

def high102Program (L : StairCodec.Layout) : Program :=
  renameProgram (StairCodec.high87Map L) decoder102Pruned

def unpack380BodyG0_S : Program :=
  unrelocate132 ++
  W4_ShadowCodec.constGeToggle layout380Aligned 132 73 flagF380 flagU380 ++
  unpackDecOptWithHigh codecLayout380 132 (high132Program codecLayout380) ++
  W4_ShadowCodecBridge.shadowUnpackPostG0 layout380Aligned 132 73 flagU380 flagN380

def unpack410BodyG0_S : Program :=
  unrelocate102 ++
  W4_ShadowCodecBridge.constGeUncond layout410Aligned 102 58 flagU410 ++
  unpackDecOptWithHigh codecLayout410 102 (high102Program codecLayout410) ++
  W4_ShadowCodecBridge.shadowUnpack0bPostG0 layout410Aligned 102 58 flagF410 flagU410 flagN410

def firstUnpack380Head_S : Program :=
  renameProgram phaseRelabel unpack380BodyG0_S ++ phaseBReturn132Full

/-! ## 3. Atomic Gadget-Local Rewrites for Walks & Cut Cores -/

/-- Forward `ReadoutSwap` site `(i, j)` on `e.newF[0]` for each `InteriorEdge`. -/
def edgeFPos (w : Shadow20.MergeCut.InteriorWindow) : Nat × Nat :=
  match w with
  | .wide _ => (219, 275)
  | _ => (169, 210)

/-- Reverse `ReadoutSwap` site `(i, j)` on `e.newR[2]` for each `InteriorEdge`. -/
def edgeRPos (w : Shadow20.MergeCut.InteriorWindow) : Nat × Nat :=
  match w with
  | .short ⟨0, _⟩  => (277, 294)
  | .short ⟨1, _⟩  => (334, 353)
  | .short ⟨2, _⟩  => (382, 399)
  | .short ⟨3, _⟩  => (439, 458)
  | .short ⟨4, _⟩  => (487, 504)
  | .short ⟨5, _⟩  => (544, 563)
  | .short ⟨6, _⟩  => (592, 609)
  | .short ⟨7, _⟩  => (651, 674)
  | .wide ⟨0, _⟩   => (736, 759)
  | .wide ⟨1, _⟩   => (806, 829)
  | .wide ⟨2, _⟩   => (869, 892)
  | .wide ⟨3, _⟩   => (939, 962)
  | .wide ⟨4, _⟩   => (942, 965)
  | .wide ⟨5, _⟩   => (872, 895)
  | .wide ⟨6, _⟩   => (806, 829)
  | .wide ⟨7, _⟩   => (736, 759)
  | .wide ⟨8, _⟩   => (666, 689)
  | .wide ⟨9, _⟩   => (594, 613)
  | .end15 ⟨0, _⟩  => (526, 543)
  | .end15 ⟨1, _⟩  => (478, 497)
  | .end15 ⟨2, _⟩  => (421, 438)
  | _              => (0, 0)

def edgeNewF_S (e : Shadow20.MergeCut.InteriorEdge) : List Program :=
  let (i, j) := edgeFPos e.left
  match e.newF with
  | f0 :: rest => readoutSwapAt i j f0 :: rest
  | [] => []

def edgeNewR_S (e : Shadow20.MergeCut.InteriorEdge) : List Program :=
  let (i, j) := edgeRPos e.left
  match e.newR with
  | [r0, r1, r2] => [r0, r1, readoutSwapAt i j r2]
  | xs => xs

def interiorPrefixF_S (d : Bool) : List Program :=
  match Shadow20.MergeCut.interiorPrefixF d with
  | p0 :: rest => readoutSwapAt 219 263 p0 :: rest
  | [] => []

def midSpan24RawF_S (d : Bool) : Program :=
  (edgesMidCore24.flatMap (fun e => edgeNewF_S e ++ Shadow20.MergeCut.interiorBodyF d e.right) ++
    edgeNewF_S edge56 ++
    [Shadow20.MixedWindow.packW d 135 125, Shadow7.archiveLoadP ⟨5, by decide⟩ d]).flatten

def midSpan24RawR_exact_S (d : Bool) : Program :=
  ([Shadow7.archiveRestoreP ⟨5, by decide⟩ d, Shadow20.MixedWindow.unpackW d 135 125] ++
    edgeNewR_S edge56 ++ Shadow20.MergeCut.interiorBodyR d (.short 5) ++
    edgeNewR_S ⟨.short 4, .short 5, 195, 7⟩ ++
    Shadow20.MergeCut.interiorBodyR d (.short 4) ++
    edgeNewR_S ⟨.short 3, .short 4, 202, 8⟩ ++
    Shadow20.MergeCut.interiorBodyR d (.short 3) ++
    edgeNewR_S ⟨.short 2, .short 3, 210, 7⟩ ++
    Shadow20.MergeCut.interiorBodyR d (.short 2) ++
    edgeNewR_S ⟨.short 1, .short 2, 217, 8⟩).flatten

def leave15EC_e0_cut7_S : Program := readoutSwapAt 169 210 leave15EC_e0_cut7
def unleave15EC_e0_cut7_S : Program := readoutSwapAt 526 543 unleave15EC_e0_cut7
def leave15EC_e2_cut7_S : Program := readoutSwapAt 169 210 leave15EC_e2_cut7
def unleave15EC_e2_cut7_S : Program := readoutSwapAt 421 438 unleave15EC_e2_cut7
def leaveX_S : Program := readoutSwapAt 169 210 Shadow20.MergeCut.leaveX
def unleaveX_S : Program := readoutSwapAt 373 392 Shadow20.MergeCut.unleaveX

def edge34P_newF_S : List Program :=
  match Shadow20.MergeCut.edge34P.newF with
  | f0 :: rest => readoutSwapAt 169 210 f0 :: rest
  | [] => []

def edge45P_newF_S : List Program :=
  match Shadow20.MergeCut_h31.edge45P_h31.newF with
  | f0 :: rest => readoutSwapAt 169 210 f0 :: rest
  | [] => []

def edge45P_newR_S : List Program :=
  match Shadow20.MergeCut_h31.edge45P_h31.newR with
  | [r0, r1, r2] => [r0, r1, readoutSwapAt 314 327 r2]
  | xs => xs

def edge34P_newR_S : List Program :=
  match Shadow20.MergeCut.edge34P.newR with
  | [r0, r1, r2] => [r0, r1, readoutSwapAt 373 392 r2]
  | xs => xs

/-- `leaveXE5` with its single known-`|1>` `CCX -> CX` at index `2299` and `ReadoutSwap` at `(114, 140)`. -/
def leaveXE5_S : Program :=
  readoutSwapAt 114 140 (ccxToCxAt 2299 false Shadow20.MergeCut_h31.leaveXE5_h31)

/-- `unleaveXE5` with its two known-`|1>` `CCX -> CX` gates at indices `82` & `168` and `ReadoutSwap` at `(264, 283)`. -/
def unleaveXE5_S : Program :=
  readoutSwapAt 264 283 (ccxToCxAt 168 false (ccxToCxAt 82 true Shadow20.MergeCut_h31.unleaveXE5_h31))

def portalCM450_S : Program :=
  readoutSwapAt 312 377 Shadow20.MergeCut.portalCM450

def portalC450_cut24_S (clean528 : Bool) : Program :=
  readoutSwapAt 238 303 (if clean528 then ccxToCxAt 70 true portalC450_cut24 else portalC450_cut24)

def exitNew450F_S : List Program :=
  [leaveXE5_S, ParkEndpoint450.parkP450, Shadow20.MergeCut.portalInvM450,
   Shadow20.MergeCut_h31.tickWX450_h31, Shadow7.exitLoadP 450 false]

def headNew450R_S : List Program :=
  [Shadow7.exitRestoreP 450 false, Shadow20.MergeCut_h31.recvXE5_h31, portalCM450_S,
   ParkEndpoint450.parkInvP450, unleaveXE5_S]

def forwardSuffix450P_S : List Program :=
  edge34P_newF_S ++ (Shadow20.MergeCut.mid4F ++ (edge45P_newF_S ++ (Shadow20.MergeCut_h31.mid5F_h31 ++ exitNew450F_S)))

def reversePrefix450P_S : List Program :=
  headNew450R_S ++ (Shadow20.MergeCut_h31.mid5R_h31 ++ (edge45P_newR_S ++ (Shadow20.MergeCut.mid4R ++ edge34P_newR_S)))

def mixedTrue380F_S : Program :=
  (interiorPrefixF_S true ++
    edgesPreMid.flatMap (fun e => edgeNewF_S e ++ Shadow20.MergeCut.interiorBodyF true e.right)).flatten ++
  rebindShadow7Mid24 (midSpan24RawF_S true) ++
  ([Shadow7.routed ⟨6, by decide⟩ 1 14] ++
    edgesPostMid24To380.flatMap (fun e => edgeNewF_S e ++ Shadow20.MergeCut.interiorBodyF true e.right) ++
    [leave15EC_e0_cut7_S,
     ParkEndpoint380.parkP380, lowOrientCutWalk380_66, parkFlags380Walk,
     Shadow20.MixedWindow.packW true 380 370, Shadow7.exitLoadP 380 true]).flatten

def mixedTrue380R_S : Program :=
  ([Shadow7.exitRestoreP 380 true, Shadow20.MixedWindow.unpackW true 380 370,
    unparkFlags380Walk, lowOrientCutWalk380_66, ParkEndpoint380.parkInvP380,
    unleave15EC_e0_cut7_S] ++
    Shadow20.MergeCut.interiorBodyR true (.end15 0) ++
    edgesPost67To380.reverse.flatMap (fun e => edgeNewR_S e ++ Shadow20.MergeCut.interiorBodyR true e.left) ++
    edgeNewR_S edge67 ++ [StairPacket.TickCut.Hosted.unroutedHigh ⟨6, by decide⟩ 1 14]).flatten ++
  rebindShadow7Mid24 (midSpan24RawR_exact_S true) ++
  (Shadow20.MergeCut.interiorBodyR true (.short 1) ++
    edgesPreMid.reverse.flatMap (fun e => edgeNewR_S e ++ Shadow20.MergeCut.interiorBodyR true e.left) ++
    Shadow20.MergeCut.interiorSuffixR).flatten

def mixedFalse450Ext24F_S : Program :=
  (interiorPrefixF_S false ++
    edgesPreMid.flatMap (fun e => edgeNewF_S e ++ Shadow20.MergeCut.interiorBodyF false e.right)).flatten ++
  rebindShadow7Mid24 (midSpan24RawF_S false) ++
  ([Shadow7.routed ⟨6, by decide⟩ 1 14] ++
    edgesPostMid24To425.flatMap (fun e => edgeNewF_S e ++ Shadow20.MergeCut.interiorBodyF false e.right) ++
    forwardSuffix450P_S).flatten

def mixedFalse450Ext24R_S : Program :=
  (reversePrefix450P_S ++
    [Shadow15End.TickCut15E.unrouted15EHigh Shadow20.MixedWindow425.e3 1 14,
     Shadow15End.archiveRestoreP15E ⟨2, by decide⟩ false,
     Shadow20.MixedWindow.unpackW false 410 400] ++
    edgesPost67To425.reverse.flatMap (fun e => edgeNewR_S e ++ Shadow20.MergeCut.interiorBodyR false e.left) ++
    edgeNewR_S edge67 ++ [StairPacket.TickCut.Hosted.unroutedHigh ⟨6, by decide⟩ 1 14]).flatten ++
  rebindShadow7Mid24 (midSpan24RawR_exact_S false) ++
  (Shadow20.MergeCut.interiorBodyR false (.short 1) ++
    edgesPreMid.reverse.flatMap (fun e => edgeNewR_S e ++ Shadow20.MergeCut.interiorBodyR false e.left) ++
    Shadow20.MergeCut.interiorSuffixR).flatten

/-! ## 4. Stacked `380`, `410`, `450` Walk & Cut-Row Pieces (Total, Gadget-Local) -/

def walkTrue380F_S : Program :=
  renameProgram Stair44WalkMap.first (Rolling1588TickGap.forward true 1 15) ++
  renameProgram Stair44WalkMap.rest (Rolling1588TickGap.forward true 16 29 ++ mixedTrue380F_S)

def walkTrue380R_S : Program :=
  renameProgram Stair44WalkMap.rest (mixedTrue380R_S ++ Rolling1588.reverse true 16 29) ++
  renameProgram Stair44WalkMap.first (Rolling1588.reverse true 1 15)

def walkFalse450Ext24F_S (tail : Nat) : Program :=
  renameProgram Stair44WalkMap.first (Rolling1588TickGap.forward false 1 15) ++
  renameProgram Stair44WalkMap.rest (Rolling1588TickGap.forward false 16 29 ++
    mixedFalse450Ext24F_S ++ Rolling1588TickGap.forward false 451 tail)

def walkFalse450Ext24R_S (tail : Nat) : Program :=
  renameProgram Stair44WalkMap.rest (Rolling1588.reverse false 451 tail ++
    mixedFalse450Ext24R_S ++ Rolling1588.reverse false 16 29) ++
  renameProgram Stair44WalkMap.first (Rolling1588.reverse false 1 15)


def core380To410F_S : Program :=
  renameProgram phiSeg132'
    (([dropCtlW 395 (Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e1),
       Shadow15End.routed15E Shadow20.MixedWindow425.e1 0 1,
       Shadow15End.routed15E Shadow20.MixedWindow425.e1 1 14] ++
      edgeNewF_S edge12 ++
      Shadow20.MergeCut.interiorBodyF true (.end15 2) ++
      [leave15EC_e2_cut7_S,
       ParkEndpoint410.parkP410, lowOrientCut410Seg_51, parkFlags410Seg,
       Shadow20.MixedWindow.packW true 410 400, Shadow7.exitLoadP 410 true]).flatten)

def core380To410R_S : Program :=
  renameProgram phiSeg132'
    (([Shadow7.exitRestoreP 410 true, Shadow20.MixedWindow.unpackW true 410 400,
       unparkFlags410Seg, lowOrientCut410Seg_51, ParkEndpoint410.parkInvP410,
       unleave15EC_e2_cut7_S] ++
      Shadow20.MergeCut.interiorBodyR true (.end15 2) ++
      edgeNewR_S edge12 ++
      [Shadow15End.TickCut15E.unrouted15EHigh Shadow20.MixedWindow425.e1 1 14,
       Shadow15End.unrouted15E Shadow20.MixedWindow425.e1 0 1,
       dropCtlW 395 (Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e1)]).flatten)

def cutRow380Div_S : Program :=
  unpack380BodyG0_S ++ moveF3_380_in ++ core380To410F_S ++
    move132To102Full ++ pack410BodyG0 ++ row380PacketsDiv

def cutRow380Mul_S : Program :=
  row380PacketsMul ++ unpack410BodyG0_S ++ move102To132Full ++
    core380To410R_S ++ moveF3_380_out ++ pack380BodyG0

def packW425_415_PC : Program :=
  renameProgram (OB5.sig 425)
    (renameProgram (MeasuredCodec5.label (History5.historyMap base 410)) PackCutTrip.E138)

def unpackW425_415_PC : Program :=
  renameProgram (OB5.sig 425)
    (renameProgram (MeasuredCodec5.label (History5.historyMap base 410)) PackCutExit.D26)

def core410To425F_PC : Program :=
  ([Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e3,
    Shadow15End.routed15E Shadow20.MixedWindow425.e3 0 1,
    Shadow15End.routed15E Shadow20.MixedWindow425.e3 1 14,
    Shadow20.MergeCut.leaveX,
    ParkEndpoint425.parkP425,
    lowOrientCut425Seg_43,
    parkFlags425Seg,
    packW425_415_PC,
    Shadow7.exitLoadP 425 true]).flatten

def core410To425R_PC : Program :=
  ([Shadow7.exitRestoreP 425 true,
    unpackW425_415_PC,
    unparkFlags425Seg,
    lowOrientCut425Seg_43,
    ParkEndpoint425.parkInvP425,
    Shadow20.MergeCut.unleaveX,
    Shadow15End.TickCut15E.unrouted15EHigh Shadow20.MixedWindow425.e3 1 14,
    Shadow15End.unrouted15E Shadow20.MixedWindow425.e3 0 1,
    Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e3]).flatten

def core410To425F_S : Program :=
  renameProgram phiSeg102'
    (([dropCtlW 425 (Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e3),
       Shadow15End.routed15E Shadow20.MixedWindow425.e3 0 1,
       Shadow15End.routed15E Shadow20.MixedWindow425.e3 1 14,
       leaveX_S,
       ParkEndpoint425.parkP425,
       lowOrientCut425Seg_43,
       parkFlags425Seg,
       packW425_415_PC,
       Shadow7.exitLoadP 425 true]).flatten)

def core410To425R_S : Program :=
  renameProgram phiSeg102'
    (([Shadow7.exitRestoreP 425 true,
       unpackW425_415_PC,
       unparkFlags425Seg,
       lowOrientCut425Seg_43,
       ParkEndpoint425.parkInvP425,
       unleaveX_S,
       Shadow15End.TickCut15E.unrouted15EHigh Shadow20.MixedWindow425.e3 1 14,
       Shadow15End.unrouted15E Shadow20.MixedWindow425.e3 0 1,
       dropCtlW 425 (Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e3)]).flatten)

def cutRow410Div_S : Program :=
  unpack410BodyG0_S ++ core410To425F_S ++ move102To87Full ++ pack425BodyG0 ++ row410PacketsDiv

def cutRow410Mul_S : Program :=
  row410PacketsMul ++ unpack425BodyG0 ++ move87To102Full ++ core410To425R_S ++ pack410BodyG0

def core450FY_S_V (drop24 : Bool) : Program :=
  let mid : Program :=
    ((TailB3_h31.coreL450FY_h31.drop 2).take 2 ++ edge45P_newF_S ++ (TailB3_h31.coreL450FY_h31.drop 7).take 2).flatten
  let parkP : Program := TailB3_h31.coreL450FY_h31.getD 10 []
  dropCtlW 440 (Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e4) ++
    mid ++ leaveXE5_S ++ parkP ++ (if drop24 then portalInvC450_cut24 else portalInvC450_cut23)

def core450FY_S : Program := core450FY_S_V true

def core450RY_S (clean528 : Bool) : Program :=
  let parkInvP : Program := TailB3_h31.coreL450RY_h31.getD 1 []
  let mid : Program :=
    ((TailB3_h31.coreL450RY_h31.drop 3).take 2 ++ edge45P_newR_S ++ (TailB3_h31.coreL450RY_h31.drop 8).take 2).flatten
  portalC450_cut24_S clean528 ++ parkInvP ++ unleaveXE5_S ++ mid ++
    dropCtlW 440 (Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e4)

def archiveSeg450Ext24Div_S_V (drop24 : Bool) : Program :=
  let cp := checkpointPrimitives
  let w := StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf 426)
  let f := History5.historyMap w 425
  let coreBody :=
    renameProgram (rowSwapPerm24 87)
      (renameProgram TailB2.phiSeg87' (core450FY_S_V drop24) ++
        (if drop24 then orient450_cut32 else orient450_cut31) ++ TailB2.ArchiveSeg88.loadP)
  unpack425BodyG0 ++ coreBody ++ move12_87_62 ++
    renameProgram (rowSwapPerm24 62) (cp.pack 62) ++
    renameProgram (MeasuredCodec5.label f) PackCutTrip.E138

def archiveSeg450Ext24Div_S : Program := archiveSeg450Ext24Div_S_V true

def archiveSeg450Ext24Mul_S (extraClean : List Wire := []) : Program :=
  let cp := checkpointPrimitives
  let w := PackCutExitRows.segW 425
  let f := History5.historyMap w 425
  renameProgram (rowSwapPerm24 62) (cp.unpack 62) ++
    move12_62_87 ++
    renameProgram (rowSwapPerm24 87)
      (TailB2.ArchiveSeg88.restoreP ++ orientR450_cut32 ++
        renameProgram (MeasuredCodec5.label f) PackCutExit.D26 ++
        renameProgram TailB2.phiSeg87' (core450RY_S (extraClean.contains 528))) ++
    pack425BodyG0

def archiveRow450Ext24Div_S_V (drop24 : Bool) : Program :=
  archiveSeg450Ext24Div_S_V drop24 ++ archivePacketsExt24F

def archiveRow450Ext24Div_S : Program := archiveRow450Ext24Div_S_V true
def archiveRow450Ext24Mul_S (extraClean : List Wire := []) : Program :=
  archivePacketsExt24R ++ archiveSeg450Ext24Mul_S extraClean

/-! ## 5. `PackCutTrip` (`E138`) + `PackCutExit` (`D26`) on Rows `82, 90, 93, 96, 98, AND 100` (`-156 T, -60 M`) -/

def open8 (j : Nat) : List Wire :=
  ([0, 1, 2, 3, 4, 7, 8, 9] : List (Fin 10)).map (fun i =>
    OB5.sig 511 (History5.historyMap base (5 * j) i))

def signPayUpToOpen (hi openPkt : Nat) : List Wire :=
  (List.range' 1 hi).flatMap (fun k => if k = openPkt then open8 k else signPkSitesOf k)

def basePacketExt24NoDp (d j : Nat) : Program :=
  Rolling1588.onPacket j ParityCodec5New.untwist ++
    (cellExt24 true d j 3 2 ++ cellExt24 true d j 4 2 ++
      Rolling1588.onPacket j Rolling1588.bridge7 ++
      cellExt24 true d j 4 2 ++ cellExt24 true d j 3 2 ++
      Rolling1588.onPacket j Rolling1588.bridge5 ++ cellExt24 true d j 4 2) ++
    Rolling1588.onPacket j (ParityCodec5New.twist ++ Rolling1588.ep)

def basePacketExt24NoEp (d j : Nat) : Program :=
  Rolling1588.onPacket j (Rolling1588.dp ++ ParityCodec5New.untwist) ++
    (cellExt24 false d j 4 2 ++ Rolling1588.onPacket j Rolling1588.bridge5 ++
      cellExt24 false d j 3 2 ++ cellExt24 false d j 4 2 ++
      Rolling1588.onPacket j Rolling1588.bridge7inv ++
      cellExt24 false d j 4 2 ++ cellExt24 false d j 3 2) ++
    Rolling1588.onPacket j ParityCodec5New.twist

def hostedPacket24NoDp (hs : List Wire) (d j : Nat) : Program :=
  StairLoan.rebindMany (exclusiveRoles68.drop d) hs
    (renameProgram (OB5.sig 511) (renameProgram (shifted (piExt24 j)) (basePacketExt24NoDp d j)))

def hostedPacket24NoEp (hs : List Wire) (d j : Nat) : Program :=
  StairLoan.rebindMany (exclusiveRoles68.drop d) hs
    (renameProgram (OB5.sig 511) (renameProgram (shifted (piExt24 j)) (basePacketExt24NoEp d j)))

def forwardSegment_PC (B Bnext s e first : Nat) : Program :=
  let cp := checkpointPrimitives
  let w := StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (s + 1))
  let F := History5.historyMap w (5 * first)
  let tDue := 5 * first + 5
  cp.unpack B ++ cp.tickForward s ++
    StairReplay.movedForward w (s + 1) (tDue - (s + 1)) ++
    TickRanges.tick w tDue ++ renameProgram (MeasuredCodec5.label F) PackCutTrip.E138 ++
    StairReplay.movedForward w (tDue + 1) (e - tDue - 1) ++
    cp.orient e ++ renameProgram (OB5.sig e) (Rolling1588.Integer.packFirst base true e) ++
    cp.pack Bnext

def reverseSegment_PC (B Bnext s e first : Nat) : Program :=
  let cp := checkpointPrimitives
  let w := PackCutExitRows.segW s
  let F := History5.historyMap w (5 * first)
  let tDue := 5 * first + 5
  cp.unpack Bnext ++ renameProgram (OB5.sig e) (Rolling1588.unpackAtTick true e) ++
    cp.orientR e ++ StairReplay.movedReverse w (tDue + 1) (e - tDue - 1) ++
    renameProgram (MeasuredCodec5.label F) PackCutExit.D26 ++
    W.ReverseCarry.compactReceiverTick w tDue ++
    StairReplay.movedReverse w (s + 1) (tDue - (s + 1)) ++
    cp.tickReverse s ++ cp.pack B

def cutRowHighDiv_PC (B Bnext s e first len : Nat) : Program :=
  let hs := hosts1518 Bnext false
  let d := depth1518 Bnext false
  renameProgram (rowSwapPerm24 B) (forwardSegment_PC B Bnext s e first) ++
    signErasePay (signPayUpToOpen (first + len - 1) first) ++
    hostedPacket24NoDp hs d first ++
    rowGroupExt24 true Bnext false (first + 1) (len - 1) ++
    signBracketPay (signPayUpTo (first + len - 1))

def cutRowHighMul_PC (B Bnext s e first len : Nat) : Program :=
  let hs := hosts1518 Bnext false
  let d := depth1518 Bnext false
  signErasePay (signPayUpTo (first + len - 1)) ++
    rowGroupExt24 false Bnext false (first + 1) (len - 1) ++
    hostedPacket24NoEp hs d first ++
    signBracketPay (signPayUpToOpen (first + len - 1) first) ++
    renameProgram (rowSwapPerm24 B) (reverseSegment_PC B Bnext s e first)

def cutRow410Div_PC : Program :=
  unpack410BodyG0_S ++ core410To425F_S ++ move102To87Full ++ pack425BodyG0 ++
    (signErasePay (signPayUpToOpen 84 82) ++
      hostedPacket24NoDp (hosts1518 87 false) (depth1518 87 false) 82 ++
      oten87_24 83 false ++
      signBracketPay (signPayUpTo 84))

def cutRow410Mul_PC : Program :=
  (signErasePay (signPayUpTo 84) ++
    oten87_24 83 true ++
    hostedPacket24NoEp (hosts1518 87 false) (depth1518 87 false) 82 ++
    signBracketPay (signPayUpToOpen 84 82)) ++
    unpack425BodyG0 ++ move87To102Full ++ core410To425R_S ++ pack410BodyG0

/-- Packet `100` (`500..504`) `PackCutTrip` (`E138`) in `forwardLastExt24` and `PackCutExit` (`D26`) in `reverseLastExt24`! -/
def forwardLastExt24_PC : Program :=
  let cp := checkpointPrimitives
  let ftSw := renameProgram (rowSwapPerm24 12) cp.forwardTerminal
  let f100f : Fin 10 → Wire := fun i => OB5.sig 511 (History5.historyMap base 500 i)
  renameProgram (rowSwapPerm24 12) (cp.unpack 12 ++ cp.tickForward 500 ++ cp.middleForward 501 4) ++
    ftSw.take 748 ++
    renameProgram (MeasuredCodec5.label f100f) PackCutTrip.E138 ++
    ftSw.drop 912

def reverseLastExt24_PC : Program :=
  let cp := checkpointPrimitives
  let mr := cp.middleReverse 501 5
  let F100R := History5.historyMap (PackCutExitRows.segW 500) 500
  renameProgram (rowSwapPerm24 12)
    (cp.reverseTerminal ++
      renameProgram (MeasuredCodec5.label F100R) PackCutExit.D26 ++
      mr.drop 164 ++
      cp.tickReverse 500 ++ cp.pack 12)

/-- `WindowFieldParity.setup` with Packet-100 parity wire updated from index `6` (`519`) to index `9` (`1565`)
    matching `PackCutTrip.E138` / `open8 100`. -/
def setupOpen100 : Program :=
  WindowFieldParity.setup.set 805 (.CX 1565 FrontierEntry1591Field.host)

def tail100Div_PC : Program :=
  hostedPacket24NoDp [] 68 100 ++ hostedGroupExt24 [] true 68 101 1

def tail100Mul_PC : Program :=
  hostedGroupExt24 [] false 68 101 1 ++ hostedPacket24NoEp [] 68 100

/-! ## 6. Complete Stacked Assembly (`entryQ1518_450_Stack`) -/

/-- Exact clean wire `528` in `archiveSeg450Ext24Mul_S` (`measureX 528` erased at `t = 450` in `V1b`!). -/
def clean450MulLogical : List Wire := [528]

def row410PacketsDiv_PC : Program :=
  signErasePay (signPayUpToOpen 84 82) ++
    hostedPacket24NoDp (hosts1518 87 false) (depth1518 87 false) 82 ++
    oten87_24 83 false ++
    signBracketPay (signPayUpTo 84)

def row410PacketsMul_PC : Program :=
  signErasePay (signPayUpTo 84) ++
    oten87_24 83 true ++
    hostedPacket24NoEp (hosts1518 87 false) (depth1518 87 false) 82 ++
    signBracketPay (signPayUpToOpen 84 82)

def entryTailPrefix_Stack_V (drop24 : Bool) : Program :=
  group75SignExt24 true ++
    cutRow380Div_S ++
    cutRow410Div_PC ++
    archiveRow450Ext24Div_S_V drop24 ++
    cutRowHighDiv_PC 62 47 450 465 90 3 ++
    cutRowHighDiv_PC 47 32 465 480 93 3 ++
    cutRowHighDiv_PC 32 22 480 490 96 2 ++
    cutRowHighDiv_PC 22 12 490 500 98 2 ++
    forwardLastExt24_PC

def entryTailPrefix_Stack : Program := entryTailPrefix_Stack_V true

def entryLowSuffix_Stack : Program :=
  renameProgram Prefix1590.borrow
    (tail100Div_PC ++
      renameProgram (OB5.sig 511) endPacket760DivOddLoanExt24 ++
      HalfFieldOB5.copyN) ++
    FourScratchWindow.unprefix

def entryFieldHosted_Stack_V (drop24 : Bool) : Program :=
  StairSchedule.fieldRename
    (firstPacketQ1518 true ++ FourScratchWindow.clearProgram ++
      renameProgram Prefix1590.borrow (entryTailPrefix_Stack_V drop24)) ++
    setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename entryLowSuffix_Stack ++
    StairSchedule.hostedX ++ WindowFieldParity.setup

def entryFieldHosted_Stack : Program := entryFieldHosted_Stack_V true

def exitLowPrefix_Stack : Program :=
  FourScratchWindow.clearProgram ++
    renameProgram Prefix1590.borrow
      (HalfFieldOB5.copyN ++
        renameProgram (OB5.sig 511) endPacket760OddLoanExt24 ++
        tail100Mul_PC)

def exitHeadSuffix_Stack : Program :=
  reverseLastExt24_PC ++
    cutRowHighMul_PC 22 12 490 500 98 2 ++
    cutRowHighMul_PC 32 22 480 490 96 2 ++
    cutRowHighMul_PC 47 32 465 480 93 3 ++
    cutRowHighMul_PC 62 47 450 465 90 3 ++
    archiveRow450Ext24Mul_S clean450MulLogical ++
    cutRow410Mul_PC ++
    cutRow380Mul_S ++
    group75SignExt24 false

def exitFieldHosted_Stack : Program :=
  WindowFieldParity.setup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename exitLowPrefix_Stack ++
    setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename
      (renameProgram Prefix1590.borrow exitHeadSuffix_Stack ++
        FourScratchWindow.unprefix ++ firstPacketQ1518 false)

def divide_Stack_V (drop24 : Bool) : Program :=
  phasePlace walkTrue380F_S ++
    phasePlace firstPack380Tail ++
    kernelPlace (entryFieldHosted_Stack_V drop24) ++
    phasePlace reverseEnd ++
    phasePlace (walkFalse450Ext24R_S 55) ++
    phasePlace (renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base))

def divide_Stack : Program := divide_Stack_V true

def divide_Stack_v1a : Program := divide_Stack_V false

def multiply_Stack (k : Nat) : Program :=
  phasePlace (walkFalse450Ext24F_S 54) ++
    phasePlace forwardEnd ++
    kernelPlace exitFieldHosted_Stack ++
    phasePlace firstUnpack380Head_S ++
    phasePlace walkTrue380R_S ++
    exitX1518 k

def generic_Stack_V (drop24 : Bool) (sq : SquareStage1518) (cx cy : Fp) : Program :=
  encodeY (EntryFuseOdd.entryYAllOdd layout (-cy)) ++
    entryX1518 (-cx) ++
    divide_Stack_V drop24 ++ sq.sqProg (ReflectionE1.correction cx) ++ multiply_Stack cx.val ++
    encodeY (EntryFuseOdd.exitYAllOdd layout cy)

def generic_Stack (sq : SquareStage1518) (cx cy : Fp) : Program :=
  generic_Stack_V true sq cx cy

def borrowGeneric_Stack_V (drop24 : Bool) (sq : SquareStage1518) (cx cy : Fp) : Program :=
  renameProgram (Equiv.swap layout.doubleSelect layout.control)
    (renameProgram (FlagTop.rho layout) (generic_Stack_V drop24 sq cx cy))

def borrowGeneric_Stack (sq : SquareStage1518) (cx cy : Fp) : Program :=
  borrowGeneric_Stack_V true sq cx cy

def finite_Stack_V (drop24 : Bool) (sq : SquareStage1518) (C : Point) (cx cy : Fp) : Program :=
  encode (FlagTop.stageNew layout C (FlagEntry.pkW layout) ++
    AboveFieldPointDevelop.encode C ++ AboveFieldPointDevelop.eraseB) ++
    borrowGeneric_Stack_V drop24 sq cx cy ++
    encode (AboveFieldPointDevelop.loadB ++ AboveFieldPointDevelop.decode C ++
      ControlPointEncodingDevelop.borrowOut C)

def finite_Stack (sq : SquareStage1518) (C : Point) (cx cy : Fp) : Program :=
  finite_Stack_V true sq C cx cy

def program_Stack_V (drop24 : Bool) (sq : SquareStage1518) (C : Point) : Program :=
  match C with
  | .zero => []
  | @WeierstrassCurve.Affine.Point.some _ _ _ cx cy hc =>
      renameProgram (Wrapper5.U layout) (finite_Stack_V drop24 sq (.some hc) cx cy)

def program_Stack (sq : SquareStage1518) (C : Point) : Program :=
  program_Stack_V true sq C

def entryQ1518_450_Stack_V (drop24 : Bool) (sq : SquareStage1518) : Challenge.Entry :=
  fun C => normalizeProgram (program_Stack_V drop24 sq C)

def entryQ1518_450_Stack (sq : SquareStage1518) : Challenge.Entry :=
  entryQ1518_450_Stack_V true sq

def entryQ1518_450_Stack_v1a (sq : SquareStage1518) : Challenge.Entry :=
  entryQ1518_450_Stack_V false sq

end ECDSAAdd.Entrant.W4_Q1518_Late450_Stack
end
end
