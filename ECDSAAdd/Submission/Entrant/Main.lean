import ECDSAAdd.Framework.RunAppendAgreement
import ECDSAAdd.Submission.Entrant.BOptimizations
import ECDSAAdd.Submission.Entrant.StairSideA
import ECDSAAdd.Submission.Entrant.QTop
import ECDSAAdd.Submission.Entrant.Stair44Stock
import Mathlib.Tactic
import ECDSAAdd.Framework.WireRenamePool
import ECDSAAdd.Submission.Entrant.CRT
import ECDSAAdd.Submission.Entrant.OddField
import ECDSAAdd.Framework.RecordedPaths
import ECDSAAdd.Framework.MeasuredLocality
import ECDSAAdd.Submission.Entrant.MainP1
import ECDSAAdd.Submission.Entrant.Mixed20D
import ECDSAAdd.Submission.Entrant.MainM
import ECDSAAdd.Submission.Entrant.MainB

section
section
section
section

namespace ECDSAAdd.Entrant.StairPacket.TailB1
open private firstDom hostedGroup1542_ok pieceOK_sub from ECDSAAdd.Submission.Entrant.MainM
open ECDSAAdd.Entrant.StairPacket.WindowSites (entryFieldCutNC exitFieldNC)
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Secp256k1 ECDSAAdd.Challenge ECDSAAdd.Baselines
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairConcreteAssembly
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow440
open ECDSAAdd.Entrant.StairPacket.D15Bridge

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Shadow15 Row 0 (`divide`): replaces ticks `425..439` + `packFirst 435, 440` inside
    `cutRowOdd 87 62 425 450 14 85 4` with `renameProgram phiSeg87 core425FD`, runs `TickRanges.tick w 440`
    before `ArchiveSeg87.loadP`, keeps `PackCutTrip.E138` on packet `85`, and wraps packets `86, 87`
    in `FieldBank86_1542.oten1542 86 true` (`d = 15`, wire `1609`, `Q = 1,542`). -/
def cutRow0_B1 : Program :=
  let p := checkpointPrimitives
  let w := StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf 426)
  let F := History5.historyMap w 425
  let hp := OddFullPass.P1LifeLoan.hostPlan1542
  (p.unpack 87 ++ renameProgram phiSeg87 core425FD ++ TickRanges.tick w 440 ++
    ArchiveSeg87.loadP ++ StairReplay.movedForward w 441 9 ++ p.orient 450 ++
    renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450) ++ p.pack 62 ++
    renameProgram (MeasuredCodec5.label F) PackCutTrip.E138) ++
  (StairLoan.rebindMany (StairSchedule.exclusiveRoles.drop 14) (hp.group true 14 85 5)
    (renameProgram (OB5.sig 511) (renameProgram (shifted (Placement5.pi 85)) (PackCutOdd.oddBasePacketTail 14 85))) ++
   FieldBank86_1542.oten1542 86 true ++
   OddFullPass.P1LifeLoan.hostedGroup hp true 14 88 2)

/-- Shadow15 Row 0 (`multiply`): exact mirror of `cutRow0_B1`. -/
def cutRow0Pk_B1 : Program :=
  let p := checkpointPrimitives
  let w := PackCutExitRows.segW 425
  let F := History5.historyMap w 425
  let hp := OddFullPass.P1LifeLoan.hostPlan1542
  (OddFullPass.P1LifeLoan.hostedGroup hp false 14 88 2 ++
   FieldBank86_1542.oten1542 86 false ++
   PackCutOddExit.AhOdd 14 85 0) ++
  (PackCutExitRows.headX 62 450 ++
   StairReplay.movedReverse w 441 9 ++
   ArchiveSeg87.restoreP ++
   W.ReverseCarry.compactReceiverTick w 440 ++
   renameProgram (MeasuredCodec5.label F) PackCutExit.D26 ++
   renameProgram phiSeg87 core425RD ++ p.pack 87)

abbrev forwardFalseB1 (tail : Nat) : Program := WindowWalkCosts.forward440 tail
abbrev backwardFalseB1 (tail : Nat) : Program := WindowWalkCosts.backward440 tail

def entryTailPrefixCutB1 : Program :=
  WindowFieldCosts.group84Sign true ++
    (cutRow0_B1 ++
    (PackCutOdd.cutRowOdd 62 47 450 465 23 90 2 ++
    (PackCutOdd.cutRowOdd 47 32 465 480 31 93 2 ++
    (PackCutOdd.cutRowOdd 32 22 480 490 37 96 1 ++
    (PackCutOdd.cutRowOdd 22 12 490 500 42 98 1 ++ StairSchedule.forwardLast checkpointPrimitives)))))

def entryLowPrefixCutUB1 : Program :=
  StairLoan.rebindMany StairSchedule.exclusiveRoles (hostPlan.firstPacket true)
      (JointOdd1588.placedFirstPacketOdd WindowCallerCosts.oddFirstHalf true) ++
    FourScratchWindow.clearProgram ++
    renameProgram Prefix1590.borrow entryTailPrefixCutB1

def entryFieldHostedCutNCB1 : Program :=
  StairSchedule.fieldRename entryLowPrefixCutUB1 ++
    WindowFieldParity.setup ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename (WindowParityCaller.entryLowSuffixOddNCU OddFullPass.P1LifeLoan.hostPlan1542) ++
    StairSchedule.hostedX ++ WindowFieldParity.setup

def exitHeadSuffixB1 : Program :=
  StairSchedule.reverseLast checkpointPrimitives ++
    PackCutOddExit.cutRowOddPk 22 12 490 500 42 98 1 ++
    PackCutOddExit.cutRowOddPk 32 22 480 490 37 96 1 ++
    PackCutOddExit.cutRowOddPk 47 32 465 480 31 93 2 ++
    PackCutOddExit.cutRowOddPk 62 47 450 465 23 90 2 ++
    cutRow0Pk_B1 ++
    WindowFieldCosts.group84Sign false

def exitLowSuffixUB1 : Program :=
  renameProgram Prefix1590.borrow exitHeadSuffixB1 ++
    FourScratchWindow.unprefix ++
    StairLoan.rebindMany StairSchedule.exclusiveRoles (hostPlan.firstPacket false)
      (JointOdd1588.placedFirstPacketOdd WindowCallerCosts.oddFirstHalf false)

def exitFieldHostedNCB1 : Program :=
  WindowFieldParity.setup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename (WindowParityCaller.exitLowPrefixOddNCU OddFullPass.P1LifeLoan.hostPlan1542) ++
    WindowFieldParity.setup ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename exitLowSuffixUB1

open Stair44Outer in
def divideB1NC : Program :=
  phasePlace (WindowWalkCosts.forward true 0) ++ phasePlace WindowWalkCosts.firstPackTail ++
    kernelPlace entryFieldHostedCutNCB1 ++
    phasePlace reverseEnd ++ phasePlace (backwardFalseB1 65) ++
    phasePlace (renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base))

open Stair44Outer in
def multiplyB1NC (k : Nat) : Program :=
  phasePlace (forwardFalseB1 64) ++ phasePlace forwardEnd ++
    kernelPlace exitFieldHostedNCB1 ++
    phasePlace WindowWalkCosts.firstUnpackHead ++ phasePlace (WindowWalkCosts.backward true 0) ++
    Stair44PointMap.switchX (phasePlace (ParityXExitInverse23Kernel.x1N k))

def genericB1NC (cx cy : Fp) : Program :=
  Stair44PointMap.encodeY (EntryFuseOdd.entryYAllOdd layout (-cy)) ++
    Stair44PointMap.switchX (FlagEntry.entryXNew layout (FlagEntry.pkW layout) (-cx)) ++
    divideB1NC ++ WindowParityCaller.squareNC (ReflectionE1.correction cx) ++ multiplyB1NC cx.val ++
    Stair44PointMap.encodeY (EntryFuseOdd.exitYAllOdd layout cy)

def borrowGenericB1NC (cx cy : Fp) :=
  renameProgram (Equiv.swap layout.doubleSelect layout.control)
    (renameProgram (FlagTop.rho layout) (genericB1NC cx cy))

def finiteB1NC (C : Point) (cx cy : Fp) : Program :=
  Stair44PointMap.encode (FlagTop.stageNew layout C (FlagEntry.pkW layout) ++
    AboveFieldPointDevelop.encode C ++ AboveFieldPointDevelop.eraseB) ++
    borrowGenericB1NC cx cy ++ Stair44PointMap.encode (AboveFieldPointDevelop.loadB ++
      AboveFieldPointDevelop.decode C ++ ControlPointEncodingDevelop.borrowOut C)

def programB1NC (C : Point) : Program := match C with
  | .zero => []
  | @WeierstrassCurve.Affine.Point.some _ _ _ cx cy hc =>
      renameProgram (Wrapper5.U layout) (finiteB1NC (.some hc) cx cy)

/-! ### Exact Toffoli, Measurement & Slot Bounds (`T <= 2,005,645`, `M <= 1,445,525`, `S <= 68,235,838`) -/

private theorem slots_flatten7 (a b c d e f g : Program) :
    gateSlots [a, b, c, d, e, f, g].flatten =
      gateSlots a + gateSlots b + gateSlots c + gateSlots d + gateSlots e + gateSlots f + gateSlots g := by
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, Challenge.gateSlots_append]; omega

private theorem sum7_le {a b c d e f g A B C D E F G N : Nat}
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) (hd : d ≤ D) (he : e ≤ E) (hf : f ≤ F) (hg : g ≤ G)
    (ht : A + B + C + D + E + F + G ≤ N) :
    a + b + c + d + e + f + g ≤ N := by omega

theorem coreCut_slots_le : gateSlots core425FC ≤ 90000 ∧ gateSlots core425RC ≤ 90000 := by
  have p425 := Shadow7.portal_counts 425 (by decide)
  have p440 := Shadow7.portal_counts 440 (by decide)
  have pk440 := ParkEndpoint440.park440_counts
  have e := Shadow15End.EnterJ15E.enter15E_counts Shadow20.MixedWindow425.e4
  have r0 := WindowSlots.route15E_slots_pub Shadow20.MixedWindow425.e4 0 1
  have r1F : gateSlots (Shadow15End.routed15E Shadow20.MixedWindow425.e4 1 14) ≤ 70000 := by
    simpa only [show 5000 * 14 = 70000 from rfl] using (WindowSlots.route15E_slots_pub Shadow20.MixedWindow425.e4 1 14).1
  have r1R : gateSlots (Shadow15End.TickCut15E.unrouted15EHigh Shadow20.MixedWindow425.e4 1 14) ≤ 70000 :=
    Shadow15End.TickCut15E.tail15E_slots Shadow20.MixedWindow425.e4
  have lv := Shadow15End.leave15E_counts Shadow20.MixedWindow425.e4
  have hv : Shadow15End.start15E Shadow20.MixedWindow425.e4 = 425 ∧ Shadow7.wpP 425 = 37 ∧ Shadow7.wpP 440 = 29 ∧
      Shadow15End.adjW15E 425 = 36 ∧ Shadow15End.liveW15E 425 = 36 ∧ Shadow15End.lows15E 425 = 10 ∧
      Shadow15End.nextWp15E 425 = 29 ∧ Shadow15End.barrel15ESlots 425 false = 2722 ∧
      Shadow15End.barrel15ESlots 425 true = 2718 := by decide +kernel
  dsimp only at lv
  rw [hv.1] at lv
  have hsf := coreF_cut.slots_le
  have hsr := coreR_cut.slots_le
  have hp425F : gateSlots (Shadow7.portalP 425) ≤ 1000 := by rw [p425.2.2.2.2.1, hv.2.1]; omega
  have hp425R : gateSlots (Shadow7.portalInvP 425) ≤ 1000 := by rw [p425.2.2.2.2.2, hv.2.1]; omega
  have hp440F : gateSlots (Shadow7.portalInvP 440) ≤ 1000 := by rw [p440.2.2.2.2.2, hv.2.2.1]; omega
  have hp440R : gateSlots (Shadow7.portalP 440) ≤ 1000 := by rw [p440.2.2.2.2.1, hv.2.2.1]; omega
  have hlvF : gateSlots (Shadow15End.leaveP15E Shadow20.MixedWindow425.e4) ≤ 5000 := by
    rw [lv.2.2.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1]; omega
  have hlvR : gateSlots (Shadow15End.leaveInvP15E Shadow20.MixedWindow425.e4) ≤ 5000 := by
    rw [lv.2.2.2.2.2, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2]; omega
  have heF : gateSlots (Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e4) ≤ 5000 := by
    rw [e.2.2.2.2.1]; decide
  have heR : gateSlots (Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e4) ≤ 5000 := by
    rw [e.2.2.2.2.2]; decide
  have hr0F : gateSlots (Shadow15End.routed15E Shadow20.MixedWindow425.e4 0 1) ≤ 5000 := by
    simpa only [show 5000 * 1 = 5000 from rfl] using r0.1
  have hr0R : gateSlots (Shadow15End.unrouted15E Shadow20.MixedWindow425.e4 0 1) ≤ 5000 := by
    simpa only [show 5000 * 1 = 5000 from rfl] using r0.2
  have hF : gateSlots coreL425F.flatten ≤ 90000 := by
    rw [coreL425F, slots_flatten7]
    exact sum7_le hp425F heF hr0F r1F hlvF (Nat.le_of_eq pk440.2.2.2.2.1) hp440F (by decide)
  have hR : gateSlots coreL425R.flatten ≤ 90000 := by
    rw [coreL425R, slots_flatten7]
    exact sum7_le hp440R (Nat.le_of_eq pk440.2.2.2.2.2) hlvR r1R hr0R heR hp425R (by decide)
  exact ⟨hsf.trans hF, hsr.trans hR⟩


theorem coreCutD_slots_le : gateSlots core425FD ≤ 90000 ∧ gateSlots core425RD ≤ 90000 :=
  ⟨coreCutD_slots.1.trans coreCut_slots_le.1, coreCutD_slots.2.trans coreCut_slots_le.2⟩

attribute [local irreducible] Rolling1588TickGap.forward Rolling1588.reverse
  Shadow20.MergeCut.forward Shadow20.MergeCut.reverse
  Shadow20.MergeCut.forward440M Shadow20.MergeCut.reverse440M
  Stair44WalkRun.forward Stair44WalkRun.backward
  WindowWalkCosts.forward WindowWalkCosts.backward
  WindowWalkCosts.forward440 WindowWalkCosts.backward440
  core425FC core425RC core425FD core425RD ArchiveSeg87.loadP ArchiveSeg87.restoreP

private theorem cancel_eq {f : Nat → Nat} {a b x y d1 d2 k : Nat}
    (hab : a = b) (h1 : x + d1 = f a) (h2 : y + d2 = f b) (hd : d2 = d1 + k) :
    y + k = x := by
  subst hab; omega

theorem walkFalseB1_delta :
    toffoliCount (forwardFalseB1 64) + 514 = toffoliCount (WindowWalkCosts.forward false 79) ∧
    measurementCount (forwardFalseB1 64) + 218 = measurementCount (WindowWalkCosts.forward false 79) ∧
    toffoliCount (backwardFalseB1 65) + 508 = toffoliCount (WindowWalkCosts.backward false 80) ∧
    measurementCount (backwardFalseB1 65) + 217 = measurementCount (WindowWalkCosts.backward false 80) := by
  have h425f := WindowWalkCosts.exactWalksFalse 79
  have h425b := WindowWalkCosts.exactWalksFalse 80
  have h440f := WindowWalkCosts.exactWalksFalse440 64
  have h440b := WindowWalkCosts.exactWalksFalse440 65
  have hf : forwardFalseB1 64 = WindowWalkCosts.forward440 64 := rfl
  have hb : backwardFalseB1 65 = WindowWalkCosts.backward440 65 := rfl
  rw [hf, hb]
  exact
    ⟨cancel_eq (f := fun n => toffoliCount (Stair44WalkRun.forward false n)) (by decide) h425f.1 h440f.1 rfl,
     cancel_eq (f := fun n => measurementCount (Stair44WalkRun.forward false n)) (by decide) h425f.2.2.1 h440f.2.2.1 rfl,
     cancel_eq (f := fun n => toffoliCount (Stair44WalkRun.backward false n)) (by decide) h425b.2.1 h440b.2.1 rfl,
     cancel_eq (f := fun n => measurementCount (Stair44WalkRun.backward false n)) (by decide) h425b.2.2.2 h440b.2.2.2 rfl⟩

private theorem movedForward_split (w : Nat → Wire) (i a b : Nat) :
    StairReplay.movedForward w i (a + b) =
      StairReplay.movedForward w i a ++ StairReplay.movedForward w (i + a) b := by
  induction a generalizing i with
  | zero => simp [StairReplay.movedForward]
  | succ a ih =>
    rw [Nat.succ_add, StairReplay.movedForward, StairReplay.movedForward, ih (i + 1),
      show i + 1 + a = i + (a + 1) by omega]
    simp only [List.append_assoc]

private theorem movedReverse_split (w : Nat → Wire) (i a b : Nat) :
    StairReplay.movedReverse w i (a + b) =
      StairReplay.movedReverse w (i + a) b ++ StairReplay.movedReverse w i a := by
  induction a generalizing i with
  | zero => simp [StairReplay.movedReverse]
  | succ a ih =>
    rw [Nat.succ_add, StairReplay.movedReverse, StairReplay.movedReverse, ih (i + 1),
      show i + 1 + a = i + (a + 1) by omega]
    simp only [List.append_assoc]

private theorem seg87_pool_nodup :
    (skywalkPoolWires (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf 426))).Nodup ∧
    (skywalkPoolWires (StairPhysicalLayout.segmentMap 87)).Nodup := by
  constructor <;> (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

theorem cutRow0_B1_delta :
    toffoliCount cutRow0_B1 + 117 = toffoliCount (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4) ∧
    measurementCount cutRow0_B1 = measurementCount (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4) + 194 := by
  let w := StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf 426)
  have hnd := seg87_pool_nodup
  have hm4 := StairCountLedger.movedForward_counts w hnd.1 4 426 (by decide) (by decide)
  have hm9 := StairCountLedger.movedForward_counts w hnd.1 9 431 (by decide) (by decide)
  have ht425 := StairCountLedger.forwardTick_counts_eq (StairPhysicalLayout.segmentMap 87) base hnd.2 base_pool_nodup 425 (by decide) (by decide)
  have ht430 := StairCountLedger.forwardTick_counts_eq w base hnd.1 base_pool_nodup 430 (by decide) (by decide)
  have hp425 : toffoliCount (Rolling1588.Integer.packFirst base true 425) = 9 ∧
      measurementCount (Rolling1588.Integer.packFirst base true 425) = 4 ∧
      toffoliCount (Rolling1588.Integer.packFirst base true 430) = 9 ∧
      measurementCount (Rolling1588.Integer.packFirst base true 430) = 4 := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  have hp440 := StairCountLedger.packFirst_counts_eq w base true 440 (by decide)
  have hpk := StockWindowCosts420.pack440_counts
  have hs15 := StockWindowCosts420.stock425_15 true
  have hs15_split : Rolling1588TickGap.forward true 425 15 =
      renameProgram (OB5.sig 425) (TickRanges.tick base 425 ++ Rolling1588.Integer.packFirst base true 425) ++
      Rolling1588TickGap.forward true 426 4 ++
      renameProgram (OB5.sig 430) (TickRanges.tick base 430 ++ Rolling1588.Integer.packFirst base true 430) ++
      Rolling1588TickGap.forward true 431 9 := by
    have a := StairRestSupport.forward_append true 1 425 14
    have b := StairRestSupport.forward_append true 4 426 10
    have c := StairRestSupport.forward_append true 1 430 9
    rw [show 1 + 14 = 15 from rfl, show 425 + 1 = 426 from rfl] at a
    rw [show 4 + 10 = 14 from rfl, show 426 + 4 = 430 from rfl] at b
    rw [show 1 + 9 = 10 from rfl, show 430 + 1 = 431 from rfl] at c
    have h1_425 : Rolling1588TickGap.forward true 425 1 =
        renameProgram (OB5.sig 425) (TickRanges.tick base 425 ++ Rolling1588.Integer.packFirst base true 425) := by
      unfold Rolling1588TickGap.forward Rolling1588TickGap.forward; simp only [Rolling1588.packAtTick, List.append_nil]
    have h1_430 : Rolling1588TickGap.forward true 430 1 =
        renameProgram (OB5.sig 430) (TickRanges.tick base 430 ++ Rolling1588.Integer.packFirst base true 430) := by
      unfold Rolling1588TickGap.forward Rolling1588TickGap.forward; simp only [Rolling1588.packAtTick, List.append_nil]
    rw [a, b, c, h1_425, h1_430]
    simp only [List.append_assoc]
  have hm19 : StairReplay.movedForward w 431 19 =
      StairReplay.movedForward w 431 9 ++
      (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440) ++
      StairReplay.movedForward w 441 9 := by
    have s1 := movedForward_split w 431 9 10
    have s2 : StairReplay.movedForward w 440 10 =
        (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440) ++ StairReplay.movedForward w 441 9 := rfl
    rw [show 9 + 10 = 19 from rfl, show 431 + 9 = 440 from rfl] at s1
    rw [s1, s2]; simp only [List.append_assoc]
  have hgrp : StairLoan.rebindMany (StairSchedule.exclusiveRoles.drop 14) (OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5)
        (renameProgram (OB5.sig 511) (OddFullPass.P1LifeLoan.groups true 14 86 4)) =
      OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 86 2 ++
      OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 88 2 := by
    have hp1 : OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group true 14 86 2 := rfl
    have hp2 : OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group true 14 88 2 := rfl
    simp only [OddFullPass.P1LifeLoan.hostedGroup, OddFullPass.P1LifeLoan.placedGroups,
      OddFullPass.P1LifeLoan.groups, PacketSequence.program, ← hp1, ← hp2,
      ite_true, show 86 + 1 + 1 = 88 from rfl,
      PackCutShape.rebindMany_append, Six505.rename_append, List.append_nil, List.nil_append, List.append_assoc]
  have hcore := coreCut_counts
  have hcoreD := coreCutD_counts
  have harch := ArchiveSeg87.counts
  have hot := FieldBank86_1542.oten1542_counts 86 (Or.inl rfl) true
  have hd15 : toffoliCount (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 true 15 86 2) =
        toffoliCount (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 86 2) + 50 ∧
      measurementCount (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 true 15 86 2) =
        measurementCount (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 86 2) + 60 :=
    hostedGroup_d15_vs_d14_counts true 86
  have htf425 : checkpointPrimitives.tickForward 425 = TickRanges.tick (StairPhysicalLayout.segmentMap 87) 425 := rfl
  dsimp only [w] at hm4 hm9 ht430 hp440 hm19
  simp only [cutRow0_B1, PackCutOdd.cutRowOdd, htf425,
    show 5 * 85 = 425 from rfl, show 425 + 1 = 426 from rfl, show 425 + 5 = 430 from rfl, show 430 - 426 = 4 from rfl,
    show 430 + 1 = 431 from rfl, show 450 - 430 - 1 = 19 from rfl, show 4 + 1 = 5 from rfl,
    ite_true, Bool.false_eq_true, ite_false,
    hm19, PackCutShape.rebindMany_append, hgrp,
    toffoliCount_append, measurementCount_append,
    (renameProgram_counts _ _).1, (renameProgram_counts _ _).2] at *
  simp only [hs15_split, toffoliCount_append, measurementCount_append,
    (renameProgram_counts _ _).1, (renameProgram_counts _ _).2] at hs15
  exact ⟨by omega, by omega⟩

theorem cutRow0Pk_B1_delta :
    toffoliCount cutRow0Pk_B1 + 116 = toffoliCount (PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4) ∧
    measurementCount cutRow0Pk_B1 = measurementCount (PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4) + 190 := by
  let w := PackCutExitRows.segW 425
  have hw_eq : w = StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf 426) := rfl
  have hnd := seg87_pool_nodup
  have hndw : (skywalkPoolWires w).Nodup := hw_eq ▸ hnd.1
  have hm4 := StairCountLedger.movedReverse_counts w hndw 4 426 (by decide) (by decide)
  have hm9 := StairCountLedger.movedReverse_counts w hndw 9 431 (by decide) (by decide)
  have ht425 := StairCountLedger.reverseTick_counts_eq (StairPhysicalLayout.segmentMap 87) base hnd.2 base_pool_nodup 425 (by decide) (by decide)
  have ht430 := StairCountLedger.reverseTick_counts_eq w base hndw base_pool_nodup 430 (by decide) (by decide)
  have hu425 : toffoliCount (Rolling1588.unpackAtTick true 425) = 11 ∧
      measurementCount (Rolling1588.unpackAtTick true 425) = 2 ∧
      toffoliCount (Rolling1588.unpackAtTick true 430) = 11 ∧
      measurementCount (Rolling1588.unpackAtTick true 430) = 2 := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  have hu440 := StairCountLedger.unpackFirst_counts_eq w true 440 (by decide)
  have hpk := StockWindowCosts420.pack440_counts
  have hs15 := StockWindowCosts420.stock425_15 true
  have hs15_split : Rolling1588.reverse true 425 15 =
      Rolling1588.reverse true 431 9 ++
      renameProgram (OB5.sig 430) (Rolling1588.unpackAtTick true 430 ++ W.ReverseCarry.compactReceiverTick base 430) ++
      Rolling1588.reverse true 426 4 ++
      renameProgram (OB5.sig 425) (Rolling1588.unpackAtTick true 425 ++ W.ReverseCarry.compactReceiverTick base 425) := by
    have a := StairRestSupport.reverse_append true 1 425 14
    have b := StairRestSupport.reverse_append true 4 426 10
    have c := StairRestSupport.reverse_append true 1 430 9
    rw [show 1 + 14 = 15 from rfl, show 425 + 1 = 426 from rfl] at a
    rw [show 4 + 10 = 14 from rfl, show 426 + 4 = 430 from rfl] at b
    rw [show 1 + 9 = 10 from rfl, show 430 + 1 = 431 from rfl] at c
    have h1_425 : Rolling1588.reverse true 425 1 =
        renameProgram (OB5.sig 425) (Rolling1588.unpackAtTick true 425 ++ W.ReverseCarry.compactReceiverTick base 425) := by
      unfold Rolling1588.reverse Rolling1588.reverse; simp only [List.nil_append]
    have h1_430 : Rolling1588.reverse true 430 1 =
        renameProgram (OB5.sig 430) (Rolling1588.unpackAtTick true 430 ++ W.ReverseCarry.compactReceiverTick base 430) := by
      unfold Rolling1588.reverse Rolling1588.reverse; simp only [List.nil_append]
    rw [a, b, c, h1_425, h1_430]
  have hm19 : StairReplay.movedReverse w 431 19 =
      StairReplay.movedReverse w 441 9 ++
      (Rolling1588.Integer.unpackFirst w true 440 ++ W.ReverseCarry.compactReceiverTick w 440) ++
      StairReplay.movedReverse w 431 9 := by
    have s1 := movedReverse_split w 431 9 10
    have s2 : StairReplay.movedReverse w 440 10 =
        StairReplay.movedReverse w 441 9 ++ (Rolling1588.Integer.unpackFirst w true 440 ++ W.ReverseCarry.compactReceiverTick w 440) := rfl
    rw [show 9 + 10 = 19 from rfl, show 431 + 9 = 440 from rfl] at s1
    rw [s1, s2]
  have hah : PackCutOddExit.AhOdd 14 85 4 =
      OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2 ++
      OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 2 ++
      PackCutOddExit.AhOdd 14 85 0 := by
    have hp1 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 88 2 := rfl
    have hp2 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 86 2 := rfl
    have hp3 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 1 := rfl
    simp only [PackCutOddExit.AhOdd, OddFullPass.P1LifeLoan.hostedGroup, OddFullPass.P1LifeLoan.placedGroups,
      OddFullPass.P1LifeLoan.groups, PacketSequence.program, show 4 + 1 = 5 from rfl, ← hp1, ← hp2, ← hp3,
      Bool.false_eq_true, ite_false, show 85 + 1 = 86 from rfl, show 86 + 1 + 1 = 88 from rfl,
      PackCutShape.rebindMany_append, Six505.rename_append, List.append_nil, List.nil_append, List.append_assoc]
  have hcore := coreCut_counts
  have hcoreD := coreCutD_counts
  have harch := ArchiveSeg87.counts
  have hot := FieldBank86_1542.oten1542_counts 86 (Or.inl rfl) false
  have hd15 : toffoliCount (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 86 2) =
        toffoliCount (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 2) + 50 ∧
      measurementCount (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 86 2) =
        measurementCount (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 2) + 60 :=
    hostedGroup_d15_vs_d14_counts false 86
  have htr425 : checkpointPrimitives.tickReverse 425 = W.ReverseCarry.compactReceiverTick (StairPhysicalLayout.segmentMap 87) 425 := rfl
  dsimp only [w] at hm4 hm9 ht430 hu440 hm19
  simp only [cutRow0Pk_B1, PackCutOddExit.cutRowOddPk, htr425,
    show 5 * 85 = 425 from rfl, show 425 + 1 = 426 from rfl, show 425 + 5 = 430 from rfl, show 430 - 426 = 4 from rfl,
    show 430 + 1 = 431 from rfl, show 450 - 430 - 1 = 19 from rfl, show 4 + 1 = 5 from rfl,
    ite_true, Bool.false_eq_true, ite_false,
    hm19, hah, toffoliCount_append, measurementCount_append,
    (renameProgram_counts _ _).1, (renameProgram_counts _ _).2] at *
  simp only [hs15_split, toffoliCount_append, measurementCount_append,
    (renameProgram_counts _ _).1, (renameProgram_counts _ _).2] at hs15
  exact ⟨by omega, by omega⟩

theorem totalsB1NC (C : Point) :
    toffoliCount (programB1NC C) ≤ 2005367 ∧ measurementCount (programB1NC C) ≤ 1445515 := by
  have h0 := WindowParityCaller.metricsNC C
  cases C with
  | zero => simp [programB1NC, toffoliCount, measurementCount]
  | @some cx cy hc =>
    have hw := walkFalseB1_delta
    have hr0 := cutRow0_B1_delta
    have hrp := cutRow0Pk_B1_delta
    have hdiv : toffoliCount divideB1NC + 625 = toffoliCount WindowParityCaller.divideNC ∧
        measurementCount divideB1NC + 23 = measurementCount WindowParityCaller.divideNC := by
      simp only [divideB1NC, WindowParityCaller.divideNC, entryFieldHostedCutNCB1, WindowParityCaller.entryFieldHostedCutNC,
        entryLowPrefixCutUB1, WindowCallerCosts.entryLowPrefixCutU, entryTailPrefixCutB1, WindowCallerCosts.entryTailPrefixCut,
        Stair44Outer.phasePlace, Stair44Outer.kernelPlace, StairSchedule.fieldRename, StairSchedule.parityRename,
        toffoliCount_append, measurementCount_append, (renameProgram_counts _ _).1, (renameProgram_counts _ _).2]
      exact ⟨by omega, by omega⟩
    have hmul : toffoliCount (multiplyB1NC cx.val) + 630 = toffoliCount (WindowParityCaller.multiplyNC cx.val) ∧
        measurementCount (multiplyB1NC cx.val) + 28 = measurementCount (WindowParityCaller.multiplyNC cx.val) := by
      simp only [multiplyB1NC, WindowParityCaller.multiplyNC, exitFieldHostedNCB1, WindowParityCaller.exitFieldHostedNC,
        exitLowSuffixUB1, WindowCallerCosts.exitLowSuffixU, exitHeadSuffixB1, WindowCallerCosts.exitHeadSuffix,
        Stair44Outer.phasePlace, Stair44Outer.kernelPlace, StairSchedule.fieldRename, StairSchedule.parityRename,
        Stair44PointMap.switchX, toffoliCount_append, measurementCount_append,
        (renameProgram_counts _ _).1, (renameProgram_counts _ _).2]
      exact ⟨by omega, by omega⟩
    simp only [programB1NC, WindowParityCaller.programNC, finiteB1NC, WindowParityCaller.finiteNC,
      borrowGenericB1NC, WindowParityCaller.borrowGenericNC, genericB1NC, WindowParityCaller.genericNC,
      toffoliCount_append, measurementCount_append, (renameProgram_counts _ _).1, (renameProgram_counts _ _).2] at h0 ⊢
    exact ⟨by omega, by omega⟩

theorem toffoliB1NC_normalized (C : Point) :
    toffoliCount (normalizeProgram (programB1NC C)) ≤ 2005366 := by
  have m := (totalsB1NC C).1
  cases C with
  | zero => exact Nat.zero_le _ |>.trans' (by simp [programB1NC, normalizeProgram, toffoliCount])
  | @some cx cy hc =>
    have e := normalize_toffoli_exact (programB1NC (.some hc))
    have hg : 1 ≤ repeatedControls (genericB1NC cx cy) := by
      have s := WindowParityCaller.squareNC_rc (ReflectionE1.correction cx)
      rw [genericB1NC, SquareOdd.rc_append, SquareOdd.rc_append, SquareOdd.rc_append,
        SquareOdd.rc_append, SquareOdd.rc_append]
      omega
    have hb : 1 ≤ repeatedControls (borrowGenericB1NC cx cy) :=
      hg.trans ((SquareOdd.rc_rename _ _).trans (SquareOdd.rc_rename _ _))
    have hf : 1 ≤ repeatedControls (finiteB1NC (.some hc) cx cy) := by
      rw [finiteB1NC, SquareOdd.rc_append, SquareOdd.rc_append]; omega
    have hp : 1 ≤ repeatedControls (programB1NC (.some hc)) := hf.trans (SquareOdd.rc_rename _ _)
    omega

private theorem sublist_slots_le {P Q : Program} (h : P.Sublist Q) : gateSlots P ≤ gateSlots Q := by
  induction h with
  | slnil => exact le_refl _
  | @cons l₁ l₂ a _ ih =>
    rw [show a :: l₂ = [a] ++ l₂ from rfl, Challenge.gateSlots_append]; omega
  | @cons₂ l₁ l₂ a _ ih =>
    rw [show a :: l₁ = [a] ++ l₁ from rfl, show a :: l₂ = [a] ++ l₂ from rfl,
        Challenge.gateSlots_append, Challenge.gateSlots_append]; omega

theorem slotsB1NC (C : Point) : gateSlots (programB1NC C) ≤ 68500000 := by
  have hbase := Stair44Resources.slotBound C
  cases C with
  | zero => change gateSlots [] ≤ _; simp [gateSlots]
  | @some cx cy hc =>
    have hsl : Stair44Resources.slots.measure = gateSlots := rfl
    have h440 := WindowSlots.mixed440_slots
    have hcore := coreCutD_slots_le
    have harch := ArchiveSeg87.counts
    have hotT := FieldBank86_1542.oten1542_counts 86 (Or.inl rfl) true
    have hotF := FieldBank86_1542.oten1542_counts 86 (Or.inl rfl) false
    have hwf := (WindowSlots.walkFalse440 Stair44Resources.slots 64 3000000 3000000 489 rfl
      (by rw [hsl]; exact Shadow20.MergeCut.slots_le440.trans h440.1)
      (by rw [hsl]; exact Shadow20.MergeCut.rslots_le440.trans h440.2)).1
    have hwb := (WindowSlots.walkFalse440 Stair44Resources.slots 65 3000000 3000000 490 rfl
      (by rw [hsl]; exact Shadow20.MergeCut.slots_le440.trans h440.1)
      (by rw [hsl]; exact Shadow20.MergeCut.rslots_le440.trans h440.2)).2
    have hwt := WindowSlots.walkTrue Stair44Resources.slots 2850000 2851197
      (by rw [hsl]; exact (Shadow20.MergeCut.slots_le true).trans (WindowSlots.mixed425_slots_F true))
      (by rw [hsl]; exact (Shadow20.MergeCut.rslots_le true).trans ((WindowSlots.mixed425_slots_R true).trans (by omega)))
    rw [hsl] at hwf hwb hwt
    have hfd := WindowCallerCosts.field_delta_slots true 86568 (by
      have h := WindowFieldCosts.group_slots true
      have hd := (WindowFieldCosts.SignCounts.group_delta true).2.2
      simp only [if_true] at h
      rw [show Stair44Resources.slots.measure = gateSlots from rfl] at h ⊢; omega)
    have hfm := WindowCallerCosts.field_delta_slots false 106688 (by
      have h := WindowFieldCosts.group_slots false
      have hd := (WindowFieldCosts.SignCounts.group_delta false).2.2
      simp only [Bool.false_eq_true, if_false] at h
      rw [show Stair44Resources.slots.measure = gateSlots from rfl] at h ⊢; omega)
    have hfc := WindowCallerCosts.field_cut Stair44Resources.slots
    have hncF := WindowParityCaller.fieldNC_cost Stair44Resources.slots
    have hncE := WindowParityCaller.exitNC_cost Stair44Resources.slots checkpointPrimitives
    have hefc : WindowParityCaller.entryFieldHostedCut = WindowCallerCosts.entryFieldHostedCut := by
      simp only [WindowParityCaller.entryFieldHostedCut, WindowCallerCosts.entryFieldHostedCut, WindowPhysical.setup_eqNC]
    have hefx : WindowParityCaller.exitFieldHosted checkpointPrimitives = WindowCallerCosts.exitFieldHosted checkpointPrimitives := by
      simp only [WindowParityCaller.exitFieldHosted, WindowCallerCosts.exitFieldHosted, WindowPhysical.setup_eqNC]
    rw [hefc] at hncF
    rw [hefx] at hncE
    have hfp := congrArg Stair44Resources.slots.measure WindowWalkCosts.firstPack_split
    have hfu := congrArg Stair44Resources.slots.measure WindowWalkCosts.firstUnpack_split
    rw [Stair44Resources.slots.append] at hfp hfu
    rw [show Stair44Resources.slots.measure = gateSlots from rfl] at hfd hfm hfc hncF hncE hfp hfu
    simp only [if_true] at hfd
    simp only [Bool.false_eq_true, if_false] at hfm
    have hwS : gateSlots WindowParityCaller.signWin = 126 := by decide +kernel
    have huS : gateSlots FourScratchWindow.unprefix = 402 := by decide +kernel
    have hclS : gateSlots FourScratchWindow.clearProgram = 365 := by decide +kernel
    have hsq := (WindowParityCaller.squareNC_counts (ReflectionE1.correction cx)).2.2
    have hrow0 : gateSlots cutRow0_B1 ≤
        gateSlots (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4) + 102000 := by
      let w := StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf 426)
      have hm19 : StairReplay.movedForward w 431 19 =
          StairReplay.movedForward w 431 9 ++
          (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440) ++
          StairReplay.movedForward w 441 9 := by
        have s1 := movedForward_split w 431 9 10
        have s2 : StairReplay.movedForward w 440 10 =
            (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440) ++ StairReplay.movedForward w 441 9 := rfl
        rw [show 9 + 10 = 19 from rfl, show 431 + 9 = 440 from rfl] at s1
        rw [s1, s2]; simp only [List.append_assoc]
      have hgrp14 : StairLoan.rebindMany (StairSchedule.exclusiveRoles.drop 14) (OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5)
            (renameProgram (OB5.sig 511) (OddFullPass.P1LifeLoan.groups true 14 86 4)) =
          OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 86 2 ++
          OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 88 2 := by
        have hp1 : OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group true 14 86 2 := rfl
        have hp2 : OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group true 14 88 2 := rfl
        simp only [OddFullPass.P1LifeLoan.hostedGroup, OddFullPass.P1LifeLoan.placedGroups,
          OddFullPass.P1LifeLoan.groups, PacketSequence.program, ← hp1, ← hp2,
          ite_true, show 86 + 1 + 1 = 88 from rfl,
          PackCutShape.rebindMany_append, Six505.rename_append, List.append_nil, List.nil_append, List.append_assoc]
      have hd15T := hostedGroup_d15_vs_d14_slots true 86
      dsimp only [D15Bridge.hostPlan1542_d15] at hd15T
      simp only [ite_true] at hotT
      dsimp only [w] at hm19
      simp only [cutRow0_B1, PackCutOdd.cutRowOdd, show 5 * 85 = 425 from rfl, show 425 + 1 = 426 from rfl,
        show 425 + 5 = 430 from rfl, show 430 - 426 = 4 from rfl, show 430 + 1 = 431 from rfl,
        show 450 - 430 - 1 = 19 from rfl, show 4 + 1 = 5 from rfl, show 85 + 1 = 86 from rfl,
        hm19, PackCutShape.rebindMany_append, hgrp14, Challenge.gateSlots_append, Baselines.rename_gateSlots]
      omega
    have hrow0Pk : gateSlots cutRow0Pk_B1 ≤
        gateSlots (PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4) + 103000 := by
      let w := PackCutExitRows.segW 425
      have hm19 : StairReplay.movedReverse w 431 19 =
          StairReplay.movedReverse w 441 9 ++
          (Rolling1588.Integer.unpackFirst w true 440 ++ W.ReverseCarry.compactReceiverTick w 440) ++
          StairReplay.movedReverse w 431 9 := by
        have s1 := movedReverse_split w 431 9 10
        have s2 : StairReplay.movedReverse w 440 10 =
            StairReplay.movedReverse w 441 9 ++ (Rolling1588.Integer.unpackFirst w true 440 ++ W.ReverseCarry.compactReceiverTick w 440) := rfl
        rw [show 9 + 10 = 19 from rfl, show 431 + 9 = 440 from rfl] at s1
        rw [s1, s2]
      have hahR : PackCutOddExit.AhOdd 14 85 4 =
          OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2 ++
          OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 2 ++
          PackCutOddExit.AhOdd 14 85 0 := by
        have hp1 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 88 2 := rfl
        have hp2 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 86 2 := rfl
        have hp3 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 1 := rfl
        simp only [PackCutOddExit.AhOdd, OddFullPass.P1LifeLoan.hostedGroup, OddFullPass.P1LifeLoan.placedGroups,
          OddFullPass.P1LifeLoan.groups, PacketSequence.program, show 4 + 1 = 5 from rfl, ← hp1, ← hp2, ← hp3,
          Bool.false_eq_true, ite_false, show 85 + 1 = 86 from rfl, show 86 + 1 + 1 = 88 from rfl,
          PackCutShape.rebindMany_append, Six505.rename_append, List.append_nil, List.nil_append, List.append_assoc]
      have hd15F := hostedGroup_d15_vs_d14_slots false 86
      dsimp only [D15Bridge.hostPlan1542_d15] at hd15F
      simp only [Bool.false_eq_true, ite_false] at hotF
      dsimp only [w] at hm19
      simp only [cutRow0Pk_B1, PackCutOddExit.cutRowOddPk, show 5 * 85 = 425 from rfl, show 425 + 1 = 426 from rfl,
        show 425 + 5 = 430 from rfl, show 430 - 426 = 4 from rfl, show 430 + 1 = 431 from rfl,
        show 450 - 430 - 1 = 19 from rfl, show 4 + 1 = 5 from rfl,
        hm19, hahR, Challenge.gateSlots_append, Baselines.rename_gateSlots]
      omega
    have hdiv_field : gateSlots entryFieldHostedCutNCB1 ≤
        gateSlots (StairHostsSchedule.entryFieldHosted checkpointPrimitives hostPlan) + 86615 + 12660 + 102000 := by
      have hdiff : gateSlots entryFieldHostedCutNCB1 + gateSlots (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4) =
          gateSlots WindowParityCaller.entryFieldHostedCutNC + gateSlots cutRow0_B1 := by
        simp only [entryFieldHostedCutNCB1, entryLowPrefixCutUB1, entryTailPrefixCutB1,
          WindowParityCaller.entryFieldHostedCutNC, WindowCallerCosts.entryLowPrefixCutU, WindowCallerCosts.entryTailPrefixCut,
          StairSchedule.fieldRename, StairSchedule.parityRename,
          Baselines.rename_gateSlots, Challenge.gateSlots_append]
        omega
      omega
    have hmul_field : gateSlots exitFieldHostedNCB1 ≤
        gateSlots (StairHostsSchedule.exitFieldHosted checkpointPrimitives hostPlan) + 106735 + 12920 + 103000 := by
      have hdiff : gateSlots exitFieldHostedNCB1 + gateSlots (PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4) =
          gateSlots (WindowParityCaller.exitFieldHostedNC checkpointPrimitives) + gateSlots cutRow0Pk_B1 := by
        simp only [exitFieldHostedNCB1, exitLowSuffixUB1, exitHeadSuffixB1,
          WindowParityCaller.exitFieldHostedNC, WindowCallerCosts.exitLowSuffixU, WindowCallerCosts.exitHeadSuffix,
          StairSchedule.fieldRename, StairSchedule.parityRename,
          Baselines.rename_gateSlots, Challenge.gateSlots_append]
        omega
      omega
    have hdivS : gateSlots divideB1NC ≤ gateSlots Stair44Outer.divide + 2850000 + 3000000 + 86615 + 12660 + 102000 := by
      simp only [divideB1NC, backwardFalseB1, Stair44Outer.divide, Stair44Outer.phasePlace, Stair44Outer.kernelPlace,
        Challenge.gateSlots_append, Baselines.rename_gateSlots]
      omega
    have hmulS : gateSlots (multiplyB1NC cx.val) ≤ gateSlots (Stair44Outer.multiply cx.val) + 3000000 + 2851197 + 106735 + 12920 + 103000 := by
      simp only [multiplyB1NC, forwardFalseB1, Stair44Outer.multiply, Stair44Outer.phasePlace, Stair44Outer.kernelPlace,
        Stair44PointMap.switchX, Challenge.gateSlots_append, Baselines.rename_gateSlots]
      omega
    have hy := OddOuterBridge.outerY_slots_delta cy
    simp only [programB1NC, Stair44Outer.program, finiteB1NC, Stair44Outer.finite,
      borrowGenericB1NC, Stair44Outer.borrowGeneric, genericB1NC, Stair44Outer.generic,
      Stair44PointMap.encodeY, Challenge.gateSlots_append, Baselines.rename_gateSlots] at hbase hy ⊢
    omega

/-! ### Physicality (`GatePhysical (programB1NC C)`) & Qubit Bound (`qubits (programB1NC C) <= 1,542`) -/

private theorem tp_pieceOK_of_goodB {P : Program}
    (h : ∀ q ∈ wires P, StairPhysicalLayout.goodB (StairPlaceFast.outerPlaceB q) = true) :
    StairSiteAvoidance.PieceOK WindowSites.reserved StairSiteAvoidance.TP P := by
  have hall : ∀ q ∈ wires P,
      StairSiteAvoidance.TP q ∈ StairHoleSupport.recordArena ∧
      StairSiteAvoidance.TP q ∉ StairHoleSupport.oldHoles ∧
      StairSiteAvoidance.TP q ∉ StairPhysicalInventory.physicalHoles := by
    intro q hq
    have hg := StairPhysicalLayout.good_of_goodB _ (h q hq)
    rw [show StairSiteAvoidance.TP q = StairPlaceFast.outerPlaceB q from StairPlaceFast.outerPlace_eqB q]
    rw [StairPhysicalLayout.recordArena_eq, StairPhysicalLayout.oldHoles_eq, StairPhysicalLayout.physicalHoles_eq_nat]
    exact hg
  exact WindowSites.weaken ⟨fun q hq => ⟨(hall q hq).1, (hall q hq).2.1⟩, fun q hq => (hall q hq).2.2⟩

private structure POK (p : Program) : Prop where
  ok : StairSiteAvoidance.PieceOK WindowSites.reserved StairSiteAvoidance.TP p

private theorem entryFieldNC_pieces :
    StairPhysicalV3.Sound WindowParityCaller.entryFieldHostedCutNC ∧
    StairSiteAvoidance.PieceOK WindowSites.reserved StairSiteAvoidance.KP WindowParityCaller.entryFieldHostedCutNC := by
  let P := StairPhysicalV3.primitiveSlots_v3 StairPhysicalV3.primitiveChecks
  exact ⟨WindowPhysical.fieldNC_sound (PackCutSub.sound_sub WindowPhysical.fieldNC0_sub
    (WindowPhysical.sound_entryFieldHosted StairOpenWiring.half760 P
      StairPhysicalV3.boundarySlots_current StairPhysicalV3.hostSlots_v3)), entryFieldCutNC⟩

private theorem exitFieldNC_pieces :
    StairPhysicalV3.Sound (WindowParityCaller.exitFieldHostedNC checkpointPrimitives) ∧
    StairSiteAvoidance.PieceOK WindowSites.reserved StairSiteAvoidance.KP (WindowParityCaller.exitFieldHostedNC checkpointPrimitives) := by
  let P := StairPhysicalV3.primitiveSlots_v3 StairPhysicalV3.primitiveChecks
  exact ⟨WindowPhysical.exitNC_sound _ (PackCutSub.sound_sub (WindowPhysical.exitNC0_sub _)
    (WindowPhysical.sound_exitFieldHosted StairOpenWiring.half760 P
      StairPhysicalV3.boundarySlots_current StairPhysicalV3.hostSlots_v3)), exitFieldNC⟩

attribute [local irreducible]
  OddFullPass.P1LifeLoan.hostedGroup StairHostsSchedule.hostedGroup
  StairSchedule.forwardSegment StairSchedule.reverseSegment PackCutOdd.cutRowOdd PackCutOddExit.cutRowOddPk
  StairReplay.movedForward StairReplay.movedReverse TickRanges.tick W.ReverseCarry.compactReceiverTick
  Rolling1588.Integer.packFirst Rolling1588.Integer.unpackFirst
  FieldBank86_1542.fieldHook PackCutTrip.E138 PackCutExit.D26 PackCutExitRows.headX
  StairLoan.rebindMany PackCutOddExit.AhOdd PackCutOdd.oddBasePacketTail

private theorem sound_row0_orig :
    StairPhysicalV3.Sound (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4) ∧
    POK (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4) := by
  have hsub : ∀ x ∈ WindowSites.reserved, x ∈ StairPhysicalInventory.physicalHoles := fun _ h => h
  have hP := StairPhysicalV3.primitiveSlots_v3 StairPhysicalV3.primitiveChecks
  have hs1 := StairPhysicalV3.sound_forwardSegment hP 87 62 425 450 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
  have hs2 : StairPhysicalV3.Sound (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 85 5) :=
    WindowPhysical.oddSound1542_pub true 14 85 5 (by decide) (by decide)
  have hsublist := PackCutOdd.row_subOdd 87 62 425 450 14 85 4 (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp1_1542
  have hk1 := StairSiteAvoidance.forwardSegment_ok hsub 87 62 (by decide) (by decide) (by decide) StairSiteAvoidance.packEnd_rows.1
  have hk2 := hostedGroup1542_ok true 14 85 5 (by decide)
  exact ⟨PackCutSub.sound_sub hsublist (StairPhysicalV3.sound_append hs1 hs2),
    ⟨pieceOK_sub (PackCutSub.wires_sub hsublist) (hk1.append hk2)⟩⟩

private theorem sound_row0Pk_orig :
    StairPhysicalV3.Sound (PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4) ∧
    POK (PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4) := by
  have hsub : ∀ x ∈ WindowSites.reserved, x ∈ StairPhysicalInventory.physicalHoles := fun _ h => h
  have hP := StairPhysicalV3.primitiveSlots_v3 StairPhysicalV3.primitiveChecks
  have hs1 := WindowPhysical.oddSound1542_pub false 14 85 5 (by decide) (by decide)
  have hs2 := StairPhysicalV3.sound_reverseSegment hP 87 62 425 450 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
  have hk1 := hostedGroup1542_ok false 14 85 5 (by decide)
  have hk2 := StairSiteAvoidance.reverseSegment_ok hsub 87 62 (by decide) (by decide) (by decide) (by decide) StairSiteAvoidance.unpackEnd_rows.1
  exact ⟨PackCutOddExit.cutRow0_sound hs1 hs2,
    ⟨pieceOK_sub (fun q hq => by rw [wires_append]; exact PackCutOddExit.cutRow0_wires hq) (hk1.append hk2)⟩⟩

theorem cutRow0_B1_sound_and_sites :
    StairPhysicalV3.Sound cutRow0_B1 ∧
    StairSiteAvoidance.PieceOK WindowSites.reserved StairSiteAvoidance.TP cutRow0_B1 ∧
    StairPhysicalV3.Sound cutRow0Pk_B1 ∧
    StairSiteAvoidance.PieceOK WindowSites.reserved StairSiteAvoidance.TP cutRow0Pk_B1 := by
  let w := StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf 426)
  have ⟨hrow0S, hrow0K⟩ := sound_row0_orig
  have ⟨hrow0PkS, hrow0PkK⟩ := sound_row0Pk_orig
  have sApp : ∀ {A B : Program}, StairPhysicalV3.Sound (A ++ B) ↔ StairPhysicalV3.Sound A ∧ StairPhysicalV3.Sound B :=
    fun {_ _} => WindowPhysical.app
  have kApp : ∀ {A B : Program}, POK (A ++ B) ↔ POK A ∧ POK B :=
    fun {_ _} => ⟨fun h => ⟨⟨(WindowSites.app.mp h.ok).1⟩, ⟨(WindowSites.app.mp h.ok).2⟩⟩,
                  fun ⟨a, b⟩ => ⟨WindowSites.app.mpr ⟨a.ok, b.ok⟩⟩⟩
  have kCoreF : POK (renameProgram phiSeg87 core425FD) := ⟨by
    apply tp_pieceOK_of_goodB; intro q hq
    rw [renameProgram_support] at hq; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    exact phiSeg87_good x (List.mem_toFinset.mp (coreCutD_scope.1 hx))⟩
  have kCoreR : POK (renameProgram phiSeg87 core425RD) := ⟨by
    apply tp_pieceOK_of_goodB; intro q hq
    rw [renameProgram_support] at hq; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    exact phiSeg87_good x (List.mem_toFinset.mp (coreCutD_scope.2 hx))⟩
  have kArchL : POK ArchiveSeg87.loadP :=
    ⟨tp_pieceOK_of_goodB (fun q hq => ArchiveSeg87.raw_good q (List.mem_toFinset.mp (ArchiveSeg87.load_cover hq)))⟩
  have kArchR : POK ArchiveSeg87.restoreP :=
    ⟨tp_pieceOK_of_goodB (fun q hq => ArchiveSeg87.code_good q (List.mem_toFinset.mp (ArchiveSeg87.restore_cover hq)))⟩
  have kHook : ∀ op, POK (FieldBank86_1542.fieldHook 86 op) :=
    fun op => ⟨tp_pieceOK_of_goodB (fun q hq =>
      FieldBank86_1542.sites86_good q (List.mem_toFinset.mp (FieldBank86_1542.hook_wires 86 (Or.inl rfl) op hq)))⟩
  have sOtenT : StairPhysicalV3.Sound (FieldBank86_1542.oten1542 86 true) := by
    unfold FieldBank86_1542.oten1542; simp only [↓reduceIte, sApp]
    exact ⟨⟨⟨⟨FieldBank86_1542.hook_sound 86 (Or.inl rfl) _, WindowPhysical.oddSound_d15 true 86 1 (by decide)⟩,
      FieldBank86_1542.hook_sound 86 (Or.inl rfl) _⟩, WindowPhysical.oddSound_d15 true 87 1 (by decide)⟩,
      FieldBank86_1542.hook_sound 86 (Or.inl rfl) _⟩
  have kOtenT : POK (FieldBank86_1542.oten1542 86 true) := by
    unfold FieldBank86_1542.oten1542; simp only [↓reduceIte, kApp]
    exact ⟨⟨⟨⟨kHook _, ⟨WindowSites.hostedGroup_d15_ok true 86 1 (by decide) (by decide)⟩⟩,
      kHook _⟩, ⟨WindowSites.hostedGroup_d15_ok true 87 1 (by decide) (by decide)⟩⟩, kHook _⟩
  have sOtenF : StairPhysicalV3.Sound (FieldBank86_1542.oten1542 86 false) := by
    unfold FieldBank86_1542.oten1542; simp only [Bool.false_eq_true, ↓reduceIte, sApp]
    exact ⟨⟨⟨⟨FieldBank86_1542.hook_sound 86 (Or.inl rfl) _, WindowPhysical.oddSound_d15 false 87 1 (by decide)⟩,
      FieldBank86_1542.hook_sound 86 (Or.inl rfl) _⟩, WindowPhysical.oddSound_d15 false 86 1 (by decide)⟩,
      FieldBank86_1542.hook_sound 86 (Or.inl rfl) _⟩
  have kOtenF : POK (FieldBank86_1542.oten1542 86 false) := by
    unfold FieldBank86_1542.oten1542; simp only [Bool.false_eq_true, ↓reduceIte, kApp]
    exact ⟨⟨⟨⟨kHook _, ⟨WindowSites.hostedGroup_d15_ok false 87 1 (by decide) (by decide)⟩⟩,
      kHook _⟩, ⟨WindowSites.hostedGroup_d15_ok false 86 1 (by decide) (by decide)⟩⟩, kHook _⟩
  have hm19F : StairReplay.movedForward w 431 19 =
      StairReplay.movedForward w 431 9 ++
      (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440) ++
      StairReplay.movedForward w 441 9 := by
    have s1 := movedForward_split w 431 9 10
    have s2 : StairReplay.movedForward w 440 10 =
        (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440) ++ StairReplay.movedForward w 441 9 := by
      conv_lhs => unfold StairReplay.movedForward
    rw [show 9 + 10 = 19 from rfl, show 431 + 9 = 440 from rfl] at s1
    rw [s1, s2]; simp only [List.append_assoc]
  have hgrpF : StairLoan.rebindMany (StairSchedule.exclusiveRoles.drop 14) (OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5)
        (renameProgram (OB5.sig 511) (OddFullPass.P1LifeLoan.groups true 14 86 4)) =
      OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 86 2 ++
      OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 88 2 := by
    have hp1 : OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group true 14 86 2 := rfl
    have hp2 : OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group true 14 88 2 := rfl
    simp only [OddFullPass.P1LifeLoan.hostedGroup, OddFullPass.P1LifeLoan.placedGroups,
      OddFullPass.P1LifeLoan.groups, PacketSequence.program, ← hp1, ← hp2,
      ite_true, show 86 + 1 + 1 = 88 from rfl,
      PackCutShape.rebindMany_append, Six505.rename_append, List.append_nil, List.nil_append, List.append_assoc]
  have hm19R : StairReplay.movedReverse (PackCutExitRows.segW 425) 431 19 =
      StairReplay.movedReverse (PackCutExitRows.segW 425) 441 9 ++
      (Rolling1588.Integer.unpackFirst (PackCutExitRows.segW 425) true 440 ++ W.ReverseCarry.compactReceiverTick (PackCutExitRows.segW 425) 440) ++
      StairReplay.movedReverse (PackCutExitRows.segW 425) 431 9 := by
    have s1 := movedReverse_split (PackCutExitRows.segW 425) 431 9 10
    have s2 : StairReplay.movedReverse (PackCutExitRows.segW 425) 440 10 =
        StairReplay.movedReverse (PackCutExitRows.segW 425) 441 9 ++
          (Rolling1588.Integer.unpackFirst (PackCutExitRows.segW 425) true 440 ++ W.ReverseCarry.compactReceiverTick (PackCutExitRows.segW 425) 440) := by
      conv_lhs => unfold StairReplay.movedReverse
    rw [show 9 + 10 = 19 from rfl, show 431 + 9 = 440 from rfl] at s1
    rw [s1, s2]
  have hahR : PackCutOddExit.AhOdd 14 85 4 =
      OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2 ++
      OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 2 ++
      PackCutOddExit.AhOdd 14 85 0 := by
    have hp1 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 88 2 := rfl
    have hp2 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 86 2 := rfl
    have hp3 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 1 := rfl
    simp only [PackCutOddExit.AhOdd, OddFullPass.P1LifeLoan.hostedGroup, OddFullPass.P1LifeLoan.placedGroups,
      OddFullPass.P1LifeLoan.groups, PacketSequence.program, show 4 + 1 = 5 from rfl, ← hp1, ← hp2, ← hp3,
      Bool.false_eq_true, ite_false, show 85 + 1 = 86 from rfl, show 86 + 1 + 1 = 88 from rfl,
      PackCutShape.rebindMany_append, Six505.rename_append, List.append_nil, List.nil_append, List.append_assoc]
  dsimp only [w] at hm19F
  simp only [PackCutOdd.cutRowOdd, show 5 * 85 = 425 from rfl, show 425 + 1 = 426 from rfl,
    show 425 + 5 = 430 from rfl, show 430 - 426 = 4 from rfl, show 430 + 1 = 431 from rfl,
    show 450 - 430 - 1 = 19 from rfl, show 4 + 1 = 5 from rfl, show 85 + 1 = 86 from rfl,
    hm19F, PackCutShape.rebindMany_append, hgrpF, List.append_assoc, sApp, kApp] at hrow0S hrow0K
  simp only [PackCutOddExit.cutRowOddPk, show 5 * 85 = 425 from rfl, show 425 + 1 = 426 from rfl,
    show 425 + 5 = 430 from rfl, show 430 - 426 = 4 from rfl, show 430 + 1 = 431 from rfl,
    show 450 - 430 - 1 = 19 from rfl, show 4 + 1 = 5 from rfl,
    hm19R, hahR, List.append_assoc, sApp, kApp] at hrow0PkS hrow0PkK
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [cutRow0_B1, List.append_assoc, sApp]
    obtain ⟨hUnp, _, _, _, hE138, _, hTick440, _, hM441, hOri, hPk450, hPk62, hBT, _, hG88⟩ := hrow0S
    exact ⟨hUnp, segCoreD_sound.1, hTick440, ArchiveSeg87.sound.1, hM441, hOri, hPk450, hPk62, hE138, hBT, sOtenT, hG88⟩
  · suffices h : POK cutRow0_B1 from h.ok
    simp only [cutRow0_B1, List.append_assoc, kApp]
    obtain ⟨hUnp, _, _, _, hE138, _, hTick440, _, hM441, hOri, hPk450, hPk62, hBT, _, hG88⟩ := hrow0K
    exact ⟨hUnp, kCoreF, hTick440, kArchL, hM441, hOri, hPk450, hPk62, hE138, hBT, kOtenT, hG88⟩
  · simp only [cutRow0Pk_B1, List.append_assoc, sApp]
    obtain ⟨hG88, _, hAh0, hHeadX, hM441, _, hTick440, _, hD26, _, _, _, hPk87⟩ := hrow0PkS
    exact ⟨hG88, sOtenF, hAh0, hHeadX, hM441, ArchiveSeg87.sound.2, hTick440, hD26, segCoreD_sound.2, hPk87⟩
  · suffices h : POK cutRow0Pk_B1 from h.ok
    simp only [cutRow0Pk_B1, List.append_assoc, kApp]
    obtain ⟨hG88, _, hAh0, hHeadX, hM441, _, hTick440, _, hD26, _, _, _, hPk87⟩ := hrow0PkK
    exact ⟨hG88, kOtenF, hAh0, hHeadX, hM441, kArchR, hTick440, hD26, kCoreR, hPk87⟩

theorem entryFieldNCB1_sound_and_sites :
    StairPhysicalV3.Sound entryFieldHostedCutNCB1 ∧
    StairSiteAvoidance.PieceOK WindowSites.reserved StairSiteAvoidance.KP entryFieldHostedCutNCB1 := by
  have ⟨hS, hK⟩ := entryFieldNC_pieces
  have ⟨hr0S, hr0K, _, _⟩ := cutRow0_B1_sound_and_sites
  have hS_r0 : StairPhysicalV3.Sound (StairSchedule.fieldRename (renameProgram Prefix1590.borrow cutRow0_B1)) :=
    StairPhysicalV3.sound_fieldRename (StairPhysicalV3.sound_borrow hr0S)
  have hK_r0 : StairSiteAvoidance.PieceOK WindowSites.reserved StairSiteAvoidance.KP
      (StairSchedule.fieldRename (renameProgram Prefix1590.borrow cutRow0_B1)) :=
    StairSiteAvoidance.ok_field (StairSiteAvoidance.ok_borrow hr0K)
  simp only [WindowParityCaller.entryFieldHostedCutNC, WindowCallerCosts.entryLowPrefixCutU,
    WindowCallerCosts.entryTailPrefixCut, entryFieldHostedCutNCB1, entryLowPrefixCutUB1, entryTailPrefixCutB1,
    StairField13V3.fieldRename_append, Six505.rename_append, List.append_assoc, WindowPhysical.app, WindowSites.app] at hS hK ⊢
  obtain ⟨a1, a2, a3, _, a5⟩ := hS
  obtain ⟨b1, b2, b3, _, b5⟩ := hK
  exact ⟨⟨a1, a2, a3, hS_r0, a5⟩, ⟨b1, b2, b3, hK_r0, b5⟩⟩

theorem exitFieldNCB1_sound_and_sites :
    StairPhysicalV3.Sound exitFieldHostedNCB1 ∧
    StairSiteAvoidance.PieceOK WindowSites.reserved StairSiteAvoidance.KP exitFieldHostedNCB1 := by
  have ⟨hS, hK⟩ := exitFieldNC_pieces
  have ⟨_, _, hr0S, hr0K⟩ := cutRow0_B1_sound_and_sites
  have hS_r0 : StairPhysicalV3.Sound (StairSchedule.fieldRename (renameProgram Prefix1590.borrow cutRow0Pk_B1)) :=
    StairPhysicalV3.sound_fieldRename (StairPhysicalV3.sound_borrow hr0S)
  have hK_r0 : StairSiteAvoidance.PieceOK WindowSites.reserved StairSiteAvoidance.KP
      (StairSchedule.fieldRename (renameProgram Prefix1590.borrow cutRow0Pk_B1)) :=
    StairSiteAvoidance.ok_field (StairSiteAvoidance.ok_borrow hr0K)
  simp only [WindowParityCaller.exitFieldHostedNC, WindowCallerCosts.exitLowSuffixU,
    WindowCallerCosts.exitHeadSuffix, exitFieldHostedNCB1, exitLowSuffixUB1, exitHeadSuffixB1,
    StairField13V3.fieldRename_append, Six505.rename_append, WindowPhysical.app, WindowSites.app] at hS hK ⊢
  exact ⟨⟨hS.1, ⟨⟨⟨⟨hS.2.1.1.1.1, hS_r0⟩, hS.2.1.1.2⟩, hS.2.1.2⟩, hS.2.2⟩⟩,
    ⟨hK.1, ⟨⟨⟨⟨hK.2.1.1.1.1, hK_r0⟩, hK.2.1.1.2⟩, hK.2.1.2⟩, hK.2.2⟩⟩⟩

theorem physicalB1NC (C : Point) : GatePhysical (programB1NC C) := by
  have hdiv : GatePhysical divideB1NC := by
    have eq : InverseFive23.lastPhase15 false = Stair44Outer.reverseEnd ++
        Rolling1588.reverse false 1 505 ++ FrontierEntry1591NativeH.inverse base := by
      simp only [InverseFive23.lastPhase15, InverseFive23.stackReverse15, InverseFive23.reverseTail15,
        Stair44Outer.reverseEnd, List.append_assoc]
    have h := StairPhysicalV3.sound_lastPhase15
    rw [eq] at h
    have ⟨a, native⟩ := WindowPhysical.app.mp h
    have ⟨tail, walk⟩ := WindowPhysical.app.mp a
    let P := StairPhysicalV3.primitiveSlots_v3 StairPhysicalV3.primitiveChecks
    have hpt : StairPhysicalV3.Sound WindowWalkCosts.firstPackTail :=
      (WindowPhysical.app.mp (WindowWalkCosts.firstPack_split ▸ P.firstPack)).2
    simp only [divideB1NC, gatePhysical_append]
    exact ⟨⟨⟨⟨⟨WindowPhysical.phase (WindowPhysical.fwTrue StairPhysicalV3.sound_forward424 (Shadow20.MergeCut.physical true)),
      WindowPhysical.phase hpt⟩,
      StairPhysicalV3.rest_physical _ entryFieldNCB1_sound_and_sites.1⟩,
      WindowPhysical.phase tail⟩,
      WindowPhysical.phase (WindowPhysical.bwFalse440 65 505 rfl walk Shadow20.MergeCut.rphysical440)⟩,
      WindowPhysical.phase (StairPhysicalV3.sound_rename _ Stair44WalkMap.first.injective firstDom native)⟩
  have hmul (k : Nat) : GatePhysical (multiplyB1NC k) := by
    have eq : Rolling1588TickGap.tailPhase false = Rolling1588TickGap.forward false 1 504 ++ Stair44Outer.forwardEnd := by
      simp only [Rolling1588TickGap.tailPhase, Rolling1588TickGap.stackForward, Six505.stackForward6,
        Stair44Outer.forwardEnd, List.append_assoc]
    have h := StairPhysicalV3.sound_tailPhase
    rw [eq] at h
    have ⟨walk, tail⟩ := WindowPhysical.app.mp h
    let P := StairPhysicalV3.primitiveSlots_v3 StairPhysicalV3.primitiveChecks
    have huh : StairPhysicalV3.Sound WindowWalkCosts.firstUnpackHead :=
      (WindowPhysical.app.mp (WindowWalkCosts.firstUnpack_split ▸ P.firstUnpack)).1
    simp only [multiplyB1NC, gatePhysical_append]
    exact ⟨⟨⟨⟨⟨WindowPhysical.phase (WindowPhysical.fwFalse440 64 504 rfl walk Shadow20.MergeCut.physical440),
      WindowPhysical.phase tail⟩,
      StairPhysicalV3.rest_physical _ exitFieldNCB1_sound_and_sites.1⟩,
      WindowPhysical.phase huh⟩,
      WindowPhysical.phase (WindowPhysical.bwTrue StairPhysicalV3.sound_reverse424 (Shadow20.MergeCut.rphysical true))⟩,
      gatePhysical_rename _ Stair44PointMap.duringX.injective _ (WindowPhysical.phase (StairPhysicalV3.sound_x1N k))⟩
  cases C with
  | zero => simp [programB1NC, GatePhysical]
  | @some cx cy hc =>
    let C : Point := .some hc
    have m := AboveFieldPointDevelop.middle_physical C cx cy
    simp only [AboveFieldPointDevelop.middle, gatePhysical_append] at m
    have g := FlagTop2.genericN_physical cx cy
    simp only [FlagExit.genericN, FlagExit.secondStageN, gatePhysical_append] at g
    apply gatePhysical_rename _ (Wrapper5.U layout).injective
    simp only [finiteB1NC, gatePhysical_append]
    refine ⟨⟨gatePhysical_rename _ Stair44PointMap.outer.injective _ ?_, ?_⟩,
      gatePhysical_rename _ Stair44PointMap.outer.injective _ ?_⟩
    · simp only [gatePhysical_append]; exact ⟨⟨FlagTop.stageNew_physical hc, m.1.1.1.1⟩, m.1.1.1.2⟩
    · apply gatePhysical_rename _ (Equiv.swap _ _).injective
      apply gatePhysical_rename _ FlagTop.rho_injective
      simp only [genericB1NC, gatePhysical_append]
      exact ⟨⟨⟨⟨⟨gatePhysical_rename _ Stair44PointMap.duringY.injective _
          (EntryFuseOdd.entryYAllOdd_physical layout layout_widths layout_nodup (-cy)),
        gatePhysical_rename _ Stair44PointMap.duringX.injective _ g.1.1.2⟩, hdiv⟩,
        WindowParityCaller.squareNC_physical _⟩, hmul _⟩,
        gatePhysical_rename _ Stair44PointMap.duringY.injective _
          (EntryFuseOdd.exitYAllOdd_physical layout layout_widths layout_nodup cy)⟩
    · simp only [gatePhysical_append]; exact ⟨⟨m.1.2, m.2⟩, ControlPointEncodingDevelop.borrowOut_physical hc⟩

theorem qubitBoundB1NC (C : Point) : Challenge.qubits (programB1NC C) ≤ 1542 := by
  have hdiv : StairSiteAvoidance.PieceOK WindowSites.reserved StairSiteAvoidance.UG divideB1NC :=
    (((((WindowSites.phase (WindowSites.walkFTrue (PartialSites.forwardMixed_fits true))).append
      (WindowSites.weaken (StairSiteAvoidance.ok_kernel (StairSiteAvoidance.ok_phase WindowSites.firstPackTail_ok)))).append
      (StairSiteAvoidance.ok_kernel entryFieldNCB1_sound_and_sites.2)).append
      (WindowSites.weaken (StairSiteAvoidance.ok_kernel (StairSiteAvoidance.ok_phase Stair44PhaseSites.reverseTail)))).append
      (WindowSites.phase (WindowSites.walkRFalse440 65 (by decide) PartialSites.reverse440_fits))).append
      (WindowSites.weaken (StairSiteAvoidance.ok_kernel (StairSiteAvoidance.ok_phase Stair44PhaseSites.native)))
  have hmul (k : Nat) : StairSiteAvoidance.PieceOK WindowSites.reserved StairSiteAvoidance.UG (multiplyB1NC k) :=
    (((((WindowSites.phase (WindowSites.walkFFalse440 64 (by decide) PartialSites.forward440_fits)).append
      (WindowSites.weaken (StairSiteAvoidance.ok_kernel (StairSiteAvoidance.ok_phase Stair44PhaseSites.forwardTail)))).append
      (StairSiteAvoidance.ok_kernel exitFieldNCB1_sound_and_sites.2)).append
      (WindowSites.weaken (StairSiteAvoidance.ok_kernel (StairSiteAvoidance.ok_phase WindowSites.firstUnpackHead_ok)))).append
      (WindowSites.phase (WindowSites.walkRTrue (PartialSites.reverseMixed_fits true)))).append
      (WindowSites.weaken (Stair44PhaseSites.exitX k))
  apply WindowSites.width
  cases C with
  | zero => exact StairSiteAvoidance.pieceOK_nil _ _
  | @some cx cy hc =>
    apply StairSiteAvoidance.ok_wrapper
    exact ((WindowSites.weaken (Stair44OuterSites.initial hc)).append (StairSiteAvoidance.ok_generic
      ((((((WindowSites.weaken (Stair44OuterSites.entryY (-cy))).append
        (WindowSites.weaken (Stair44OuterSites.entryX (-cx)))).append hdiv).append
        (WindowSites.weaken (WindowParityCaller.squareNC_sites (ReflectionE1.correction cx)))).append
        (hmul cx.val)).append (WindowSites.weaken (Stair44OuterSites.exitY cy))))).append
      (WindowSites.weaken (Stair44OuterSites.finalPart hc))

end ECDSAAdd.Entrant.StairPacket.TailB1

end

-- ============================================================================
-- Section 4: `TailB1Bank86` — 16-wire Bank 86 Identity & `Paired86`
-- ============================================================================
section

namespace ECDSAAdd.Entrant.StairPacket.TailB1Bank86
open ECDSAAdd.Entrant.StairPacket.WindowFieldParity (host_outside)
open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Secp256k1
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.TailB1
open ECDSAAdd.Entrant.StairPacket.StockArchiveBanks
open ECDSAAdd.Entrant.StairPacket.WindowFieldMask
open ECDSAAdd.Entrant.StairPacket.WindowFieldParity
open ECDSAAdd.Entrant.StairPacket.WindowParityDirty
open ECDSAAdd.Entrant.StairPacket.ExteriorPorts
open ECDSAAdd.Entrant.CodecBitSliceVerify

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def bank86List : List Wire := ArchiveSeg87.codePortsList.take 16
def bank86 : Finset Wire := bank86List.toFinset

theorem bank86_len : bank86List.length = 16 := by decide +kernel
theorem bank86_nodup : bank86List.Nodup := by decide +kernel

theorem bank86_eq_boundary440 : ∀ i : Fin 16,
    ArchiveBoundary440.codePorts ⟨i.val, by omega⟩ = ArchiveSeg87.codePorts ⟨i.val, by omega⟩ := by
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

theorem bank86_eq_packetSites86 : ∀ i : Fin 16,
    FieldBank86_1542.fieldPort 86 i.val = ArchiveSeg87.codePorts ⟨i.val, by omega⟩ := by
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

theorem bank86_eq_parity_site : ∀ i : Fin 16,
    WindowFieldParity.site 86 i.val = ArchiveSeg87.codePorts ⟨i.val, by omega⟩ := by
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

theorem bank86_fixed : ∀ q ∈ bank86List,
    Rolling1588Lifetime.phaseHost q = q ∧
    ExteriorPorts.fieldEquiv q = q ∧
    Prefix1590.borrow q = q ∧
    Stair44WalkMap.rest q = q := by
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

theorem bank86_disj : ∀ q ∈ bank86List,
    q ∉ StockArchiveBanks.archives ∧
    q ∉ OddStockLockstep.fieldR ∧
    q ≠ FrontierEntry1591Field.host := by
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

theorem signWin_avoids_bank86 : avoids WindowParityCaller.signWin bank86 := by
  have hall : bank86List.all (fun q => decide (q ∉ (List.range 12).map FourScratchWindow.label) &&
      decide (q ≠ FrontierEntry1591Field.host)) = true := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  intro q hq hw
  have h1 := List.all_eq_true.mp hall q (List.mem_toFinset.mp hq)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  rcases WindowPhysical.signWin_wires q hw with hu | hh
  · rw [FourScratchWindow.supports.2.2] at hu
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
    exact h1.1 (List.mem_map.mpr ⟨r, List.mem_range.mpr (Finset.mem_range.mp hr), rfl⟩)
  · exact h1.2 hh

theorem bank86_mem_iff (q : Wire) :
    q ∈ bank86 ↔ ∃ i : Fin 16, ArchiveSeg87.codePorts ⟨i.val, by omega⟩ = q := by
  have h1 : ∀ i : Fin 16, ArchiveSeg87.codePorts ⟨i.val, by omega⟩ = bank86List[i.val]'(by rw [bank86_len]; exact i.isLt) := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  simp only [bank86, List.mem_toFinset, List.mem_iff_getElem, bank86_len]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, h1 ⟨i, hi⟩⟩
  · rintro ⟨i, rfl⟩; exact ⟨i.val, i.isLt, (h1 i).symm⟩

noncomputable def row86 (x : Nat) : Nat :=
  Shadow20.MixedChain425.row86 x p

structure Paired86 (d : Bool) (x : Nat) (a b : State) (rows : StockArchiveBanks.Bank → Nat) : Prop where
  paired22 : StockArchiveBanks.Paired d x (mask bank86 b a) b rows
  row86_lt : row86 x < 63145
  row86_chron : ArchiveStockRows.Chronology 425 x p (row86 x)
  actual86 : ∀ i : Fin 16,
    a.basis (ArchiveSeg87.codePorts ⟨i.val, by omega⟩) =
      (get (ArchivePortAction.code d) i.val).testBit (row86 x)
  stock86 : ∀ i : Fin 16,
    b.basis (ArchiveSeg87.codePorts ⟨i.val, by omega⟩) =
      (get (StairArchiveNativeCut.canonical d d) i.val).testBit (row86 x)

theorem Paired86.phase_eq {d x a b rows} (h : Paired86 d x a b rows) : a.phase = b.phase :=
  h.paired22.equality.1

theorem Paired86.agree_outside {d x a b rows} (h : Paired86 d x a b rows) (q : Wire)
    (h22 : q ∉ StockArchiveBanks.archives) (h86 : q ∉ bank86) : a.basis q = b.basis q := by
  have := h.paired22.equality.2 q h22
  simpa only [mask, if_neg h86] using this

theorem Paired86.through {d x a b rows} (h : Paired86 d x a b rows) (P : Program)
    (h22 : ExteriorPorts.Clear P) (h86 : avoids P bank86) (m : List Bool) :
    Paired86 d x (run P m a) (run P m b) rows := by
  have hmk : mask bank86 (run P m b) (run P m a) = run P m (mask bank86 b a) := by
    have h1 := mask_run P bank86 m b a h86
    have h2 : ∀ q ∈ bank86, (run P m b).basis q = b.basis q := fun q hq => run_preserves_outside P m b q (h86 q hq)
    rw [h1]
    apply State.extensionality
    · rfl
    · funext q; simp only [mask]; split_ifs with hq
      · exact h2 q hq
      · rfl
  refine ⟨?_, h.row86_lt, h.row86_chron, ?_, ?_⟩
  · rw [hmk]; exact h.paired22.through P h22 m
  · intro i
    have hm : ArchiveSeg87.codePorts ⟨i.val, by omega⟩ ∈ bank86 := (bank86_mem_iff _).mpr ⟨i, rfl⟩
    rw [run_preserves_outside P m a _ (h86 _ hm)]
    exact h.actual86 i
  · intro i
    have hm : ArchiveSeg87.codePorts ⟨i.val, by omega⟩ ∈ bank86 := (bank86_mem_iff _).mpr ⟨i, rfl⟩
    rw [run_preserves_outside P m b _ (h86 _ hm)]
    exact h.stock86 i

theorem bank86_parity_eq (d : Bool) (r : Nat) (hr : r < 63145) :
    (WindowFieldParity.parity (ArchivePortAction.code d)).testBit r =
    (WindowFieldParity.parity (StairArchiveNativeCut.canonical d d)).testBit r := by
  have h0 : WindowFieldParity.parity (ArchivePortAction.code false) =
      WindowFieldParity.parity (StairArchiveNativeCut.canonical false false) := by decide +kernel
  have h1 : WindowFieldParity.parity (ArchivePortAction.code true) =
      WindowFieldParity.parity (StairArchiveNativeCut.canonical true true) := by decide +kernel
  cases d
  · rw [h0]
  · rw [h1]

private theorem parity_xor_map (f g : Wire → Bool) : ∀ l : List Wire,
    (TraceParity5.parity (l.map f) ^^ TraceParity5.parity (l.map g)) =
      TraceParity5.parity (l.map (fun q => f q ^^ g q))
  | [] => rfl
  | q :: qs => by
    simp only [List.map_cons, TraceParity5.parity]
    rw [← parity_xor_map f g qs]
    cases f q <;> cases g q <;> cases TraceParity5.parity (qs.map f) <;> cases TraceParity5.parity (qs.map g) <;> rfl

private theorem parity_perm (f : Wire → Bool) {l1 l2 : List Wire} (hp : l1.Perm l2) :
    TraceParity5.parity (l1.map f) = TraceParity5.parity (l2.map f) := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, TraceParity5.parity, ih]
  | swap x y l =>
    simp only [List.map_cons, TraceParity5.parity]
    cases f x <;> cases f y <;> cases TraceParity5.parity (l.map f) <;> rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem paritySetup_through86 {d x a b rows} (h : Paired86 d x a b rows) (m n : List Bool) :
    Paired86 d x (run StairSchedule.paritySetup m a) (run StairSchedule.paritySetup n b) rows := by
  have ha : run StairSchedule.paritySetup m a = WindowParityDirty.flip FrontierEntry1591Field.host (stockParity a) a :=
    ParityHost5.setup_run FrontierEntry1591Field.controls FrontierEntry1591Field.host a m FrontierEntry1591Field.host_not_controls
  have hb : run StairSchedule.paritySetup n b = WindowParityDirty.flip FrontierEntry1591Field.host (stockParity b) b :=
    ParityHost5.setup_run FrontierEntry1591Field.controls FrontierEntry1591Field.host b n FrontierEntry1591Field.host_not_controls
  let mid := mask bank86 b a
  have hmid_par : stockParity mid = stockParity b := by
    have h22 := WindowFieldParity.setup_through h.paired22 m n
    rw [WindowPhysical.setup_eqNC] at h22
    have hmid_run : run StairSchedule.paritySetup m mid = WindowParityDirty.flip FrontierEntry1591Field.host (stockParity mid) mid :=
      ParityHost5.setup_run FrontierEntry1591Field.controls FrontierEntry1591Field.host mid m FrontierEntry1591Field.host_not_controls
    have hhost_eq := h22.equality.2 FrontierEntry1591Field.host host_outside
    rw [hmid_run, hb] at hhost_eq
    have hbase := h.paired22.equality.2 FrontierEntry1591Field.host host_outside
    simp only [WindowParityDirty.at_flip] at hhost_eq
    dsimp only [mid] at hhost_eq ⊢
    rw [hbase] at hhost_eq
    cases hm : stockParity (mask bank86 b a) <;> cases hbv : stockParity b <;> cases hb0 : b.basis FrontierEntry1591Field.host <;>
      simp_all
  have ha_mid : stockParity a = stockParity mid := by
    have hfilt : ∀ (l : List Wire), (∀ q ∈ l, q ∉ bank86 → a.basis q = mid.basis q) →
        TraceParity5.parity (l.map (fun q => a.basis q ^^ mid.basis q)) =
          TraceParity5.parity ((l.filter (fun q => bank86List.contains q)).map (fun q => a.basis q ^^ mid.basis q)) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons q qs ih =>
        intro hs
        simp only [List.map_cons, List.filter_cons, TraceParity5.parity]
        cases hc : bank86List.contains q
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hnot : q ∉ bank86 := by
            simp only [bank86, List.mem_toFinset]
            intro hm; have := List.contains_iff_mem.mpr hm; rw [hc] at this; cases this
          rw [hs q List.mem_cons_self hnot, Bool.xor_self, Bool.false_xor]
          exact ih (fun w hw => hs w (List.mem_cons_of_mem _ hw))
        · simp only [↓reduceIte, List.map_cons, TraceParity5.parity]
          rw [ih (fun w hw => hs w (List.mem_cons_of_mem _ hw))]
    have hfilt_perm : (FrontierEntry1591Field.controls.filter (fun q => bank86List.contains q)).Perm bank86List := by
      have hfilt_nd : (FrontierEntry1591Field.controls.filter (fun q => bank86List.contains q)).Nodup := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      have hfilt_sub : bank86List.all (fun q => (FrontierEntry1591Field.controls.filter (fun q => bank86List.contains q)).contains q) = true := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      apply (List.perm_ext_iff_of_nodup hfilt_nd bank86_nodup).mpr
      intro q
      constructor
      · intro hq; exact List.contains_iff_mem.mp (List.mem_filter.mp hq).2
      · intro hq; exact List.contains_iff_mem.mp (List.all_eq_true.mp hfilt_sub q hq)
    have hsame_ctrl : ∀ q ∈ FrontierEntry1591Field.controls, q ∉ bank86 → a.basis q = mid.basis q := by
      intro q _ hq; simp [mid, mask, hq]
    have hpar_eq : TraceParity5.parity (bank86List.map a.basis) = TraceParity5.parity (bank86List.map mid.basis) := by
      have hmid86 : ∀ i : Fin 16, mid.basis (ArchiveSeg87.codePorts ⟨i.val, by omega⟩) =
          (get (StairArchiveNativeCut.canonical d d) i.val).testBit (row86 x) := by
        intro i; have hm := (bank86_mem_iff _).mpr ⟨i, rfl⟩
        simp only [mid, mask, if_pos hm]; exact h.stock86 i
      have hbit : ∀ (f : BasisState) (cs : Cols),
          (∀ i : Fin 16, f (ArchiveSeg87.codePorts ⟨i.val, by omega⟩) = (get cs i.val).testBit (row86 x)) →
          TraceParity5.parity (bank86List.map f) = (WindowFieldParity.parity cs).testBit (row86 x) := by
        intro f cs hf
        have hlist : bank86List = (List.finRange 16).map (fun i : Fin 16 => ArchiveSeg87.codePorts ⟨i.val, by omega⟩) := by
          (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        have hpar_r : ∀ (ns : List Nat),
            (ns.foldr (fun x1 x2 => x1 ^^^ x2) 0).testBit (row86 x) =
              TraceParity5.parity (ns.map (fun n => n.testBit (row86 x))) := by
          intro ns; induction ns with
          | nil => simp [TraceParity5.parity]
          | cons n ns ih => simp only [List.foldr_cons, List.map_cons, TraceParity5.parity, Nat.testBit_xor, ih]
        rw [hlist, WindowFieldParity.parity, hpar_r, List.map_map, List.map_map]
        have hseq : ((List.finRange 16).map (fun i : Fin 16 => f (ArchiveSeg87.codePorts ⟨i.val, by omega⟩))) =
            ((List.range 16).map (fun i => (get cs i).testBit (row86 x))) := by
          have hfr : List.range 16 = (List.finRange 16).map Fin.val := by decide
          rw [hfr, List.map_map]
          apply List.map_congr_left
          intro i _; exact hf i
        exact congrArg TraceParity5.parity hseq
      rw [hbit a.basis (ArchivePortAction.code d) h.actual86,
          hbit mid.basis (StairArchiveNativeCut.canonical d d) hmid86]
      exact bank86_parity_eq d (row86 x) h.row86_lt
    have hx : (stockParity a ^^ stockParity mid) = false := by
      unfold stockParity
      rw [parity_xor_map, hfilt FrontierEntry1591Field.controls hsame_ctrl,
          parity_perm _ hfilt_perm, ← parity_xor_map, hpar_eq, Bool.xor_self]
    cases ha1 : stockParity a <;> cases hm1 : stockParity mid <;> simp_all
  have hsp : stockParity a = stockParity b := ha_mid.trans hmid_par
  rw [ha, hb, hsp]
  have hhost_ne86 : FrontierEntry1591Field.host ∉ bank86 := fun hm => (bank86_disj FrontierEntry1591Field.host (List.mem_toFinset.mp hm)).2.2 rfl
  have hmk : mask bank86 (WindowParityDirty.flip FrontierEntry1591Field.host (stockParity b) b) (WindowParityDirty.flip FrontierEntry1591Field.host (stockParity b) a) =
      WindowParityDirty.flip FrontierEntry1591Field.host (stockParity b) (mask bank86 b a) := by
    apply State.extensionality
    · rfl
    · funext q; simp only [mask, WindowParityDirty.flip, writeBit]
      by_cases hqh : q = FrontierEntry1591Field.host
      · subst hqh; simp only [hhost_ne86, ↓reduceIte, Function.update_self]
      · simp only [Function.update_of_ne hqh]
  refine ⟨?_, h.row86_lt, h.row86_chron, ?_, ?_⟩
  · rw [hmk]
    have h22 := WindowFieldParity.setup_through h.paired22 m n
    rw [WindowPhysical.setup_eqNC] at h22
    have hmid_run : run StairSchedule.paritySetup m mid = WindowParityDirty.flip FrontierEntry1591Field.host (stockParity mid) mid :=
      ParityHost5.setup_run FrontierEntry1591Field.controls FrontierEntry1591Field.host mid m FrontierEntry1591Field.host_not_controls
    rwa [hmid_run, hb, hmid_par] at h22
  · intro i
    have hne : ArchiveSeg87.codePorts ⟨i.val, by omega⟩ ≠ FrontierEntry1591Field.host :=
      (bank86_disj _ (List.mem_toFinset.mp ((bank86_mem_iff _).mpr ⟨i, rfl⟩))).2.2
    rw [at_other _ _ _ _ hne]; exact h.actual86 i
  · intro i
    have hne : ArchiveSeg87.codePorts ⟨i.val, by omega⟩ ≠ FrontierEntry1591Field.host :=
      (bank86_disj _ (List.mem_toFinset.mp ((bank86_mem_iff _).mpr ⟨i, rfl⟩))).2.2
    rw [at_other _ _ _ _ hne]; exact h.stock86 i

theorem setup_through86 {d x a b rows} (h : Paired86 d x a b rows) (m n : List Bool) :
    Paired86 d x (run WindowFieldParity.setup m a) (run StairSchedule.paritySetup n b) rows := by
  rw [WindowPhysical.setup_eqNC]
  exact paritySetup_through86 h m n

end ECDSAAdd.Entrant.StairPacket.TailB1Bank86

end

-- ============================================================================
-- Section 5: `TailB1Kernel` & `TailB1Release`
-- ============================================================================
section

namespace ECDSAAdd.Entrant.StairPacket.TailB1Kernel
open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Secp256k1
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.TailB1
open ECDSAAdd.Entrant.StairPacket.TailB1Bank86
open ECDSAAdd.Entrant.Stair44Outer
open ECDSAAdd.Entrant.StairConcreteAssembly
open ECDSAAdd.Entrant.Rolling1588Lifetime
open ECDSAAdd.Entrant.StairSemanticFinal
open ECDSAAdd.Entrant.Stair44Kernel

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

attribute [local irreducible] run measurementCount wires renameProgram
  OddFullPass.P1LifeLoan.hostedGroup StairHostsSchedule.hostedGroup
  StairSchedule.forwardSegment StairSchedule.reverseSegment PackCutOdd.cutRowOdd PackCutOddExit.cutRowOddPk
  WindowFieldCosts.group84Sign Stair44WalkRun.forward Stair44WalkRun.backward
  Shadow20.MergeCut.forward440M Shadow20.MergeCut.reverse440M
  ArchiveSeg87.loadP ArchiveSeg87.restoreP FieldBank86_1542.oten1542

def openWalkFalseB1 (tail : Nat) : Program := Stair44Kernel.firstR ++ forwardFalseB1 tail
def divBeforeB1NC : Program :=
  renameProgram phaseHost (WindowKernelPrograms.openWalk true 0 ++ WindowWalkCosts.firstPackTail) ++
    entryFieldHostedCutNCB1
def divAfterB1NC : Program :=
  reverseEnd ++ (backwardFalseB1 65 ++ renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base))
def divisionB1NC : Program := divBeforeB1NC ++ renameProgram phaseHost divAfterB1NC

def mulBeforeB1NC : Program :=
  (renameProgram phaseHost (openWalkFalseB1 64 ++ forwardEnd) ++ exitFieldHostedNCB1) ++
    renameProgram phaseHost WindowWalkCosts.firstUnpackHead
def mulAfterB1NC (k : Nat) : Program :=
  WindowWalkCosts.backward true 0 ++ renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k)
def multiplicationB1NC (k : Nat) : Program := mulBeforeB1NC ++ renameProgram phaseHost (mulAfterB1NC k)

theorem divB1NC_split : FrontierEntry1591Callers.entry divisionB1NC Baselines.layout =
    Stair44Splits.tick ++ divideB1NC := by
  change kernelPlace (divBeforeB1NC ++ renameProgram phaseHost divAfterB1NC) = _
  simp only [divBeforeB1NC, divAfterB1NC, WindowKernelPrograms.openWalk, divideB1NC, kernelPlace,
    Six505.rename_append, List.append_assoc]
  change phasePlace Stair44Kernel.firstR ++ _ = Stair44Splits.tick ++ _
  rw [Stair44Splits.tick_eq]
  rfl

theorem mulB1NC_split (k : Nat) : FrontierEntry1591Callers.exit (multiplicationB1NC k) Baselines.layout =
    Stair44Splits.tick ++ multiplyB1NC k := by
  change kernelPlace (multiplicationB1NC k) = _
  simp only [multiplicationB1NC, mulBeforeB1NC, mulAfterB1NC, openWalkFalseB1, multiplyB1NC, kernelPlace,
    Six505.rename_append, List.append_assoc]
  change phasePlace Stair44Kernel.firstR ++ _ = Stair44Splits.tick ++ _
  rw [Stair44Splits.tick_eq]
  rw [show Stair44PointMap.switchX (phasePlace (ParityXExitInverse23Kernel.x1N k)) =
      phasePlace (renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k)) from
    (Stair44Splits.placeMove Stair44Kernel.rawX Stair44PointMap.duringX (fun q => (Stair44Placement.maps q).2.1) _).symm]
  rfl

private def callerOkB (q : Nat) : Bool :=
  decide (16 ≤ q ∧ q < 2330) || decide (q = 2416) || decide (q = 2425) || decide (q = 2426) || decide (q = 2427)

private theorem mem_caller_of_okB (q : Nat) (h : callerOkB q = true) : q ∈ callerDomain := by
  simp only [callerOkB, Bool.or_eq_true, decide_eq_true_eq] at h
  have hb : 16 ≤ q ∧ (q - 16 < 2314 ∨ q - 16 = 2400 ∨ q - 16 = 2409 ∨ q - 16 = 2410 ∨ q - 16 = 2411) := by
    rcases h with (((⟨h1, h2⟩ | rfl) | rfl) | rfl) | rfl
    · exact ⟨h1, Or.inl (Nat.sub_lt_left_of_lt_add h1 h2)⟩
    · exact ⟨by decide, Or.inr (Or.inl rfl)⟩
    · exact ⟨by decide, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have eq : base (q - 16) = q := by change q - 16 + 16 = q; exact Nat.sub_add_cancel hb.1
  rw [← eq]
  exact base_mem_caller (q - 16) hb.2

private theorem phiSeg87_caller : ∀ q ∈ coreDomList, phiSeg87 q ∈ callerDomain := by
  have hall : coreDomList.all (fun q => callerOkB (phiSeg87 q)) = true := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  intro q hq; exact mem_caller_of_okB _ (List.all_eq_true.mp hall q hq)

private theorem archRaw_caller : ∀ q ∈ ArchiveSeg87.rawPortsList, q ∈ callerDomain := by
  have hall : ArchiveSeg87.rawPortsList.all callerOkB = true := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  intro q hq; exact mem_caller_of_okB _ (List.all_eq_true.mp hall q hq)

private theorem sites86_caller : ∀ q ∈ FieldBank86_1542.fieldSites 86, q ∈ callerDomain := by
  have hall : (FieldBank86_1542.fieldSites 86).all callerOkB = true := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  intro q hq; exact mem_caller_of_okB _ (List.all_eq_true.mp hall q hq)

private theorem hostedGroup_d15_caller (d : Bool) (start len : Nat) (hhi : start + len ≤ 90) :
    wires (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 d 15 start len) ⊆ callerDomain := by
  have h1 := OddFullPass.P1LifeLoan.hostedGroup_wires_sub FieldBank86_1542.hostPlan1542_d15 d 15 start len (by decide)
  unfold StairHostsSchedule.hostedGroup at h1
  exact h1.trans
    (StairSemanticFinal.reboundGroups_caller _ (FieldBank86_1542.hostPlan1542_d15.group d 15 start len) d 15 start len
      (StairSemanticFinal.exclusive_drop_caller 15)
      (fun q hq => by
        have hall : (StairPhysicalLayout.hosts 62).tail.all callerOkB = true := by
          (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        exact mem_caller_of_okB _ (List.all_eq_true.mp hall q hq))
      (StairSemanticFinal.half760Loan_caller 15 (by decide) d) (by omega))

private theorem oten1542_caller (d : Bool) :
    wires (FieldBank86_1542.oten1542 86 d) ⊆ callerDomain := by
  have hhook op : wires (FieldBank86_1542.fieldHook 86 op) ⊆ callerDomain :=
    fun q hq => sites86_caller q (List.mem_toFinset.mp (FieldBank86_1542.hook_wires 86 (Or.inl rfl) op hq))
  cases d <;> simp only [FieldBank86_1542.oten1542, Bool.false_eq_true, ↓reduceIte, wires_append, Finset.union_subset_iff]
  · exact ⟨⟨⟨⟨hhook _, hostedGroup_d15_caller false 87 1 (by decide)⟩, hhook _⟩,
      hostedGroup_d15_caller false 86 1 (by decide)⟩, hhook _⟩
  · exact ⟨⟨⟨⟨hhook _, hostedGroup_d15_caller true 86 1 (by decide)⟩, hhook _⟩,
      hostedGroup_d15_caller true 87 1 (by decide)⟩, hhook _⟩

theorem divSitesB1NC : wires divisionB1NC ⊆ callerDomain := by
  have horig := WindowReleaseProof.divisionNC_sites
  have hbw : wires (renameProgram phaseHost (backwardFalseB1 65)) ⊆ callerDomain := by
    apply phaseHost_caller
    have stock := reverse_own false 505 (by decide)
    have shape : (505 : Nat) = 15 + (29 + (396 + 65)) := by omega
    rw [shape, reverse_split false 15 1 (29 + (396 + 65)), reverse_split false 29 16 (396 + 65),
        reverse_split false 396 45 65] at stock
    simp only [wires_append, Finset.union_subset_iff] at stock
    have hcov : wires Shadow20.MergeCut.reverse440M ⊆ callerDomain :=
      fun q hq => WindowIntegerSites.range_ok q (PartialSites.reverse440_domain q hq)
    unfold backwardFalseB1 WindowWalkCosts.backward440
    apply wires_sub_of_parts _ _
    · apply rename_caller _ WindowIntegerSites.restOK
      exact wires_sub_of_parts _ _ (wires_sub_of_parts _ _ stock.1.1.1 hcov) stock.1.2
    · exact rename_caller _ WindowIntegerSites.firstOK _ stock.2
  have hcoreF : wires (renameProgram phiSeg87 core425FD) ⊆ callerDomain := by
    intro q hq; rw [renameProgram_support] at hq; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    exact phiSeg87_caller x (List.mem_toFinset.mp (coreCutD_scope.1 hx))
  have harchL : wires ArchiveSeg87.loadP ⊆ callerDomain := fun q hq =>
    archRaw_caller q (List.mem_toFinset.mp (ArchiveSeg87.load_cover hq))
  have hrow0 : wires cutRow0_B1 ⊆ callerDomain := by
    have h0 : wires (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4) ⊆ callerDomain := by
      have h := ExteriorCaller.entryTailPrefix_ours
      have hsub := PackCutOdd.row_subOdd 87 62 425 450 14 85 4 (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp1_1542
      rw [show (4 : Nat) + 1 = 5 from rfl] at hsub
      unfold WindowCallerCosts.entryTailPrefix at h
      simp only [wires_append, Finset.union_subset_iff, and_assoc] at h
      exact fun q hq => (Finset.union_subset h.2.1 h.2.2.1)
        (wires_append _ _ ▸ PackCutSub.wires_sub hsub q hq)
    have hm19 : StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf 426)) 431 19 =
        StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf 426)) 431 9 ++
        (TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf 426)) 440 ++
          Rolling1588.Integer.packFirst (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf 426)) true 440) ++
        StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf 426)) 441 9 := by
      have s1 := PackCutShape.movedForward_add (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf 426)) 431 9 10
      have s2 : StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf 426)) 440 10 =
          (TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf 426)) 440 ++
            Rolling1588.Integer.packFirst (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf 426)) true 440) ++
          StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf 426)) 441 9 := rfl
      rw [show 9 + 10 = 19 from rfl, show 431 + 9 = 440 from rfl] at s1
      rw [s1, s2]; simp only [List.append_assoc]
    have hgrp : StairLoan.rebindMany (StairSchedule.exclusiveRoles.drop 14) (OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5)
          (renameProgram (OB5.sig 511) (OddFullPass.P1LifeLoan.groups true 14 86 4)) =
        OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 86 2 ++
        OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 88 2 := by
      have hp1 : OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group true 14 86 2 := rfl
      have hp2 : OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group true 14 88 2 := rfl
      simp only [OddFullPass.P1LifeLoan.hostedGroup, OddFullPass.P1LifeLoan.placedGroups,
        OddFullPass.P1LifeLoan.groups, PacketSequence.program, ← hp1, ← hp2,
        ite_true, show 86 + 1 + 1 = 88 from rfl,
        PackCutShape.rebindMany_append, Six505.rename_append, List.append_nil, List.nil_append, List.append_assoc]
    simp only [PackCutOdd.cutRowOdd, show 5 * 85 = 425 from rfl, show 425 + 1 = 426 from rfl,
      show 425 + 5 = 430 from rfl, show 430 - 426 = 4 from rfl, show 430 + 1 = 431 from rfl,
      show 450 - 430 - 1 = 19 from rfl, show 4 + 1 = 5 from rfl, show 85 + 1 = 86 from rfl,
      hm19, PackCutShape.rebindMany_append, hgrp, List.append_assoc, wires_append, Finset.union_subset_iff] at h0
    simp only [cutRow0_B1, List.append_assoc, wires_append, Finset.union_subset_iff]
    obtain ⟨hUnp, _, _, _, hE138, _, hTick440, _, hM441, hOri, hPk450, hPk62, hBT, _, hG88⟩ := h0
    exact ⟨hUnp, hcoreF, hTick440, harchL, hM441, hOri, hPk450, hPk62, hE138, hBT, oten1542_caller true, hG88⟩
  have hrow0_placed : wires (StairSchedule.fieldRename (renameProgram Prefix1590.borrow cutRow0_B1)) ⊆ callerDomain :=
    fieldRename_caller _ (borrow_caller _ hrow0)
  simp only [divisionB1NC, divBeforeB1NC, divAfterB1NC,
    WindowKernelPrograms.divisionNC, WindowKernelPrograms.divBeforeNC, WindowKernelPrograms.divAfter,
    Six505.rename_append, wires_append, Finset.union_subset_iff] at horig ⊢
  have hfield : wires entryFieldHostedCutNCB1 ⊆ callerDomain := by
    have h0 := horig.1.2
    simp only [WindowParityCaller.entryFieldHostedCutNC, WindowCallerCosts.entryLowPrefixCutU,
      WindowCallerCosts.entryTailPrefixCut, entryFieldHostedCutNCB1, entryLowPrefixCutUB1, entryTailPrefixCutB1,
      StairField13V3.fieldRename_append, Six505.rename_append, List.append_assoc, wires_append, Finset.union_subset_iff] at h0 ⊢
    obtain ⟨a1, a2, a3, _, a5⟩ := h0
    exact ⟨a1, a2, a3, hrow0_placed, a5⟩
  exact ⟨⟨horig.1.1, hfield⟩, ⟨horig.2.1, ⟨hbw, horig.2.2.2⟩⟩⟩

theorem mulSitesB1NC (k : Nat) : wires (multiplicationB1NC k) ⊆ callerDomain := by
  have horig := WindowReleaseProof.multiplicationNC_sites k
  have hfw : wires (renameProgram phaseHost (forwardFalseB1 64)) ⊆ callerDomain := by
    apply phaseHost_caller
    have stock := forward_own false 504 (by decide)
    have shape : (504 : Nat) = 15 + (29 + (396 + 64)) := by omega
    rw [shape, tickGap_forward_split false 15 1 (29 + (396 + 64)), tickGap_forward_split false 29 16 (396 + 64),
        tickGap_forward_split false 396 45 64] at stock
    simp only [wires_append, Finset.union_subset_iff] at stock
    have hcov : wires Shadow20.MergeCut.forward440M ⊆ callerDomain :=
      fun q hq => WindowIntegerSites.range_ok q (PartialSites.forward440_domain q hq)
    unfold forwardFalseB1 WindowWalkCosts.forward440
    apply wires_sub_of_parts _ _
    · exact rename_caller _ WindowIntegerSites.firstOK _ stock.1
    · apply rename_caller _ WindowIntegerSites.restOK
      exact wires_sub_of_parts _ _ (wires_sub_of_parts _ _ stock.2.1 hcov) stock.2.2.2
  have hcoreR : wires (renameProgram phiSeg87 core425RD) ⊆ callerDomain := by
    intro q hq; rw [renameProgram_support] at hq; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    exact phiSeg87_caller x (List.mem_toFinset.mp (coreCutD_scope.2 hx))
  have harchR : wires ArchiveSeg87.restoreP ⊆ callerDomain := by
    intro q hq
    have hmem : q ∈ ArchiveSeg87.codePortsList := List.mem_toFinset.mp (ArchiveSeg87.restore_cover hq)
    have hall : ArchiveSeg87.codePortsList.all callerOkB = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    exact mem_caller_of_okB _ (List.all_eq_true.mp hall q hmem)
  have hrow0Pk : wires cutRow0Pk_B1 ⊆ callerDomain := by
    have h0 : wires (PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4) ⊆ callerDomain := by
      have h := ExteriorCaller.exitHeadSuffix_ours
      unfold WindowCallerCosts.exitHeadSuffix at h
      simp only [wires_append, Finset.union_subset_iff] at h
      exact h.1.2
    have hm19 : StairReplay.movedReverse (PackCutExitRows.segW 425) 431 19 =
        StairReplay.movedReverse (PackCutExitRows.segW 425) 441 9 ++
        (Rolling1588.Integer.unpackFirst (PackCutExitRows.segW 425) true 440 ++
          W.ReverseCarry.compactReceiverTick (PackCutExitRows.segW 425) 440) ++
        StairReplay.movedReverse (PackCutExitRows.segW 425) 431 9 := by
      have mr_add : ∀ (w : Nat → Wire) (i a b : Nat),
          StairReplay.movedReverse w i (a + b) =
            StairReplay.movedReverse w (i + a) b ++ StairReplay.movedReverse w i a := by
        intro w i a b; induction a generalizing i with
        | zero => simp [StairReplay.movedReverse]
        | succ a ih =>
          rw [Nat.succ_add, StairReplay.movedReverse, StairReplay.movedReverse, ih (i + 1),
            show i + 1 + a = i + (a + 1) by omega, List.append_assoc]
      have s1 := mr_add (PackCutExitRows.segW 425) 431 9 10
      rw [show 9 + 10 = 19 from rfl, show 431 + 9 = 440 from rfl] at s1
      rw [s1, StairReplay.movedReverse, List.append_assoc]
    have hah : PackCutOddExit.AhOdd 14 85 4 =
        OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2 ++
        OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 2 ++
        PackCutOddExit.AhOdd 14 85 0 := by
      have hp1 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 88 2 := rfl
      have hp2 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 86 2 := rfl
      have hp3 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 1 := rfl
      simp only [PackCutOddExit.AhOdd, OddFullPass.P1LifeLoan.hostedGroup, OddFullPass.P1LifeLoan.placedGroups,
        OddFullPass.P1LifeLoan.groups, PacketSequence.program, show 4 + 1 = 5 from rfl, ← hp1, ← hp2, ← hp3,
        Bool.false_eq_true, ite_false, show 85 + 1 = 86 from rfl, show 86 + 1 + 1 = 88 from rfl,
        PackCutShape.rebindMany_append, Six505.rename_append, List.append_nil, List.nil_append, List.append_assoc]
    simp only [PackCutOddExit.cutRowOddPk, show 5 * 85 = 425 from rfl, show 425 + 1 = 426 from rfl,
      show 425 + 5 = 430 from rfl, show 430 - 426 = 4 from rfl, show 430 + 1 = 431 from rfl,
      show 450 - 430 - 1 = 19 from rfl, show 4 + 1 = 5 from rfl,
      hm19, hah, List.append_assoc, wires_append, Finset.union_subset_iff] at h0
    simp only [cutRow0Pk_B1, List.append_assoc, wires_append, Finset.union_subset_iff]
    obtain ⟨hG88, _, hAh0, hHeadX, hM441, _, hTick440, _, hD26, _, _, _, hPk87⟩ := h0
    exact ⟨hG88, oten1542_caller false, hAh0, hHeadX, hM441, harchR, hTick440, hD26, hcoreR, hPk87⟩
  have hrow0Pk_placed : wires (StairSchedule.fieldRename (renameProgram Prefix1590.borrow cutRow0Pk_B1)) ⊆ callerDomain :=
    fieldRename_caller _ (borrow_caller _ hrow0Pk)
  simp only [multiplicationB1NC, mulBeforeB1NC, mulAfterB1NC, openWalkFalseB1,
    WindowKernelPrograms.multiplicationNC, WindowKernelPrograms.mulBeforeNC, WindowKernelPrograms.mulAfter,
    WindowKernelPrograms.openWalk, Six505.rename_append, wires_append, Finset.union_subset_iff] at horig ⊢
  have hfield : wires exitFieldHostedNCB1 ⊆ callerDomain := by
    have h0 := horig.1.1.2
    simp only [exitFieldHostedNCB1, exitLowSuffixUB1, exitHeadSuffixB1,
      WindowParityCaller.exitFieldHostedNC, WindowCallerCosts.exitLowSuffixU, WindowCallerCosts.exitHeadSuffix,
      StairField13V3.fieldRename_append, Six505.rename_append, wires_append, Finset.union_subset_iff] at h0 ⊢
    exact ⟨h0.1, ⟨⟨⟨⟨h0.2.1.1.1.1, hrow0Pk_placed⟩, h0.2.1.1.2⟩, h0.2.1.2⟩, h0.2.2⟩⟩
  exact ⟨⟨⟨⟨⟨horig.1.1.1.1.1, hfw⟩, horig.1.1.1.2⟩, hfield⟩, horig.1.2⟩, horig.2⟩

structure ContractsB1NC : Prop where
  divSites : wires divisionB1NC ⊆ callerDomain
  mulSites0 : wires (WindowKernelPrograms.multiplication 0) ⊆ callerDomain
  mulSites : ∀ k, wires (multiplicationB1NC k) ⊆ callerDomain
  enter : SqOddContract.EntryCorrectOddNC divisionB1NC
  exit : ∀ k, k < p → SqOddContract.ExitMatchesOddNC (renameProgram Stair44Kernel.outMap.symm (multiplicationB1NC k)) k
  square : ∀ k, SqOddContract.SquareOddNC (WindowParityCaller.squareNC k) k

end ECDSAAdd.Entrant.StairPacket.TailB1Kernel

namespace ECDSAAdd.Entrant.StairPacket.TailB1Release
open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Secp256k1
open ECDSAAdd.Challenge
open ECDSAAdd.Baselines
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.TailB1

def entryB1NC : Challenge.Entry := fun C => normalizeProgram (programB1NC C)
def boundsB1NC : Challenge.Bounds := ⟨2005366, 1445515, 1542, 68500000⟩

theorem certificateOfSemanticsNC
    (sem : ∀ C b R, Triple (encodes b R) (programB1NC C) (encodes b (if b then R + C else R))) :
    Certificate entryB1NC boundsB1NC where
  correct C b R := (normalize_triple _ _ _).mpr (sem C b R)
  physical C := Baselines.normalize_physical _ (physicalB1NC C)
  toffoli_le C := toffoliB1NC_normalized C
  measurements_le C := by
    change measurementCount (normalizeProgram _) ≤ 1445515
    rw [normalize_measurements]
    exact (totalsB1NC C).2
  qubits_le C := by
    change qubits (normalizeProgram _) ≤ 1542
    rw [normalize_qubits]
    exact qubitBoundB1NC C
  gateSlots_le C := by
    change gateSlots (normalizeProgram _) ≤ 68500000
    rw [normalize_slots]
    exact slotsB1NC C

end ECDSAAdd.Entrant.StairPacket.TailB1Release

end
end

-- ==== FOLDED: Main ====
section
section
/-! ### Section 0: `OddStockLockstep` B1 Helpers (`Q = 1,542`, `d = 14 / 15`, `NC`, `signWin`, wire `1609`) -/

namespace ECDSAAdd.Entrant.OddStockLockstep


open ECDSAAdd Arithmetic RecordedQuantum Challenge MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay StairField2V3Unpack
open StairField2V3Delta StairField2V3Couple StairField2V3Entry StairField2V3RecScratch StairField2V3ExitRec
open StairField2V3LastRecX StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3ExitPlan
open StairField13V3 StairField13V3Clean StairOuterPlacement StairPhysicalLayout
open StairLoanExitReachX StairLoanField7RR StairLoanField7Transport
open StairPacket WindowStartStates WindowFieldMask WindowFieldJourney
open TailB1 D15Bridge

set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

attribute [local irreducible] run measurementCount wires renameProgram
  TickRanges.tick W.ReverseCarry.compactReceiverTick
  Rolling1588.Integer.packFirst Rolling1588.Integer.unpackFirst
  StairSchedule.forwardSegment OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.packet Rolling1588.groups

private theorem placedShape_liftF (A : Program) :
    renameProgram ExteriorPorts.fieldEquiv A = liftF A :=
  (ExteriorPorts.placedShape A).symm

private theorem pullIn_basis_b1 (s : State) (q : Wire) : (pullIn s).basis q = s.basis (fieldPlace q) := rfl
private theorem pullState_basis_b1 (f : Wire → Wire) (s : State) (q : Wire) : (pullState f s).basis q = s.basis (f q) := rfl

/-- Generalized sub-group step inside row 0 (`B = 62`, `85 ≤ start`, `0 < len`, `start + len ≤ 90`):
    works for BOTH `(14, hostPlan1542)` AND `(15, hostPlan1542_d15)`! Also preserves phase. -/
private theorem odd_hostedGroup_step_sub (d : Bool) (dOdd : Nat) (hpOdd : StairHostsSchedule.HostPlan)
    (start len : Nat) (hd14 : 14 ≤ dOdd) (hd44 : dOdd ≤ 44)
    (hlo : 85 ≤ start) (hpos : 0 < len) (hhi : start + len ≤ 90)
    (hhp_sub : ∀ q ∈ hpOdd.group d dOdd start len, q ∈ StairPhysicalLayout.hosts 62)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin) (en : origin (base 2400) = true)
    (X Y : Fp) (a s_rec : State) (m : List Bool)
    (hcut : Rolling1588.CutFrame (if d then start else start + len) origin X Y (pullState (OB5.sig 511) s_rec))
    (hag : ∀ q, Off q → q ∉ futurePayload 62 → q ∉ ryWires → (pullIn a).basis q = s_rec.basis q)
    (hR : regValue fieldR a.basis = P1Life.oddWord X)
    (hY : regValue fieldY a.basis = P1Life.oddWord Y)
    (hclean : ∀ q ∈ StairSchedule.exclusiveRoles.drop dOdd ++ hpOdd.group d dOdd start len, (pullIn a).basis q = false) :
    let V := Replay5.groupsPayload d origin start len (X, Y)
    let a' := run (renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup hpOdd d dOdd start len)) m a
    let s' := run (renameProgram (OB5.sig 511) (Rolling1588.groups d start len)) m s_rec
    Rolling1588.CutFrame (if d then start + len else start) origin V.1 V.2 (pullState (OB5.sig 511) s') ∧
    (∀ q, Off q → q ∉ futurePayload 62 → q ∉ ryWires → (pullIn a').basis q = s'.basis q) ∧
    regValue fieldR a'.basis = P1Life.oddWord V.1 ∧
    regValue fieldY a'.basis = P1Life.oddWord V.2 ∧
    (∀ q ∈ StairSchedule.exclusiveRoles.drop dOdd ++ hpOdd.group d dOdd start len, (pullIn a').basis q = false) ∧
    pullIn a' = run (renameProgram (OB5.sig 511) (OddFullPass.P1LifeLoan.groups d dOdd start len)) m (pullIn a) ∧
    (pullIn a').phase = (pullIn a).phase := by
  intro V a' s'
  let P_odd := renameProgram (OB5.sig 511) (OddFullPass.P1LifeLoan.groups d dOdd start len)
  let P_rec := renameProgram (OB5.sig 511) (Rolling1588.groups d start len)
  have hsub_odd : wires P_odd ⊆ wires P_rec := by
    have h1 : wires (OddFullPass.P1LifeLoan.groups d dOdd start len) ⊆ wires (StairGroups.groups d dOdd start len) :=
      StairLoanGroupSupport.sequence_sub d _ _ (fun k => OddFullPass.P1LifeLoan.packet_wires_sub d dOdd k hd44) _ _
    have h2 := StairLoanGroupSupport.groups_sub d dOdd (by omega) start len
    rw [show P_odd = renameProgram (OB5.sig 511) _ from rfl, show P_rec = renameProgram (OB5.sig 511) _ from rfl,
        renameProgram_support, renameProgram_support]
    exact Finset.image_subset_image (h1.trans h2)
  have hrec_off : ∀ q ∈ wires P_rec, Off q := by
    cases d
    · exact StairField2V3ExitRec.groupsF_off start len (by omega) (by omega)
    · exact groups_off start len (by omega) (by omega)
  have havoid : ∀ q ∈ futurePayload 62, q ∉ wires P_rec :=
    StairField2V3Groups.groups_avoid_payload d 62 (by decide) len start (by unfold StairPhysicalLayout.startFor; omega)
  have hfresh : ∀ q ∈ hpOdd.group d dOdd start len, q ∉ wires P_odd := by
    intro q hq u
    have h62 : q ∈ StairPhysicalLayout.hosts 62 := hhp_sub q hq
    have hfp : q ∈ futurePayload 62 := by
      have hc : (StairPhysicalLayout.hosts 62).all (fun z => decide (z ∈ futurePayload 62)) = true := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact of_decide_eq_true (List.all_eq_true.mp hc q h62)
    exact havoid q hfp (hsub_odd u)
  have hconj (P : Program) (u : State) : pullState (OB5.sig 511) (run (renameProgram (OB5.sig 511) P) m u) = run P m (pullState (OB5.sig 511) u) := by
    rw [run_rename (OB5.sig 511) (OB5.sig_injective 511 (by decide))]
  let s_odd : State := spliceRY (pullIn a) s_rec
  have hcut_odd : RouteA.Rolling1588.CutFrame P1Life.oddWord P1Life.oddWord
      (if d then start else start + len) origin X Y (pullState (OB5.sig 511) s_odd) :=
    cutFrame_spliceRY P1Life.oddWord P1Life.oddWord _ origin X Y (pullIn a) s_rec hcut
      (by rw [pullIn_regValue_R]; exact hR) (by rw [pullIn_regValue_Y]; exact hY)
  have hrun_odd := OddFullPassBridge.groups_oddLoan_cut_frame dOdd d hd44 start len (by omega) (by omega)
    origin ctx en X Y (pullState (OB5.sig 511) s_odd) m hcut_odd
  have hrun_rec := Rolling1588.groups_cut_frame d start len (by omega) (by omega) origin ctx en X Y (pullState (OB5.sig 511) s_rec) m hcut
  have hpa_sodd : ∀ q ∈ wires P_odd, (pullIn a).basis q = s_odd.basis q := fun q hq => by
    by_cases hry : q ∈ ryWires
    · simp only [s_odd, spliceRY, hry, if_true]
    · simp only [s_odd, spliceRY, hry, if_false]
      exact hag q (hrec_off q (hsub_odd hq)) (fun hf => havoid q hf (hsub_odd hq)) hry
  have hinc_odd := Arithmetic.run_local_increment P_odd (pullIn a) s_odd m hpa_sodd
  have hout_s_ag : AgreeRY (run P_odd m s_odd) s' := by
    have hph : (pullState (OB5.sig 511) (run P_odd m s_odd)).phase = (pullState (OB5.sig 511) s').phase := by
      rw [hconj, hconj, hrun_odd.1, hrun_rec.1]; rfl
    have h1 := cutFrame_agreeRY P1Life.oddWord P1Life.oddWord _ origin _ _ _ _ _ _ hph
      (by rw [hconj]; exact hrun_odd.2) (by rw [hconj]; exact hrun_rec.2)
    have h2 := pullState_sig511_agreeRY h1
    rwa [StairReplay.pullState_involutive (OB5.sig 511) (OB5.sig_invol 511 (by decide)),
         StairReplay.pullState_involutive (OB5.sig 511) (OB5.sig_invol 511 (by decide))] at h2
  have hag_P : ∀ q, Off q → q ∉ futurePayload 62 → q ∉ ryWires → (run P_odd m (pullIn a)).basis q = s'.basis q := by
    intro q hoff hnf hry
    by_cases h1 : q ∈ wires P_odd
    · exact (hinc_odd.2 q h1).trans (hout_s_ag.2 q hry)
    · rw [run_preserves_outside P_odd m (pullIn a) q h1]
      have h3 := hout_s_ag.2 q hry
      rw [run_preserves_outside P_odd m s_odd q h1] at h3
      exact (hag q hoff hnf hry).trans (by simpa only [s_odd, spliceRY, hry, if_false] using h3)
  have hroles_zero : ∀ q ∈ StairSchedule.exclusiveRoles.drop dOdd, s'.basis q = false := by
    intro q hq
    have hq14 : q ∈ StairSchedule.exclusiveRoles.drop 14 :=
      (List.drop_sublist_drop_left _ hd14).subset hq
    have hq_ex : q ∈ StairSchedule.exclusiveRoles := List.mem_of_mem_drop hq
    have hchk : OB5.sig 511 q = q ∧ q ∉ wireBlock base 0 512 ++ wireBlock base 1028 512 ∧
        q ∉ (balancedSharedPorts base (base 2409)).r ∧
        q ∉ (balancedSharedPorts base (base 2409)).y := by
      have hc : StairSchedule.exclusiveRoles.all (fun z =>
          decide (OB5.sig 511 z = z ∧ z ∉ wireBlock base 0 512 ++ wireBlock base 1028 512 ∧
            z ∉ (balancedSharedPorts base (base 2409)).r ∧
            z ∉ (balancedSharedPorts base (base 2409)).y)) = true := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact of_decide_eq_true (List.all_eq_true.mp hc q hq_ex)
    have hnot_enc : ∀ c, q ∉ wires (Rolling1588.allEncodeCut base c 102) := fun c hw => by
      rw [Rolling1588.allEncodeCut_support_eq, ← Rolling1588.allEncode_support_eq base true 102] at hw
      exact hchk.2.1 (List.mem_toFinset.mp (Rolling1588.allEncode_history_support base true 102 (by decide) hw))
    obtain ⟨raw0, _, hpair0, henc0⟩ := hcut
    obtain ⟨raw1, _, hpair1, henc1⟩ := (by rw [hconj]; exact hrun_rec.2 :
      Rolling1588.CutFrame (if d then start + len else start) origin V.1 V.2 (pullState (OB5.sig 511) s'))
    have hs'q : s'.basis q = origin q := by
      have h1 : (pullState (OB5.sig 511) s').basis q = s'.basis q := by simp only [pullState, hchk.1]
      rw [← h1, henc1, run_preserves_outside _ [] raw1 q (hnot_enc _)]
      exact hpair1.2.2 q hchk.2.2.1 hchk.2.2.2
    have hsq : s_rec.basis q = origin q := by
      have h1 : (pullState (OB5.sig 511) s_rec).basis q = s_rec.basis q := by simp only [pullState, hchk.1]
      rw [← h1, henc0, run_preserves_outside _ [] raw0 q (hnot_enc _)]
      exact hpair0.2.2 q hchk.2.2.1 hchk.2.2.2
    have hprops : Off q ∧ q ∉ futurePayload 62 ∧ q ∉ ryWires := by
      have hc : (StairSchedule.exclusiveRoles.drop 14).all (fun z =>
          decide (z ∉ StairField2V3RecScratch.E ∧ (∀ i : Fin 8, z ≠ Prefix1590.payload0 i) ∧
            z ∉ futurePayload 62 ∧ z ∉ ryWires)) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      have h1 := of_decide_eq_true (List.all_eq_true.mp hc q hq14)
      exact ⟨⟨h1.1, h1.2.1⟩, h1.2.2.1, h1.2.2.2⟩
    exact hs'q.trans (hsq.symm.trans ((hag q hprops.1 hprops.2.1 hprops.2.2).symm.trans (hclean q (List.mem_append_left _ hq))))
  have hclean_out : ∀ q ∈ StairSchedule.exclusiveRoles.drop dOdd ++ hpOdd.group d dOdd start len,
      (run P_odd m (pullIn a)).basis q = false := by
    intro q hq
    rcases List.mem_append.mp hq with hr | hh
    · have hq14 : q ∈ StairSchedule.exclusiveRoles.drop 14 :=
        (List.drop_sublist_drop_left _ hd14).subset hr
      have hprops : Off q ∧ q ∉ futurePayload 62 ∧ q ∉ ryWires := by
        have hc : (StairSchedule.exclusiveRoles.drop 14).all (fun z =>
            decide (z ∉ StairField2V3RecScratch.E ∧ (∀ i : Fin 8, z ≠ Prefix1590.payload0 i) ∧
              z ∉ futurePayload 62 ∧ z ∉ ryWires)) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        have h1 := of_decide_eq_true (List.all_eq_true.mp hc q hq14)
        exact ⟨⟨h1.1, h1.2.1⟩, h1.2.2.1, h1.2.2.2⟩
      exact (hag_P q hprops.1 hprops.2.1 hprops.2.2).trans (hroles_zero q hr)
    · rw [run_preserves_outside P_odd m (pullIn a) q (hfresh q hh)]
      exact hclean q (List.mem_append_right _ hh)
  have hrebind : run (OddFullPass.P1LifeLoan.hostedGroup hpOdd d dOdd start len) m (pullIn a) = run P_odd m (pullIn a) := by
    unfold OddFullPass.P1LifeLoan.hostedGroup
    exact StairLoan.rebindMany_run _ _ P_odd (pullIn a) m hclean hclean_out
  have hp_a' : pullIn a' = run P_odd m (pullIn a) := by
    show pullIn (run (renameProgram ExteriorPorts.fieldEquiv _) m a) = _
    rw [placedShape_liftF, pullIn_liftF, hrebind]
  have hph_a' : (pullIn a').phase = (pullIn a).phase := by
    rw [hp_a']
    have hph_s : (run P_odd m s_odd).phase = s_odd.phase := by
      have h1 := hrun_odd.1
      rw [← hconj] at h1
      exact h1
    have h2 := hinc_odd.1
    rw [hph_s] at h2
    revert h2
    cases (run P_odd m (pullIn a)).phase <;> cases (pullIn a).phase <;> cases s_odd.phase <;> decide
  have hv_odd : regValue fieldR (run P_odd m (pullIn a)).basis = P1Life.oddWord V.1 ∧
      regValue fieldY (run P_odd m (pullIn a)).basis = P1Life.oddWord V.2 := by
    have hvs := cutFrame_values P1Life.oddWord P1Life.oddWord _ origin V.1 V.2
      (pullState (OB5.sig 511) (run P_odd m s_odd)) (by rw [hconj]; exact hrun_odd.2)
    rw [pullState_sig511_regValue_R, pullState_sig511_regValue_Y] at hvs
    have hEq (q : Wire) (hq : q ∈ ryWires) : (run P_odd m (pullIn a)).basis q = (run P_odd m s_odd).basis q := by
      by_cases hw : q ∈ wires P_odd; exact hinc_odd.2 q hw
      rw [run_preserves_outside P_odd m (pullIn a) q hw, run_preserves_outside P_odd m s_odd q hw]
      simp only [s_odd, spliceRY, hq, if_true]
    exact ⟨(regValue_congr _ _ _ (fun q hq => hEq q ((mem_ryWires_iff q).mpr (Or.inl hq)))).trans hvs.1,
           (regValue_congr _ _ _ (fun q hq => hEq q ((mem_ryWires_iff q).mpr (Or.inr hq)))).trans hvs.2⟩
  refine ⟨by rw [hconj]; exact hrun_rec.2, fun q h1 h2 h3 => by rw [hp_a']; exact hag_P q h1 h2 h3, ?_, ?_, ?_, hp_a', hph_a'⟩
  · rw [← pullIn_regValue_R, hp_a']; exact hv_odd.1
  · rw [← pullIn_regValue_Y, hp_a']; exact hv_odd.2
  · rw [hp_a']; exact hclean_out

/-- Exact literal state equality: on any packet `j ∈ {86, 87}` (either direction `d`), running
    `hostedGroup hostPlan1542_d15 d 15 j 1` equals running `hostedGroup hostPlan1542 d 14 j 1`! -/
private theorem pkt_d15_eq_d14 (d : Bool) (j : Nat) (hlo : 85 ≤ j) (hhi : j + 1 ≤ 90)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin) (en : origin (base 2400) = true)
    (X Y : Fp) (a s_rec : State) (m : List Bool)
    (hcut : Rolling1588.CutFrame (if d then j else j + 1) origin X Y (pullState (OB5.sig 511) s_rec))
    (hag : ∀ q, Off q → q ∉ futurePayload 62 → q ∉ ryWires → (pullIn a).basis q = s_rec.basis q)
    (hR : regValue fieldR a.basis = P1Life.oddWord X)
    (hY : regValue fieldY a.basis = P1Life.oddWord Y)
    (hclean14 : ∀ q ∈ StairSchedule.exclusiveRoles.drop 14 ++
        OddFullPass.P1LifeLoan.hostPlan1542.group d 14 j 1, (pullIn a).basis q = false) :
    run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 d 15 j 1) m (pullIn a) =
      run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 d 14 j 1) m (pullIn a) := by
  have hsub14 : ∀ q ∈ OddFullPass.P1LifeLoan.hostPlan1542.group d 14 j 1, q ∈ StairPhysicalLayout.hosts 62 := by
    intro q hq; simpa [OddFullPass.P1LifeLoan.hostPlan1542] using hq
  have hsub15 : ∀ q ∈ FieldBank86_1542.hostPlan1542_d15.group d 15 j 1, q ∈ StairPhysicalLayout.hosts 62 := by
    intro q hq
    exact List.mem_of_mem_tail (by simpa [FieldBank86_1542.hostPlan1542_d15] using hq)
  have hclean15 : ∀ q ∈ StairSchedule.exclusiveRoles.drop 15 ++
      FieldBank86_1542.hostPlan1542_d15.group d 15 j 1, (pullIn a).basis q = false := by
    intro q hq; apply hclean14 q
    rcases List.mem_append.mp hq with hr | hh
    · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (by decide : 14 ≤ 15)).subset hr)
    · exact List.mem_append_right _ (by simpa [OddFullPass.P1LifeLoan.hostPlan1542] using hsub15 q hh)
  have h14 := odd_hostedGroup_step_sub d 14 OddFullPass.P1LifeLoan.hostPlan1542 j 1
    (le_refl 14) (by decide) hlo (by decide) hhi hsub14 origin ctx en X Y a s_rec m hcut hag hR hY hclean14
  have h15 := odd_hostedGroup_step_sub d 15 FieldBank86_1542.hostPlan1542_d15 j 1
    (by decide) (by decide) hlo (by decide) hhi hsub15 origin ctx en X Y a s_rec m hcut hag hR hY hclean15
  let a14 := run (renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 d 14 j 1)) m a
  let a15 := run (renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 d 15 j 1)) m a
  have hp14 : pullIn a14 = run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 d 14 j 1) m (pullIn a) := by
    show pullIn (run (renameProgram ExteriorPorts.fieldEquiv _) m a) = _
    rw [placedShape_liftF, pullIn_liftF]
  have hp15 : pullIn a15 = run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 d 15 j 1) m (pullIn a) := by
    show pullIn (run (renameProgram ExteriorPorts.fieldEquiv _) m a) = _
    rw [placedShape_liftF, pullIn_liftF]
  rw [← hp15, ← hp14]
  let P_rec := renameProgram (OB5.sig 511) (Rolling1588.groups d j 1)
  have hrec_off : ∀ q ∈ wires P_rec, Off q := by
    cases d
    · exact StairField2V3ExitRec.groupsF_off j 1 (by omega) (by omega)
    · exact groups_off j 1 (by omega) (by omega)
  have havoid : ∀ q ∈ futurePayload 62, q ∉ wires P_rec :=
    StairField2V3Groups.groups_avoid_payload d 62 (by decide) 1 j (by unfold StairPhysicalLayout.startFor; omega)
  have hsub_p : ∀ dOdd, dOdd ≤ 44 → wires (renameProgram (OB5.sig 511) (OddFullPass.P1LifeLoan.groups d dOdd j 1)) ⊆ wires P_rec := by
    intro dOdd hd
    have h1 := StairLoanGroupSupport.sequence_sub d _ _ (fun k => OddFullPass.P1LifeLoan.packet_wires_sub d dOdd k hd) j 1
    have h2 := StairLoanGroupSupport.groups_sub d dOdd (by omega) j 1
    rw [show P_rec = renameProgram (OB5.sig 511) _ from rfl, renameProgram_support, renameProgram_support]
    exact Finset.image_subset_image (h1.trans h2)
  have hR_eq : regValue fieldR (pullIn a15).basis = regValue fieldR (pullIn a14).basis := by
    rw [pullIn_regValue_R, pullIn_regValue_R, h15.2.2.1, h14.2.2.1]
  have hY_eq : regValue fieldY (pullIn a15).basis = regValue fieldY (pullIn a14).basis := by
    rw [pullIn_regValue_Y, pullIn_regValue_Y, h15.2.2.2.1, h14.2.2.2.1]
  apply State.extensionality _ _ (h15.2.2.2.2.2.2.trans h14.2.2.2.2.2.2.symm)
  funext q
  by_cases hRmem : q ∈ fieldR
  · exact (regValue_eq_iff fieldR _ _).mp hR_eq q hRmem
  · by_cases hYmem : q ∈ fieldY
    · exact (regValue_eq_iff fieldY _ _).mp hY_eq q hYmem
    · have hnry : q ∉ ryWires := fun hm => ((mem_ryWires_iff q).mp hm).elim hRmem hYmem
      by_cases hrec : q ∈ wires P_rec
      · exact (h15.2.1 q (hrec_off q hrec) (fun hf => havoid q hf hrec) hnry).trans
          (h14.2.1 q (hrec_off q hrec) (fun hf => havoid q hf hrec) hnry).symm
      · rw [h15.2.2.2.2.2.1, h14.2.2.2.2.2.1,
            run_preserves_outside _ m (pullIn a) q (fun u => hrec (hsub_p 15 (by decide) u)),
            run_preserves_outside _ m (pullIn a) q (fun u => hrec (hsub_p 14 (by decide) u))]

private theorem odd_hostedGroup_step_sub_true (start : Nat) (hlo : 85 ≤ start) (hhi : start + 1 ≤ 90)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin) (en : origin (base 2400) = true)
    (X Y : Fp) (a s_rec : State) (m : List Bool)
    (hcut : Rolling1588.CutFrame start origin X Y (pullState (OB5.sig 511) s_rec))
    (hag : ∀ q, Off q → q ∉ futurePayload 62 → q ∉ ryWires → (pullIn a).basis q = s_rec.basis q)
    (hR : regValue fieldR a.basis = P1Life.oddWord X)
    (hY : regValue fieldY a.basis = P1Life.oddWord Y)
    (hclean : ∀ q ∈ StairSchedule.exclusiveRoles.drop 14 ++
        OddFullPass.P1LifeLoan.hostPlan1542.group true 14 start 1, (pullIn a).basis q = false) :
    ∃ (X' Y' : Fp) (a' s' : State),
      pullIn a' = run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 start 1) m (pullIn a) ∧
      Rolling1588.CutFrame (start + 1) origin X' Y' (pullState (OB5.sig 511) s') ∧
      (∀ q, Off q → q ∉ futurePayload 62 → q ∉ ryWires → (pullIn a').basis q = s'.basis q) ∧
      regValue fieldR a'.basis = P1Life.oddWord X' ∧
      regValue fieldY a'.basis = P1Life.oddWord Y' ∧
      (∀ q ∈ StairSchedule.exclusiveRoles.drop 14 ++
        OddFullPass.P1LifeLoan.hostPlan1542.group true 14 start 1, (pullIn a').basis q = false) := by
  have h := odd_hostedGroup_step_sub true 14 OddFullPass.P1LifeLoan.hostPlan1542 start 1
    (le_refl 14) (by decide) hlo (by decide) hhi
    (fun q hq => by simpa [OddFullPass.P1LifeLoan.hostPlan1542] using hq)
    origin ctx en X Y a s_rec m hcut hag hR hY hclean
  exact ⟨_, _, _, _, by rw [placedShape_liftF, pullIn_liftF], h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

private theorem odd_hostedGroup_step_sub_false (start len : Nat) (hlo : 85 ≤ start) (hpos : 0 < len) (hhi : start + len ≤ 90)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin) (en : origin (base 2400) = true)
    (X Y : Fp) (a s_rec : State) (m : List Bool)
    (hcut : Rolling1588.CutFrame (start + len) origin X Y (pullState (OB5.sig 511) s_rec))
    (hag : ∀ q, Off q → q ∉ futurePayload 62 → q ∉ ryWires → (pullIn a).basis q = s_rec.basis q)
    (hR : regValue fieldR a.basis = P1Life.oddWord X)
    (hY : regValue fieldY a.basis = P1Life.oddWord Y)
    (hclean : ∀ q ∈ StairSchedule.exclusiveRoles.drop 14 ++
        OddFullPass.P1LifeLoan.hostPlan1542.group false 14 start len, (pullIn a).basis q = false) :
    ∃ (X' Y' : Fp) (a' s' : State),
      pullIn a' = run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 start len) m (pullIn a) ∧
      Rolling1588.CutFrame start origin X' Y' (pullState (OB5.sig 511) s') ∧
      (∀ q, Off q → q ∉ futurePayload 62 → q ∉ ryWires → (pullIn a').basis q = s'.basis q) ∧
      regValue fieldR a'.basis = P1Life.oddWord X' ∧
      regValue fieldY a'.basis = P1Life.oddWord Y' ∧
      (∀ q ∈ StairSchedule.exclusiveRoles.drop 14 ++
        OddFullPass.P1LifeLoan.hostPlan1542.group false 14 start len, (pullIn a').basis q = false) := by
  have h := odd_hostedGroup_step_sub false 14 OddFullPass.P1LifeLoan.hostPlan1542 start len
    (le_refl 14) (by decide) hlo hpos hhi
    (fun q hq => by simpa [OddFullPass.P1LifeLoan.hostPlan1542] using hq)
    origin ctx en X Y a s_rec m hcut hag hR hY hclean
  exact ⟨_, _, _, _, by rw [placedShape_liftF, pullIn_liftF], h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- Exposed cut-4 `OddRel` for `ExteriorDivReady.prefixROdd`. -/
theorem stockOddDiv_cut4_rel {tOdd tStd : State} (F : EntryFrame tStd)
    (hag0 : AgreeOutsideR tOdd tStd) (hR0 : regValue fieldR tOdd.basis = P1Life.oddWord (F.Y / 2))
    (m : List Bool) :
    ∃ u4, OddRel P1Life.oddWord P1Life.oddWord
      (run ((Stair44Kernel.divLead ++ stockOddDivBeforeGroup) ++
        renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup true 1 84)) m tOdd)
      (run (cut eps 4) u4 tStd) := by
  have hmc_divLead : measurementCount Stair44Kernel.divLead =
      measurementCount (renameProgram Rolling1588Lifetime.phaseHost (StairSchedule.firstPhase cp)) := by
    rw [WindowStockHead.shapeD, (renameProgram_counts _ _).2, (renameProgram_counts _ _).2,
        measurementCount_append, measurementCount_append, Stair44Kernel.open_count]
  let m3 := m.take (measurementCount (Stair44Kernel.divLead ++ stockOddDivBeforeGroup))
  let m4 := m.drop (measurementCount (Stair44Kernel.divLead ++ stockOddDivBeforeGroup))
  have hlead : run (Stair44Kernel.divLead ++ stockOddDivBeforeGroup) m3 tOdd = run stockOddDivPrefix3 m3 tOdd := by
    rw [stockOddDivPrefix3, run_append, run_append, divLead_eq_firstPhase_odd F hag0, hmc_divLead]
  obtain ⟨⟨n3, hrel3⟩, _⟩ := stockOddDiv_cut3 F hag0 hR0 m3
  obtain ⟨⟨rec, hframe, hagree⟩, hloan⟩ := entryCut3_pin_loan F n3
  have hclIn : ∀ q ∈ (StairSchedule.exclusiveRoles ++ hostPlan.group true 0 1 84).map lowMap,
      (run (cut eps 3) n3 tStd).basis q = false := by
    intro q hq; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
    rw [hp_group true 0 1 84 (by decide)] at hw; rw [lowMap_eq_fieldPlace]; exact hloan w hw
  have hclOut' : ∀ q ∈ (StairSchedule.exclusiveRoles.drop 0).map lowMap,
      (run (liftF (renameProgram (OB5.sig 511) (StairGroups.groups true 0 1 84))) m4 (run (cut eps 3) n3 tStd)).basis q = false :=
    cleanCut_after (groupsRolesAfter_eps 3 0 1 84 (List.Mem.head _))
      (by rw [cut_succ eps 3 (eL 3 (by decide)), e3_L, grpL_eq]) tStd ⟨F⟩ n3 m4
  have hstep := odd_ogroup84_step true F.x _ _ rec m4 hrel3 hframe hagree hclIn
    (fun q hq => hclOut' q (by simpa only [List.drop_zero] using hq))
  rw [← grpL_eq] at hstep
  refine ⟨WindowFieldJourney.joinTapes (cut eps 3) n3 m4, ?_⟩
  rw [run_append, hlead, cut_succ eps 3 (eL 3 (by decide)), e3_L, WindowFieldJourney.joined]
  exact hstep

/-- Pin `CutFrame 86, 87, 88`, clean tag wire `1609`, AND literal `d = 15 == d = 14` packet equality
    on `run (cutRowOdd 87 62 425 450 14 85 0) mPre (pullIn r)` + `pkt86` + `pkt87`. -/
theorem div_cut5_field86_pin {tStd : State} (F : EntryFrame tStd) (u4 : List Bool) (r : State)
    (hrel4 : OddRel P1Life.oddWord P1Life.oddWord r (run (cut eps 4) u4 tStd))
    (mPre m86 m87 : List Bool) :
    let pkt86 := OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 86 1
    let pkt87 := OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 87 1
    let pkt86_15 := OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 true 15 86 1
    let pkt87_15 := OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 true 15 87 1
    let y_pre86 := run (PackCutOdd.cutRowOdd 87 62 425 450 14 85 0) mPre (pullIn r)
    ∃ (origin : BasisState) (ctx : FrontierReplay1591.Context origin) (en : origin (base 2400) = true)
      (tr : TraceOK F.x origin)
      (X86 Y86 : Fp) (s86 : State) (X87 Y87 : Fp) (s87 : State) (X88 Y88 : Fp) (s88 : State),
      Rolling1588.CutFrame 86 origin X86 Y86 (pullState (OB5.sig 511) s86) ∧
      Rolling1588.CutFrame 87 origin X87 Y87 (pullState (OB5.sig 511) s87) ∧
      Rolling1588.CutFrame 88 origin X88 Y88 (pullState (OB5.sig 511) s88) ∧
      (∀ q, Off q → q ∉ futurePayload 62 → q ∉ ryWires → y_pre86.basis q = s86.basis q) ∧
      (∀ q, Off q → q ∉ futurePayload 62 → q ∉ ryWires → (run pkt86 m86 y_pre86).basis q = s87.basis q) ∧
      (∀ q, Off q → q ∉ futurePayload 62 → q ∉ ryWires → (run pkt87 m87 (run pkt86 m86 y_pre86)).basis q = s88.basis q) ∧
      y_pre86.basis 1609 = false ∧
      (run pkt86 m86 y_pre86).basis 1609 = false ∧
      (run pkt87 m87 (run pkt86 m86 y_pre86)).basis 1609 = false ∧
      run pkt86_15 m86 y_pre86 = run pkt86 m86 y_pre86 ∧
      run pkt87_15 m87 (run pkt86_15 m86 y_pre86) = run pkt87 m87 (run pkt86 m86 y_pre86) := by
  intro pkt86 pkt87 pkt86_15 pkt87_15 y_pre86
  have hcut0_eq : ∃ m', y_pre86 = run (StairSchedule.forwardSegment StairConcreteAssembly.checkpointPrimitives 87 62 425 450 ++
      OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 85 1) m' (pullIn r) := by
    have hH : run ((((entryPieces checkpointPrimitives hostPlan).take 4).map Piece.H).flatten) u4 tStd = run (cut eps 4) u4 tStd := by
      unfold cut; exact Stair44HostedCut.entry 4 tStd ⟨F⟩ u4
    have hseg : StairSchedule.forwardSegment StairConcreteAssembly.checkpointPrimitives 87 62 425 450 = (StairConcreteAssembly.checkpointPrimitives.unpack 87 ++
        StairConcreteAssembly.checkpointPrimitives.tickForward 425 ++
        StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1))) (425 + 1) (5 * 85 + 5 - (425 + 1)) ++
        TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1))) (5 * 85 + 5)) ++
      (renameProgram (MeasuredCodec5.label (History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1))) (5 * 85))) PackCutTrip.E138 ++
        renameProgram (MeasuredCodec5.label (History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1))) (5 * 85))) Rolling1588.ep ++
        (StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1)))
          (5 * 85 + 5 + 1) (450 - (5 * 85 + 5) - 1) ++ checkpointPrimitives.orient 450 ++
          renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450) ++ checkpointPrimitives.pack 62)) := by
      rw [PackCutShape.forwardSegment_row 87 62 425 450 85 (by decide) (by decide) (by decide) (by decide) (by decide)]
      simp only [List.append_assoc]
    have hP : ∀ q ∈ wires (liftF (StairConcreteAssembly.checkpointPrimitives.unpack 87 ++
        StairConcreteAssembly.checkpointPrimitives.tickForward 425 ++
        StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1))) (425 + 1) (5 * 85 + 5 - (425 + 1)) ++
        TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1))) (5 * 85 + 5))), q ∉ ryWires := by
      have hsub : (liftF (StairConcreteAssembly.checkpointPrimitives.unpack 87 ++
          StairConcreteAssembly.checkpointPrimitives.tickForward 425 ++
          StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1))) (425 + 1) (5 * 85 + 5 - (425 + 1)) ++
          TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1))) (5 * 85 + 5))).Sublist
          (liftF (StairSchedule.forwardSegment StairConcreteAssembly.checkpointPrimitives 87 62 425 450)) := by
        rw [hseg]; exact PackCutSub.rename_sub _ (PackCutSub.rename_sub _ (PackCutSub.rename_sub _ (List.sublist_append_left _ _)))
      exact fun q hq => disjoint_ryWires_liftF forward425_notRY q (PackCutSub.wires_sub hsub q hq)
    have hq : ∀ jj : Fin 10, fieldPlace ((History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1))) (5 * 85)) jj) ∉ ryWires := by
      have hc : ∀ jj : Fin 10, notRY (fieldPlace ((History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1))) (5 * 85)) jj)) = true := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact fun jj => (notRY_iff _).mp (hc jj)
    obtain ⟨t, hrel⟩ := PackCutEntryChain.rowStart1 F.x (StairOpenWiring.entryPlans F.x)
      (StairLoanField7RR.entryReachTransportR_best StairOpenWiring.half760 F.x)
      StairLoanField7Transport.entryGroupSub_best
      (StairField13V3.entrySlotsClean_of _ _ _ (StairField13V3.entrySlots_of_v3 (StairField13V3.entrySlotsV3_of_parts
        (StairField13V3Fresh.entryParts_of_clean
          (StairField13V3Clean.entryClean_of_planR StairOpenWiring.entryPlans StairOpenWiring.half760))))) tStd ⟨F, rfl⟩ u4
    have hdp0 : StairLoan.rebindMany (StairSchedule.exclusiveRoles.drop 14)
        (OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 (0 + 1))
        (renameProgram (OB5.sig 511) (renameProgram (shifted (Placement5.pi 85)) (Rolling1588.onPacket 85 Rolling1588.dp))) =
        renameProgram (MeasuredCodec5.label (History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1))) (5 * 85))) Rolling1588.dp := by
      rw [show OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 (0 + 1) =
          OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 (4 + 1) from rfl]
      exact PackCutOdd.hdp1_1542
    have hleg_stk : ∀ t1, MeasuredCodec5.legalAt (History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1))) (5 * 85))
        (run (StairConcreteAssembly.checkpointPrimitives.unpack 87 ++
          StairConcreteAssembly.checkpointPrimitives.tickForward 425 ++
          StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1))) (425 + 1) (5 * 85 + 5 - (425 + 1)) ++
          TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1))) (5 * 85 + 5)) t1
          (pullIn (run ((((entryPieces checkpointPrimitives hostPlan).take 4).map Piece.H).flatten) u4 tStd))).basis := by
      intro t1
      have h0 := PackCutBridge.legal_prefix F.x 87 62 (by decide) (R1L StairConcrete.bestLoans)
        (fun t' h' => let ⟨s0, m0, ⟨F0, _⟩, ht⟩ := (StairLoanField7RR.entryReachTransportR_best StairOpenWiring.half760 F.x).r1 t' h'
          StairField2V3RecScratch.rec0 t' ⟨s0, m0, ⟨F0⟩, ht⟩) _ t hrel 4
        (by decide) (by decide) (by decide) PackCutRows.hvirt1 PackCutRows.hntgt1 PackCutRows.hlow1 PackCutRows.hpk1 t1
      have hunp : StairConcreteAssembly.checkpointPrimitives.unpack = StairPhysicalPrimitives.unpack := rfl
      have htf : StairConcreteAssembly.checkpointPrimitives.tickForward = StairPhysicalPrimitives.tickForward := rfl
      have hseg87 : StairPhysicalPrimitives.segmentOf (425 + 1) = 87 := by decide
      have hst87 : startFor 87 = 425 := rfl
      have hsub4 : 5 * 85 + 5 - (425 + 1) = 4 := rfl
      have h430 : 425 + 1 + 4 = 5 * 85 + 5 := rfl
      have h425 : 425 + 1 + 4 - 5 = 5 * 85 := rfl
      unfold StairPhysicalPrimitives.middleForward at h0
      rw [hst87, hseg87, h430, h425] at h0
      rw [hunp, htf, hseg87, hsub4]
      exact h0
    have hres := PackCutOdd.entry_row_cut_odd 87 62 425 450 14 85 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      PackCutRows.hF1 hdp0 PackCutRows.hdisj1 (pullIn r)
      (fun t1 => (PackCutLegal.legalAt_congr _ _ _ (fun jj => by rw [hH]; exact pullIn_agree hrel4.1 _ hP t1 _ (hq jj))).mpr (hleg_stk t1)) mPre
    rw [show (0 : Nat) + 1 = 1 from rfl] at hres
    exact hres
  obtain ⟨m', hm'⟩ := hcut0_eq
  let mSeg := m'.take (measurementCount (StairSchedule.forwardSegment StairConcreteAssembly.checkpointPrimitives 87 62 425 450))
  let m85 := m'.drop (measurementCount (StairSchedule.forwardSegment StairConcreteAssembly.checkpointPrimitives 87 62 425 450))
  let r5 := run (liftF (StairSchedule.forwardSegment StairConcreteAssembly.checkpointPrimitives 87 62 425 450)) mSeg r
  let u5 := WindowFieldJourney.joinTapes (cut eps 4) u4 mSeg
  have hrel5 : OddRel P1Life.oddWord P1Life.oddWord r5 (run (cut eps 5) u5 tStd) := by
    rw [cut_succ eps 4 (eL 4 (by decide)), e4_L, WindowFieldJourney.joined]
    exact oddRel_disjoint _ (disjoint_ryWires_liftF forward425_notRY) hrel4 mSeg
  have V := StairLoanField7RR.entryReachTransportR_best StairOpenWiring.half760 F.x
  obtain ⟨Q5, hcr5⟩ := ern5 F.x (StairOpenWiring.entryPlans F.x) V
  obtain ⟨_, hrr5⟩ := hcr5 tStd tStd ⟨⟨F, rfl⟩, rfl⟩ u5
  obtain ⟨s0, m0, ⟨F0, fx⟩, hs0⟩ := V.r1 _ hrr5.2
  have hfr85 : FrameAt F.x 85 (run R1 m0 s0) := by rw [← fx]; exact (g_R1 s0 F0 m0).1
  obtain ⟨origin, X85, Y85, s85, ctx, en, tr, hcf85, hag_rec⟩ := hfr85
  have hag_r5 : ∀ q, Off q → q ∉ futurePayload 62 → q ∉ ryWires → (pullIn r5).basis q = s85.basis q := by
    intro q hoff hnf hry
    have h1 := (pullIn_agreeRY hrel5.1).2 q hry
    have h2 : (pullIn (run (cut eps 5) u5 tStd)).basis q = (pullIn (run R1 m0 s0)).basis q := by
      rw [ecut5, pullIn_basis_b1, pullIn_basis_b1]
      rw [← hs0]; apply hrr5.1.1.2
      intro hm; simp only [Δv, List.mem_toFinset, List.mem_map] at hm; obtain ⟨z, hz, eq⟩ := hm
      have : z = q := by have := congrArg fieldPlaceInv eq; rwa [inv_fieldPlace, inv_fieldPlace] at this
      exact hnf (this ▸ hz)
    exact h1.trans (h2.trans (hag_rec q hoff))
  have hb5_vals : regValue fieldR (run (cut eps 5) u5 tStd).basis = centerWord X85 ∧
      regValue fieldY (run (cut eps 5) u5 tStd).basis = centerWord Y85 := by
    have hrv := cutFrame_std_values 85 origin X85 Y85 _ hcf85
    rw [pullState_sig511_regValue_R, pullState_sig511_regValue_Y] at hrv
    have hry : ∀ q ∈ ryWires, (pullIn (run (cut eps 5) u5 tStd)).basis q = s85.basis q := fun q hq => by
      have hnf : q ∉ futurePayload 62 := fun hf => futurePayload_not_ryWires 62 (by decide) q hf hq
      have h2 : (pullIn (run (cut eps 5) u5 tStd)).basis q = (pullIn (run R1 m0 s0)).basis q := by
        rw [ecut5, pullIn_basis_b1, pullIn_basis_b1, ← hs0]; apply hrr5.1.1.2
        intro hm; simp only [Δv, List.mem_toFinset, List.mem_map] at hm; obtain ⟨z, hz, eq⟩ := hm
        have : z = q := by have := congrArg fieldPlaceInv eq; rwa [inv_fieldPlace, inv_fieldPlace] at this
        exact hnf (this ▸ hz)
      exact h2.trans (hag_rec q (ryWires_off q hq))
    exact ⟨(pullIn_regValue_R _).symm.trans ((regValue_congr _ _ _ (fun q hq => hry q ((mem_ryWires_iff q).mpr (Or.inl hq)))).trans hrv.1),
           (pullIn_regValue_Y _).symm.trans ((regValue_congr _ _ _ (fun q hq => hry q ((mem_ryWires_iff q).mpr (Or.inr hq)))).trans hrv.2)⟩
  have hcl5 : ∀ q ∈ StairSchedule.exclusiveRoles.drop 14 ++
      OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 1, (pullIn r5).basis q = false := by
    intro q hq
    have hq13 : q ∈ StairSchedule.exclusiveRoles.drop 13 ++ hostPlan.group true 13 85 5 := by
      rcases List.mem_append.mp hq with hr | hh
      · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (by decide : 13 ≤ 14)).subset hr)
      · exact List.mem_append_right _ (hostPlan1542_group_sub true 13 85 5 (by decide) q (by simpa [OddFullPass.P1LifeLoan.hostPlan1542] using hh))
    have hnot : q ∉ ryWires := by
      rcases List.mem_append.mp hq with hr | hh
      · exact exclusiveRoles_not_ryWires q (List.mem_of_mem_drop hr)
      · exact hostPlan1542_group_notRY true 13 85 1 (by decide) q hh
    have h1 := (pullIn_agreeRY hrel5.1).2 q hnot
    have h2 := groupsBefore_eps 5 13 85 5 (by simp) tStd ⟨F⟩ u5 (lowMap q) (List.mem_map.mpr ⟨q, hq13, rfl⟩)
    exact h1.trans ((pullIn_basis_b1 (run (cut eps 5) u5 tStd) q).trans
      ((congrArg (fun z => (run (cut eps 5) u5 tStd).basis z) (lowMap_eq_fieldPlace q).symm).trans h2))
  obtain ⟨X86, Y86, r6, s86, hy6, hcf86, hag6, hR6, hY6, hcl6⟩ :=
    odd_hostedGroup_step_sub_true 85 (by decide) (by decide) origin ctx en X85 Y85 r5 s85 m85
      hcf85 hag_r5 (hrel5.2.1 X85 hb5_vals.1) (hrel5.2.2 Y85 hb5_vals.2) hcl5
  have h85_hp : OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 1 = OddFullPass.P1LifeLoan.hostPlan1542.group true 14 86 1 := rfl
  have h86_hp : OddFullPass.P1LifeLoan.hostPlan1542.group true 14 86 1 = OddFullPass.P1LifeLoan.hostPlan1542.group true 14 87 1 := rfl
  obtain ⟨X87, Y87, r7, s87, hy7, hcf87, hag7, hR7, hY7, hcl7⟩ :=
    odd_hostedGroup_step_sub_true 86 (by decide) (by decide) origin ctx en X86 Y86 r6 s86 m86
      hcf86 hag6 hR6 hY6 (h85_hp ▸ hcl6)
  obtain ⟨X88, Y88, r8, s88, hy8, hcf88, hag8, _, _, hcl8⟩ :=
    odd_hostedGroup_step_sub_true 87 (by decide) (by decide) origin ctx en X87 Y87 r7 s87 m87
      hcf87 hag7 hR7 hY7 (h86_hp ▸ hcl7)
  have hy_pre86 : y_pre86 = pullIn r6 := by
    rw [hy6, hm', run_append]
    exact congrArg (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 85 1) m85)
      (pullIn_liftF (StairSchedule.forwardSegment StairConcreteAssembly.checkpointPrimitives 87 62 425 450) mSeg r).symm
  have hy_87 : run pkt86 m86 y_pre86 = pullIn r7 := by rw [hy_pre86, ← hy7]
  have hy_88 : run pkt87 m87 (run pkt86 m86 y_pre86) = pullIn r8 := by rw [hy_87, ← hy8]
  have h1609_in : (1609 : Wire) ∈ OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 1 := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  have hd15_86 : run pkt86_15 m86 y_pre86 = run pkt86 m86 y_pre86 := by
    rw [hy_pre86]
    exact pkt_d15_eq_d14 true 86 (by decide) (by decide) origin ctx en X86 Y86 r6 s86 m86 hcf86 hag6 hR6 hY6 (h85_hp ▸ hcl6)
  have hd15_87 : run pkt87_15 m87 (run pkt86_15 m86 y_pre86) = run pkt87 m87 (run pkt86 m86 y_pre86) := by
    rw [hd15_86, hy_87]
    exact pkt_d15_eq_d14 true 87 (by decide) (by decide) origin ctx en X87 Y87 r7 s87 m87 hcf87 hag7 hR7 hY7 (h86_hp ▸ hcl7)
  refine ⟨origin, ctx, en, tr, X86, Y86, s86, X87, Y87, s87, X88, Y88, s88, hcf86, hcf87, hcf88,
    ?_, ?_, ?_, ?_, ?_, ?_, hd15_86, hd15_87⟩
  · intro q h1 h2 h3; rw [hy_pre86]; exact hag6 q h1 h2 h3
  · intro q h1 h2 h3; rw [hy_87]; exact hag7 q h1 h2 h3
  · intro q h1 h2 h3; rw [hy_88]; exact hag8 q h1 h2 h3
  · rw [hy_pre86]; exact hcl6 1609 (List.mem_append_right _ h1609_in)
  · rw [hy_87]; exact hcl7 1609 (List.mem_append_right _ (h85_hp ▸ h1609_in))
  · rw [hy_88]; exact hcl8 1609 (List.mem_append_right _ (h86_hp ▸ h85_hp ▸ h1609_in))

/-- Exposed cut-19 `OddRel` for canonical multiplication (`stockOddMulPrefix21` minus row 0, with `SXN` and `hostPlan1542`). -/
def mulPrefix19 : Program :=
  ((((((((StairField2V3Replay.exitReferenceOpening ++ StairSchedule.paritySetup ++
    StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram) ++
    liftF (OddFullPass.HalfConvertOdd.center760OddLoan ++ HalfFieldOB5.copyN ++
      renameProgram (OB5.sig 511) OddFullPass.InverseTailCOdd.endPacket760OddLoan44)) ++
    renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 44 100 2)) ++
    WindowSignBracket.SXN) ++
    liftF (StairSchedule.reverseLast StairConcreteAssembly.checkpointPrimitives)) ++
    liftF (PackCutOddExit.cutRowOddPk 22 12 490 500 42 98 1)) ++
    liftF (PackCutOddExit.cutRowOddPk 32 22 480 490 37 96 1)) ++
    liftF (PackCutOddExit.cutRowOddPk 47 32 465 480 31 93 2)) ++
    liftF (PackCutOddExit.cutRowOddPk 62 47 450 465 23 90 2)

def mulPrefix19NC : Program :=
  ((((((((StairField2V3Replay.exitReferenceOpening ++ StairSchedule.paritySetup ++
    StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram) ++
    liftF (HalfFieldOB5.copyN ++
      renameProgram (OB5.sig 511) OddFullPass.InverseTailCOdd.endPacket760OddLoan44)) ++
    renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 44 100 2)) ++
    WindowSignBracket.SXN) ++
    liftF (StairSchedule.reverseLast StairConcreteAssembly.checkpointPrimitives)) ++
    liftF (PackCutOddExit.cutRowOddPk 22 12 490 500 42 98 1)) ++
    liftF (PackCutOddExit.cutRowOddPk 32 22 480 490 37 96 1)) ++
    liftF (PackCutOddExit.cutRowOddPk 47 32 465 480 31 93 2)) ++
    liftF (PackCutOddExit.cutRowOddPk 62 47 450 465 23 90 2)

theorem stockOddMul_cut19_rel (k : Nat) {s : State} (F : ExitFrame k s) (m : List Bool) :
    ∃ u19, OddRel P1Life.oddWord P1Life.oddWord (run mulPrefix19 m s) (run (cut (xps k) 19) u19 s) := by
  -- Define `MulCut j a b := (∃ u, b = run (cut (xps k) j) u s) ∧ OddRel oddWord oddWord a b`
  let MulCut (j : Nat) (a b : State) : Prop :=
    (∃ u, b = run (cut (xps k) j) u s) ∧ OddRel P1Life.oddWord P1Life.oddWord a b
  have step_disj (j : Nat) (hj : j < 25) (P : Program) (hP : ((xps k)[j]'(xL k j hj)).L = P)
      (hnot : ∀ q ∈ wires P, q ∉ ryWires) :
      ∀ a b m', MulCut j a b → MulCut (j + 1) (run P m' a) (run P m' b) := by
    rintro a b m' ⟨⟨u, rfl⟩, hrel⟩
    refine ⟨⟨WindowFieldJourney.joinTapes (cut (xps k) j) u m', ?_⟩, oddRel_disjoint P hnot hrel m'⟩
    rw [cut_succ (xps k) j (xL k j hj), hP, WindowFieldJourney.joined]
  have step_grp (j B def_ start len : Nat) (hj : j < 25)
      (hL : ((xps k)[j]'(xL k j hj)).L = grpFL StairConcrete.bestLoans def_ start len)
      (hB : B = 0 ∨ B ∈ budgets) (hstartB : B ≠ 0 → start + len ≤ startFor B / 5)
      (hd : def_ ≤ 43) (hdef0 : def_ ≠ 0) (h1 : 1 ≤ start) (hb : start + len ≤ 102)
      (hmem : (j, def_, start, len) ∈ [(7, 43, 100, 2), (11, 41, 98, 2), (13, 36, 96, 2),
          (15, 30, 93, 3), (17, 22, 90, 3), (19, 13, 85, 5), (21, 0, 1, 84)])
      (hsched : def_ = 43 ∨ (def_, start, len) ∈ [(0, 1, 84), (13, 85, 5), (22, 90, 3), (30, 93, 3),
          (36, 96, 2), (41, 98, 2)])
      (hpin : ∀ u, ∃ rec, FrameAt F.x (start + len) rec ∧ (if B = 0 then run (cut (xps k) j) u s = rec else AgreeOutside (Δv B) (run (cut (xps k) j) u s) rec)) :
      ∀ a b m', MulCut j a b →
        MulCut (j + 1)
          (run (renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false (def_ + 1) start len)) m' a)
          (run (grpFL StairConcrete.bestLoans def_ start len) m' b) := by
    rintro a b m' ⟨⟨u, rfl⟩, hrel⟩
    obtain ⟨rec, hframe, hagree⟩ := hpin u
    have hclIn : ∀ q ∈ (StairSchedule.exclusiveRoles.drop def_ ++ hostPlan.group false def_ start len).map lowMap,
        (run (cut (xps k) j) u s).basis q = false :=
      exitGroupsBefore_xps k j def_ start len hmem s ⟨F⟩ u
    have hclOut : ∀ q ∈ (StairSchedule.exclusiveRoles.drop def_).map lowMap,
        (run (liftF (renameProgram (OB5.sig 511) (StairGroups.groups false def_ start len))) m' (run (cut (xps k) j) u s)).basis q = false :=
      cleanCut_after (exitGroupsRolesAfter_xps k j def_ start len hmem)
        (by rw [cut_succ (xps k) j (xL k j hj), hL]; rfl) s ⟨F⟩ u m'
    have havoid : B ≠ 0 → ∀ q ∈ futurePayload B, q ∉ wires (renameProgram (OB5.sig 511) (Rolling1588.groups false start len)) := by
      intro hne
      rcases hB with rfl | hBm
      · exact absurd rfl hne
      · exact StairField2V3Groups.groups_avoid_payload false B hBm len start (by have := hstartB hne; omega)
    have hdef_mem : def_ ∈ ([13, 22, 30, 36, 41, 43] : List Nat) := by
      rcases hsched with rfl | hs
      · decide
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
        rcases hs with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
        · exact absurd rfl hdef0
        all_goals simp
    have hsched1542 : def_ = 43 ∨ (def_, start, len) ∈ [(13, 85, 5), (22, 90, 3), (30, 93, 3), (36, 96, 2), (41, 98, 2)] := by
      rcases hsched with rfl | hs
      · exact Or.inl rfl
      · right
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
        rcases hs with ⟨rfl, _, _⟩ | hrest
        · exact absurd rfl hdef0
        · exact hrest
    have hclIn' : ∀ q ∈ (StairSchedule.exclusiveRoles.drop (def_ + 1) ++
          OddFullPass.P1LifeLoan.hostPlan1542.group false (def_ + 1) start len).map lowMap,
        (run (cut (xps k) j) u s).basis q = false := by
      intro q hq
      apply hclIn q
      rw [List.mem_map] at hq ⊢
      obtain ⟨w, hw, rfl⟩ := hq
      refine ⟨w, ?_, rfl⟩
      rcases List.mem_append.mp hw with hr | hh
      · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (Nat.le_succ def_)).subset hr)
      · exact List.mem_append_right _ (hostPlan1542_group_sub false def_ start len hdef_mem w hh)
    have hclOut' : ∀ q ∈ (StairSchedule.exclusiveRoles.drop (def_ + 1)).map lowMap,
        (run (liftF (renameProgram (OB5.sig 511) (StairGroups.groups false def_ start len))) m' (run (cut (xps k) j) u s)).basis q = false := by
      intro q hq
      apply hclOut q
      rw [List.mem_map] at hq ⊢
      obtain ⟨w, hw, rfl⟩ := hq
      exact ⟨w, (List.drop_sublist_drop_left _ (Nat.le_succ def_)).subset hw, rfl⟩
    have hstep := odd_hostedGroup_step false (def_ + 1) def_ start len B F.x (hpOdd := OddFullPass.P1LifeLoan.hostPlan1542)
      (by omega) hd h1 hb hB havoid
      a (run (cut (xps k) j) u s) rec m' hrel hframe hagree
      hclIn' hclOut' (hostPlan1542_group_notRY false def_ start len hdef_mem)
      (hostPlan1542_group_fresh_odd false def_ start len hd h1 hb hdef_mem hsched1542)
    have hgrpFL_eq : grpFL StairConcrete.bestLoans def_ start len =
        liftF (renameProgram (OB5.sig 511) (StairGroups.groups false def_ start len)) := rfl
    rw [← hgrpFL_eq] at hstep
    refine ⟨⟨WindowFieldJourney.joinTapes (cut (xps k) j) u m', ?_⟩, hstep⟩
    rw [cut_succ (xps k) j (xL k j hj), hL, WindowFieldJourney.joined]
  -- Pieces 0–6: pieces 0–3 identical on `s`, then pieces 4–6 via `mulHeadCore_step`!
  have hcut7 (m7 : List Bool) :
      let P03 := StairField2V3Replay.exitReferenceOpening ++ StairSchedule.paritySetup ++
        StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram
      let CoreOdd := liftF (OddFullPass.HalfConvertOdd.center760OddLoan ++ HalfFieldOB5.copyN ++
        renameProgram (OB5.sig 511) OddFullPass.InverseTailCOdd.endPacket760OddLoan44)
      MulCut 7 (run (P03 ++ CoreOdd) m7 s) (run (cut (xps k) 7) m7 s) := by
    intro P03 CoreOdd
    have hcut4 : cut (xps k) 4 = P03 := by
      rw [cut_succ (xps k) 3 (xL k 3 (by decide)), cut_succ (xps k) 2 (xL k 2 (by decide)),
          cut_succ (xps k) 1 (xL k 1 (by decide)), cut_succ (xps k) 0 (xL k 0 (by decide)),
          cut_zero, x0_L, x1_L, x2_L, x3_L]
      simp only [P03, List.nil_append, List.append_assoc]
    have hcut7_eq : cut (xps k) 7 = P03 ++ liftF (StairConcrete.bestLoans.center ++ HalfFieldOB5.copyN ++
        StairSchedule.placedEndPacket StairConcrete.bestLoans false 68) := by
      rw [cut_succ (xps k) 6 (xL k 6 (by decide)), cut_succ (xps k) 5 (xL k 5 (by decide)),
          cut_succ (xps k) 4 (xL k 4 (by decide)), hcut4, x4_L, x5_L, x6_L]
      simp only [liftF_append, List.append_assoc]
    let m0 := m7.take (measurementCount P03)
    let m1 := m7.drop (measurementCount P03)
    let b4 := run P03 m0 s
    let mOpen := m0.take (measurementCount StairField2V3Replay.exitReferenceOpening)
    let mRest := m0.drop (measurementCount StairField2V3Replay.exitReferenceOpening)
    have hopen : run StairField2V3Replay.exitReferenceOpening mOpen s =
        run (Rolling1588.firstPhase false) mOpen s :=
      first_phase_hosted false F.sharedNodup F.historyAbove F.x F.Y.val F.x_pos F.x_lt s mOpen F.input
    obtain ⟨orig, facts, legal, frames⟩ := Rolling1588Lifetime.first_prepared
      F.sharedNodup F.historyAbove F.selectorsAway F.x F.Y F.x_pos F.x_lt s mOpen F.input
    have ctx := Rolling1588Lifetime.prepared_context F.sharedNodup F.selectorsAway
      F.transcript F.x F.Y s orig facts legal F.selectorG_zero F.selectorS_zero
    have bits := Rolling1588Lifetime.first_clean false F.sharedNodup F.historyAbove F.x F.Y.val F.x_pos F.x_lt s mOpen F.input
    have work := Rolling1588Lifetime.first_work_zero false F.sharedNodup F.x F.Y.val s mOpen F.input
    have parity := Rolling1588Lifetime.first_parity false F.sharedNodup F.historyAbove F.x F.Y.val F.x_pos F.x_lt s mOpen F.input
    have input := frames false
    rw [lf_eq] at input bits work parity
    obtain ⟨v, hv⟩ : ∃ v : State, run (Rolling1588.firstPhase false) mOpen s = v := ⟨_, rfl⟩
    rw [hv] at input bits work parity
    have code := Rolling1588Frame.canonical_special_at orig.basis F.Y 0 v 511 (by simp) input
    have in511 : v.basis (base 511) = true :=
      (by rw [sig511_511_mul] at code; exact code : v.basis (base 511) = orig.basis (base 511)).trans
        (trace_last F.x F.x_pos F.x_lt orig.basis facts.trace)
    have in1542 : v.basis (base 1542) = false := bits _ (by simp [FrontierEntry1591Native.workSites])
    have flags := canonical_flags orig.basis ctx F.Y 0 v input
    let origin' := writeBit orig.basis (base 2400) true
    have ctx' := FrontierEntry1591.context_control_set orig.basis ctx true
    have ha' := FrontierEntry1591.source_zero_control_set orig.basis true facts.sourceZero
    have trace' : skywalkTapeControls origin' (skywalkSharedTape base) =
        SkywalkTrace.trace 512 (SkywalkRails.encode false false (F.x : Int) (p : Int)) := by
      rw [FrontierEntry1591.trace_control_set]; exact facts.trace
    have input' := Rolling1588.canonical_control_set orig.basis F.Y 0 v true input
    have en' : origin' (base 2400) = true := by simp [origin', writeBit]
    have codes := Rolling1588.canonical_prefix_codes origin' ctx' F.Y 0 (force v) input' F.x F.x_pos F.x_lt trace'
    have clean := FourScratchWindow.canonical_clean origin' ctx' ha' F.Y (force v) input' codes.1 codes.2.1
    have z768 := Rolling1588.canonical_768_zero origin' ctx' F.Y 0 (force v) input'
    have hpb_fv : ∀ q, Off q → (pullIn b4).basis q = (force v).basis q := by
      intro q hq
      have hb4_eq : b4 = run (StairSchedule.fieldRename FourScratchWindow.clearProgram)
          (mRest.drop (measurementCount (StairSchedule.paritySetup ++ StairSchedule.hostedX)))
          (run (StairSchedule.paritySetup ++ StairSchedule.hostedX)
            (mRest.take (measurementCount (StairSchedule.paritySetup ++ StairSchedule.hostedX))) v) := by
        have hsh : P03 = StairField2V3Replay.exitReferenceOpening ++
            ((StairSchedule.paritySetup ++ StairSchedule.hostedX) ++
              StairSchedule.fieldRename FourScratchWindow.clearProgram) := by
          simp only [P03, List.append_assoc]
        dsimp only [b4]; rw [hsh, run_append, run_append, hopen, hv]
      rw [hb4_eq, field_pullIn]
      exact window_agree _ (force v) _ (hosted_agree_force v flags.1 in511 flags.2 in1542 work parity _)
        clean codes.2.2 z768 q hq.1 hq.2
    have hcore := mulHeadCore_step origin' ctx' ha' en' F.Y b4 (force v) m1 input' hpb_fv
    refine ⟨⟨m7, rfl⟩, ?_⟩
    rw [hcut7_eq, run_append P03, run_append P03]
    exact hcore
  -- Pin helpers for pieces 7, 11, 13, 15, 17, 19
  have pin7 : ∀ u, ∃ rec, FrameAt F.x 102 rec ∧ (if (0 : Nat) = 0 then run (cut (xps k) 7) u s = rec else AgreeOutside (Δv 0) (run (cut (xps k) 7) u s) rec) := by
    intro u
    have hcut4 : cut (xps k) 7 = StairField2V3Replay.exitReferenceOpening ++
        ((StairSchedule.paritySetup ++ StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram) ++
          liftF (StairConcrete.bestLoans.center ++ HalfFieldOB5.copyN ++
            StairSchedule.placedEndPacket StairConcrete.bestLoans false 68)) := by
      rw [cut_succ (xps k) 6 (xL k 6 (by decide)), cut_succ (xps k) 5 (xL k 5 (by decide)),
          cut_succ (xps k) 4 (xL k 4 (by decide)), cut_succ (xps k) 3 (xL k 3 (by decide)),
          cut_succ (xps k) 2 (xL k 2 (by decide)), cut_succ (xps k) 1 (xL k 1 (by decide)),
          cut_succ (xps k) 0 (xL k 0 (by decide)), cut_zero,
          x0_L, x1_L, x2_L, x3_L, x4_L, x5_L, x6_L]
      simp only [liftF_append, List.nil_append, List.append_assoc]
    let mOpen := u.take (measurementCount StairField2V3Replay.exitReferenceOpening)
    let mTail := u.drop (measurementCount StairField2V3Replay.exitReferenceOpening)
    let mA := mTail.take (measurementCount (StairSchedule.paritySetup ++ StairSchedule.hostedX ++
        StairSchedule.fieldRename FourScratchWindow.clearProgram))
    let mB := mTail.drop (measurementCount (StairSchedule.paritySetup ++ StairSchedule.hostedX ++
        StairSchedule.fieldRename FourScratchWindow.clearProgram))
    have hopen : run StairField2V3Replay.exitReferenceOpening mOpen s =
        run (Rolling1588.firstPhase false) mOpen s :=
      first_phase_hosted false F.sharedNodup F.historyAbove F.x F.Y.val F.x_pos F.x_lt s mOpen F.input
    obtain ⟨orig, facts, legal, frames⟩ := Rolling1588Lifetime.first_prepared
      F.sharedNodup F.historyAbove F.selectorsAway F.x F.Y F.x_pos F.x_lt s mOpen F.input
    have ctx := Rolling1588Lifetime.prepared_context F.sharedNodup F.selectorsAway
      F.transcript F.x F.Y s orig facts legal F.selectorG_zero F.selectorS_zero
    have bits := Rolling1588Lifetime.first_clean false F.sharedNodup F.historyAbove F.x F.Y.val F.x_pos F.x_lt s mOpen F.input
    have work := Rolling1588Lifetime.first_work_zero false F.sharedNodup F.x F.Y.val s mOpen F.input
    have parity := Rolling1588Lifetime.first_parity false F.sharedNodup F.historyAbove F.x F.Y.val F.x_pos F.x_lt s mOpen F.input
    have input := frames false
    rw [lf_eq] at input bits work parity
    obtain ⟨v, hv⟩ : ∃ v : State, run (Rolling1588.firstPhase false) mOpen s = v := ⟨_, rfl⟩
    rw [hv] at input bits work parity
    have code := Rolling1588Frame.canonical_special_at orig.basis F.Y 0 v 511 (by simp) input
    have in511 : v.basis (base 511) = true :=
      (by rw [sig511_511_mul] at code; exact code : v.basis (base 511) = orig.basis (base 511)).trans
        (trace_last F.x F.x_pos F.x_lt orig.basis facts.trace)
    have in1542 : v.basis (base 1542) = false := bits _ (by simp [FrontierEntry1591Native.workSites])
    have flags := canonical_flags orig.basis ctx F.Y 0 v input
    let origin' := writeBit orig.basis (base 2400) true
    have ctx' := FrontierEntry1591.context_control_set orig.basis ctx true
    have ha' := FrontierEntry1591.source_zero_control_set orig.basis true facts.sourceZero
    have trace' : skywalkTapeControls origin' (skywalkSharedTape base) =
        SkywalkTrace.trace 512 (SkywalkRails.encode false false (F.x : Int) (p : Int)) := by
      rw [FrontierEntry1591.trace_control_set]; exact facts.trace
    have input' := Rolling1588.canonical_control_set orig.basis F.Y 0 v true input
    have en' : origin' (base 2400) = true := by simp [origin', writeBit]
    have codes := Rolling1588.canonical_prefix_codes origin' ctx' F.Y 0 (force v) input' F.x F.x_pos F.x_lt trace'
    have clean := FourScratchWindow.canonical_clean origin' ctx' ha' F.Y (force v) input' codes.1 codes.2.1
    have z768 := Rolling1588.canonical_768_zero origin' ctx' F.Y 0 (force v) input'
    let mC := mB.take (measurementCount StairConcrete.bestLoans.center)
    let mRest := mB.drop (measurementCount StairConcrete.bestLoans.center)
    let mCopy := mRest.take (measurementCount HalfFieldOB5.copyN)
    let mEnd := mRest.drop (measurementCount HalfFieldOB5.copyN)
    let mB' := WindowFieldJourney.joinTapes (R2SqEp760.center760 ++ HalfFieldOB5.copyN)
      (WindowFieldJourney.joinTapes R2SqEp760.center760 [] mCopy) mEnd
    obtain ⟨X', Y', hcut102⟩ := headCore_frame origin' ctx' ha' en' F.Y (force v) input' mB'
    have hcore_eq : run (StairConcrete.bestLoans.center ++ HalfFieldOB5.copyN ++
          StairSchedule.placedEndPacket StairConcrete.bestLoans false 68) mB (force v) =
        run headCore mB' (force v) := by
      have hc_eq := StairBoundaryLoan.center760Loan_run_eq origin' ctx' ha' F.Y (force v) mC [] input'
      have hcopy_f := (Rolling1588HalfFieldOB5.copy_fill ctx'.hn origin' (F.Y / 2)
        (run R2SqEp760.center760 [] (force v)) mCopy
        (R2SqEp760.center760_frame origin' ctx' ha' F.Y (force v) [] input').2).2
      have hcopyN_eq : Rolling1588HalfFieldOB5.copyN = HalfFieldOB5.copyN := rfl
      rw [hcopyN_eq] at hcopy_f
      have he_eq : StairConcrete.bestLoans.endPacket false 68 = StairEndpointLoan44.endPacket760Loan44 false := by
        simp only [StairConcrete.bestLoans, StairConcrete.endPacket, Bool.false_eq_true, if_false, if_true]
      have hctr_eq : StairConcrete.bestLoans.center = StairBoundaryLoan.center760Loan := rfl
      have hsplit_lhs : run (StairConcrete.bestLoans.center ++ HalfFieldOB5.copyN ++
            StairSchedule.placedEndPacket StairConcrete.bestLoans false 68) mB (force v) =
          run (StairSchedule.placedEndPacket StairConcrete.bestLoans false 68) mEnd
            (run HalfFieldOB5.copyN mCopy (run StairConcrete.bestLoans.center mC (force v))) := by
        rw [List.append_assoc, run_append StairConcrete.bestLoans.center, run_append HalfFieldOB5.copyN]
      have hsplit_rhs : run headCore mB' (force v) =
          run (renameProgram (OB5.sig 511) (R2SqEp760.endPacket760 false)) mEnd
            (run HalfFieldOB5.copyN mCopy (run R2SqEp760.center760 [] (force v))) := by
        simp only [headCore, mB', WindowFieldJourney.joined]
      rw [hsplit_lhs, hsplit_rhs, hctr_eq, hc_eq, StairSchedule.placedEndPacket, he_eq]
      obtain ⟨s_cp, hs_cp⟩ : ∃ st, run HalfFieldOB5.copyN mCopy (run R2SqEp760.center760 [] (force v)) = st := ⟨_, rfl⟩
      rw [hs_cp] at hcopy_f ⊢
      apply pullState_sig511_injective
      rw [run_rename (OB5.sig 511) (OB5.sig_injective 511 (by decide)),
          run_rename (OB5.sig 511) (OB5.sig_injective 511 (by decide))]
      exact StairEndpointLoan44.endPacket760Loan44_run_eq false origin' ctx' en' (F.Y / 2) (F.Y / 2) rfl _ mEnd mEnd hcopy_f
    have hsub_core : wires (StairConcrete.bestLoans.center ++ HalfFieldOB5.copyN ++
        StairSchedule.placedEndPacket StairConcrete.bestLoans false 68) ⊆ wires headCore := by
      have hctr_eq : StairConcrete.bestLoans.center = StairBoundaryLoan.center760Loan := rfl
      have h1 : wires StairConcrete.bestLoans.center ⊆ wires R2SqEp760.center760 := by
        rw [hctr_eq]; exact StairLoanConverterSupport.center760Loan_sub
      have h2 : wires (StairSchedule.placedEndPacket StairConcrete.bestLoans false 68) ⊆
          wires (renameProgram (OB5.sig 511) (R2SqEp760.endPacket760 false)) := by
        have he_eq : StairConcrete.bestLoans.endPacket false 68 = StairEndpointLoan44.endPacket760Loan44 false := by
          simp only [StairConcrete.bestLoans, StairConcrete.endPacket, Bool.false_eq_true, if_false, if_true]
        rw [StairSchedule.placedEndPacket, he_eq, renameProgram_support, renameProgram_support]
        exact Finset.image_subset_image (fun q hq => StairEndpointLoan44.endPacket760Loan44_support hq)
      simp only [headCore, wires_append]
      exact Finset.union_subset_union (Finset.union_subset_union h1 (Finset.Subset.refl _)) h2
    obtain ⟨sA, hsA⟩ : ∃ st, run (StairSchedule.paritySetup ++ StairSchedule.hostedX ++
        StairSchedule.fieldRename FourScratchWindow.clearProgram) mA v = st := ⟨_, rfl⟩
    have hrun7 : run (cut (xps k) 7) u s =
        run (liftF (StairConcrete.bestLoans.center ++ HalfFieldOB5.copyN ++
          StairSchedule.placedEndPacket StairConcrete.bestLoans false 68)) mB sA := by
      have hmO : u.take (measurementCount StairField2V3Replay.exitReferenceOpening) = mOpen := rfl
      have hmT : u.drop (measurementCount StairField2V3Replay.exitReferenceOpening) = mTail := rfl
      have hmA_eq : mTail.take (measurementCount (StairSchedule.paritySetup ++ StairSchedule.hostedX ++
          StairSchedule.fieldRename FourScratchWindow.clearProgram)) = mA := rfl
      have hmB_eq : mTail.drop (measurementCount (StairSchedule.paritySetup ++ StairSchedule.hostedX ++
          StairSchedule.fieldRename FourScratchWindow.clearProgram)) = mB := rfl
      rw [hcut4, run_append StairField2V3Replay.exitReferenceOpening, hmO, hmT, hopen, hv,
          run_append (StairSchedule.paritySetup ++ StairSchedule.hostedX ++
            StairSchedule.fieldRename FourScratchWindow.clearProgram), hmA_eq, hmB_eq, hsA]
    have hpre_ag : ∀ r, Off r → (pullIn sA).basis r = (force v).basis r := by
      intro r hr
      rw [← hsA, run_append (StairSchedule.paritySetup ++ StairSchedule.hostedX), field_pullIn]
      exact window_agree _ (force v) _ (hosted_agree_force v flags.1 in511 flags.2 in1542 work parity _)
        clean codes.2.2 z768 r hr.1 hr.2
    have hloc := local_eq_of_sub₂ _ _ hsub_core (pullIn sA) (force v) mB mB'
      (fun r hr => hpre_ag r (headCore_off r hr)) hcore_eq
    refine ⟨run (cut (xps k) 7) u s, ?_, by simp only [if_true]⟩
    refine ⟨origin', X', Y', run headCore mB' (force v), ctx', en',
      ⟨F.x_pos, F.x_lt, trace', ctx'.legal⟩, hcut102, ?_⟩
    intro q hq
    rw [hrun7, pullIn_liftF, hloc]
    exact run_agree_offP _ headCore_off (pullIn sA) (force v) mB' hpre_ag q hq
  have pin_of_x {j B c : Nat} {Z YP : Program} (hBne : B ≠ 0) (hxcut : cut (xps k) j = StairField2V3Replay.exitReferenceOpening ++ Z)
      (hrch : ∃ Q, CRel (XPreX k F.x) (RowRelL k F.x B YP) Z Q)
      (hinv : ∀ t, ReachBy (ExitMiddleX k F.x) YP t → InvE F.x c t) :
      ∀ u, ∃ rec, FrameAt F.x c rec ∧ (if B = 0 then run (cut (xps k) j) u s = rec else AgreeOutside (Δv B) (run (cut (xps k) j) u s) rec) := by
    intro u
    rw [hxcut, run_append]
    obtain ⟨Q, hcr⟩ := hrch
    obtain ⟨_, hrel, hreach⟩ := hcr _ _ ⟨⟨s, F, rfl, _, rfl⟩, rfl⟩ _
    exact ⟨_, WindowFieldView.exitFrame c F.x _ (hinv _ hreach), by simp only [hBne, if_false]; exact hrel.1⟩
  have pin11 := pin_of_x (by decide) (xcut11 k) (rch11 k F.x (StairOpenWiring.exitPlans k F.x) StairOpenWiring.half760)
    (fun t ht => StairField2V3ExitRec.reach_head k F.x t (reachX_head StairOpenWiring.half760 k F.x t ht))
  have pin13 := pin_of_x (by decide) (xcut13 k) (rch13 k F.x (StairOpenWiring.exitPlans k F.x) StairOpenWiring.half760)
    (fun t ht => StairField2V3ExitRec.reach_YA k F.x t (reachX_A StairOpenWiring.half760 k F.x t ht))
  have pin15 := pin_of_x (by decide) (xcut15 k) (rch15 k F.x (StairOpenWiring.exitPlans k F.x) StairOpenWiring.half760)
    (fun t ht => StairField2V3ExitRec.reach_YB k F.x t (reachX_B StairOpenWiring.half760 k F.x t ht))
  have pin17 := pin_of_x (by decide) (xcut17 k) (rch17 k F.x (StairOpenWiring.exitPlans k F.x) StairOpenWiring.half760)
    (fun t ht => StairField2V3ExitRec.reach_YC k F.x t (reachX_C StairOpenWiring.half760 k F.x t ht))
  have s7 := step_grp 7 0 43 100 2 (by decide) (x7_L k) (Or.inl rfl) (fun h => absurd rfl h) (by decide) (by decide) (by decide) (by decide) (by simp) (Or.inl rfl) pin7
  have s8 := step_disj 8 (by decide) _ (x8_L k) (disjoint_ryWires_append (disjoint_ryWires_fieldRename unprefix_notRY) paritySetup_notRY)
  have s9 := step_disj 9 (by decide) _ (x9_L k) (disjoint_ryWires_append hostedX_notRY (disjoint_ryWires_fieldRename clearProgram_notRY))
  -- Cut 8: the stock state is the junction record state, whose window holds a clean canonical image.
  have xcut8 : cut (xps k) 8 = StairField2V3Replay.exitReferenceOpening ++ headEL StairConcrete.bestLoans := by
    rw [cut_succ (xps k) 7 (xL k 7 (by decide)), cut_succ (xps k) 6 (xL k 6 (by decide)),
      cut_succ (xps k) 5 (xL k 5 (by decide)), cut_succ (xps k) 4 (xL k 4 (by decide)),
      cut_succ (xps k) 3 (xL k 3 (by decide)), cut_succ (xps k) 2 (xL k 2 (by decide)),
      cut_succ (xps k) 1 (xL k 1 (by decide)), cut_succ (xps k) 0 (xL k 0 (by decide)), cut_zero,
      x0_L, x1_L, x2_L, x3_L, x4_L, x5_L, x6_L, x7_L]
    simp only [headEL, liftF_append, List.nil_append, List.append_assoc]
  have win8 : ∀ u, ∃ s1, StairField2V3Win.WinImg (run (cut (xps k) 8) u s).basis s1 := by
    intro u
    rw [xcut8, run_append]
    have hR := reachX_head StairOpenWiring.half760 k F.x _
      ⟨_, u.drop (measurementCount StairField2V3Replay.exitReferenceOpening),
        ⟨s, F, rfl, u.take (measurementCount StairField2V3Replay.exitReferenceOpening), rfl⟩, rfl⟩
    obtain ⟨hΦ, -⟩ := StairField2V3LastRecX.juncRecX k F.x _ hR
    obtain ⟨-, s1, hw, -⟩ := hΦ
    exact ⟨s1, hw⟩
  have stepSXN8 : ∀ a b m', MulCut 8 a b → ∃ b', MulCut 10 (run WindowSignBracket.SXN m' a) b' := by
    rintro a b m' ⟨⟨u, rfl⟩, hrel⟩
    obtain ⟨s1, hw⟩ := win8 u
    have hwa : StairField2V3Win.WinImg a.basis s1 :=
      ⟨hw.1, hw.2.1, fun q hq => (hrel.1.2 q (WindowSignBracket.L_notRY q hq)).trans (hw.2.2 q hq)⟩
    let k8 := measurementCount (StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.paritySetup)
    have hsplit : StairField2V3Win.SXW =
        (StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.paritySetup) ++
          (StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram) := by
      simp only [StairField2V3Win.SXW, List.append_assoc]
    rw [WindowSignBracket.sxn_eq_sxw a s1 hwa m' m', hsplit, run_append]
    exact ⟨_, s9 _ _ (m'.drop k8) (s8 _ _ (m'.take k8) ⟨⟨u, rfl⟩, hrel⟩)⟩
  have s10 := step_disj 10 (by decide) _ (x10_L k) (disjoint_ryWires_liftF reverseLast_notRY)
  have s11 := step_grp 11 12 41 98 2 (by decide) (x11_L k) (Or.inr (by decide)) (fun _ => by decide) (by decide) (by decide) (by decide) (by decide) (by simp) (Or.inr (by simp)) pin11
  have s12 := step_disj 12 (by decide) _ (x12_L k) (disjoint_ryWires_liftF reverse490_notRY)
  have s13 := step_grp 13 22 36 96 2 (by decide) (x13_L k) (Or.inr (by decide)) (fun _ => by decide) (by decide) (by decide) (by decide) (by decide) (by simp) (Or.inr (by simp)) pin13
  have s14 := step_disj 14 (by decide) _ (x14_L k) (disjoint_ryWires_liftF reverse480_notRY)
  have s15 := step_grp 15 32 30 93 3 (by decide) (x15_L k) (Or.inr (by decide)) (fun _ => by decide) (by decide) (by decide) (by decide) (by decide) (by simp) (Or.inr (by simp)) pin15
  have s16 := step_disj 16 (by decide) _ (x16_L k) (disjoint_ryWires_liftF reverse465_notRY)
  have s17 := step_grp 17 47 22 90 3 (by decide) (x17_L k) (Or.inr (by decide)) (fun _ => by decide) (by decide) (by decide) (by decide) (by decide) (by simp) (Or.inr (by simp)) pin17
  have s18 := step_disj 18 (by decide) _ (x18_L k) (disjoint_ryWires_liftF reverse450_notRY)
  have c11 : ∀ (a b : State) (m' : List Bool), MulCut 11 a b →
      ∃ b', MulCut 13 (run (liftF (PackCutOddExit.cutRowOddPk 22 12 490 500 42 98 1)) m' a) b' := by
    rintro a b m' ⟨⟨u, rfl⟩, hrel⟩
    obtain ⟨rec, hframe, hagree⟩ := pin11 u
    have hcl11 : ∀ q ∈ (StairSchedule.exclusiveRoles.drop 42 ++
          OddFullPass.P1LifeLoan.hostPlan1542.group false 42 98 (1 + 1)).map StairField13V3.lowMap,
        (run (cut (xps k) 11) u s).basis q = false := by
      intro q hq
      apply exitGroupsBefore_xps k 11 41 98 (1 + 1) (by simp) s ⟨F⟩ u q
      rw [List.mem_map] at hq ⊢
      obtain ⟨w, hw, rfl⟩ := hq
      refine ⟨w, ?_, rfl⟩
      rcases List.mem_append.mp hw with hr | hh
      · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (by decide : 41 ≤ 42)).subset hr)
      · exact List.mem_append_right _ (hostPlan1542_group_sub false 41 98 (1 + 1) (by decide) w hh)
    have hrh11 : ∀ i, History5.historyMap (PackCutExitRows.segW 490) (5 * 98) i ∉
        StairSchedule.exclusiveRoles.drop 42 ++ OddFullPass.P1LifeLoan.hostPlan1542.group false 42 98 (1 + 1) := by
      intro i hm
      apply PackCutExitInst.rh4 i
      rcases List.mem_append.mp hm with hr | hh
      · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (by decide : 41 ≤ 42)).subset hr)
      · exact List.mem_append_right _ (hostPlan1542_group_sub false 41 98 (1 + 1) (by decide) _ hh)
    obtain ⟨m2, heq⟩ := PackCutOddExit.oddCutRow_runeq 42 98 1 12 F.x (by decide) (by decide)
      (by decide) (Or.inr (by decide))
      (fun _ => StairField2V3Groups.groups_avoid_payload false 12 (by decide) (1 + 1) 98 (by decide))
      a (run (cut (xps k) 11) u s) rec hrel hframe hagree
      hcl11
      (hostPlan1542_group_notRY false 41 98 (1 + 1) (by decide))
      (History5.historyMap (PackCutExitRows.segW 490) (5 * 98)) PackCutExitRows.inj4 PackCutExitInst.sig4
      hrh11 PackCutExitInst.off4 (fun i _ => PackCutExitInst.fp4 i) (by decide +kernel)
      PackCutExitInst.rs4 PackCutExitInst.fix4
      _ _ _ PackCutExitRows.seg4 PackCutExitRows.mid4 PackCutOddExit.hep4_1542 m'
    have hseg' : StairField2V3Entry.liftF (StairSchedule.reverseSegment StairConcreteAssembly.checkpointPrimitives 22 12 490 500) =
        StairField2V3ExitPlan.rseg cp 22 12 490 500 := rfl
    have heq' : run (liftF (PackCutOddExit.cutRowOddPk 22 12 490 500 42 98 1)) m' a = _ := heq
    rw [heq', hseg', run_append]
    exact ⟨_, s12 _ _ _ (s11 _ _ _ ⟨⟨u, rfl⟩, hrel⟩)⟩
  have c13 : ∀ (a b : State) (m' : List Bool), MulCut 13 a b →
      ∃ b', MulCut 15 (run (liftF (PackCutOddExit.cutRowOddPk 32 22 480 490 37 96 1)) m' a) b' := by
    rintro a b m' ⟨⟨u, rfl⟩, hrel⟩
    obtain ⟨rec, hframe, hagree⟩ := pin13 u
    have hcl13 : ∀ q ∈ (StairSchedule.exclusiveRoles.drop 37 ++
          OddFullPass.P1LifeLoan.hostPlan1542.group false 37 96 (1 + 1)).map StairField13V3.lowMap,
        (run (cut (xps k) 13) u s).basis q = false := by
      intro q hq
      apply exitGroupsBefore_xps k 13 36 96 (1 + 1) (by simp) s ⟨F⟩ u q
      rw [List.mem_map] at hq ⊢
      obtain ⟨w, hw, rfl⟩ := hq
      refine ⟨w, ?_, rfl⟩
      rcases List.mem_append.mp hw with hr | hh
      · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (by decide : 36 ≤ 37)).subset hr)
      · exact List.mem_append_right _ (hostPlan1542_group_sub false 36 96 (1 + 1) (by decide) w hh)
    have hrh13 : ∀ i, History5.historyMap (PackCutExitRows.segW 480) (5 * 96) i ∉
        StairSchedule.exclusiveRoles.drop 37 ++ OddFullPass.P1LifeLoan.hostPlan1542.group false 37 96 (1 + 1) := by
      intro i hm
      apply PackCutExitInst.rh3 i
      rcases List.mem_append.mp hm with hr | hh
      · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (by decide : 36 ≤ 37)).subset hr)
      · exact List.mem_append_right _ (hostPlan1542_group_sub false 36 96 (1 + 1) (by decide) _ hh)
    obtain ⟨m2, heq⟩ := PackCutOddExit.oddCutRow_runeq 37 96 1 22 F.x (by decide) (by decide)
      (by decide) (Or.inr (by decide))
      (fun _ => StairField2V3Groups.groups_avoid_payload false 22 (by decide) (1 + 1) 96 (by decide))
      a (run (cut (xps k) 13) u s) rec hrel hframe hagree
      hcl13
      (hostPlan1542_group_notRY false 36 96 (1 + 1) (by decide))
      (History5.historyMap (PackCutExitRows.segW 480) (5 * 96)) PackCutExitRows.inj3 PackCutExitInst.sig3
      hrh13 PackCutExitInst.off3 (fun i _ => PackCutExitInst.fp3 i) (by decide +kernel)
      PackCutExitInst.rs3 PackCutExitInst.fix3
      _ _ _ PackCutExitRows.seg3 PackCutExitRows.mid3 PackCutOddExit.hep3_1542 m'
    have hseg' : StairField2V3Entry.liftF (StairSchedule.reverseSegment StairConcreteAssembly.checkpointPrimitives 32 22 480 490) =
        StairField2V3ExitPlan.rseg cp 32 22 480 490 := rfl
    have heq' : run (liftF (PackCutOddExit.cutRowOddPk 32 22 480 490 37 96 1)) m' a = _ := heq
    rw [heq', hseg', run_append]
    exact ⟨_, s14 _ _ _ (s13 _ _ _ ⟨⟨u, rfl⟩, hrel⟩)⟩
  have c15 : ∀ (a b : State) (m' : List Bool), MulCut 15 a b →
      ∃ b', MulCut 17 (run (liftF (PackCutOddExit.cutRowOddPk 47 32 465 480 31 93 2)) m' a) b' := by
    rintro a b m' ⟨⟨u, rfl⟩, hrel⟩
    obtain ⟨rec, hframe, hagree⟩ := pin15 u
    have hcl15 : ∀ q ∈ (StairSchedule.exclusiveRoles.drop 31 ++
          OddFullPass.P1LifeLoan.hostPlan1542.group false 31 93 (2 + 1)).map StairField13V3.lowMap,
        (run (cut (xps k) 15) u s).basis q = false := by
      intro q hq
      apply exitGroupsBefore_xps k 15 30 93 (2 + 1) (by simp) s ⟨F⟩ u q
      rw [List.mem_map] at hq ⊢
      obtain ⟨w, hw, rfl⟩ := hq
      refine ⟨w, ?_, rfl⟩
      rcases List.mem_append.mp hw with hr | hh
      · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (by decide : 30 ≤ 31)).subset hr)
      · exact List.mem_append_right _ (hostPlan1542_group_sub false 30 93 (2 + 1) (by decide) w hh)
    have hrh15 : ∀ i, History5.historyMap (PackCutExitRows.segW 465) (5 * 93) i ∉
        StairSchedule.exclusiveRoles.drop 31 ++ OddFullPass.P1LifeLoan.hostPlan1542.group false 31 93 (2 + 1) := by
      intro i hm
      apply PackCutExitInst.rh2 i
      rcases List.mem_append.mp hm with hr | hh
      · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (by decide : 30 ≤ 31)).subset hr)
      · exact List.mem_append_right _ (hostPlan1542_group_sub false 30 93 (2 + 1) (by decide) _ hh)
    obtain ⟨m2, heq⟩ := PackCutOddExit.oddCutRow_runeq 31 93 2 32 F.x (by decide) (by decide)
      (by decide) (Or.inr (by decide))
      (fun _ => StairField2V3Groups.groups_avoid_payload false 32 (by decide) (2 + 1) 93 (by decide))
      a (run (cut (xps k) 15) u s) rec hrel hframe hagree
      hcl15
      (hostPlan1542_group_notRY false 30 93 (2 + 1) (by decide))
      (History5.historyMap (PackCutExitRows.segW 465) (5 * 93)) PackCutExitRows.inj2 PackCutExitInst.sig2
      hrh15 PackCutExitInst.off2 (fun i _ => PackCutExitInst.fp2 i) (by decide +kernel)
      PackCutExitInst.rs2 PackCutExitInst.fix2
      _ _ _ PackCutExitRows.seg2 PackCutExitRows.mid2 PackCutOddExit.hep2_1542 m'
    have hseg' : StairField2V3Entry.liftF (StairSchedule.reverseSegment StairConcreteAssembly.checkpointPrimitives 47 32 465 480) =
        StairField2V3ExitPlan.rseg cp 47 32 465 480 := rfl
    have heq' : run (liftF (PackCutOddExit.cutRowOddPk 47 32 465 480 31 93 2)) m' a = _ := heq
    rw [heq', hseg', run_append]
    exact ⟨_, s16 _ _ _ (s15 _ _ _ ⟨⟨u, rfl⟩, hrel⟩)⟩
  have c17 : ∀ (a b : State) (m' : List Bool), MulCut 17 a b →
      ∃ b', MulCut 19 (run (liftF (PackCutOddExit.cutRowOddPk 62 47 450 465 23 90 2)) m' a) b' := by
    rintro a b m' ⟨⟨u, rfl⟩, hrel⟩
    obtain ⟨rec, hframe, hagree⟩ := pin17 u
    have hcl17 : ∀ q ∈ (StairSchedule.exclusiveRoles.drop 23 ++
          OddFullPass.P1LifeLoan.hostPlan1542.group false 23 90 (2 + 1)).map StairField13V3.lowMap,
        (run (cut (xps k) 17) u s).basis q = false := by
      intro q hq
      apply exitGroupsBefore_xps k 17 22 90 (2 + 1) (by simp) s ⟨F⟩ u q
      rw [List.mem_map] at hq ⊢
      obtain ⟨w, hw, rfl⟩ := hq
      refine ⟨w, ?_, rfl⟩
      rcases List.mem_append.mp hw with hr | hh
      · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (by decide : 22 ≤ 23)).subset hr)
      · exact List.mem_append_right _ (hostPlan1542_group_sub false 22 90 (2 + 1) (by decide) w hh)
    have hrh17 : ∀ i, History5.historyMap (PackCutExitRows.segW 450) (5 * 90) i ∉
        StairSchedule.exclusiveRoles.drop 23 ++ OddFullPass.P1LifeLoan.hostPlan1542.group false 23 90 (2 + 1) := by
      intro i hm
      apply PackCutExitInst.rh1 i
      rcases List.mem_append.mp hm with hr | hh
      · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (by decide : 22 ≤ 23)).subset hr)
      · exact List.mem_append_right _ (hostPlan1542_group_sub false 22 90 (2 + 1) (by decide) _ hh)
    obtain ⟨m2, heq⟩ := PackCutOddExit.oddCutRow_runeq 23 90 2 47 F.x (by decide) (by decide)
      (by decide) (Or.inr (by decide))
      (fun _ => StairField2V3Groups.groups_avoid_payload false 47 (by decide) (2 + 1) 90 (by decide))
      a (run (cut (xps k) 17) u s) rec hrel hframe hagree
      hcl17
      (hostPlan1542_group_notRY false 22 90 (2 + 1) (by decide))
      (History5.historyMap (PackCutExitRows.segW 450) (5 * 90)) PackCutExitRows.inj1 PackCutExitInst.sig1
      hrh17 PackCutExitInst.off1 (fun i _ => PackCutExitInst.fp1 i) (by decide +kernel)
      PackCutExitInst.rs1 PackCutExitInst.fix1
      _ _ _ PackCutExitRows.seg1 PackCutExitRows.mid1 PackCutOddExit.hep1_1542 m'
    have hseg' : StairField2V3Entry.liftF (StairSchedule.reverseSegment StairConcreteAssembly.checkpointPrimitives 62 47 450 465) =
        StairField2V3ExitPlan.rseg cp 62 47 450 465 := rfl
    have heq' : run (liftF (PackCutOddExit.cutRowOddPk 62 47 450 465 23 90 2)) m' a = _ := heq
    rw [heq', hseg', run_append]
    exact ⟨_, s18 _ _ _ (s17 _ _ _ ⟨⟨u, rfl⟩, hrel⟩)⟩
  have hchain19p (s7_ : State) (m7 mSXN m10 m11 m13 m15 m17 : List Bool)
      (h7 : ∃ b7, MulCut 7 s7_ b7) :
      ∃ b19, MulCut 19
        (run (liftF (PackCutOddExit.cutRowOddPk 62 47 450 465 23 90 2)) m17
        (run (liftF (PackCutOddExit.cutRowOddPk 47 32 465 480 31 93 2)) m15
        (run (liftF (PackCutOddExit.cutRowOddPk 32 22 480 490 37 96 1)) m13
        (run (liftF (PackCutOddExit.cutRowOddPk 22 12 490 500 42 98 1)) m11
        (run (liftF (StairSchedule.reverseLast StairConcreteAssembly.checkpointPrimitives)) m10
        (run WindowSignBracket.SXN mSXN
        (run (renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 44 100 2)) m7 s7_))))))) b19 := by
    obtain ⟨b7, d7⟩ := h7
    have d8 := s7 _ _ m7 d7
    obtain ⟨b10, d10⟩ := stepSXN8 _ _ mSXN d8
    have d11 := s10 _ _ m10 d10
    obtain ⟨b13, d13⟩ := c11 _ _ m11 d11
    obtain ⟨b15, d15⟩ := c13 _ _ m13 d13
    obtain ⟨b17, d17⟩ := c15 _ _ m15 d15
    exact c17 _ _ m17 d17
  unfold mulPrefix19
  rw [run_append _ (liftF (PackCutOddExit.cutRowOddPk 62 47 450 465 23 90 2)),
      run_append _ (liftF (PackCutOddExit.cutRowOddPk 47 32 465 480 31 93 2)),
      run_append _ (liftF (PackCutOddExit.cutRowOddPk 32 22 480 490 37 96 1)),
      run_append _ (liftF (PackCutOddExit.cutRowOddPk 22 12 490 500 42 98 1)),
      run_append _ (liftF (StairSchedule.reverseLast StairConcreteAssembly.checkpointPrimitives)),
      run_append _ WindowSignBracket.SXN,
      run_append _ (renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 44 100 2))]
  obtain ⟨_, ⟨u19, rfl⟩, hrel19⟩ := hchain19p _ _ _ _ _ _ _ _ ⟨_, hcut7 _⟩
  exact ⟨u19, hrel19⟩

/-- Cut-19 `OddRel` for the NC multiplication prefix on odd-word input `t` (3-line corollary of `stockOddMul_cut19_rel` via `mulCenter_absorb`!). -/
theorem stockOddMulNC_cut19_rel (k : Nat) {s t : State} (F : ExitFrame k s)
    (hag : AgreeOutsideR t s) (hval : regValue fieldR t.basis = P1Life.oddWord (F.Y / 2)) (m : List Bool) :
    ∃ u19, OddRel P1Life.oddWord P1Life.oddWord (run mulPrefix19NC m t) (run (cut (xps k) 19) u19 s) := by
  let R19 := liftF (HalfFieldOB5.copyN ++
      renameProgram (OB5.sig 511) OddFullPass.InverseTailCOdd.endPacket760OddLoan44) ++
    renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 44 100 2) ++
    WindowSignBracket.SXN ++
    liftF (StairSchedule.reverseLast StairConcreteAssembly.checkpointPrimitives) ++
    liftF (PackCutOddExit.cutRowOddPk 22 12 490 500 42 98 1) ++
    liftF (PackCutOddExit.cutRowOddPk 32 22 480 490 37 96 1) ++
    liftF (PackCutOddExit.cutRowOddPk 47 32 465 480 31 93 2) ++
    liftF (PackCutOddExit.cutRowOddPk 62 47 450 465 23 90 2)
  have h19 : mulPrefix19 = mulP03 ++ (liftF OddFullPass.HalfConvertOdd.center760OddLoan ++ R19) := by
    simp only [mulPrefix19, mulP03, R19, liftF_append, List.append_assoc]
  have h19nc : mulPrefix19NC = mulP03 ++ R19 := by
    simp only [mulPrefix19NC, mulP03, R19, liftF_append, List.append_assoc]
  let m' := WindowFieldJourney.joinTapes mulP03 (m.take (measurementCount mulP03))
    (WindowFieldJourney.joinTapes (liftF OddFullPass.HalfConvertOdd.center760OddLoan) []
      (m.drop (measurementCount mulP03)))
  have heq : run mulPrefix19NC m t = run mulPrefix19 m' s := by
    rw [h19, h19nc, WindowFieldJourney.joined, WindowFieldJourney.joined, run_append]
    obtain ⟨origin, ctx, ha, s_rec, hrec, hpb⟩ := cut4_record k F (m.take (measurementCount mulP03))
    have ag := mulP03_agree k F hag (m.take (measurementCount mulP03))
    exact congrArg (run R19 (m.drop (measurementCount mulP03)))
      (mulCenter_absorb origin ctx ha F.Y _ s_rec hrec hpb _ ag.1 (ag.2.trans hval) []).symm
  rw [heq]
  exact stockOddMul_cut19_rel k F m'

private theorem grpF_agree_off_b1 (j n : Nat) (hj : 1 ≤ j) (hb : j + n ≤ 102)
    (m : List Bool) (rec s : State) (hag : ∀ q, Off q → (pullIn rec).basis q = s.basis q)
    (q : Wire) (hq : Off q) :
    (pullIn (run (StairField2V3ExitPlan.grpF j n) m rec)).basis q =
      (run (renameProgram (OB5.sig 511) (Rolling1588.groups false j n)) m s).basis q := by
  unfold StairField2V3ExitPlan.grpF
  rw [pullIn_liftF (renameProgram (OB5.sig 511) (Rolling1588.groups false j n)) m rec]
  have hoff := StairField2V3ExitRec.groupsF_off j n hj hb
  by_cases hw : q ∈ wires (renameProgram (OB5.sig 511) (Rolling1588.groups false j n))
  · exact (Arithmetic.run_local_increment _ (pullIn rec) s m (fun z hz => hag z (hoff z hz))).2 q hw
  · rw [run_preserves_outside _ m (pullIn rec) q hw, run_preserves_outside _ m s q hw]
    exact hag q hq

/-- Pin `CutFrame 88, 87, 86`, clean wire `1609`, literal `d = 15 == d = 14` packet equality,
    AND the synthetic `Decoded 87` pre-state `u_z` at cut 19 on multiplication! -/
private theorem zeroHigh_run_comm (P : Program) (hlow : ∀ q ∈ wires P, q < base 4000) (m : List Bool) (s : State) :
    StairField2V3SegSpec.zeroHigh (run P m s) = run P m (StairField2V3SegSpec.zeroHigh s) := by
  have hred := StairField2V3SegSpec.low_reduce P hlow m s
  have hloc := Arithmetic.run_local_increment P s (StairField2V3SegSpec.zeroHigh s) m (fun q hq => by
    simp [StairField2V3SegSpec.zeroHigh, Nat.not_le.mpr (hlow q hq)])
  apply State.extensionality
  · have hp := hloc.1
    change ((run P m s).phase ^^ s.phase) = ((run P m (StairField2V3SegSpec.zeroHigh s)).phase ^^ s.phase) at hp
    change (run P m s).phase = (run P m (StairField2V3SegSpec.zeroHigh s)).phase
    cases h1 : (run P m s).phase <;> cases h2 : (run P m (StairField2V3SegSpec.zeroHigh s)).phase <;> cases h3 : s.phase <;> simp_all
  · funext q
    by_cases hhi : base 4000 ≤ q
    · rw [run_preserves_outside P m _ q (fun u => absurd (hlow q u) (Nat.not_lt.mpr hhi))]
      simp [StairField2V3SegSpec.zeroHigh, hhi]
    · simp only [StairField2V3SegSpec.zeroHigh, if_neg hhi]; exact hred.2.1 q (Nat.not_le.mp hhi)

theorem mul_cut19_field86_pin (k : Nat) {s : State} (F : ExitFrame k s) (r : State)
    (u19 : List Bool)
    (hrel19 : OddRel P1Life.oddWord P1Life.oddWord r (run (cut (xps k) 19) u19 s))
    (m88 m87 m86 mAhHead mD26 : List Bool) :
    let w := StairPhysicalPrimitives.midSegmentMap 87
    let Fh := History5.historyMap w 425
    let pkt88_f := OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2
    let pkt87_f := OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1
    let pkt86_f := OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1
    let pkt87_15 := OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 87 1
    let pkt86_15 := OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 86 1
    let y88 := run pkt88_f m88 (pullIn r)
    let y87 := run pkt87_f m87 y88
    let y86 := run pkt86_f m86 y87
    let y_mid := run (PackCutOddExit.AhOdd 14 85 0 ++ (PackCutExitRows.headX 62 450 ++ StairReplay.movedReverse w 441 9) ++
      renameProgram (MeasuredCodec5.label Fh) PackCutExit.D26)
      (FlagEntry.pfx (measurementCount (PackCutOddExit.AhOdd 14 85 0 ++ (PackCutExitRows.headX 62 450 ++ StairReplay.movedReverse w 441 9))) mAhHead ++ mD26) y86
    let P_stk := checkpointPrimitives.tickForward 425 ++ StairReplay.movedForward w 426 4 ++
      TickRanges.tick w 430 ++ StairReplay.movedForward w 431 9 ++
      (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440)
    let R_stk := Rolling1588.Integer.unpackFirst w true 440 ++ W.ReverseCarry.compactReceiverTick w 440 ++
      StairReplay.movedReverse w 431 9 ++ W.ReverseCarry.compactReceiverTick w 430 ++
      StairReplay.movedReverse w 426 4 ++ checkpointPrimitives.tickReverse 425
    ∃ (origin : BasisState) (ctx : FrontierReplay1591.Context origin) (en : origin (base 2400) = true)
      (tr : TraceOK F.x origin)
      (X88 Y88 : Fp) (s88 : State) (X87 Y87 : Fp) (s87 : State) (X86 Y86 : Fp) (s86 : State),
      Rolling1588.CutFrame 88 origin X88 Y88 (pullState (OB5.sig 511) s88) ∧
      Rolling1588.CutFrame 87 origin X87 Y87 (pullState (OB5.sig 511) s87) ∧
      Rolling1588.CutFrame 86 origin X86 Y86 (pullState (OB5.sig 511) s86) ∧
      (∀ q, Off q → q ∉ futurePayload 62 → q ∉ ryWires → y88.basis q = s88.basis q) ∧
      (∀ q, Off q → q ∉ futurePayload 62 → q ∉ ryWires → y87.basis q = s87.basis q) ∧
      (∀ q, Off q → q ∉ futurePayload 62 → q ∉ ryWires → y86.basis q = s86.basis q) ∧
      y88.basis 1609 = false ∧
      y87.basis 1609 = false ∧
      y86.basis 1609 = false ∧
      run pkt87_15 m87 y88 = y87 ∧
      run pkt86_15 m86 (run pkt87_15 m87 y88) = y86 ∧
      (∃ u_z : State, StairFirstTickV3.Decoded 87 F.x p u_z.basis ∧
        (∀ q ∈ (List.range 35).map (fun i => ArchiveSeg87.rawPortsList.getD (122 + i) 0), u_z.basis q = false) ∧
        run P_stk [] u_z = StairField2V3SegSpec.zeroHigh y_mid ∧
        run R_stk [] (StairField2V3SegSpec.zeroHigh y_mid) = u_z) := by
  intro w Fh pkt88_f pkt87_f pkt86_f pkt87_15 pkt86_15 y88 y87 y86 y_mid P_stk R_stk
  obtain ⟨Q19, hcr19⟩ := rch19 k F.x (StairOpenWiring.exitPlans k F.x) StairOpenWiring.half760
  have hx19 := xcut19 k
  let s_open := run StairField2V3Replay.exitReferenceOpening (u19.take (measurementCount StairField2V3Replay.exitReferenceOpening)) s
  obtain ⟨w19, hrr19, hreach19⟩ := hcr19 s_open s_open ⟨⟨s, F, rfl, u19.take (measurementCount StairField2V3Replay.exitReferenceOpening), rfl⟩, rfl⟩ (u19.drop (measurementCount StairField2V3Replay.exitReferenceOpening))
  let rec19 := run Q19 w19 s_open
  have hinv19 := StairField2V3ExitRec.reach_YD k F.x rec19 (reachX_D StairOpenWiring.half760 k F.x rec19 hreach19)
  have hfr90 : FrameAt F.x 90 rec19 := WindowFieldView.exitFrame 90 F.x rec19 hinv19
  obtain ⟨origin, X90, Y90, s90, ctx, en, tr, hcf90, hag_rec⟩ := hfr90
  have hag_r19 : ∀ q, Off q → q ∉ futurePayload 62 → q ∉ ryWires → (pullIn r).basis q = s90.basis q := by
    intro q hoff hnf hry
    have h1 := (pullIn_agreeRY hrel19.1).2 q hry
    have h2 : (pullIn (run (cut (xps k) 19) u19 s)).basis q = (pullIn rec19).basis q := by
      rw [hx19, run_append, pullIn_basis_b1, pullIn_basis_b1]
      apply hrr19.1.2
      intro hm; simp only [Δv, List.mem_toFinset, List.mem_map] at hm; obtain ⟨z, hz, eq⟩ := hm
      have : z = q := by have := congrArg fieldPlaceInv eq; rwa [inv_fieldPlace, inv_fieldPlace] at this
      exact hnf (this ▸ hz)
    exact h1.trans (h2.trans (hag_rec q hoff))
  have hb19_vals : regValue fieldR (run (cut (xps k) 19) u19 s).basis = centerWord X90 ∧
      regValue fieldY (run (cut (xps k) 19) u19 s).basis = centerWord Y90 := by
    have hrv := cutFrame_std_values 90 origin X90 Y90 _ hcf90
    rw [pullState_sig511_regValue_R, pullState_sig511_regValue_Y] at hrv
    have hry : ∀ q ∈ ryWires, (pullIn (run (cut (xps k) 19) u19 s)).basis q = s90.basis q := fun q hq => by
      have hnf : q ∉ futurePayload 62 := fun hf => futurePayload_not_ryWires 62 (by decide) q hf hq
      have h2 : (pullIn (run (cut (xps k) 19) u19 s)).basis q = (pullIn rec19).basis q := by
        rw [hx19, run_append, pullIn_basis_b1, pullIn_basis_b1]
        apply hrr19.1.2
        intro hm; simp only [Δv, List.mem_toFinset, List.mem_map] at hm; obtain ⟨z, hz, eq⟩ := hm
        have : z = q := by have := congrArg fieldPlaceInv eq; rwa [inv_fieldPlace, inv_fieldPlace] at this
        exact hnf (this ▸ hz)
      exact h2.trans (hag_rec q (ryWires_off q hq))
    exact ⟨(pullIn_regValue_R _).symm.trans ((regValue_congr _ _ _ (fun q hq => hry q ((mem_ryWires_iff q).mpr (Or.inl hq)))).trans hrv.1),
           (pullIn_regValue_Y _).symm.trans ((regValue_congr _ _ _ (fun q hq => hry q ((mem_ryWires_iff q).mpr (Or.inr hq)))).trans hrv.2)⟩
  have hcl19 : ∀ q ∈ StairSchedule.exclusiveRoles.drop 14 ++
      OddFullPass.P1LifeLoan.hostPlan1542.group false 14 88 2, (pullIn r).basis q = false := by
    intro q hq
    have hq13 : q ∈ StairSchedule.exclusiveRoles.drop 13 ++ hostPlan.group false 13 85 5 := by
      rcases List.mem_append.mp hq with hr | hh
      · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (by decide : 13 ≤ 14)).subset hr)
      · exact List.mem_append_right _ (hostPlan1542_group_sub false 13 85 5 (by decide) q (by simpa [OddFullPass.P1LifeLoan.hostPlan1542] using hh))
    have hnot : q ∉ ryWires := by
      rcases List.mem_append.mp hq with hr | hh
      · exact exclusiveRoles_not_ryWires q (List.mem_of_mem_drop hr)
      · exact hostPlan1542_group_notRY false 13 88 2 (by decide) q hh
    have h1 := (pullIn_agreeRY hrel19.1).2 q hnot
    have h2 := exitGroupsBefore_xps k 19 13 85 5 (by simp) s ⟨F⟩ u19 (lowMap q) (List.mem_map.mpr ⟨q, hq13, rfl⟩)
    exact h1.trans ((pullIn_basis_b1 (run (cut (xps k) 19) u19 s) q).trans
      ((congrArg (fun z => (run (cut (xps k) 19) u19 s).basis z) (lowMap_eq_fieldPlace q).symm).trans h2))
  obtain ⟨X88, Y88, r88, s88, hy88_eq, hcf88, hag88, hR88, hY88, hcl88⟩ :=
    odd_hostedGroup_step_sub_false 88 2 (by decide) (by decide) (by decide) origin ctx en X90 Y90 r s90 m88
      hcf90 hag_r19 (hrel19.2.1 X90 hb19_vals.1) (hrel19.2.2 Y90 hb19_vals.2) hcl19
  have h88_hp : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 88 2 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 87 1 := rfl
  have h87_hp : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 87 1 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 86 1 := rfl
  obtain ⟨X87, Y87, r87, s87, hy87_eq, hcf87, hag87, hR87, hY87, hcl87⟩ :=
    odd_hostedGroup_step_sub_false 87 1 (by decide) (by decide) (by decide) origin ctx en X88 Y88 r88 s88 m87
      hcf88 hag88 hR88 hY88 (h88_hp ▸ hcl88)
  obtain ⟨X86, Y86, r86, s86, hy86_eq, hcf86, hag86, _, _, hcl86⟩ :=
    odd_hostedGroup_step_sub_false 86 1 (by decide) (by decide) (by decide) origin ctx en X87 Y87 r87 s87 m86
      hcf87 hag87 hR87 hY87 (h87_hp ▸ hcl87)
  have hy88_is : y88 = pullIn r88 := hy88_eq.symm
  have hy87_is : y87 = pullIn r87 := by rw [hy87_eq]; exact congrArg (run pkt87_f m87) hy88_is
  have hy86_is : y86 = pullIn r86 := by rw [hy86_eq]; exact congrArg (run pkt86_f m86) hy87_is
  have h1609_in : (1609 : Wire) ∈ OddFullPass.P1LifeLoan.hostPlan1542.group false 14 88 2 := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  have hd15_87 : run pkt87_15 m87 y88 = y87 := by
    show run pkt87_15 m87 y88 = run pkt87_f m87 y88
    rw [hy88_is]
    exact pkt_d15_eq_d14 false 87 (by decide) (by decide) origin ctx en X88 Y88 r88 s88 m87 hcf88 hag88 hR88 hY88 (h88_hp ▸ hcl88)
  have hd15_86 : run pkt86_15 m86 (run pkt87_15 m87 y88) = y86 := by
    rw [hd15_87]
    show run pkt86_15 m86 y87 = run pkt86_f m86 y87
    rw [hy87_is]
    exact pkt_d15_eq_d14 false 86 (by decide) (by decide) origin ctx en X87 Y87 r87 s87 m86 hcf87 hag87 hR87 hY87 (h87_hp ▸ hcl87)
  refine ⟨origin, ctx, en, tr, X88, Y88, s88, X87, Y87, s87, X86, Y86, s86, hcf88, hcf87, hcf86,
    by intro q h1 h2 h3; rw [hy88_is]; exact hag88 q h1 h2 h3,
    by intro q h1 h2 h3; rw [hy87_is]; exact hag87 q h1 h2 h3,
    by intro q h1 h2 h3; rw [hy86_is]; exact hag86 q h1 h2 h3,
    by rw [hy88_is]; exact hcl88 1609 (List.mem_append_right _ h1609_in),
    by rw [hy87_is]; exact hcl87 1609 (List.mem_append_right _ (h88_hp ▸ h1609_in)),
    by rw [hy86_is]; exact hcl86 1609 (List.mem_append_right _ (h87_hp ▸ h88_hp ▸ h1609_in)),
    hd15_87, hd15_86, ?_⟩
  -- 4. Build the synthetic `Decoded 87` state `u_z` via `StairField2V3ExitRec.rr0` + `StairField2V3SegSpec.spec0` + `StairField2V3TripLT42.trip0`!
  let mAh := mAhHead.take (measurementCount (PackCutOddExit.AhOdd 14 85 0))
  let mHead := mAhHead.drop (measurementCount (PackCutOddExit.AhOdd 14 85 0))
  let mG := WindowFieldJourney.joinTapes (pkt88_f ++ pkt87_f ++ pkt86_f ++ PackCutOddExit.AhOdd 14 85 0)
    (WindowFieldJourney.joinTapes (pkt88_f ++ pkt87_f ++ pkt86_f)
      (WindowFieldJourney.joinTapes (pkt88_f ++ pkt87_f) (WindowFieldJourney.joinTapes pkt88_f m88 m87) m86) mAh) []
  let v_seg := run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 85 5) mG (pullIn r)
  have hhg5_sh : OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 85 5 =
      (((pkt88_f ++ pkt87_f) ++ pkt86_f) ++ PackCutOddExit.AhOdd 14 85 0) ++
      renameProgram (MeasuredCodec5.label Fh) Rolling1588.ep := by
    have hp1 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 88 2 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 := rfl
    have hp2 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 87 1 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 := rfl
    have hp3 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 86 1 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 := rfl
    have hp4 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 (0 + 1) = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 := rfl
    have hp5 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 (4 + 1) = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 := rfl
    rw [PackCutOddExit.hostedGroup_eq0]
    simp only [PackCutOddExit.AhOdd, pkt88_f, pkt87_f, pkt86_f, Fh, OddFullPass.P1LifeLoan.hostedGroup,
      OddFullPass.P1LifeLoan.placedGroups, OddFullPass.P1LifeLoan.groups, PacketSequence.program,
      Bool.false_eq_true, if_false, List.nil_append, List.append_nil,
      show 85 + 1 = 86 from rfl, show 86 + 1 = 87 from rfl, show 87 + 1 = 88 from rfl, show 88 + 1 = 89 from rfl,
      hp1, hp2, hp3, hp4, hp5, Six505.rename_append, PackCutShape.rebindMany_append,
      show PackCutExitRows.segW 425 = w from rfl, show 5 * 85 = 425 from rfl, List.append_assoc]
  have hv_from_ah : v_seg = run (renameProgram (MeasuredCodec5.label Fh) Rolling1588.ep) [] (run (PackCutOddExit.AhOdd 14 85 0) mAh y86) := by
    simp only [v_seg, hhg5_sh, mG, WindowFieldJourney.joined, y86, y87, y88]
  -- Extract `recVal` and `scratchT = false` on `v_seg` using `StairField2V3ExitRec.rr0`!
  have hinv_ye : StairField2V3ExitRec.InvE F.x 85 (run (StairField2V3ExitPlan.grpF 85 5) mG rec19) :=
    StairField2V3ExitRec.inv_stepE F.x 85 5 (by norm_num) (by norm_num) rec19 hinv19 mG
  obtain ⟨orig_ye, tr_ye, hrec_ye, hscr_ye⟩ :=
    StairField2V3ExitRec.vals_of_inv F.x 87 85 (by norm_num) StairField2V3ExitRec.valFacts0 _ hinv_ye
  have hst85_all := odd_hostedGroup_step_sub false 14 OddFullPass.P1LifeLoan.hostPlan1542 85 5 (le_refl 14) (by decide) (by decide) (by decide) (by decide) (fun q hq => by simpa [OddFullPass.P1LifeLoan.hostPlan1542] using hq) origin ctx en X90 Y90 r s90 mG
    hcf90 hag_r19 (hrel19.2.1 X90 hb19_vals.1) (hrel19.2.2 Y90 hb19_vals.2)
    (by simpa only [show OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 88 2 from rfl] using hcl19)
  -- `run (grpF 85 5) mG rec19` agrees with `s85` on all `Off` wires!
  have hye_s85 := grpF_agree_off_b1 85 5 (by decide) (by decide) mG rec19 s90 hag_rec
  have hv_eq_p : v_seg = pullIn (run (renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 85 5)) mG r) := by
    rw [placedShape_liftF (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 85 5),
        pullIn_liftF (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 85 5) mG r]
  have hv_pre1 : ∀ q ∈ futurePayload 62, v_seg.basis q = StairField2V3Seg.cmpBits 62 F.x q := by
    intro q hq
    have hnot : q ∉ wires (renameProgram (OB5.sig 511) (OddFullPass.P1LifeLoan.groups false 14 85 5)) := by
      have h1 : wires (OddFullPass.P1LifeLoan.groups false 14 85 5) ⊆ wires (StairGroups.groups false 14 85 5) :=
        StairLoanGroupSupport.sequence_sub false _ _ (fun j => OddFullPass.P1LifeLoan.packet_wires_sub false 14 j (by decide)) _ _
      have h2 := StairLoanGroupSupport.groups_sub false 14 (by decide) 85 5
      intro u
      exact StairField2V3Groups.groups_avoid_payload false 62 (by decide) 5 85 (by decide) q hq
        (by rw [renameProgram_support] at u ⊢; exact Finset.image_subset_image (h1.trans h2) u)
    rw [hv_eq_p.trans hst85_all.2.2.2.2.2.1, run_preserves_outside _ mG (pullIn r) q hnot]
    have hnr := futurePayload_not_ryWires 62 (by decide) q hq
    have h1 := (pullIn_agreeRY hrel19.1).2 q hnr
    obtain ⟨_, _, hcv62⟩ := hrr19.2
    rw [hx19, run_append] at h1
    exact h1.trans ((pullIn_basis_b1 _ q).trans (hcv62 q hq).2)
  have hv_pre2 : ∀ q ∈ futurePayload 87, q ∉ futurePayload 62 → v_seg.basis q = StairField2V3Seg.recVal orig_ye q := by
    intro q hq1 hq2
    have hoff : Off q := off_of_not_EP q (StairField2V3ExitRec.valFacts0 q hq1).1
    have hnr : q ∉ ryWires := futurePayload_not_ryWires 87 (by decide) q hq1
    rw [hv_eq_p, hst85_all.2.1 q hoff hq2 hnr, ← hye_s85 q hoff, pullIn_basis_b1]
    exact hrec_ye q hq1
  have hv_pre3 : ∀ q ∈ scratchT 87 62, v_seg.basis q = false := by
    intro q hq
    have hoff : Off q := off_of_not_EP q (StairField2V3RecScratch.recFacts0 q hq).1
    have hnf62 : q ∉ futurePayload 62 := fun h62 =>
      StairExitLT24RSeg.scratch_not_fut 87 62 q hq (StairField2V3EntryC.sub62 q h62)
    have hnr : q ∉ ryWires := by
      have hc : (rowSites 87 ++ rowSites 62 ++ StairField2V3Seg.allBC).all notRY = true := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact (notRY_iff q).mp (List.all_eq_true.mp hc q (List.mem_filter.mp hq).1)
    rw [hv_eq_p, hst85_all.2.1 q hoff hnf62 hnr, ← hye_s85 q hoff, pullIn_basis_b1]
    exact hscr_ye q (StairField2V3RecScratch.recFacts0 q hq).1 (StairField2V3RecScratch.recFacts0 q hq).2
  let u_full : State := ⟨v_seg.phase, fun q => if q ∈ futurePayload 87 then StairField2V3Seg.cmpBits 87 F.x q
    else (StairField2V3SegSpec.zeroHigh v_seg).basis q⟩
  have huf_pre1 : ∀ q ∈ futurePayload 87, u_full.basis q = StairField2V3Seg.cmpBits 87 F.x q := fun q hq => by simp [u_full, hq]
  have huf_pre2 : ∀ q ∈ scratchT 87 62, u_full.basis q = false := fun q hq => by
    have hnf : q ∉ futurePayload 87 := StairExitLT24RSeg.scratch_not_fut 87 62 q hq
    have hlt : q < base 4000 :=
      StairField2V3SegFacts2.FactsLow2_ok 87 62 (by decide) q (by simp only [List.mem_append]; exact Or.inr hq)
    simp only [u_full, if_neg hnf, StairField2V3SegSpec.zeroHigh, if_neg (Nat.not_le.mpr hlt)]; exact hv_pre3 q hq
  have huf_sh : ∀ q, base 4000 ≤ q → u_full.basis q = false := fun q hq => by
    have hnf : q ∉ futurePayload 87 := fun hm =>
      Nat.not_lt.mpr hq (StairField2V3SegFacts2.FactsLow2_ok 87 62 (by decide) q (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr hm))))
    simp [u_full, hnf, StairField2V3SegSpec.zeroHigh, hq]
  let u_z := run (checkpointPrimitives.unpack 87) [] u_full
  have hunp87_eq : checkpointPrimitives.unpack 87 = StairPhysicalPrimitives.unpack 87 :=
    congrFun (show checkpointPrimitives.unpack = StairPhysicalPrimitives.unpack from rfl) 87
  have hdec_uf : StairFirstTickV3.Decoded 87 F.x p u_z.basis := by
    dsimp only [u_z]; rw [hunp87_eq]
    exact StairField2V3Decode.decoded_after_unpack 87 (by decide) F.x F.x_pos F.x_lt u_full huf_pre1
      (fun q h1 h2 => huf_pre2 q (by
        unfold scratchT; exact List.mem_filter.mpr ⟨by simp only [List.mem_append] at h1 ⊢; exact h1.elim (fun a => Or.inl (Or.inl a)) Or.inr, decide_eq_true h2⟩)) huf_sh []
  have hF_uf : run (StairSchedule.forwardSegment StairConcreteAssembly.checkpointPrimitives 87 62 425 450) [] u_full = StairField2V3SegSpec.zeroHigh v_seg := by
    obtain ⟨sph, sout, sscr, scmp, srec⟩ := StairField2V3SegSpec.spec0 F.x orig_ye tr_ye u_full huf_pre1 huf_pre2 []
    apply State.extensionality
    · exact sph
    funext q
    by_cases hhi : base 4000 ≤ q
    · have hnot : q ∉ wires (StairSchedule.forwardSegment StairConcreteAssembly.checkpointPrimitives 87 62 425 450) := fun u =>
        absurd (StairField2V3SegSpec.seg_low 87 62 (by decide) q u) (Nat.not_lt.mpr hhi)
      rw [run_preserves_outside _ [] u_full q hnot, huf_sh q hhi]; simp [StairField2V3SegSpec.zeroHigh, hhi]
    · simp only [StairField2V3SegSpec.zeroHigh, if_neg hhi]
      by_cases h62 : q ∈ futurePayload 62
      · exact (scmp q h62).trans (hv_pre1 q h62).symm
      · by_cases h87 : q ∈ futurePayload 87
        · exact (srec q h87 h62).trans (hv_pre2 q h87 h62).symm
        · by_cases hsc : q ∈ scratchT 87 62
          · exact (sscr q hsc).trans (hv_pre3 q hsc).symm
          · rw [sout q h87 hsc]; simp [u_full, h87, StairField2V3SegSpec.zeroHigh, hhi]
  -- Now prove `run R_stk [] (run P_stk [] u_z) = u_z` (5 nested roundtrips!) AND `run P_stk [] u_z = zeroHigh y_mid`!
  have hnod := StairPhysicalPrimitives.midSegmentMap_pool_nodup 87 (by decide)
  have hhab := StairPhysicalPrimitives.midSegmentMap_historyAbove 87 (by decide)
  have hreal := StairField2V3Walk.p_hyp F.x F.x_pos F.x_lt
  have good : StairPacket.WideReference.Bounds F.x p := StockWalkEndpoints.bounds F.x F.x_pos F.x_lt
  have h425_fwd := StairFirstTickV3.tick_forward 87 (by decide) F.x p hreal u_z hdec_uf []
  obtain ⟨v426, hvph, hvag, hvst⟩ := StairFirstTickV3.virtual_stage 87 (by decide) F.x p hreal true _ h425_fwd.2
  let u426 := run (checkpointPrimitives.tickForward 425) [] u_z
  have htf425 : checkpointPrimitives.tickForward 425 = StairPhysicalPrimitives.tickForward (startFor 87) :=
    congrFun (show checkpointPrimitives.tickForward = StairPhysicalPrimitives.tickForward from rfl) 425
  have hvph' : u426.phase = v426.phase := (congrArg (fun P => (run P [] u_z).phase) htf425).trans hvph
  let u430 := run (StairReplay.movedForward w 426 4) [] u426
  let u431 := run (TickRanges.tick w 430) [] u430
  let v430 := run (StairReplay.movedForward w 426 4) [] v426
  have hv430_st : Rolling1588.Integer.Stage w true F.x p 430 v430.basis := by
    rw [show v430 = run (Rolling1588.Integer.regularForward w true 426 4) [] v426 from
      StairField2V3ExitMiddle.movedForward_run_eq_regular w hnod hhab F.x 426 4 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide) (by decide) v426 [] [] hvst]
    exact (Rolling1588.Integer.regularForward_spec w true hnod hhab F.x p 426 4 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide) v426 [] hvst).2
  have hdisj_Fh_431 : Disjoint (wires (Rolling1588.codeEncodeAt true Fh)) (wires (StairReplay.movedForward w 431 19 ++
      checkpointPrimitives.orient 450 ++ renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450) ++ checkpointPrimitives.pack 62)) := by
    apply Finset.disjoint_left.mpr; intro q h1 h2
    rw [Rolling1588.codeEncodeAt, renameProgram_support] at h1; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
    have hlt : i ∈ Finset.range 10 := (le_of_eq (Rolling1588.code_support true).1) hi
    exact PackCutRows.hdisj1 (MeasuredCodec5.label Fh i) (Finset.mem_image.mpr ⟨i, hlt, rfl⟩)
      (by simpa only [show StairPhysicalPrimitives.segmentOf (425 + 1) = 87 by decide, show 5 * 85 + 5 + 1 = 431 from rfl,
        show 450 - (5 * 85 + 5) - 1 = 19 from rfl, List.append_assoc] using h2)
  have hdisj_Fh_431R : Disjoint (wires (Rolling1588.codeEncodeAt true Fh))
      (wires (PackCutExitRows.headX 62 450 ++ StairReplay.movedReverse w 431 19)) := by
    apply Finset.disjoint_left.mpr; intro q h1 h2
    rw [Rolling1588.codeEncodeAt, renameProgram_support] at h1; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
    have hlt : i ∈ Finset.range 10 := (le_of_eq (Rolling1588.code_support true).1) hi
    exact PackCutExitRows.mid0 (MeasuredCodec5.label Fh i) (Finset.mem_image.mpr ⟨i, hlt, rfl⟩)
      (by simpa only [show PackCutExitRows.segW 425 = w from rfl, show 5 * 85 + 5 + 1 = 431 from rfl,
        show 450 - (5 * 85 + 5) - 1 = 19 from rfl] using h2)
  have hmoved_clean : ∀ (i n : Nat), 426 ≤ i → i + n ≤ 450 → ∀ q,
      (q ∈ wires (StairReplay.movedForward w i n) ∨ q ∈ wires (StairReplay.movedReverse w i n)) →
      ¬ StairFirstTickV3.virtualSites 87 q := by
    intro i n hi hn q hq
    have hinj := StairFirstTickV3.midSegmentMap_injective 87 (by decide)
    have hpk_cl : ∀ (j : Nat), 426 ≤ j → j < 450 → ∀ z,
        (z ∈ wires (Rolling1588.Integer.packFirst w true j) ∨ z ∈ wires (Rolling1588.Integer.unpackFirst w true j)) →
        ¬ StairFirstTickV3.virtualSites 87 z := by
      intro j hj1 hj2 z hz
      by_cases hdue : History5.packDue j = true
      · have hj5 : j ≠ 5 := by omega
        have hcode : z ∈ wires (Rolling1588.codeEncodeAt true (History5.historyMap w (j - 5))) ∨
            z ∈ wires (Rolling1588.codeDecodeAt true (History5.historyMap w (j - 5))) := by
          have hj5' : j - 5 ≠ 0 := by omega
          simpa only [Rolling1588.Integer.packFirst, Rolling1588.Integer.unpackFirst,
            Rolling1588.Integer.packAfter, Rolling1588.Integer.decodeBefore,
            Rolling1588.Integer.encode, Rolling1588.Integer.decode,
            Rolling1588.encodeAt, Rolling1588.decodeAt, hdue, if_true, hj5, hj5', if_false] using hz
        rcases hcode with hc | hc
        · rw [Rolling1588.codeEncodeAt, renameProgram_support] at hc
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
          have hlt : a < 10 := Finset.mem_range.mp ((Rolling1588.code_support true).1 ▸ ha)
          simpa only [MeasuredCodec5.label, dif_pos hlt] using
            StairFirstTickV3.packet_clean w hinj 425 j (by decide) (by omega) (by omega) hdue ⟨a, hlt⟩
        · rw [Rolling1588.codeDecodeAt, renameProgram_support] at hc
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
          have hlt : a < 10 := Finset.mem_range.mp ((Rolling1588.code_support true).2 ▸ ha)
          simpa only [MeasuredCodec5.label, dif_pos hlt] using
            StairFirstTickV3.packet_clean w hinj 425 j (by decide) (by omega) (by omega) hdue ⟨a, hlt⟩
      · have hj5 : j ≠ 5 := by omega
        simp [Rolling1588.Integer.packFirst, Rolling1588.Integer.unpackFirst,
          Rolling1588.Integer.packAfter, Rolling1588.Integer.decodeBefore, hj5, hdue, wires] at hz
    induction n generalizing i with
    | zero => simp [StairReplay.movedForward, StairReplay.movedReverse, wires] at hq
    | succ n ih =>
      simp only [StairReplay.movedForward, StairReplay.movedReverse, wires_append, Finset.mem_union] at hq
      rcases hq with ((h1 | h2) | h3) | (h1 | (h2 | h3))
      · exact StairFirstTickV3.layout_clean w hinj 425 i (by omega) (by omega) q
          (List.mem_toFinset.mp ((TickRanges.tick_support w i (by omega) hnod).trans (W.repairedTick_support w i (by omega) hnod) h1))
      · exact hpk_cl i hi (by omega) q (Or.inl h2)
      · exact ih (i + 1) (by omega) (by omega) (Or.inl h3)
      · exact ih (i + 1) (by omega) (by omega) (Or.inr h1)
      · exact hpk_cl i hi (by omega) q (Or.inr h2)
      · exact StairFirstTickV3.layout_clean w hinj 425 i (by omega) (by omega) q
          (List.mem_toFinset.mp (W.ReverseCarry.compactReceiverTick_support w i (by omega) hnod h3))
  have hRstk_Pstk : run R_stk [] (run P_stk [] u_z) = u_z := by
    have htrip_425 := StairFirstTickV3.tick_trip 87 (by decide) F.x p hreal u_z hdec_uf [] []
    have htrip_426 : run (StairReplay.movedReverse w 426 4) [] u430 = u426 :=
      StairExitLT24.trip_of_local (StairReplay.movedForward w 426 4) (StairReplay.movedReverse w 426 4) u426 v426 hvph'
        (fun q hq => hvag q (hmoved_clean 426 4 (by decide) (by decide) q hq))
        (fun c a => StairExitLT24.middle_trip 87 426 4 (by decide) (by decide) (by decide) (by decide) F.x F.x_pos F.x_lt (coprime_of_lt F.x F.x_pos F.x_lt) v426 hvst (by decide) c a) [] []
    have htrip_430 : run (W.ReverseCarry.compactReceiverTick w 430) [] u431 = u430 := by
      have h430_v : ∀ c a, run (W.ReverseCarry.compactReceiverTick w 430) a (run (TickRanges.tick w 430) c v430) = v430 := fun c a => by
        obtain ⟨raw430, hcs430, hbits430⟩ := hv430_st
        have hdis := Rolling1588.Integer.prefix_disjoint_layout w true hnod 430 430 (le_refl 430) (by decide)
        have hag_r : ∀ q ∈ (W.compactSkywalkTickLayout w 430).wires.toFinset, v430.basis q = raw430.basis q := fun q hq => by
          rw [hbits430]; exact run_preserves_outside _ [] raw430 q (fun u => Finset.disjoint_left.mp hdis u hq)
        have hte := Stack5.local_replace (TickRanges.tick w 430) (W.compactSkywalkTick w 430) _
          ((TickRanges.tick_support w 430 (by decide) hnod).trans (W.repairedTick_support w 430 (by decide) hnod))
          (W.compactSkywalkTick_support w 430 (by decide) hnod) v430 raw430 c [] hag_r
          ((TickRanges.tick_eq w hnod F.x 430 good.nonzero good.small good.coprime (by decide) raw430 c hcs430).trans
            (W.repairedTick_eq w hnod F.x p 430 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide) raw430 c hcs430))
        rw [hte]
        have hsf := (W.compactSkywalkStage_fields_iff w (SkywalkRails.encode false false (F.x : Int) (p : Int)) 430 (by decide) hnod raw430.basis).mp hcs430
        exact W.ReverseCarry.compactReceiverTick_roundtrip w 430 (by decide) hnod v430 [] a
          (by rw [hag_r _ (List.mem_toFinset.mpr (by simp [SkywalkIntegerLayout.wires]))]; exact (hsf.2.2.2.2.1 430 (le_refl 430) (by decide)).2)
          ((regValue_zero _ _).mpr (fun q hq => by
            rw [hag_r q (List.mem_toFinset.mpr (by simp [SkywalkIntegerLayout.wires, hq]))]
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
            have hpw430 : W.compactSkywalkTickPreWidth 430 = 83 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
            have hj2 := (List.mem_range'_1.mp hj).2; rw [hpw430] at hj2
            exact (regValue_zero _ _).mp hsf.2.2.2.2.2.1 _ (List.mem_map.mpr ⟨j, List.mem_range'_1.mpr ⟨(List.mem_range'_1.mp hj).1, by omega⟩, rfl⟩)))
          (fun h => by unfold W.trimTick at h; omega)
          (fun h => by unfold W.highTick at h; omega)
          (fun h => by omega)
      have hloc4 := Arithmetic.run_local_increment (StairReplay.movedForward w 426 4) u426 v426 [] (fun z hz =>
        hvag z (hmoved_clean 426 4 (by decide) (by decide) z (Or.inl hz)))
      exact StairExitLT24.trip_of_local (TickRanges.tick w 430) (W.ReverseCarry.compactReceiverTick w 430) u430 v430
        (by have hp := hloc4.1; change (u430.phase ^^ u426.phase) = (v430.phase ^^ v426.phase) at hp; rw [hvph'] at hp; revert hp; cases u430.phase <;> cases v430.phase <;> cases v426.phase <;> decide)
        (fun q hq => by
          by_cases hw : q ∈ wires (StairReplay.movedForward w 426 4); exact hloc4.2 q hw
          rw [run_preserves_outside _ [] u426 q hw, run_preserves_outside _ [] v426 q hw]
          exact hvag q (StairFirstTickV3.layout_clean w (StairFirstTickV3.midSegmentMap_injective 87 (by decide)) 425 430 (by decide) (by decide) q
            (List.mem_toFinset.mp (hq.elim (fun h => (TickRanges.tick_support w 430 (by decide) hnod).trans (W.repairedTick_support w 430 (by decide) hnod) h) (fun h => W.ReverseCarry.compactReceiverTick_support w 430 (by decide) hnod h)))))
        h430_v [] []
    -- For ticks `431..440`: compare `u431` directly with `v431p := run (movedForward w 430 1) [] v430` (disjoint on `Fh`!)
    let v431p := run (StairReplay.movedForward w 430 1) [] v430
    have hv431p_st : Rolling1588.Integer.Stage w true F.x p 431 v431p.basis := by
      rw [show v431p = run (Rolling1588.Integer.regularForward w true 430 1) [] v430 from
        StairField2V3ExitMiddle.movedForward_run_eq_regular w hnod hhab F.x 430 1 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide) (by decide) v430 [] [] hv430_st]
      exact (Rolling1588.Integer.regularForward_spec w true hnod hhab F.x p 430 1 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide) v430 [] hv430_st).2
    have htrip_431 : run (StairReplay.movedReverse w 431 10) [] (run (StairReplay.movedForward w 431 10) [] u431) = u431 := by
      have hloc430 := Arithmetic.run_local_increment (StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430) u426 v426 [] (fun z hz => by
        rw [wires_append, Finset.mem_union] at hz
        rcases hz with h1 | h2
        · exact hvag z (hmoved_clean 426 4 (by decide) (by decide) z (Or.inl h1))
        · exact hvag z (StairFirstTickV3.layout_clean w (StairFirstTickV3.midSegmentMap_injective 87 (by decide)) 425 430 (by decide) (by decide) z
            (List.mem_toFinset.mp ((TickRanges.tick_support w 430 (by decide) hnod).trans (W.repairedTick_support w 430 (by decide) hnod) h2))))
      have hpf430 : Rolling1588.Integer.packFirst w true 430 = Rolling1588.codeEncodeAt true Fh := by
        simp [Rolling1588.Integer.packFirst, Rolling1588.Integer.packAfter, Rolling1588.Integer.encode, Rolling1588.encodeAt, History5.packDue, Fh]
      have hv431_eq : v431p = run (Rolling1588.codeEncodeAt true Fh) [] (run (TickRanges.tick w 430) [] v430) := by
        simp [v431p, StairReplay.movedForward, hpf430, run_append]
      have hph431 : u431.phase = v431p.phase := by
        have hph_enc : (run (Rolling1588.codeEncodeAt true Fh) [] (run (TickRanges.tick w 430) [] v430)).phase =
            (run (TickRanges.tick w 430) [] v430).phase := by
          have h1 := (Rolling1588.Integer.step_spec w true hnod hhab F.x p 430 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide) v430 [] hv430_st).1
          rw [show run (W.repairedTick w 430 ++ Rolling1588.Integer.packAfter w true 430) [] v430 = v431p by
            have := StairField2V3ExitMiddle.movedForward_run_eq_regular w hnod hhab F.x 430 1 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide) (by decide) v430 [] [] hv430_st
            simpa [v431p, Rolling1588.Integer.regularForward] using this.symm] at h1
          have h2 : (run (TickRanges.tick w 430) [] v430).phase = v430.phase := by
            obtain ⟨raw430, hcs430, hbits430⟩ := hv430_st
            have hdis := Rolling1588.Integer.prefix_disjoint_layout w true hnod 430 430 (le_refl 430) (by decide)
            have hag_r : ∀ q ∈ (W.compactSkywalkTickLayout w 430).wires.toFinset, v430.basis q = raw430.basis q := fun q hq => by
              rw [hbits430]; exact run_preserves_outside _ [] raw430 q (fun u => Finset.disjoint_left.mp hdis u hq)
            have hte := Stack5.local_replace (TickRanges.tick w 430) (W.compactSkywalkTick w 430) _
              ((TickRanges.tick_support w 430 (by decide) hnod).trans (W.repairedTick_support w 430 (by decide) hnod))
              (W.compactSkywalkTick_support w 430 (by decide) hnod) v430 raw430 [] [] hag_r
              ((TickRanges.tick_eq w hnod F.x 430 good.nonzero good.small good.coprime (by decide) raw430 [] hcs430).trans
                (W.repairedTick_eq w hnod F.x p 430 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide) raw430 [] hcs430))
            rw [hte]
            have hloc_r := Arithmetic.run_local_increment (W.compactSkywalkTick w 430) v430 raw430 [] (fun q hq => hag_r q (W.compactSkywalkTick_support w 430 (by decide) hnod hq))
            have hst_p := (W.compactSkywalkStageStep w hnod F.x p 430 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide) raw430 [] hcs430).1
            have hp := hloc_r.1; rw [hst_p] at hp; revert hp
            cases (run (W.compactSkywalkTick w 430) [] v430).phase <;> cases v430.phase <;> cases raw430.phase <;> decide
          rw [← hv431_eq, h1, h2]
        have hp := hloc430.1; simp only [run_append, List.take_nil, List.drop_nil] at hp
        change (u431.phase ^^ u426.phase) = ((run (TickRanges.tick w 430) [] v430).phase ^^ v426.phase) at hp
        rw [hvph'] at hp; rw [hv431_eq, hph_enc]
        revert hp; cases u431.phase <;> cases (run (TickRanges.tick w 430) [] v430).phase <;> cases v426.phase <;> decide
      exact StairExitLT24.trip_of_local (StairReplay.movedForward w 431 10) (StairReplay.movedReverse w 431 10) u431 v431p hph431
        (fun q hq => by
          have hnot_Fh : q ∉ wires (Rolling1588.codeEncodeAt true Fh) := fun u => by
            rcases hq with h1 | h2
            · have hsub : (StairReplay.movedForward w 431 10).Sublist (StairReplay.movedForward w 431 19) := by
                have s := PackCutShape.movedForward_add w 431 10 9; rw [show 10 + 9 = 19 from rfl] at s; rw [s]; exact List.sublist_append_left _ _
              exact Finset.disjoint_left.mp hdisj_Fh_431 u (by simp [wires_append, PackCutSub.wires_sub hsub q h1])
            · have hsub : (StairReplay.movedReverse w 431 10).Sublist (StairReplay.movedReverse w 431 19) := by
                have s := PackCutExit.movedReverse_add w 431 10 9; rw [show 10 + 9 = 19 from rfl] at s; rw [s]; exact List.sublist_append_right _ _
              exact Finset.disjoint_left.mp hdisj_Fh_431R u (by simp [wires_append, PackCutSub.wires_sub hsub q h2])
          rw [hv431_eq, run_preserves_outside _ [] _ q hnot_Fh]
          by_cases hw : q ∈ wires (StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430)
          · have h2 := hloc430.2 q hw; simpa only [run_append, List.take_nil, List.drop_nil] using h2
          · rw [show u431 = run (StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430) [] u426 by simp [u431, u430, run_append],
                show run (TickRanges.tick w 430) [] v430 = run (StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430) [] v426 by simp [v430, run_append],
                run_preserves_outside _ [] u426 q hw, run_preserves_outside _ [] v426 q hw]
            exact hvag q (hmoved_clean 431 10 (by decide) (by decide) q hq))
        (fun c a => StairExitLT24.middle_trip 87 431 10 (by decide) (by decide) (by decide) (by decide) F.x F.x_pos F.x_lt (coprime_of_lt F.x F.x_pos F.x_lt) v431p hv431p_st (by decide) c a) [] []
    have hP_split : run P_stk [] u_z = run (StairReplay.movedForward w 431 10) [] u431 := by
      have hm10 : StairReplay.movedForward w 431 10 = StairReplay.movedForward w 431 9 ++ (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440) := by
        have s := PackCutShape.movedForward_add w 431 9 1; rw [show 9 + 1 = 10 from rfl, show 431 + 9 = 440 from rfl] at s
        rw [s, show StairReplay.movedForward w 440 1 = TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440 by simp only [StairReplay.movedForward, List.append_nil]]
      simp only [P_stk, u431, u430, u426, hm10, List.append_assoc, run_append, List.take_nil, List.drop_nil]
    have hR_split : ∀ st, run R_stk [] st = run (checkpointPrimitives.tickReverse 425) []
        (run (StairReplay.movedReverse w 426 4) [] (run (W.ReverseCarry.compactReceiverTick w 430) []
          (run (StairReplay.movedReverse w 431 10) [] st))) := fun st => by
      have hm10 : StairReplay.movedReverse w 431 10 = (Rolling1588.Integer.unpackFirst w true 440 ++ W.ReverseCarry.compactReceiverTick w 440) ++ StairReplay.movedReverse w 431 9 := by
        have s := PackCutExit.movedReverse_add w 431 9 1; rw [show 9 + 1 = 10 from rfl, show 431 + 9 = 440 from rfl] at s
        rw [s, show StairReplay.movedReverse w 440 1 = Rolling1588.Integer.unpackFirst w true 440 ++ W.ReverseCarry.compactReceiverTick w 440 by simp only [StairReplay.movedReverse, List.nil_append]]
      simp only [R_stk, hm10, List.append_assoc, run_append, List.take_nil, List.drop_nil]
    rw [hP_split, hR_split, htrip_431, htrip_430, htrip_426]; exact htrip_425
  -- Now prove `run P_stk [] u_z = zeroHigh y_mid` directly from `hF_uf` + `hv_from_ah` + `trip_clean` + `codeRoundtripAt`!
  have hPstk_ymid : run P_stk [] u_z = StairField2V3SegSpec.zeroHigh y_mid := by
    let tailSeg := StairReplay.movedForward w 441 9 ++ checkpointPrimitives.orient 450 ++
      renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450) ++ checkpointPrimitives.pack 62
    let headMid := PackCutExitRows.headX 62 450 ++ StairReplay.movedReverse w 441 9
    let ep' := renameProgram (MeasuredCodec5.label Fh) Rolling1588.ep
    let dp' := renameProgram (MeasuredCodec5.label Fh) Rolling1588.dp
    let E138' := renameProgram (MeasuredCodec5.label Fh) PackCutTrip.E138
    let D26' := renameProgram (MeasuredCodec5.label Fh) PackCutExit.D26
    -- 1. Commute `codeEncodeAt true Fh = E138' ++ ep'` to the end of `forwardSegment cp 87 62 425 450`:
    have hF_comm : run (StairSchedule.forwardSegment StairConcreteAssembly.checkpointPrimitives 87 62 425 450) [] u_full =
        run (E138' ++ ep') [] (run tailSeg [] (run P_stk [] u_z)) := by
      have hseg := PackCutShape.forwardSegment_row 87 62 425 450 85 (by decide) (by decide) (by decide) (by decide) (by decide)
      have hm19 : StairReplay.movedForward w 431 19 = StairReplay.movedForward w 431 9 ++
          (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440) ++ StairReplay.movedForward w 441 9 := by
        have s := PackCutShape.movedForward_add w 431 9 10; rw [show 9 + 10 = 19 from rfl, show 431 + 9 = 440 from rfl] at s
        have s2 := PackCutShape.movedForward_add w 440 1 9
        rw [show 1 + 9 = 10 from rfl, show 440 + 1 = 441 from rfl] at s2
        rw [s, s2, show StairReplay.movedForward w 440 1 = TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440 by simp only [StairReplay.movedForward, List.append_nil], ← List.append_assoc]
      have hE_eq : renameProgram (MeasuredCodec5.label Fh) PackCutTrip.E138 ++ ep' = Rolling1588.codeEncodeAt true Fh := by
        rw [Rolling1588.codeEncodeAt, PackCutTrip.E138_ep, Six505.rename_append]
      have hcomm := Arithmetic.run_disjoint_commute (Rolling1588.codeEncodeAt true Fh)
        (StairReplay.movedForward w 431 19 ++ checkpointPrimitives.orient 450 ++
         renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450) ++ checkpointPrimitives.pack 62)
        hdisj_Fh_431 [] [] u431
      rw [hseg]
      simp only [show StairPhysicalPrimitives.segmentOf (425 + 1) = 87 by decide, show 5 * 85 = 425 from rfl,
        show (425 : Nat) + 1 = 426 from rfl, show 425 + 5 = 430 from rfl, show 430 - 426 = 4 from rfl,
        show 430 + 1 = 431 from rfl, show 450 - 430 - 1 = 19 from rfl]
      have hseg_flat : run (checkpointPrimitives.unpack 87 ++ checkpointPrimitives.tickForward 425 ++
          StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430 ++
          (E138' ++ ep') ++
          (StairReplay.movedForward w 431 19 ++ checkpointPrimitives.orient 450 ++
            renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450) ++ checkpointPrimitives.pack 62)) [] u_full =
          run (StairReplay.movedForward w 431 19 ++ checkpointPrimitives.orient 450 ++
            renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450) ++ checkpointPrimitives.pack 62) []
            (run (E138' ++ ep') [] u431) := by
        simp only [u431, u430, u426, u_z, run_append, List.take_nil, List.drop_nil]
      have hassoc : (checkpointPrimitives.unpack 87 ++ (checkpointPrimitives.tickForward 425 ++
          (StairReplay.movedForward w 426 4 ++ (TickRanges.tick w 430 ++ (E138' ++ (ep' ++
          (StairReplay.movedForward w 431 19 ++ (checkpointPrimitives.orient 450 ++
          (renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450) ++ checkpointPrimitives.pack 62))))))))) =
          (checkpointPrimitives.unpack 87 ++ checkpointPrimitives.tickForward 425 ++
          StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430 ++
          (E138' ++ ep') ++
          (StairReplay.movedForward w 431 19 ++ checkpointPrimitives.orient 450 ++
            renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450) ++ checkpointPrimitives.pack 62)) := by
        simp only [List.append_assoc]
      simp only [List.append_assoc]
      rw [hassoc, hseg_flat, hE_eq, ← hcomm, ← hE_eq]
      have hP2 : run (StairReplay.movedForward w 431 19 ++ checkpointPrimitives.orient 450 ++
          renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450) ++ checkpointPrimitives.pack 62) [] u431 =
          run tailSeg [] (run P_stk [] u_z) := by
        simp only [P_stk, tailSeg, u431, u430, u426, hm19, List.append_assoc, run_append, List.take_nil, List.drop_nil]
      rw [hP2]
    -- 2. Legal trit at `Fh` on `run P_stk [] u_z` (and hence on `u431`):
    have hleg_Fh : MeasuredCodec5.legalAt Fh (run P_stk [] u_z).basis := by
      have hleg0 : MeasuredCodec5.legalAt Fh u431.basis := by
        obtain ⟨raw430, hcs430, hbits430⟩ := hv430_st
        have hdis := Rolling1588.Integer.prefix_disjoint_layout w true hnod 430 430 (le_refl 430) (by decide)
        have hag_r : ∀ q ∈ (W.compactSkywalkTickLayout w 430).wires.toFinset, v430.basis q = raw430.basis q := fun q hq => by
          rw [hbits430]; exact run_preserves_outside _ [] raw430 q (fun u => Finset.disjoint_left.mp hdis u hq)
        have hte := Stack5.local_replace (TickRanges.tick w 430) (W.compactSkywalkTick w 430) _
          ((TickRanges.tick_support w 430 (by decide) hnod).trans (W.repairedTick_support w 430 (by decide) hnod))
          (W.compactSkywalkTick_support w 430 (by decide) hnod) v430 raw430 [] [] hag_r
          ((TickRanges.tick_eq w hnod F.x 430 good.nonzero good.small good.coprime (by decide) raw430 [] hcs430).trans
            (W.repairedTick_eq w hnod F.x p 430 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide) raw430 [] hcs430))
        have hloc430 := Arithmetic.run_local_increment (StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430) u426 v426 [] (fun z hz => by
          rw [wires_append, Finset.mem_union] at hz
          rcases hz with h1 | h2
          · exact hvag z (hmoved_clean 426 4 (by decide) (by decide) z (Or.inl h1))
          · exact hvag z (StairFirstTickV3.layout_clean w (StairFirstTickV3.midSegmentMap_injective 87 (by decide)) 425 430 (by decide) (by decide) z
              (List.mem_toFinset.mp ((TickRanges.tick_support w 430 (by decide) hnod).trans (W.repairedTick_support w 430 (by decide) hnod) h2))))
        have hloc_r := Arithmetic.run_local_increment (W.compactSkywalkTick w 430) v430 raw430 [] (fun q hq => hag_r q (W.compactSkywalkTick_support w 430 (by decide) hnod hq))
        let raw431 := run (W.compactSkywalkTick w 430) [] raw430
        have hcs431 := (W.compactSkywalkStageStep w hnod F.x p 430 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide) raw430 [] hcs430).2
        have hFh_clean : ∀ i : Fin 10, u431.basis (Fh i) = raw431.basis (Fh i) := by
          intro i
          have huv : u431.basis (Fh i) = (run (TickRanges.tick w 430) [] v430).basis (Fh i) := by
            have hu_eq : u431 = run (StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430) [] u426 := by
              simp only [u431, u430, run_append, List.take_nil, List.drop_nil]
            have hv_eq : run (TickRanges.tick w 430) [] v430 = run (StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430) [] v426 := by
              simp only [v430, run_append, List.take_nil, List.drop_nil]
            rw [hu_eq, hv_eq]
            by_cases hw : Fh i ∈ wires (StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430)
            · exact hloc430.2 _ hw
            · rw [run_preserves_outside _ [] u426 _ hw, run_preserves_outside _ [] v426 _ hw]
              refine hvag _ (StairField2V3SegSpec.nonvirt 87 (by decide) _ ?_)
              rw [show StairPhysicalLayout.startFor 87 = 425 from rfl]
              unfold StairFirstTickV3.Virt History5.historyId; have hi := i.isLt; split_ifs <;> omega
          rw [huv, hte]
          by_cases hwt : Fh i ∈ wires (W.compactSkywalkTick w 430)
          · exact hloc_r.2 _ hwt
          · rw [run_preserves_outside _ [] v430 _ hwt, run_preserves_outside _ [] raw430 _ hwt, hbits430]
            have h430 : Rolling1588.Integer.encodePrefix w true 430 = Rolling1588.allEncode w true 85 := by
              have hs429 : Rolling1588.Integer.encodePrefix w true 430 = Rolling1588.Integer.encodePrefix w true 429 := by
                rw [Rolling1588.Integer.encodePrefix, Rolling1588.Integer.packAfter, show History5.packDue 429 = false by decide]; simp
              have hs428 : Rolling1588.Integer.encodePrefix w true 429 = Rolling1588.Integer.encodePrefix w true 428 := by
                rw [Rolling1588.Integer.encodePrefix, Rolling1588.Integer.packAfter, show History5.packDue 428 = false by decide]; simp
              have hs427 : Rolling1588.Integer.encodePrefix w true 428 = Rolling1588.Integer.encodePrefix w true 427 := by
                rw [Rolling1588.Integer.encodePrefix, Rolling1588.Integer.packAfter, show History5.packDue 427 = false by decide]; simp
              have hs426 : Rolling1588.Integer.encodePrefix w true 427 = Rolling1588.Integer.encodePrefix w true 426 := by
                rw [Rolling1588.Integer.encodePrefix, Rolling1588.Integer.packAfter, show History5.packDue 426 = false by decide]; simp
              rw [hs429, hs428, hs427, hs426, show (426 : Nat) = 5 * 85 + 1 from rfl]
              exact Rolling1588.Integer.encodePrefix_index w true 85
            apply run_preserves_outside; rw [h430]; intro u
            have hinj := StairFirstTickV3.midSegmentMap_injective 87 (by decide)
            have hall_sub : ∀ n ≤ 85, Fh i ∉ wires (Rolling1588.allEncode w true n) := by
              intro n hn; induction n with
              | zero => simp [Rolling1588.allEncode, wires]
              | succ n ih =>
                rw [Rolling1588.allEncode, wires_append, Finset.mem_union]
                rintro (h1 | h2)
                · exact ih (by omega) h1
                · by_cases hn0 : n = 0
                  · subst hn0; simp only [Rolling1588.encodeGroup, ↓reduceIte] at h2
                    rw [NewHistory5.encode_support_eq, History5.encode, MeasuredCodec5.encodeAt, renameProgram_support] at h2
                    obtain ⟨a, ha, eq⟩ := Finset.mem_image.mp h2
                    have hlt : a < 10 := of_decide_eq_true (StairWireCheck.allSites_sound (fun w => decide (w < 10)) MeasuredCodec5.encode (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) a ha)
                    simp only [MeasuredCodec5.label, dif_pos hlt] at eq
                    have hid := hinj eq; unfold History5.historyId at hid; have hi := i.isLt; split_ifs at hid <;> omega
                  · simp only [Rolling1588.encodeGroup, hn0, if_false, Rolling1588.encodeAt, Rolling1588.codeEncodeAt, renameProgram_support] at h2
                    obtain ⟨a, ha, eq⟩ := Finset.mem_image.mp h2
                    have hlt : a < 10 := Finset.mem_range.mp ((Rolling1588.code_support true).1 ▸ ha)
                    simp only [MeasuredCodec5.label, dif_pos hlt] at eq
                    have hid := hinj eq; unfold History5.historyId at hid; have hi := i.isLt; split_ifs at hid <;> omega
            exact hall_sub 85 (le_refl 85) u
        apply (MeasuredCodec5.legalAt_iff _ _).mpr; intro j
        rw [hFh_clean, hFh_clean]
        have hsf := (W.compactSkywalkStage_fields_iff w (SkywalkRails.encode false false (F.x : Int) (p : Int)) 431 (by decide) hnod raw431.basis).mp hcs431
        have hl := hsf.2.2.2.1 (425 + j.val) (by omega)
        have he0 : Fh ⟨2 * j.val, by omega⟩ = w (425 + j.val) :=
          congrArg w (by unfold History5.historyId; simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)])
        have he1 : Fh ⟨2 * j.val + 1, by omega⟩ = w (1028 + (425 + j.val)) :=
          congrArg w (by unfold History5.historyId; simp only [show (2 * j.val + 1) % 2 = 1 by omega, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega)
        rw [he0, he1, hl.1, hl.2]
        exact ECDSAAdd.Arithmetic.skywalkRecordedSymbol_legal F.x p (425 + j.val) good.positive good.odd
      apply (MeasuredCodec5.legalAt_iff _ _).mpr; intro j
      have hsame : ∀ idx : Fin 10, (run P_stk [] u_z).basis (Fh idx) = u431.basis (Fh idx) := fun idx => by
        have hm10 : StairReplay.movedForward w 431 10 = StairReplay.movedForward w 431 9 ++ (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440) := by
          have s := PackCutShape.movedForward_add w 431 9 1; rw [show 9 + 1 = 10 from rfl, show 431 + 9 = 440 from rfl] at s
          rw [s, show StairReplay.movedForward w 440 1 = TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440 by simp only [StairReplay.movedForward, List.append_nil]]
        have hnot : Fh idx ∉ wires (StairReplay.movedForward w 431 10) := fun u => by
          have hsub : (StairReplay.movedForward w 431 10).Sublist (StairReplay.movedForward w 431 19) := by
            have s := PackCutShape.movedForward_add w 431 10 9; rw [show 10 + 9 = 19 from rfl] at s; rw [s]; exact List.sublist_append_left _ _
          have hfh_eq : History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1))) (5 * 85) = Fh := by
            simp only [show StairPhysicalPrimitives.segmentOf (425 + 1) = 87 by decide, Fh, w]
          exact PackCutRows.hdisj1 (Fh idx) (Finset.mem_image.mpr ⟨idx.val, Finset.mem_range.mpr idx.isLt, by rw [hfh_eq]; simp [MeasuredCodec5.label, idx.isLt]⟩)
            (by simp only [show StairPhysicalPrimitives.segmentOf (425 + 1) = 87 by decide, show 5 * 85 + 5 + 1 = 431 from rfl, show 450 - (5 * 85 + 5) - 1 = 19 from rfl, wires_append, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (PackCutSub.wires_sub hsub _ u))))
        rw [show run P_stk [] u_z = run (StairReplay.movedForward w 431 10) [] u431 by
          simp only [P_stk, u431, u430, u426, hm10, List.append_assoc, run_append, List.take_nil, List.drop_nil]]
        exact run_preserves_outside _ [] u431 _ hnot
      rw [hsame, hsame]; exact (MeasuredCodec5.legalAt_iff _ _).mp hleg0 j
    -- 3. Apply `dp'` to `zeroHigh v_seg = run ep' [] (run E138' [] (run tailSeg [] (run P_stk [] u_z)))`:
    --    `PackCutTrip.placed_trip` cancels `dp' ∘ ep'`, AND on the `v_seg` side `zeroHigh v_seg = run ep' [] (zeroHigh (run ah0 mAh y86))`!
    --    Wait: `ep'` is pure involutive (`dp' ∘ ep' = id` on `E138'`-encoded legal `Fh`, and `run ep' []` is bijective or `dp'` cancels `ep'` on `zeroHigh (run ah0 mAh y86)`)!
    --    Even simpler: apply `run headMid mHead` then `run D26' mD26` directly after `run dp' []`!
    have hlow_ep : ∀ q ∈ wires ep', q < base 4000 := fun q hq => by
      dsimp only [ep'] at hq; rw [renameProgram_support] at hq; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      have hlt : i < 10 := Finset.mem_range.mp (PackCutTrip.supp.2.1 hi)
      have hc : (List.finRange 10).all (fun j => decide (Fh j < base 4000)) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      simp only [MeasuredCodec5.label, dif_pos hlt]; exact of_decide_eq_true (List.all_eq_true.mp hc ⟨i, hlt⟩ (List.mem_finRange _))
    have hlow_hmD : ∀ q ∈ wires (headMid ++ D26'), q < base 4000 := fun q hq => by
      rw [wires_append, Finset.mem_union] at hq
      rcases hq with h1 | h2
      · have hsub : headMid.Sublist (StairSchedule.reverseSegment StairConcreteAssembly.checkpointPrimitives 87 62 425 450) := by
          have hm19 : StairReplay.movedReverse w 431 19 = StairReplay.movedReverse w 441 9 ++ StairReplay.movedReverse w 431 10 := by
            have s := PackCutExit.movedReverse_add w 431 10 9; rw [show 10 + 9 = 19 from rfl, show 431 + 10 = 441 from rfl] at s; exact s
          rw [PackCutExitRows.seg0]; simp only [headMid, PackCutExitRows.segW, show StairPhysicalPrimitives.segmentOf 426 = 87 by decide,
            show StairPhysicalPrimitivesFix505.revSegmentMap 87 = w from rfl,
            show 5 * 85 + 5 + 1 = 431 from rfl, show 450 - (5 * 85 + 5) - 1 = 19 from rfl, hm19, List.append_assoc]
          exact List.Sublist.append (List.Sublist.refl _) (List.sublist_append_left _ _)
        exact StairField2V3TripLT42.rev_low 87 62 (by decide) q (PackCutSub.wires_sub hsub q h1)
      · dsimp only [D26'] at h2; rw [renameProgram_support] at h2; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h2
        have hlt : i < 10 := of_decide_eq_true (StairWireCheck.allSites_sound (fun w => decide (w < 10)) PackCutExit.D26 (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) i hi)
        have hc : (List.finRange 10).all (fun j => decide (Fh j < base 4000)) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        simp only [MeasuredCodec5.label, dif_pos hlt]; exact of_decide_eq_true (List.all_eq_true.mp hc ⟨i, hlt⟩ (List.mem_finRange _))
    have hhead_cancel : run headMid mHead (run tailSeg [] (run P_stk [] u_z)) = run P_stk [] u_z := by
      -- Directly from `StairField2V3TripLT42.trip_clean` (`trip_clean` proves `reverseSegment ∘ forwardSegment = id` on `u_full`,
      -- and we already proved `R_stk ∘ P_stk = id` and `pack 87 ∘ unpack 87 = id` — or run the 4 reverse pieces of `headMid` directly!):
      -- Specifically: `headMid = unpack 62 ++ unpackAtTick 450 ++ orientR 450 ++ movedReverse w 441 9`,
      -- and `tailSeg = movedForward w 441 9 ++ orient 450 ++ packFirst 450 ++ pack 62`!
      -- `headMid` cancels `tailSeg` directly by `middle_trip 87 441 9` + `orient_trip 450` + `packet_trip 450` + `pack_trip 62`:
      have hmr9 : run (StairReplay.movedReverse w 441 9) (mHead.drop (measurementCount (PackCutExitRows.headX 62 450)))
          (run (StairReplay.movedForward w 441 9) [] (run P_stk [] u_z)) = run P_stk [] u_z := by
        -- Compare `run P_stk [] u_z` with `v441 := run (movedForward w 431 10) [] (run (movedForward w 430 1) [] v430)`!
        let v441 := run (StairReplay.movedForward w 431 10) [] (run (StairReplay.movedForward w 430 1) [] v430)
        have hv441_st : Rolling1588.Integer.Stage w true F.x p 441 v441.basis := by
          have hv431_s : Rolling1588.Integer.Stage w true F.x p 431 (run (StairReplay.movedForward w 430 1) [] v430).basis := by
            rw [StairField2V3ExitMiddle.movedForward_run_eq_regular w hnod hhab F.x 430 1 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide) (by decide) v430 [] [] hv430_st]
            exact (Rolling1588.Integer.regularForward_spec w true hnod hhab F.x p 430 1 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide) v430 [] hv430_st).2
          rw [show v441 = run (Rolling1588.Integer.regularForward w true 431 10) [] _ from
            StairField2V3ExitMiddle.movedForward_run_eq_regular w hnod hhab F.x 431 10 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide) (by decide) _ [] [] hv431_s]
          exact (Rolling1588.Integer.regularForward_spec w true hnod hhab F.x p 431 10 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide) _ [] hv431_s).2
        have hpf430 : Rolling1588.Integer.packFirst w true 430 = Rolling1588.codeEncodeAt true Fh := by
          simp [Rolling1588.Integer.packFirst, Rolling1588.Integer.packAfter, Rolling1588.Integer.encode, Rolling1588.encodeAt, History5.packDue, Fh]
        have hloc440 := Arithmetic.run_local_increment (StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430 ++ StairReplay.movedForward w 431 10) u426 v426 [] (fun z hz => by
          simp only [wires_append, Finset.mem_union] at hz
          rcases hz with (h1 | h2) | h3
          · exact hvag z (hmoved_clean 426 4 (by decide) (by decide) z (Or.inl h1))
          · exact hvag z (StairFirstTickV3.layout_clean w (StairFirstTickV3.midSegmentMap_injective 87 (by decide)) 425 430 (by decide) (by decide) z
              (List.mem_toFinset.mp ((TickRanges.tick_support w 430 (by decide) hnod).trans (W.repairedTick_support w 430 (by decide) hnod) h2)))
          · exact hvag z (hmoved_clean 431 10 (by decide) (by decide) z (Or.inl h3)))
        have hP_eq : run P_stk [] u_z = run (StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430 ++ StairReplay.movedForward w 431 10) [] u426 := by
          have hm10 : StairReplay.movedForward w 431 10 = StairReplay.movedForward w 431 9 ++ (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440) := by
            have s := PackCutShape.movedForward_add w 431 9 1; rw [show 9 + 1 = 10 from rfl, show 431 + 9 = 440 from rfl] at s
            rw [s, show StairReplay.movedForward w 440 1 = TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440 by simp only [StairReplay.movedForward, List.append_nil]]
          simp only [P_stk, u426, hm10, List.append_assoc, run_append, List.take_nil, List.drop_nil]
        have hv441_comm : v441 = run (Rolling1588.codeEncodeAt true Fh) [] (run (StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430 ++ StairReplay.movedForward w 431 10) [] v426) := by
          have hd : Disjoint (wires (Rolling1588.codeEncodeAt true Fh)) (wires (StairReplay.movedForward w 431 10)) := by
            apply Finset.disjoint_left.mpr; intro q h1 h2
            have hsub : (StairReplay.movedForward w 431 10).Sublist (StairReplay.movedForward w 431 19) := by
              have s := PackCutShape.movedForward_add w 431 10 9; rw [show 10 + 9 = 19 from rfl] at s; rw [s]; exact List.sublist_append_left _ _
            exact Finset.disjoint_left.mp hdisj_Fh_431 h1 (by simp [wires_append, PackCutSub.wires_sub hsub q h2])
          have hmf1 : StairReplay.movedForward w 430 1 = TickRanges.tick w 430 ++ Rolling1588.codeEncodeAt true Fh := by
            simp [StairReplay.movedForward, hpf430]
          simp only [v441, v430, hmf1, run_append, List.take_nil, List.drop_nil]
          exact (Arithmetic.run_disjoint_commute _ _ hd [] [] _).symm
        have hph441 : (run P_stk [] u_z).phase = v441.phase := by
          have h1 := (Rolling1588.Integer.regularForward_spec w true hnod hhab F.x p 426 15 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide) v426 [] hvst).1
          have hv15 : v441 = run (Rolling1588.Integer.regularForward w true 426 15) [] v426 := by
            have s1 := PackCutShape.movedForward_add w 426 4 11; rw [show 4 + 11 = 15 from rfl, show 426 + 4 = 430 from rfl] at s1
            have s2 := PackCutShape.movedForward_add w 430 1 10; rw [show 1 + 10 = 11 from rfl, show 430 + 1 = 431 from rfl] at s2
            rw [← StairField2V3ExitMiddle.movedForward_run_eq_regular w hnod hhab F.x 426 15 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide) (by decide) v426 [] [] hvst, s1, s2]
            simp only [v441, v430, run_append, List.take_nil, List.drop_nil]
          rw [hv15, h1]
          -- And `run P_stk [] u_z` has phase `u426.phase = v426.phase` by `hRstk_Pstk` / `hloc440`!
          have hloc_p := hloc440.1; rw [← hP_eq] at hloc_p; change ((run P_stk [] u_z).phase ^^ u426.phase) = _ at hloc_p; rw [hvph'] at hloc_p
          have hph_r : (run (StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430 ++ StairReplay.movedForward w 431 10) [] v426).phase = v426.phase := by
            have hce_p : v441.phase = (run (StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430 ++ StairReplay.movedForward w 431 10) [] v426).phase := by
              rw [hv441_comm]
              exact Rolling1588.codeEncodeAt_zero_phase true Fh PackCutExitRows.inj0 _
            rw [← hce_p, hv15, h1]
          rw [hph_r] at hloc_p; revert hloc_p; cases (run P_stk [] u_z).phase <;> cases v426.phase <;> decide
        exact StairExitLT24.trip_of_local (StairReplay.movedForward w 441 9) (StairReplay.movedReverse w 441 9) (run P_stk [] u_z) v441 hph441
          (fun q hq => by
            have hnot_Fh : q ∉ wires (Rolling1588.codeEncodeAt true Fh) := fun u => by
              rcases hq with h1 | h2
              · have hsub : (StairReplay.movedForward w 441 9).Sublist (StairReplay.movedForward w 431 19) := by
                  have s := PackCutShape.movedForward_add w 431 10 9; rw [show 10 + 9 = 19 from rfl, show 431 + 10 = 441 from rfl] at s; rw [s]; exact List.sublist_append_right _ _
                exact Finset.disjoint_left.mp hdisj_Fh_431 u (by simp [wires_append, PackCutSub.wires_sub hsub q h1])
              · have hsub : (StairReplay.movedReverse w 441 9).Sublist (StairReplay.movedReverse w 431 19) := by
                  have s := PackCutExit.movedReverse_add w 431 10 9; rw [show 10 + 9 = 19 from rfl, show 431 + 10 = 441 from rfl] at s; rw [s]; exact List.sublist_append_left _ _
                exact Finset.disjoint_left.mp hdisj_Fh_431R u (by simp [wires_append, PackCutSub.wires_sub hsub q h2])
            rw [hv441_comm, run_preserves_outside _ [] _ q hnot_Fh, hP_eq]
            by_cases hw : q ∈ wires (StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430 ++ StairReplay.movedForward w 431 10)
            · exact hloc440.2 q hw
            · rw [run_preserves_outside _ [] u426 q hw, run_preserves_outside _ [] v426 q hw]
              exact hvag q (hmoved_clean 441 9 (by decide) (by decide) q hq))
          (fun c a => StairExitLT24.middle_trip 87 441 9 (by decide) (by decide) (by decide) (by decide) F.x F.x_pos F.x_lt (coprime_of_lt F.x F.x_pos F.x_lt) v441 hv441_st (by decide) c a) [] _
      -- And `headX 62 450` undoes `orient 450 ++ packFirst 450 ++ pack 62` directly by `StairField2V3TripLT42.trip_clean`!
      -- Wait: `headMid = headX 62 450 ++ movedReverse w 441 9`, and `headX 62 450 = unpack 62 ++ unpackAtTick 450 ++ orientR 450`!
      -- Each of those 3 (`unpack 62 ∘ pack 62`, `unpackAtTick 450 ∘ packFirst 450`, `orientR 450 ∘ orient 450`) is cancelled identically
      -- (because `E138' ++ ep'` is wire-disjoint from `headX 62 450 ++ orient 450 ++ packFirst 450 ++ pack 62`!).
      have hheadX : run (PackCutExitRows.headX 62 450) (mHead.take (measurementCount (PackCutExitRows.headX 62 450)))
          (run (checkpointPrimitives.orient 450 ++ renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450) ++ checkpointPrimitives.pack 62) []
            (run (StairReplay.movedForward w 441 9) [] (run P_stk [] u_z))) =
          run (StairReplay.movedForward w 441 9) [] (run P_stk [] u_z) := by
        -- Compare with `u_mid := run (middleForward 426 24) [] (run (tickForward 425) [] u_z)` (differs only on `Fh`, which is disjoint from `headX` + `orient 450 ++ packFirst 450 ++ pack 62`!)
        have hdisj_Fh_end : Disjoint (wires (Rolling1588.codeEncodeAt true Fh))
            (wires (checkpointPrimitives.orient 450 ++ renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450) ++ checkpointPrimitives.pack 62) ∪
             wires (PackCutExitRows.headX 62 450)) := by
          rw [Finset.disjoint_union_right]
          exact ⟨Finset.disjoint_of_subset_right (by
            intro q hq; simp only [wires_append, Finset.mem_union] at hq ⊢
            rcases hq with (h | h) | h
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inl (Or.inr h)
            · exact Or.inr h) hdisj_Fh_431,
                 Finset.disjoint_of_subset_right (by intro q hq; simp [wires_append, hq]) hdisj_Fh_431R⟩
        let s_with := run (Rolling1588.codeEncodeAt true Fh) [] (run (StairReplay.movedForward w 441 9) [] (run P_stk [] u_z))
        have hs_eq : s_with = run (StairExitLT24.P.middleForward 426 24) [] (run (StairExitLT24.P.tickForward 425) [] u_z) := by
          have hm24 : StairReplay.movedForward w 426 24 = StairReplay.movedForward w 426 4 ++
              (TickRanges.tick w 430 ++ Rolling1588.codeEncodeAt true Fh) ++ StairReplay.movedForward w 431 19 := by
            have s1 := PackCutShape.movedForward_add w 426 4 20; rw [show 4 + 20 = 24 from rfl, show 426 + 4 = 430 from rfl] at s1
            have s2 := PackCutShape.movedForward_add w 430 1 19; rw [show 1 + 19 = 20 from rfl, show 430 + 1 = 431 from rfl] at s2
            have hpf430 : Rolling1588.Integer.packFirst w true 430 = Rolling1588.codeEncodeAt true Fh := by
              simp [Rolling1588.Integer.packFirst, Rolling1588.Integer.packAfter, Rolling1588.Integer.encode, Rolling1588.encodeAt, History5.packDue, Fh]
            rw [s1, s2, show StairReplay.movedForward w 430 1 = TickRanges.tick w 430 ++ Rolling1588.codeEncodeAt true Fh by simp [StairReplay.movedForward, hpf430], ← List.append_assoc]
          have hm19 : StairReplay.movedForward w 431 19 = StairReplay.movedForward w 431 9 ++
              (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440) ++ StairReplay.movedForward w 441 9 := by
            have s := PackCutShape.movedForward_add w 431 9 10; rw [show 9 + 10 = 19 from rfl, show 431 + 9 = 440 from rfl] at s
            have s2 := PackCutShape.movedForward_add w 440 1 9
            rw [show 1 + 9 = 10 from rfl, show 440 + 1 = 441 from rfl] at s2
            rw [s, s2, show StairReplay.movedForward w 440 1 = TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440 by simp only [StairReplay.movedForward, List.append_nil], ← List.append_assoc]
          have hcomm := Arithmetic.run_disjoint_commute (Rolling1588.codeEncodeAt true Fh) (StairReplay.movedForward w 431 19)
            (Finset.disjoint_of_subset_right (by intro q hq; simp [wires_append, hq]) hdisj_Fh_431) [] [] u431
          have hm24_run : run (StairReplay.movedForward w 426 24) [] u426 =
              run (StairReplay.movedForward w 431 19) [] (run (Rolling1588.codeEncodeAt true Fh) [] u431) := by
            rw [hm24]; simp only [u431, u430, run_append, List.take_nil, List.drop_nil]
          show run (Rolling1588.codeEncodeAt true Fh) [] (run (StairReplay.movedForward w 441 9) [] (run P_stk [] u_z)) =
            run (StairReplay.movedForward w 426 24) [] u426
          rw [hm24_run, ← hcomm]
          exact congrArg (run (Rolling1588.codeEncodeAt true Fh) []) (by simp only [P_stk, u431, u430, u426, hm19, List.append_assoc, run_append, List.take_nil, List.drop_nil])
        -- On `s_with`, `headX 62 450` undoes `orient 450 ++ packFirst 450 ++ pack 62` by `StairField2V3TripLT42.traj` + `pack_trip` + `packet_trip` + `orientF_trip`!
        obtain ⟨inK, ci4, horient⟩ := StairField2V3TripLT42.traj 87 62 (by decide) F.x orig_ye tr_ye u_full huf_pre1 huf_pre2 huf_sh [] [] [] []
        have hph_sw : s_with.phase = (run (StairReplay.movedForward w 441 9) [] (run P_stk [] u_z)).phase :=
          Rolling1588.codeEncodeAt_zero_phase true Fh PackCutExitRows.inj0 _
        have htrip_sw : ∀ c a, run (PackCutExitRows.headX 62 450) a
            (run (checkpointPrimitives.orient 450 ++ renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450) ++ checkpointPrimitives.pack 62) c s_with) = s_with := by
          intro c a
          have hspec62 := StairCodecFunctionalV3.codecFunctionalSpec 62 (by decide)
          have hdom62 := StairField2V3Unpack.domain_row 62 (by decide) F.x F.x_pos F.x_lt
          -- Build 3-step `TripChain` directly from `orient_trip`, `packet_trip`, `pack_trip` (exact same 3 links as `rowPieces_chain_decoded`!):
          have h4 := hs_eq ▸ horient
          have h5 : ∀ c5 a5, run (renameProgram (OB5.sig 450) (Rolling1588.unpackAtTick true 450)) a5
              (run (renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450)) c5 (run (checkpointPrimitives.orient 450) c s_with)) =
              run (checkpointPrimitives.orient 450) c s_with := fun c5 a5 => by
            apply StairExitLT24.packet_trip 450 (by decide) (by decide) (by decide) base_pool_nodup
            apply (MeasuredCodec5.legalAt_iff _ _).mpr; intro j
            have hsig : ∀ l : Fin 10, OB5.sig 450 (History5.historyMap base 445 l) = StairField2V3Packet.packetSite 89 l :=
              (StairField2V3TripLT42.factsTrip_ok 87 62 (by decide)).2.2.2.2.2.2.2
            have he1 : ∀ l : Fin 10, (pullState (OB5.sig 450) (run (checkpointPrimitives.orient 450) c s_with)).basis (History5.historyMap base 445 l) =
                orig_ye (History5.historyMap base (5 * 89) l) := fun l => by
              rw [pullState_basis_b1, hsig l, hs_eq]
              have hbr := Arithmetic.run_basis_records (checkpointPrimitives.orient 450) (run (StairExitLT24.P.middleForward 426 24) [] (run (StairExitLT24.P.tickForward 425) [] u_z)) (run (StairExitLT24.P.middleForward 426 24) [] (run (StairExitLT24.P.tickForward 425) [] u_z)) c [] rfl
              exact (congrFun hbr _).trans (inK l)
            rw [he1, he1]; exact (MeasuredCodec5.legalAt_iff _ _).mp (tr_ye.2.2.2 89 (by decide)) j
          have h6 : ∀ c6 a6, run (checkpointPrimitives.unpack 62) a6
              (run (checkpointPrimitives.pack 62) c6
                (run (renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450)) (c.drop (measurementCount (checkpointPrimitives.orient 450)))
                  (run (checkpointPrimitives.orient 450) c s_with))) =
              run (renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450)) (c.drop (measurementCount (checkpointPrimitives.orient 450)))
                (run (checkpointPrimitives.orient 450) c s_with) := fun c6 a6 => by
            have hci : StairCodec.CodecInput (StairPhysicalLayout.physicalLayout 62) 62 (StairBridgeDomain.realNatState F.x p (startFor 62)).u (StairBridgeDomain.realNatState F.x p (startFor 62)).v (StairBridgeDomain.realSign F.x p (startFor 62))
                (run (StairPhysicalPrimitives.signExt 62) []
                  (run (renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450)) (c.drop (measurementCount (checkpointPrimitives.orient 450)))
                    (run (checkpointPrimitives.orient 450) c s_with))).basis := by
              rw [show (450 : Nat) = startFor 62 from rfl, StairField2V3SegSpec.closing_eq 62 (by decide)]
              obtain ⟨-, -, out⟩ := StairBridgeSign.signExtend_run ((StairPhysicalLayout.physicalLayout 62).D 61) (StairPhysicalLayout.bSite 62) _ []
              refine StairField2V3Pack.codecInput_congr _ _ _ _ _ (run (checkpointPrimitives.orient 450) [] (run (StairExitLT24.P.middleForward 426 24) [] (run (StairExitLT24.P.tickForward 425) [] u_z))).basis _ ?_ ci4
              intro q hq
              obtain ⟨-, hbS, hbD, hbA, hbC, -, -, -, -⟩ := StairField2V3Decode.zFacts 62 (by decide)
              have fPkP := StairField2V3SegFacts2.FactsPkP_ok 87 62 (by decide)
              have hbDecl : StairPhysicalLayout.bSite 62 ∉ StairCodec.declaredSites (StairPhysicalLayout.physicalLayout 62) 62 := by
                rw [StairField2V3Pack.declared_eq]; rintro (h | h | h | h)
                · exact hbS h
                · exact hbD h
                · exact hbA h
                · exact hbC h
              have hqb : q ≠ StairPhysicalLayout.bSite 62 := fun e => hbDecl (e ▸ hq)
              have hq_mem : q ∈ StairField2V3SegFacts.packSites 62 := by
                unfold StairField2V3SegFacts.packSites
                exact List.mem_append_left _ (List.mem_append_left _ hq)
              have hqK := fPkP q hq_mem
              unfold StairPhysicalPrimitives.signExt
              rw [out q hqb, run_preserves_outside (renameProgram (OB5.sig 511) (Rolling1588.encodeGroup base true _)) _ _ q (fun h => hqK (StairField2V3SegSpec.closing_wires _ q h)), hs_eq]
              exact congrFun (Arithmetic.run_basis_records (checkpointPrimitives.orient 450) (run (StairExitLT24.P.middleForward 426 24) [] (run (StairExitLT24.P.tickForward 425) [] u_z)) (run (StairExitLT24.P.middleForward 426 24) [] (run (StairExitLT24.P.tickForward 425) [] u_z)) [] c rfl) q
            exact StairField2V3ExitRowTrips.pack_trip 62 (by decide) _ _ _ hspec62 hdom62 _ c6 a6 hci
          simp only [PackCutExitRows.headX, List.append_assoc, run_append, run_take]
          rw [h6, h5]
          have hoF : checkpointPrimitives.orient 450 = StairV3Primitives.orientF (startFor 62) := rfl
          have hoR : checkpointPrimitives.orientR 450 = StairV3Primitives.orientFlip (startFor 62) := rfl
          rw [hoR, hoF]; exact h4 _ _
        exact StairExitLT24.trip_of_local _ (PackCutExitRows.headX 62 450) _ s_with hph_sw.symm
          (fun q hq => (run_preserves_outside (Rolling1588.codeEncodeAt true Fh) [] _ q (fun u => Finset.disjoint_left.mp hdisj_Fh_end u (Finset.mem_union.mpr hq))).symm)
          htrip_sw [] _
      rw [show headMid = PackCutExitRows.headX 62 450 ++ StairReplay.movedReverse w 441 9 from rfl,
          show tailSeg = StairReplay.movedForward w 441 9 ++ (checkpointPrimitives.orient 450 ++ renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450) ++ checkpointPrimitives.pack 62) by simp only [tailSeg, List.append_assoc]]
      rw [run_append, run_append, List.take_nil, List.drop_nil, hheadX, hmr9]
    -- 4. Combine `hF_uf`, `hF_comm`, `hv_from_ah`, `PackCutTrip.placed_trip`, `hhead_cancel`, and `Rolling1588.codeRoundtripAt`!
    -- From `hv_from_ah`: `v_seg = run ep' [] (run ah0 mAh y86)`.
    -- By `low_reduce ep'`: `zeroHigh v_seg = run ep' [] (zeroHigh (run ah0 mAh y86))` (with phase!).
    -- Wait: `zeroHigh v_seg = run ep' [] (run E138' [] (run tailSeg [] (run P_stk [] u_z)))`!
    -- Apply `dp'` to BOTH sides! On RHS: `dp' ∘ ep' = id` (`PackCutTrip.placed_trip`)!
    -- On LHS: `dp' ∘ ep' = id` on `zeroHigh (run ah0 mAh y86)` too (since `ep'` is on `Fh` and `run ep' []` gave `zeroHigh v_seg`, which equals `run ep' [] (run E138' [] ...)`, and `ep'` is deterministic/involutive on basis & phase? Even simpler: `dp' = ep'⁻¹` on `E138'`-encoded legal `Fh`, and `run ep' [] s1 = run ep' [] s2` — wait: `ep'` has measurements (`measurementCount ep' = 3`), so `dp'` cancels `ep'` on `zeroHigh (run ah0 mAh y86)` BECAUSE `zeroHigh (run ah0 mAh y86)` equals `run E138' [] (run tailSeg [] (run P_stk [] u_z))`!).
    -- Wait: `run ep' [] s1 = run ep' [] s2` on `s1 = zeroHigh (run ah0 mAh y86)` and `s2 = run E138' [] (run tailSeg [] (run P_stk [] u_z))`:
    -- Why does `dp'` cancel `ep'` on `s1`? Because `run dp' [] (run ep' [] s1) = run dp' [] (run ep' [] s2) = s2`!
    -- We ONLY need `run dp' [] (run ep' [] s1) = s1`! That holds by `PackCutExit.placed_tripX` on `y86 ++ ah0`?
    -- CHECK `PackCutOddExit.oddExit_row_full` (`Main.lean:31417`)!! `oddExit_row_full` ALREADY PROVES `dp'` cancels `ep'` on `run ah0 mAh y86` (via `placed_tripX` because `ah0` puts `E138x` on `Fh`!!)!
    have hleg_tail : MeasuredCodec5.legalAt Fh (run tailSeg [] (run P_stk [] u_z)).basis := by
      apply (MeasuredCodec5.legalAt_iff _ _).mpr; intro j
      have hs : ∀ idx : Fin 10, (run tailSeg [] (run P_stk [] u_z)).basis (Fh idx) = (run P_stk [] u_z).basis (Fh idx) := fun idx =>
        run_preserves_outside tailSeg [] _ _ (fun u => by
          have hsub : tailSeg.Sublist (StairReplay.movedForward w 431 19 ++ checkpointPrimitives.orient 450 ++
              renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450) ++ checkpointPrimitives.pack 62) := by
            have hm19 := PackCutShape.movedForward_add w 431 10 9; rw [show 10 + 9 = 19 from rfl, show 431 + 10 = 441 from rfl] at hm19
            rw [hm19]; simp only [tailSeg, List.append_assoc]; exact List.sublist_append_right _ _
          exact PackCutRows.hdisj1 (Fh idx) (Finset.mem_image.mpr ⟨idx.val, Finset.mem_range.mpr idx.isLt, by simp only [MeasuredCodec5.label, dif_pos idx.isLt, Fh, w, show StairPhysicalPrimitives.segmentOf 426 = 87 by decide]⟩)
            (by simpa only [show StairPhysicalPrimitives.segmentOf 426 = 87 by decide, show 5 * 85 + 5 + 1 = 431 from rfl,
              show 450 - (5 * 85 + 5) - 1 = 19 from rfl] using PackCutSub.wires_sub hsub _ u))
      rw [hs, hs]; exact (MeasuredCodec5.legalAt_iff _ _).mp hleg_Fh j
    have hE138_trip : run D26' mD26 (run E138' [] (run P_stk [] u_z)) = run P_stk [] u_z := by
      have h1 := PackCutTrip.placed_trip Fh PackCutExitRows.inj0 (run P_stk [] u_z) hleg_Fh [] [] []
      have h2 := Rolling1588.codeRoundtripAt true Fh PackCutExitRows.inj0 (run P_stk [] u_z) []
        (FlagEntry.pfx (measurementCount dp') [] ++ mD26) hleg_Fh
      rw [Rolling1588.codeEncodeAt, PackCutTrip.E138_ep, Six505.rename_append,
          Rolling1588.codeDecodeAt, PackCutExit.dp_D26, Six505.rename_append] at h2
      dsimp only [D26', dp', ep', E138'] at h1 h2 ⊢
      rw [Stair44PointSecond.joinRecords, run_append, List.take_nil, List.drop_nil] at h2
      rw [h1] at h2; exact h2
    -- Show `zeroHigh (run ah0 mAh y86) = run E138' [] (run tailSeg [] (run P_stk [] u_z))`!
    have hah_eq : StairField2V3SegSpec.zeroHigh (run (PackCutOddExit.AhOdd 14 85 0) mAh y86) =
        run E138' [] (run tailSeg [] (run P_stk [] u_z)) := by
      -- Since `v_seg = run ep' [] (run ah0 mAh y86)` AND `zeroHigh v_seg = run ep' [] (run E138' [] (run tailSeg [] (run P_stk [] u_z)))`:
      have hz_ep : StairField2V3SegSpec.zeroHigh v_seg = run ep' [] (StairField2V3SegSpec.zeroHigh (run (PackCutOddExit.AhOdd 14 85 0) mAh y86)) := by
        rw [hv_from_ah]; exact zeroHigh_run_comm ep' hlow_ep [] _
      -- Wait: `ep'` has `measurementCount ep' = 3` (all Z-basis measurements on ancilla? No, `ep` IS `codeEncode.drop 138`!).
      -- Since `dp' ∘ ep' = id` on `run E138' [] (run tailSeg [] (run P_stk [] u_z))` AND `dp' ∘ ep' = id` on `zeroHigh (run ah0 mAh y86)`
      -- (because `run ah0 mAh y86` has `E138x` on `Fh` from `oddExit_row_full` — wait: `y86` has `CutFrame 86`, so `Fh` is `codeEncode`d = `ep'(E138')` on `y86`,
      --  and `ah0` runs `codeDecode` (= `dp'` + `D26`) then `E138x`? Wait: `OddFullPass.P1LifeLoan.packet false 13 85` is `AhOdd 13 85 0 ++ ep'`,
      --  so `AhOdd 13 85 0` leaves `Fh` in `E138x`-encoded form, where `PackCutExit.placed_tripX` gives `run dp' [] (run ep' [] s1) = s1`!!):
      have hdp_s1 : run dp' [] (run ep' [] (StairField2V3SegSpec.zeroHigh (run (PackCutOddExit.AhOdd 14 85 0) mAh y86))) =
          StairField2V3SegSpec.zeroHigh (run (PackCutOddExit.AhOdd 14 85 0) mAh y86) := by
        -- Use `PackCutOddExit.oddRow_bits` + `PackCutExitBits.placed_trip_bits` directly on `run AhOdd 13 85 4`!
        let mAh4 := WindowFieldJourney.joinTapes (pkt88_f ++ pkt87_f ++ pkt86_f)
          (WindowFieldJourney.joinTapes (pkt88_f ++ pkt87_f) (WindowFieldJourney.joinTapes pkt88_f m88 m87) m86) mAh
        have hah4_eq : run (PackCutOddExit.AhOdd 14 85 0) mAh y86 =
            run (PackCutOddExit.AhOdd 14 85 4) mAh4 (pullIn r) := by
          have hsp : PackCutOddExit.AhOdd 14 85 4 = ((pkt88_f ++ pkt87_f) ++ pkt86_f) ++ PackCutOddExit.AhOdd 14 85 0 := by
            have hp1 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 88 2 := rfl
            have hp2 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 87 1 := rfl
            have hp3 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 86 1 := rfl
            have hp4 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 (0 + 1) := rfl
            have hreb_nil : ∀ a b, StairLoan.rebindMany a b [] = [] := fun a b => by induction a generalizing b with | nil => simp [StairLoan.rebindMany] | cons _ _ ih => cases b <;> simp [StairLoan.rebindMany, StairLoanField7Transport.rename_nil, ih]
            simp only [PackCutOddExit.AhOdd, pkt88_f, pkt87_f, pkt86_f, OddFullPass.P1LifeLoan.hostedGroup,
              OddFullPass.P1LifeLoan.placedGroups, OddFullPass.P1LifeLoan.groups, PacketSequence.program,
              Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil,
              ← hp1, ← hp2, ← hp3, ← hp4, Six505.rename_append, StairLoanField7Transport.rename_nil, PackCutShape.rebindMany_append, hreb_nil, List.append_assoc]
          rw [hsp]; simp only [mAh4, WindowFieldJourney.joined, y86, y87, y88]
        have hrh19 : ∀ i, Fh i ∉ StairSchedule.exclusiveRoles.drop 14 ++ OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 (4 + 1) := by
          intro i hm
          apply PackCutExitInst.rh0 i
          rcases List.mem_append.mp hm with hr | hh
          · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (by decide : 13 ≤ 14)).subset hr)
          · exact List.mem_append_right _ (hostPlan1542_group_sub false 13 85 (4 + 1) (by decide) _ hh)
        obtain ⟨x', hx', lx', hbits⟩ := PackCutOddExit.oddRow_bits 14 85 4 62 F.x (by decide) (by decide) (by decide)
          (Or.inr (by decide))
          (fun _ => StairField2V3Groups.groups_avoid_payload false 62 (by decide) (4 + 1) 85 (by decide))
          r (run (cut (xps k) 19) u19 s) _ mAh4 hrel19 (WindowFieldView.exitFrame 90 F.x _ hinv19)
          (by simp only [show (62 : Nat) ≠ 0 by decide, if_false]; rw [hx19, run_append]; exact hrr19.1)
          (fun z hz => by
            obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hz
            apply exitGroupsBefore_xps k 19 13 85 (4 + 1) (by simp) s ⟨F⟩ u19 (lowMap w0)
            refine List.mem_map.mpr ⟨w0, ?_, rfl⟩
            rcases List.mem_append.mp hw0 with hr | hh
            · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (by decide : 13 ≤ 14)).subset hr)
            · exact List.mem_append_right _ (hostPlan1542_group_sub false 13 85 (4 + 1) (by decide) w0 hh))
          (hostPlan1542_group_notRY false 13 85 (4 + 1) (by decide))
          Fh PackCutExitInst.sig0 hrh19 PackCutExitInst.off0 (fun i _ => PackCutExitInst.fp0 i)
          (by decide +kernel) PackCutExitInst.rs0 PackCutExitInst.fix0
        rw [hah4_eq]
        exact PackCutExitBits.placed_trip_bits Fh PackCutExitRows.inj0 _ x' hx' lx' (fun i => by
          have hlt : Fh i < base 4000 := by
            have hc : (List.finRange 10).all (fun j => decide (Fh j < base 4000)) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
            exact of_decide_eq_true (List.all_eq_true.mp hc i (List.mem_finRange i))
          simp only [StairField2V3SegSpec.zeroHigh, if_neg (Nat.not_le.mpr hlt)]
          exact hbits i) [] []
      rw [← hdp_s1, ← hz_ep, ← hF_uf, hF_comm]
      simp only [run_append, List.take_nil, List.drop_nil]
      exact PackCutTrip.placed_trip Fh PackCutExitRows.inj0 _ hleg_tail [] [] []
    -- 5. Apply `headMid ++ D26'` to `hah_eq`:
    have hy_mid_z : StairField2V3SegSpec.zeroHigh y_mid =
        run (headMid ++ D26') (FlagEntry.pfx (measurementCount headMid) mHead ++ mD26)
          (StairField2V3SegSpec.zeroHigh (run (PackCutOddExit.AhOdd 14 85 0) mAh y86)) := by
      have hy_sh : y_mid = run (headMid ++ D26') (FlagEntry.pfx (measurementCount headMid) mHead ++ mD26)
          (run (PackCutOddExit.AhOdd 14 85 0) mAh y86) := by
        dsimp only [y_mid, headMid, D26', mAh, mHead]
        rw [Stair44PointSecond.joinRecords, Stair44PointSecond.joinRecords, run_append]
      rw [hy_sh]; exact zeroHigh_run_comm (headMid ++ D26') hlow_hmD _ _
    have hE138_disj_hm : Disjoint (wires E138') (wires headMid) := by
      have hsub1 : E138'.Sublist (Rolling1588.codeEncodeAt true Fh) := by
        rw [Rolling1588.codeEncodeAt, PackCutTrip.E138_ep, Six505.rename_append]; exact List.sublist_append_left _ _
      have hsub2 : headMid.Sublist (PackCutExitRows.headX 62 450 ++ StairReplay.movedReverse w 431 19) := by
        have hm19 := PackCutExit.movedReverse_add w 431 10 9; rw [show 10 + 9 = 19 from rfl, show 431 + 10 = 441 from rfl] at hm19
        rw [hm19]; exact (List.Sublist.refl _).append (List.sublist_append_left _ _)
      exact Finset.disjoint_of_subset_left (PackCutSub.wires_sub hsub1) (Finset.disjoint_of_subset_right (PackCutSub.wires_sub hsub2) hdisj_Fh_431R)
    rw [hy_mid_z, hah_eq, Stair44PointSecond.joinRecords,
        ← Arithmetic.run_disjoint_commute E138' headMid hE138_disj_hm [] mHead, hhead_cancel, hE138_trip]
  have hs35_uf : ∀ q ∈ (List.range 35).map (fun i => ArchiveSeg87.rawPortsList.getD (122 + i) 0), u_z.basis q = false := by
    have hsub : ((List.range 35).map (fun i => ArchiveSeg87.rawPortsList.getD (122 + i) 0)).all
        (let zl := StairField2V3Decode.ZList 87; fun q => zl.contains q) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    obtain ⟨_, _, _, hz, _⟩ := StairField2V3Decode.zlist_zero 87 (by decide) F.x F.x_pos F.x_lt u_full huf_pre1
      (fun q h1 h2 => huf_pre2 q (by
        unfold scratchT; exact List.mem_filter.mpr ⟨by simp only [List.mem_append] at h1 ⊢; exact h1.elim (fun a => Or.inl (Or.inl a)) Or.inr, decide_eq_true h2⟩)) []
    intro q hq; dsimp only [u_z]; rw [hunp87_eq]
    exact hz q (List.contains_iff_mem.mp (List.all_eq_true.mp hsub q hq))
  exact ⟨u_z, hdec_uf, hs35_uf, hPstk_ymid, by rw [← hPstk_ymid]; exact hRstk_Pstk⟩


end ECDSAAdd.Entrant.OddStockLockstep

end

section
/-! ### Section 1: `TailB1WalkEndpoints` — 23-bank `d = false` `[45..440]` Open & Close Endpoints -/

namespace ECDSAAdd.Entrant.StairPacket.TailB1WalkEndpoints

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Secp256k1
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.StockArchiveBanks
open ECDSAAdd.Entrant.StairPacket.StockWalkWindow
open ECDSAAdd.Entrant.StairPacket.StockPlacedWindow
open ECDSAAdd.Entrant.StairPacket.StockBackWindow
open ECDSAAdd.Entrant.StairPacket.StockPlacedBack
open ECDSAAdd.Entrant.StairPacket.StockWalkEndpoints
open ECDSAAdd.Entrant.StairPacket.StockInverseReplay
open ECDSAAdd.Entrant.StairPacket.StockWalkPrefix
open ECDSAAdd.Entrant.StairPacket.WindowFieldMask
open ECDSAAdd.Entrant.StairPacket.ExteriorPorts
open ECDSAAdd.Entrant.StairPacket.TailB1
open ECDSAAdd.Entrant.StairPacket.TailB1Bank86
open ECDSAAdd.Entrant.FlagEntry

set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

attribute [local irreducible] run measurementCount wires renameProgram
  Rolling1588TickGap.forward Rolling1588.reverse Rolling1588.Integer.regularForward
  Shadow20.MixedWindow440.forward440Cut Shadow20.MixedWindow440.reverse440Cut Shadow20.MergeCut.forward440M Shadow20.MergeCut.reverse440M

theorem bank86_eq_cells : bank86 = Shadow20.MixedOrd425.bank86Cells := by
  have h : bank86List = ArchiveBoundary440.codePortsList.take 16 := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  simp only [bank86, Shadow20.MixedOrd425.bank86Cells, h]

theorem archives440_eq : Shadow20.MixedOrd425.archives440 = StockArchiveBanks.archives.toFinset ∪ bank86 := by
  simp only [Shadow20.MixedOrd425.archives440, bank86_eq_cells]
  rfl

theorem bank86_pool (q : Wire) (hq : q ∈ bank86) : q ∈ StockInverseReplay.pool := by
  have hok : bank86List.all (fun w => decide (16 ≤ w ∧ w ≤ 1812)) = true := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  have hb := of_decide_eq_true (List.all_eq_true.mp hok q (List.mem_toFinset.mp hq))
  exact List.mem_toFinset.mpr (PartialSites.range_pool q hb.1 hb.2)

theorem pool_reverse440 : wires Shadow20.MergeCut.reverse440M ⊆ StockInverseReplay.pool := by
  intro q hq
  have hb := PartialSites.inside q (PartialSites.reverse440_domain q hq)
  exact List.mem_toFinset.mpr (PartialSites.range_pool q hb.1 hb.2)

theorem bank86_bounds (q : Wire) (hq : q ∈ bank86) :
    (446 ≤ (q : Nat) ∧ (q : Nat) ≤ 455) ∨ (1630 ≤ (q : Nat) ∧ (q : Nat) ≤ 1639) := by
  have hok : bank86List.all (fun w => decide ((446 ≤ (w : Nat) ∧ (w : Nat) ≤ 455) ∨
      (1630 ≤ (w : Nat) ∧ (w : Nat) ≤ 1639))) = true := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  exact of_decide_eq_true (List.all_eq_true.mp hok q (List.mem_toFinset.mp hq))

theorem safe86 (n : Nat) (bound : 441 + n ≤ 512) :
    avoids (Rolling1588TickGap.forward false 441 n) bank86 ∧
    avoids (Rolling1588.reverse false 441 n) bank86 := by
  have step_free (k : Nat) (lo : 441 ≤ k) (hi : k < 512) :
      avoids (renameProgram (OB5.sig k) (TickRanges.tick base k)) bank86 ∧
      avoids (renameProgram (OB5.sig k) (W.ReverseCarry.compactReceiverTick base k)) bank86 ∧
      avoids (renameProgram (OB5.sig k) (Rolling1588.packAtTick false k)) bank86 ∧
      avoids (renameProgram (OB5.sig k) (Rolling1588.unpackAtTick false k)) bank86 := by
    have htick (P : Program) (hsub : wires P ⊆ (W.compactSkywalkTickLayout base k).wires.toFinset) :
        avoids (renameProgram (OB5.sig k) P) bank86 := by
      intro q hq used
      rw [renameProgram_support] at used
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp used
      have hb := bank86_bounds _ hq
      have hpw := W.compactSkywalkTick_width_bounds k hi
      have hprev : skywalkPoolPreviousId k = k - 1 := by unfold skywalkPoolPreviousId; split_ifs <;> omega
      rcases WideReference.layout_choices (W.compactSkywalkTickLayout base k) w (List.mem_toFinset.mp (hsub hw)) with h' | h' | h' | h' | h' | h'
      · simp only [W.compactSkywalkTickLayout] at h'; rw [h', hprev] at hb; unfold OB5.sig at hb; simp only [base, Wire] at hb; split_ifs at hb <;> omega
      · simp only [W.compactSkywalkTickLayout] at h'; rw [h'] at hb; unfold OB5.sig at hb; simp only [base, Wire] at hb; split_ifs at hb <;> omega
      · simp only [W.compactSkywalkTickLayout] at h'; rw [h'] at hb; unfold OB5.sig at hb; simp only [base, Wire] at hb; split_ifs at hb <;> omega
      · rw [W.compactSkywalkTick_a base k hi] at h'
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h'; have hjb := List.mem_range'_1.mp hj
        unfold OB5.sig at hb; simp only [base, Wire] at hb; split_ifs at hb <;> omega
      · rw [W.compactSkywalkTick_b base k hi] at h'
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h'; have hjb := List.mem_range'_1.mp hj
        unfold OB5.sig at hb; simp only [base, Wire] at hb; split_ifs at hb <;> omega
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h'; have hjb := List.mem_range'_1.mp hj
        unfold OB5.sig at hb; simp only [base, Wire] at hb; split_ifs at hb <;> omega
    have hpack (isPack : Bool) :
        avoids (renameProgram (OB5.sig k)
          (if isPack then Rolling1588.packAtTick false k else Rolling1588.unpackAtTick false k)) bank86 := by
      intro q hq used
      by_cases hdue : History5.packDue k = true
      · rw [renameProgram_support] at used
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp used
        have hpc := WindowCovered.pack_cells false k (by omega) hdue
        have hw' : ∃ r, k - 5 ≤ r ∧ r ≤ k - 1 ∧ (w = base r ∨ w = base (1028 + r)) := by
          cases isPack
          · exact hpc.2 w hw
          · exact hpc.1 w hw
        obtain ⟨r, hr1, hr2, he⟩ := hw'
        have hk5 : 445 ≤ k := by simp only [History5.packDue, decide_eq_true_eq] at hdue; omega
        have hb := bank86_bounds _ hq
        unfold OB5.sig at hb
        rcases he with rfl | rfl <;> (simp only [base, Wire] at hb; split_ifs at hb <;> omega)
      · have hne : k ≠ 5 := by omega
        have hemp : (if isPack then Rolling1588.packAtTick false k else Rolling1588.unpackAtTick false k) = [] := by
          cases isPack <;> simp [Rolling1588.packAtTick, Rolling1588.unpackAtTick, hne, hdue]
        rw [hemp, renameProgram, List.map_nil] at used
        simp [wires] at used
    exact ⟨htick _ ((TickRanges.tick_support base k hi base_pool_nodup).trans (W.repairedTick_support base k hi base_pool_nodup)),
      htick _ (W.ReverseCarry.compactReceiverTick_support base k hi base_pool_nodup),
      hpack true, hpack false⟩
  have aux : ∀ (i m : Nat), 441 ≤ i → i + m ≤ 512 →
      avoids (Rolling1588TickGap.forward false i m) bank86 ∧
      avoids (Rolling1588.reverse false i m) bank86 := by
    intro i m
    induction m generalizing i with
    | zero =>
      intro _ _
      exact ⟨fun _ _ h => by simp [Rolling1588TickGap.forward, wires] at h,
             fun _ _ h => by simp [Rolling1588.reverse, wires] at h⟩
    | succ m ih =>
      intro hlo hhi
      have hs := step_free i hlo (by omega)
      have hr := ih (i + 1) (by omega) (by omega)
      constructor
      · intro q hq used
        rw [Rolling1588TickGap.forward, wires_append, Finset.mem_union] at used
        rcases used with h1 | h2
        · rw [Six505.rename_append, wires_append, Finset.mem_union] at h1
          exact h1.elim (hs.1 q hq) (by
            have hi5 : i ≠ 5 := by omega
            have hi5' : i - 5 ≠ 0 := by omega
            have heq_pf : Rolling1588.Integer.packFirst base false i = Rolling1588.packAtTick false i := by
              simp only [Rolling1588.Integer.packFirst, Rolling1588.Integer.packAfter, Rolling1588.Integer.encode,
                Rolling1588.encodeAt, Rolling1588.codeEncodeAt, Rolling1588.packAtTick, hi5, hi5', if_false]
            rw [heq_pf]; exact hs.2.2.1 q hq)
        · exact hr.1 q hq h2
      · intro q hq used
        rw [Rolling1588.reverse, wires_append, Finset.mem_union] at used
        rcases used with h1 | h2
        · exact hr.2 q hq h1
        · rw [Six505.rename_append, wires_append, Finset.mem_union] at h2
          exact h2.elim (hs.2.2.2 q hq) (hs.2.1 q hq)
  exact aux 441 n (le_refl 441) bound

theorem pair86_pull (f : Equiv.Perm Wire) (fix22 : ExteriorPorts.Fixed f)
    (fix86 : ∀ q ∈ bank86List, f q = q) {d x rows a r}
    (h : Paired86 d x a r rows) :
    Paired86 d x (pullState f a) (pullState f r) rows := by
  have hpre86 : ∀ q, q ∉ bank86 → f q ∉ bank86 := by
    intro q hq hit
    have hm := List.mem_toFinset.mp hit
    have heq := f.injective (fix86 (f q) hm).symm
    exact hq (heq ▸ hit)
  have hmk : mask bank86 (pullState f r) (pullState f a) = pullState f (mask bank86 r a) := by
    apply State.extensionality _ _ (by rfl)
    funext q; simp only [mask, pullState]
    by_cases hq : q ∈ bank86
    · have hfq : f q = q := fix86 q (List.mem_toFinset.mp hq)
      simp only [if_pos hq, hfq]
    · simp only [if_neg hq, if_neg (hpre86 q hq)]
  refine ⟨?_, h.row86_lt, h.row86_chron, ?_, ?_⟩
  · rw [hmk]; exact ExteriorPorts.pairPull f f.injective fix22 h.paired22
  · intro i
    have hm : ArchiveSeg87.codePorts ⟨i.val, by omega⟩ ∈ bank86List :=
      List.mem_toFinset.mp ((bank86_mem_iff _).mpr ⟨i, rfl⟩)
    change a.basis (f (ArchiveSeg87.codePorts ⟨i.val, by omega⟩)) = _
    rw [fix86 _ hm]; exact h.actual86 i
  · intro i
    have hm : ArchiveSeg87.codePorts ⟨i.val, by omega⟩ ∈ bank86List :=
      List.mem_toFinset.mp ((bank86_mem_iff _).mpr ⟨i, rfl⟩)
    change r.basis (f (ArchiveSeg87.codePorts ⟨i.val, by omega⟩)) = _
    rw [fix86 _ hm]; exact h.stock86 i

theorem pair86_unpull (f : Equiv.Perm Wire) (fix22 : ExteriorPorts.Fixed f)
    (fix86 : ∀ q ∈ bank86List, f q = q) {d x rows a r}
    (h : Paired86 d x (pullState f a) (pullState f r) rows) :
    Paired86 d x a r rows := by
  have fix86_inv : ∀ q ∈ bank86List, f.symm q = q := fun q hq =>
    f.injective ((f.apply_symm_apply q).trans (fix86 q hq).symm)
  have h' := pair86_pull f.symm (ExteriorPorts.inverseFix fix22) fix86_inv h
  rwa [Stair44PlacedHead.unpull, Stair44PlacedHead.unpull] at h'

private theorem cast_codePort {b : State} {j : Fin 16} {h1 h2 : j.val < 157} {v : Bool}
    (h : b.basis (ArchiveBoundary440.codePorts ⟨j.val, h1⟩) = v) :
    b.basis (ArchiveBoundary440.codePorts ⟨j.val, h2⟩) = v := h

private theorem shadow440_core_of (x : Nat) (a b : State)
    (hsame : Shadow20.MixedOrd425.Same440 a b)
    (hfin : Shadow20.MixedChain425.mixedFinal440 x p a)
    (hst86 : ∀ row < 63145, ArchiveStockRows.Chronology 425 x p row → ∀ j : Fin 16,
      b.basis (ArchiveBoundary440.codePorts ⟨j.val, by omega⟩) =
        (CodecBitSliceVerify.get (StairArchiveNativeCut.canonical false false) j.val).testBit row)
    (hst22 : ∀ (bk : Shadow20.MixedGeo425.Bank) (row : Nat), row < 63145 →
      ArchiveStockRows.Chronology (Shadow20.MixedGeo425.bankTick bk) x p row →
      StockArchiveBanksW.nativeAt (Shadow20.MixedGeo425.siteAt ArchiveBoundary425.codePorts bk) false row b) :
    Paired86 false x a b (StockRowVector.rows x p) := by
  have hr86_lt : TailB1Bank86.row86 x < 63145 := hfin.2.1
  have hr86_chron : ArchiveStockRows.Chronology 425 x p (TailB1Bank86.row86 x) :=
    Shadow20.MixedChain425.key86_chronology x p (TailB1Bank86.row86 x) hfin.2.2.1
  refine ⟨⟨⟨hsame.1, ?_⟩, ?_, ?_, ?_⟩, hr86_lt, hr86_chron, ?_, ?_⟩
  · intro q hq22
    simp only [mask]
    by_cases hq86 : q ∈ bank86
    · simp only [if_pos hq86]
    · simp only [if_neg hq86]
      apply hsame.2
      rw [archives440_eq, Finset.mem_union, List.mem_toFinset]
      exact fun hit => hit.elim hq22 hq86
  · intro bk
    have hb := hfin.1 bk
    exact ⟨hb.1, Shadow20.MixedChain425.mixedKey425_chronology x p bk _ hb.2.1⟩
  · intro bk i
    have hnot86 : siteAt bk i ∉ bank86 := fun hm =>
      (bank86_disj _ (List.mem_toFinset.mp hm)).1 (StockArchiveBanks.mem bk i)
    change (mask bank86 b a).basis (siteAt bk i) = _
    simp only [mask, if_neg hnot86]
    exact (hfin.1 bk).2.2 i
  · intro bk i
    have hb := hfin.1 bk
    exact hst22 bk _ hb.1 (Shadow20.MixedChain425.mixedKey425_chronology x p bk _ hb.2.1) i
  · intro i; rw [← bank86_eq_boundary440 i]; exact cast_codePort (hfin.2.2.2 i)
  · intro i; rw [← bank86_eq_boundary440 i]; exact cast_codePort (hst86 (TailB1Bank86.row86 x) hr86_lt hr86_chron i)

private theorem shadow440_core (x : Nat) (good : Bounds x p) (raw : State) (m stockTape : List Bool)
    (stage : Rolling1588.Integer.Stage base false x p 45 raw.basis) :
    let s := pullState (OB5.sig 44) raw
    Paired86 false x
      (run Shadow20.MergeCut.forward440M m s)
      (run Shadow20.MixedOrd425.stockRef440 stockTape s)
      (StockRowVector.rows x p) := by
  intro s
  have hstr := Shadow20.MixedChain425.strongCut440 x good raw m stage
  have hnorm := Shadow20.MixedOrd425.normalized440Cut x good raw m stage
  have hcmp := Shadow20.MixedOrd425.comparison440 x good raw _ stockTape stage hstr.2.1
  rw [Shadow20.MergeCut.fwdRel440.run_eq m s]
  exact shadow440_core_of x _ _
    ⟨hnorm.1.trans hcmp.1.symm, fun q hq => (hnorm.2 q hq).trans (hcmp.2 q hq).symm⟩
    hstr.2.1
    (fun row hlt hch j => cast_codePort (Shadow20.MixedOrd425.stored440_bank86 x good raw stockTape stage row hlt hch j))
    (Shadow20.MixedOrd425.stored440 x good raw stockTape stage)

private theorem suffix_independent_false440 (n x : Nat) (good : Bounds x p) (bound : 441 + n ≤ 512)
    (s : State) (stage : Rolling1588.Integer.Stage base false x p 45 s.basis) (u v y z : List Bool) :
    let t := pullState (OB5.sig 44) s
    let old := Rolling1588TickGap.forward false 45 396
    let tail := Rolling1588TickGap.forward false 441 n
    run tail u (run old v t) = run tail y (run old z t) := by
  let t := pullState (OB5.sig 44) s
  let A := Rolling1588TickGap.forward false 45 396
  let B := Rolling1588TickGap.forward false 441 n
  let mix (v u : List Bool) := pfx (measurementCount A) v ++ u
  have eq := StockWalkWindow.steady false x good 45 (396 + n) (by decide) (by omega) s (mix v u) (mix z y) stage
  have hsp := StairRestSupport.forward_append false 396 45 n
  rw [show 45 + 396 = 441 from rfl] at hsp
  rw [hsp] at eq
  exact (Stair44PointSecond.joinRecords A B v u t).symm.trans (eq.trans (Stair44PointSecond.joinRecords A B z y t))

theorem windowFalse440 (n x : Nat) (good : Bounds x p) (bound : 441 + n ≤ 512) (raw : State)
    (stage : Rolling1588.Integer.Stage base false x p 45 raw.basis) (m stockTape : List Bool) :
    let s := pullState (OB5.sig 44) raw
    Paired86 false x
      (run (Shadow20.MergeCut.forward440M ++ Rolling1588TickGap.forward false 441 n) m s)
      (run (Rolling1588TickGap.forward false 45 (396 + n)) stockTape s)
      (StockRowVector.rows x p) := by
  let s := pullState (OB5.sig 44) raw
  have h0 := shadow440_core x good raw m m stage
  have hsafe22 : ExteriorPorts.Clear (Rolling1588TickGap.forward false 441 n) := fun q hq =>
    (StockArchiveBanks.safe false 441 n (by decide) bound q hq).1
  have hsafe86 : avoids (Rolling1588TickGap.forward false 441 n) bank86 := (safe86 n bound).1
  have onward := h0.through (Rolling1588TickGap.forward false 441 n) hsafe22 hsafe86
    (m.drop (measurementCount Shadow20.MergeCut.forward440M))
  have hsp := StairRestSupport.forward_append false 396 45 n
  rw [show 45 + 396 = 441 from rfl] at hsp
  simp only [hsp, run_append, run_take]
  rw [← suffix_independent_false440 n x good bound raw stage
    (m.drop (measurementCount Shadow20.MergeCut.forward440M)) m
    (stockTape.drop (measurementCount (Rolling1588TickGap.forward false 45 396))) stockTape]
  exact onward

theorem openedFalseB1 (n x : Nat) (nz : 0 < x) (lt : x < p) (bound : 441 + n ≤ 512) (s a : State) (m : List Bool)
    (stage : Rolling1588.Integer.Stage base false x p 1 s.basis) (input : pullState Stair44WalkMap.first a = s) :
    Paired86 false x (run (forwardFalseB1 n) m a) (run (Stair44WalkRun.forward false (425 + n)) m a)
      (StockRowVector.rows x p) := by
  have good := StockWalkEndpoints.bounds x nz lt
  let t := m.drop (measurementCount (StockWalkPrefix.first false))
  have rel := windowFalse440 n x good bound (StockWalkPrefix.regular false s m)
    (StockWalkPrefix.cut120 false x good s a m stage input).1 t t
  apply pair86_unpull Stair44WalkMap.rest StockPlacedWindow.fixed (fun q hq => (bank86_fixed q hq).2.2.2)
  have hnew : forwardFalseB1 n =
      StockWalkPrefix.first false ++
        renameProgram Stair44WalkMap.rest (Shadow20.MergeCut.forward440M ++ Rolling1588TickGap.forward false 441 n) := by
    simp only [forwardFalseB1, WindowWalkCosts.forward440, Stair44WalkRun.forward, StockWalkPrefix.first, Six505.rename_append, List.append_assoc]
  have hold : Stair44WalkRun.forward false (425 + n) =
      StockWalkPrefix.first false ++ renameProgram Stair44WalkMap.rest (Rolling1588TickGap.forward false 45 (396 + n)) := by
    have e := StairRestSupport.forward_append false 29 16 (396 + n)
    rw [show 16 + 29 = 45 from rfl] at e
    rw [show 425 + n = 29 + (396 + n) by omega]
    simp only [Stair44WalkRun.forward, StockWalkPrefix.first, e, Six505.rename_append, List.append_assoc]
  rw [hnew, hold, run_append, run_take, run_append, run_take,
      run_rename _ Stair44WalkMap.rest.injective, run_rename _ Stair44WalkMap.rest.injective,
      (StockWalkPrefix.cut120 false x good s a m stage input).2]
  exact rel

private theorem paired86_pool {x rows a ref b old}
    (actual : Paired86 false x a ref rows) (ghost : Paired86 false x b old rows)
    (agree : poolEq ref old) : poolEq a b := by
  intro q hq
  by_cases h22 : q ∈ StockArchiveBanks.archives
  · obtain ⟨k, j, rfl⟩ := StockArchiveBanks.bank_rep q h22
    have hnot86 : siteAt k j ∉ bank86 := fun hm => (bank86_disj _ (List.mem_toFinset.mp hm)).1 h22
    have ha := actual.paired22.custom k j; have hb := ghost.paired22.custom k j
    change (mask bank86 ref a).basis (siteAt k j) = _ at ha
    change (mask bank86 old b).basis (siteAt k j) = _ at hb
    simp only [mask, if_neg hnot86] at ha hb
    exact ha.trans hb.symm
  · by_cases h86 : q ∈ bank86
    · obtain ⟨i, rfl⟩ := (bank86_mem_iff q).mp h86
      exact (actual.actual86 i).trans (ghost.actual86 i).symm
    · exact (actual.agree_outside q h22 h86).trans ((agree q hq).trans (ghost.agree_outside q h22 h86).symm)

private theorem innerFalse440 (x : Nat) (good : Bounds x p) (raw a ref : State) (m : List Bool)
    (stage : Rolling1588.Integer.Stage base false x p 45 raw.basis)
    (pair : Paired86 false x a ref (StockRowVector.rows x p))
    (agree : poolEq ref (run Shadow20.MixedOrd425.stockRef440 [] (pullState (OB5.sig 44) raw))) :
    run Shadow20.MergeCut.reverse440M m a = run (Rolling1588.reverse false 45 396) m ref := by
  have ghost := shadow440_core x good raw [] [] stage
  have hcand : run Shadow20.MergeCut.reverse440M m (run Shadow20.MergeCut.forward440M [] (pullState (OB5.sig 44) raw)) =
      pullState (OB5.sig 44) raw := by
    rw [Shadow20.MergeCut.revRel440.run_eq, Shadow20.MergeCut.fwdRel440.run_eq]
    exact (Shadow20.MixedChain425.strongCut440 x good raw [] stage).2.2 m
  have hstk := StockInverseReplay.reverse_forward false x good 45 396 (by decide) (by decide) raw [] m stage
  exact StockInverseReplay.replay _ _ m a ref
    (run Shadow20.MergeCut.forward440M [] (pullState (OB5.sig 44) raw))
    (run Shadow20.MixedOrd425.stockRef440 [] (pullState (OB5.sig 44) raw)) _
    pool_reverse440 (PartialSites.pool_old false 45 396 (by decide) (by decide))
    (fun q off => pair.agree_outside q (fun h => off (archives_pool q h)) (fun h => off (bank86_pool q h)))
    pair.phase_eq ghost.phase_eq (paired86_pool pair ghost agree) agree hcand hstk

theorem closedFalseB1 (n x : Nat) (nz : 0 < x) (lt : x < p) (atCut : 441 + n ∈ [505, 506])
    (one a ref : State) (m enc : List Bool)
    (stage : Rolling1588.Integer.Stage base false x p 1 one.basis)
    (pair : Paired86 false x a ref (StockRowVector.rows x p))
    (agree : poolEq ref (run (Rolling1588TickGap.forward false 1 (440 + n)) enc one)) :
    ∃ old, run (backwardFalseB1 n) m a = run (Stair44WalkRun.backward false (425 + n)) old ref := by
  have good := StockWalkEndpoints.bounds x nz lt
  have bound : 441 + n ≤ 512 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at atCut; omega
  have atCut' : 16 + (425 + n) ∈ [425, 505, 506] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atCut ⊢; omega
  have hdec : run (Rolling1588TickGap.forward false 1 (440 + n)) enc one =
      run (Rolling1588TickGap.forward false 45 (396 + n)) [] (pullState (OB5.sig 44) (StockWalkPrefix.regular false one [])) := by
    have h := StockWalkEndpoints.decompose_false x (15 + n) good one enc stage (by omega)
    rw [show 425 + (15 + n) = 440 + n by omega, show 381 + (15 + n) = 396 + n by omega] at h
    exact h
  have ep := StockWalkEndpoints.move _ _ _ StockWalkEndpoints.rest_pool agree
    (by simpa only [show 15 + (425 + n) = 440 + n by omega] using
      StockWalkEndpoints.fixed_old false (425 + n) x good atCut' one stage enc) hdec
  have hst := StockWalkEndpoints.endpoint_stage false x good one stage
  let back440 := Rolling1588.reverse false 441 n ++ Shadow20.MergeCut.reverse440M
  let A := StockPlacedBack.R back440
  let B := StockPlacedBack.R (Rolling1588.reverse false 45 (396 + n))
  let tail := m.drop (measurementCount A)
  have hres : run back440 m (pullState Stair44WalkMap.rest a) =
      run (Rolling1588.reverse false 45 (396 + n)) m (pullState Stair44WalkMap.rest ref) := by
    have hp := pair86_pull Stair44WalkMap.rest StockPlacedWindow.fixed (fun q hq => (bank86_fixed q hq).2.2.2) pair
    have hth := hp.through (Rolling1588.reverse false 441 n)
      (fun q hq => (StockArchiveBanks.safe false 441 n (by decide) bound q hq).2) (safe86 n bound).2 m
    have pools := StockBackWindow.pool_run (PartialSites.pool_old false 441 n (by decide) bound) ep m
    have hfsp := StairRestSupport.forward_append false 396 45 n
    have hrsp := StairRestSupport.reverse_append false 396 45 n
    rw [show 45 + 396 = 441 from rfl] at hfsp hrsp
    simp only [hfsp, run_append, run_take, List.drop_nil] at pools
    have hcan := StockBackWindow.tail_cancel false x 45 396 n good (by decide) bound (StockWalkPrefix.regular false one []) hst m
    rw [show 45 + 396 = 441 from rfl] at hcan
    rw [hcan] at pools
    rw [show Rolling1588TickGap.forward false 45 396 = Shadow20.MixedOrd425.stockRef440 from rfl] at pools
    simp only [back440, hrsp, run_append, run_take]
    exact innerFalse440 x good (StockWalkPrefix.regular false one []) _ _ _ hst hth pools
  have eq : run A m a = run B m ref := by
    apply MappedCompressed.pullState_perm_injective Stair44WalkMap.rest
    simp only [A, B, StockPlacedBack.R, run_rename _ Stair44WalkMap.rest.injective]
    exact hres
  have hsplit : backwardFalseB1 n = A ++ StockPlacedBack.remaining false := by
    simp only [backwardFalseB1, WindowWalkCosts.backward440, A, back440, StockPlacedBack.R, StockPlacedBack.remaining,
      Six505.rename_append, List.append_assoc]
  have hold : Stair44WalkRun.backward false (425 + n) = B ++ StockPlacedBack.remaining false := by
    have e := StairRestSupport.reverse_append false 29 16 (396 + n)
    rw [show 16 + 29 = 45 from rfl] at e
    rw [show 425 + n = 29 + (396 + n) by omega]
    simp only [Stair44WalkRun.backward, B, StockPlacedBack.R, StockPlacedBack.remaining, e,
      Six505.rename_append, List.append_assoc]
  refine ⟨pfx (measurementCount B) m ++ tail, ?_⟩
  rw [hsplit, hold, Stair44PointSecond.joinRecords, run_append, run_take]
  exact congrArg (run (StockPlacedBack.remaining false) tail) eq

end ECDSAAdd.Entrant.StairPacket.TailB1WalkEndpoints

end

section
/-! ### Section 2: `FieldBank86Proof` — `frame86_of_cut` for `FieldBank86_1542` (wire `1609`, `Q = 1,542`) -/

namespace ECDSAAdd.Entrant.StairPacket.FieldBank86Proof

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Secp256k1
open ECDSAAdd.Arithmetic.BalancedField
open ECDSAAdd.Entrant.StairConcreteAssembly
open ECDSAAdd.Entrant.StairField2V3Seg
open ECDSAAdd.Entrant.StairField2V3Entry
open ECDSAAdd.Entrant.StairField2V3LastRecX
open ECDSAAdd.Entrant.StairArchiveRelease
open ECDSAAdd.Entrant.StairArchiveNativeCut
open ECDSAAdd.Entrant.StairArchiveTen
open ECDSAAdd.Entrant.StairArchiveAllPorts
open ECDSAAdd.Entrant.CodecBitSliceVerify
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.WindowFieldMask
open ECDSAAdd.Entrant.StairPacket.WindowFieldView
open ECDSAAdd.Entrant.StairPacket.WindowFieldHistory
open ECDSAAdd.Entrant.StairPacket.TailB1
open ECDSAAdd.Entrant.StairPacket.TailB1Bank86
open ECDSAAdd.Entrant.StairPacket.FieldBank86_1542

set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

attribute [local irreducible] run measurementCount wires renameProgram
  StairArchiveNativeCut.canonical inputCols outputCols CodecBitSliceVerify.get

private theorem lookup_ok86 (l h : Bool) : WindowFieldView.lookup l h = true := by
  cases l <;> cases h <;> decide +kernel

private theorem field86_hist_geom :
    (List.range 16).all (fun q =>
      decide (FieldBank86_1542.fieldPort 86 q = OB5.sig 511 (History5.historyMap base
        (5 * (86 + if 8 ≤ q then 1 else 0)) (WindowFieldView.lane q)))) = true := by
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

private theorem field86_hole_geom :
    (List.range' 17 104).all (fun q =>
      decide (FieldBank86_1542.fieldPort 86 q = OB5.sig 511 (base (Placement5.H (8 + (q - 17)))))) = true := by
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

private theorem field86_tag_geom : FieldBank86_1542.fieldPort 86 16 = 1609 := by
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

private theorem upper_zero105 (b1 b2 : Bool) :
    (List.range' 16 105).all (fun q =>
      CodecBitSliceVerify.get (StairArchiveNativeCut.canonical b1 b2) q == 0) = true := by
  cases b1 <;> cases b2 <;> decide +kernel

theorem field86_disj_all :
    ∀ q ∈ Finset.range 121,
      q ≠ 16 →
      FieldBank86_1542.fieldPort 86 q ∉ StairPhysicalLayout.futurePayload 62 ∧
      StairField2V3RecScratch.Off (FieldBank86_1542.fieldPort 86 q) ∧
      FieldBank86_1542.fieldPort 86 q ∉ OddStockLockstep.ryWires := by
  have hc : (List.range 121).all (fun q =>
      q == 16 ||
      (OddStockLockstep.notRY (FieldBank86_1542.fieldPort 86 q) &&
       decide (FieldBank86_1542.fieldPort 86 q ∉ StairField2V3RecScratch.E ∧
         (∀ i : Fin 8, FieldBank86_1542.fieldPort 86 q ≠ Prefix1590.payload0 i)))) = true := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  have hfp : (StairPhysicalLayout.futurePayload 62).all (fun w =>
      (List.range 121).all (fun q => q == 16 || decide (FieldBank86_1542.fieldPort 86 q ≠ w))) = true := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  intro q hq hne
  have h1 := List.all_eq_true.mp hc q (List.mem_range.mpr (Finset.mem_range.mp hq))
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, hne, false_or] at h1
  have h2 := of_decide_eq_true h1.2
  refine ⟨fun hm => ?_, ⟨h2.1, h2.2⟩, (OddStockLockstep.notRY_iff _).mp h1.1⟩
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp hfp _ hm) q (List.mem_range.mpr (Finset.mem_range.mp hq))
  simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or] at h3
  exact of_decide_eq_true h3 rfl

def fastArchivesB1 : List Wire :=
  (List.finRange 22).flatMap fun b => (List.finRange 16).map fun j =>
    Shadow20.MixedGeo425.site 425 (Shadow20.MixedGeo425.swap j) (Shadow20.MixedGeo425.bankTick b + 5 + Shadow20.MixedGeo425.offset j)

def archMaskB1 : Nat :=
  205773114712187275122282265934791413813420215621712550732330282936421861615341504830721758804812696905997047567991879243154260973295958279243708959523288594013518545905993913633569269453280225968157286990398730609330441861752442487198254022636496759831238613440287824346926034004004376649916973442098720516808352251756788291860823971818874830656259962512440051776863813670113903230165817217979049571514912859743563873461112438200257990007315107591333517357884703997904537005488397533530479226735417915198573152133345012656071811862347323057111040

def notArchB1 (q : Wire) : Bool :=
  !archMaskB1.testBit q

theorem not_mem_archives_of_notArchB1 (q : Wire) (h : notArchB1 q = true) :
    q ∉ StockArchiveBanks.archives := by
  intro hq
  have hchk : fastArchivesB1.all (fun w => archMaskB1.testBit w) = true := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  have heq : StockArchiveBanks.archives = fastArchivesB1 := by
    unfold StockArchiveBanks.archives Shadow20.MixedGeo425.archives fastArchivesB1
    apply List.flatMap_congr; intro b _
    apply List.map_congr_left; intro j _
    exact (Shadow20.MixedGeo425.bank_site b j).1
  rw [heq] at hq
  have ht := List.all_eq_true.mp hchk q hq
  simp [notArchB1, ht] at h

theorem field86_avoids_archives :
    ∀ q ∈ Finset.range 121, FieldBank86_1542.fieldPort 86 q ∉ StockArchiveBanks.archives := by
  have hc : (List.range 121).all (fun q => notArchB1 (FieldBank86_1542.fieldPort 86 q)) = true := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  intro q hq
  exact not_mem_archives_of_notArchB1 _ (List.all_eq_true.mp hc q (List.mem_range.mpr (Finset.mem_range.mp hq)))

theorem frame86_of_cut (c x row : Nat) (hr : row < 63145)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (tr : TraceOK x origin) (chron : ArchiveStockRows.Chronology 425 x p row)
    (X Y : Fp) (ideal actual : State)
    (cf : Rolling1588.CutFrame c origin X Y (pullState (OB5.sig 511) ideal))
    (htag : actual.basis 1609 = false)
    (view : ∀ q ∈ Finset.range 121, q ≠ 16 → actual.basis (FieldBank86_1542.fieldPort 86 q) = ideal.basis (FieldBank86_1542.fieldPort 86 q)) :
    FieldBank86_1542.frameB 86 row (WindowFieldView.boundaryCols 86 c) actual := by
  intro q hq
  have hlt : q < 121 := Finset.mem_range.mp hq
  by_cases low : q < 16
  · rw [view q hq (by omega)]
    have hloc := of_decide_eq_true (List.all_eq_true.mp field86_hist_geom q (List.mem_range.mpr low))
    have hif : (if 8 ≤ q then 1 else 0) = (if WindowFieldView.high q = true then 1 else 0) := by
      simp [WindowFieldView.high]
    have hbyte := WindowFieldHistory.ot_cut_byte BalancedField.centerWord c 86 x row
      (by decide) (by decide) hr origin ctx tr chron X Y (pullState (OB5.sig 511) ideal) cf
      (WindowFieldView.high q) (WindowFieldView.lane q)
    change ideal.basis (OB5.sig 511 (History5.historyMap base (5 * (86 + if WindowFieldView.high q then 1 else 0)) (WindowFieldView.lane q))) = _ at hbyte
    rw [hloc, hif, hbyte]
    have hcol := beq_iff_eq.mp (List.all_eq_true.mp
      (lookup_ok86 (decide (c ≤ 86)) (decide (c ≤ 87))) q (List.mem_range.mpr low))
    unfold WindowFieldView.boundaryCols
    rw [show (86 : Nat) + 1 = 87 from rfl, hcol]
    cases WindowFieldView.high q <;> simp
  · by_cases h16 : q = 16
    · subst h16
      have hmem : (16 : Nat) ∈ List.range' 16 105 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
      have hzero := beq_iff_eq.mp (List.all_eq_true.mp (upper_zero105 (decide (c ≤ 86)) (decide (c ≤ 87))) 16 hmem)
      rw [field86_tag_geom, htag]
      unfold WindowFieldView.boundaryCols
      rw [show (86 : Nat) + 1 = 87 from rfl, hzero, Nat.zero_testBit]
    · rw [view q hq h16]
      have hmem : q ∈ List.range' 17 104 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
      have hmem105 : q ∈ List.range' 16 105 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
      have hloc := of_decide_eq_true (List.all_eq_true.mp field86_hole_geom q hmem)
      have hclean := Rolling1588.cutFrame_zero_region c origin ctx X Y _ cf (Placement5.H (8 + (q - 17)))
        (Or.inr (Placement5.H_region (8 + (q - 17)) (by omega)))
      change ideal.basis (OB5.sig 511 (base (Placement5.H (8 + (q - 17))))) = false at hclean
      have hzero := beq_iff_eq.mp (List.all_eq_true.mp (upper_zero105 (decide (c ≤ 86)) (decide (c ≤ 87))) q hmem105)
      rw [hloc, hclean]; unfold WindowFieldView.boundaryCols; rw [show (86 : Nat) + 1 = 87 from rfl, hzero, Nat.zero_testBit]

end ECDSAAdd.Entrant.StairPacket.FieldBank86Proof

end

/-! ### Section 3: `Seg87Core` — Replacing Ticks `425..439` + Bank-86 Archive Inside `seg 87->62` -/

namespace ECDSAAdd.Entrant.StairPacket.Seg87Core

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Secp256k1
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairConcreteAssembly
open ECDSAAdd.Entrant.StairPhysicalLayout
open ECDSAAdd.Entrant.StairField2V3Seg
open ECDSAAdd.Entrant.StairField2V3Delta
open ECDSAAdd.Entrant.StairField2V3Replay
open ECDSAAdd.Entrant.StairField2V3LastRecX
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Shadow15End
open ECDSAAdd.Entrant.StairPacket.Shadow15End.EnterJ15E
open ECDSAAdd.Entrant.StairPacket.Shadow15End.NativeJ15E
open ECDSAAdd.Entrant.StairPacket.Shadow15End.LeaveCut15E
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow440
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow425 (e4)
open ECDSAAdd.Entrant.StairPacket.WindowFieldMask
open ECDSAAdd.Entrant.StairPacket.TailB1
open ECDSAAdd.Entrant.StairPacket.TailB1Bank86
open ECDSAAdd.Entrant.StairPacket.FieldBank86Proof
open ECDSAAdd.Entrant.CodecBitSliceVerify

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

attribute [local irreducible] run measurementCount wires renameProgram
  Shadow20.MixedWindow440.forward440Cut Shadow20.MixedWindow440.reverse440Cut
  core425FC core425RC core425FD core425RD ArchiveSeg87.loadP ArchiveSeg87.restoreP FieldBank86_1542.oten1542
  StairArchiveNativeCut.canonical StairArchiveNativeCut.middle

private theorem phase_chain_eq {a b c d e f g : Bool}
    (h1 : (a ^^ b) = (c ^^ d)) (h2 : (c ^^ d) = (e ^^ f))
    (h3 : (g ^^ d) = (e ^^ f)) (h5 : b = d) : a = g := by
  rcases h5 with rfl; rw [h2, ← h3] at h1; cases a <;> cases g <;> cases b <;> simp_all

private theorem phase_xor_eq {a b c : Bool} (h : (a ^^ c) = (b ^^ c)) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Exact wire-by-wire identity connecting `phiSeg87` with `segmentMap 87` on `coreDomList`. -/
theorem phiSeg87_eq_seg87 : ∀ q ∈ coreDomList,
    phiSeg87 q = StairPhysicalLayout.segmentMap 87 (OB5.sig 439 q - 16) := by
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

/-- `segmentMap 87` and `midSegmentMap 87` agree on every tick `≥ 425` wire. -/
theorem seg87_eq_mid (q : Nat) (hne : q ≠ 424) :
    StairPhysicalPrimitives.midSegmentMap 87 q = StairPhysicalLayout.segmentMap 87 q :=
  StairPhysicalPrimitives.midSegmentMap_eq 87 (by decide) q (by unfold startFor; omega)

private theorem tick_seg_eq_mid (k : Nat) (hk1 : 426 ≤ k) (hk2 : k ≤ 440) :
    W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) k =
    W.compactSkywalkTick (StairPhysicalPrimitives.midSegmentMap 87) k := by
  have hlay : W.compactSkywalkTickLayout (StairPhysicalLayout.segmentMap 87) k =
      W.compactSkywalkTickLayout (StairPhysicalPrimitives.midSegmentMap 87) k := by
    have hprev : skywalkPoolPreviousId k ≠ 424 := by unfold skywalkPoolPreviousId; split_ifs <;> omega
    have hpw : W.compactSkywalkTickPreWidth k = 513 - k := by
      have hall : (List.range' 426 15).all (fun j => decide (W.compactSkywalkTickPreWidth j = 513 - j)) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact of_decide_eq_true (List.all_eq_true.mp hall k (List.mem_range'_1.mpr ⟨hk1, by omega⟩))
    unfold W.compactSkywalkTickLayout
    dsimp only
    congr 1
    · exact (seg87_eq_mid k (by omega)).symm
    · exact (seg87_eq_mid (k + W.compactSkywalkTickPreWidth k) (by omega)).symm
    · exact (seg87_eq_mid (1028 + k) (by omega)).symm
    · exact (seg87_eq_mid (skywalkPoolPreviousId k) hprev).symm
    · exact (seg87_eq_mid (k + W.compactSkywalkTickPreWidth k - 1) (by omega)).symm
    · exact (seg87_eq_mid (770 + W.compactSkywalkTickPreWidth k - 1) (by omega)).symm
    · apply List.map_congr_left; intro id hid; exact (seg87_eq_mid id (by have := (List.mem_range'_1.mp hid).1; omega)).symm
    · apply List.map_congr_left; intro id hid; exact (seg87_eq_mid id (by have := (List.mem_range'_1.mp hid).1; omega)).symm
    · apply List.map_congr_left; intro id hid; exact (seg87_eq_mid id (by have := (List.mem_range'_1.mp hid).1; omega)).symm
  unfold W.compactSkywalkTick W.compactSkywalkTickCleanup W.compactSkywalkTickARelease W.compactSkywalkTickBRelease
  rw [hlay]

/-- `orientRails` preserves `SkywalkTrace.trace n` identically for any `n`. -/
theorem trace_orientRails (n : Nat) (r : SkywalkRails.State) (hodd : (r.a + r.b) % 2 = 1) :
    SkywalkTrace.trace n (StairBridgeDomain.orientRails r) = SkywalkTrace.trace n r := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [SkywalkTrace.trace, StairFirstTickV3.code_orientRails r hodd, StairFirstTickV3.next_orientRails r hodd]

/-- Bank-86 row index is valid (`< 63145`) and encodes `key86 x p` for every `Bounds x p`. -/
theorem row86_spec (x : Nat) (good : Bounds x p) :
    TailB1Bank86.row86 x < 63145 ∧
    StockCanonicalRow.Encodes (Shadow20.MixedChain425.key86 x p) (TailB1Bank86.row86 x) ∧
    ArchiveStockRows.Chronology 425 x p (TailB1Bank86.row86 x) := by
  obtain ⟨s1, hs1⟩ := StairField2V3LastStage.stage1_exists x good.nonzero good.small
  have hst1 : Rolling1588.Integer.Stage base false x p 1 s1.basis :=
    ⟨s1, hs1, by simp [Rolling1588.Integer.encodePrefix, Rolling1588.Integer.packAfter, History5.packDue, run]⟩
  have h45 := Rolling1588.Integer.regularForward_spec base false base_pool_nodup
    (by intro j _; simp [base]) x p 1 44 good.positive good.nonzero good.odd good.cap
    good.gap good.small good.coprime (by decide) s1 [] hst1
  have hstr := Shadow20.MixedChain425.strong440 x good _ [] h45.2
  exact ⟨hstr.2.1.2.1, hstr.2.1.2.2.1, Shadow20.MixedChain425.key86_chronology x p _ hstr.2.1.2.2.1⟩

/-- Lifting any run-equality `run P = run Q` across an injective pool map `f`. -/
theorem run_rename_congr_pool (f : Wire → Wire) (S : Finset Wire)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    (P Q : Program) (hP : wires P ⊆ S) (hQ : wires Q ⊆ S)
    (heq : run P = run Q) (m : List Bool) (s : State) :
    run (renameProgram f P) m s = run (renameProgram f Q) m s := by
  let raw : State := pullState f s
  have rP := run_rename_pool f S hinj P hP m raw s rfl (fun _ _ => rfl)
  have rQ := run_rename_pool f S hinj Q hQ m raw s rfl (fun _ _ => rfl)
  rw [heq] at rP
  apply State.extensionality
  · exact rP.1.trans rQ.1.symm
  · funext w
    by_cases hmem : ∃ q ∈ S, f q = w
    · obtain ⟨q, hq, rfl⟩ := hmem
      exact (rP.2 q hq).trans (rQ.2 q hq).symm
    · have hnotP : w ∉ wires (renameProgram f P) := by
        rw [renameProgram_support]; intro h; obtain ⟨q, hq, eq⟩ := Finset.mem_image.mp h
        exact hmem ⟨q, hP hq, eq⟩
      have hnotQ : w ∉ wires (renameProgram f Q) := by
        rw [renameProgram_support]; intro h; obtain ⟨q, hq, eq⟩ := Finset.mem_image.mp h
        exact hmem ⟨q, hQ hq, eq⟩
      rw [run_preserves_outside _ m s w hnotP, run_preserves_outside _ m s w hnotQ]

/-- Disjointness of `bank86` from all non-row0 pieces of `cutRow0_B1` / `cutRow0Pk_B1`. -/
theorem bank86_clear_tail_div :
    avoids (StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf 426)) 441 9 ++
      checkpointPrimitives.orient 450 ++
      renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450) ++
      checkpointPrimitives.pack 62 ++
      renameProgram (MeasuredCodec5.label (History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf 426)) 425)) PackCutTrip.E138 ++
      StairLoan.rebindMany (StairSchedule.exclusiveRoles.drop 14) (OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5)
        (renameProgram (OB5.sig 511) (renameProgram (shifted (Placement5.pi 85)) (PackCutOdd.oddBasePacketTail 14 85))) ++
      OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 88 2) bank86 := by
  have hm9 : avoids (StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap 87) 441 9) bank86 := by
    have hchk : (List.range' 441 9).all (fun j =>
        (fun ws : List Wire => bank86List.all (fun q => !ws.contains q && decide (History5.packDue j = true → ∀ k : Fin 10, q ≠ History5.historyMap (StairPhysicalPrimitives.midSegmentMap 87) (j - 5) k))) (W.compactSkywalkTickLayout (StairPhysicalPrimitives.midSegmentMap 87) j).wires) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro q hq used
    have hall : ∀ j ∈ List.range' 441 9,
        q ∉ (W.compactSkywalkTickLayout (StairPhysicalPrimitives.midSegmentMap 87) j).wires ∧
        (History5.packDue j = true → ∀ k : Fin 10, q ≠ History5.historyMap (StairPhysicalPrimitives.midSegmentMap 87) (j - 5) k) := by
      intro j hj
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk j hj) q (List.mem_toFinset.mp hq)
      generalize (W.compactSkywalkTickLayout (StairPhysicalPrimitives.midSegmentMap 87) j).wires = ws at h1 ⊢
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
      exact ⟨fun hm => by have := List.contains_iff_mem.mpr hm; rw [h1.1] at this; exact Bool.false_ne_true this, h1.2⟩
    have aux : ∀ (i n : Nat), 441 ≤ i → i + n ≤ 450 →
        q ∉ wires (StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap 87) i n) := by
      intro i n
      induction n generalizing i with
      | zero => intro _ _; simp [StairReplay.movedForward, wires]
      | succ n ih =>
        intro hlo hhi hmem
        simp only [StairReplay.movedForward, wires_append, Finset.mem_union] at hmem
        have hj := hall i (List.mem_range'_1.mpr ⟨hlo, by omega⟩)
        rcases hmem with (ht | hp) | hr
        · exact hj.1 (List.mem_toFinset.mp (((TickRanges.tick_support _ i (by omega)
            (StairPhysicalPrimitives.midSegmentMap_pool_nodup 87 (by decide))).trans
            (W.repairedTick_support _ i (by omega)
            (StairPhysicalPrimitives.midSegmentMap_pool_nodup 87 (by decide)))) ht))
        · by_cases hdue : History5.packDue i = true
          · obtain ⟨_, k, eq⟩ := StairPhysicalPrimitives.packFirst_wires _ i (by omega) q hp
            exact hj.2 hdue k eq
          · obtain ⟨hd, _⟩ := StairPhysicalPrimitives.packFirst_wires _ i (by omega) q hp
            exact absurd hd hdue
        · exact ih (i + 1) (by omega) (by omega) hr
    exact aux 441 9 (le_refl 441) (le_refl 450) used
  have hmid : avoids (checkpointPrimitives.orient 450 ++
      renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450) ++
      checkpointPrimitives.pack 62 ++
      renameProgram (MeasuredCodec5.label (History5.historyMap (StairPhysicalPrimitives.midSegmentMap 87) 425)) PackCutTrip.E138) bank86 := by
    have h1 : StairWireCheck.allSites (fun w => !bank86List.contains w) (checkpointPrimitives.orient 450) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have h2 : StairWireCheck.allSites (fun w => !bank86List.contains w) (renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450)) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have h3 : (rowSites 62).all (fun w => !bank86List.contains w) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have h4 : StairWireCheck.allSites (fun w => !bank86List.contains w) (renameProgram (MeasuredCodec5.label (History5.historyMap (StairPhysicalPrimitives.midSegmentMap 87) 425)) PackCutTrip.E138) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro q hq used
    simp only [wires_append, Finset.mem_union] at used
    rcases used with ((u | u) | u) | u
    · have s := StairWireCheck.allSites_sound _ _ h1 q u; simp [List.contains_iff_mem, List.mem_toFinset.mp hq] at s
    · have s := StairWireCheck.allSites_sound _ _ h2 q u; simp [List.contains_iff_mem, List.mem_toFinset.mp hq] at s
    · have s := List.all_eq_true.mp h3 q (StairPhysicalPhase.pack_inside 62 (by decide) q u); simp [List.contains_iff_mem, List.mem_toFinset.mp hq] at s
    · have s := StairWireCheck.allSites_sound _ _ h4 q u; simp [List.contains_iff_mem, List.mem_toFinset.mp hq] at s
  have hpkt_free : ∀ (d : Bool) (j : Nat), j ∈ [85, 88, 89] →
      avoids (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 d 14 j 1) bank86 := by
    intro d j hj q hq used
    have hsub := OddFullPass.P1LifeLoan.hostedGroup_wires_sub OddFullPass.P1LifeLoan.hostPlan1542 d 14 j 1 (by decide) used
    rcases StairWireCheck.rebindMany_support (StairSchedule.exclusiveRoles.drop 14)
        (OddFullPass.P1LifeLoan.hostPlan1542.group d 14 j 1) _ _ hsub with hhost | hrole | hinner
    · have hno : ∀ (d' : Bool) (j' : Nat), j' ∈ [85, 88, 89] →
          bank86List.all (fun w => decide (w ∉ OddFullPass.P1LifeLoan.hostPlan1542.group d' 14 j' 1)) = true := by
        intro d' j' hj'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
        rcases hj' with rfl | rfl | rfl <;> cases d' <;> (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact of_decide_eq_true (List.all_eq_true.mp (hno d j hj) q (List.mem_toFinset.mp hq)) hhost
    · have hno : bank86List.all (fun w => decide (w ∉ StairSchedule.exclusiveRoles)) = true := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact of_decide_eq_true (List.all_eq_true.mp hno q (List.mem_toFinset.mp hq)) (List.mem_of_mem_drop hrole)
    · have hinner' := StairLoanGroupSupport.placedGroups_sub d 14 (by decide) j 1 hinner
      have hpk : wires (renameProgram (OB5.sig 511) (Rolling1588.groups d j 1)) =
          wires (renameProgram (OB5.sig 511) (Rolling1588.packet d j)) := by
        cases d <;> simp [Rolling1588.groups, PacketSequence.program, Six505.rename_append, wires_append]
      change q ∈ wires (renameProgram (OB5.sig 511) (Rolling1588.groups d j 1)) at hinner'
      rw [hpk, renameProgram_support] at hinner'; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hinner'
      rw [Rolling1588.packet, renameProgram_support] at hv; obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hv
      have hcov := StairArchiveInactive.cover_read j
        (Rolling1588.basePacket_readSites_support d j (by simp at hj; omega) hw')
      have hmiss : ∀ (j' : Nat), j' ∈ [85, 88, 89] →
          (StairArchiveInactive.cover j').all (fun w0 => !bank86List.contains (OB5.sig 511 (shifted (Placement5.pi j') w0))) = true := by
        intro j' hj'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
        rcases hj' with rfl | rfl | rfl <;> (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      have h1' := List.all_eq_true.mp (hmiss j hj) w' hcov
      rw [eq] at h1'; simp [List.contains_iff_mem, List.mem_toFinset.mp hq] at h1'
  have h85 : avoids (StairLoan.rebindMany (StairSchedule.exclusiveRoles.drop 14) (OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5)
      (renameProgram (OB5.sig 511) (renameProgram (shifted (Placement5.pi 85)) (PackCutOdd.oddBasePacketTail 14 85)))) bank86 := by
    intro q hq used
    apply hpkt_free true 85 (by simp) q hq
    have hsub : (StairLoan.rebindMany (StairSchedule.exclusiveRoles.drop 14) (OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5)
        (renameProgram (OB5.sig 511) (renameProgram (shifted (Placement5.pi 85)) (PackCutOdd.oddBasePacketTail 14 85)))).Sublist
        (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 85 1) := by
      have hp1 : OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 1 := rfl
      rw [hp1]
      have hhd := PackCutOdd.oddBasePacket_true_head 14 85
      unfold OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.placedGroups OddFullPass.P1LifeLoan.groups
        PacketSequence.program OddFullPass.P1LifeLoan.packet
      simp only [↓reduceIte, List.append_nil, hhd, Six505.rename_append, PackCutShape.rebindMany_append]
      exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
    exact PackCutSub.wires_sub hsub q used
  have h88 : avoids (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 88 2) bank86 := by
    have hsp : OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 88 2 =
        OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 88 1 ++
        OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 89 1 := by
      have hp1 : OddFullPass.P1LifeLoan.hostPlan1542.group true 14 88 2 = OddFullPass.P1LifeLoan.hostPlan1542.group true 14 88 1 := rfl
      have hp2 : OddFullPass.P1LifeLoan.hostPlan1542.group true 14 88 2 = OddFullPass.P1LifeLoan.hostPlan1542.group true 14 89 1 := rfl
      simp only [OddFullPass.P1LifeLoan.hostedGroup, OddFullPass.P1LifeLoan.placedGroups,
        OddFullPass.P1LifeLoan.groups, PacketSequence.program, ↓reduceIte, ← hp1, ← hp2,
        PackCutShape.rebindMany_append, Six505.rename_append, List.append_nil, List.append_assoc]
    intro q hq used; rw [hsp, wires_append, Finset.mem_union] at used
    exact used.elim (hpkt_free true 88 (by simp) q hq) (hpkt_free true 89 (by simp) q hq)
  intro q hq used
  simp only [show StairPhysicalPrimitives.segmentOf 426 = 87 by decide, wires_append, Finset.mem_union] at used
  rcases used with ((((((u | u) | u) | u) | u) | u) | u)
  · exact hm9 q hq u
  · exact hmid q hq (by simp [wires_append, u])
  · exact hmid q hq (by simp [wires_append, u])
  · exact hmid q hq (by simp [wires_append, u])
  · exact hmid q hq (by simp [wires_append, u])
  · exact h85 q hq u
  · exact h88 q hq u

/-- `bank86` avoidance for all remaining rows `62 -> 47 -> 32 -> 22 -> 12 -> terminal`, `unprefix`,
    `betweenOdd`, `post`. -/
theorem bank86_clear_after_row0_div :
    avoids (renameProgram ExteriorPorts.fieldEquiv
      (PackCutOdd.cutRowOdd 62 47 450 465 23 90 2 ++
      (PackCutOdd.cutRowOdd 47 32 465 480 31 93 2 ++
      (PackCutOdd.cutRowOdd 32 22 480 490 37 96 1 ++
      (PackCutOdd.cutRowOdd 22 12 490 500 42 98 1 ++ StairSchedule.forwardLast StairConcreteAssembly.checkpointPrimitives)))) ++
      StairSchedule.fieldRename FourScratchWindow.unprefix) bank86 ∧
    avoids ExteriorDivPieces.betweenOddNC bank86 ∧
    avoids ExteriorDivPieces.post bank86 := by
  have h86_not_rows : ∀ B ∈ ([62, 47, 32, 22, 12] : List Nat),
      ∀ q ∈ bank86List, q ∉ StairPhysicalPrimitives.rowSitesL B := by
    have hchk : ([62, 47, 32, 22, 12] : List Nat).all (fun B =>
        (StairPhysicalPrimitives.rowSitesL B).all (fun q => !bank86List.contains q)) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro B hB q hq hmem
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk B hB) q hmem
    simp [List.contains_iff_mem, hq] at h1
  have h86_clear_seg : ∀ (B N s f : Nat), B ∈ ([62, 47, 32, 22, 12] : List Nat) →
      (B, N, s, f) ∈ ([(62, 47, 450, 465), (47, 32, 465, 480), (32, 22, 480, 490), (22, 12, 490, 500)] : List (Nat × Nat × Nat × Nat)) →
      avoids (StairSchedule.forwardSegment StairConcreteAssembly.checkpointPrimitives B N s f) bank86 := by
    intro B N s f hB hmem q hq used
    have hB' : B ∈ budgets := by simp at hB; simp [budgets]; omega
    have hN' : N ∈ budgets := by simp at hmem; rcases hmem with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;> decide
    have hN_in : N ∈ ([62, 47, 32, 22, 12] : List Nat) := by
      simp at hmem; rcases hmem with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;> decide
    simp only [StairSchedule.forwardSegment, wires_append, Finset.mem_union] at used
    rcases used with ((((u | u) | u) | u) | u) | u
    · exact h86_not_rows B hB q (List.mem_toFinset.mp hq) (StairPhysicalPrimitives.unpack_rows B hB' q u)
    · have hs : s = startFor B := by simp at hmem; rcases hmem with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ <;> decide
      rw [hs] at u; exact h86_not_rows B hB q (List.mem_toFinset.mp hq) (StairPhysicalPrimitives.tickForward_rows B hB' q u)
    · have hs : s = startFor B ∧ f = endFor B := by simp at hmem; rcases hmem with ⟨rfl, _, rfl, rfl⟩ | ⟨rfl, _, rfl, rfl⟩ | ⟨rfl, _, rfl, rfl⟩ | ⟨rfl, _, rfl, rfl⟩ <;> decide
      rw [hs.1, hs.2] at u; exact h86_not_rows B hB q (List.mem_toFinset.mp hq) (StairPhysicalPrimitives.middleForward_rows B hB' q u)
    · have hchk : ([465, 480, 490, 500] : List Nat).all (fun t =>
          StairWireCheck.allSites (fun w => !bank86List.contains w) (StairConcreteAssembly.checkpointPrimitives.orient t)) = true := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      have hf : f ∈ ([465, 480, 490, 500] : List Nat) := by simp at hmem; rcases hmem with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> decide
      have h1 := StairWireCheck.allSites_sound _ _ (List.all_eq_true.mp hchk f hf) q u
      simp [List.contains_iff_mem, List.mem_toFinset.mp hq] at h1
    · have hchk : ([465, 480, 490, 500] : List Nat).all (fun t =>
          StairWireCheck.allSites (fun w => !bank86List.contains w) (renameProgram (OB5.sig t) (Rolling1588.Integer.packFirst base true t))) = true := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      have hf : f ∈ ([465, 480, 490, 500] : List Nat) := by simp at hmem; rcases hmem with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> decide
      have h1 := StairWireCheck.allSites_sound _ _ (List.all_eq_true.mp hchk f hf) q u
      simp [List.contains_iff_mem, List.mem_toFinset.mp hq] at h1
    · exact h86_not_rows N hN_in q (List.mem_toFinset.mp hq) (StairPhysicalPrimitives.pack_rows N hN' q u)
  have h86_clear_grp : ∀ (hp : StairHostsSchedule.HostPlan) (d : Bool) (k j n : Nat), 90 ≤ j → j + n ≤ 102 → k ≤ 68 →
      (hp.group d k j n).all (fun w => !bank86List.contains w) = true →
      avoids (StairHostsSchedule.hostedGroup hp d k j n) bank86 := by
    intro hp d k j n hlo hhi hk hhost_ok q hq used
    rcases StairWireCheck.rebindMany_support (StairSchedule.exclusiveRoles.drop k) (hp.group d k j n) _ _ used with hh | hr | hi
    · have h1 := List.all_eq_true.mp hhost_ok q hh; simp [List.contains_iff_mem, List.mem_toFinset.mp hq] at h1
    · have hno : bank86List.all (fun w => decide (w ∉ StairSchedule.exclusiveRoles)) = true := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact of_decide_eq_true (List.all_eq_true.mp hno q (List.mem_toFinset.mp hq)) (List.mem_of_mem_drop hr)
    · have hreg : ∀ (i m : Nat), 90 ≤ i → i + m ≤ 102 →
          q ∉ wires (renameProgram (OB5.sig 511) (Rolling1588.groups d i m)) := by
        intro i m; induction m generalizing i with
        | zero => intro _ _; simp [Rolling1588.groups, PacketSequence.program, renameProgram, wires]
        | succ m ih =>
          intro h1 h2 hm
          have hpkt : q ∉ wires (renameProgram (OB5.sig 511) (Rolling1588.packet d i)) := by
            intro u; rw [renameProgram_support] at u; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp u
            rw [Rolling1588.packet, renameProgram_support] at hv; obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hv
            have hcov := StairArchiveInactive.cover_read i (Rolling1588.basePacket_readSites_support d i (by omega) hw')
            have hmiss : (List.range' 90 12).all (fun j' =>
                (StairArchiveInactive.cover j').all (fun w0 => !bank86List.contains (OB5.sig 511 (shifted (Placement5.pi j') w0)))) = true := by
              (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
            have h1' := List.all_eq_true.mp (List.all_eq_true.mp hmiss i (List.mem_range'_1.mpr ⟨h1, by omega⟩)) w' hcov
            rw [eq] at h1'; simp [List.contains_iff_mem, List.mem_toFinset.mp hq] at h1'
          cases d <;> simp only [Rolling1588.groups, PacketSequence.program, Bool.false_eq_true, if_true, if_false,
            Six505.rename_append, wires_append, Finset.mem_union] at hm
          · exact hm.elim (ih (i + 1) (by omega) (by omega)) hpkt
          · exact hm.elim hpkt (ih (i + 1) (by omega) (by omega))
      exact hreg j n hlo hhi (StairLoanGroupSupport.placedGroups_sub d k hk j n hi)
  have hmap86 : ∀ {P : Program} (f : Equiv.Perm Wire), (∀ q ∈ bank86List, f q = q) →
      avoids P bank86 → avoids (renameProgram f P) bank86 := by
    intro P f hfix hP q hq used
    rw [renameProgram_support] at used; obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp used
    have heq := f.injective (eq.trans (hfix q (List.mem_toFinset.mp hq)).symm)
    exact hP q hq (heq ▸ hw)
  have h86_fr : ∀ {P : Program}, avoids P bank86 → avoids (StairSchedule.fieldRename P) bank86 := by
    intro P hP
    have hfix : ∀ q ∈ bank86List, ExteriorPorts.noBorrow q = q := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    unfold StairSchedule.fieldRename StairSchedule.parityRename; rw [renameProgram_comp]
    exact hmap86 ExteriorPorts.noBorrow hfix hP
  have h86_flast : avoids (StairSchedule.forwardLast StairConcreteAssembly.checkpointPrimitives) bank86 := by
    have hterm : avoids StairConcreteAssembly.checkpointPrimitives.forwardTerminal bank86 := by
      have hfix : ∀ q ∈ bank86List, StairTerminalV3.terminalPerm q = q := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      have hok : StairWireCheck.allSites (fun w => !bank86List.contains w) StairTerminalV3.forwardRecord = true := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      apply hmap86 StairTerminalV3.terminalPerm hfix
      intro q hq used
      have h1 := StairWireCheck.allSites_sound _ _ hok q used
      simp [List.contains_iff_mem, List.mem_toFinset.mp hq] at h1
    intro q hq used; simp only [StairSchedule.forwardLast, wires_append, Finset.mem_union] at used
    rcases used with ((u | u) | u) | u
    · exact h86_not_rows 12 (by simp) q (List.mem_toFinset.mp hq) (StairPhysicalPrimitives.unpack_rows 12 (by decide) q u)
    · exact h86_not_rows 12 (by simp) q (List.mem_toFinset.mp hq) (StairPhysicalPrimitives.tickForward_rows 12 (by decide) q u)
    · exact h86_not_rows 12 (by simp) q (List.mem_toFinset.mp hq) (StairPhysicalPrimitives.middleForward_rows 12 (by decide) q u)
    · exact hterm q hq u
  have h86_unp : avoids FourScratchWindow.unprefix bank86 := by
    have hok : StairWireCheck.allSites (fun w => !bank86List.contains w) FourScratchWindow.unprefix = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro q hq used
    have h1 := StairWireCheck.allSites_sound _ _ hok q used
    simp [List.contains_iff_mem, List.mem_toFinset.mp hq] at h1
  have h86_clr : avoids FourScratchWindow.clearProgram bank86 := by
    have hok : StairWireCheck.allSites (fun w => !bank86List.contains w) FourScratchWindow.clearProgram = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro q hq used
    have h1 := StairWireCheck.allSites_sound _ _ hok q used
    simp [List.contains_iff_mem, List.mem_toFinset.mp hq] at h1
  have h86_hx : avoids StairSchedule.hostedX bank86 := by
    have hok : StairWireCheck.allSites (fun w => !bank86List.contains w) StairSchedule.hostedX = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro q hq used
    have h1 := StairWireCheck.allSites_sound _ _ hok q used
    simp [List.contains_iff_mem, List.mem_toFinset.mp hq] at h1
  have h86_post : avoids ExteriorDivPieces.post bank86 := by
    apply hmap86 Rolling1588Lifetime.phaseHost (fun q hq => (bank86_fixed q hq).1)
    have hok : StairWireCheck.allSites (fun w => !bank86List.contains w) Stair44Outer.reverseEnd = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro q hq used
    have h1 := StairWireCheck.allSites_sound _ _ hok q used
    simp [List.contains_iff_mem, List.mem_toFinset.mp hq] at h1
  have h86_bet : avoids ExteriorDivPieces.betweenOddNC bank86 := by
    intro q hq used
    simp only [ExteriorDivPieces.betweenOddNC, wires_append, Finset.mem_union] at used
    rcases used with ((u | u) | u) | u
    · exact h86_hx q hq u
    · exact signWin_avoids_bank86 q hq u
    · refine h86_fr ?_ q hq u
      intro w hw u2; simp only [WindowParityCaller.entryLowSuffixOddNCU, wires_append, Finset.mem_union] at u2
      rcases u2 with u2 | u2
      · refine hmap86 Prefix1590.borrow (fun z hz => (bank86_fixed z hz).2.2.1) ?_ w hw u2
        intro z hz u3; simp only [WindowParityCaller.entryTailSuffixOddNC, wires_append, Finset.mem_union] at u3
        rcases u3 with (u3 | u3) | u3
        · exact h86_clear_grp OddFullPass.P1LifeLoan.hostPlan1542 true 44 100 2 (by decide) (by decide) (by decide)
            (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) z hz
            (OddFullPass.P1LifeLoan.hostedGroup_wires_sub _ true 44 100 2 (by decide) u3)
        · have hok : DecoderBiasReuse.fixedLayout.wires.all (fun a => !bank86List.contains (OB5.sig 511 (Equiv.swap (base 760) (base 717) (shifted Placement5.pi0 (Equiv.swap (base 719) (base 510) a))))) = true := by
            (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          rw [renameProgram_support] at u3; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp u3
          have hy' := OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan_wires_sub hy
          unfold CompareDecoder.BoundaryLoan.endPacket760DivLoan at hy'
          rw [renameProgram_support] at hy'; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy'
          rw [renameProgram_support] at ha; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
          rcases Finset.mem_union.mp (ControlLoan1589.loanWindow_support _ _ _ _ hb) with h | h
          · rw [Finset.mem_insert, Finset.mem_singleton] at h
            have hne2 : ∀ w ∈ bank86List, w ≠ OB5.sig 511 (Equiv.swap (base 760) (base 717) (shifted Placement5.pi0 (base 2400))) ∧
                w ≠ OB5.sig 511 (Equiv.swap (base 760) (base 717) (shifted Placement5.pi0 (base 2409))) ∧
                w ≠ OB5.sig 511 (Equiv.swap (base 760) (base 717) (shifted Placement5.pi0 (base 510))) := by
              (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
            rcases h with rfl | rfl <;>
              first | exact (hne2 _ (List.mem_toFinset.mp hz)).1 rfl | exact (hne2 _ (List.mem_toFinset.mp hz)).2.1 rfl | exact (hne2 _ (List.mem_toFinset.mp hz)).2.2 rfl
          · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h
            rw [wires_append, Finset.mem_union] at hc
            rcases hc with hc | hc
            · have hm := List.all_eq_true.mp hok c (List.mem_toFinset.mp (CompareDecoder.support (CompareDecoder.BoundaryLoan.Inclusion.cellDecoderLoan_sub hc)))
              simp [List.contains_iff_mem, List.mem_toFinset.mp hz] at hm
            · have hcc := (InverseEndpointWires.pad_facts 507 (base 512)).2.2.2.1 hc
              rw [Finset.mem_singleton] at hcc; subst hcc
              have hno : OB5.sig 511 (Equiv.swap (base 760) (base 717) (shifted Placement5.pi0 (Equiv.swap (base 719) (base 510) (base 512)))) ∉ bank86List := by
                (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
              exact hno (List.mem_toFinset.mp hz)
        · have hok : StairWireCheck.allSites (fun w => !bank86List.contains w) HalfFieldOB5.copyN = true := by
            (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          have h1 := StairWireCheck.allSites_sound _ _ hok z u3
          simp [List.contains_iff_mem, List.mem_toFinset.mp hz] at h1
      · exact h86_unp w hw u2
    · exact h86_hx q hq u
  refine ⟨?_, h86_bet, h86_post⟩
  intro q hq used; rw [wires_append, Finset.mem_union] at used
  rcases used with u | u
  · refine hmap86 ExteriorPorts.fieldEquiv (fun w hw => (bank86_fixed w hw).2.1) ?_ q hq u
    intro z hz u2
    have hrow (B N s f d first c : Nat) (hB : B ∈ ([62, 47, 32, 22, 12] : List Nat))
        (hmem : (B, N, s, f) ∈ ([(62, 47, 450, 465), (47, 32, 465, 480), (32, 22, 480, 490), (22, 12, 490, 500)] : List (Nat × Nat × Nat × Nat)))
        (hsub : (PackCutOdd.cutRowOdd B N s f d first c).Sublist
          (StairSchedule.forwardSegment StairConcreteAssembly.checkpointPrimitives B N s f ++ OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true d first (c + 1)))
        (hlo : 90 ≤ first) (hhi : first + (c + 1) ≤ 102) (hd : d ≤ 44)
        (hho : (OddFullPass.P1LifeLoan.hostPlan1542.group true d first (c + 1)).all (fun w => !bank86List.contains w) = true) :
        avoids (PackCutOdd.cutRowOdd B N s f d first c) bank86 := by
      intro w hw uw
      have u' := PackCutSub.wires_sub hsub w uw
      rw [wires_append, Finset.mem_union] at u'
      exact u'.elim (h86_clear_seg B N s f hB hmem w hw)
        (fun ug => h86_clear_grp OddFullPass.P1LifeLoan.hostPlan1542 true d first (c + 1) hlo hhi (by omega) hho w hw
          (OddFullPass.P1LifeLoan.hostedGroup_wires_sub _ true d first (c + 1) hd ug))
    simp only [wires_append, Finset.mem_union] at u2
    rcases u2 with u2 | u2 | u2 | u2 | u2
    · exact hrow 62 47 450 465 23 90 2 (by simp) (by simp)
        (PackCutOdd.row_subOdd 62 47 450 465 23 90 2 (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp2_1542)
        (by decide) (by decide) (by decide) (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) z hz u2
    · exact hrow 47 32 465 480 31 93 2 (by simp) (by simp)
        (PackCutOdd.row_subOdd 47 32 465 480 31 93 2 (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp3_1542)
        (by decide) (by decide) (by decide) (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) z hz u2
    · exact hrow 32 22 480 490 37 96 1 (by simp) (by simp)
        (PackCutOdd.row_subOdd 32 22 480 490 37 96 1 (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp4_1542)
        (by decide) (by decide) (by decide) (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) z hz u2
    · exact hrow 22 12 490 500 42 98 1 (by simp) (by simp)
        (PackCutOdd.row_subOdd 22 12 490 500 42 98 1 (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp5_1542)
        (by decide) (by decide) (by decide) (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) z hz u2
    · exact h86_flast z hz u2
  · exact h86_fr h86_unp q hq u

theorem bank86_clear_before_row0_mul :
    avoids (renameProgram Rolling1588Lifetime.phaseHost Stair44Outer.forwardEnd) bank86 ∧
    avoids WindowExitPieces.beforeParityOddNC bank86 ∧
    avoids (StairSchedule.hostedX ++ WindowParityCaller.signWin ++
      renameProgram ExteriorPorts.fieldEquiv
        (StairSchedule.reverseLast StairConcreteAssembly.checkpointPrimitives ++
          PackCutOddExit.cutRowOddPk 22 12 490 500 42 98 1 ++
          PackCutOddExit.cutRowOddPk 32 22 480 490 37 96 1 ++
          PackCutOddExit.cutRowOddPk 47 32 465 480 31 93 2 ++
          PackCutOddExit.cutRowOddPk 62 47 450 465 23 90 2)) bank86 := by
  have hmap86 : ∀ {P : Program} (f : Equiv.Perm Wire), (∀ q ∈ bank86List, f q = q) →
      avoids P bank86 → avoids (renameProgram f P) bank86 := by
    intro P f hfix hP q hq used
    rw [renameProgram_support] at used; obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp used
    have heq := f.injective (eq.trans (hfix q (List.mem_toFinset.mp hq)).symm)
    exact hP q hq (heq ▸ hw)
  have h86_fr : ∀ {P : Program}, avoids P bank86 → avoids (StairSchedule.fieldRename P) bank86 := by
    intro P hP
    have hfix : ∀ q ∈ bank86List, ExteriorPorts.noBorrow q = q := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    unfold StairSchedule.fieldRename StairSchedule.parityRename; rw [renameProgram_comp]
    exact hmap86 ExteriorPorts.noBorrow hfix hP
  let freeB86 (q : Wire) : Bool := !(40961911991768722545877778645333869486632340436799411740555393592865310287472486256690193333659463989013060125769184691002677499207520995985893720948896853727449428262277893077155482625292796388233085168554028249870255766590778647800300019084259042806340346313847759134894732434666133347554056854073995756578854119223723847575860077199696047113295199205792220580363637453789657249204375378123903909196084419244548338688817311364168390268724333305538242198123908192653638996236992821756128395264 : Nat).testBit q
  have hfreeB86 : ∀ q ∈ bank86List, freeB86 q = false := by
    have hc : bank86List.all (fun q => !freeB86 q) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro q hq; have h1 := List.all_eq_true.mp hc q hq; simpa using h1
  have avoids_all : ∀ {P : Program}, StairWireCheck.allSites freeB86 P = true → avoids P bank86 := by
    intro P h q hq used
    have safe := StairWireCheck.allSites_sound freeB86 P h q used
    rw [hfreeB86 q (List.mem_toFinset.mp hq)] at safe; exact Bool.false_ne_true safe
  have h86_fe : avoids (renameProgram Rolling1588Lifetime.phaseHost Stair44Outer.forwardEnd) bank86 := by
    apply hmap86 Rolling1588Lifetime.phaseHost (fun q hq => (bank86_fixed q hq).1)
    have h1 : avoids Six505.merged6 bank86 := avoids_all (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel))
    have h2 : avoids (Six505.packP false) bank86 := avoids_all (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel))
    have h3 : avoids (ForwardSixPlacement.after false) bank86 := avoids_all (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel))
    have h4 : avoids (skywalkArithmeticClear base) bank86 := avoids_all (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel))
    intro q hq used; simp only [Stair44Outer.forwardEnd, wires_append, Finset.mem_union] at used
    rcases used with ((u | u) | u) | u
    · exact h1 q hq u
    · exact h2 q hq u
    · exact h3 q hq u
    · exact h4 q hq u
  have h86_hx : avoids StairSchedule.hostedX bank86 := by
    have hok : StairWireCheck.allSites (fun w => !bank86List.contains w) StairSchedule.hostedX = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro q hq used
    have h1 := StairWireCheck.allSites_sound _ _ hok q used
    simp [List.contains_iff_mem, List.mem_toFinset.mp hq] at h1
  have h86_clr : avoids FourScratchWindow.clearProgram bank86 := by
    have hok : StairWireCheck.allSites (fun w => !bank86List.contains w) FourScratchWindow.clearProgram = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro q hq used
    have h1 := StairWireCheck.allSites_sound _ _ hok q used
    simp [List.contains_iff_mem, List.mem_toFinset.mp hq] at h1
  have h86_unp : avoids FourScratchWindow.unprefix bank86 := by
    have hok : StairWireCheck.allSites (fun w => !bank86List.contains w) FourScratchWindow.unprefix = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro q hq used
    have h1 := StairWireCheck.allSites_sound _ _ hok q used
    simp [List.contains_iff_mem, List.mem_toFinset.mp hq] at h1
  have h86_clear_grp : ∀ (hp : StairHostsSchedule.HostPlan) (k j n : Nat), 90 ≤ j → j + n ≤ 102 → k ≤ 68 →
      (hp.group false k j n).all (fun w => !bank86List.contains w) = true →
      avoids (StairHostsSchedule.hostedGroup hp false k j n) bank86 := by
    intro hp k j n hlo hhi hk hhost_ok q hq used
    rcases StairWireCheck.rebindMany_support (StairSchedule.exclusiveRoles.drop k) (hp.group false k j n) _ _ used with hh | hr | hi
    · have h1 := List.all_eq_true.mp hhost_ok q hh; simp [List.contains_iff_mem, List.mem_toFinset.mp hq] at h1
    · have hno : bank86List.all (fun w => decide (w ∉ StairSchedule.exclusiveRoles)) = true := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact of_decide_eq_true (List.all_eq_true.mp hno q (List.mem_toFinset.mp hq)) (List.mem_of_mem_drop hr)
    · have hreg : ∀ (i m : Nat), 90 ≤ i → i + m ≤ 102 →
          q ∉ wires (renameProgram (OB5.sig 511) (Rolling1588.groups false i m)) := by
        intro i m; induction m generalizing i with
        | zero => intro _ _; simp [Rolling1588.groups, PacketSequence.program, renameProgram, wires]
        | succ m ih =>
          intro h1 h2 hm
          have hpkt : q ∉ wires (renameProgram (OB5.sig 511) (Rolling1588.packet false i)) := by
            intro u; rw [renameProgram_support] at u; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp u
            rw [Rolling1588.packet, renameProgram_support] at hv; obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hv
            have hcov := StairArchiveInactive.cover_read i (Rolling1588.basePacket_readSites_support false i (by omega) hw')
            have hmiss : (List.range' 90 12).all (fun j' =>
                (StairArchiveInactive.cover j').all (fun w0 => !bank86List.contains (OB5.sig 511 (shifted (Placement5.pi j') w0)))) = true := by
              (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
            have h1' := List.all_eq_true.mp (List.all_eq_true.mp hmiss i (List.mem_range'_1.mpr ⟨h1, by omega⟩)) w' hcov
            rw [eq] at h1'; simp [List.contains_iff_mem, List.mem_toFinset.mp hq] at h1'
          simp only [Rolling1588.groups, PacketSequence.program, Bool.false_eq_true, if_false,
            Six505.rename_append, wires_append, Finset.mem_union] at hm
          exact hm.elim (ih (i + 1) (by omega) (by omega)) hpkt
      exact hreg j n hlo hhi (StairLoanGroupSupport.placedGroups_sub false k hk j n hi)
  have h86_bp : avoids WindowExitPieces.beforeParityOddNC bank86 := by
    intro q hq used
    simp only [WindowExitPieces.beforeParityOddNC, wires_append, Finset.mem_union] at used
    rcases used with u | u
    · exact h86_hx q hq u
    · refine h86_fr ?_ q hq u
      intro w hw u2; simp only [WindowParityCaller.exitLowPrefixOddNCU, wires_append, Finset.mem_union] at u2
      rcases u2 with u2 | u2
      · exact h86_clr w hw u2
      · refine hmap86 Prefix1590.borrow (fun z hz => (bank86_fixed z hz).2.2.1) ?_ w hw u2
        intro z hz u3; simp only [WindowParityCaller.exitHeadPrefixOddNC, wires_append, Finset.mem_union] at u3
        rcases u3 with (u3 | u3) | u3
        · have hok : StairWireCheck.allSites (fun w => !bank86List.contains w) HalfFieldOB5.copyN = true := by
            (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          have h1 := StairWireCheck.allSites_sound _ _ hok z u3
          simp [List.contains_iff_mem, List.mem_toFinset.mp hz] at h1
        · have hok : StairSiteEasy.multEndL.all (fun a => !bank86List.contains (OB5.sig 511 a)) = true := by
            (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          rw [renameProgram_support] at u3; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp u3
          have ha' := OddFullPass.InverseTailCOdd.endPacket760OddLoan44_wires_sub ha
          have h1 := List.all_eq_true.mp hok a (StairSiteEasy.endPacket760_false_mem a (StairEndpointLoan44.endPacket760Loan44_support ha'))
          simp [List.contains_iff_mem, List.mem_toFinset.mp hz] at h1
        · exact h86_clear_grp OddFullPass.P1LifeLoan.hostPlan1542 44 100 2 (by decide) (by decide) (by decide)
            (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) z hz
            (OddFullPass.P1LifeLoan.hostedGroup_wires_sub _ false 44 100 2 (by decide) u3)
  have h86_not_rows : ∀ B ∈ ([62, 47, 32, 22, 12] : List Nat),
      ∀ q ∈ bank86List, q ∉ StairPhysicalPrimitives.rowSitesL B := by
    have hchk : ([62, 47, 32, 22, 12] : List Nat).all (fun B =>
        (StairPhysicalPrimitives.rowSitesL B).all (fun q => !bank86List.contains q)) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro B hB q hq hmem
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk B hB) q hmem
    simp [List.contains_iff_mem, hq] at h1
  have h86_rseg : ∀ (B N s f : Nat), B ∈ ([62, 47, 32, 22, 12] : List Nat) →
      (B, N, s, f) ∈ ([(62, 47, 450, 465), (47, 32, 465, 480), (32, 22, 480, 490), (22, 12, 490, 500)] : List (Nat × Nat × Nat × Nat)) →
      avoids (StairSchedule.reverseSegment StairConcreteAssembly.checkpointPrimitives B N s f) bank86 := by
    intro B N s f hB hmem q hq used
    have hB' : B ∈ budgets := by simp at hB; simp [budgets]; omega
    have hN' : N ∈ budgets := by simp at hmem; rcases hmem with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;> decide
    have hN_in : N ∈ ([62, 47, 32, 22, 12] : List Nat) := by
      simp at hmem; rcases hmem with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ <;> decide
    simp only [StairSchedule.reverseSegment, wires_append, Finset.mem_union] at used
    rcases used with ((((u | u) | u) | u) | u) | u
    · exact h86_not_rows N hN_in q (List.mem_toFinset.mp hq) (StairPhysicalPrimitives.unpack_rows N hN' q u)
    · have hchk : ([465, 480, 490, 500] : List Nat).all (fun t =>
          StairWireCheck.allSites freeB86 (renameProgram (OB5.sig t) (Rolling1588.unpackAtTick true t))) = true := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      have hf : f ∈ ([465, 480, 490, 500] : List Nat) := by simp at hmem; rcases hmem with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> decide
      exact avoids_all (List.all_eq_true.mp hchk f hf) q hq u
    · have hchk : ([465, 480, 490, 500] : List Nat).all (fun t =>
          StairWireCheck.allSites freeB86 (StairConcreteAssembly.checkpointPrimitives.orientR t)) = true := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      have hf : f ∈ ([465, 480, 490, 500] : List Nat) := by simp at hmem; rcases hmem with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> decide
      exact avoids_all (List.all_eq_true.mp hchk f hf) q hq u
    · have hs : s = startFor B ∧ f = endFor B := by
        simp at hmem; rcases hmem with ⟨rfl, _, rfl, rfl⟩ | ⟨rfl, _, rfl, rfl⟩ | ⟨rfl, _, rfl, rfl⟩ | ⟨rfl, _, rfl, rfl⟩ <;> decide
      change q ∈ wires (StairPhysicalPrimitivesFix505.middleReverseFix (s + 1) (f - s - 1)) at u
      rw [hs.1, hs.2] at u
      have hfix : StairPhysicalPrimitivesFix505.middleReverseFix (startFor B + 1) (endFor B - startFor B - 1) =
          StairPhysicalPrimitives.middleReverse (startFor B + 1) (endFor B - startFor B - 1) :=
        StairPhysicalPrimitivesFix505.middleReverseFix_eq _ _ (by simp at hmem; rcases hmem with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩ <;> decide)
      rw [hfix] at u
      exact h86_not_rows B hB q (List.mem_toFinset.mp hq) (StairPhysicalPrimitives.middleReverse_rows B hB' q u)
    · have hs : s = startFor B := by simp at hmem; rcases hmem with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ <;> decide
      rw [hs] at u; exact h86_not_rows B hB q (List.mem_toFinset.mp hq) (StairPhysicalPrimitives.tickReverse_rows B hB' q u)
    · exact h86_not_rows B hB q (List.mem_toFinset.mp hq) (StairPhysicalPrimitives.pack_rows B hB' q u)
  have h86_rlast : avoids (StairSchedule.reverseLast StairConcreteAssembly.checkpointPrimitives) bank86 := by
    have hterm : avoids StairConcreteAssembly.checkpointPrimitives.reverseTerminal bank86 := by
      have hfix : ∀ q ∈ bank86List, StairTerminalV3.terminalPerm q = q := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      apply hmap86 StairTerminalV3.terminalPerm hfix
      exact avoids_all (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel))
    have h505 : avoids (StairReplay.movedReverse (StairPhysicalPrimitivesFix505.revSegmentMap 12) 501 5) bank86 := by
      have hchk : (List.range' 501 5).all (fun j =>
          (fun ws : List Wire => bank86List.all (fun q => !ws.contains q && decide (History5.packDue j = true → ∀ k : Fin 10, q ≠ History5.historyMap (StairPhysicalPrimitivesFix505.revSegmentMap 12) (j - 5) k))) (W.compactSkywalkTickLayout (StairPhysicalPrimitivesFix505.revSegmentMap 12) j).wires) = true := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      intro q hq used
      have hall : ∀ j ∈ List.range' 501 5,
          q ∉ (W.compactSkywalkTickLayout (StairPhysicalPrimitivesFix505.revSegmentMap 12) j).wires ∧
          (History5.packDue j = true → ∀ k : Fin 10, q ≠ History5.historyMap (StairPhysicalPrimitivesFix505.revSegmentMap 12) (j - 5) k) := by
        intro j hj
        have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk j hj) q (List.mem_toFinset.mp hq)
        generalize (W.compactSkywalkTickLayout (StairPhysicalPrimitivesFix505.revSegmentMap 12) j).wires = ws at h1 ⊢
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
        exact ⟨fun hm => by have := List.contains_iff_mem.mpr hm; rw [h1.1] at this; exact Bool.false_ne_true this, h1.2⟩
      have aux : ∀ (i n : Nat), 501 ≤ i → i + n ≤ 506 →
          q ∉ wires (StairReplay.movedReverse (StairPhysicalPrimitivesFix505.revSegmentMap 12) i n) := by
        intro i n; induction n generalizing i with
        | zero => intro _ _; simp [StairReplay.movedReverse, wires]
        | succ n ih =>
          intro hlo hhi hm
          simp only [StairReplay.movedReverse, wires_append, Finset.mem_union] at hm
          have hj := hall i (List.mem_range'_1.mpr ⟨hlo, by omega⟩)
          rcases hm with hr | (hu | ht)
          · exact ih (i + 1) (by omega) (by omega) hr
          · by_cases hdue : History5.packDue i = true
            · obtain ⟨_, k, eq⟩ := StairPhysicalPrimitives.unpackFirst_wires _ i (by omega) q hu
              exact hj.2 hdue k eq
            · obtain ⟨hd, _⟩ := StairPhysicalPrimitives.unpackFirst_wires _ i (by omega) q hu
              exact absurd hd hdue
          · exact hj.1 (List.mem_toFinset.mp (W.ReverseCarry.compactReceiverTick_support _ i (by omega)
              (StairPhysicalPrimitivesFix505.revSegmentMap_pool_nodup 12 (by decide)) ht))
      exact aux 501 5 (le_refl 501) (le_refl 506) used
    intro q hq used; simp only [StairSchedule.reverseLast, wires_append, Finset.mem_union] at used
    rcases used with ((u | u) | u) | u
    · exact hterm q hq u
    · exact h505 q hq u
    · exact h86_not_rows 12 (by simp) q (List.mem_toFinset.mp hq) (StairPhysicalPrimitives.tickReverse_rows 12 (by decide) q u)
    · exact h86_not_rows 12 (by simp) q (List.mem_toFinset.mp hq) (StairPhysicalPrimitives.pack_rows 12 (by decide) q u)
  refine ⟨h86_fe, h86_bp, ?_⟩
  intro q hq used; simp only [wires_append, Finset.mem_union] at used
  rcases used with (u | u) | u
  · exact h86_hx q hq u
  · exact signWin_avoids_bank86 q hq u
  · refine hmap86 ExteriorPorts.fieldEquiv (fun w hw => (bank86_fixed w hw).2.1) ?_ q hq u
    intro z hz u2
    have hrow (B N s f d first c : Nat) (hB : B ∈ ([62, 47, 32, 22, 12] : List Nat))
        (hmem : (B, N, s, f) ∈ ([(62, 47, 450, 465), (47, 32, 465, 480), (32, 22, 480, 490), (22, 12, 490, 500)] : List (Nat × Nat × Nat × Nat)))
        (hw : wires (PackCutOddExit.cutRowOddPk B N s f d first c) ⊆
          wires (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false d first (c + 1)) ∪ wires (StairSchedule.reverseSegment StairConcreteAssembly.checkpointPrimitives B N s f))
        (hlo : 90 ≤ first) (hhi : first + (c + 1) ≤ 102) (hd : d ≤ 44)
        (hho : (OddFullPass.P1LifeLoan.hostPlan1542.group false d first (c + 1)).all (fun w => !bank86List.contains w) = true) :
        avoids (PackCutOddExit.cutRowOddPk B N s f d first c) bank86 := by
      intro w hw' uw
      rcases Finset.mem_union.mp (hw uw) with ug | us
      · exact h86_clear_grp OddFullPass.P1LifeLoan.hostPlan1542 d first (c + 1) hlo hhi (by omega) hho w hw'
          (OddFullPass.P1LifeLoan.hostedGroup_wires_sub _ false d first (c + 1) hd ug)
      · exact h86_rseg B N s f hB hmem w hw' us
    simp only [wires_append, Finset.mem_union] at u2
    rcases u2 with (((u2 | u2) | u2) | u2) | u2
    · exact h86_rlast z hz u2
    · exact hrow 22 12 490 500 42 98 1 (by simp) (by simp) PackCutOddExit.cutRow4_wires
        (by decide) (by decide) (by decide) (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) z hz u2
    · exact hrow 32 22 480 490 37 96 1 (by simp) (by simp) PackCutOddExit.cutRow3_wires
        (by decide) (by decide) (by decide) (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) z hz u2
    · exact hrow 47 32 465 480 31 93 2 (by simp) (by simp) PackCutOddExit.cutRow2_wires
        (by decide) (by decide) (by decide) (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) z hz u2
    · exact hrow 62 47 450 465 23 90 2 (by simp) (by simp) PackCutOddExit.cutRow1_wires
        (by decide) (by decide) (by decide) (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) z hz u2

/-- Two wire-disjoint programs commute identically on every state and tape pair. -/
theorem run_commute_disj (A B : Program) (hdisj : Disjoint (wires A) (wires B)) (mA mB : List Bool) (s : State) :
    run B mB (run A mA s) = run A mA (run B mB s) := by
  exact (Arithmetic.run_disjoint_commute A B hdisj mA mB s).symm

/-- 15-tick `StairSegment.Stage` advance on any injective pool map `w` starting at tick `425`
    from `r0 = orientRails (realRails x p 425)` to tick `440`. -/
theorem span_stage425 (w : Nat → Wire) (hn : (skywalkPoolWires w).Nodup) (x : Nat) (good : Bounds x p)
    (s : State) (m : List Bool)
    (hs : StairSegment.Stage w 425 (StairBridgeDomain.orientRails (StairBridgeDomain.realRails x p 425)) 425 s.basis) :
    let spanW (i n : Nat) : Program := (List.range' i n).flatMap (W.compactSkywalkTick w)
    (run (spanW 425 15) m s).phase = s.phase ∧
    StairSegment.Stage w 425 (StairBridgeDomain.orientRails (StairBridgeDomain.realRails x p 425)) 440
      (run (spanW 425 15) m s).basis := by
  intro spanW
  let r0 := StairBridgeDomain.orientRails (StairBridgeDomain.realRails x p 425)
  have hodd425 : ((StairBridgeDomain.realRails x p 425).a + (StairBridgeDomain.realRails x p 425).b) % 2 = 1 :=
    StairFirstTickV3.realRails_odd x p 425 good.positive good.odd
  have hfit : ∀ k < 15, StairSegment.Fits (425 + k) (StairSegment.railAt r0 k) := by
    intro k hk
    cases k with
    | zero =>
      have hfit0 : ∀ t, t < 512 → StairSegment.Fits t (StairBridgeDomain.orientRails (StairBridgeDomain.realRails x p t)) := fun t ht => by
        rw [StairBridgeDomain.orient_realRails x p t good.positive good.odd]
        exact StairBridgeDomain.canonical_real_fit x p t good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime ht
      rw [Nat.add_zero, StairSegment.railAt, Function.iterate_zero_apply]
      exact hfit0 425 (by decide)
    | succ k' =>
      have hrail : StairSegment.railAt r0 (k' + 1) = StairBridgeDomain.realRails x p (425 + (k' + 1)) := by
        rw [StairFirstTickV3.railAt_orientRails _ hodd425 k']
        unfold StairSegment.railAt StairBridgeDomain.realRails
        rw [← Function.iterate_add_apply, Nat.add_comm (k' + 1) 425]
      rw [hrail]
      exact StairBridgeDomain.real_fit x p (425 + (k' + 1)) good.positive good.nonzero good.odd
        good.cap good.gap good.small good.coprime (by omega)
  have aux : ∀ (n k : Nat), k + n = 15 → ∀ (t : State) (mt : List Bool),
      StairSegment.Stage w 425 r0 (425 + k) t.basis →
      (run (spanW (425 + k) n) mt t).phase = t.phase ∧
      StairSegment.Stage w 425 r0 440 (run (spanW (425 + k) n) mt t).basis := by
    intro n
    induction n with
    | zero =>
      intro k hk t mt hst
      have hk15 : k = 15 := by omega
      subst hk15
      have hnil : ∀ (t : List Bool) (u : State), run [] t u = u := fun _ _ => by unfold run; rfl
      have hsp0 : spanW (425 + 15) 0 = [] := by simp only [spanW, List.range'_zero, List.flatMap_nil]
      rw [hsp0, hnil]; exact ⟨rfl, hst⟩
    | succ d ih =>
      intro k hk t mt hst
      have hsp : spanW (425 + k) (d + 1) = W.compactSkywalkTick w (425 + k) ++ spanW (425 + (k + 1)) d := by
        simp only [spanW, List.range'_succ, List.flatMap_cons, Nat.add_assoc]
      rw [hsp, run_append]
      have hstep := StairSegment.compact_step w 425 (425 + k) r0 (by omega) hn t
        (mt.take (measurementCount (W.compactSkywalkTick w (425 + k)))) hst
        (by simpa only [Nat.add_sub_cancel_left] using hfit k (by omega))
      have hrec := ih (k + 1) (by omega) _ (mt.drop (measurementCount (W.compactSkywalkTick w (425 + k))))
        (by simpa only [Nat.add_assoc] using hstep.2)
      exact ⟨hrec.1.trans hstep.1, hrec.2⟩
  exact aux 15 0 rfl s m hs

/-- On `base`, `spanW 425 n` equals `WideReference.span 425 n`. -/
private theorem spanW_base_eq (i n : Nat) :
    (List.range' i n).flatMap (W.compactSkywalkTick base) = WideReference.span i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [List.range'_succ, List.flatMap_cons, WideReference.span, ih (i + 1)]

/-- Standalone `base`-frame specification of `core425F` / `core425R` on ANY `StairSegment.Stage base 425 r0 425`
    state (with `r0 = orientRails (realRails x p 425)` — ZERO `WideReference.Domain 425` needed!). -/
private theorem sig_fixed {i : Nat} {q : Wire}
    (band : ¬(1301 ≤ (q : Nat) ∧ (q : Nat) ≤ 1044 + i))
    (mirror : ¬(2069 ≤ (q : Nat) + i ∧ (q : Nat) ≤ 1812)) : OB5.sig i q = q := by
  rw [OB5.sig_nat]; unfold OB5.sigNat; rw [if_neg]
  rintro (h | h)
  · exact band (by simpa only [Wire] using h)
  · exact mirror (by simpa only [Wire] using h)

private theorem through_body15E_nil (j : Fin 5) (s : State) (m : List Bool) (q : Nat)
    (free : ¬ MayTouch15E j (windowNet15E j q)) :
    (run (body15E j []) m s).basis q = s.basis q :=
  through_body15E j [] s m q free (by dsimp only; rw [show ∀ (t : List Bool) (u : State), run [] t u = u from fun _ _ => by unfold run; rfl])

theorem core425F_base_spec (x : Nat) (good : Bounds x p) (raw425 : State) (m : List Bool)
    (hstage : StairSegment.Stage base 425 (StairBridgeDomain.orientRails (StairBridgeDomain.realRails x p 425)) 425 raw425.basis) :
    let S := StairBridgeDomain.realSign x p 425
    let z425 := unsigned 425 x p
    let r0 := SkywalkRails.encode false S z425.u z425.v
    let s0 := pullState (OB5.sig 424) raw425
    let out := run core425F m s0
    out.phase = s0.phase ∧
    (∀ q, q ∉ ParkEndpoint440.dst → out.basis q = (pullState (OB5.sig 439) (run (WideReference.span 425 15) [] raw425)).basis q) ∧
    out.basis 859 = decide (Shadow.far 36 15 z425) ∧
    out.basis 860 = (decide (Shadow.far 36 15 z425) &&
      StairArchiveTrace.afterFlags (decide (z425.v < z425.u)) ((SkywalkTrace.trace 15 r0).take 5)) ∧
    out.basis 861 = (decide (Shadow.far 36 15 z425) &&
      HighBankSum.crossBit (TrueMiddle15E.d e4 z425)) ∧
    (∀ n, run core425R n out = s0) := by
  intro S z425 r0 s0 out
  obtain ⟨raw440, hraw440_def⟩ : ∃ st : State, st = run (WideReference.span 425 15) [] raw425 := ⟨_, rfl⟩
  rw [← hraw440_def]
  have hor : StairBridgeDomain.orientRails (StairBridgeDomain.realRails x p 425) = r0 :=
    StairBridgeDomain.orient_realRails x p 425 good.positive good.odd
  have hst : StairSegment.Stage base 425 r0 425 raw425.basis := hor ▸ hstage
  have hnums := actualNumbers15E e4 x p good
  have hlay425 : EnterJ15E.lay e4 = W.compactSkywalkTickLayout base 425 :=
    congrArg (W.compactSkywalkTickLayout base) (show start15E e4 = 425 from rfl)
  have hinp' : SkywalkIntegerInput (EnterJ15E.lay e4) r0.a r0.b false raw425.basis := by
    have li := StairSegment.local_input base 425 425 r0 (by decide) raw425.basis hst
    simp only [Nat.sub_self, StairSegment.railAt, Function.iterate_zero_apply] at li
    have hr0g : r0.g = false := rfl
    rw [hr0g] at li; rw [hlay425]; exact li
  have h440 := span_stage425 base base_pool_nodup x good raw425 [] hstage
  dsimp only at h440
  rw [spanW_base_eq, hor, ← hraw440_def] at h440
  -- 1. `Portal425Flag.capture` on `s0` -> `s1`:
  let s1 := run (Shadow7.portalP 425) m s0
  have hcut1 := Portal425Flag.physical_frame_local z425 hnums.farSmall raw425 m false S (hlay425 ▸ hinp')
  have hcut1' : PackedCut (EnterJ15E.lowerPairs e4) (EnterJ15E.upperPairs e4) (EnterJ15E.gate e4)
      (EnterJ15E.flagN e4) (EnterJ15E.flagF e4) (EnterJ15E.flagU e4)
      (PortalValues.negative S z425.u) (decide (Shadow.far 36 15 z425))
      (decide (Shadow.far 36 15 z425 ∧ 2 ^ 36 ≤ z425.u))
      (pullState (EnterJ15E.pull e4) raw425) (eraseSites (EnterJ15E.pending e4) s1) := by
    have hlp : EnterJ15E.lowerPairs e4 = Portal425Flag.loPairs := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have hup : EnterJ15E.upperPairs e4 = Portal425Flag.hiPairs := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have hgt : EnterJ15E.gate e4 = 440 := rfl
    have hfn : EnterJ15E.flagN e4 = 1615 := rfl
    have hff : EnterJ15E.flagF e4 = 1613 := rfl
    have hfu : EnterJ15E.flagU e4 = 1614 := rfl
    have hpl : EnterJ15E.pull e4 = OB5.sig 424 := congrArg OB5.sig rfl
    have hpend : eraseSites (EnterJ15E.pending e4) s1 = s1 := by
      apply State.extensionality; · rfl
      funext q
      by_cases hq : q ∈ EnterJ15E.pending e4
      · simp only [eraseSites, hq, ↓reduceIte]
        have hqval : q = 1616 ∨ q = 1617 ∨ q = 1618 := by
          have hc : (EnterJ15E.pending e4).all (fun w => decide (w = 1616 ∨ w = 1617 ∨ w = 1618)) = true := by decide
          exact of_decide_eq_true (List.all_eq_true.mp hc q hq)
        have hfr : s1.basis q = s0.basis q := by
          rcases hqval with rfl | rfl | rfl <;> exact hcut1.frame _ (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel))
        rw [hfr]; change false = raw425.basis (OB5.sig 424 q)
        rcases hqval with rfl | rfl | rfl
        · rw [show OB5.sig 424 1616 = base (1540 + 60) by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)]
          exact ((regValue_zero _ _).mp hst.carry _ (List.mem_map.mpr ⟨1540 + 60, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩)).symm
        · rw [show OB5.sig 424 1617 = base (1540 + 61) by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)]
          exact ((regValue_zero _ _).mp hst.carry _ (List.mem_map.mpr ⟨1540 + 61, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩)).symm
        · rw [show OB5.sig 424 1618 = base (1540 + 62) by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)]
          exact ((regValue_zero _ _).mp hst.carry _ (List.mem_map.mpr ⟨1540 + 62, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩)).symm
      · simp only [eraseSites, hq, ↓reduceIte]
    have hfar_eq : (2 * 2 ^ 51 ≤ z425.u + z425.v) ↔ Shadow.far 36 15 z425 := by
      simp only [Shadow.far, Shadow.high, show Shadow.limb 36 15 = 2 ^ 51 from rfl]; omega
    have hfar_d : decide (2 * 2 ^ 51 ≤ z425.u + z425.v) = decide (Shadow.far 36 15 z425) :=
      decide_eq_decide.mpr hfar_eq
    have hlong_d : decide (2 * 2 ^ 51 ≤ z425.u + z425.v ∧ 2 ^ 36 ≤ z425.u) = decide (Shadow.far 36 15 z425 ∧ 2 ^ 36 ≤ z425.u) :=
      decide_eq_decide.mpr (and_congr_left' hfar_eq)
    rw [hfar_d, hlong_d] at hcut1
    rw [hlp, hup, hgt, hfn, hff, hfu, hpl, hpend]
    exact hcut1
  have hpend_s1 : eraseSites (EnterJ15E.pending e4) s1 = s1 := by
    apply State.extensionality; · rfl
    funext q
    by_cases hq : q ∈ EnterJ15E.pending e4
    · simp only [eraseSites, hq, ↓reduceIte]
      have hqval : q = 1616 ∨ q = 1617 ∨ q = 1618 := by
        have hc : (EnterJ15E.pending e4).all (fun w => decide (w = 1616 ∨ w = 1617 ∨ w = 1618)) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp hc q hq)
      have hfr : s1.basis q = s0.basis q := by
        rcases hqval with rfl | rfl | rfl <;> exact hcut1.frame _ (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel))
      rw [hfr]; change false = raw425.basis (OB5.sig 424 q)
      rcases hqval with rfl | rfl | rfl
      · rw [show OB5.sig 424 1616 = base (1540 + 60) by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)]
        exact ((regValue_zero _ _).mp hst.carry _ (List.mem_map.mpr ⟨1540 + 60, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩)).symm
      · rw [show OB5.sig 424 1617 = base (1540 + 61) by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)]
        exact ((regValue_zero _ _).mp hst.carry _ (List.mem_map.mpr ⟨1540 + 61, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩)).symm
      · rw [show OB5.sig 424 1618 = base (1540 + 62) by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)]
        exact ((regValue_zero _ _).mp hst.carry _ (List.mem_map.mpr ⟨1540 + 62, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩)).symm
    · simp only [eraseSites, hq, ↓reduceIte]
  have hcut1s : PackedCut (EnterJ15E.lowerPairs e4) (EnterJ15E.upperPairs e4) (EnterJ15E.gate e4)
      (EnterJ15E.flagN e4) (EnterJ15E.flagF e4) (EnterJ15E.flagU e4)
      (PortalValues.negative S z425.u) (decide (Shadow.far 36 15 z425))
      (decide (Shadow.far 36 15 z425 ∧ 2 ^ 36 ≤ z425.u))
      (pullState (EnterJ15E.pull e4) raw425) s1 := hpend_s1 ▸ hcut1'
  -- 2. `EnterJ15E.ready_pending_at e4` on `s1` -> `pre`:
  let m1 := m.drop (measurementCount (Shadow7.portalP 425))
  obtain ⟨pre, hpre_def⟩ : ∃ st : State, st = run (enterP15E e4) m1 s1 := ⟨_, rfl⟩
  have hhist : ∀ r : Fin 15, raw425.basis (EnterJ15E.pull e4 (windowNet15E e4 (IntegerPacket.ports (shape15E e4) r).history)) = false := by
    intro r
    have hmap : EnterJ15E.pull e4 (windowNet15E e4 (IntegerPacket.ports (shape15E e4) r).history) = base (1540 + (88 - r.val)) := by
      have hc : (List.finRange 15).all (fun i => decide (EnterJ15E.pull e4 (windowNet15E e4 (IntegerPacket.ports (shape15E e4) i).history) = base (1540 + (88 - i.val)))) = true := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact of_decide_eq_true (List.all_eq_true.mp hc r (List.mem_finRange r))
    rw [hmap]
    have hrlt : r.val < 15 := r.isLt
    exact (regValue_zero _ _).mp hst.carry _ (List.mem_map.mpr ⟨1540 + (88 - r.val), List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩)
  have hready := EnterJ15E.ready_pending_at e4 raw425 s1 z425 false S m1 hnums.farSmall hcut1' hinp' hhist
  rw [← hpre_def] at hready
  -- 3. `body15E_run e4 [] []` on `pre` -> `v`:
  let m2 := m1.drop (measurementCount (enterP15E e4))
  let T := Shadow.reduced 36 15 z425
  let Z := SkywalkRails.encode false S T.u T.v
  have hto : T.v % 2 = 1 := shadow_odd_shadow7 36 z425 hnums.farSmall hnums.odd
  have hpar : (Z.a + Z.b) % 2 = 1 := SkywalkRails.encode_odd_sum false S _ _ (by omega)
  obtain ⟨v, hv_def⟩ : ∃ st : State, st = run (body15E e4 []) m2 pre := ⟨_, rfl⟩
  have hnil_run : ∀ (t : List Bool) (u : State), run [] t u = u := fun _ _ => by unfold run; rfl
  have hbody := body15E_run e4 [] [] pre m2 Z hpar hready.2.1 ⟨by rw [hnil_run], fun _ _ => by rw [hnil_run], fun _ => by rw [hnil_run, hnil_run]⟩
  rw [← hv_def] at hbody
  have hkeep_body : ∀ q, ¬ MayTouch15E e4 (windowNet15E e4 q) → v.basis q = pre.basis q := fun q hnt =>
    (congrArg (fun st : State => st.basis q) hv_def).trans (through_body15E_nil e4 pre m2 q hnt)
  -- 4. `LeaveCut15E`: build `Admitted15E`, run `leaveP15E e4` -> `s3`, `ParkEndpoint440.parked_release` -> `out`:
  let m3 := m2.drop (measurementCount (body15E e4 []))
  let m4 := m3.drop (measurementCount (leaveP15E e4))
  have hrec : physicalCells15E e4 v = SkywalkTrace.trace 15 r0 := by
    exact hbody.2.2.1.trans (true_records_shadow7 (sb15E (start15E e4)) z425 hnums.farSmall hnums.odd false S)
  have hkeep_prot : ∀ q ∈ protectedSites15E e4, v.basis q = pre.basis q := by
    intro q hq
    have hchk : (protectedSites15E e4).all (fun w => decide (¬ MayTouch15E e4 (windowNet15E e4 w))) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    exact hkeep_body q (of_decide_eq_true (List.all_eq_true.mp hchk q hq))
  have hff1 := EnterJ15E.from_full e4 raw425 s1 z425 false S m1 hnums.farSmall hcut1s hinp'
  rw [← hpre_def] at hff1
  have htags1 := EnterProof17.actual_tags (EnterJ15E.ports e4) _ (sb15E (start15E e4)) 15 z425 false S hff1.2.1
  have hhigh1 := EnterJ15E.high_from_cut e4 raw425 s1 z425 false S m1 hnums.farSmall hcut1s hinp'
  rw [← hpre_def] at hhigh1
  have hsaved := keep_values (EnterJ15E.flagN e4) (EnterJ15E.flagF e4) (EnterJ15E.flagU e4) (EnterJ15E.saved e4) pre v _ _ _
    hkeep_prot hhigh1 htags1.2.1 htags1.2.2.1 htags1.2.2.2
  have hquiet_v : ∀ q : Nat, e015E 425 + 8 ≤ q → q < 2055 - 425 → v.basis q = false := by
    have hcM : (List.range' (e015E 425 + 8) (2055 - 425 - (e015E 425 + 8))).all (fun w =>
        decide (¬ MayTouch15E e4 (windowNet15E e4 w))) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have hcE : (EnterJ15E.ports e4).all (fun w => !decide (e015E 425 + 8 ≤ (w : Nat) ∧ (w : Nat) < 2055 - 425)) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have hcLo : (RailPair.sites Portal425Flag.loPairs).all (fun w => !decide (e015E 425 + 8 ≤ (w : Nat) ∧ (w : Nat) < 2055 - 425)) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have hcHi : (RailPair.sites Portal425Flag.hiPairs).all (fun w => !decide (e015E 425 + 8 ≤ (w : Nat) ∧ (w : Nat) < 2055 - 425)) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro q lo hi
    have he425 : e015E 425 = 1610 := by decide
    have hnotE : (q : Wire) ∉ EnterJ15E.ports e4 := fun hm => by
      have s := List.all_eq_true.mp hcE q hm; simp [lo, hi] at s
    have hnotLo : (q : Wire) ∉ RailPair.sites Portal425Flag.loPairs := fun hm => by
      have s := List.all_eq_true.mp hcLo q hm; simp [lo, hi] at s
    have hnotHi : (q : Wire) ∉ RailPair.sites Portal425Flag.hiPairs := fun hm => by
      have s := List.all_eq_true.mp hcHi q hm; simp [lo, hi] at s
    rw [hkeep_body q (of_decide_eq_true (List.all_eq_true.mp hcM q (List.mem_range'_1.mpr ⟨lo, by omega⟩))),
        hpre_def, run_preserves_outside (enterP15E e4) m1 s1 q (EnterJ15E.notWire e4 hnotE),
        hcut1.frame q (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega) hnotLo hnotHi]
    change raw425.basis (OB5.sig 424 q) = false
    rw [NativeJ7.sig_kept 424 q (by omega) (by omega)]
    have hsub : base (q - 16) = q := Nat.sub_add_cancel (by omega)
    rw [← hsub]
    exact (regValue_zero _ _).mp hst.carry _ (List.mem_map.mpr ⟨q - 16, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩)
  have hup : ∀ q : Nat, a015E 425 + 16 ≤ q → q ≤ 529 → v.basis q = false := by
    have hcM : (List.range' (a015E 425 + 16) (530 - (a015E 425 + 16))).all (fun w =>
        decide (¬ MayTouch15E e4 (windowNet15E e4 w))) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have hcE : (EnterJ15E.ports e4).all (fun w => !decide (a015E 425 + 16 ≤ (w : Nat) ∧ (w : Nat) ≤ 529)) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have hcHiMem : (List.range' 509 20).all (fun z => decide ((z, 839 + (z - 494)) ∈ Portal425Flag.hiPairs)) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro q lo hi
    have hnotE : (q : Wire) ∉ EnterJ15E.ports e4 := fun hm => by
      have s := List.all_eq_true.mp hcE q hm; simp [lo, hi] at s
    rw [hkeep_body q (of_decide_eq_true (List.all_eq_true.mp hcM q (List.mem_range'_1.mpr ⟨lo, by omega⟩))),
        hpre_def, run_preserves_outside (enterP15E e4) m1 s1 q (EnterJ15E.notWire e4 hnotE)]
    have ha425 : a015E 425 = 493 := by decide
    by_cases hq529 : q < 529
    · have hi_mem : (q, 839 + (q - 494)) ∈ Portal425Flag.hiPairs :=
        of_decide_eq_true (List.all_eq_true.mp hcHiMem q (List.mem_range'_1.mpr ⟨by omega, by omega⟩))
      exact (hcut1.upper (q, 839 + (q - 494)) hi_mem).1
    · have hqeq : q = 529 := by omega
      subst hqeq
      rw [hcut1.frame 529 (by decide) (by decide) (by decide) (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel))]
      change raw425.basis (OB5.sig 424 529) = false
      rw [NativeJ7.sig_kept 424 529 (by decide) (by decide)]
      change raw425.basis (base 513) = false
      have hpw425 : W.compactSkywalkTickPreWidth 425 = 88 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact hst.futureA 513 (by omega) (by decide)
  have hzero_v4 : ∀ q ∈ ([1608, 1609, 1616, 1617] : List Wire), v.basis q = false := by
    have hcM : ([1608, 1609, 1616, 1617] : List Wire).all (fun w =>
        decide (¬ MayTouch15E e4 (windowNet15E e4 w))) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have hcE : (EnterJ15E.ports e4).all (fun w => !([1608, 1609, 1616, 1617] : List Wire).contains w) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have hcLo : (RailPair.sites Portal425Flag.loPairs).all (fun w => !([1608, 1609, 1616, 1617] : List Wire).contains w) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have hcHi : (RailPair.sites Portal425Flag.hiPairs).all (fun w => !([1608, 1609, 1616, 1617] : List Wire).contains w) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro q hq
    have hbnd : 1556 ≤ (q : Nat) ∧ (q : Nat) < 1630 ∧ q ≠ 1615 ∧ q ≠ 1613 ∧ q ≠ 1614 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hnotE : q ∉ EnterJ15E.ports e4 := fun hm => by
      have s := List.all_eq_true.mp hcE q hm; rw [List.contains_iff_mem.mpr hq] at s; simp at s
    have hnotLo : q ∉ RailPair.sites Portal425Flag.loPairs := fun hm => by
      have s := List.all_eq_true.mp hcLo q hm; rw [List.contains_iff_mem.mpr hq] at s; simp at s
    have hnotHi : q ∉ RailPair.sites Portal425Flag.hiPairs := fun hm => by
      have s := List.all_eq_true.mp hcHi q hm; rw [List.contains_iff_mem.mpr hq] at s; simp at s
    rw [hkeep_body q (of_decide_eq_true (List.all_eq_true.mp hcM q hq)),
        hpre_def, run_preserves_outside (enterP15E e4) m1 s1 q (EnterJ15E.notWire e4 hnotE),
        hcut1.frame q hbnd.2.2.1 hbnd.2.2.2.1 hbnd.2.2.2.2 hnotLo hnotHi]
    change raw425.basis (OB5.sig 424 q) = false
    rw [NativeJ7.sig_kept 424 q (by have := hbnd.1; have := hbnd.2.1; unfold Wire at *; omega) (by have := hbnd.1; have := hbnd.2.1; unfold Wire at *; omega)]
    have hsub : base (q - 16) = q := Nat.sub_add_cancel (by have := hbnd.1; unfold Wire at *; omega)
    rw [← hsub]
    exact (regValue_zero _ _).mp hst.carry _ (List.mem_map.mpr ⟨q - 16, List.mem_range'_1.mpr ⟨by have := hbnd.1; unfold Wire at *; omega, by have := hbnd.2.1; unfold Wire at *; omega⟩, rfl⟩)
  have hinp15 : Inputs15E e4 v z425 false S := by
    apply assemble15E e4 v z425 false S hnums hbody.2.1 hrec
    · rw [← saved15E_eq_ys15E e4]
      have eN : e015E (start15E e4) + 5 = EnterJ15E.flagN e4 := by decide
      have eF : e015E (start15E e4) + 3 = EnterJ15E.flagF e4 := by decide
      have eU : e015E (start15E e4) + 4 = EnterJ15E.flagU e4 := by decide
      rw [eN, eF, eU]; exact hsaved
    · exact hzero_v4 1616 (by decide)
    · exact hzero_v4 1617 (by decide)
    · intro q hq; simp only [tailTemps15E, List.mem_range'_1] at hq
      have hs4 : start15E e4 = 425 := rfl
      have he425 : e015E 425 = 1610 := by decide
      exact hquiet_v q (by rw [hs4] at hq; omega) (by rw [hs4] at hq; omega)
    · intro q h1 h2
      have hs4 : start15E e4 = 425 := rfl
      have ha425 : a015E 425 = 493 := by decide
      exact hup q (by rw [hs4] at h1; omega) (by rw [hs4] at h2; omega)
    · exact hzero_v4 1609 (by decide)
    · exact hzero_v4 1608 (by decide)
    · have hpk_notM : ¬ MayTouch15E e4 (windowNet15E e4 (EnterJ15E.parked e4)) := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      have epk : b015E (start15E e4) + 16 = EnterJ15E.parked e4 := by decide
      rw [epk, hkeep_body _ hpk_notM]
      exact EnterProof17.actual_parked (EnterJ15E.ports e4) _ (sb15E (start15E e4)) 15 z425 false S hff1.2.1
  obtain ⟨s3, hs3_def⟩ : ∃ st : State, st = run (leaveP15E e4) m3 v := ⟨_, rfl⟩
  have hpair := leaveP15E_pair e4 v z425 false S hinp15
  have hpair_eq : s3 = run (leaveUnred15E e4) m3 v := hs3_def.trans (hpair.1 m3)
  have harch := archiveCut15E_core e4 v m3 z425 false S hinp15
  rw [← hs3_def] at harch
  have hclear : ∀ q ∈ zeros15E e4, s3.basis q = false := by rw [hs3_def]; exact boundaryClean15E e4 v m3 z425 false S hinp15 hquiet_v
  have hendState : SkywalkNat.step^[15] z425 = unsigned 440 x p := by
    show SkywalkNat.step^[15] (SkywalkNat.step^[425] (SkywalkNat.init x p)) = SkywalkNat.step^[440] (SkywalkNat.init x p)
    rw [show (440 : Nat) = 425 + 15 by decide, Nat.add_comm, Function.iterate_add_apply]
  let ufl := LeaveJ7.Admission.flags z425 false S
  have hrail15 : StairSegment.railAt r0 15 =
      SkywalkRails.encode ufl.1 ufl.2 (unsigned 440 x p).u (unsigned 440 x p).v := by
    have hl := SharedSigned.lift 15 false S z425 hnums.odd
    rw [hendState] at hl
    exact hl
  have hnextIn : SkywalkIntegerInput (L15E e4)
      (SkywalkRails.encode ufl.1 ufl.2 (SkywalkNat.step^[15] z425).u (SkywalkNat.step^[15] z425).v).a
      (SkywalkRails.encode ufl.1 ufl.2 (SkywalkNat.step^[15] z425).u (SkywalkNat.step^[15] z425).v).b
      ufl.1 raw440.basis := by
    have li := StairSegment.local_input base 425 440 r0 (by decide) _ h440.2
    rw [show (440 : Nat) - 425 = 15 from rfl, hrail15] at li
    have hL : L15E e4 = W.compactSkywalkTickLayout base 440 :=
      congrArg (W.compactSkywalkTickLayout base) (show start15E e4 + 15 = 440 from rfl)
    have hg_enc : ∀ (g s : Bool) (u v : Int), (SkywalkRails.encode g s u v).g = g := fun g _ _ _ => by cases g <;> rfl
    rw [hg_enc] at li
    rw [hL, hendState]; exact li
  have hrails := boundaryRails15E e4 v m3 z425 false S hinp15
    (fun q lo hi => hup q lo (by
      have h528 : start15E e4 + 30 + Partial.railP (start15E e4 + 15) = 528 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      omega)) _ hnextIn
  have hkept : physicalCells15E e4 s3 = physicalCells15E e4 v := harch.1.trans hrec.symm
  have hkeep424_base : raw440.basis (base 424) = raw425.basis (base 424) := by
    have hs1 : (run (W.compactSkywalkTick base 425) [] raw425).basis (base 424) = raw425.basis (base 424) := by
      have hfit425 := StairBridgeDomain.canonical_real_fit x p 425 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide)
      have hr := W.compactSkywalkTickOutput_spec base 425 (by decide) base_pool_nodup r0.a r0.b false
        hfit425.odd hfit425.halfMin hfit425.halfMax hfit425.otherMin hfit425.otherMax raw425 [] (hlay425 ▸ hinp')
      exact hr.2.2.2.2.2.1.trans hst.previous.symm
    have hsp : WideReference.span 425 15 = W.compactSkywalkTick base 425 ++ WideReference.span 426 14 := rfl
    rw [hraw440_def]
    rw [hsp, run_append, run_take, List.drop_nil]
    exact (WideReference.span_unchanged 426 14 (base 424) (by decide) (fun a ha hr => by
      unfold WideReference.RawRead at hr; simp only [base, skywalkPoolPreviousId, Wire] at hr
      split_ifs at hr <;> omega) _ []).trans hs1
  have h1469_1483 : ∀ q : Wire, 1469 ≤ (q : Nat) → (q : Nat) < 1484 →
      s3.basis q = (pullState (OB5.sig 439) raw440).basis q := by
    intro q lo hi
    have hcM : (List.range' 1469 15).all (fun w => decide (¬ MayTouch15E e4 (windowNet15E e4 w))) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have hcE : (EnterJ15E.ports e4).all (fun w => !decide (1469 ≤ (w : Nat) ∧ (w : Nat) < 1484)) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have hcLo : (RailPair.sites Portal425Flag.loPairs).all (fun w => !decide (1469 ≤ (w : Nat) ∧ (w : Nat) < 1484)) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have hcHi : (RailPair.sites Portal425Flag.hiPairs).all (fun w => !decide (1469 ≤ (w : Nat) ∧ (w : Nat) < 1484)) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have hnotE : q ∉ EnterJ15E.ports e4 := fun hm => by
      have s := List.all_eq_true.mp hcE q hm; simp [lo, hi] at s
    have hnotLo : q ∉ RailPair.sites Portal425Flag.loPairs := fun hm => by
      have s := List.all_eq_true.mp hcLo q hm; simp [lo, hi] at s
    have hnotHi : q ∉ RailPair.sites Portal425Flag.hiPairs := fun hm => by
      have s := List.all_eq_true.mp hcHi q hm; simp [lo, hi] at s
    have hnotL : ¬ leaveBox15E (start15E e4) q := by
      have hs4 : start15E e4 = 425 := rfl; rw [hs4]
      have ha0 : a015E 425 = 493 := by decide
      have hb0 : b015E 425 = 823 := by decide
      have hbt : Partial.bTopP 425 = 873 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      unfold leaveBox15E at *; rw [ha0, hb0, hbt] at *; unfold Wire at *; omega
    rw [hs3_def, leave15E_keeps e4 q hnotL m3 v,
        hkeep_body q (of_decide_eq_true (List.all_eq_true.mp hcM q (List.mem_range'_1.mpr ⟨lo, by omega⟩))),
        hpre_def, run_preserves_outside (enterP15E e4) m1 s1 q (EnterJ15E.notWire e4 hnotE),
        hcut1.frame q (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega) hnotLo hnotHi]
    change raw425.basis (OB5.sig 424 q) = raw440.basis (OB5.sig 439 q)
    have h424 : OB5.sig 424 q = base (1028 + ((q : Nat) - 1044)) := by
      rw [sig_fixed (by unfold Wire at *; omega) (by unfold Wire at *; omega)]; unfold base Wire at *; omega
    have h439 : OB5.sig 439 q = base (3097 - (q : Nat)) := by
      rw [NativeJ7.sig_moved 439 q (Or.inl ⟨by unfold Wire at *; omega, by unfold Wire at *; omega⟩)]; unfold base Wire at *; omega
    rw [h424, h439, hst.futureS ((q : Nat) - 1044) (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
    exact ((regValue_zero _ _).mp h440.2.carry _ (List.mem_map.mpr ⟨3097 - (q : Nat), List.mem_range'_1.mpr ⟨by unfold Wire at *; omega, by unfold Wire at *; omega⟩, rfl⟩)).symm
  have h1301_1468 : ∀ q : Wire, 1301 ≤ (q : Nat) → (q : Nat) ≤ 1468 →
      s3.basis q = (pullState (OB5.sig 439) raw440).basis q := by
    intro q lo hi
    have hnotL : ¬ leaveBox15E (start15E e4) q := by
      have hs4 : start15E e4 = 425 := rfl; rw [hs4]
      have ha0 : a015E 425 = 493 := by decide
      have hb0 : b015E 425 = 823 := by decide
      have hbt : Partial.bTopP 425 = 873 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      unfold leaveBox15E at *; rw [ha0, hb0, hbt] at *; unfold Wire at *; omega
    have hwn : windowNet15E e4 q = 3113 - q := NativeJ7.sig_moved 439 q (Or.inl ⟨lo, by unfold Wire at *; omega⟩)
    have hnotMay : ¬ MayTouch15E e4 (windowNet15E e4 q) := by
      rw [hwn]; unfold MayTouch15E; simp only [shape15E, smallBits15E, sb15E, start15E, e4, Wire] at *; omega
    have hcE : (EnterJ15E.ports e4).all (fun w => !decide (1301 ≤ (w : Nat) ∧ (w : Nat) ≤ 1468)) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have hcLo : (RailPair.sites Portal425Flag.loPairs).all (fun w => !decide (1301 ≤ (w : Nat) ∧ (w : Nat) ≤ 1468)) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have hcHi : (RailPair.sites Portal425Flag.hiPairs).all (fun w => !decide (1301 ≤ (w : Nat) ∧ (w : Nat) ≤ 1468)) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have hnotE : q ∉ EnterJ15E.ports e4 := fun hm => by
      have s := List.all_eq_true.mp hcE q hm; simp [lo, hi] at s
    have hnotLo : q ∉ RailPair.sites Portal425Flag.loPairs := fun hm => by
      have s := List.all_eq_true.mp hcLo q hm; simp [lo, hi] at s
    have hnotHi : q ∉ RailPair.sites Portal425Flag.hiPairs := fun hm => by
      have s := List.all_eq_true.mp hcHi q hm; simp [lo, hi] at s
    rw [hs3_def, leave15E_keeps e4 q hnotL m3 v, hkeep_body q hnotMay,
        hpre_def, run_preserves_outside (enterP15E e4) m1 s1 q (EnterJ15E.notWire e4 hnotE),
        hcut1.frame q (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega) hnotLo hnotHi]
    have h424 : OB5.sig 424 q = 3113 - q := NativeJ7.sig_moved 424 q (Or.inl ⟨lo, by unfold Wire at *; omega⟩)
    have h439 : OB5.sig 439 q = 3113 - q := NativeJ7.sig_moved 439 q (Or.inl ⟨lo, by unfold Wire at *; omega⟩)
    change raw425.basis (OB5.sig 424 q) = raw440.basis (OB5.sig 439 q)
    rw [h424, h439]
    rw [hraw440_def]; exact (WideReference.span_unchanged 425 15 (3113 - q) (by decide) (fun a ha hr => by
      unfold WideReference.RawRead at hr
      have hw_eq : W.compactSkywalkTickPreWidth (425 + a) = 513 - (425 + a) := by
        have : ∀ k < 15, W.compactSkywalkTickPreWidth (425 + k) = 513 - (425 + k) := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        exact this a ha
      rw [hw_eq] at hr
      have hp : skywalkPoolPreviousId (425 + a) = 424 + a := by unfold skywalkPoolPreviousId; split_ifs <;> omega
      rw [hp] at hr; simp only [base, Wire] at *; omega) raw425 []).symm
  have hleft : ∀ q, leftovers15E e4 q → s3.basis q = (pullState (OB5.sig 439) raw440).basis q := by
    intro q hq
    rcases hq with ⟨lo, hi⟩ | ⟨lo, hi⟩ | hq | ⟨lo, hi, hle⟩
    · -- `440 ≤ q < 456`: `q = 440` (`base 424` kept) or `441..455` (`g`-letters `425..439`):
      have hs4 : start15E e4 = 425 := rfl; rw [hs4] at lo hi
      by_cases hq440 : (q : Nat) = 440
      · have hqe : q = 440 := hq440; subst hqe
        have hnotL : ¬ leaveBox15E (start15E e4) 440 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        have hv440 : v.basis 440 = pre.basis 440 := by
          have hnot14 : (440 : Wire) ∉ spanSites15E e4 1 14 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          have hbody_eq : v = run (routed15E e4 1 14) (m2.drop (measurementCount (routed15E e4 0 1))) (run (routed15E e4 0 1) m2 pre) := by
            simp only [hv_def, body15E, List.append_nil, List.nil_append, run_append, run_take]
          rw [hbody_eq, run_preserves_outside (routed15E e4 1 14) _ _ 440 (fun u => hnot14 (route15E_sites e4 1 14 (by decide) 440 u))]
          exact first_preserves15E e4 Z hpar pre m2 hready.2.1 440 (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel))
        have hpre440 : pre.basis 440 = false := by
          have hprev := hready.2.1.2.2.1
          have hp0 : windowNet15E e4 (IntegerPacket.ports (shape15E e4) 0).previous = 440 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          have hzg : Z.g = false := rfl
          change pre.basis (windowNet15E e4 (IntegerPacket.ports (shape15E e4) 0).previous) = Z.g at hprev
          rw [hp0, hzg] at hprev; exact hprev
        rw [hs3_def, leave15E_keeps e4 440 hnotL m3 v, hv440, hpre440]
        change false = raw440.basis (OB5.sig 439 440)
        rw [NativeJ7.sig_kept 439 440 (by decide) (by decide), show (440 : Wire) = base 424 by decide, hkeep424_base]
        exact hst.previous.symm
      · have hidx : (q : Nat) - 441 < 15 := by unfold Wire at *; omega
        have hlet := (h440.2.letters (425 + ((q : Nat) - 441)) (by omega) (by unfold Wire at *; omega)).1
        have hsig : OB5.sig 439 q = base (425 + ((q : Nat) - 441)) := by
          rw [NativeJ7.sig_kept 439 q (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
          unfold base Wire at *; omega
        have hcell := congrArg (fun xs => StairArchiveRaw.read xs ((q : Nat) - 441)) (hkept.trans hrec)
        dsimp only at hcell
        have hrd := WideReference.read_trace 15 ((q : Nat) - 441) hidx r0
        have hpc : (StairArchiveRaw.read (physicalCells15E e4 s3) ((q : Nat) - 441)).1 = s3.basis q := by
          have hall : (List.finRange 15).all (fun k => decide (windowNet15E e4 (IntegerPacket.ports (shape15E e4) k.val).a0 = 441 + k.val)) = true := by
            (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          have hk := of_decide_eq_true (List.all_eq_true.mp hall ⟨(q : Nat) - 441, hidx⟩ (List.mem_finRange _))
          unfold physicalCells15E; rw [StairPacket.read_cells _ _ _ _ _ hidx, Nat.zero_add]
          unfold IntegerPacket.cell mappedBasis15E
          change s3.basis (windowNet15E e4 (IntegerPacket.ports (shape15E e4) ((q : Nat) - 441)).a0) = s3.basis q
          rw [hk, show (441 + ((q : Nat) - 441) : Wire) = q by unfold Wire at *; omega]
        change s3.basis q = raw440.basis (OB5.sig 439 q)
        rw [hsig, hlet, ← hpc, hcell, hrd]; simp only [Nat.add_sub_cancel_left]
    · -- `1469 ≤ q < 1484`: both `false`!
      have hs4 : start15E e4 = 425 := rfl; rw [hs4] at lo hi
      exact h1469_1483 q (by omega) (by omega)
    · -- `releasedSite15E e4`: `q = 529` or `859 ≤ q ≤ 873` or `1301 ≤ q ≤ 1483`
      rcases hq with h529 | ⟨lo, hi⟩ | ⟨lo, hi⟩
      · have hqe : q = 529 := by
          have h529' : start15E e4 + 31 + Partial.railP (start15E e4 + 15) = 529 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          change (q : Nat) = start15E e4 + 31 + Partial.railP (start15E e4 + 15) at h529
          rw [h529'] at h529; exact h529
        subst hqe
        have hs3 : s3.basis 529 = false := by
          rw [hs3_def, leave15E_keeps e4 529 (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) m3 v]
          exact hup 529 (by decide) (le_refl 529)
        change s3.basis 529 = raw440.basis (OB5.sig 439 529)
        rw [hs3, NativeJ7.sig_kept 439 529 (by decide) (by decide)]
        change false = raw440.basis (base 513)
        have hpw440 : W.compactSkywalkTickPreWidth 440 = 73 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        exact (h440.2.futureA 513 (by omega) (by decide)).symm
      · have h1 : 785 + Partial.railP (start15E e4 + 15) = 858 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        have h2 : 785 + Partial.railP (start15E e4) = 873 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        have hlo859_1 : 859 ≤ (q : Nat) := by change 785 + Partial.railP (start15E e4 + 15) < (q : Nat) at lo; rw [h1] at lo; exact Nat.succ_le_of_lt lo
        have hlo859_2 : (q : Nat) ≤ 873 := by change (q : Nat) ≤ 785 + Partial.railP (start15E e4) at hi; rw [h2] at hi; exact hi
        have hcZ : (List.range' 859 15).all (fun z => decide (z ∈ zeros15E e4)) = true := by
          (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        have hs3 : s3.basis q = false :=
          hclear q (of_decide_eq_true (List.all_eq_true.mp hcZ q (List.mem_range'_1.mpr ⟨hlo859_1, by omega⟩)))
        change s3.basis q = raw440.basis (OB5.sig 439 q)
        rw [hs3, NativeJ7.sig_kept 439 q (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
        have hsub : base ((q : Nat) - 16) = q := by unfold base Wire at *; omega
        rw [← hsub]
        have hpw440 : W.compactSkywalkTickPreWidth 440 = 73 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        exact (h440.2.futureB ((q : Nat) - 16) (by unfold Wire at *; omega) (by unfold Wire at *; omega)).symm
      · have hs4 : start15E e4 = 425 := rfl; rw [hs4] at hi
        by_cases h1468 : (q : Nat) ≤ 1468
        · exact h1301_1468 q (by unfold Wire at *; omega) h1468
        · exact h1469_1483 q (by unfold Wire at *; omega) (by unfold Wire at *; omega)
    · -- `1630 ≤ q ≤ 1644` (`s`-letters `425..439`)!
      have hs4 : start15E e4 = 425 := rfl; rw [hs4] at lo hi
      have hqB1 : 1630 ≤ (q : Nat) := by unfold Wire at *; omega
      have hqB2 : (q : Nat) ≤ 1644 := by unfold Wire at *; omega
      have hidx : 1644 - (q : Nat) < 15 := by unfold Wire at *; omega
      have hlet := (h440.2.letters (425 + (1644 - (q : Nat))) (by unfold Wire at *; omega) (by unfold Wire at *; omega)).2
      have hsig : OB5.sig 439 q = base (1028 + (425 + (1644 - (q : Nat)))) := by
        rw [NativeJ7.sig_moved 439 q (Or.inr ⟨by unfold Wire at *; omega, by unfold Wire at *; omega⟩)]
        unfold base Wire at *; omega
      have hcell := congrArg (fun xs => StairArchiveRaw.read xs (1644 - (q : Nat))) (hkept.trans hrec)
      dsimp only at hcell
      have hrd := WideReference.read_trace 15 (1644 - (q : Nat)) hidx r0
      have hpc : (StairArchiveRaw.read (physicalCells15E e4 s3) (1644 - (q : Nat))).2 = s3.basis q := by
        have hall : (List.finRange 15).all (fun k => decide (windowNet15E e4 (IntegerPacket.ports (shape15E e4) k.val).history = 1644 - k.val)) = true := by
          (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        have hk := of_decide_eq_true (List.all_eq_true.mp hall ⟨1644 - (q : Nat), hidx⟩ (List.mem_finRange _))
        unfold physicalCells15E; rw [StairPacket.read_cells _ _ _ _ _ hidx, Nat.zero_add]
        unfold IntegerPacket.cell mappedBasis15E
        change s3.basis (windowNet15E e4 (IntegerPacket.ports (shape15E e4) (1644 - (q : Nat))).history) = s3.basis q
        rw [hk, show (1644 - (1644 - (q : Nat)) : Wire) = q by unfold Wire at *; omega]
      change s3.basis q = raw440.basis (OB5.sig 439 q)
      rw [hsig, hlet, ← hpc, hcell, hrd]; simp only [Nat.add_sub_cancel_left]
  let xs := SkywalkTrace.trace 15 r0
  have par := recordedParity15E e4 v _ false S ⟨hinp15.farSmall, hinp15.endSmall⟩ hinp15.odd hinp15.record
  have ev := recordedEvents15E e4 v _ false S ⟨hinp15.farSmall, hinp15.endSmall⟩ hinp15.odd hinp15.record
  have hw := whole15E_result e4 v m3 z425 ufl.1 ufl.2 ⟨hinp15.farSmall, hinp15.endSmall⟩ hinp15.odd
    hinp15.room hinp15.fit hinp15.nextFarSmall hinp15.ready hinp15.fresh hinp15.scratch hinp15.temp
    hinp15.clean hinp15.cPool hinp15.crtScratch hinp15.padding hinp15.bank hinp15.zero par hinp15.far hinp15.side ev.2
    (recordedFlag15E e4 v _ false S ⟨hinp15.farSmall, hinp15.endSmall⟩ hinp15.odd hinp15.record hinp15.far hinp15.side)
    xs (SkywalkTrace.trace_length _ _) (LeaveJ7.Far.certifiedChain _ _ _ _ ⟨hinp15.farSmall, hinp15.endSmall⟩ hinp15.odd)
    (LeaveJ7.Far.firstSwap _ _ _ _ ⟨hinp15.farSmall, hinp15.endSmall⟩ hinp15.odd) (fun i hi => ev.1 i (by omega))
  have hfar440 : Shadow.far (sb15E 440) 15 (unsigned 440 x p) ↔ 2 * 2 ^ 44 ≤ (unsigned 440 x p).u + (unsigned 440 x p).v := by
    unfold Shadow.far Shadow.high Shadow.limb
    rw [show sb15E 440 = 29 by decide, show (29 : Nat) + 15 = 44 by decide]
    exact Nat.le_div_iff_mul_le (by positivity)
  have hspan_out : ∀ q : Wire, ¬ Shadow20.WideReference20.Box20 425 15 q → q ≠ 440 → raw440.basis q = raw425.basis q := by
    intro q nb n440
    rw [hraw440_def]; apply WideReference.span_unchanged 425 15 q (by decide)
    intro a ha hr
    unfold WideReference.RawRead at hr
    have hw_eq : W.compactSkywalkTickPreWidth (425 + a) = 513 - (425 + a) := by
      have : ∀ k < 15, W.compactSkywalkTickPreWidth (425 + k) = 513 - (425 + k) := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact this a ha
    rw [hw_eq] at hr
    apply nb; unfold Shadow20.WideReference20.Box20
    rw [show (425 : Nat) + 15 - 1 = 439 by decide, show W.narrowSkywalkRouteWidth 425 = 88 by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel), show W.narrowSkywalkRouteWidth 439 = 74 by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)]
    rcases hr with h | h | h | h | h
    · left; simp only [base, Wire] at *; omega
    · right; left; simp only [base, Wire] at *; omega
    · right; right; right; simp only [base, Wire] at *; omega
    · have hp : skywalkPoolPreviousId (425 + a) = 424 + a := by unfold skywalkPoolPreviousId; split_ifs <;> omega
      rw [hp] at h; simp only [base, Wire] at *
      by_cases ha0 : a = 0
      · exfalso; exact n440 (by unfold Wire at *; omega)
      · left; unfold Wire at *; omega
    · right; right; left; simp only [base, Wire] at *; omega
  let inBox425 (w : Wire) : Bool :=
    decide ((440 ≤ (w : Nat) ∧ (w : Nat) ≤ 529) ∨ (786 ≤ (w : Nat) ∧ (w : Nat) ≤ 873) ∨
      (1556 ≤ (w : Nat) ∧ (w : Nat) ≤ 1644) ∨ (1469 ≤ (w : Nat) ∧ (w : Nat) < 1484))
  have hboxE : ∀ w ∈ wires (enterP15E e4), inBox425 w = true := by
    have hc : (EnterJ15E.ports e4).all inBox425 = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro w hw; by_contra h
    have hnp : w ∉ EnterJ15E.ports e4 := fun hm => h (List.all_eq_true.mp hc w hm)
    exact EnterJ15E.notWire e4 hnp hw
  have hboxP : ∀ w, inBox425 w = false → s1.basis w = s0.basis w := by
    have hcLo : (RailPair.sites Portal425Flag.loPairs).all inBox425 = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have hcHi : (RailPair.sites Portal425Flag.hiPairs).all inBox425 = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro w hw
    exact hcut1.frame w
      (by intro heq; subst heq; revert hw; decide)
      (by intro heq; subst heq; revert hw; decide)
      (by intro heq; subst heq; revert hw; decide)
      (fun hm => by rw [List.all_eq_true.mp hcLo w hm] at hw; exact Bool.noConfusion hw)
      (fun hm => by rw [List.all_eq_true.mp hcHi w hm] at hw; exact Bool.noConfusion hw)
  have hcut3 : PackedCut Portal440Flag.loPairs Portal440Flag.hiPairs 455 1608 1606 1607
      (PortalValues.negative ufl.2 (unsigned 440 x p).u)
      (decide (2 * 2 ^ 44 ≤ (unsigned 440 x p).u + (unsigned 440 x p).v))
      (decide (2 * 2 ^ 44 ≤ (unsigned 440 x p).u + (unsigned 440 x p).v ∧ 2 ^ 29 ≤ (unsigned 440 x p).u))
      (pullState (OB5.sig 439) raw440) (eraseSites ParkEndpoint440.src s3) := by
    refine assembleCut15E_exit440 s3 (pullState (OB5.sig 439) raw440) _ _ _
      (by rw [hpair_eq]; exact hw.1.trans (hbody.1.trans (hready.1.trans (hcut1.phase.trans h440.1.symm))))
      ?_ ?_ ?_ (fun i => by rw [hs3_def]; exact hrails.1 i) (fun i => by rw [hs3_def]; exact hrails.2 i) ?_ ?_ hleft hclear ?_
    · rw [hpair_eq, ← hendState]; exact hw.2.2.2.1
    · rw [hpair_eq, ← hendState, show (1606 : Wire) = e015E (start15E e4 + 15) + 3 by decide]
      exact hw.2.1.trans (decide_eq_decide.mpr (by rw [hendState]; exact hfar440))
    · rw [hpair_eq, ← hendState, show (1607 : Wire) = e015E (start15E e4 + 15) + 4 by decide]
      refine hw.2.2.1.trans ?_
      rw [← Bool.decide_and]
      exact decide_eq_decide.mpr (by
        rw [show start15E e4 + 15 = 440 by decide, show sb15E 440 = 29 by decide, hendState]
        exact ⟨fun ⟨hf, hu⟩ => ⟨hfar440.mp hf, hu⟩, fun ⟨hf, hu⟩ => ⟨hfar440.mpr hf, hu⟩⟩)
    · intro q nb nl nm
      have hnotL : ¬ leaveBox15E (start15E e4) q := fun hb => nb (by
        have hs4 : start15E e4 = 425 := rfl; rw [hs4] at hb
        unfold leaveBox15E Shadow20.WideReference20.Box20 at *
        rw [show (425 : Nat) + 15 - 1 = 439 by decide, show W.narrowSkywalkRouteWidth 425 = 88 by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel), show W.narrowSkywalkRouteWidth 439 = 74 by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)]
        have ha0 : a015E 425 = 493 := by decide
        have hb0 : b015E 425 = 823 := by decide
        have hbt : Partial.bTopP 425 = 873 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        rw [ha0, hb0, hbt] at hb; unfold Wire at *
        rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; omega
        · left; omega
        · right; left; omega
        · right; right; left; omega)
      rw [hs3_def, leave15E_keeps e4 q hnotL m3 v]
      have hmir : ¬ (2069 ≤ (q : Nat) + 439 ∧ (q : Nat) ≤ 1812) := by
        intro h; by_cases hle1644 : (q : Nat) ≤ 1644
        · apply nl; unfold leftovers15E; right; right; right; simp only [start15E, e4, Wire] at *; omega
        · exact nm ⟨by unfold Wire at *; omega, h.2⟩
      by_cases hmid_s : 1301 ≤ (q : Nat) ∧ (q : Nat) ≤ 1468
      · -- `q ∈ [1301..1468]`: `OB5.sig 424 q = OB5.sig 439 q = 3113 - q ∈ [1645..1812]`, untouched by `core425F` & `span 425 15`!
        have hwn : windowNet15E e4 q = 3113 - q := NativeJ7.sig_moved 439 q (Or.inl ⟨hmid_s.1, by unfold Wire at *; omega⟩)
        have hnotMay : ¬ MayTouch15E e4 (windowNet15E e4 q) := by
          rw [hwn]; unfold MayTouch15E; simp only [shape15E, smallBits15E, sb15E, start15E, e4, Wire] at *; omega
        have hnotE : q ∉ wires (enterP15E e4) := fun u => by
          have hb := of_decide_eq_true (hboxE q u); unfold Wire at *; omega
        have hnotP : inBox425 q = false := by simp only [inBox425, decide_eq_false_iff_not]; unfold Wire at *; omega
        rw [hkeep_body q hnotMay, hpre_def, run_preserves_outside (enterP15E e4) m1 s1 q hnotE, hboxP q hnotP]
        have h424 : OB5.sig 424 q = 3113 - q := NativeJ7.sig_moved 424 q (Or.inl ⟨hmid_s.1, by unfold Wire at *; omega⟩)
        have h439 : OB5.sig 439 q = 3113 - q := NativeJ7.sig_moved 439 q (Or.inl ⟨hmid_s.1, by unfold Wire at *; omega⟩)
        change raw425.basis (OB5.sig 424 q) = raw440.basis (OB5.sig 439 q)
        rw [h424, h439]
        exact (hspan_out (3113 - q) (by
          unfold Shadow20.WideReference20.Box20
          rw [show (425 : Nat) + 15 - 1 = 439 by decide, show W.narrowSkywalkRouteWidth 425 = 88 by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel), show W.narrowSkywalkRouteWidth 439 = 74 by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)]
          simp only [Wire] at *; omega) (by unfold Wire at *; omega)).symm
      · have hstill : ¬ (1301 ≤ (q : Nat) ∧ (q : Nat) ≤ 1044 + 439) := by
          intro h; apply nb; unfold Shadow20.WideReference20.Box20
          rw [show (425 : Nat) + 15 - 1 = 439 by decide, show W.narrowSkywalkRouteWidth 425 = 88 by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel), show W.narrowSkywalkRouteWidth 439 = 74 by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)]
          right; right; right; simp only [Wire] at *; omega
        have hwn : windowNet15E e4 q = q := sig_fixed hstill hmir
        have hnotMay : ¬ MayTouch15E e4 (windowNet15E e4 q) := by
          rw [hwn]; intro mt; apply nb
          unfold MayTouch15E at mt; unfold Shadow20.WideReference20.Box20
          rw [show (425 : Nat) + 15 - 1 = 439 by decide, show W.narrowSkywalkRouteWidth 425 = 88 by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel), show W.narrowSkywalkRouteWidth 439 = 74 by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)]
          simp only [shape15E, smallBits15E, sb15E, start15E, e4, Wire] at mt ⊢; omega
        have hnotE : q ∉ wires (enterP15E e4) := fun u => by
          apply nb; have hb := of_decide_eq_true (hboxE q u)
          unfold Shadow20.WideReference20.Box20
          rw [show (425 : Nat) + 15 - 1 = 439 by decide, show W.narrowSkywalkRouteWidth 425 = 88 by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel), show W.narrowSkywalkRouteWidth 439 = 74 by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)]
          simp only [Wire] at *; omega
        rw [hkeep_body q hnotMay, hpre_def, run_preserves_outside (enterP15E e4) m1 s1 q hnotE]
        have hpull424 : OB5.sig 424 q = q := sig_fixed (fun ⟨h1, h2⟩ => hstill ⟨h1, Nat.le_trans h2 (by decide)⟩) (fun ⟨h1, h2⟩ => hmir ⟨Nat.le_trans h1 (Nat.add_le_add_left (by decide) _), h2⟩)
        have hpull439 : OB5.sig 439 q = q := sig_fixed hstill hmir
        by_cases hq440 : q = 440
        · subst hq440
          have hkeep424 : raw440.basis (base 424) = raw425.basis (base 424) := by
            have hs1 : (run (W.compactSkywalkTick base 425) [] raw425).basis (base 424) = raw425.basis (base 424) := by
              have hfit425 := StairBridgeDomain.canonical_real_fit x p 425 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide)
              have hr := W.compactSkywalkTickOutput_spec base 425 (by decide) base_pool_nodup r0.a r0.b false
                hfit425.odd hfit425.halfMin hfit425.halfMax hfit425.otherMin hfit425.otherMax raw425 [] hinp'
              exact hr.2.2.2.2.2.1.trans hst.previous.symm
            have hsp : WideReference.span 425 15 = W.compactSkywalkTick base 425 ++ WideReference.span 426 14 := rfl
            rw [hraw440_def]
            rw [hsp, run_append, run_take, List.drop_nil]
            exact (WideReference.span_unchanged 426 14 (base 424) (by decide) (fun a ha hr => by
              unfold WideReference.RawRead at hr; simp only [base, skywalkPoolPreviousId] at hr
              split_ifs at hr <;> omega) _ []).trans hs1
          have hp440 : s1.basis 440 = s0.basis 440 :=
            hcut1.frame 440 (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel))
          change s1.basis 440 = raw440.basis (OB5.sig 439 440)
          rw [hp440, hpull439]; change raw425.basis (OB5.sig 424 440) = raw440.basis (base 424)
          rw [hpull424]; exact hkeep424.symm
        · have hnotP : inBox425 q = false := by
            simp only [inBox425, decide_eq_false_iff_not]; intro hb; apply nb
            unfold Shadow20.WideReference20.Box20
            rw [show (425 : Nat) + 15 - 1 = 439 by decide, show W.narrowSkywalkRouteWidth 425 = 88 by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel), show W.narrowSkywalkRouteWidth 439 = 74 by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)]
            simp only [Wire] at *; omega
          rw [hboxP q hnotP]
          change raw425.basis (OB5.sig 424 q) = raw440.basis (OB5.sig 439 q)
          rw [hpull424, hpull439]
          exact (hspan_out q nb hq440).symm
    · intro q lo hi
      rw [hs3_def, leave15E_keeps_mirror e4 q lo m3 v]
      have hwn : windowNet15E e4 q = 3113 - q := NativeJ7.sig_moved 439 q (Or.inr ⟨by unfold Wire at *; omega, hi⟩)
      have hnotMay : ¬ MayTouch15E e4 (windowNet15E e4 q) := by
        rw [hwn]; unfold MayTouch15E; simp only [shape15E, smallBits15E, sb15E, start15E, e4, Wire] at *; omega
      have hnotE : q ∉ wires (enterP15E e4) := fun u => by
        have hb := of_decide_eq_true (hboxE q u); unfold Wire at *; omega
      have hnotP : inBox425 q = false := by simp only [inBox425, decide_eq_false_iff_not]; unfold Wire at *; omega
      rw [hkeep_body q hnotMay, hpre_def, run_preserves_outside (enterP15E e4) m1 s1 q hnotE, hboxP q hnotP]
      have h424 : OB5.sig 424 q = 3113 - q := NativeJ7.sig_moved 424 q (Or.inr ⟨by unfold Wire at *; omega, hi⟩)
      have h439 : OB5.sig 439 q = 3113 - q := NativeJ7.sig_moved 439 q (Or.inr ⟨by unfold Wire at *; omega, hi⟩)
      change raw425.basis (OB5.sig 424 q) = raw440.basis (OB5.sig 439 q)
      rw [h424, h439]
      exact (hspan_out (3113 - q) (by
        unfold Shadow20.WideReference20.Box20
        rw [show (425 : Nat) + 15 - 1 = 439 by decide, show W.narrowSkywalkRouteWidth 425 = 88 by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel), show W.narrowSkywalkRouteWidth 439 = 74 by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)]
        simp only [Wire] at *; omega) (by unfold Wire at *; omega)).symm
    · intro q lo hs' hi
      change raw440.basis (OB5.sig 439 q) = false
      rw [NativeJ7.sig_kept 439 q (by omega) (by omega)]
      have hsub : base (q - 16) = q := Nat.sub_add_cancel (by omega)
      rw [← hsub]
      exact (regValue_zero _ _).mp h440.2.carry _ (List.mem_map.mpr ⟨q - 16, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩)
  have hsm440 : Shadow7.SmallIfFar 29 15 (unsigned 440 x p) :=
    (inputs15E x p 440 (lt_trans good.small good.cap) good.cap (by decide)).1
  have hinp440 : SkywalkIntegerInput (W.compactSkywalkTickLayout base 440)
      (SkywalkRails.encode ufl.1 ufl.2 (unsigned 440 x p).u (unsigned 440 x p).v).a
      (SkywalkRails.encode ufl.1 ufl.2 (unsigned 440 x p).u (unsigned 440 x p).v).b ufl.1 raw440.basis := by
    simpa only [hendState] using hnextIn
  have hempty : ∀ q ∈ ParkEndpoint440.dst, s3.basis q = false := by
    intro q hq
    have hclr : q ∈ zeros15E e4 := by
      have : ParkEndpoint440.dst.all (fun w => decide (w ∈ zeros15E e4)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp this q hq)
    exact hclear q hclr
  have hrel440 := ParkEndpoint440.parked_release (unsigned 440 x p) hsm440 raw440 s3 m4
    (m4.drop (measurementCount ParkEndpoint440.parkP440)) ufl.1 ufl.2 hinp440 hcut3 hempty
  have hcore_eq : out = run (Shadow7.portalInvP 440) (m4.drop (measurementCount ParkEndpoint440.parkP440))
      (run ParkEndpoint440.parkP440 m4 s3) := by
    simp only [out, core425F, coreL425F, hs3_def, hv_def, hpre_def, s1, m1, m2, m3, m4, body15E,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.nil_append, List.append_assoc,
      measurementCount_append, List.drop_drop, Nat.add_zero, Nat.add_assoc, run_append, run_take]
  rw [hcore_eq, hrel440.1]
  refine ⟨h440.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq; simp only [ParkEndpoint440.stash, if_neg hq]
  · change s3.basis 1609 = _; exact harch.2.1
  · change s3.basis 1610 = _; have ha2 := harch.2.2.1; rw [harch.1] at ha2; exact ha2
  · change s3.basis 1611 = _; exact harch.2.2.2
  · intro n
    have hcr : core425R = Shadow7.portalP 440 ++ ParkEndpoint440.parkInvP440 ++ leaveInvP15E e4 ++ unbody15E e4 [] ++ enterInvP15E e4 ++ Shadow7.portalInvP 425 := by
      simp only [core425R, coreL425R, unbody15E, List.flatten_cons, List.flatten_nil, List.nil_append, List.append_nil, List.append_assoc]
    rw [hcr, run_append, run_append, run_append, run_append, run_append, ← hrel440.1, hrel440.2, hs3_def, hpair.2 m3, hbody.2.2.2, hpre_def,
        EnterJ15E.return_pending e4 raw425 s1 z425 false S m1 _ hnums.farSmall hcut1' hinp',
        Portal425Flag.release z425 hnums.farSmall raw425 s1 _ false S hinp' hcut1]

private def seg87S35 : List Wire :=
  [1619, 1618, 1616, 1614, 1613, 1611, 1609, 1608, 1606, 1604, 1603, 1601, 1599, 1598, 1596, 1594, 1593, 1591, 1589, 1588, 1586, 1584, 1583, 1581, 1579, 1578, 1576, 1574, 1573, 1571, 1569, 1568, 1566, 1564, 1563]

private def bank86Port (i : Fin 16) : Wire :=
  ArchiveSeg87.codePorts ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

private theorem bank86Port_mem (i : Fin 16) : bank86Port i ∈ bank86 :=
  (bank86_mem_iff (bank86Port i)).mpr ⟨i, rfl⟩

private theorem bank86_mem_port (q : Wire) : q ∈ bank86 ↔ ∃ i : Fin 16, bank86Port i = q :=
  bank86_mem_iff q

private theorem actual86_port {d : Bool} {x : Nat} {a b : State} {rows : StockArchiveBanks.Bank → Nat}
    (h : Paired86 d x a b rows) :
    ∀ i : Fin 16, a.basis (bank86Port i) = (get (ArchivePortAction.code d) i.val).testBit (TailB1Bank86.row86 x) :=
  h.actual86

private theorem stock86_port {d : Bool} {x : Nat} {a b : State} {rows : StockArchiveBanks.Bank → Nat}
    (h : Paired86 d x a b rows) :
    ∀ i : Fin 16, b.basis (bank86Port i) = (get (StairArchiveNativeCut.canonical d d) i.val).testBit (TailB1Bank86.row86 x) :=
  h.stock86

private theorem stage_440_eq_ab (r0 : SkywalkRails.State) (bS bB : BasisState)
    (hS : StairSegment.Stage (StairPhysicalLayout.segmentMap 87) 425 r0 440 bS)
    (hB : StairSegment.Stage base 425 r0 440 bB) :
    (∀ i < 73, bS (StairPhysicalLayout.segmentMap 87 (440 + i)) = bB (base (440 + i))) ∧
    (∀ i < 73, bS (StairPhysicalLayout.segmentMap 87 (770 + i)) = bB (base (770 + i))) := by
  have hsigned_eq : ∀ (r : List Wire) (a b : BasisState),
      signedRegValue r a = signedRegValue r b → ∀ q ∈ r, a q = b q := by
    intro r a b h
    have hr : regValue r a = regValue r b := by
      cases r with
      | nil => simp [regValue]
      | cons w tl =>
        have ha := Arithmetic.regValue_lt (w :: tl) a
        have hb := Arithmetic.regValue_lt (w :: tl) b
        simp only [signedRegValue, signedDecode, List.length_cons, Nat.add_sub_cancel] at h
        simp only [List.length_cons, pow_succ] at ha hb
        split_ifs at h <;> omega
    exact OddStockLockstep.basis_eq_of_regValue_eq r a b hr
  have hpw440 : W.compactSkywalkTickPreWidth 440 = 73 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  refine ⟨?_, ?_⟩
  · have hvS := hS.valueA; have hvB := hB.valueA
    rw [W.compactSkywalkTick_a _ 440 (by decide), hpw440] at hvS hvB
    have hmap : signedRegValue (wireBlock base 440 73) (fun q => bS (StairPhysicalLayout.segmentMap 87 (q - 16))) =
        signedRegValue (wireBlock base 440 73) bB := by
      have h1 : signedRegValue (wireBlock base 440 73) (fun q => bS (StairPhysicalLayout.segmentMap 87 (q - 16))) =
          signedRegValue (wireBlock (StairPhysicalLayout.segmentMap 87) 440 73) bS :=
        StairField2V3JuncSel2.signedRegValue_map2 base (StairPhysicalLayout.segmentMap 87) _ _
          (List.range' 440 73) (fun k _ => by simp [base])
      exact h1.trans (hvS.trans hvB.symm)
    intro i hi
    have hmem : base (440 + i) ∈ wireBlock base 440 73 :=
      List.mem_map.mpr ⟨440 + i, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩
    simpa only [base, Nat.add_sub_cancel] using hsigned_eq _ _ _ hmap _ hmem
  · have hvS := hS.valueB; have hvB := hB.valueB
    rw [W.compactSkywalkTick_b _ 440 (by decide), hpw440] at hvS hvB
    have hmap : signedRegValue (wireBlock base 770 73) (fun q => bS (StairPhysicalLayout.segmentMap 87 (q - 16))) =
        signedRegValue (wireBlock base 770 73) bB := by
      have h1 : signedRegValue (wireBlock base 770 73) (fun q => bS (StairPhysicalLayout.segmentMap 87 (q - 16))) =
          signedRegValue (wireBlock (StairPhysicalLayout.segmentMap 87) 770 73) bS :=
        StairField2V3JuncSel2.signedRegValue_map2 base (StairPhysicalLayout.segmentMap 87) _ _
          (List.range' 770 73) (fun k _ => by simp [base])
      exact h1.trans (hvS.trans hvB.symm)
    intro i hi
    have hmem : base (770 + i) ∈ wireBlock base 770 73 :=
      List.mem_map.mpr ⟨770 + i, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩
    simpa only [base, Nat.add_sub_cancel] using hsigned_eq _ _ _ hmap _ hmem

private theorem fit_railAt_zero {i : Nat} {r r' : SkywalkRails.State}
    (hr : r = r') (hf : StairSegment.Fits i r') :
    StairSegment.Fits i (StairSegment.railAt r (i - i)) := by
  rw [Nat.sub_self]; exact hr ▸ hf

theorem seg87_bridge (x : Nat) (good : Bounds x p) (u0 : State) (mB1 mStk : List Bool)
    (hdec : StairFirstTickV3.Decoded 87 x p u0.basis)
    (hs35 : ∀ q ∈ seg87S35, u0.basis q = false) :
    let w := StairPhysicalPrimitives.midSegmentMap 87
    let P_b1 := renameProgram phiSeg87 core425FD ++ TickRanges.tick w 440 ++ ArchiveSeg87.loadP
    let R_b1 := ArchiveSeg87.restoreP ++ W.ReverseCarry.compactReceiverTick w 440 ++ renameProgram phiSeg87 core425RD
    let P_stk := checkpointPrimitives.tickForward 425 ++ StairReplay.movedForward w 426 4 ++
      TickRanges.tick w 430 ++ StairReplay.movedForward w 431 9 ++
      (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440)
    let outB1 := run P_b1 mB1 u0
    let outStk := run P_stk mStk u0
    outB1.phase = outStk.phase ∧
    (∀ q ∉ bank86, outB1.basis q = outStk.basis q) ∧
    TailB1Bank86.row86 x < 63145 ∧
    ArchiveStockRows.Chronology 425 x p (TailB1Bank86.row86 x) ∧
    (∀ i : Fin 16, outB1.basis (bank86Port i) =
      (get (ArchivePortAction.code true) i.val).testBit (TailB1Bank86.row86 x)) ∧
    (∀ i : Fin 16, outStk.basis (bank86Port i) =
      (get (StairArchiveNativeCut.canonical true true) i.val).testBit (TailB1Bank86.row86 x)) ∧
    (∀ n, run R_b1 n outB1 = u0) := by
  intro w P_b1 R_b1 P_stk outB1 outStk
  have hreal := StairField2V3Walk.p_hyp x good.nonzero good.small
  have hnod := StairPhysicalPrimitives.midSegmentMap_pool_nodup 87 (by decide)
  have hnodS := StairPhysicalLayout.segmentMap_pool_nodup 87 (by decide)
  have hrow := row86_spec x good
  have hr86_lt : TailB1Bank86.row86 x < 63145 := hrow.1
  have hr86_enc : StockCanonicalRow.Encodes (Shadow20.MixedChain425.key86 x p) (TailB1Bank86.row86 x) := hrow.2.1
  have hr86_ch : ArchiveStockRows.Chronology 425 x p (TailB1Bank86.row86 x) := hrow.2.2
  let r0 := StairBridgeDomain.orientRails (StairBridgeDomain.realRails x p 425)
  have hor := StairBridgeDomain.orient_realRails x p 425 good.positive good.odd
  -- 1. Build virtual `raw425` on `base` matching `u0` on `segmentMap 87 (0..2055)`:
  let raw425 : State := ⟨u0.phase, fun q =>
    if 16 ≤ q ∧ q < 16 + 2056 then u0.basis (StairPhysicalLayout.segmentMap 87 (q - 16)) else false⟩
  have hraw_base : ∀ id < 2056, raw425.basis (base id) = u0.basis (StairPhysicalLayout.segmentMap 87 id) := by
    intro id hid; simp only [raw425, base, if_pos (show 16 ≤ id + 16 ∧ id + 16 < 16 + 2056 by omega), Nat.add_sub_cancel]
  have hstage425 : StairSegment.Stage base 425 r0 425 raw425.basis := {
    start_le := le_refl 425
    valueA := by
      have hpw425 : W.compactSkywalkTickPreWidth 425 = 88 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      have hlen : (W.compactSkywalkTickLayout base 425).a = wireBlock base 425 88 := by simpa only [hpw425] using W.compactSkywalkTick_a base 425 (by decide)
      have hlenS : (W.compactSkywalkTickLayout (StairPhysicalLayout.segmentMap 87) 425).a = wireBlock (StairPhysicalLayout.segmentMap 87) 425 88 := by
        simpa only [hpw425] using W.compactSkywalkTick_a _ 425 (by decide)
      rw [hlen]; have hv := hdec.valueA; rw [show startFor 87 = 425 from rfl, hlenS] at hv
      have hcg : signedRegValue (wireBlock base 425 88) raw425.basis =
          signedRegValue (wireBlock (StairPhysicalLayout.segmentMap 87) 425 88) u0.basis :=
        StairField2V3JuncSel2.signedRegValue_map2 base (StairPhysicalLayout.segmentMap 87)
          raw425.basis u0.basis (List.range' 425 88) (fun id hid => hraw_base id (by have := (List.mem_range'_1.mp hid).2; omega))
      exact hcg.trans hv
    valueB := by
      have hpw425 : W.compactSkywalkTickPreWidth 425 = 88 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      have hlen : (W.compactSkywalkTickLayout base 425).b = wireBlock base 770 88 := by simpa only [hpw425] using W.compactSkywalkTick_b base 425 (by decide)
      have hlenS : (W.compactSkywalkTickLayout (StairPhysicalLayout.segmentMap 87) 425).b = wireBlock (StairPhysicalLayout.segmentMap 87) 770 88 := by
        simpa only [hpw425] using W.compactSkywalkTick_b _ 425 (by decide)
      rw [hlen]; have hv := hdec.valueB; rw [show startFor 87 = 425 from rfl, hlenS] at hv
      have hcg : signedRegValue (wireBlock base 770 88) raw425.basis =
          signedRegValue (wireBlock (StairPhysicalLayout.segmentMap 87) 770 88) u0.basis :=
        StairField2V3JuncSel2.signedRegValue_map2 base (StairPhysicalLayout.segmentMap 87)
          raw425.basis u0.basis (List.range' 770 88) (fun id hid => hraw_base id (by have := (List.mem_range'_1.mp hid).2; omega))
      exact hcg.trans hv
    previous := (hraw_base (skywalkPoolPreviousId 425) (by decide)).trans hdec.previous
    letters := fun j h1 h2 => absurd h1 (Nat.not_le.mpr h2)
    futureA := fun j h1 h2 => (hraw_base j (by omega)).trans (hdec.futureA j h1 h2)
    futureB := fun j h1 h2 => (hraw_base j (by omega)).trans (hdec.futureB j h1 h2)
    futureS := fun j h1 h2 => (hraw_base (1028 + j) (by omega)).trans (hdec.futureS j h1 h2)
    carry := by
      have hcg : regValue (wireBlock base 1540 257) raw425.basis =
          regValue (wireBlock (StairPhysicalLayout.segmentMap 87) 1540 257) u0.basis :=
        StairField2V3JuncSel2.regValue_map2 base (StairPhysicalLayout.segmentMap 87)
          raw425.basis u0.basis (List.range' 1540 257) (fun id hid => hraw_base id (by have := (List.mem_range'_1.mp hid).2; omega))
      exact hcg.trans hdec.carry }
  -- 2. Verify `raw425` matches `u0` through `phiSeg87` on `coreDomList`, and lift `core425F_base_spec`!
  have hraw_agree : ∀ q ∈ coreDomList, (pullState (OB5.sig 424) raw425).basis q = u0.basis (phiSeg87 q) := by
    intro q hq
    rw [phiSeg87_eq_seg87 q hq]
    change raw425.basis (OB5.sig 424 q) = _
    have h424_439 : coreDomList.all (fun w' => decide (
        16 ≤ OB5.sig 424 w' ∧ OB5.sig 424 w' < 16 + 2056 ∧
        (OB5.sig 424 w' = OB5.sig 439 w' ∨
          (1630 ≤ w' ∧ w' ≤ 1644 ∧ OB5.sig 424 w' = w' ∧ OB5.sig 439 w' = 3113 - w')))) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    obtain ⟨hlo, hhi, hcase⟩ := of_decide_eq_true (List.all_eq_true.mp h424_439 q hq)
    have hbh : 16 ≤ OB5.sig 424 q ∧ OB5.sig 424 q < 16 + 2056 := ⟨hlo, hhi⟩
    simp only [raw425, hbh, and_self, ↓reduceIte]
    rcases hcase with heq | ⟨h1, h2, e1, e2⟩
    · rw [heq]
    · rw [e1, e2]
      have hs87 : startFor 87 = 425 := rfl
      have hs0 : u0.basis (StairPhysicalLayout.segmentMap 87 (3113 - q - 16)) = false := by
        have hidx : 3113 - (q : Nat) - 16 = 1028 + (2069 - (q : Nat)) :=
          (by omega : ∀ n : Nat, 1630 ≤ n → n ≤ 1644 → 3113 - n - 16 = 1028 + (2069 - n)) q h1 h2
        rw [hidx]; exact hdec.futureS (2069 - (q : Nat))
          (by rw [hs87]; exact (by omega : ∀ n : Nat, 1630 ≤ n → n ≤ 1644 → 425 ≤ 2069 - n) q h1 h2)
          ((by omega : ∀ n : Nat, 1630 ≤ n → n ≤ 1644 → 2069 - n < 512) q h1 h2)
      have hc0 : u0.basis (StairPhysicalLayout.segmentMap 87 (q - 16)) = false := by
        exact (regValue_zero _ _).mp hdec.carry _ (List.mem_map.mpr ⟨(q : Nat) - 16,
          List.mem_range'_1.mpr ((by omega : ∀ n : Nat, 1630 ≤ n → n ≤ 1644 → 1540 ≤ n - 16 ∧ n - 16 < 1540 + 257) q h1 h2), rfl⟩)
      exact hc0.trans hs0.symm
  have hbase := core425F_base_spec x good raw425 mB1 hstage425
  obtain ⟨raw440, hraw440_def⟩ : ∃ st : State, st = run (WideReference.span 425 15) [] raw425 := ⟨_, rfl⟩
  rw [← hraw440_def] at hbase
  -- hunterA: the seg-87 core starts on a `Decoded 87` state, whose previous letter `zeroWire` is clear
  have hzW87 : u0.basis zeroWire = false := by
    have hg : ∀ (s : Bool) (u v : Int), (SkywalkRails.encode false s u v).g = false := by
      intro s u v; simp only [SkywalkRails.encode, Bool.false_eq_true, if_false]
    have hp := hdec.previous
    rw [StairPhysicalLayout.segmentMap_previous 87 (by decide)] at hp
    have h0 : ∀ r : SkywalkRails.State, StairSegment.railAt r (startFor 87 - startFor 87) = r := by
      intro r; rw [Nat.sub_self]; rfl
    rw [h0, StairBridgeDomain.orient_realRails x p _ good.positive good.odd, hg] at hp
    exact hp
  obtain ⟨u1, hu1_def⟩ : ∃ st : State, st = run (renameProgram phiSeg87 core425FD) mB1 u0 := ⟨_, rfl⟩
  have hu1_eq : u1 = run (renameProgram phiSeg87 core425F) mB1 u0 := hu1_def.trans ((coreFD_rename_run mB1 u0 hzW87).trans (
    run_rename_congr_pool phiSeg87 coreDomList.toFinset
      (fun a ha b hb eq => phiSeg87_inj a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) eq)
      core425FC core425F coreCut_scope.1 core_scope.1 coreCut_run_eq.1 mB1 u0))
  have hpoolF := run_rename_pool phiSeg87 coreDomList.toFinset
    (fun a ha b hb eq => phiSeg87_inj a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) eq)
    core425F core_scope.1 mB1 (pullState (OB5.sig 424) raw425) u0 rfl
    (fun q hq => hraw_agree q (List.mem_toFinset.mp hq))
  -- 3. Compare `u1` with stock 15-tick `u1_stk := run (spanW 425 15) [] u0` (on `segmentMap 87`)!
  let spanS := (List.range' 425 15).flatMap (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87))
  obtain ⟨u1_stk, hu1_stk_def⟩ : ∃ st : State, st = run spanS [] u0 := ⟨_, rfl⟩
  have hst440_S := span_stage425 (StairPhysicalLayout.segmentMap 87) hnodS x good u0 [] hdec
  have hst440_B := span_stage425 base base_pool_nodup x good raw425 [] hstage425
  dsimp only at hst440_S hst440_B; rw [spanW_base_eq] at hst440_B
  rw [show ((List.range' 425 15).flatMap (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87))) = spanS from rfl, ← hu1_stk_def] at hst440_S
  rw [← hraw440_def] at hst440_B
  have hu1_vs_stk : u1.phase = u1_stk.phase ∧
      (∀ q ∉ ArchiveSeg87.segFlags, u1.basis q = u1_stk.basis q) := by
    -- Compare `u1_stk` (`segmentMap 87`) and `raw440` (`base`) directly via `StairSegment.Stage`!
    have hconj : ∀ id < 1797, u1_stk.basis (StairPhysicalLayout.segmentMap 87 id) = raw440.basis (base id) := by
      have hpw440 : W.compactSkywalkTickPreWidth 440 = 73 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      obtain ⟨h440_a, h440_b⟩ := stage_440_eq_ab _ _ _ hst440_S.2 hst440_B.2
      intro id hid
      by_cases ha : 440 ≤ id ∧ id < 513
      · simpa only [show 440 + (id - 440) = id by omega] using h440_a (id - 440) (by omega)
      by_cases hfa : 513 ≤ id ∧ id < 770
      · exact (hst440_S.2.futureA id (by rw [hpw440]; omega) hfa.2).trans
          (hst440_B.2.futureA id (by rw [hpw440]; omega) hfa.2).symm
      by_cases hb : 770 ≤ id ∧ id < 843
      · simpa only [show 770 + (id - 770) = id by omega] using h440_b (id - 770) (by omega)
      by_cases hlg : 425 ≤ id ∧ id < 440
      · exact (hst440_S.2.letters id hlg.1 hlg.2).1.trans (hst440_B.2.letters id hlg.1 hlg.2).1.symm
      by_cases hls : 1028 + 425 ≤ id ∧ id < 1028 + 440
      · have h1 := (hst440_S.2.letters (id - 1028) (by omega) (by omega)).2
        have h2 := (hst440_B.2.letters (id - 1028) (by omega) (by omega)).2
        rw [show 1028 + (id - 1028) = id by omega] at h1 h2; exact h1.trans h2.symm
      by_cases hfb : 843 ≤ id ∧ id < 1028
      · exact (hst440_S.2.futureB id (by rw [hpw440]; omega) hfb.2).trans
          (hst440_B.2.futureB id (by rw [hpw440]; omega) hfb.2).symm
      by_cases hfs : 1028 + 440 ≤ id ∧ id < 1028 + 512
      · have h1 := hst440_S.2.futureS (id - 1028) (by omega) (by omega)
        have h2 := hst440_B.2.futureS (id - 1028) (by omega) (by omega)
        rw [show 1028 + (id - 1028) = id by omega] at h1 h2; exact h1.trans h2.symm
      by_cases hcr : 1540 ≤ id ∧ id < 1540 + 257
      · exact ((regValue_zero _ _).mp hst440_S.2.carry _ (List.mem_map.mpr ⟨id, List.mem_range'_1.mpr ⟨hcr.1, by omega⟩, rfl⟩)).trans
          ((regValue_zero _ _).mp hst440_B.2.carry _ (List.mem_map.mpr ⟨id, List.mem_range'_1.mpr ⟨hcr.1, by omega⟩, rfl⟩)).symm
      · -- All other `id < 2056` (`id < 425`, `513..769`, `1028..1452`, `1797..2055`) are untouched by `spanS` & `span 425 15` (except `424` which is kept unchanged as `previous` of tick `425`)!
        by_cases h424 : id = 424
        · subst h424
          -- Tick `425` reads `previous = 424` unchanged (`compactSkywalkTickOutput_spec`), and ticks `426..439` never touch `424`!
          have hkeep424 : ∀ (u_map : Nat → Wire) (hnd : (skywalkPoolWires u_map).Nodup) (st : State),
              StairSegment.Stage u_map 425 r0 425 st.basis →
              (run ((List.range' 425 15).flatMap (W.compactSkywalkTick u_map)) [] st).basis (u_map 424) = st.basis (u_map 424) := by
            intro u_map hnd st hst'
            have hfit425 := StairBridgeDomain.canonical_real_fit x p 425 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide)
            have hr0_def : r0 = SkywalkRails.encode false (StairBridgeDomain.realSign x p 425) (StairBridgeDomain.realNatState x p 425).u (StairBridgeDomain.realNatState x p 425).v :=
              StairBridgeDomain.orient_realRails x p 425 good.positive good.odd
            have hinp425 : SkywalkIntegerInput (W.compactSkywalkTickLayout u_map 425) (SkywalkRails.encode false (StairBridgeDomain.realSign x p 425) (StairBridgeDomain.realNatState x p 425).u (StairBridgeDomain.realNatState x p 425).v).a (SkywalkRails.encode false (StairBridgeDomain.realSign x p 425) (StairBridgeDomain.realNatState x p 425).u (StairBridgeDomain.realNatState x p 425).v).b false st.basis := by
              have li := StairSegment.local_input u_map 425 425 r0 (by decide) st.basis hst'
              simpa only [Nat.sub_self, StairSegment.railAt, Function.iterate_zero_apply, hr0_def] using li
            have hprev425 : st.basis (u_map (skywalkPoolPreviousId 425)) = false := by
              have hp := hst'.previous
              simpa only [Nat.sub_self, StairSegment.railAt, Function.iterate_zero_apply, hr0_def] using hp
            have h1 := (W.compactSkywalkTickOutput_spec u_map 425 (by decide) hnd _ _ false
              hfit425.odd hfit425.halfMin hfit425.halfMax hfit425.otherMin hfit425.otherMax st [] hinp425).2.2.2.2.2.1.trans hprev425.symm
            have hnot14 : u_map 424 ∉ wires ((List.range' 426 14).flatMap (W.compactSkywalkTick u_map)) := by
              intro used
              have hmemL : ∃ k ∈ List.range' 426 14, u_map 424 ∈ (W.compactSkywalkTickLayout u_map k).wires := by
                have aux : ∀ (l : List Nat), (∀ k ∈ l, k < 512) → u_map 424 ∈ wires (l.flatMap (W.compactSkywalkTick u_map)) →
                    ∃ k ∈ l, u_map 424 ∈ (W.compactSkywalkTickLayout u_map k).wires := by
                  intro l; induction l with
                  | nil => intro _ hu; simp [wires] at hu
                  | cons k ks ih =>
                    intro hlt hu; simp only [List.flatMap_cons, wires_append, Finset.mem_union] at hu
                    rcases hu with ha' | hb'
                    · exact ⟨k, List.mem_cons_self, List.mem_toFinset.mp (W.compactSkywalkTick_support u_map k (hlt k List.mem_cons_self) hnd ha')⟩
                    · obtain ⟨k', hk', hq'⟩ := ih (fun j hj => hlt j (List.mem_cons_of_mem _ hj)) hb'; exact ⟨k', List.mem_cons_of_mem _ hk', hq'⟩
                exact aux (List.range' 426 14) (fun k hk => by have := List.mem_range'_1.mp hk; omega) used
              obtain ⟨k, hk, hqk⟩ := hmemL; have hkb := List.mem_range'_1.mp hk
              have hpw : W.compactSkywalkTickPreWidth k = 513 - k := by
                have hall : (List.range' 426 14).all (fun j => decide (W.compactSkywalkTickPreWidth j = 513 - j)) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
                exact of_decide_eq_true (List.all_eq_true.mp hall k hk)
              have hprev : skywalkPoolPreviousId k = k - 1 := by unfold skywalkPoolPreviousId; split_ifs <;> omega
              have hinj_id : ∀ j < 1797, u_map 424 = u_map j → 424 = j := fun j hj eq =>
                (List.Nodup.getElem_inj_iff hnd (i := 424) (j := j)
                  (hi := by simp [skywalkPoolWires, wireBlock_length])
                  (hj := by simp [skywalkPoolWires, wireBlock_length]; omega)).mp (by simpa [skywalkPoolWires, wireBlock] using eq)
              rcases WideReference.layout_choices (W.compactSkywalkTickLayout u_map k) (u_map 424) hqk with h' | h' | h' | h' | h' | h'
              · have := hinj_id (skywalkPoolPreviousId k) (by omega) h'; omega
              · have := hinj_id (k + W.compactSkywalkTickPreWidth k) (by omega) h'; omega
              · have := hinj_id (1028 + k) (by omega) h'; omega
              · rw [W.compactSkywalkTick_a u_map k (by omega)] at h'; obtain ⟨j, hj, eq⟩ := List.mem_map.mp h'; have := List.mem_range'_1.mp hj; have := hinj_id j (by omega) eq.symm; omega
              · rw [W.compactSkywalkTick_b u_map k (by omega)] at h'; obtain ⟨j, hj, eq⟩ := List.mem_map.mp h'; have := List.mem_range'_1.mp hj; have := hinj_id j (by omega) eq.symm; omega
              · obtain ⟨j, hj, eq⟩ := List.mem_map.mp h'; have := List.mem_range'_1.mp hj; have := hinj_id j (by omega) eq.symm; omega
            have hsp : (List.range' 425 15).flatMap (W.compactSkywalkTick u_map) =
                W.compactSkywalkTick u_map 425 ++ (List.range' 426 14).flatMap (W.compactSkywalkTick u_map) := rfl
            rw [hsp, run_append, run_take, List.drop_nil, run_preserves_outside _ [] _ _ hnot14]; exact h1
          rw [show u1_stk = run ((List.range' 425 15).flatMap (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87))) [] u0 from hu1_stk_def,
              show raw440 = run ((List.range' 425 15).flatMap (W.compactSkywalkTick base)) [] raw425 by rw [hraw440_def, spanW_base_eq]]
          rw [hkeep424 _ hnodS u0 hdec, hkeep424 _ base_pool_nodup raw425 hstage425]
          exact (hraw_base 424 (by decide)).symm
        · -- Wait: `id ≠ 424` and outside all touched regions -> untouched by both!
          have hout_w' : ∀ (u_map : Nat → Wire), (skywalkPoolWires u_map).Nodup →
              u_map id ∉ wires ((List.range' 425 15).flatMap (W.compactSkywalkTick u_map)) := by
            intro u_map hnd used
            have hmemL : ∃ k ∈ List.range' 425 15, u_map id ∈ (W.compactSkywalkTickLayout u_map k).wires := by
              have aux : ∀ (l : List Nat), (∀ k ∈ l, k < 512) → u_map id ∈ wires (l.flatMap (W.compactSkywalkTick u_map)) →
                  ∃ k ∈ l, u_map id ∈ (W.compactSkywalkTickLayout u_map k).wires := by
                intro l; induction l with
                | nil => intro _ hu; simp [wires] at hu
                | cons k ks ih =>
                  intro hlt hu; simp only [List.flatMap_cons, wires_append, Finset.mem_union] at hu
                  rcases hu with h1 | h2
                  · exact ⟨k, List.mem_cons_self, List.mem_toFinset.mp (W.compactSkywalkTick_support u_map k (hlt k List.mem_cons_self) hnd h1)⟩
                  · obtain ⟨k', hk', hq'⟩ := ih (fun j hj => hlt j (List.mem_cons_of_mem _ hj)) h2; exact ⟨k', List.mem_cons_of_mem _ hk', hq'⟩
              exact aux (List.range' 425 15) (fun k hk => by have := List.mem_range'_1.mp hk; omega) used
            obtain ⟨k, hk, hqk⟩ := hmemL; have hkb := List.mem_range'_1.mp hk
            have hpw : W.compactSkywalkTickPreWidth k = 513 - k := by
              have hall : (List.range' 425 15).all (fun j => decide (W.compactSkywalkTickPreWidth j = 513 - j)) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
              exact of_decide_eq_true (List.all_eq_true.mp hall k hk)
            have hprev : skywalkPoolPreviousId k = k - 1 := by unfold skywalkPoolPreviousId; split_ifs <;> omega
            have hinj_id : ∀ j < 1797, u_map id = u_map j → id = j := fun j hj eq =>
              (List.Nodup.getElem_inj_iff hnd (i := id) (j := j)
                (hi := by simp [skywalkPoolWires, wireBlock_length]; omega)
                (hj := by simp [skywalkPoolWires, wireBlock_length]; omega)).mp (by simpa [skywalkPoolWires, wireBlock] using eq)
            rcases WideReference.layout_choices (W.compactSkywalkTickLayout u_map k) (u_map id) hqk with h1 | h1 | h1 | h1 | h1 | h1
            · have e := hinj_id (skywalkPoolPreviousId k) (by omega) h1
              exact hlg ⟨by omega, by omega⟩
            · have e := hinj_id (k + W.compactSkywalkTickPreWidth k) (by omega) h1; exact hfa ⟨by omega, by omega⟩
            · have e := hinj_id (1028 + k) (by omega) h1; exact hls ⟨by omega, by omega⟩
            · rw [W.compactSkywalkTick_a u_map k (by omega)] at h1
              obtain ⟨j, hj, eq⟩ := List.mem_map.mp h1; have hjb := List.mem_range'_1.mp hj
              have e := hinj_id j (by omega) eq.symm; by_cases h440' : id < 440; exact hlg ⟨by omega, h440'⟩; exact ha ⟨by omega, by omega⟩
            · rw [W.compactSkywalkTick_b u_map k (by omega)] at h1
              obtain ⟨j, hj, eq⟩ := List.mem_map.mp h1; have hjb := List.mem_range'_1.mp hj
              have e := hinj_id j (by omega) eq.symm; by_cases h843 : id < 843; exact hb ⟨by omega, h843⟩; exact hfb ⟨by omega, by omega⟩
            · obtain ⟨j, hj, eq⟩ := List.mem_map.mp h1; have hjb := List.mem_range'_1.mp hj
              have e := hinj_id j (by omega) eq.symm; exact hcr ⟨by omega, by omega⟩
          rw [show u1_stk = run ((List.range' 425 15).flatMap (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87))) [] u0 from hu1_stk_def,
              show raw440 = run ((List.range' 425 15).flatMap (W.compactSkywalkTick base)) [] raw425 by rw [hraw440_def, spanW_base_eq]]
          rw [run_preserves_outside _ [] u0 _ (hout_w' _ hnodS), run_preserves_outside _ [] raw425 _ (hout_w' _ base_pool_nodup)]
          exact (hraw_base id (by omega)).symm
    refine ⟨?_, ?_⟩
    · have hp1 := hpoolF.1; rw [hbase.1] at hp1
      rw [hu1_eq, hst440_S.1]; exact hp1
    · intro q hnf
      by_cases hmem : ∃ a ∈ coreDomList, phiSeg87 a = q
      · obtain ⟨a, ha, rfl⟩ := hmem
        have hnotdst : a ∉ ParkEndpoint440.dst := by
          intro hd; apply hnf
          have hmap : ∀ d ∈ ParkEndpoint440.dst, phiSeg87 d ∈ ArchiveSeg87.segFlags := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          exact hmap a hd
        rw [hu1_eq, hpoolF.2 a (List.mem_toFinset.mpr ha), hbase.2.1 a hnotdst, phiSeg87_eq_seg87 a ha]
        have hlt : OB5.sig 439 a - 16 < 1797 ∧ 16 ≤ OB5.sig 439 a := by
          have hc : coreDomList.all (fun w' => decide (OB5.sig 439 w' - 16 < 1797 ∧ 16 ≤ OB5.sig 439 w')) = true := by
            (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          exact of_decide_eq_true (List.all_eq_true.mp hc a ha)
        change raw440.basis (OB5.sig 439 a) = _
        rw [← Nat.sub_add_cancel hlt.2]
        exact (hconj (OB5.sig 439 a - 16) hlt.1).symm
      · have hnotC : q ∉ wires (renameProgram phiSeg87 core425FD) := by
          rw [renameProgram_support]; intro h; obtain ⟨a, ha, eq⟩ := Finset.mem_image.mp h
          exact hmem ⟨a, List.mem_toFinset.mp (coreCutD_scope.1 ha), eq⟩
        rw [hu1_def, run_preserves_outside _ mB1 u0 q hnotC]
        -- Outside `coreDomList.map phiSeg87`, the ONLY wires `spanS` can touch are `cSite 74..86`, which are `false` in BOTH `u0` and `u1_stk`!
        by_cases hc : q ∈ (List.range' 74 13).map cSite
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
          have hlt := List.mem_range'_1.mp hi
          have hseg_c : StairPhysicalLayout.segmentMap 87 (1540 + i) = cSite i := by
            have hall : (List.range' 74 13).all (fun k => decide (StairPhysicalLayout.segmentMap 87 (1540 + k) = cSite k)) = true := by
              (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
            exact of_decide_eq_true (List.all_eq_true.mp hall i hi)
          have hz0 : u0.basis (cSite i) = false := by
            rw [← hseg_c]; exact (regValue_zero _ _).mp hdec.carry _ (List.mem_map.mpr ⟨1540 + i, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩)
          have hz1 : u1_stk.basis (cSite i) = false := by
            rw [← hseg_c]; exact (regValue_zero _ _).mp hst440_S.2.carry _ (List.mem_map.mpr ⟨1540 + i, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩)
          exact hz0.trans hz1.symm
        · have hnotS : q ∉ wires spanS := by
            intro used
            have hchk_b : (let d := coreDomList.map phiSeg87; let c := (List.range' 74 13).map cSite;
                (List.range' 425 15).all (fun k => (W.compactSkywalkTickLayout (StairPhysicalLayout.segmentMap 87) k).wires.all
                  (fun w' => d.contains w' || c.contains w'))) = true := by
              (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
            have hchk : ∀ k ∈ List.range' 425 15, ∀ w' ∈ (W.compactSkywalkTickLayout (StairPhysicalLayout.segmentMap 87) k).wires,
                w' ∈ coreDomList.map phiSeg87 ∨ w' ∈ (List.range' 74 13).map cSite := fun k hk w' hw' => by
              have hb := List.all_eq_true.mp (List.all_eq_true.mp hchk_b k hk) w' hw'
              rcases Bool.or_eq_true_iff.mp hb with h1 | h2
              · exact Or.inl (List.contains_iff_mem.mp h1)
              · exact Or.inr (List.contains_iff_mem.mp h2)
            have hmemL : ∃ k ∈ List.range' 425 15, q ∈ wires (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) k) := by
              have aux : ∀ (l : List Nat), q ∈ wires (l.flatMap (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87))) →
                  ∃ k ∈ l, q ∈ wires (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) k) := by
                intro l; induction l with
                | nil => intro hu; simp [wires] at hu
                | cons k ks ih =>
                  intro hu; simp only [List.flatMap_cons, wires_append, Finset.mem_union] at hu
                  rcases hu with h1 | h2
                  · exact ⟨k, List.mem_cons_self, h1⟩
                  · obtain ⟨k', hk', hq'⟩ := ih h2; exact ⟨k', List.mem_cons_of_mem _ hk', hq'⟩
              exact aux (List.range' 425 15) used
            obtain ⟨k, hk, hqk⟩ := hmemL
            have hklt : k < 512 := by have := List.mem_range'_1.mp hk; omega
            rcases hchk k hk q (List.mem_toFinset.mp (W.compactSkywalkTick_support _ k hklt hnodS hqk)) with h1 | h2
            · obtain ⟨a, ha, eq⟩ := List.mem_map.mp h1; exact hmem ⟨a, ha, eq⟩
            · exact hc h2
          rw [hu1_stk_def]; exact (run_preserves_outside spanS [] u0 q hnotS).symm
  -- 4. Run `TickRanges.tick w 440` on `u1` vs `u1_stk`, verify `Frame ArchiveSeg87.rawPorts`, apply `ArchiveSeg87.load_run`!
  let mTick := mB1.drop (measurementCount (renameProgram phiSeg87 core425FD))
  let mLoad := mTick.drop (measurementCount (TickRanges.tick w 440))
  obtain ⟨u2, hu2_def⟩ : ∃ st : State, st = run (TickRanges.tick w 440) mTick u1 := ⟨_, rfl⟩
  obtain ⟨u2_stk, hu2_stk_def⟩ : ∃ st : State, st = run (TickRanges.tick w 440) mTick u1_stk := ⟨_, rfl⟩
  have hfl_disj : ∀ q ∈ ArchiveSeg87.segFlags, q ∉ wires (TickRanges.tick w 440) := by
    have hc : ArchiveSeg87.segFlags.all (fun q => decide (q ∉ (W.compactSkywalkTickLayout w 440).wires)) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro q hq u; exact of_decide_eq_true (List.all_eq_true.mp hc q hq)
      (List.mem_toFinset.mp ((TickRanges.tick_support w 440 (by decide) hnod).trans (W.repairedTick_support w 440 (by decide) hnod) u))
  have hloc440 := Arithmetic.run_local_increment (TickRanges.tick w 440) u1 u1_stk mTick
    (fun q hq => hu1_vs_stk.2 q (fun hf => hfl_disj q hf hq))
  have hu2_vs_stk : u2.phase = u2_stk.phase ∧ (∀ q ∉ ArchiveSeg87.segFlags, u2.basis q = u2_stk.basis q) := by
    refine ⟨by
      have h := hloc440.1; rw [← hu2_def, ← hu2_stk_def] at h
      change (u2.phase ^^ u1.phase) = (u2_stk.phase ^^ u1_stk.phase) at h
      rw [hu1_vs_stk.1] at h
      exact phase_xor_eq h, ?_⟩
    intro q hnf
    by_cases hw : q ∈ wires (TickRanges.tick w 440)
    · rw [hu2_def, hu2_stk_def]; exact hloc440.2 q hw
    · rw [hu2_def, hu2_stk_def, run_preserves_outside _ mTick u1 q hw, run_preserves_outside _ mTick u1_stk q hw]
      exact hu1_vs_stk.2 q hnf
  -- Relate `u2_stk` to `run (W.compactSkywalkTick w 440) [] u1_stk` (via `virtual_stage` + `integer_tick_run_eq`!)
  -- Note `u1_stk` has `StairSegment.Stage (segmentMap 87) 425 r0 440`, AND `w = midSegmentMap 87` agrees with `segmentMap 87` for all `id ≥ 425`!
  have htick440_eq : u2_stk = run (W.compactSkywalkTick w 440) [] u1_stk := by
    have h426 : StairSegment.Stage (StairPhysicalLayout.segmentMap 87) 425 r0 426
        (run (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) 425) [] u0).basis :=
      (StairSegment.compact_step _ 425 425 r0 (by decide) hnodS u0 [] hdec
        (fit_railAt_zero hor (StairBridgeDomain.canonical_real_fit x p 425 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide)))).2
    obtain ⟨v426, hvph, hvag, hvst⟩ := StairFirstTickV3.virtual_stage 87 (by decide) x p hreal true _ h426
    -- Advance `v426` 14 compact ticks `426..439` to `v440` with `W.CompactSkywalkStage w ... 440`:
    have hsp_eq : spanS = W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) 425 ++
        (List.range' 426 14).flatMap (W.compactSkywalkTick w) := by
      have ht : ∀ k ∈ List.range' 426 14, W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) k = W.compactSkywalkTick w k := by
        intro k hk
        have hb := List.mem_range'_1.mp hk
        exact tick_seg_eq_mid k hb.1 (by omega)
      have h1 : spanS = W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) 425 ++
          (List.range' 426 14).flatMap (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87)) := rfl
      rw [h1]; exact congrArg (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) 425 ++ ·) (List.flatMap_congr ht)
    have h440_v : ∃ v440 : State,
        (∀ q ∈ (W.compactSkywalkTickLayout w 440).wires.toFinset, u1_stk.basis q = v440.basis q) ∧
        W.CompactSkywalkStage w (SkywalkRails.encode false false (x : Int) (p : Int)) 440 v440.basis := by
      obtain ⟨raw426, hcs426, hbits426⟩ := hvst
      have hdis426 : ∀ k, 426 ≤ k → k < 441 → ∀ q ∈ (W.compactSkywalkTickLayout w k).wires.toFinset,
          ¬ StairFirstTickV3.virtualSites 87 q ∧ q ∉ wires (Rolling1588.Integer.encodePrefix w true 426) := fun k hk1 hk2 q hq =>
        ⟨StairFirstTickV3.layout_clean w (StairFirstTickV3.midSegmentMap_injective 87 (by decide)) 425 k hk1 (by omega) q (List.mem_toFinset.mp hq),
         fun u => Finset.disjoint_left.mp (Rolling1588.Integer.prefix_disjoint_layout w true hnod 426 k hk1 (by omega)) u hq⟩
      have hloc14 := Arithmetic.run_local_increment ((List.range' 426 14).flatMap (W.compactSkywalkTick w))
        (run (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) 425) [] u0) raw426 [] (fun q hq => by
          have hmem : ∃ k ∈ List.range' 426 14, q ∈ (W.compactSkywalkTickLayout w k).wires.toFinset := by
            have aux : ∀ (l : List Nat), (∀ k ∈ l, k < 512) → q ∈ wires (l.flatMap (W.compactSkywalkTick w)) →
                ∃ k ∈ l, q ∈ (W.compactSkywalkTickLayout w k).wires.toFinset := by
              intro l; induction l with
              | nil => intro _ hu; simp [wires] at hu
              | cons k ks ih =>
                intro hl hu; simp only [List.flatMap_cons, wires_append, Finset.mem_union] at hu
                rcases hu with h1 | h2
                · exact ⟨k, List.mem_cons_self, W.compactSkywalkTick_support w k (hl k List.mem_cons_self) hnod h1⟩
                · obtain ⟨k', hk', hq'⟩ := ih (fun k' hk' => hl k' (List.mem_cons_of_mem _ hk')) h2
                  exact ⟨k', List.mem_cons_of_mem _ hk', hq'⟩
            exact aux (List.range' 426 14) (fun k hk => by have := List.mem_range'_1.mp hk; omega) hq
          obtain ⟨k, hk, hqk⟩ := hmem
          have hb := List.mem_range'_1.mp hk
          have hd := hdis426 k hb.1 (by omega) q hqk
          exact (hvag q hd.1).trans (hbits426 ▸ run_preserves_outside _ [] raw426 q hd.2))
      have hst14 : W.CompactSkywalkStage w (SkywalkRails.encode false false (x : Int) (p : Int)) 440
          (run ((List.range' 426 14).flatMap (W.compactSkywalkTick w)) [] raw426).basis := by
        have aux : ∀ (i n : Nat) (st : State), i + n ≤ 512 →
            W.CompactSkywalkStage w (SkywalkRails.encode false false (x : Int) (p : Int)) i st.basis →
            W.CompactSkywalkStage w (SkywalkRails.encode false false (x : Int) (p : Int)) (i + n)
              (run ((List.range' i n).flatMap (W.compactSkywalkTick w)) [] st).basis := by
          intro i n; induction n generalizing i with
          | zero => intro st _ h; simpa only [List.range'_zero, List.flatMap_nil, show ∀ (t : List Bool) (u : State), run [] t u = u from fun _ _ => by unfold run; rfl] using h
          | succ n ih =>
            intro st hb h
            simp only [List.range'_succ, List.flatMap_cons, run_append, run_take, List.drop_nil]
            have h1 := (W.compactSkywalkStageStep w hnod x p i good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by omega) st [] h).2
            simpa only [Nat.add_assoc, Nat.add_comm 1 n] using ih (i + 1) _ (by omega) h1
        exact aux 426 14 raw426 (by decide) hcs426
      refine ⟨run ((List.range' 426 14).flatMap (W.compactSkywalkTick w)) [] raw426, fun q hq => ?_, hst14⟩
      rw [show u1_stk = run ((List.range' 426 14).flatMap (W.compactSkywalkTick w)) [] (run (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) 425) [] u0) by
        rw [hu1_stk_def, hsp_eq, run_append, run_take, List.drop_nil]]
      by_cases hw : q ∈ wires ((List.range' 426 14).flatMap (W.compactSkywalkTick w))
      · exact hloc14.2 q hw
      · rw [run_preserves_outside _ [] _ q hw, run_preserves_outside _ [] _ q hw]
        have hd := hdis426 440 (by decide) (by decide) q hq
        exact (hvag q hd.1).trans (hbits426 ▸ run_preserves_outside _ [] raw426 q hd.2)
    obtain ⟨v440, hv440_ag, hv440_st⟩ := h440_v
    have hrep := TickRanges.tick_eq w hnod x 440 good.nonzero good.small good.coprime (by decide) v440 mTick hv440_st
    have hcmp := W.repairedTick_eq w hnod x p 440 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide) v440 mTick hv440_st
    rw [hu2_stk_def]; exact Stack5.local_replace (TickRanges.tick w 440) (W.compactSkywalkTick w 440) _
      ((TickRanges.tick_support w 440 (by decide) hnod).trans (W.repairedTick_support w 440 (by decide) hnod))
      ((W.compactSkywalkTick_support w 440 (by decide) hnod).trans (by exact Finset.Subset.refl _))
      u1_stk v440 mTick [] hv440_ag (hrep.trans hcmp)
  have hst441_S : u2_stk.phase = u1_stk.phase ∧ StairSegment.Stage w 425 r0 441 u2_stk.basis := by
    rw [htick440_eq]
    have hst440_w : StairSegment.Stage w 425 r0 440 u1_stk.basis := {
      start_le := by decide
      valueA := by
        have h1 : (W.compactSkywalkTickLayout w 440).a = (W.compactSkywalkTickLayout (StairPhysicalLayout.segmentMap 87) 440).a := by
          rw [W.compactSkywalkTick_a w 440 (by decide), W.compactSkywalkTick_a _ 440 (by decide)]
          apply List.map_congr_left; intro id hid; exact seg87_eq_mid id (by have := List.mem_range'_1.mp hid; omega)
        rw [h1]; exact hst440_S.2.valueA
      valueB := by
        have h1 : (W.compactSkywalkTickLayout w 440).b = (W.compactSkywalkTickLayout (StairPhysicalLayout.segmentMap 87) 440).b := by
          rw [W.compactSkywalkTick_b w 440 (by decide), W.compactSkywalkTick_b _ 440 (by decide)]
          apply List.map_congr_left; intro id hid; exact seg87_eq_mid id (by have := List.mem_range'_1.mp hid; omega)
        rw [h1]; exact hst440_S.2.valueB
      previous := by dsimp only [w]; rw [seg87_eq_mid (skywalkPoolPreviousId 440) (by decide)]; exact hst440_S.2.previous
      letters := fun j h1 h2 => by dsimp only [w]; rw [seg87_eq_mid j (by omega), seg87_eq_mid (1028 + j) (by omega)]; exact hst440_S.2.letters j h1 h2
      futureA := fun j h1 h2 => by
        have hpw : W.compactSkywalkTickPreWidth 440 = 73 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        dsimp only [w]; rw [seg87_eq_mid j (by omega)]; exact hst440_S.2.futureA j h1 h2
      futureB := fun j h1 h2 => by
        have hpw : W.compactSkywalkTickPreWidth 440 = 73 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        dsimp only [w]; rw [seg87_eq_mid j (by omega)]; exact hst440_S.2.futureB j h1 h2
      futureS := fun j h1 h2 => by dsimp only [w]; rw [seg87_eq_mid (1028 + j) (by omega)]; exact hst440_S.2.futureS j h1 h2
      carry := by
        have h1 : wireBlock w 1540 257 = wireBlock (StairPhysicalLayout.segmentMap 87) 1540 257 := by
          apply List.map_congr_left; intro id hid; exact seg87_eq_mid id (by have := List.mem_range'_1.mp hid; omega)
        rw [h1]; exact hst440_S.2.carry }
    have hodd425 := StairFirstTickV3.realRails_odd x p 425 good.positive good.odd
    have hfit440 : StairSegment.Fits 440 (StairSegment.railAt r0 (440 - 425)) := by
      rw [show (440 : Nat) - 425 = 14 + 1 from rfl, StairFirstTickV3.railAt_orientRails _ hodd425 14]
      have hr : StairSegment.railAt (StairBridgeDomain.realRails x p 425) 15 = StairBridgeDomain.realRails x p 440 := by
        unfold StairSegment.railAt StairBridgeDomain.realRails; rw [← Function.iterate_add_apply]
      rw [hr]; exact StairBridgeDomain.real_fit x p 440 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide)
    exact StairSegment.compact_step w 425 440 r0 (by decide) hnod u1_stk [] hst440_w hfit440
  have hs35_u2 : ∀ q ∈ seg87S35, u2_stk.basis q = false := by
    have hc440 : seg87S35.all (fun q => !(W.compactSkywalkTickLayout (StairPhysicalPrimitives.midSegmentMap 87) 440).wires.contains q) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have hcSpan : (List.range' 425 15).all (fun k => (fun ws => seg87S35.all (fun q => !ws.contains q)) (W.compactSkywalkTickLayout (StairPhysicalLayout.segmentMap 87) k).wires) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro q hq
    have hnot440 : q ∉ wires (W.compactSkywalkTick w 440) := fun u => by
      have hm := List.mem_toFinset.mp (W.compactSkywalkTick_support w 440 (by decide) hnod u)
      have s := List.all_eq_true.mp hc440 q hq; rw [List.contains_iff_mem.mpr hm] at s; exact Bool.false_ne_true s
    have hnotSpan : ∀ (l : List Nat), (∀ k ∈ l, k ∈ List.range' 425 15) → q ∉ wires (l.flatMap (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87))) := by
      intro l; induction l with
      | nil => intro _ u; simp [wires] at u
      | cons k ks ih =>
        intro hl u; simp only [List.flatMap_cons, wires_append, Finset.mem_union] at u
        rcases u with h1 | h2
        · have hk := hl k List.mem_cons_self; have hb := List.mem_range'_1.mp hk
          have hm := List.mem_toFinset.mp (W.compactSkywalkTick_support _ k (by omega) hnodS h1)
          have s := List.all_eq_true.mp (List.all_eq_true.mp hcSpan k hk) q hq
          rw [List.contains_iff_mem.mpr hm] at s; exact Bool.false_ne_true s
        · exact ih (fun k' hk' => hl k' (List.mem_cons_of_mem _ hk')) h2
    rw [htick440_eq, run_preserves_outside _ [] u1_stk q hnot440, hu1_stk_def,
        run_preserves_outside spanS [] u0 q (hnotSpan (List.range' 425 15) (fun _ h => h))]
    exact hs35 q hq
  -- 5. Verify `ArchivePortAction.Frame ArchiveSeg87.rawPorts (startCols true true) (row86 x) u2`:
  have hframe_u2 : ArchivePortAction.Frame ArchiveSeg87.rawPorts (ArchivePortAction.startCols true true) (TailB1Bank86.row86 x) u2 := by
    intro idx
    by_cases h20 : idx.val < 20
    · -- Raw trace letters for ticks `430..439`:
      have hnf : ArchiveSeg87.rawPorts idx ∉ ArchiveSeg87.segFlags := by
        have hc : (List.finRange 20).all (fun k => decide (ArchiveSeg87.rawPorts ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩ ∉ ArchiveSeg87.segFlags)) = true := by
          (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        exact of_decide_eq_true (List.all_eq_true.mp hc ⟨idx.val, h20⟩ (List.mem_finRange _))
      rw [hu2_vs_stk.2 _ hnf]
      have henc := hr86_enc ⟨idx.val, by omega⟩
      have hcol : get (ArchivePortAction.startCols true true) idx.val = StairArchiveRaw.rawCol idx.val := by
        have hc : (List.finRange 23).all (fun k => decide (get (ArchivePortAction.startCols true true) k.val = StairArchiveRaw.rawCol k.val)) = true := by
          decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hc ⟨idx.val, by omega⟩ (List.mem_finRange _))
      rw [hcol, henc]
      have hkey : Shadow20.MixedChain425.key86 x p idx.val =
          StairArchiveRaw.letterBit (SkywalkTrace.code (StairSegment.railAt r0 (5 + idx.val / 2))) idx.val := by
        have htr := trace_orientRails 15 (StairBridgeDomain.realRails x p 425) (StairFirstTickV3.realRails_odd x p 425 good.positive good.odd)
        unfold Shadow20.MixedChain425.key86 Shadow20.MixedChain425.value15E StockStrongChain.value StockCanonicalRow.key
        simp only [start15E, e4, StairArchiveRaw.rawBit, if_pos h20]
        rw [← show StairBridgeDomain.realRails x p 425 = WideReference.canonical 425 x p from rfl, ← htr]
        have hdrop : StairArchiveRaw.read ((SkywalkTrace.trace 15 r0).drop 5) (idx.val / 2) =
            StairArchiveRaw.read (SkywalkTrace.trace 15 r0) (5 + idx.val / 2) := by
          simp only [StairArchiveRaw.read, List.getElem?_drop]
        rw [hdrop, WideReference.read_trace 15 (5 + idx.val / 2) (by omega) r0]
      rw [hkey]
      have hport : ArchiveSeg87.rawPorts idx = w (if idx.val % 2 = 0 then 430 + idx.val / 2 else 1028 + (430 + idx.val / 2)) := by
        have hc : (List.finRange 20).all (fun k => decide (ArchiveSeg87.rawPorts ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩ =
            w (if k.val % 2 = 0 then 430 + k.val / 2 else 1028 + (430 + k.val / 2)))) = true := by
          (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        exact of_decide_eq_true (List.all_eq_true.mp hc ⟨idx.val, h20⟩ (List.mem_finRange _))
      rw [hport]
      have hlet := hst441_S.2.letters (430 + idx.val / 2) (by omega) (by omega)
      rw [show 430 + idx.val / 2 - 425 = 5 + idx.val / 2 by omega] at hlet
      unfold StairArchiveRaw.letterBit; split_ifs with hev
      · exact hlet.1
      · exact hlet.2
    · by_cases h23 : idx.val < 23
      · -- The 3 parked flags on `segFlags = [bSite 73, 74, 75]`:
        have hcol : get (ArchivePortAction.startCols true true) idx.val = StairArchiveRaw.rawCol idx.val := by
          have hc : (List.finRange 23).all (fun k => decide (get (ArchivePortAction.startCols true true) k.val = StairArchiveRaw.rawCol k.val)) = true := by
            decide +kernel
          exact of_decide_eq_true (List.all_eq_true.mp hc ⟨idx.val, by omega⟩ (List.mem_finRange _))
        rw [hcol, hr86_enc ⟨idx.val, by omega⟩]
        have htr := trace_orientRails 15 (StairBridgeDomain.realRails x p 425) (StairFirstTickV3.realRails_odd x p 425 good.positive good.odd)
        have hcases : idx.val = 20 ∨ idx.val = 21 ∨ idx.val = 22 := by omega
        rcases hcases with h20' | h21' | h22'
        · have hp : ArchiveSeg87.rawPorts idx = phiSeg87 859 := by
            have heq : idx = ⟨20, by decide⟩ := Fin.ext h20'; subst heq; (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          rw [hp, hu2_def, run_preserves_outside _ mTick u1 _ (hfl_disj _ (by decide)), hu1_eq,
              hpoolF.2 859 (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)), hbase.2.2.1]
          unfold Shadow20.MixedChain425.key86 Shadow20.MixedChain425.value15E StockStrongChain.value StockCanonicalRow.key
          simp [start15E, e4, sb15E, StairArchiveRaw.rawBit, h20']
        · have hp : ArchiveSeg87.rawPorts idx = phiSeg87 860 := by
            have heq : idx = ⟨21, by decide⟩ := Fin.ext h21'; subst heq; (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          rw [hp, hu2_def, run_preserves_outside _ mTick u1 _ (hfl_disj _ (by decide)), hu1_eq,
              hpoolF.2 860 (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)), hbase.2.2.2.1]
          unfold Shadow20.MixedChain425.key86 Shadow20.MixedChain425.value15E StockStrongChain.value StockCanonicalRow.key
          simp only [start15E, e4, sb15E, StairArchiveRaw.rawBit, h21', show ¬(21 < 20) by decide, ↓reduceIte,
            show (21 : Nat) ≠ 20 by decide, show (365 + 15 * 4 : Nat) = 425 by decide,
            show (497 - 425) / 2 + 425 / 440 = 36 by decide,
            show StairBridgeDomain.realNatState x p 425 = unsigned 425 x p from rfl,
            ← show StairBridgeDomain.realRails x p 425 = WideReference.canonical 425 x p from rfl,
            ← htr, hor]
        · have hp : ArchiveSeg87.rawPorts idx = phiSeg87 861 := by
            have heq : idx = ⟨22, by decide⟩ := Fin.ext h22'; subst heq; (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          rw [hp, hu2_def, run_preserves_outside _ mTick u1 _ (hfl_disj _ (by decide)), hu1_eq,
              hpoolF.2 861 (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)), hbase.2.2.2.2.1]
          unfold Shadow20.MixedChain425.key86 Shadow20.MixedChain425.value15E StockStrongChain.value StockCanonicalRow.key
          simp [start15E, e4, sb15E, StairArchiveRaw.rawBit, h22']
      · -- The 134 scratch wires `ArchiveSeg87.segScratch` (`cSite 0..86 ++ bSite 76..87 ++ sLetter(payloadTick 450 0..34)`):
        have hzero_col : get (ArchivePortAction.startCols true true) idx.val = 0 := by
          have hc : (List.range' 23 134).all (fun k => decide (get (ArchivePortAction.startCols true true) k = 0)) = true := by
            decide +kernel
          exact of_decide_eq_true (List.all_eq_true.mp hc idx.val (List.mem_range'_1.mpr ⟨by omega, idx.isLt⟩))
        rw [hzero_col, Nat.zero_testBit]
        have hnf : ArchiveSeg87.rawPorts idx ∉ ArchiveSeg87.segFlags := by
          have hc : (List.finRange 157).all (fun k => decide (k.val < 23 ∨ ArchiveSeg87.rawPorts k ∉ ArchiveSeg87.segFlags)) = true := by
            (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          exact (of_decide_eq_true (List.all_eq_true.mp hc idx (List.mem_finRange idx))).resolve_left h23
        rw [hu2_vs_stk.2 _ hnf]
        -- Every wire of `segScratch` is either in `seg87S35` (zero via `hs35_u2`) or a `carry`/`futureB` zero of `hst441_S.2`!
        have hmap : ArchiveSeg87.rawPorts idx ∈ seg87S35 ∨ ∃ id : Nat, ArchiveSeg87.rawPorts idx = w id ∧
            ((1540 ≤ id ∧ id < 1540 + 87) ∨ (770 + 76 ≤ id ∧ id < 770 + 88)) := by
          have hc : (List.finRange 157).all (fun k =>
              decide (k.val < 23 ∨ ArchiveSeg87.rawPorts k ∈ seg87S35 ∨
                ∃ id ∈ List.range' 1540 87 ++ List.range' 846 12,
                  ArchiveSeg87.rawPorts k = StairPhysicalPrimitives.midSegmentMap 87 id)) = true := by
            (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          rcases (of_decide_eq_true (List.all_eq_true.mp hc idx (List.mem_finRange idx))).resolve_left h23 with hs | ⟨id, hid, eq⟩
          · exact Or.inl hs
          · simp only [List.mem_append, List.mem_range'_1] at hid
            exact Or.inr ⟨id, eq, hid.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))⟩
        rcases hmap with hs | ⟨id, heq, hcase⟩
        · exact hs35_u2 _ hs
        · rw [heq]
          rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (regValue_zero _ _).mp hst441_S.2.carry _ (List.mem_map.mpr ⟨id, List.mem_range'_1.mpr ⟨h1, by omega⟩, rfl⟩)
          · have hpw441 : W.compactSkywalkTickPreWidth 441 = 72 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
            exact hst441_S.2.futureB id (by omega) (by omega)
  have hload := ArchiveSeg87.load_run (TailB1Bank86.row86 x) hr86_lt u2 mLoad hframe_u2
  -- 6. Connect stock `P_stk` to `packFirst w true 435 ++ packFirst w true 440` applied to `u2_stk`!
  -- `P_stk` runs the exact same ticks `425..440` (with `packFirst w true 435` commuted past ticks `436..440`)!
  let f86 := History5.historyMap w 430
  let f87 := History5.historyMap w 435
  have hf86_inj : Function.Injective f86 := History5.historyMap_injective w hnod 430 (by decide)
  have hf87_inj : Function.Injective f87 := History5.historyMap_injective w hnod 435 (by decide)
  have hstk_eq : outStk = run (Rolling1588.codeEncodeAt true f87) [] (run (Rolling1588.codeEncodeAt true f86) [] u2_stk) := by
    -- Split `P_stk` at ticks `425..440`, replace each `TickRanges.tick` with `W.compactSkywalkTick` via `virtual_stage`
    -- (using `movedForward_run_eq_regular` on ticks `426..440` minus `packFirst 430`, and commuting `packFirst 435` past ticks `436..440`!):
    have h425_eq : ∀ mt, run (checkpointPrimitives.tickForward 425) mt u0 =
        run (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) 425) [] u0 := fun mt => by
      rw [congrFun (show checkpointPrimitives.tickForward = StairPhysicalPrimitives.tickForward from rfl) 425,
          show (425 : Nat) = startFor 87 from rfl, StairFirstTickV3.tickForward_eq 87 (by decide)]
      exact StairSegment.tick_run_eq _ 425 425 (StairBridgeDomain.realSign x p 425) (StairBridgeDomain.realNatState x p 425) (by decide) (by decide) hnodS
        (SkywalkNat.iter_valid 425 _ good.positive good.odd).1 (SkywalkNat.iter_valid 425 _ good.positive good.odd).2.1
        u0 mt (hor ▸ hdec) (by rw [Nat.sub_self]; exact StairBridgeDomain.canonical_real_fit x p 425 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide))
    -- Note `movedForward w 426 4` has NO packs (`426..429` not due), `movedForward w 431 9` has ONLY `packFirst 435` (at `435`),
    -- and `packFirst 435 = codeEncodeAt true f86` commutes past ticks `436..440` (disjoint wires)!
    have hdisj86_ticks : ∀ k ∈ List.range' 436 5, Disjoint (wires (Rolling1588.codeEncodeAt true f86)) (wires (W.compactSkywalkTick w k)) := by
      intro k hk; apply Finset.disjoint_left.mpr; intro q hq1 hq2
      have hchk : ∀ j ∈ List.range' 436 5, ∀ i : Fin 10, f86 i ∉ (W.compactSkywalkTickLayout w j).wires := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      rw [Rolling1588.codeEncodeAt, renameProgram_support] at hq1
      obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hq1
      have hlt : idx < 10 := Finset.mem_range.mp ((le_of_eq (Rolling1588.code_support true).1) hidx)
      have hmem := List.mem_toFinset.mp (W.compactSkywalkTick_support w k (by have := List.mem_range'_1.mp hk; omega) hnod hq2)
      simp only [MeasuredCodec5.label, dif_pos hlt] at hmem
      exact hchk k hk ⟨idx, hlt⟩ hmem
    -- Replace each `TickRanges.tick w k` (`426 ≤ k ≤ 440`) by `W.compactSkywalkTick w k` using `StairSegment.Stage` + `virtual_stage`:
    have h426_st : StairSegment.Stage (StairPhysicalLayout.segmentMap 87) 425 r0 426
        (run (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) 425) [] u0).basis :=
      (StairSegment.compact_step _ 425 425 r0 (by decide) hnodS u0 [] hdec
        (fit_railAt_zero hor (StairBridgeDomain.canonical_real_fit x p 425 good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by decide)))).2
    obtain ⟨v426, _, hvag, hvst⟩ := StairFirstTickV3.virtual_stage 87 (by decide) x p hreal true _ h426_st
    have htick_repl : ∀ (k : Nat) (hk1 : 426 ≤ k) (hk2 : k ≤ 440) (st : State) (mt : List Bool),
        (∀ q ∈ (W.compactSkywalkTickLayout w k).wires.toFinset,
          st.basis q = (run ((List.range' 426 (k - 426)).flatMap (W.compactSkywalkTick w)) []
            (run (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) 425) [] u0)).basis q) →
        run (TickRanges.tick w k) mt st = run (W.compactSkywalkTick w k) [] st := by
      intro k hk1 hk2 st mt hag_st
      obtain ⟨raw426, hcs426, hbits426⟩ := hvst
      have hdis426 : ∀ j, 426 ≤ j → j ≤ 440 → ∀ q ∈ (W.compactSkywalkTickLayout w j).wires.toFinset,
          ¬ StairFirstTickV3.virtualSites 87 q ∧ q ∉ wires (Rolling1588.Integer.encodePrefix w true 426) := fun j hj1 hj2 q hq =>
        ⟨StairFirstTickV3.layout_clean w (StairFirstTickV3.midSegmentMap_injective 87 (by decide)) 425 j hj1 (by omega) q (List.mem_toFinset.mp hq),
         fun u => Finset.disjoint_left.mp (Rolling1588.Integer.prefix_disjoint_layout w true hnod 426 j hj1 (by omega)) u hq⟩
      have hst_k : W.CompactSkywalkStage w (SkywalkRails.encode false false (x : Int) (p : Int)) k
          (run ((List.range' 426 (k - 426)).flatMap (W.compactSkywalkTick w)) [] raw426).basis := by
        have aux : ∀ (n : Nat), 426 + n ≤ 441 →
            W.CompactSkywalkStage w (SkywalkRails.encode false false (x : Int) (p : Int)) (426 + n)
              (run ((List.range' 426 n).flatMap (W.compactSkywalkTick w)) [] raw426).basis := by
          intro n; induction n with
          | zero => intro _; simpa only [List.range'_zero, List.flatMap_nil, show ∀ (t : List Bool) (u : State), run [] t u = u from fun _ _ => by unfold run; rfl] using hcs426
          | succ n ih =>
            intro hb
            have hsp : (List.range' 426 (n + 1)).flatMap (W.compactSkywalkTick w) =
                (List.range' 426 n).flatMap (W.compactSkywalkTick w) ++ W.compactSkywalkTick w (426 + n) := by
              rw [List.range'_concat, Nat.one_mul, List.flatMap_append, List.flatMap_singleton]
            rw [hsp, run_append, run_take, List.drop_nil]
            exact (W.compactSkywalkStageStep w hnod x p (426 + n) good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by omega) _ [] (ih (by omega))).2
        simpa only [Nat.add_sub_cancel' hk1] using aux (k - 426) (by omega)
      have hloc_k := Arithmetic.run_local_increment ((List.range' 426 (k - 426)).flatMap (W.compactSkywalkTick w))
        (run (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) 425) [] u0) raw426 [] (fun q hq => by
          have hmem : ∃ j ∈ List.range' 426 (k - 426), q ∈ (W.compactSkywalkTickLayout w j).wires.toFinset := by
            have aux : ∀ (l : List Nat), (∀ j ∈ l, j < 512) → q ∈ wires (l.flatMap (W.compactSkywalkTick w)) →
                ∃ j ∈ l, q ∈ (W.compactSkywalkTickLayout w j).wires.toFinset := by
              intro l; induction l with
              | nil => intro _ hu; simp [wires] at hu
              | cons j js ih =>
                intro hl hu; simp only [List.flatMap_cons, wires_append, Finset.mem_union] at hu
                rcases hu with h1 | h2
                · exact ⟨j, List.mem_cons_self, W.compactSkywalkTick_support w j (hl j List.mem_cons_self) hnod h1⟩
                · obtain ⟨j', hj', hq'⟩ := ih (fun j' hj' => hl j' (List.mem_cons_of_mem _ hj')) h2
                  exact ⟨j', List.mem_cons_of_mem _ hj', hq'⟩
            exact aux (List.range' 426 (k - 426)) (fun j hj => by have := List.mem_range'_1.mp hj; omega) hq
          obtain ⟨j, hj, hqj⟩ := hmem
          have hb := List.mem_range'_1.mp hj
          have hd := hdis426 j hb.1 (by omega) q hqj
          exact (hvag q hd.1).trans (hbits426 ▸ run_preserves_outside _ [] raw426 q hd.2))
      have hag_raw : ∀ q ∈ (W.compactSkywalkTickLayout w k).wires.toFinset,
          st.basis q = (run ((List.range' 426 (k - 426)).flatMap (W.compactSkywalkTick w)) [] raw426).basis q := by
        intro q hq
        rw [hag_st q hq]
        by_cases hw : q ∈ wires ((List.range' 426 (k - 426)).flatMap (W.compactSkywalkTick w))
        · exact hloc_k.2 q hw
        · rw [run_preserves_outside _ [] _ q hw, run_preserves_outside _ [] _ q hw]
          have hd := hdis426 k hk1 hk2 q hq
          exact (hvag q hd.1).trans (hbits426 ▸ run_preserves_outside _ [] raw426 q hd.2)
      have hrep := TickRanges.tick_eq w hnod x k good.nonzero good.small good.coprime (by omega) _ mt hst_k
      have hcmp := W.repairedTick_eq w hnod x p k good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by omega) _ mt hst_k
      exact Stack5.local_replace (TickRanges.tick w k) (W.compactSkywalkTick w k) _
        ((TickRanges.tick_support w k (by omega) hnod).trans (W.repairedTick_support w k (by omega) hnod))
        (W.compactSkywalkTick_support w k (by omega) hnod) st _ mt [] hag_raw (hrep.trans hcmp)
    -- Step through the 15 ticks `426..440` + `packFirst 435` + `packFirst 440`:
    have hpf : ∀ t, History5.packDue t = false → Rolling1588.Integer.packFirst w true t = [] := fun t ht => by
      simp [Rolling1588.Integer.packFirst, Rolling1588.Integer.packAfter, ht, show t ≠ 5 by intro h; subst h; simp [History5.packDue] at ht]
    have hpf435 : Rolling1588.Integer.packFirst w true 435 = Rolling1588.codeEncodeAt true f86 := by
      simp only [Rolling1588.Integer.packFirst, Rolling1588.Integer.packAfter, Rolling1588.Integer.encode, Rolling1588.encodeAt, show (435 : Nat) ≠ 5 by decide, show History5.packDue 435 = true by decide, ↓reduceIte, f86]; rfl
    have hpf440 : Rolling1588.Integer.packFirst w true 440 = Rolling1588.codeEncodeAt true f87 := by
      simp only [Rolling1588.Integer.packFirst, Rolling1588.Integer.packAfter, Rolling1588.Integer.encode, Rolling1588.encodeAt, show (440 : Nat) ≠ 5 by decide, show History5.packDue 440 = true by decide, ↓reduceIte, f87]; rfl
    have hm_flat : P_stk = checkpointPrimitives.tickForward 425 ++
        (TickRanges.tick w 426 ++ TickRanges.tick w 427 ++ TickRanges.tick w 428 ++ TickRanges.tick w 429 ++
         TickRanges.tick w 430 ++ TickRanges.tick w 431 ++ TickRanges.tick w 432 ++ TickRanges.tick w 433 ++
         TickRanges.tick w 434 ++ TickRanges.tick w 435) ++
        Rolling1588.codeEncodeAt true f86 ++
        (TickRanges.tick w 436 ++ TickRanges.tick w 437 ++ TickRanges.tick w 438 ++ TickRanges.tick w 439 ++
         TickRanges.tick w 440) ++
        Rolling1588.codeEncodeAt true f87 := by
      simp only [P_stk, StairReplay.movedForward, hpf 426 (by decide), hpf 427 (by decide), hpf 428 (by decide),
        hpf 429 (by decide), hpf 431 (by decide), hpf 432 (by decide), hpf 433 (by decide), hpf 434 (by decide),
        hpf 436 (by decide), hpf 437 (by decide), hpf 438 (by decide), hpf 439 (by decide),
        hpf435, hpf440, List.append_nil, List.append_assoc]
    have hcomm86 : ∀ (sA : State) (m86 mT : List Bool),
        run (W.compactSkywalkTick w 436 ++ W.compactSkywalkTick w 437 ++ W.compactSkywalkTick w 438 ++
             W.compactSkywalkTick w 439 ++ W.compactSkywalkTick w 440) mT
          (run (Rolling1588.codeEncodeAt true f86) m86 sA) =
        run (Rolling1588.codeEncodeAt true f86) m86
          (run (W.compactSkywalkTick w 436 ++ W.compactSkywalkTick w 437 ++ W.compactSkywalkTick w 438 ++
                W.compactSkywalkTick w 439 ++ W.compactSkywalkTick w 440) mT sA) := by
      intro sA m86 mT
      have hd : Disjoint (wires (Rolling1588.codeEncodeAt true f86))
          (wires (W.compactSkywalkTick w 436 ++ W.compactSkywalkTick w 437 ++ W.compactSkywalkTick w 438 ++
                  W.compactSkywalkTick w 439 ++ W.compactSkywalkTick w 440)) := by
        simp only [wires_append, Finset.disjoint_union_right]
        exact ⟨⟨⟨⟨hdisj86_ticks 436 (by decide), hdisj86_ticks 437 (by decide)⟩, hdisj86_ticks 438 (by decide)⟩,
          hdisj86_ticks 439 (by decide)⟩, hdisj86_ticks 440 (by decide)⟩
      exact run_commute_disj _ _ hd m86 mT sA
    -- Tape independence of `codeEncodeAt true f` (zero phase flip, basis independent of measurement records!):
    have hce_tape : ∀ (f : Fin 10 → Wire) (hf : Function.Injective f) (st : State) (mt : List Bool),
        (∀ q : Fin 10, st.basis (f q) = (StairArchiveRaw.rawCol ((if f = f86 then 0 else 10) + q.val)).testBit (TailB1Bank86.row86 x)) →
        run (Rolling1588.codeEncodeAt true f) mt st = run (Rolling1588.codeEncodeAt true f) [] st := by
      intro f hf st mt hraw
      -- Both tapes agree on basis (`run_basis_records`) and both preserve phase (`StockArchiveByte.run_byte`!).
      have hph1 : (run (Rolling1588.codeEncodeAt true f) mt st).phase = st.phase := by
        by_cases h86 : f = f86
        · subst h86; exact (StockArchiveByte.run_byte true false _ hr86_lt f86 hf86_inj st mt (fun q => by simpa using hraw q)).1
        · exact (StockArchiveByte.run_byte true true _ hr86_lt f hf st mt (fun q => by simpa [h86] using hraw q)).1
      have hph2 : (run (Rolling1588.codeEncodeAt true f) [] st).phase = st.phase := by
        by_cases h86 : f = f86
        · subst h86; exact (StockArchiveByte.run_byte true false _ hr86_lt f86 hf86_inj st [] (fun q => by simpa using hraw q)).1
        · exact (StockArchiveByte.run_byte true true _ hr86_lt f hf st [] (fun q => by simpa [h86] using hraw q)).1
      exact State.extensionality _ _ (hph1.trans hph2.symm) (StairDivLoanTop.run_basis_records _ mt [] st st rfl)
    -- Apply `htick_repl` sequentially across ticks `426..440` and commute `f86` past `436..440`:
    have hsp_435 : (List.range' 426 10).flatMap (W.compactSkywalkTick w) =
        W.compactSkywalkTick w 426 ++ W.compactSkywalkTick w 427 ++ W.compactSkywalkTick w 428 ++
        W.compactSkywalkTick w 429 ++ W.compactSkywalkTick w 430 ++ W.compactSkywalkTick w 431 ++
        W.compactSkywalkTick w 432 ++ W.compactSkywalkTick w 433 ++ W.compactSkywalkTick w 434 ++
        W.compactSkywalkTick w 435 := by simp only [List.range'_succ, List.range'_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    have hsp_440 : (List.range' 426 15).flatMap (W.compactSkywalkTick w) =
        (List.range' 426 10).flatMap (W.compactSkywalkTick w) ++
        (W.compactSkywalkTick w 436 ++ W.compactSkywalkTick w 437 ++ W.compactSkywalkTick w 438 ++
         W.compactSkywalkTick w 439 ++ W.compactSkywalkTick w 440) := by simp only [List.range'_succ, List.range'_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    have hu2_stk_eq : u2_stk = run ((List.range' 426 15).flatMap (W.compactSkywalkTick w)) []
        (run (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) 425) [] u0) := by
      have hsp14 : spanS = W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) 425 ++
          (List.range' 426 14).flatMap (W.compactSkywalkTick w) := by
        have ht : ∀ k ∈ List.range' 426 14, W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) k = W.compactSkywalkTick w k := by
          intro k hk; have hb := List.mem_range'_1.mp hk; exact tick_seg_eq_mid k hb.1 (by omega)
        have h1 : spanS = W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) 425 ++
            (List.range' 426 14).flatMap (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87)) := rfl
        rw [h1]; exact congrArg (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) 425 ++ ·) (List.flatMap_congr ht)
      have hsp15 : (List.range' 426 15).flatMap (W.compactSkywalkTick w) =
          (List.range' 426 14).flatMap (W.compactSkywalkTick w) ++ W.compactSkywalkTick w 440 := by
        rw [show (15 : Nat) = 14 + 1 from rfl, List.range'_concat, Nat.one_mul, List.flatMap_append, List.flatMap_singleton]
      rw [htick440_eq, hsp15, run_append, run_take, List.drop_nil]
      exact congrArg (run (W.compactSkywalkTick w 440) []) (by rw [hu1_stk_def, hsp14, run_append, run_take, List.drop_nil])
    have hdisj86_after : ∀ k ∈ List.range' 436 5, ∀ q ∈ (W.compactSkywalkTickLayout w k).wires.toFinset,
        q ∉ wires (Rolling1588.codeEncodeAt true f86) := by
      intro k hk q hq u
      have hchk : ∀ j ∈ List.range' 436 5, ∀ i : Fin 10, f86 i ∉ (W.compactSkywalkTickLayout w j).wires := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      rw [Rolling1588.codeEncodeAt, renameProgram_support] at u
      obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp u
      have hlt : idx < 10 := Finset.mem_range.mp ((le_of_eq (Rolling1588.code_support true).1) hidx)
      simp only [MeasuredCodec5.label, dif_pos hlt] at hq
      exact hchk k hk ⟨idx, hlt⟩ (List.mem_toFinset.mp hq)
    have hraw_f86 : ∀ (st : State), (∀ q : Fin 10, st.basis (f86 q) = u2_stk.basis (f86 q)) →
        ∀ q : Fin 10, st.basis (f86 q) = (StairArchiveRaw.rawCol q.val).testBit (TailB1Bank86.row86 x) := by
      intro st hst' q; rw [hst' q]
      have hp : f86 q = ArchiveSeg87.rawPorts ⟨q.val, by omega⟩ := by
        have hc : (List.finRange 10).all (fun k => decide (History5.historyMap (StairPhysicalPrimitives.midSegmentMap 87) 430 k = ArchiveSeg87.rawPorts ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩)) = true := by
          (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        exact of_decide_eq_true (List.all_eq_true.mp hc q (List.mem_finRange q))
      have hnf : ArchiveSeg87.rawPorts ⟨q.val, by omega⟩ ∉ ArchiveSeg87.segFlags := by
        have hc : (List.finRange 10).all (fun k => decide (ArchiveSeg87.rawPorts ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩ ∉ ArchiveSeg87.segFlags)) = true := by
          (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        exact of_decide_eq_true (List.all_eq_true.mp hc q (List.mem_finRange q))
      rw [hp, ← hu2_vs_stk.2 _ hnf, hframe_u2 ⟨q.val, by omega⟩]
      have hcol : get (ArchivePortAction.startCols true true) q.val = StairArchiveRaw.rawCol q.val := by
        have hc : (List.finRange 10).all (fun k => decide (get (ArchivePortAction.startCols true true) k.val = StairArchiveRaw.rawCol k.val)) = true := by
          decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hc q (List.mem_finRange q))
      exact congrArg (fun v : Nat => v.testBit (TailB1Bank86.row86 x)) hcol
    have hraw_f87 : ∀ (st : State), (∀ q : Fin 10, st.basis (f87 q) = u2_stk.basis (f87 q)) →
        ∀ q : Fin 10, st.basis (f87 q) = (StairArchiveRaw.rawCol (10 + q.val)).testBit (TailB1Bank86.row86 x) := by
      intro st hst' q; rw [hst' q]
      have hp : f87 q = ArchiveSeg87.rawPorts ⟨10 + q.val, by omega⟩ := by
        have hc : (List.finRange 10).all (fun k => decide (History5.historyMap (StairPhysicalPrimitives.midSegmentMap 87) 435 k = ArchiveSeg87.rawPorts ⟨10 + k.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt 10) (by decide)⟩)) = true := by
          (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        exact of_decide_eq_true (List.all_eq_true.mp hc q (List.mem_finRange q))
      have hnf : ArchiveSeg87.rawPorts ⟨10 + q.val, by omega⟩ ∉ ArchiveSeg87.segFlags := by
        have hc : (List.finRange 10).all (fun k => decide (ArchiveSeg87.rawPorts ⟨10 + k.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt 10) (by decide)⟩ ∉ ArchiveSeg87.segFlags)) = true := by
          (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        exact of_decide_eq_true (List.all_eq_true.mp hc q (List.mem_finRange q))
      rw [hp, ← hu2_vs_stk.2 _ hnf, hframe_u2 ⟨10 + q.val, by omega⟩]
      have hcol : get (ArchivePortAction.startCols true true) (10 + q.val) = StairArchiveRaw.rawCol (10 + q.val) := by
        have hc : (List.finRange 10).all (fun k => decide (get (ArchivePortAction.startCols true true) (10 + k.val) = StairArchiveRaw.rawCol (10 + k.val))) = true := by
          decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hc q (List.mem_finRange q))
      exact congrArg (fun v : Nat => v.testBit (TailB1Bank86.row86 x)) hcol
    have hrun_t10 : ∀ (sA : State) (mt : List Bool),
        sA = run (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) 425) [] u0 →
        run (TickRanges.tick w 426 ++ TickRanges.tick w 427 ++ TickRanges.tick w 428 ++ TickRanges.tick w 429 ++
             TickRanges.tick w 430 ++ TickRanges.tick w 431 ++ TickRanges.tick w 432 ++ TickRanges.tick w 433 ++
             TickRanges.tick w 434 ++ TickRanges.tick w 435) mt sA =
        run ((List.range' 426 10).flatMap (W.compactSkywalkTick w)) [] sA := by
      intro sA mt hsA; subst hsA; rw [hsp_435]
      -- Step through each of the 10 ticks `426..435`:
      have hstep (k : Nat) (hk1 : 426 ≤ k) (hk2 : k ≤ 435) (m' : List Bool) :
          run (TickRanges.tick w k) m' (run ((List.range' 426 (k - 426)).flatMap (W.compactSkywalkTick w)) []
            (run (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) 425) [] u0)) =
          run ((List.range' 426 (k + 1 - 426)).flatMap (W.compactSkywalkTick w)) []
            (run (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) 425) [] u0) := by
        rw [show k + 1 - 426 = (k - 426) + 1 by omega, List.range'_concat, Nat.one_mul, List.flatMap_append,
            List.flatMap_singleton, run_append, run_take, List.drop_nil, show 426 + (k - 426) = k by omega]
        exact htick_repl k hk1 (by omega) _ m' (fun _ _ => rfl)
      simp only [run_append, run_take]
      have e426 := hstep 426 (by decide) (by decide); simp only [Nat.sub_self, List.range'_zero, List.flatMap_nil, show ∀ (t : List Bool) (u : State), run [] t u = u from fun _ _ => by unfold run; rfl] at e426
      rw [e426]; rw [hstep 427 (by decide) (by decide), hstep 428 (by decide) (by decide),
          hstep 429 (by decide) (by decide), hstep 430 (by decide) (by decide),
          hstep 431 (by decide) (by decide), hstep 432 (by decide) (by decide),
          hstep 433 (by decide) (by decide), hstep 434 (by decide) (by decide),
          hstep 435 (by decide) (by decide)]
      rw [hsp_435]; simp only [run_append, run_take, List.drop_nil]
    have hrun_t5 : ∀ (m86 mT : List Bool),
        let s436 := run ((List.range' 426 10).flatMap (W.compactSkywalkTick w)) []
          (run (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) 425) [] u0)
        run (TickRanges.tick w 436 ++ TickRanges.tick w 437 ++ TickRanges.tick w 438 ++
             TickRanges.tick w 439 ++ TickRanges.tick w 440) mT (run (Rolling1588.codeEncodeAt true f86) m86 s436) =
        run (Rolling1588.codeEncodeAt true f86) m86 u2_stk := by
      intro m86 mT s436
      have hstep (k : Nat) (hk1 : 436 ≤ k) (hk2 : k ≤ 440) (m' : List Bool) :
          run (TickRanges.tick w k) m' (run (Rolling1588.codeEncodeAt true f86) m86
            (run ((List.range' 426 (k - 426)).flatMap (W.compactSkywalkTick w)) []
              (run (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) 425) [] u0))) =
          run (Rolling1588.codeEncodeAt true f86) m86
            (run ((List.range' 426 (k + 1 - 426)).flatMap (W.compactSkywalkTick w)) []
              (run (W.compactSkywalkTick (StairPhysicalLayout.segmentMap 87) 425) [] u0)) := by
        rw [htick_repl k (by omega) hk2 _ m' (fun q hq => run_preserves_outside _ m86 _ q (hdisj86_after k (List.mem_range'_1.mpr ⟨hk1, by omega⟩) q hq))]
        rw [run_commute_disj _ _ (hdisj86_ticks k (List.mem_range'_1.mpr ⟨hk1, by omega⟩)) m86 []]
        rw [show k + 1 - 426 = (k - 426) + 1 by omega, List.range'_concat, Nat.one_mul, List.flatMap_append,
            List.flatMap_singleton, run_append, run_take, List.drop_nil, show 426 + (k - 426) = k by omega]
      simp only [run_append, run_take]
      rw [hstep 436 (by decide) (by decide), hstep 437 (by decide) (by decide),
          hstep 438 (by decide) (by decide), hstep 439 (by decide) (by decide),
          hstep 440 (by decide) (by decide), ← hu2_stk_eq]
    have hdisj86_87 : Disjoint (wires (Rolling1588.codeEncodeAt true f86)) (wires (Rolling1588.codeEncodeAt true f87)) := by
      apply Finset.disjoint_left.mpr; intro q h1 h2
      rw [Rolling1588.codeEncodeAt, renameProgram_support] at h1 h2
      obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨i2, hi2, eq⟩ := Finset.mem_image.mp h2
      have hlt1 : i1 < 10 := Finset.mem_range.mp ((le_of_eq (Rolling1588.code_support true).1) hi1)
      have hlt2 : i2 < 10 := Finset.mem_range.mp ((le_of_eq (Rolling1588.code_support true).1) hi2)
      simp only [MeasuredCodec5.label, dif_pos hlt1, dif_pos hlt2] at eq
      have hno : ∀ a b : Fin 10, f87 b ≠ f86 a := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact hno ⟨i1, hlt1⟩ ⟨i2, hlt2⟩ eq
    let t10 := TickRanges.tick w 426 ++ TickRanges.tick w 427 ++ TickRanges.tick w 428 ++ TickRanges.tick w 429 ++
      TickRanges.tick w 430 ++ TickRanges.tick w 431 ++ TickRanges.tick w 432 ++ TickRanges.tick w 433 ++
      TickRanges.tick w 434 ++ TickRanges.tick w 435
    let t5 := TickRanges.tick w 436 ++ TickRanges.tick w 437 ++ TickRanges.tick w 438 ++ TickRanges.tick w 439 ++
      TickRanges.tick w 440
    have hm_grp : P_stk = checkpointPrimitives.tickForward 425 ++ (t10 ++ (Rolling1588.codeEncodeAt true f86 ++ (t5 ++ Rolling1588.codeEncodeAt true f87))) := by
      rw [hm_flat]; simp only [t10, t5, List.append_assoc]
    change run P_stk mStk u0 = _
    rw [hm_grp, run_append (checkpointPrimitives.tickForward 425), run_append t10, run_append (Rolling1588.codeEncodeAt true f86), run_append t5, h425_eq, hrun_t10 _ _ rfl, hrun_t5]
    have hf86_ne : f87 ≠ f86 := by intro h; have := congrFun h 0; revert this; (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    rw [hce_tape f86 hf86_inj u2_stk _ (by simpa using hraw_f86 u2_stk (fun _ => rfl)),
        hce_tape f87 hf87_inj _ _ (by
          simp only [hf86_ne, ↓reduceIte]
          exact hraw_f87 _ (fun q => run_preserves_outside _ [] u2_stk (f87 q) (fun u =>
            Finset.disjoint_left.mp hdisj86_87 u (by
              have hm : (q : Nat) ∈ wires (Rolling1588.codeEncode true) ∨ f87 q ∉ wires (Rolling1588.codeEncodeAt true f86) := by
                right; intro u2; rw [Rolling1588.codeEncodeAt, renameProgram_support] at u2
                obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp u2
                have hlt : i < 10 := Finset.mem_range.mp ((le_of_eq (Rolling1588.code_support true).1) hi)
                simp only [MeasuredCodec5.label, dif_pos hlt] at eq
                have hno : ∀ a b : Fin 10, f86 a ≠ f87 b := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
                exact hno ⟨i, hlt⟩ q eq
              rcases hm with hm | hno
              · rw [Rolling1588.codeEncodeAt, renameProgram_support]
                exact Finset.mem_image.mpr ⟨q.val, hm, by simp [MeasuredCodec5.label, q.isLt]⟩
              · exact absurd u hno))))]
  -- 7. Compare `outB1 = run ArchiveSeg87.loadP mLoad u2` vs `outStk = run (codeEncodeAt f87) [] (run (codeEncodeAt f86) [] u2_stk)`!
  have hbyte86 := StockArchiveByte.run_byte true false (TailB1Bank86.row86 x) hr86_lt f86 hf86_inj u2_stk [] (fun q => by
    have hp : f86 q = ArchiveSeg87.rawPorts ⟨q.val, by omega⟩ := by
      have hc : (List.finRange 10).all (fun k => decide (History5.historyMap (StairPhysicalPrimitives.midSegmentMap 87) 430 k = ArchiveSeg87.rawPorts ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩)) = true := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact of_decide_eq_true (List.all_eq_true.mp hc q (List.mem_finRange q))
    have hnf : ArchiveSeg87.rawPorts ⟨q.val, by omega⟩ ∉ ArchiveSeg87.segFlags := by
      have hc : (List.finRange 10).all (fun k => decide (ArchiveSeg87.rawPorts ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩ ∉ ArchiveSeg87.segFlags)) = true := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact of_decide_eq_true (List.all_eq_true.mp hc q (List.mem_finRange q))
    rw [hp, ← hu2_vs_stk.2 _ hnf, hframe_u2 ⟨q.val, by omega⟩]
    have hc : (List.finRange 10).all (fun k => decide (get (ArchivePortAction.startCols true true) k.val = StairArchiveRaw.rawCol k.val)) = true := by
      decide +kernel
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact congrArg (fun v : Nat => v.testBit (TailB1Bank86.row86 x)) (of_decide_eq_true (List.all_eq_true.mp hc q (List.mem_finRange q))))
  have hf86_off87 : ∀ q : Fin 10, f87 q ∉ wires (Rolling1588.codeEncodeAt true f86) := fun q u => by
    rw [Rolling1588.codeEncodeAt, renameProgram_support] at u; obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp u
    have hlt : i < 10 := Finset.mem_range.mp ((le_of_eq (Rolling1588.code_support true).1) hi)
    simp only [MeasuredCodec5.label, dif_pos hlt] at eq
    have hno : ∀ a b : Fin 10, f86 a ≠ f87 b := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    exact hno ⟨i, hlt⟩ q eq
  have hf87_off86 : ∀ q : Fin 10, f86 q ∉ wires (Rolling1588.codeEncodeAt true f87) := fun q u => by
    rw [Rolling1588.codeEncodeAt, renameProgram_support] at u; obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp u
    have hlt : i < 10 := Finset.mem_range.mp ((le_of_eq (Rolling1588.code_support true).1) hi)
    simp only [MeasuredCodec5.label, dif_pos hlt] at eq
    have hno : ∀ a b : Fin 10, f87 a ≠ f86 b := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    exact hno ⟨i, hlt⟩ q eq
  have hbyte87 := StockArchiveByte.run_byte true true (TailB1Bank86.row86 x) hr86_lt f87 hf87_inj
    (run (Rolling1588.codeEncodeAt true f86) [] u2_stk) [] (fun q => by
      rw [run_preserves_outside _ [] u2_stk _ (hf86_off87 q)]
      have hp : f87 q = ArchiveSeg87.rawPorts ⟨10 + q.val, by omega⟩ := by
        have hc : (List.finRange 10).all (fun k => decide (History5.historyMap (StairPhysicalPrimitives.midSegmentMap 87) 435 k = ArchiveSeg87.rawPorts ⟨10 + k.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt 10) (by decide)⟩)) = true := by
          (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        exact of_decide_eq_true (List.all_eq_true.mp hc q (List.mem_finRange q))
      have hnf : ArchiveSeg87.rawPorts ⟨10 + q.val, by omega⟩ ∉ ArchiveSeg87.segFlags := by
        have hc : (List.finRange 10).all (fun k => decide (ArchiveSeg87.rawPorts ⟨10 + k.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt 10) (by decide)⟩ ∉ ArchiveSeg87.segFlags)) = true := by
          (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        exact of_decide_eq_true (List.all_eq_true.mp hc q (List.mem_finRange q))
      rw [hp, ← hu2_vs_stk.2 _ hnf, hframe_u2 ⟨10 + q.val, by omega⟩]
      have hc : (List.finRange 10).all (fun k => decide (get (ArchivePortAction.startCols true true) (10 + k.val) = StairArchiveRaw.rawCol (10 + k.val))) = true := by
        decide +kernel
      exact congrArg (fun v : Nat => v.testBit (TailB1Bank86.row86 x)) (of_decide_eq_true (List.all_eq_true.mp hc q (List.mem_finRange q))))
  have houtB1_eq : outB1 = run ArchiveSeg87.loadP mLoad u2 := by
    have hp1 : P_b1 = renameProgram phiSeg87 core425FD ++ (TickRanges.tick w 440 ++ ArchiveSeg87.loadP) := by
      simp only [P_b1, List.append_assoc]
    simp only [outB1, hp1, hu2_def, hu1_def, mTick, mLoad, run_append, run_take]
  refine ⟨?_, ?_, hr86_lt, hr86_ch, ?_, ?_, ?_⟩
  · -- Phase agreement:
    rw [houtB1_eq, hstk_eq, hload.1, hbyte87.1, hbyte86.1, hu2_vs_stk.1]
  · -- Wire-by-wire agreement outside `bank86`:
    intro q hnot86
    rw [houtB1_eq, hstk_eq]
    by_cases hmem : ∃ i : Fin 157, ArchiveSeg87.codePorts i = q
    · obtain ⟨i, rfl⟩ := hmem
      have hge16 : 16 ≤ i.val := by
        by_contra! hlt
        exact hnot86 ((bank86_mem_iff _).mpr ⟨⟨i.val, hlt⟩, rfl⟩)
      have hzero_end : get (ArchivePortAction.endCols true true) i.val = 0 := by
        have hc : (List.range' 16 141).all (fun k => decide (get (ArchivePortAction.endCols true true) k = 0)) = true := by
          decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hc i.val (List.mem_range'_1.mpr ⟨hge16, i.isLt⟩))
      rw [hload.2.1 i, hzero_end, Nat.zero_testBit]
      -- On the stock side, `codePorts 16..156` = `segScratch ++ [1637, 1635, 1632, 1630] ++ segFlags`, ALL `false`!
      by_cases h4 : ArchiveSeg87.codePorts i ∈ ([1637, 1635, 1632, 1630] : List Wire)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
        have hzero_l5 : get (StairArchiveNativeRows.storage (StairArchiveNativeRows.native true false)) 5 = 0 ∧
            get (StairArchiveNativeRows.storage (StairArchiveNativeRows.native true false)) 9 = 0 ∧
            get (StairArchiveNativeRows.storage (StairArchiveNativeRows.native true true)) 5 = 0 ∧
            get (StairArchiveNativeRows.storage (StairArchiveNativeRows.native true true)) 9 = 0 := by decide +kernel
        have hlanes : f86 5 = 1637 ∧ f86 9 = 1635 ∧ f87 5 = 1632 ∧ f87 9 = 1630 := by
          (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        rcases h4 with h | h | h | h
        · rw [h, ← hlanes.1, run_preserves_outside _ [] _ _ (hf87_off86 5), hbyte86.2 5, show ((5 : Fin 10) : Nat) = 5 from rfl, hzero_l5.1, Nat.zero_testBit]
        · rw [h, ← hlanes.2.1, run_preserves_outside _ [] _ _ (hf87_off86 9), hbyte86.2 9, show ((9 : Fin 10) : Nat) = 9 from rfl, hzero_l5.2.1, Nat.zero_testBit]
        · rw [h, ← hlanes.2.2.1, hbyte87.2 5, show ((5 : Fin 10) : Nat) = 5 from rfl, hzero_l5.2.2.1, Nat.zero_testBit]
        · rw [h, ← hlanes.2.2.2, hbyte87.2 9, show ((9 : Fin 10) : Nat) = 9 from rfl, hzero_l5.2.2.2, Nat.zero_testBit]
      · -- Otherwise `codePorts i` is in `segScratch ++ segFlags` (disjoint from `f86` & `f87`, and `false` in `u2_stk`!)
        have hoff_f : ArchiveSeg87.codePorts i ∉ wires (Rolling1588.codeEncodeAt true f86) ∧
            ArchiveSeg87.codePorts i ∉ wires (Rolling1588.codeEncodeAt true f87) := by
          have hc : (List.finRange 157).all (fun k =>
              let w' := ArchiveSeg87.codePorts k
              decide (k.val < 16 ∨ w' ∈ ([1637, 1635, 1632, 1630] : List Wire) ∨
                ((List.finRange 10).all (fun l => decide (History5.historyMap (StairPhysicalPrimitives.midSegmentMap 87) 430 l ≠ w' ∧ History5.historyMap (StairPhysicalPrimitives.midSegmentMap 87) 435 l ≠ w'))))) = true := by
            (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          have h1 := ((of_decide_eq_true (List.all_eq_true.mp hc i (List.mem_finRange i))).resolve_left (by omega)).resolve_left h4
          constructor <;> intro u <;> (
            rw [Rolling1588.codeEncodeAt, renameProgram_support] at u; obtain ⟨l, hl, eq⟩ := Finset.mem_image.mp u
            have hlt : l < 10 := Finset.mem_range.mp ((le_of_eq (Rolling1588.code_support true).1) hl)
            simp only [MeasuredCodec5.label, dif_pos hlt] at eq
            have hne := of_decide_eq_true (List.all_eq_true.mp h1 ⟨l, hlt⟩ (List.mem_finRange _))
            first | exact hne.1 eq | exact hne.2 eq)
        rw [run_preserves_outside _ [] _ _ hoff_f.2, run_preserves_outside _ [] _ _ hoff_f.1]
        have hmap : ArchiveSeg87.codePorts i ∈ seg87S35 ∨ ∃ id : Nat, ArchiveSeg87.codePorts i = w id ∧
            ((1540 ≤ id ∧ id < 1540 + 87) ∨ (770 + 73 ≤ id ∧ id < 770 + 88)) := by
          have hc : (List.finRange 157).all (fun k =>
              let w' := ArchiveSeg87.codePorts k
              decide (k.val < 16 ∨ w' ∈ ([1637, 1635, 1632, 1630] : List Wire) ∨ w' ∈ seg87S35 ∨
                ∃ id ∈ List.range' 1540 87 ++ List.range' 843 15, w' = StairPhysicalPrimitives.midSegmentMap 87 id)) = true := by
            (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          rcases ((of_decide_eq_true (List.all_eq_true.mp hc i (List.mem_finRange i))).resolve_left (by omega)).resolve_left h4 with hs | ⟨id, hid, eq⟩
          · exact Or.inl hs
          · simp only [List.mem_append, List.mem_range'_1] at hid
            exact Or.inr ⟨id, eq, hid.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))⟩
        rcases hmap with hs | ⟨id, heq, hcase⟩
        · exact (hs35_u2 _ hs).symm
        · rw [heq]
          rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ((regValue_zero _ _).mp hst441_S.2.carry _ (List.mem_map.mpr ⟨id, List.mem_range'_1.mpr ⟨h1, by omega⟩, rfl⟩)).symm
          · have hpw441 : W.compactSkywalkTickPreWidth 441 = 72 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
            exact (hst441_S.2.futureB id (by omega) (by omega)).symm
    · -- Outside `codePortsList` (= same set as `rawPortsList`!): untouched by `loadP`, `f86`, `f87`, and outside `segFlags`!
      have hnot_raw : ∀ i : Fin 157, ArchiveSeg87.rawPorts i ≠ q := by
        intro i eq; apply hmem
        have hc : (List.finRange 157).all (fun k => decide (∃ j : Fin 157, ArchiveSeg87.codePorts j = ArchiveSeg87.rawPorts k)) = true := by
          (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        obtain ⟨j, hj⟩ := of_decide_eq_true (List.all_eq_true.mp hc i (List.mem_finRange i))
        exact ⟨j, hj.trans eq⟩
      have hnf : q ∉ ArchiveSeg87.segFlags := fun hf => by
        have hc : ArchiveSeg87.segFlags.all (fun w' => decide (∃ j : Fin 157, ArchiveSeg87.codePorts j = w')) = true := by
          (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        exact hmem (of_decide_eq_true (List.all_eq_true.mp hc q hf))
      have hoff_f : q ∉ wires (Rolling1588.codeEncodeAt true f86) ∧ q ∉ wires (Rolling1588.codeEncodeAt true f87) := by
        constructor <;> intro u <;> (
          rw [Rolling1588.codeEncodeAt, renameProgram_support] at u; obtain ⟨l, hl, eq⟩ := Finset.mem_image.mp u
          have hlt : l < 10 := Finset.mem_range.mp ((le_of_eq (Rolling1588.code_support true).1) hl)
          simp only [MeasuredCodec5.label, dif_pos hlt] at eq
          have hc : (List.finRange 10).all (fun k => decide ((∃ j : Fin 157, ArchiveSeg87.codePorts j = f86 k) ∧
              (∃ j : Fin 157, ArchiveSeg87.codePorts j = f87 k))) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          have h2 := of_decide_eq_true (List.all_eq_true.mp hc ⟨l, hlt⟩ (List.mem_finRange _))
          first | exact hmem (by obtain ⟨j, hj⟩ := h2.1; exact ⟨j, hj.trans eq⟩)
                | exact hmem (by obtain ⟨j, hj⟩ := h2.2; exact ⟨j, hj.trans eq⟩))
      rw [hload.2.2 q hnot_raw, run_preserves_outside _ [] _ q hoff_f.2, run_preserves_outside _ [] _ q hoff_f.1]
      exact hu2_vs_stk.2 q hnf
  · -- `outB1` on `bank86`: `code true (row86 x)`!
    intro i
    have hco : ∀ k : Fin 16, get (ArchivePortAction.endCols true true) k.val = get (ArchivePortAction.code true) k.val := by
      decide +kernel
    unfold bank86Port; rw [houtB1_eq, hload.2.1 ⟨i.val, by omega⟩, hco i]
  · -- `outStk` on `bank86`: `canonical true true (row86 x)`!
    intro i
    rw [hstk_eq]
    have hlane_map : ∀ k : Fin 16,
        ArchiveSeg87.codePorts ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩ =
          (if k.val < 8 then History5.historyMap (StairPhysicalPrimitives.midSegmentMap 87) 430 (Shadow20.MixedGeo425.index k)
           else History5.historyMap (StairPhysicalPrimitives.midSegmentMap 87) 435 (Shadow20.MixedGeo425.index k)) := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    unfold bank86Port; rw [hlane_map i]
    have hbyte := StockArchiveBanksW.byte true i
    split_ifs with h8
    · rw [run_preserves_outside _ [] _ _ (hf87_off86 _), hbyte86.2]
      have hhi : decide (8 ≤ i.val) = false := decide_eq_false (by omega)
      rw [hhi] at hbyte; exact congrArg (fun v : Nat => v.testBit (TailB1Bank86.row86 x)) hbyte
    · rw [hbyte87.2]
      have hhi : decide (8 ≤ i.val) = true := decide_eq_true (by omega)
      rw [hhi] at hbyte; exact congrArg (fun v : Nat => v.testBit (TailB1Bank86.row86 x)) hbyte
  · -- Exact inverse `R_b1`: `ArchiveSeg87.restoreP ++ compactReceiverTick w 440 ++ renameProgram phiSeg87 core425RD`!
    intro n
    have hr_split : run R_b1 n outB1 =
        run (renameProgram phiSeg87 core425RD) (n.drop (measurementCount (ArchiveSeg87.restoreP ++ W.ReverseCarry.compactReceiverTick w 440)))
          (run (W.ReverseCarry.compactReceiverTick w 440) (n.drop (measurementCount ArchiveSeg87.restoreP))
            (run ArchiveSeg87.restoreP n (run ArchiveSeg87.loadP mLoad u2))) := by
      rw [houtB1_eq]; simp only [R_b1, measurementCount_append, List.drop_drop, Nat.add_comm, List.append_assoc, run_append, run_take]
    -- Step A: `ArchiveSeg87.restoreP` undoes `ArchiveSeg87.loadP` (`outB1 -> u2`):
    have hrest_u2 : run ArchiveSeg87.restoreP n (run ArchiveSeg87.loadP mLoad u2) = u2 := by
      have hstartR : ArchivePortAction.Frame ArchiveSeg87.codePorts (ArchivePortAction.startCols false true) (TailB1Bank86.row86 x)
          (run ArchiveSeg87.loadP mLoad u2) := by
        have heq_cols : ArchivePortAction.startCols false true = ArchivePortAction.endCols true true := by decide +kernel
        rw [heq_cols]; exact hload.2.1
      have hrr := ArchiveSeg87.restore_run (TailB1Bank86.row86 x) hr86_lt _ n hstartR
      have hend_cols : ArchivePortAction.endCols false true = ArchivePortAction.startCols true true := by decide +kernel
      apply State.extensionality _ _ (hrr.1.trans hload.1)
      funext q
      by_cases hmem : ∃ i : Fin 157, ArchiveSeg87.rawPorts i = q
      · obtain ⟨i, rfl⟩ := hmem
        rw [hrr.2.1 i, hend_cols, hframe_u2 i]
      · have hnot_code : ∀ i : Fin 157, ArchiveSeg87.codePorts i ≠ q := by
          intro i eq; apply hmem
          have hc : (List.finRange 157).all (fun k => decide (∃ j : Fin 157, ArchiveSeg87.rawPorts j = ArchiveSeg87.codePorts k)) = true := by
            (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          obtain ⟨j, hj⟩ := of_decide_eq_true (List.all_eq_true.mp hc i (List.mem_finRange i))
          exact ⟨j, hj.trans eq⟩
        rw [hrr.2.2 q hnot_code, hload.2.2 q (fun i eq => hmem ⟨i, eq⟩)]
    -- Step B: `compactReceiverTick w 440` undoes `TickRanges.tick w 440` (`u2 -> u1`):
    have huntick_u1 : ∀ mR, run (W.ReverseCarry.compactReceiverTick w 440) mR u2 = u1 := by
      intro mR
      have hfl_disjR : ∀ q ∈ ArchiveSeg87.segFlags, q ∉ wires (W.ReverseCarry.compactReceiverTick w 440) := by
        have hc : ArchiveSeg87.segFlags.all (fun q => decide (q ∉ (W.compactSkywalkTickLayout w 440).wires)) = true := by
          (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        intro q hq u; exact of_decide_eq_true (List.all_eq_true.mp hc q hq)
          (List.mem_toFinset.mp (W.ReverseCarry.compactReceiverTick_support w 440 (by decide) hnod u))
      have hrt_stk : run (W.ReverseCarry.compactReceiverTick w 440) mR u2_stk = u1_stk := by
        rw [htick440_eq]
        have hh440 : u1_stk.basis (W.compactSkywalkTickLayout w 440).history = false := by
          show u1_stk.basis (w (1028 + 440)) = false
          dsimp only [w]; rw [seg87_eq_mid (1028 + 440) (by decide)]
          exact hst440_S.2.futureS 440 (le_refl 440) (by decide)
        have hc440 : regValue (W.compactSkywalkTickLayout w 440).carry u1_stk.basis = 0 := by
          apply (regValue_zero _ _).mpr
          intro q hq
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
          have hjb := List.mem_range'_1.mp hj
          dsimp only [w]; rw [seg87_eq_mid j (by omega)]
          have hpw440 : W.compactSkywalkTickPreWidth 440 = 73 := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          exact (regValue_zero _ _).mp hst440_S.2.carry _ (List.mem_map.mpr ⟨j, List.mem_range'_1.mpr ⟨hjb.1, by omega⟩, rfl⟩)
        exact W.ReverseCarry.compactReceiverTick_roundtrip w 440 (by decide) hnod u1_stk [] mR hh440 hc440
          (fun h => by unfold W.trimTick at h; omega)
          (fun h => by unfold W.highTick at h; omega)
          (fun h => by omega)
      -- Transfer `hrt_stk` from `u2_stk -> u1_stk` to `u2 -> u1` (since `compactReceiverTick w 440` avoids `segFlags`!):
      have hlocR := Arithmetic.run_local_increment (W.ReverseCarry.compactReceiverTick w 440) u2 u2_stk mR
        (fun q hq => hu2_vs_stk.2 q (fun hf => hfl_disjR q hf hq))
      apply State.extensionality
      · have hp := hlocR.1
        change ((run (W.ReverseCarry.compactReceiverTick w 440) mR u2).phase ^^ u2.phase) = ((run (W.ReverseCarry.compactReceiverTick w 440) mR u2_stk).phase ^^ u2_stk.phase) at hp
        rw [hrt_stk, hu2_vs_stk.1, ← hu1_vs_stk.1] at hp
        exact phase_xor_eq hp
      · funext q
        by_cases hw : q ∈ wires (W.ReverseCarry.compactReceiverTick w 440)
        · rw [hlocR.2 q hw, hrt_stk]
          exact (hu1_vs_stk.2 q (fun hf => hfl_disjR q hf hw)).symm
        · rw [run_preserves_outside _ mR u2 q hw]
          by_cases hf : q ∈ ArchiveSeg87.segFlags
          · rw [hu2_def]; exact run_preserves_outside _ mTick u1 q (hfl_disj q hf)
          · rw [hu2_vs_stk.2 q hf]
            have := congrArg (fun st : State => st.basis q) hrt_stk
            dsimp only at this; rw [run_preserves_outside _ mR u2_stk q hw] at this
            exact this.trans (hu1_vs_stk.2 q hf).symm
    -- Step C: `renameProgram phiSeg87 core425RD` undoes `renameProgram phiSeg87 core425FD` (`u1 -> u0`):
    rw [hr_split, hrest_u2, huntick_u1]
    let nCore := n.drop (measurementCount (ArchiveSeg87.restoreP ++ W.ReverseCarry.compactReceiverTick w 440))
    have hold : run (renameProgram phiSeg87 core425RC) nCore u1 = u0 := by
      rw [run_rename_congr_pool phiSeg87 coreDomList.toFinset
          (fun a ha b hb eq => phiSeg87_inj a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) eq)
          core425RC core425R coreCut_scope.2 core_scope.2 coreCut_run_eq.2 nCore u1]
      have hpoolR := run_rename_pool phiSeg87 coreDomList.toFinset
        (fun a ha b hb eq => phiSeg87_inj a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) eq)
        core425R core_scope.2 nCore (run core425F mB1 (pullState (OB5.sig 424) raw425)) u1
        (by rw [hu1_eq]; exact hpoolF.1.symm)
        (fun q hq => by rw [hu1_eq]; exact (hpoolF.2 q hq).symm)
      have hinv := hbase.2.2.2.2.2 nCore
      apply State.extensionality
      · exact hpoolR.1.trans (by rw [hinv]; rfl)
      · funext w'
        by_cases hmem : ∃ a ∈ coreDomList, phiSeg87 a = w'
        · obtain ⟨a, ha, rfl⟩ := hmem
          rw [hpoolR.2 a (List.mem_toFinset.mpr ha), hinv, hraw_agree a ha]
        · have hnotR : w' ∉ wires (renameProgram phiSeg87 core425R) := by
            rw [renameProgram_support]; intro h; obtain ⟨a, ha, eq⟩ := Finset.mem_image.mp h
            exact hmem ⟨a, List.mem_toFinset.mp (core_scope.2 ha), eq⟩
          have hnotF : w' ∉ wires (renameProgram phiSeg87 core425FD) := by
            rw [renameProgram_support]; intro h; obtain ⟨a, ha, eq⟩ := Finset.mem_image.mp h
            exact hmem ⟨a, List.mem_toFinset.mp (coreCutD_scope.1 ha), eq⟩
          rw [run_preserves_outside _ nCore u1 w' hnotR, hu1_def, run_preserves_outside _ mB1 u0 w' hnotF]
    rw [coreRD_rename_run nCore u1 (by rw [hold]; exact hzW87)]; exact hold

/-- Helper: every wire of `P_b1` and `P_stk` is `< base 4000`, so `seg87_bridge` transfers cleanly across `zeroHigh`! -/
private theorem seg87_wires_low :
    let w := StairPhysicalPrimitives.midSegmentMap 87
    let P_b1 := renameProgram phiSeg87 core425FD ++ TickRanges.tick w 440 ++ ArchiveSeg87.loadP
    let R_b1 := ArchiveSeg87.restoreP ++ W.ReverseCarry.compactReceiverTick w 440 ++ renameProgram phiSeg87 core425RD
    let P_stk := checkpointPrimitives.tickForward 425 ++ StairReplay.movedForward w 426 4 ++
      TickRanges.tick w 430 ++ StairReplay.movedForward w 431 9 ++
      (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440)
    (∀ q ∈ wires P_b1, q < base 4000) ∧
    (∀ q ∈ wires R_b1, q < base 4000) ∧
    (∀ q ∈ wires P_stk, q < base 4000) := by
  intro w P_b1 R_b1 P_stk
  have hnod := StairPhysicalPrimitives.midSegmentMap_pool_nodup 87 (by decide)
  have hc_low : ∀ a ∈ coreDomList, phiSeg87 a < base 4000 := by
    have hc : coreDomList.all (fun a => decide (phiSeg87 a < base 4000)) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro a ha; exact of_decide_eq_true (List.all_eq_true.mp hc a ha)
  have ht440_low : ∀ q ∈ (W.compactSkywalkTickLayout w 440).wires, q < base 4000 := by
    have hc : (W.compactSkywalkTickLayout w 440).wires.all (fun q => decide (q < base 4000)) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro q hq; exact of_decide_eq_true (List.all_eq_true.mp hc q hq)
  have hraw_low : ∀ q ∈ ArchiveSeg87.rawPortsList, q < base 4000 := by
    have hc : ArchiveSeg87.rawPortsList.all (fun q => decide (q < base 4000)) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro q hq; exact of_decide_eq_true (List.all_eq_true.mp hc q hq)
  have hcode_low : ∀ q ∈ ArchiveSeg87.codePortsList, q < base 4000 := by
    have hc : ArchiveSeg87.codePortsList.all (fun q => decide (q < base 4000)) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro q hq; exact of_decide_eq_true (List.all_eq_true.mp hc q hq)
  refine ⟨?_, ?_, ?_⟩
  · intro q hq; simp only [P_b1, wires_append, Finset.mem_union] at hq
    rcases hq with (u | u) | u
    · rw [renameProgram_support] at u; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp u
      exact hc_low a (List.mem_toFinset.mp (coreCutD_scope.1 ha))
    · exact ht440_low q (List.mem_toFinset.mp ((TickRanges.tick_support w 440 (by decide) hnod).trans (W.repairedTick_support w 440 (by decide) hnod) u))
    · exact hraw_low q (List.mem_toFinset.mp (ArchiveSeg87.load_cover u))
  · intro q hq; simp only [R_b1, wires_append, Finset.mem_union] at hq
    rcases hq with (u | u) | u
    · exact hcode_low q (List.mem_toFinset.mp (ArchiveSeg87.restore_cover u))
    · exact ht440_low q (List.mem_toFinset.mp (W.ReverseCarry.compactReceiverTick_support w 440 (by decide) hnod u))
    · rw [renameProgram_support] at u; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp u
      exact hc_low a (List.mem_toFinset.mp (coreCutD_scope.2 ha))
  · intro q hq
    have hseg := PackCutShape.forwardSegment_row 87 62 425 450 85 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hm19 : StairReplay.movedForward w 431 19 = StairReplay.movedForward w 431 9 ++
        (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440) ++ StairReplay.movedForward w 441 9 := by
      have s1 := PackCutShape.movedForward_add w 431 9 10
      rw [show 9 + 10 = 19 from rfl, show 431 + 9 = 440 from rfl] at s1
      have s2 := PackCutShape.movedForward_add w 440 1 9
      rw [show 1 + 9 = 10 from rfl, show 440 + 1 = 441 from rfl] at s2
      rw [s1, s2, show StairReplay.movedForward w 440 1 = TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440 by simp only [StairReplay.movedForward, List.append_nil], ← List.append_assoc]
    apply StairField2V3SegSpec.seg_low 87 62 (by decide) q
    change q ∈ wires (StairSchedule.forwardSegment StairConcreteAssembly.checkpointPrimitives 87 62 425 450)
    rw [hseg]
    simp only [show StairPhysicalPrimitives.segmentOf (425 + 1) = 87 by decide,
      show 5 * 85 = 425 from rfl, show 425 + 5 = 430 from rfl, show 430 - 426 = 4 from rfl,
      show 430 + 1 = 431 from rfl, show 450 - 430 - 1 = 19 from rfl, show StairPhysicalPrimitives.midSegmentMap 87 = w from rfl, hm19]
    simp only [P_stk, wires_append, Finset.mem_union] at hq ⊢
    rcases hq with (((u | u) | u) | u) | (u | u)
    all_goals simp only [u, true_or, or_true]

/-- Helper: lift `oten86_run` across states that agree outside `archives ∪ bank86` (since `oten86` and `pkt1`/`pkt2` avoid `archives`!). -/
private theorem oten86_paired_step (divide : Bool) (x row : Nat) (hr : row < 63145)
    (hchron : ArchiveStockRows.Chronology 425 x p row) (rows : StockArchiveBanks.Bank → Nat)
    (a r : State) (m : List Bool)
    (h22 : StockArchiveBanks.Paired false x (WindowFieldMask.mask bank86 r a) r rows)
    (ha86 : ∀ i : Fin 16, a.basis (bank86Port i) = (get (ArchivePortAction.code divide) i.val).testBit row)
    (hr86 : ∀ i : Fin 16, r.basis (bank86Port i) = (get (StairArchiveNativeCut.canonical divide divide) i.val).testBit row)
    (bef : FieldBank86_1542.frameB 86 row (StairArchiveNativeCut.canonical divide divide) r)
    (mid : FieldBank86_1542.frameB 86 row StairArchiveNativeCut.middle
      (run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 divide 15 (if divide then 86 else 87) 1)
        (m.drop (measurementCount (FieldBank86_1542.fieldHook 86 (StairArchiveNativeCut.enter (!divide))))) r))
    (aft : FieldBank86_1542.frameB 86 row (StairArchiveNativeCut.canonical (!divide) (!divide))
      (run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 divide 15 (if divide then 87 else 86) 1)
        (((m.drop (measurementCount (FieldBank86_1542.fieldHook 86 (StairArchiveNativeCut.enter (!divide))))).drop
          (measurementCount (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 divide 15 (if divide then 86 else 87) 1))).drop
          (measurementCount (FieldBank86_1542.fieldHook 86 (StairArchiveNativeCut.shift (!divide)))))
        (run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 divide 15 (if divide then 86 else 87) 1)
          (m.drop (measurementCount (FieldBank86_1542.fieldHook 86 (StairArchiveNativeCut.enter (!divide))))) r))) :
    let pkt1 := OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 divide 15 (if divide then 86 else 87) 1
    let pkt2 := OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 divide 15 (if divide then 87 else 86) 1
    let m1 := m.drop (measurementCount (FieldBank86_1542.fieldHook 86 (StairArchiveNativeCut.enter (!divide))))
    let m2 := (m1.drop (measurementCount pkt1)).drop (measurementCount (FieldBank86_1542.fieldHook 86 (StairArchiveNativeCut.shift (!divide))))
    let out := run (FieldBank86_1542.oten1542 86 divide) m a
    let ref := run pkt2 m2 (run pkt1 m1 r)
    StockArchiveBanks.Paired false x (WindowFieldMask.mask bank86 ref out) ref rows ∧
    (∀ i : Fin 16, out.basis (bank86Port i) = (get (ArchivePortAction.code (!divide)) i.val).testBit row) ∧
    (∀ i : Fin 16, ref.basis (bank86Port i) = (get (StairArchiveNativeCut.canonical (!divide) (!divide)) i.val).testBit row) := by
  intro pkt1 pkt2 m1 m2 out ref
  -- Both `oten86 divide` and `pkt1 ++ pkt2` avoid `StockArchiveBanks.archives`!
  have hpkt_clr : ∀ (j : Nat), j ∈ [86, 87] → ExteriorPorts.Clear (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 divide 15 j 1) := by
    intro j hj q hq u
    have hsub := OddFullPass.P1LifeLoan.hostedGroup_wires_sub FieldBank86_1542.hostPlan1542_d15 divide 15 j 1 (by decide) u
    rcases StairWireCheck.rebindMany_support (StairSchedule.exclusiveRoles.drop 15) (FieldBank86_1542.hostPlan1542_d15.group divide 15 j 1) _ _ hsub with hh | hr | hi
    · have hc : ∀ (d' : Bool) (j' : Nat), j' ∈ [86, 87] →
          (FieldBank86_1542.hostPlan1542_d15.group d' 15 j' 1).all (fun z => FieldBank86Proof.notArchB1 z) = true := by
        intro d' j' hj'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
        rcases hj' with rfl | rfl <;> cases d' <;> (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact FieldBank86Proof.not_mem_archives_of_notArchB1 q (List.all_eq_true.mp (hc divide j hj) q hh) hq
    · have hc : StairSchedule.exclusiveRoles.all (fun z => FieldBank86Proof.notArchB1 z) = true := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact FieldBank86Proof.not_mem_archives_of_notArchB1 q (List.all_eq_true.mp hc q (List.mem_of_mem_drop hr)) hq
    · have hi' := StairLoanGroupSupport.placedGroups_sub divide 15 (by decide) j 1 hi
      have hpk : wires (renameProgram (OB5.sig 511) (Rolling1588.groups divide j 1)) =
          wires (renameProgram (OB5.sig 511) (Rolling1588.packet divide j)) := by
        cases divide <;> simp [Rolling1588.groups, PacketSequence.program, Six505.rename_append, wires_append]
      change q ∈ wires (renameProgram (OB5.sig 511) (Rolling1588.groups divide j 1)) at hi'
      rw [hpk, renameProgram_support] at hi'; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hi'
      rw [Rolling1588.packet, renameProgram_support] at hv; obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hv
      have hcov := StairArchiveInactive.cover_read j (Rolling1588.basePacket_readSites_support divide j (by simp at hj; omega) hw')
      have hgeom : (shifted (Placement5.pi j)).symm (OB5.sig 511 q) = w' := by
        rw [← eq, OB5.sig_invol 511 (by decide), Equiv.symm_apply_apply]
      obtain ⟨b, bi, rfl⟩ := StockArchiveBanks.bank_rep q hq
      have hmiss : ∀ (j' : Nat), j' ∈ [86, 87] →
          ∀ (b' : StockArchiveBanks.Bank) (i' : Fin 16),
            (shifted (Placement5.pi j')).symm (OB5.sig 511 (StockArchiveBanks.siteAt b' i')) ∉ StairArchiveInactive.cover j' := by
        intro j' hj'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
        rcases hj' with rfl | rfl <;> (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact hmiss j hj b bi (hgeom ▸ hcov)
  have hoten_clr : ExteriorPorts.Clear (FieldBank86_1542.oten1542 86 divide) := by
    intro q hq u
    have hfh : ∀ st, ExteriorPorts.Clear (FieldBank86_1542.fieldHook 86 st) := fun st z hz uz => by
      have hin : z ∈ FieldBank86_1542.inside 86 := FieldBank86_1542.hook_wires 86 (Or.inl rfl) st uz
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hin
      exact field86_avoids_archives k hk hz
    cases divide <;> simp only [FieldBank86_1542.oten1542, Bool.false_eq_true, ↓reduceIte, wires_append, Finset.mem_union] at u
    · rcases u with (((u | u) | u) | u) | u
      · exact hfh _ q hq u
      · exact hpkt_clr 87 (by simp) q hq u
      · exact hfh _ q hq u
      · exact hpkt_clr 86 (by simp) q hq u
      · exact hfh _ q hq u
    · rcases u with (((u | u) | u) | u) | u
      · exact hfh _ q hq u
      · exact hpkt_clr 86 (by simp) q hq u
      · exact hfh _ q hq u
      · exact hpkt_clr 87 (by simp) q hq u
      · exact hfh _ q hq u
  -- Splice `a` on `archives` to match `r`, apply `oten86_run divide`, and restore `archives`!
  let aSp : State := WindowFieldMask.mask StockArchiveBanks.archives.toFinset r a
  have haSp_same : ∀ q ∉ bank86, aSp.basis q = r.basis q := by
    intro q hq
    by_cases ha : q ∈ StockArchiveBanks.archives
    · simp [aSp, WindowFieldMask.mask, ha]
    · have ha' : q ∉ StockArchiveBanks.archives.toFinset := by rwa [List.mem_toFinset]
      simp only [aSp, WindowFieldMask.mask, if_neg ha']
      have h1 := h22.equality.2 q ha
      simpa only [WindowFieldMask.mask, if_neg hq] using h1
  have haSp_arch : ∀ i : Fin 16, aSp.basis (ArchiveSeg87.codePorts ⟨i.val, by omega⟩) = (get (ArchivePortAction.code divide) i.val).testBit row := by
    intro i
    have hna : ArchiveSeg87.codePorts ⟨i.val, by omega⟩ ∉ StockArchiveBanks.archives.toFinset := by
      rw [List.mem_toFinset]; exact (bank86_disj _ (List.mem_toFinset.mp ((bank86_mem_iff _).mpr ⟨i, rfl⟩))).1
    simpa only [aSp, WindowFieldMask.mask, if_neg hna] using ha86 i
  have hrun := FieldBank86_1542.oten1542_run 86 (Or.inl rfl) divide row hr m aSp r
    (fun i => by rw [bank86_eq_packetSites86 i]; exact haSp_arch i) haSp_same h22.equality.1 bef mid aft
  have hloc := Arithmetic.run_local_increment (FieldBank86_1542.oten1542 86 divide) a aSp m (fun q hq => by
    simp only [aSp, WindowFieldMask.mask, if_neg (fun ha => hoten_clr q (List.mem_toFinset.mp ha) hq)])
  have hph_out : out.phase = ref.phase := by
    have hp1 := hloc.1; rw [hrun.1] at hp1
    have hm_ph : aSp.phase = a.phase := rfl
    change (out.phase ^^ a.phase) = (ref.phase ^^ aSp.phase) at hp1
    rw [hm_ph] at hp1
    generalize out.phase = p1 at hp1 ⊢; generalize ref.phase = p2 at hp1 ⊢; generalize a.phase = p3 at hp1
    cases p1 <;> cases p2 <;> cases p3 <;> simp at hp1 ⊢
  have hout_off : ∀ q ∉ StockArchiveBanks.archives, out.basis q = (run (FieldBank86_1542.oten1542 86 divide) m aSp).basis q := by
    intro q hna
    by_cases hw : q ∈ wires (FieldBank86_1542.oten1542 86 divide)
    · exact hloc.2 q hw
    · rw [run_preserves_outside _ m a q hw, run_preserves_outside _ m aSp q hw]
      simp [aSp, WindowFieldMask.mask, hna]
  have href86 : ∀ i : Fin 16, ref.basis (bank86Port i) =
      (get (StairArchiveNativeCut.canonical (!divide) (!divide)) i.val).testBit row := by
    intro i; unfold bank86Port; rw [← bank86_eq_packetSites86 i]; exact aft i.val (Finset.mem_range.mpr (by omega))
  refine ⟨⟨⟨hph_out, fun q hna => ?_⟩, h22.labels, fun b i => ?_, fun b i => ?_⟩, fun i => ?_, href86⟩
  · by_cases h86 : q ∈ bank86
    · simp [WindowFieldMask.mask, h86]
    · simp only [WindowFieldMask.mask, if_neg h86]
      exact (hout_off q hna).trans (hrun.2.1 q h86)
  · have hmem := StockArchiveBanks.mem b i
    have hnot86 : StockArchiveBanks.siteAt b i ∉ bank86 := fun hm => (bank86_disj _ (List.mem_toFinset.mp hm)).1 hmem
    change (WindowFieldMask.mask bank86 ref out).basis (StockArchiveBanks.siteAt b i) = _
    simp only [WindowFieldMask.mask, if_neg hnot86]
    exact (run_preserves_outside _ m a _ (hoten_clr _ hmem)).trans (by have h1 := h22.custom b i; change (WindowFieldMask.mask bank86 r a).basis (StockArchiveBanks.siteAt b i) = _ at h1; simpa only [WindowFieldMask.mask, if_neg hnot86] using h1)
  · have hmem := StockArchiveBanks.mem b i
    have h1 : ExteriorPorts.Clear pkt1 := by cases divide <;> [exact hpkt_clr 87 (by simp); exact hpkt_clr 86 (by simp)]
    have h2 : ExteriorPorts.Clear pkt2 := by cases divide <;> [exact hpkt_clr 86 (by simp); exact hpkt_clr 87 (by simp)]
    rw [run_preserves_outside pkt2 m2 _ _ (h2 _ hmem), run_preserves_outside pkt1 m1 r _ (h1 _ hmem)]
    exact h22.stock b i
  · have hna : ArchiveSeg87.codePorts ⟨i.val, by omega⟩ ∉ StockArchiveBanks.archives :=
      (bank86_disj _ (List.mem_toFinset.mp ((bank86_mem_iff _).mpr ⟨i, rfl⟩))).1
    exact (hout_off _ hna).trans (by rw [← bank86_eq_packetSites86 i]; exact hrun.2.2 i)

/-- Row-0 Division Step: upgrades `Paired false FStd.x` (before Row 0) to `Paired86 false FStd.x`
    (after Row 0), comparing `renameProgram fieldEquiv cutRow0_B1` against
    `renameProgram fieldEquiv (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4)`. -/
private theorem fieldEquiv_arch (q : Wire) (hq : q ∈ StockArchiveBanks.archives) :
    ExteriorPorts.fieldEquiv q = q := by
  obtain ⟨b, bi, rfl⟩ := StockArchiveBanks.bank_rep q hq
  exact ExteriorPorts.fieldFix b bi

private theorem oten86_paired_step_false (x row : Nat) (hr : row < 63145)
    (hchron : ArchiveStockRows.Chronology 425 x p row) (rows : StockArchiveBanks.Bank → Nat)
    (a r : State) (m m1 m2 : List Bool)
    (hm1 : m1 = m.drop (measurementCount (FieldBank86_1542.fieldHook 86 (StairArchiveNativeCut.enter true))))
    (hm2 : m2 = (m1.drop (measurementCount (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 87 1))).drop
      (measurementCount (FieldBank86_1542.fieldHook 86 (StairArchiveNativeCut.shift true))))
    (h22 : StockArchiveBanks.Paired false x (WindowFieldMask.mask bank86 r a) r rows)
    (ha86 : ∀ i : Fin 16, a.basis (bank86Port i) = (get (ArchivePortAction.code false) i.val).testBit row)
    (hr86 : ∀ i : Fin 16, r.basis (bank86Port i) = (get (StairArchiveNativeCut.canonical false false) i.val).testBit row)
    (bef : FieldBank86_1542.frameB 86 row (StairArchiveNativeCut.canonical false false) r)
    (mid : FieldBank86_1542.frameB 86 row StairArchiveNativeCut.middle
      (run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 87 1) m1 r))
    (aft : FieldBank86_1542.frameB 86 row (StairArchiveNativeCut.canonical true true)
      (run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 86 1) m2
        (run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 87 1) m1 r))) :
    StockArchiveBanks.Paired false x
      (WindowFieldMask.mask bank86
        (run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 86 1) m2
          (run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 87 1) m1 r))
        (run (FieldBank86_1542.oten1542 86 false) m a))
      (run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 86 1) m2
        (run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 87 1) m1 r)) rows ∧
    (∀ i : Fin 16, (run (FieldBank86_1542.oten1542 86 false) m a).basis (bank86Port i) = (get (ArchivePortAction.code true) i.val).testBit row) ∧
    (∀ i : Fin 16, (run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 86 1) m2
        (run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 87 1) m1 r)).basis (bank86Port i) =
      (get (StairArchiveNativeCut.canonical true true) i.val).testBit row) := by
  subst hm1; subst hm2
  have h1 : (if false then (86 : Nat) else 87) = 87 := rfl
  have h2 : (if false then (87 : Nat) else 86) = 86 := rfl
  have h3 : (!false) = true := rfl
  have hmid' : FieldBank86_1542.frameB 86 row StairArchiveNativeCut.middle
      (run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 (if false then 86 else 87) 1)
        (m.drop (measurementCount (FieldBank86_1542.fieldHook 86 (StairArchiveNativeCut.enter (!false))))) r) := by
    rw [h1, h3]; exact mid
  have haft' : FieldBank86_1542.frameB 86 row (StairArchiveNativeCut.canonical (!false) (!false))
      (run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 (if false then 87 else 86) 1)
        (((m.drop (measurementCount (FieldBank86_1542.fieldHook 86 (StairArchiveNativeCut.enter (!false))))).drop
          (measurementCount (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 (if false then 86 else 87) 1))).drop
          (measurementCount (FieldBank86_1542.fieldHook 86 (StairArchiveNativeCut.shift (!false)))))
        (run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 (if false then 86 else 87) 1)
          (m.drop (measurementCount (FieldBank86_1542.fieldHook 86 (StairArchiveNativeCut.enter (!false))))) r)) := by
    rw [h1, h2, h3]; exact aft
  have res := oten86_paired_step false x row hr hchron rows a r m h22 ha86 hr86 bef hmid' haft'
  dsimp only at res
  rw [h1, h2, h3] at res
  exact res

private theorem mask_run_commute (S : Finset Wire) (P : Program) (m : List Bool) (a b : State)
    (hav : avoids P S) :
    WindowFieldMask.mask S (run P m b) (run P m a) = run P m (WindowFieldMask.mask S b a) := by
  have hloc := Arithmetic.run_local_increment P a (WindowFieldMask.mask S b a) m (fun q hq => by
    simp only [WindowFieldMask.mask, if_neg (show q ∉ S from fun h => hav q h hq)])
  apply State.extensionality
  · have hp := hloc.1
    change ((run P m a).phase ^^ a.phase) = ((run P m (WindowFieldMask.mask S b a)).phase ^^ a.phase) at hp
    exact phase_xor_eq hp
  funext q
  by_cases hS : q ∈ S
  · change (if q ∈ S then (run P m b).basis q else (run P m a).basis q) = _
    rw [if_pos hS, run_preserves_outside P m b q (hav q hS),
        run_preserves_outside P m (WindowFieldMask.mask S b a) q (hav q hS)]
    simp only [WindowFieldMask.mask, if_pos hS]
  · change (if q ∈ S then (run P m b).basis q else (run P m a).basis q) = _
    rw [if_neg hS]
    by_cases hw : q ∈ wires P
    · exact hloc.2 q hw
    · rw [run_preserves_outside P m a q hw, run_preserves_outside P m (WindowFieldMask.mask S b a) q hw]
      simp only [WindowFieldMask.mask, if_neg hS]

private theorem paired_mask_build (d : Bool) (x : Nat) (rows : StockArchiveBanks.Bank → Nat)
    (P1 P2 : Program) (m1 m2 : List Bool) (u1 u2 : State)
    (hpu : StockArchiveBanks.Paired d x u1 u2 rows)
    (hclr1 : ExteriorPorts.Clear P1) (hclr2 : ExteriorPorts.Clear P2)
    (hph : (run P1 m1 u1).phase = (run P2 m2 u2).phase)
    (hoff : ∀ q ∉ StockArchiveBanks.archives, q ∉ bank86 → (run P1 m1 u1).basis q = (run P2 m2 u2).basis q) :
    StockArchiveBanks.Paired d x (WindowFieldMask.mask bank86 (run P2 m2 u2) (run P1 m1 u1)) (run P2 m2 u2) rows := by
  refine ⟨⟨hph, fun q hna => ?_⟩, hpu.labels, fun b i => ?_, fun b i => ?_⟩
  · by_cases h86 : q ∈ bank86
    · simp only [WindowFieldMask.mask, if_pos h86]
    · simp only [WindowFieldMask.mask, if_neg h86]; exact hoff q hna h86
  · have hmem := StockArchiveBanks.mem b i
    have hn86 : StockArchiveBanks.siteAt b i ∉ bank86 := fun hm => (bank86_disj _ (List.mem_toFinset.mp hm)).1 hmem
    change (WindowFieldMask.mask bank86 (run P2 m2 u2) (run P1 m1 u1)).basis (StockArchiveBanks.siteAt b i) = _
    simp only [WindowFieldMask.mask, if_neg hn86]
    exact (run_preserves_outside P1 m1 u1 _ (hclr1 _ hmem)).trans (hpu.custom b i)
  · have hmem := StockArchiveBanks.mem b i
    change (run P2 m2 u2).basis (StockArchiveBanks.siteAt b i) = _
    rw [run_preserves_outside P2 m2 u2 _ (hclr2 _ hmem)]
    exact hpu.stock b i

private theorem paired_mask_through {d : Bool} {x : Nat} {rows : StockArchiveBanks.Bank → Nat}
    {a b : State} (P : Program) (m : List Bool)
    (hp : StockArchiveBanks.Paired d x (WindowFieldMask.mask bank86 b a) b rows)
    (hclr : ExteriorPorts.Clear P) (hav : avoids P bank86) :
    StockArchiveBanks.Paired d x (WindowFieldMask.mask bank86 (run P m b) (run P m a)) (run P m b) rows := by
  have h1 := hp.through P hclr m
  rw [← mask_run_commute bank86 P m a b hav] at h1
  exact h1

private theorem bcols_86 : WindowFieldView.boundaryCols 86 86 = StairArchiveNativeCut.canonical true true := by
  unfold WindowFieldView.boundaryCols; rfl
private theorem bcols_87 : WindowFieldView.boundaryCols 86 87 = StairArchiveNativeCut.middle := by
  unfold WindowFieldView.boundaryCols StairArchiveNativeCut.middle; rfl
private theorem bcols_88 : WindowFieldView.boundaryCols 86 88 = StairArchiveNativeCut.canonical false false := by
  unfold WindowFieldView.boundaryCols; rfl

private theorem paired86_of_port {d : Bool} {x row : Nat} {a b : State} {rows : StockArchiveBanks.Bank → Nat}
    (h1 : StockArchiveBanks.Paired d x (WindowFieldMask.mask bank86 b a) b rows)
    (h2 : row < 63145) (h3 : ArchiveStockRows.Chronology 425 x p row)
    (h4 : ∀ i : Fin 16, a.basis (bank86Port i) = (get (ArchivePortAction.code d) i.val).testBit row)
    (h5 : ∀ i : Fin 16, b.basis (bank86Port i) = (get (StairArchiveNativeCut.canonical d d) i.val).testBit row)
    (hrow : row = TailB1Bank86.row86 x) :
    Paired86 d x a b rows := by
  subst hrow; exact ⟨h1, h2, h3, h4, h5⟩

private theorem paired_after_R_build {x : Nat} {rows : StockArchiveBanks.Bank → Nat}
    (R1 R2 : Program) (m1 : List Bool) (x_mid y_mid u_z : State)
    (hp_mid : StockArchiveBanks.Paired false x (WindowFieldMask.mask bank86 y_mid x_mid) y_mid rows)
    (hlow1 : ∀ q ∈ wires R1, q < base 4000) (hlow2 : ∀ q ∈ wires R2, q < base 4000)
    (hclr1 : ExteriorPorts.Clear R1) (hclr2 : ExteriorPorts.Clear R2)
    (hR1_z : run R1 m1 (StairField2V3SegSpec.zeroHigh (WindowFieldMask.mask StockArchiveBanks.archives.toFinset y_mid x_mid)) = u_z)
    (hR2_z : run R2 [] (StairField2V3SegSpec.zeroHigh y_mid) = u_z) :
    StockArchiveBanks.Paired false x (run R1 m1 x_mid) (run R2 [] y_mid) rows := by
  let x_sp := WindowFieldMask.mask StockArchiveBanks.archives.toFinset y_mid x_mid
  have hred1 := StairField2V3SegSpec.low_reduce R1 hlow1 m1 x_sp
  have hred2 := StairField2V3SegSpec.low_reduce R2 hlow2 [] y_mid
  have hloc_sp := Arithmetic.run_local_increment R1 x_mid x_sp m1 (fun q hq => by
    have hna : q ∉ StockArchiveBanks.archives.toFinset := fun ha => hclr1 q (List.mem_toFinset.mp ha) hq
    simp only [x_sp, WindowFieldMask.mask, if_neg hna])
  have hph_z : (run R1 m1 (StairField2V3SegSpec.zeroHigh x_sp)).phase = u_z.phase := congrArg State.phase hR1_z
  have hph_sz : (run R2 [] (StairField2V3SegSpec.zeroHigh y_mid)).phase = u_z.phase := congrArg State.phase hR2_z
  have hph_xsp : (run R1 m1 x_sp).phase = (run R2 [] y_mid).phase := by
    have h1 := Arithmetic.run_local_increment R1 x_sp (StairField2V3SegSpec.zeroHigh x_sp) m1 (fun q hq => by
      simp [StairField2V3SegSpec.zeroHigh, Nat.not_le.mpr (hlow1 q hq)])
    have h2 := Arithmetic.run_local_increment R2 y_mid (StairField2V3SegSpec.zeroHigh y_mid) [] (fun q hq => by
      simp [StairField2V3SegSpec.zeroHigh, Nat.not_le.mpr (hlow2 q hq)])
    have h3 := h1.1; have h4 := h2.1; have h5 := hp_mid.equality.1
    rw [hph_z] at h3; rw [hph_sz] at h4
    change ((run R1 m1 x_sp).phase ^^ x_mid.phase) = (u_z.phase ^^ x_mid.phase) at h3
    change ((run R2 [] y_mid).phase ^^ y_mid.phase) = (u_z.phase ^^ y_mid.phase) at h4
    exact (phase_xor_eq h3).trans (phase_xor_eq h4).symm
  have hph_final : (run R1 m1 x_mid).phase = (run R2 [] y_mid).phase := by
    have h1 := hloc_sp.1; rw [hph_xsp] at h1
    change ((run R1 m1 x_mid).phase ^^ x_mid.phase) = ((run R2 [] y_mid).phase ^^ x_mid.phase) at h1
    exact phase_xor_eq h1
  refine ⟨⟨hph_final, fun q hna => ?_⟩, hp_mid.labels, fun b i => ?_, fun b i => ?_⟩
  · have hx_eq : (run R1 m1 x_mid).basis q = (run R1 m1 x_sp).basis q := by
      by_cases hw : q ∈ wires R1; exact hloc_sp.2 q hw
      rw [run_preserves_outside R1 m1 x_mid q hw, run_preserves_outside R1 m1 x_sp q hw]
      have hna' : q ∉ StockArchiveBanks.archives.toFinset := by rwa [List.mem_toFinset]
      simp only [x_sp, WindowFieldMask.mask, if_neg hna']
    rw [hx_eq]
    by_cases hhi : base 4000 ≤ q
    · rw [hred1.2.2 q hhi, hred2.2.2 q hhi]
      have hna' : q ∉ StockArchiveBanks.archives.toFinset := by rwa [List.mem_toFinset]
      simp only [x_sp, WindowFieldMask.mask, if_neg hna']
      have hn86 : q ∉ bank86 := fun hm => by
        obtain ⟨i, rfl⟩ := (bank86_mem_iff q).mp hm
        have hc : bank86List.all (fun z => decide (z < base 4000)) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        exact Nat.not_lt.mpr hhi (of_decide_eq_true (List.all_eq_true.mp hc _ (List.mem_toFinset.mp ((bank86_mem_iff _).mpr ⟨i, rfl⟩))))
      have h2 := hp_mid.equality.2 q hna; simpa [WindowFieldMask.mask, hn86] using h2
    · rw [hred1.2.1 q (Nat.not_le.mp hhi), hred2.2.1 q (Nat.not_le.mp hhi), hR1_z, hR2_z]
  · have hmem := StockArchiveBanks.mem b i
    change (run R1 m1 x_mid).basis (StockArchiveBanks.siteAt b i) = _
    rw [run_preserves_outside R1 m1 x_mid _ (hclr1 _ hmem)]
    have hn86 : StockArchiveBanks.siteAt b i ∉ bank86 := fun hm => (bank86_disj _ (List.mem_toFinset.mp hm)).1 hmem
    have h1 := hp_mid.custom b i
    change (WindowFieldMask.mask bank86 y_mid x_mid).basis (StockArchiveBanks.siteAt b i) = _ at h1
    simpa only [WindowFieldMask.mask, if_neg hn86] using h1
  · have hmem := StockArchiveBanks.mem b i
    change (run R2 [] y_mid).basis (StockArchiveBanks.siteAt b i) = _
    rw [run_preserves_outside R2 [] y_mid _ (hclr2 _ hmem)]
    exact hp_mid.stock b i

private theorem outB1_eq_xsp_build (x : Nat) (P_b1 P_stk : Program) (u_z x_mid y_mid : State)
    (hlow1 : ∀ q ∈ wires P_b1, q < base 4000) (hlow2 : ∀ q ∈ wires P_stk, q < base 4000)
    (hph_br : (run P_b1 [] u_z).phase = (run P_stk [] u_z).phase)
    (hoff_br : ∀ q ∉ bank86, (run P_b1 [] u_z).basis q = (run P_stk [] u_z).basis q)
    (h86_br : ∀ i : Fin 16, (run P_b1 [] u_z).basis (bank86Port i) = (get (ArchivePortAction.code true) i.val).testBit (TailB1Bank86.row86 x))
    (hPstk : run P_stk [] u_z = StairField2V3SegSpec.zeroHigh y_mid)
    (hp_mid : StockArchiveBanks.Paired false x (WindowFieldMask.mask bank86 y_mid x_mid) y_mid (StockRowVector.rows x p))
    (hp_act : ∀ i : Fin 16, x_mid.basis (bank86Port i) = (get (ArchivePortAction.code true) i.val).testBit (TailB1Bank86.row86 x)) :
    run P_b1 [] u_z = StairField2V3SegSpec.zeroHigh (WindowFieldMask.mask StockArchiveBanks.archives.toFinset y_mid x_mid) := by
  apply State.extensionality
  · exact (hph_br.trans (congrArg State.phase hPstk)).trans hp_mid.equality.1.symm
  · funext q
    by_cases hhi : base 4000 ≤ q
    · have hnot : q ∉ wires P_b1 := fun u => absurd (hlow1 q u) (Nat.not_lt.mpr hhi)
      have hnotS : q ∉ wires P_stk := fun u => absurd (hlow2 q u) (Nat.not_lt.mpr hhi)
      have hz0 : u_z.basis q = false := by
        have := congrArg (fun st : State => st.basis q) hPstk
        dsimp only at this; rw [run_preserves_outside P_stk [] u_z q hnotS] at this
        simpa [StairField2V3SegSpec.zeroHigh, hhi] using this
      rw [run_preserves_outside P_b1 [] u_z q hnot, hz0]; simp [StairField2V3SegSpec.zeroHigh, hhi]
    · simp only [StairField2V3SegSpec.zeroHigh, if_neg hhi]
      by_cases h86 : q ∈ bank86
      · obtain ⟨i, rfl⟩ := (bank86_mem_port q).mp h86
        have hna : bank86Port i ∉ StockArchiveBanks.archives.toFinset := by
          rw [List.mem_toFinset]; exact (bank86_disj _ (List.mem_toFinset.mp ((bank86_mem_port _).mpr ⟨i, rfl⟩))).1
        simp only [WindowFieldMask.mask, if_neg hna]
        exact (h86_br i).trans (hp_act i).symm
      · have h1 := (hoff_br q h86).trans (congrArg (fun st : State => st.basis q) hPstk)
        simp only [StairField2V3SegSpec.zeroHigh, if_neg hhi] at h1
        by_cases ha : q ∈ StockArchiveBanks.archives
        · have ha' : q ∈ StockArchiveBanks.archives.toFinset := List.mem_toFinset.mpr ha
          simp only [WindowFieldMask.mask, if_pos ha']; exact h1
        · have ha' : q ∉ StockArchiveBanks.archives.toFinset := by rwa [List.mem_toFinset]
          simp only [WindowFieldMask.mask, if_neg ha']
          have h2 := hp_mid.equality.2 q ha
          simp only [WindowFieldMask.mask, if_neg h86] at h2
          exact h1.trans h2.symm

theorem cutRow0_div_step {tOdd tStd : State} (FStd : EntryFrame tStd)
    (hag0 : OddStockLockstep.AgreeOutsideR tOdd tStd)
    (hR0 : regValue OddStockLockstep.fieldR tOdd.basis = P1Life.oddWord (FStd.Y / 2))
    (a r : State) (old0 mRow0 : List Bool)
    (hr_eq : r = run ExteriorDivReady.prefixROdd old0 tOdd)
    (hpair0 : StockArchiveBanks.Paired false FStd.x a r (StockRowVector.rows FStd.x p)) :
    ∃ nRow0, Paired86 false FStd.x
      (run (renameProgram ExteriorPorts.fieldEquiv cutRow0_B1) mRow0 a)
      (run (renameProgram ExteriorPorts.fieldEquiv (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4)) nRow0 r)
      (StockRowVector.rows FStd.x p) := by
  have good : Bounds FStd.x p := StockWalkEndpoints.bounds FStd.x FStd.x_pos FStd.x_lt
  let w := StairPhysicalPrimitives.midSegmentMap 87
  let F := History5.historyMap w 425
  -- 1. Pin `r` at cut 4 (`OddRel` vs `cut eps 4`, plus `ern4` + `rec0` -> `futurePayload 87` + `scratchT 87 62`!):
  have hcut4_odd : ∃ u4, OddStockLockstep.OddRel P1Life.oddWord P1Life.oddWord r (run (StairField13V3.cut StairField13V3Clean.eps 4) u4 tStd) := by
    rw [hr_eq]
    have hpre_sh : ExteriorDivReady.prefixROdd =
        (Stair44Kernel.divLead ++ OddStockLockstep.stockOddDivBeforeGroup) ++
        renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup true 1 84) := by
      have hbgo : ExteriorDivPieces.beforeGroupOdd = OddStockLockstep.stockOddDivBeforeGroup := rfl
      simp only [ExteriorDivReady.prefixROdd, ExteriorDivReady.refBegin, hbgo, List.append_assoc]
    rw [hpre_sh]
    exact OddStockLockstep.stockOddDiv_cut4_rel FStd hag0 hR0 old0
  obtain ⟨u4, hrel4⟩ := hcut4_odd
  let b4 := run (StairField13V3.cut StairField13V3Clean.eps 4) u4 tStd
  have hpin4 : (∀ q ∈ futurePayload 87, (pullIn b4).basis q = StairField2V3Seg.cmpBits 87 FStd.x q) ∧
      (∀ q ∈ rowSites 87 ++ StairField2V3Seg.allBC, q ∉ futurePayload 87 → (pullIn b4).basis q = false) := by
    obtain ⟨Q, hcr⟩ := StairField13V3Clean.ern4 FStd.x (StairOpenWiring.entryPlans FStd.x)
    obtain ⟨nR1, hrr⟩ := hcr tStd tStd ⟨⟨FStd, rfl⟩, rfl⟩ u4
    have hb4_eq : b4 = run StairField13V3Clean.ES4 u4 tStd := by simp only [b4]; rw [StairField13V3Clean.ecut4]
    rw [hb4_eq]
    have hrec0 := StairField2V3RecScratch.rec0 _ (StairField2V3EntryPlanR.reach_of_x FStd.x StairField2V3Entry.R1 _ ((StairLoanField7RR.entryReachTransportR_best StairOpenWiring.half760 FStd.x).r1 _ hrr.2))
    obtain ⟨_, _, hcv4⟩ := hrr.1.2
    have hp : ∀ s q, (pullIn s).basis q = s.basis (StairOuterPlacement.fieldPlace q) := fun _ _ => rfl
    refine ⟨fun q hq => by rw [hp]; exact (hcv4 q hq).2, fun q hq1 hq2 => ?_⟩
    have hscr : q ∈ scratchT 87 62 := by
      unfold scratchT
      exact List.mem_filter.mpr ⟨by simp only [List.mem_append] at hq1 ⊢; exact hq1.elim (fun a => Or.inl (Or.inl a)) Or.inr, decide_eq_true hq2⟩
    have hnotfp : StairOuterPlacement.fieldPlace q ∉ Δv 87 := by
      intro hm; simp only [Δv, List.mem_toFinset, List.mem_map] at hm
      obtain ⟨r', hr', eq⟩ := hm
      have : r' = q := by have := congrArg fieldPlaceInv eq; rwa [inv_fieldPlace, inv_fieldPlace] at this
      exact hq2 (this ▸ hr')
    rw [hp]; exact (hrr.1.1.2 (StairOuterPlacement.fieldPlace q) hnotfp).trans (hrec0 q hscr)
  have hp0_pull : StockArchiveBanks.Paired false FStd.x (pullIn a) (pullIn r) (StockRowVector.rows FStd.x p) :=
    ExteriorPorts.pairPull ExteriorPorts.fieldEquiv ExteriorPorts.fieldEquiv.injective ExteriorPorts.fieldFix hpair0
  have hy_b4 : ∀ q ∉ OddStockLockstep.ryWires, (pullIn r).basis q = (pullIn b4).basis q :=
    (OddStockLockstep.pullIn_agreeRY hrel4.1).2
  have hrow87_clean : ∀ q ∈ rowSites 87 ++ StairField2V3Seg.allBC,
      q ∉ StockArchiveBanks.archives ∧ q ∉ OddStockLockstep.ryWires := by
    have hc : (rowSites 87 ++ StairField2V3Seg.allBC).all (fun q =>
        FieldBank86Proof.notArchB1 q && OddStockLockstep.notRY q) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro q hq
    have h1 := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hc q hq)
    exact ⟨FieldBank86Proof.not_mem_archives_of_notArchB1 q h1.1, (OddStockLockstep.notRY_iff q).mp h1.2⟩
  let P_b1 := renameProgram phiSeg87 core425FD ++ TickRanges.tick w 440 ++ ArchiveSeg87.loadP
  let P_stk := checkpointPrimitives.tickForward 425 ++ StairReplay.movedForward w 426 4 ++
    TickRanges.tick w 430 ++ StairReplay.movedForward w 431 9 ++
    (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440)
  let tailSeg := StairReplay.movedForward w 441 9 ++ checkpointPrimitives.orient 450 ++
    renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450) ++ checkpointPrimitives.pack 62
  let E138' := renameProgram (MeasuredCodec5.label F) PackCutTrip.E138
  let pkt85_tail := StairLoan.rebindMany (StairSchedule.exclusiveRoles.drop 14) (OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5)
    (renameProgram (OB5.sig 511) (renameProgram (shifted (Placement5.pi 85)) (PackCutOdd.oddBasePacketTail 14 85)))
  let pkt88 := OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 88 2
  -- 2. Split `mRow0` and run `unpack 87` on `(pullIn a)`, `(pullIn r)`, and `zeroHigh (pullIn r)`!
  let mUnp := mRow0.take (measurementCount (checkpointPrimitives.unpack 87))
  let mAfterUnp := mRow0.drop (measurementCount (checkpointPrimitives.unpack 87))
  let mPb1 := mAfterUnp.take (measurementCount P_b1)
  let mAfterPb1 := mAfterUnp.drop (measurementCount P_b1)
  let mTail := mAfterPb1.take (measurementCount (tailSeg ++ E138' ++ pkt85_tail))
  let mAfterTail := mAfterPb1.drop (measurementCount (tailSeg ++ E138' ++ pkt85_tail))
  let mOten := mAfterTail.take (measurementCount (FieldBank86_1542.oten1542 86 true))
  let m88 := mAfterTail.drop (measurementCount (FieldBank86_1542.oten1542 86 true))
  let m86 := mOten.drop (measurementCount (FieldBank86_1542.fieldHook 86 (StairArchiveNativeCut.enter false)))
  let m87 := (m86.drop (measurementCount (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 true 15 86 1))).drop (measurementCount (FieldBank86_1542.fieldHook 86 (StairArchiveNativeCut.shift false)))
  have hunp_clr : ExteriorPorts.Clear (checkpointPrimitives.unpack 87) := fun q hq u =>
    (hrow87_clean q (List.mem_append_left _ (StairPhysicalPhase.unpack_inside 87 (by decide) q u))).1 hq
  have hp_u0 : StockArchiveBanks.Paired false FStd.x (run (checkpointPrimitives.unpack 87) mUnp (pullIn a)) (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)) (StockRowVector.rows FStd.x p) :=
    hp0_pull.through _ hunp_clr mUnp
  have hlow_u : ∀ q ∈ wires (checkpointPrimitives.unpack 87), q < base 4000 := fun q hq => by
    have hc : (rowSites 87).all (fun z => decide (z < base 4000)) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    exact of_decide_eq_true (List.all_eq_true.mp hc q (StairPhysicalPhase.unpack_inside 87 (by decide) q hq))
  have hdec_z : StairFirstTickV3.Decoded 87 FStd.x p (run (checkpointPrimitives.unpack 87) mUnp (StairField2V3SegSpec.zeroHigh (pullIn r))).basis := by
    have hu_eq : checkpointPrimitives.unpack = StairPhysicalPrimitives.unpack := rfl
    rw [hu_eq]
    exact StairField2V3Decode.decoded_after_unpack 87 (by decide) FStd.x FStd.x_pos FStd.x_lt
      (StairField2V3SegSpec.zeroHigh (pullIn r))
      (fun q hq => by
        have hlt : q < base 4000 := by
          have hc : (futurePayload 87).all (fun z => decide (z < base 4000)) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          exact of_decide_eq_true (List.all_eq_true.mp hc q hq)
        have hnr : q ∉ OddStockLockstep.ryWires := by
          have hc : (futurePayload 87).all OddStockLockstep.notRY = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          exact (OddStockLockstep.notRY_iff q).mp (List.all_eq_true.mp hc q hq)
        simp only [StairField2V3SegSpec.zeroHigh, if_neg (Nat.not_le.mpr hlt)]
        exact (hy_b4 q hnr).trans (hpin4.1 q hq))
      (fun q hq1 hq2 => by
        have hlt : q < base 4000 := by
          have hc : (rowSites 87 ++ StairField2V3Seg.allBC).all (fun z => decide (z < base 4000)) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          exact of_decide_eq_true (List.all_eq_true.mp hc q hq1)
        simp only [StairField2V3SegSpec.zeroHigh, if_neg (Nat.not_le.mpr hlt)]
        exact (hy_b4 q (hrow87_clean q hq1).2).trans (hpin4.2 q hq1 hq2))
      (fun q hq => by simp [StairField2V3SegSpec.zeroHigh, hq]) mUnp
  -- 3. Apply `seg87_bridge` on `(run (checkpointPrimitives.unpack 87) mUnp (StairField2V3SegSpec.zeroHigh (pullIn r)))` and transfer to `(run (checkpointPrimitives.unpack 87) mUnp (pullIn r))` via `low_reduce` (`wires P_b1, P_stk < base 4000`!), then to `(run (checkpointPrimitives.unpack 87) mUnp (pullIn a))` via `hPb1_clr`!
  have hs35_z : ∀ q ∈ seg87S35, (run (checkpointPrimitives.unpack 87) mUnp (StairField2V3SegSpec.zeroHigh (pullIn r))).basis q = false := by
    have hsub : seg87S35.all (fun q => (StairField2V3Decode.ZList 87).contains q) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have hu_eq : checkpointPrimitives.unpack = StairPhysicalPrimitives.unpack := rfl
    obtain ⟨_, _, _, hz, _⟩ := StairField2V3Decode.zlist_zero 87 (by decide) FStd.x FStd.x_pos FStd.x_lt
      (StairField2V3SegSpec.zeroHigh (pullIn r))
      (fun q hq => by
        have hlt : q < base 4000 := by
          have hc : (futurePayload 87).all (fun z => decide (z < base 4000)) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          exact of_decide_eq_true (List.all_eq_true.mp hc q hq)
        have hnr : q ∉ OddStockLockstep.ryWires := by
          have hc : (futurePayload 87).all OddStockLockstep.notRY = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          exact (OddStockLockstep.notRY_iff q).mp (List.all_eq_true.mp hc q hq)
        simp only [StairField2V3SegSpec.zeroHigh, if_neg (Nat.not_le.mpr hlt)]
        exact (hy_b4 q hnr).trans (hpin4.1 q hq))
      (fun q hq1 hq2 => by
        have hlt : q < base 4000 := by
          have hc : (rowSites 87 ++ StairField2V3Seg.allBC).all (fun z => decide (z < base 4000)) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
          exact of_decide_eq_true (List.all_eq_true.mp hc q hq1)
        simp only [StairField2V3SegSpec.zeroHigh, if_neg (Nat.not_le.mpr hlt)]
        exact (hy_b4 q (hrow87_clean q hq1).2).trans (hpin4.2 q hq1 hq2)) mUnp
    intro q hq; rw [hu_eq]
    exact hz q (List.contains_iff_mem.mp (List.all_eq_true.mp hsub q hq))
  have hbr_z := seg87_bridge FStd.x good (run (checkpointPrimitives.unpack 87) mUnp (StairField2V3SegSpec.zeroHigh (pullIn r))) mPb1 [] hdec_z hs35_z
  have hred_u := StairField2V3SegSpec.low_reduce (checkpointPrimitives.unpack 87) hlow_u mUnp (pullIn r)
  have hlow_agree : ∀ q, q < base 4000 → (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)).basis q = (run (checkpointPrimitives.unpack 87) mUnp (StairField2V3SegSpec.zeroHigh (pullIn r))).basis q := hred_u.2.1
  have hloc_b1 := Arithmetic.run_local_increment P_b1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)) (run (checkpointPrimitives.unpack 87) mUnp (StairField2V3SegSpec.zeroHigh (pullIn r))) mPb1 (fun q hq => hlow_agree q (seg87_wires_low.1 q hq))
  have hloc_stk := Arithmetic.run_local_increment P_stk (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)) (run (checkpointPrimitives.unpack 87) mUnp (StairField2V3SegSpec.zeroHigh (pullIn r))) [] (fun q hq => hlow_agree q (seg87_wires_low.2.2 q hq))
  have hPb1_clr : ExteriorPorts.Clear P_b1 := by
    intro q hq u; simp only [P_b1, wires_append, Finset.mem_union] at u
    rcases u with (u | u) | u
    · rw [renameProgram_support] at u; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp u
      have hc : coreDomList.all (fun a' => FieldBank86Proof.notArchB1 (phiSeg87 a')) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact FieldBank86Proof.not_mem_archives_of_notArchB1 _ (List.all_eq_true.mp hc z (List.mem_toFinset.mp (coreCutD_scope.1 hz))) hq
    · have hc : (W.compactSkywalkTickLayout w 440).wires.all FieldBank86Proof.notArchB1 = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact FieldBank86Proof.not_mem_archives_of_notArchB1 q (List.all_eq_true.mp hc q (List.mem_toFinset.mp ((TickRanges.tick_support w 440 (by decide) (StairPhysicalPrimitives.midSegmentMap_pool_nodup 87 (by decide))).trans (W.repairedTick_support w 440 (by decide) (StairPhysicalPrimitives.midSegmentMap_pool_nodup 87 (by decide))) u))) hq
    · have hc : ArchiveSeg87.rawPortsList.all FieldBank86Proof.notArchB1 = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact FieldBank86Proof.not_mem_archives_of_notArchB1 q (List.all_eq_true.mp hc q (List.mem_toFinset.mp (ArchiveSeg87.load_cover u))) hq
  have hPstk_clr : ExteriorPorts.Clear P_stk := by
    intro q hq u; apply ExteriorDivPieces.preOddCutUFree q hq
    have hu2 : q ∈ wires (StairSchedule.forwardSegment StairConcreteAssembly.checkpointPrimitives 87 62 425 450) := by
      have hseg := PackCutShape.forwardSegment_row 87 62 425 450 85 (by decide) (by decide) (by decide) (by decide) (by decide)
      have hm19 : StairReplay.movedForward w 431 19 = StairReplay.movedForward w 431 9 ++
          (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440) ++ StairReplay.movedForward w 441 9 := by
        have s1 := PackCutShape.movedForward_add w 431 9 10
        rw [show 9 + 10 = 19 from rfl, show 431 + 9 = 440 from rfl] at s1
        have s2 := PackCutShape.movedForward_add w 440 1 9
        rw [show 1 + 9 = 10 from rfl, show 440 + 1 = 441 from rfl] at s2
        rw [s1, s2, show StairReplay.movedForward w 440 1 = TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440 by simp only [StairReplay.movedForward, List.append_nil], ← List.append_assoc]
      rw [hseg]
      simp only [show StairPhysicalPrimitives.segmentOf (425 + 1) = 87 by decide,
        show 5 * 85 = 425 from rfl, show 425 + 5 = 430 from rfl, show 430 - 426 = 4 from rfl,
        show 430 + 1 = 431 from rfl, show 450 - 430 - 1 = 19 from rfl, show StairPhysicalPrimitives.midSegmentMap 87 = w from rfl, hm19]
      simp only [P_stk, wires_append, Finset.mem_union] at u ⊢
      rcases u with (((u | u) | u) | u) | (u | u)
      all_goals simp only [u, true_or, or_true]
    have hpre_free := ExteriorDivPieces.preOddFree q hq
    exfalso; apply hpre_free
    have hcp : StairField13V3Clean.cp = StairConcreteAssembly.checkpointPrimitives := rfl
    simp only [ExteriorDivPieces.preOdd, ExteriorDivPieces.rawTailOdd, hcp, wires_append, Finset.mem_union]
    left; rw [renameProgram_support]; refine Finset.mem_image.mpr ⟨q, ?_, fieldEquiv_arch q hq⟩
    simp only [wires_append, Finset.mem_union, hu2, true_or, or_true]
  have hloc_x := Arithmetic.run_local_increment P_b1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn a)) (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)) mPb1 (fun q hq => hp_u0.equality.2 q (fun ha => hPb1_clr q ha hq))
  have hbank86_low : ∀ i : Fin 16, bank86Port i < base 4000 := by
    have hc : bank86List.all (fun z => decide (z < base 4000)) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro i; exact of_decide_eq_true (List.all_eq_true.mp hc _ (List.mem_toFinset.mp ((bank86_mem_iff _).mpr ⟨i, rfl⟩)))
  have hx1_y1_ph : (run P_b1 mPb1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn a))).phase = (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r))).phase :=
    phase_chain_eq hloc_x.1 (hloc_b1.1.trans (congrArg (· ^^ (run (checkpointPrimitives.unpack 87) mUnp (StairField2V3SegSpec.zeroHigh (pullIn r))).phase) hbr_z.1)) hloc_stk.1 hp_u0.equality.1
  have hx1_y1_off : ∀ q ∉ StockArchiveBanks.archives, q ∉ bank86 → (run P_b1 mPb1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn a))).basis q = (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r))).basis q := by
    intro q hna hn86
    have hy_eq : (run P_b1 mPb1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn r))).basis q = (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r))).basis q := by
      by_cases hlt : q < base 4000
      · have h1 : (run P_b1 mPb1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn r))).basis q = (run P_b1 mPb1 (run (checkpointPrimitives.unpack 87) mUnp (StairField2V3SegSpec.zeroHigh (pullIn r)))).basis q := by
          by_cases hw : q ∈ wires P_b1; exact hloc_b1.2 q hw
          rw [run_preserves_outside _ mPb1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)) q hw, run_preserves_outside _ mPb1 (run (checkpointPrimitives.unpack 87) mUnp (StairField2V3SegSpec.zeroHigh (pullIn r))) q hw]; exact hlow_agree q hlt
        have h2 : (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r))).basis q = (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (StairField2V3SegSpec.zeroHigh (pullIn r)))).basis q := by
          by_cases hw : q ∈ wires P_stk; exact hloc_stk.2 q hw
          rw [run_preserves_outside _ [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)) q hw, run_preserves_outside _ [] (run (checkpointPrimitives.unpack 87) mUnp (StairField2V3SegSpec.zeroHigh (pullIn r))) q hw]; exact hlow_agree q hlt
        rw [h1, h2]; exact hbr_z.2.1 q hn86
      · rw [run_preserves_outside _ mPb1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)) q (fun u => hlt (seg87_wires_low.1 q u)),
            run_preserves_outside _ [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)) q (fun u => hlt (seg87_wires_low.2.2 q u))]
    have hx_eq : (run P_b1 mPb1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn a))).basis q = (run P_b1 mPb1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn r))).basis q := by
      by_cases hw : q ∈ wires P_b1; exact hloc_x.2 q hw
      rw [run_preserves_outside _ mPb1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn a)) q hw, run_preserves_outside _ mPb1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)) q hw]; exact hp_u0.equality.2 q hna
    exact hx_eq.trans hy_eq
  have hx1_86 : ∀ i : Fin 16, (run P_b1 mPb1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn a))).basis (bank86Port i) =
      (get (ArchivePortAction.code true) i.val).testBit (TailB1Bank86.row86 FStd.x) := by
    intro i
    have hna : bank86Port i ∉ StockArchiveBanks.archives := (bank86_disj _ (List.mem_toFinset.mp (bank86Port_mem i))).1
    have h1 : (run P_b1 mPb1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn a))).basis (bank86Port i) = (run P_b1 mPb1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn r))).basis (bank86Port i) := by
      by_cases hw : bank86Port i ∈ wires P_b1; exact hloc_x.2 _ hw
      rw [run_preserves_outside _ mPb1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn a)) _ hw, run_preserves_outside _ mPb1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)) _ hw]; exact hp_u0.equality.2 _ hna
    have h2 : (run P_b1 mPb1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn r))).basis (bank86Port i) = (run P_b1 mPb1 (run (checkpointPrimitives.unpack 87) mUnp (StairField2V3SegSpec.zeroHigh (pullIn r)))).basis (bank86Port i) := by
      by_cases hw : bank86Port i ∈ wires P_b1; exact hloc_b1.2 _ hw
      rw [run_preserves_outside _ mPb1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)) _ hw, run_preserves_outside _ mPb1 (run (checkpointPrimitives.unpack 87) mUnp (StairField2V3SegSpec.zeroHigh (pullIn r))) _ hw]; exact hlow_agree _ (hbank86_low i)
    exact (h1.trans h2).trans (hbr_z.2.2.2.2.1 i)
  have hy1_86 : ∀ i : Fin 16, (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r))).basis (bank86Port i) =
      (get (StairArchiveNativeCut.canonical true true) i.val).testBit (TailB1Bank86.row86 FStd.x) := by
    intro i
    have h2 : (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r))).basis (bank86Port i) = (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (StairField2V3SegSpec.zeroHigh (pullIn r)))).basis (bank86Port i) := by
      by_cases hw : bank86Port i ∈ wires P_stk; exact hloc_stk.2 _ hw
      rw [run_preserves_outside _ [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)) _ hw, run_preserves_outside _ [] (run (checkpointPrimitives.unpack 87) mUnp (StairField2V3SegSpec.zeroHigh (pullIn r))) _ hw]; exact hlow_agree _ (hbank86_low i)
    exact h2.trans (hbr_z.2.2.2.2.2.1 i)
  have hp_x1y1 := paired_mask_build false FStd.x (StockRowVector.rows FStd.x p) P_b1 P_stk mPb1 [] _ _ hp_u0 hPb1_clr hPstk_clr hx1_y1_ph hx1_y1_off
  -- 4. Run `tailSeg ++ E138' ++ pkt85_tail` identically on `(run P_b1 mPb1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn a)))` and `(run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)))` (avoids `archives` and `bank86`!):
  have htail_clr : ExteriorPorts.Clear (tailSeg ++ E138' ++ pkt85_tail) := by
    intro q hq u; apply ExteriorDivPieces.preOddCutUFree q hq
    have hm19 : StairReplay.movedForward w 431 19 = StairReplay.movedForward w 431 9 ++
        (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440) ++ StairReplay.movedForward w 441 9 := by
      have s1 := PackCutShape.movedForward_add w 431 9 10
      rw [show 9 + 10 = 19 from rfl, show 431 + 9 = 440 from rfl] at s1
      have s2 := PackCutShape.movedForward_add w 440 1 9
      rw [show 1 + 9 = 10 from rfl, show 440 + 1 = 441 from rfl] at s2
      rw [s1, s2, show StairReplay.movedForward w 440 1 = TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440 by simp only [StairReplay.movedForward, List.append_nil], ← List.append_assoc]
    have hmem_row : q ∈ wires (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4) := by
      simp only [PackCutOdd.cutRowOdd, tailSeg, E138', pkt85_tail, F, w, show StairPhysicalPrimitives.segmentOf (425 + 1) = 87 by decide,
        show 5 * 85 = 425 from rfl, show 425 + 5 = 430 from rfl, show 430 - 426 = 4 from rfl, show 430 + 1 = 431 from rfl,
        show 450 - 430 - 1 = 19 from rfl, hm19, PackCutShape.rebindMany_append, wires_append, Finset.mem_union] at u ⊢
      repeat' (rcases u with u | u)
      all_goals simp only [Finset.mem_union, u, true_or, or_true]
    simp only [ExteriorDivPieces.preOddCutU, ExteriorDivPieces.rawTailOddCut, Six505.rename_append, wires_append, Finset.mem_union]
    left; rw [renameProgram_support]; exact Finset.mem_image.mpr ⟨q, hmem_row, fieldEquiv_arch q hq⟩
  have htail_86 : avoids (tailSeg ++ E138' ++ pkt85_tail) bank86 := fun q hq u => by
    apply bank86_clear_tail_div q hq
    simp only [tailSeg, E138', pkt85_tail, F, w, show StairPhysicalPrimitives.segmentOf 426 = 87 by decide, show (5 : Nat) * 85 = 425 from rfl, wires_append, Finset.mem_union] at u ⊢
    repeat' (rcases u with u | u)
    all_goals simp only [Finset.mem_union, u, true_or, or_true]
  have hp_pre86_22 := paired_mask_through (tailSeg ++ E138' ++ pkt85_tail) mTail hp_x1y1 htail_clr htail_86
  have hx_pre86_86 : ∀ i : Fin 16, (run (tailSeg ++ E138' ++ pkt85_tail) mTail (run P_b1 mPb1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn a)))).basis (bank86Port i) =
      (get (ArchivePortAction.code true) i.val).testBit (TailB1Bank86.row86 FStd.x) := fun i =>
    (run_preserves_outside _ mTail (run P_b1 mPb1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn a))) _ (htail_86 _ (bank86Port_mem i))).trans (hx1_86 i)
  have hy_pre86_86 : ∀ i : Fin 16, (run (tailSeg ++ E138' ++ pkt85_tail) mTail (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)))).basis (bank86Port i) =
      (get (StairArchiveNativeCut.canonical true true) i.val).testBit (TailB1Bank86.row86 FStd.x) := fun i =>
    (run_preserves_outside _ mTail (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r))) _ (htail_86 _ (bank86Port_mem i))).trans (hy1_86 i)
  -- 5. Commute `E138'` in stock `cutRowOdd 87 62 ...` and pin `(run (tailSeg ++ E138' ++ pkt85_tail) mTail (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r))))` via `OddStockLockstep.div_cut5_field86_pin`!
  have hE138_disj_mid : Disjoint (wires E138') (wires (StairReplay.movedForward w 431 9 ++
      (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440) ++ tailSeg)) := by
    apply Finset.disjoint_left.mpr; intro q hq1 hq2
    dsimp only [E138'] at hq1; rw [renameProgram_support] at hq1; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq1
    have hlt : i ∈ Finset.range 10 := Finset.mem_range.mpr (of_decide_eq_true (StairWireCheck.allSites_sound (fun w => decide (w < 10)) PackCutTrip.E138 (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) i hi))
    have hmem : MeasuredCodec5.label F i ∈ (Finset.range 10).image (MeasuredCodec5.label F) := Finset.mem_image.mpr ⟨i, hlt, rfl⟩
    have hm19 : StairReplay.movedForward w 431 19 = StairReplay.movedForward w 431 9 ++
        (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440) ++ StairReplay.movedForward w 441 9 := by
      have s1 := PackCutShape.movedForward_add w 431 9 10
      rw [show 9 + 10 = 19 from rfl, show 431 + 9 = 440 from rfl] at s1
      have s2 := PackCutShape.movedForward_add w 440 1 9
      rw [show 1 + 9 = 10 from rfl, show 440 + 1 = 441 from rfl] at s2
      rw [s1, s2, show StairReplay.movedForward w 440 1 = TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440 by simp only [StairReplay.movedForward, List.append_nil], ← List.append_assoc]
    have hdis := PackCutRows.hdisj1 (MeasuredCodec5.label F i) hmem
    apply hdis; simp only [w, show StairPhysicalPrimitives.segmentOf (425 + 1) = 87 by decide,
      show 5 * 85 + 5 + 1 = 431 from rfl, show 450 - (5 * 85 + 5) - 1 = 19 from rfl,
      hm19, tailSeg, wires_append, Finset.mem_union] at hq2 ⊢
    repeat' (rcases hq2 with hq2 | hq2)
    all_goals simp only [Finset.mem_union, hq2, true_or, or_true]
  let mTail1 := mTail.take (measurementCount tailSeg)
  let mTail2 := (mTail.drop (measurementCount tailSeg)).take (measurementCount E138')
  let mTail3 := mTail.drop (measurementCount (tailSeg ++ E138'))
  let mStockPre := FlagEntry.pfx (measurementCount (checkpointPrimitives.unpack 87)) mUnp ++
    (FlagEntry.pfx (measurementCount (checkpointPrimitives.tickForward 425 ++ StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430)) [] ++
     (FlagEntry.pfx (measurementCount E138') mTail2 ++
      (FlagEntry.pfx (measurementCount (StairReplay.movedForward w 431 9 ++ (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440))) [] ++
       (FlagEntry.pfx (measurementCount tailSeg) mTail1 ++ mTail3))))
  let nRow0 := FlagEntry.pfx (measurementCount (PackCutOdd.cutRowOdd 87 62 425 450 14 85 0)) mStockPre ++
    (FlagEntry.pfx (measurementCount (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 86 1)) m86 ++ (FlagEntry.pfx (measurementCount (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 87 1)) m87 ++ m88))
  have hy_pre86_eq : (run (tailSeg ++ E138' ++ pkt85_tail) mTail (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)))) = run (PackCutOdd.cutRowOdd 87 62 425 450 14 85 0) mStockPre (pullIn r) := by
    have hm19 : StairReplay.movedForward w 431 19 = StairReplay.movedForward w 431 9 ++
        (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440) ++ StairReplay.movedForward w 441 9 := by
      have s1 := PackCutShape.movedForward_add w 431 9 10
      rw [show 9 + 10 = 19 from rfl, show 431 + 9 = 440 from rfl] at s1
      have s2 := PackCutShape.movedForward_add w 440 1 9
      rw [show 1 + 9 = 10 from rfl, show 440 + 1 = 441 from rfl] at s2
      rw [s1, s2, show StairReplay.movedForward w 440 1 = TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440 by simp only [StairReplay.movedForward, List.append_nil], ← List.append_assoc]
    have hshp : PackCutOdd.cutRowOdd 87 62 425 450 14 85 0 =
        checkpointPrimitives.unpack 87 ++
        ((checkpointPrimitives.tickForward 425 ++ StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430) ++
         (E138' ++ ((StairReplay.movedForward w 431 9 ++ (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440)) ++
          (tailSeg ++ pkt85_tail)))) := by
      have hp0 : OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 1 = OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5 := rfl
      have hreb_nil : ∀ a b, StairLoan.rebindMany a b [] = [] := fun a b => by induction a generalizing b with | nil => simp [StairLoan.rebindMany] | cons _ _ ih => cases b <;> simp [StairLoan.rebindMany, StairLoanField7Transport.rename_nil, ih]
      simp only [PackCutOdd.cutRowOdd, OddFullPass.P1LifeLoan.groups, PacketSequence.program,
        ↓reduceIte, List.nil_append, List.append_nil, tailSeg, E138', pkt85_tail, F, w, hp0,
        show StairPhysicalPrimitives.segmentOf (425 + 1) = 87 by decide,
        show 5 * 85 = 425 from rfl, show 425 + 5 = 430 from rfl, show 430 - 426 = 4 from rfl,
        show 430 + 1 = 431 from rfl, show 450 - 430 - 1 = 19 from rfl, hm19,
        Six505.rename_append, StairLoanField7Transport.rename_nil, PackCutShape.rebindMany_append, hreb_nil, List.append_assoc]
    have hcomm := run_commute_disj E138' (StairReplay.movedForward w 431 9 ++
      (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440) ++ tailSeg) hE138_disj_mid mTail2
      (FlagEntry.pfx (measurementCount (StairReplay.movedForward w 431 9 ++ (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440))) [] ++ mTail1)
      (run (checkpointPrimitives.tickForward 425 ++ StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430) [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)))
    dsimp only [mStockPre]
    rw [hshp, Stair44PointSecond.joinRecords, Stair44PointSecond.joinRecords,
        Stair44PointSecond.joinRecords, Stair44PointSecond.joinRecords, Stair44PointSecond.joinRecords]
    have hpre_split : (run (tailSeg ++ E138' ++ pkt85_tail) mTail (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)))) = run pkt85_tail mTail3 (run E138' mTail2 (run tailSeg mTail1 (run (StairReplay.movedForward w 431 9 ++ (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440)) [] (run (checkpointPrimitives.tickForward 425 ++ StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430) [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)))))) := by
      have hst : run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)) = run (StairReplay.movedForward w 431 9 ++ (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440)) [] (run (checkpointPrimitives.tickForward 425 ++ StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430) [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r))) := by
        have hps : P_stk = (checkpointPrimitives.tickForward 425 ++ StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430) ++ (StairReplay.movedForward w 431 9 ++ (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440)) := by
          simp only [P_stk, List.append_assoc]
        rw [hps, run_append, run_take, List.drop_nil]
      have ht : run (tailSeg ++ E138' ++ pkt85_tail) mTail (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r))) = run pkt85_tail mTail3 (run E138' mTail2 (run tailSeg mTail1 (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r))))) := by
        rw [List.append_assoc, run_append, run_append]
        simp only [mTail1, mTail2, mTail3, measurementCount_append, List.drop_drop, run_take]
      simpa only [hst] using ht
    rw [hpre_split]
    change run pkt85_tail mTail3 (run E138' mTail2 (run tailSeg mTail1 (run (StairReplay.movedForward w 431 9 ++ (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440)) [] (run (checkpointPrimitives.tickForward 425 ++ StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430) [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)))))) =
      run pkt85_tail mTail3 (run tailSeg mTail1 (run (StairReplay.movedForward w 431 9 ++ (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440)) [] (run E138' mTail2 (run (checkpointPrimitives.tickForward 425 ++ StairReplay.movedForward w 426 4 ++ TickRanges.tick w 430) [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r))))))
    apply congrArg (run pkt85_tail mTail3)
    rw [← Stair44PointSecond.joinRecords (StairReplay.movedForward w 431 9 ++ (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440)) tailSeg [] mTail1,
        ← Stair44PointSecond.joinRecords (StairReplay.movedForward w 431 9 ++ (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440)) tailSeg [] mTail1]
    exact hcomm.symm
  -- Now use `OddStockLockstep.div_cut5_field86_pin` on `r` (at cut 4) to get `CutFrame 86, 87, 88` matching `(run (tailSeg ++ E138' ++ pkt85_tail) mTail (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r))))`, `run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 86 1) m86 (run (tailSeg ++ E138' ++ pkt85_tail) mTail (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r))))`, `run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 86 1) m86 (run (tailSeg ++ E138' ++ pkt85_tail) mTail (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)))))` on all 121 `fieldPort86` wires!
  obtain ⟨origin, ctx, en, tr, X86, Y86, s86, X87, Y87, s87, X88, Y88, s88, hcf86, hcf87, hcf88,
      hag86, hag87, hag88, htag86, htag87, htag88, hd15_86, hd15_87⟩ :=
    OddStockLockstep.div_cut5_field86_pin FStd u4 r hrel4 mStockPre m86 m87
  rw [← hy_pre86_eq] at hag86 hag87 hag88 htag86 htag87 htag88 hd15_86 hd15_87
  have hbef : FieldBank86_1542.frameB 86 (TailB1Bank86.row86 FStd.x) (StairArchiveNativeCut.canonical true true) (run (tailSeg ++ E138' ++ pkt85_tail) mTail (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)))) :=
    bcols_86 ▸ frame86_of_cut 86 FStd.x (TailB1Bank86.row86 FStd.x) hbr_z.2.2.1 origin ctx tr hbr_z.2.2.2.1 X86 Y86 s86 (run (tailSeg ++ E138' ++ pkt85_tail) mTail (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)))) hcf86 htag86
      (fun q hq hne => hag86 _ (field86_disj_all q hq hne).2.1 (field86_disj_all q hq hne).1 (field86_disj_all q hq hne).2.2)
  have hmid : FieldBank86_1542.frameB 86 (TailB1Bank86.row86 FStd.x) StairArchiveNativeCut.middle (run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 true 15 86 1) m86 (run (tailSeg ++ E138' ++ pkt85_tail) mTail (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r))))) := by
    rw [hd15_86]
    exact bcols_87 ▸ frame86_of_cut 87 FStd.x (TailB1Bank86.row86 FStd.x) hbr_z.2.2.1 origin ctx tr hbr_z.2.2.2.1 X87 Y87 s87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 86 1) m86 (run (tailSeg ++ E138' ++ pkt85_tail) mTail (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r))))) hcf87 htag87
      (fun q hq hne => hag87 _ (field86_disj_all q hq hne).2.1 (field86_disj_all q hq hne).1 (field86_disj_all q hq hne).2.2)
  have haft : FieldBank86_1542.frameB 86 (TailB1Bank86.row86 FStd.x) (StairArchiveNativeCut.canonical false false) (run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 true 15 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 true 15 86 1) m86 (run (tailSeg ++ E138' ++ pkt85_tail) mTail (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)))))) := by
    rw [hd15_87]
    exact bcols_88 ▸ frame86_of_cut 88 FStd.x (TailB1Bank86.row86 FStd.x) hbr_z.2.2.1 origin ctx tr hbr_z.2.2.2.1 X88 Y88 s88 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 86 1) m86 (run (tailSeg ++ E138' ++ pkt85_tail) mTail (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)))))) hcf88 htag88
      (fun q hq hne => hag88 _ (field86_disj_all q hq hne).2.1 (field86_disj_all q hq hne).1 (field86_disj_all q hq hne).2.2)
  -- 6. Apply `oten86_paired_step true`, rewrite `d = 15 == d = 14`, then `pkt88`, then push back through `fieldEquiv`!
  have hot := oten86_paired_step true FStd.x (TailB1Bank86.row86 FStd.x) hbr_z.2.2.1 hbr_z.2.2.2.1
    (StockRowVector.rows FStd.x p) (run (tailSeg ++ E138' ++ pkt85_tail) mTail (run P_b1 mPb1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn a)))) (run (tailSeg ++ E138' ++ pkt85_tail) mTail (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)))) mOten hp_pre86_22 hx_pre86_86 hy_pre86_86 hbef hmid haft
  have hpair_aft : Paired86 false FStd.x (run (FieldBank86_1542.oten1542 86 true) mOten (run (tailSeg ++ E138' ++ pkt85_tail) mTail (run P_b1 mPb1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn a)))))
      (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 86 1) m86 (run (tailSeg ++ E138' ++ pkt85_tail) mTail (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)))))) (StockRowVector.rows FStd.x p) := by
    rw [← hd15_87]
    exact paired86_of_port hot.1 hbr_z.2.2.1 hbr_z.2.2.2.1 hot.2.1 hot.2.2 rfl
  have hpkt88_clr : ExteriorPorts.Clear pkt88 := fun q hq u => by
    apply ExteriorDivPieces.preOddCutUFree q hq
    have hsp : PackCutOdd.cutRowOdd 87 62 425 450 14 85 4 =
        PackCutOdd.cutRowOdd 87 62 425 450 14 85 0 ++ (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 86 1) ++ (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 87 1) ++ pkt88 := by
      have hp1 : OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 1 := rfl
      have hp2 : OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group true 14 86 1 := rfl
      have hp3 : OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group true 14 87 1 := rfl
      have hp4 : OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group true 14 88 2 := rfl
      have hreb_nil : ∀ a b, StairLoan.rebindMany a b [] = [] := fun a b => by induction a generalizing b with | nil => simp [StairLoan.rebindMany] | cons _ _ ih => cases b <;> simp [StairLoan.rebindMany, StairLoanField7Transport.rename_nil, ih]
      simp only [PackCutOdd.cutRowOdd, pkt88, OddFullPass.P1LifeLoan.hostedGroup,
        OddFullPass.P1LifeLoan.placedGroups, OddFullPass.P1LifeLoan.groups, PacketSequence.program,
        ↓reduceIte, List.nil_append, List.append_nil,
        ← hp1, ← hp2, ← hp3, ← hp4, Six505.rename_append, StairLoanField7Transport.rename_nil, PackCutShape.rebindMany_append, hreb_nil, List.append_assoc]
    simp only [ExteriorDivPieces.preOddCutU, ExteriorDivPieces.rawTailOddCut, Six505.rename_append, wires_append, Finset.mem_union]
    left; rw [renameProgram_support]
    exact Finset.mem_image.mpr ⟨q, by rw [hsp]; simp [wires_append, u], fieldEquiv_arch q hq⟩
  have hpkt88_86 : avoids pkt88 bank86 := fun q hq u => by
    apply bank86_clear_tail_div q hq; simp [pkt88, wires_append, u]
  have hpair_end := hpair_aft.through pkt88 hpkt88_clr hpkt88_86 m88
  refine ⟨nRow0, ?_⟩
  apply TailB1WalkEndpoints.pair86_unpull ExteriorPorts.fieldEquiv ExteriorPorts.fieldFix (fun q hq => (bank86_fixed q hq).2.1)
  rw [run_rename _ ExteriorPorts.fieldEquiv.injective, run_rename _ ExteriorPorts.fieldEquiv.injective]
  have hcut_b1_sh : cutRow0_B1 = checkpointPrimitives.unpack 87 ++ (P_b1 ++ ((tailSeg ++ E138' ++ pkt85_tail) ++
      (FieldBank86_1542.oten1542 86 true ++ pkt88))) := by
    simp only [cutRow0_B1, P_b1, tailSeg, E138', pkt85_tail, pkt88, F, w, show StairPhysicalPrimitives.segmentOf 426 = 87 by decide, show (5 : Nat) * 85 = 425 from rfl, List.append_assoc]
  have hcut_stk_sh : PackCutOdd.cutRowOdd 87 62 425 450 14 85 4 =
      PackCutOdd.cutRowOdd 87 62 425 450 14 85 0 ++ ((OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 86 1) ++ ((OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 87 1) ++ pkt88)) := by
    have hp1 : OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 1 := rfl
    have hp2 : OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group true 14 86 1 := rfl
    have hp3 : OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group true 14 87 1 := rfl
    have hp4 : OddFullPass.P1LifeLoan.hostPlan1542.group true 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group true 14 88 2 := rfl
    have hreb_nil : ∀ a b, StairLoan.rebindMany a b [] = [] := fun a b => by
      induction a generalizing b with
      | nil => simp [StairLoan.rebindMany]
      | cons _ _ ih => cases b <;> simp [StairLoan.rebindMany, StairLoanField7Transport.rename_nil, ih]
    simp only [PackCutOdd.cutRowOdd, pkt88, OddFullPass.P1LifeLoan.hostedGroup,
      OddFullPass.P1LifeLoan.placedGroups, OddFullPass.P1LifeLoan.groups, PacketSequence.program,
      ↓reduceIte, List.nil_append, List.append_nil,
      ← hp1, ← hp2, ← hp3, ← hp4, Six505.rename_append, StairLoanField7Transport.rename_nil, PackCutShape.rebindMany_append, hreb_nil, List.append_assoc]
  have hrun_b1 : run cutRow0_B1 mRow0 (pullIn a) = run pkt88 m88 (run (FieldBank86_1542.oten1542 86 true) mOten (run (tailSeg ++ E138' ++ pkt85_tail) mTail (run P_b1 mPb1 (run (checkpointPrimitives.unpack 87) mUnp (pullIn a))))) := by
    rw [hcut_b1_sh, run_append, run_append, run_append, run_append]

  have hrun_stk : run (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4) nRow0 (pullIn r) =
      run pkt88 m88 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 86 1) m86 (run (tailSeg ++ E138' ++ pkt85_tail) mTail (run P_stk [] (run (checkpointPrimitives.unpack 87) mUnp (pullIn r)))))) := by
    dsimp only [nRow0]; rw [hcut_stk_sh, Stair44PointSecond.joinRecords, Stair44PointSecond.joinRecords,
        Stair44PointSecond.joinRecords, ← hy_pre86_eq]
  change Paired86 false FStd.x (run cutRow0_B1 mRow0 (pullIn a)) (run (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4) nRow0 (pullIn r)) _
  rwa [hrun_b1, hrun_stk]

/-- Row-0 Multiplication Step: discharges `bank86` (`Paired86 false F.x` -> `Paired false F.x`),
    comparing `renameProgram fieldEquiv cutRow0Pk_B1` against
    `renameProgram fieldEquiv (PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4)`. -/
theorem cutRow0_mul_step (k : Nat) {s t : State} (F : ExitFrame k s)
    (hag : OddStockLockstep.AgreeOutsideR t s)
    (hval : regValue OddStockLockstep.fieldR t.basis = P1Life.oddWord (F.Y / 2))
    (a r : State) (uLead mRow0 : List Bool)
    (hr_eq : r = run (StairField2V3Replay.exitReferenceOpening ++
        (StairSchedule.paritySetup ++ WindowExitPieces.beforeParityOddNC ++ StairSchedule.paritySetup ++
          (StairSchedule.hostedX ++ WindowParityCaller.signWin ++
            renameProgram ExteriorPorts.fieldEquiv
              (StairSchedule.reverseLast StairConcreteAssembly.checkpointPrimitives ++
                PackCutOddExit.cutRowOddPk 22 12 490 500 42 98 1 ++
                PackCutOddExit.cutRowOddPk 32 22 480 490 37 96 1 ++
                PackCutOddExit.cutRowOddPk 47 32 465 480 31 93 2 ++
                PackCutOddExit.cutRowOddPk 62 47 450 465 23 90 2)))) uLead t)
    (hpair86 : Paired86 false F.x a r (StockRowVector.rows F.x p)) :
    ∃ nRow0, StockArchiveBanks.Paired false F.x
      (run (renameProgram ExteriorPorts.fieldEquiv cutRow0Pk_B1) mRow0 a)
      (run (renameProgram ExteriorPorts.fieldEquiv (PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4)) nRow0 r)
      (StockRowVector.rows F.x p) := by
  have good : StairPacket.WideReference.Bounds F.x p := StockWalkEndpoints.bounds F.x F.x_pos F.x_lt
  let w := StairPhysicalPrimitives.midSegmentMap 87
  let Fh := History5.historyMap w 425
  let ah0 := PackCutOddExit.AhOdd 14 85 0
  let headMid := PackCutExitRows.headX 62 450 ++ StairReplay.movedReverse w 441 9
  let D26' := renameProgram (MeasuredCodec5.label Fh) PackCutExit.D26
  let R_b1 := ArchiveSeg87.restoreP ++ W.ReverseCarry.compactReceiverTick w 440 ++ renameProgram phiSeg87 core425RD
  let R_stk := Rolling1588.Integer.unpackFirst w true 440 ++ W.ReverseCarry.compactReceiverTick w 440 ++
    StairReplay.movedReverse w 431 9 ++ W.ReverseCarry.compactReceiverTick w 430 ++
    StairReplay.movedReverse w 426 4 ++ checkpointPrimitives.tickReverse 425
  let P_b1 := renameProgram phiSeg87 core425FD ++ TickRanges.tick w 440 ++ ArchiveSeg87.loadP
  let P_stk := checkpointPrimitives.tickForward 425 ++ StairReplay.movedForward w 426 4 ++
    TickRanges.tick w 430 ++ StairReplay.movedForward w 431 9 ++
    (TickRanges.tick w 440 ++ Rolling1588.Integer.packFirst w true 440)
  -- 1. Pull back `a, r` via `fieldEquiv` and split `mRow0`:
  have hp86_0 : Paired86 false F.x (pullIn a) (pullIn r) (StockRowVector.rows F.x p) :=
    TailB1WalkEndpoints.pair86_pull ExteriorPorts.fieldEquiv ExteriorPorts.fieldFix (fun q hq => (bank86_fixed q hq).2.1) hpair86
  let m88 := mRow0.take (measurementCount (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2))
  let mAfter88 := mRow0.drop (measurementCount (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2))
  let mOten := mAfter88.take (measurementCount (FieldBank86_1542.oten1542 86 false))
  let mAfterOten := mAfter88.drop (measurementCount (FieldBank86_1542.oten1542 86 false))
  let mAhHead := mAfterOten.take (measurementCount (ah0 ++ headMid))
  let mAfterHead := mAfterOten.drop (measurementCount (ah0 ++ headMid))
  let mRest440 := mAfterHead.take (measurementCount (ArchiveSeg87.restoreP ++ W.ReverseCarry.compactReceiverTick w 440))
  let mAfter440 := mAfterHead.drop (measurementCount (ArchiveSeg87.restoreP ++ W.ReverseCarry.compactReceiverTick w 440))
  let mD26 := mAfter440.take (measurementCount D26')
  let mAfterD26 := mAfter440.drop (measurementCount D26')
  let mCoreR := mAfterD26.take (measurementCount (renameProgram phiSeg87 core425RD))
  let mPack := mAfterD26.drop (measurementCount (renameProgram phiSeg87 core425RD))
  let m87 := mOten.drop (measurementCount (FieldBank86_1542.fieldHook 86 (StairArchiveNativeCut.enter true)))
  let m86 := (m87.drop (measurementCount (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 87 1))).drop (measurementCount (FieldBank86_1542.fieldHook 86 (StairArchiveNativeCut.shift true)))
  -- 2. Extract cut-19 `OddRel` via `stockOddMul_cut19_rel`, pin `r` via `OddStockLockstep.mul_cut19_field86_pin`, run `(OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2)`, then `oten86_paired_step false`!
  have hcut19 : ∃ u19, OddStockLockstep.OddRel P1Life.oddWord P1Life.oddWord r (run (StairField13V3.cut (StairField13V3Clean.xps k) 19) u19 s) := by
    rw [hr_eq]
    have hsh19 : StairField2V3Replay.exitReferenceOpening ++
        (StairSchedule.paritySetup ++ WindowExitPieces.beforeParityOddNC ++ StairSchedule.paritySetup ++
          (StairSchedule.hostedX ++ WindowParityCaller.signWin ++
            renameProgram ExteriorPorts.fieldEquiv
              (StairSchedule.reverseLast StairConcreteAssembly.checkpointPrimitives ++
                PackCutOddExit.cutRowOddPk 22 12 490 500 42 98 1 ++
                PackCutOddExit.cutRowOddPk 32 22 480 490 37 96 1 ++
                PackCutOddExit.cutRowOddPk 47 32 465 480 31 93 2 ++
                PackCutOddExit.cutRowOddPk 62 47 450 465 23 90 2))) = OddStockLockstep.mulPrefix19NC := by
      simp only [OddStockLockstep.mulPrefix19NC, WindowSignBracket.SXN,
        WindowExitPieces.beforeParityOddNC, WindowParityCaller.exitLowPrefixOddNCU,
        WindowParityCaller.exitHeadPrefixOddNC, StairField2V3Entry.liftF, StairField13V3.fieldRename_append, Six505.rename_append,
        ← ExteriorPorts.placedShape, List.append_assoc]
    rw [hsh19]
    exact OddStockLockstep.stockOddMulNC_cut19_rel k F hag hval uLead
  obtain ⟨u19, hrel19⟩ := hcut19
  obtain ⟨origin, ctx, en, tr, X88, Y88, s88, X87, Y87, s87, X86, Y86, s86,
      hcf88, hcf87, hcf86, hag88, hag87, hag86, htag88, htag87, htag86, hd15_87, hd15_86, hrev_mid_eq⟩ :=
    OddStockLockstep.mul_cut19_field86_pin k F r u19 hrel19 m88 m87 m86 mAhHead mD26
  have hpkt88_clr : ExteriorPorts.Clear (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) := fun q hq u => by
    apply WindowExitReady.beforeOdd q hq
    have hsp : PackCutOddExit.AhOdd 14 85 4 = (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) ++ (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) ++ (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) ++ ah0 := by
      have hp1 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 88 2 := rfl
      have hp2 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 87 1 := rfl
      have hp3 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 86 1 := rfl
      have hp4 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 (0 + 1) := rfl
      have hreb_nil : ∀ a b, StairLoan.rebindMany a b [] = [] := fun a b => by induction a generalizing b with | nil => simp [StairLoan.rebindMany] | cons _ _ ih => cases b <;> simp [StairLoan.rebindMany, StairLoanField7Transport.rename_nil, ih]
      simp only [PackCutOddExit.AhOdd, ah0, OddFullPass.P1LifeLoan.hostedGroup,
        OddFullPass.P1LifeLoan.placedGroups, OddFullPass.P1LifeLoan.groups, PacketSequence.program,
        Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil,
        ← hp1, ← hp2, ← hp3, ← hp4, Six505.rename_append, StairLoanField7Transport.rename_nil, PackCutShape.rebindMany_append, hreb_nil, List.append_assoc]
    have hcp : StairField13V3Clean.cp = StairConcreteAssembly.checkpointPrimitives := rfl
    rw [WindowExitPieces.beforeGroupOdd, ExteriorPorts.placedShape, hcp]
    simp only [Six505.rename_append, wires_append, Finset.mem_union]
    right; right; rw [renameProgram_support]
    refine Finset.mem_image.mpr ⟨q, ?_, fieldEquiv_arch q hq⟩
    rw [PackCutOddExit.cutRowOddPk_eq0, hsp]; simp [wires_append, u]
  have hpkt88_86 : avoids (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) bank86 := fun q hq u => by
    have hsub := OddFullPass.P1LifeLoan.hostedGroup_wires_sub OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2 (by decide) u
    rcases StairWireCheck.rebindMany_support (StairSchedule.exclusiveRoles.drop 14) (OddFullPass.P1LifeLoan.hostPlan1542.group false 14 88 2) _ _ hsub with hh | hr | hi
    · have hc : (OddFullPass.P1LifeLoan.hostPlan1542.group false 14 88 2).all (fun z => !bank86List.contains z) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      have h1 := List.all_eq_true.mp hc q hh; simp [List.contains_iff_mem, List.mem_toFinset.mp hq] at h1
    · have hc : bank86List.all (fun z => decide (z ∉ StairSchedule.exclusiveRoles)) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact of_decide_eq_true (List.all_eq_true.mp hc q (List.mem_toFinset.mp hq)) (List.mem_of_mem_drop hr)
    · have hreg : ∀ j ∈ [88, 89], q ∉ wires (renameProgram (OB5.sig 511) (Rolling1588.packet false j)) := by
        intro j hj u2; rw [renameProgram_support] at u2; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp u2
        rw [Rolling1588.packet, renameProgram_support] at hv; obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hv
        have hcov := StairArchiveInactive.cover_read j (Rolling1588.basePacket_readSites_support false j (by simp at hj; omega) hw')
        have hgeom : (shifted (Placement5.pi j)).symm (OB5.sig 511 q) = w' := by
          rw [← eq, OB5.sig_invol 511 (by decide), Equiv.symm_apply_apply]
        have hm : ∀ j' ∈ [88, 89], (fun cov : List Wire => bank86List.all (fun z => !cov.contains ((shifted (Placement5.pi j')).symm (OB5.sig 511 z)))) (StairArchiveInactive.cover j') = true := by
          intro j' hj'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
          rcases hj' with rfl | rfl <;> (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        have h1 : (shifted (Placement5.pi j)).symm (OB5.sig 511 q) ∉ StairArchiveInactive.cover j := by
          simpa [List.contains_iff_mem] using List.all_eq_true.mp (hm j hj) q (List.mem_toFinset.mp hq)
        exact h1 (hgeom ▸ hcov)
      have hs := StairLoanGroupSupport.placedGroups_sub false 14 (by decide) 88 2 hi
      change q ∈ wires (renameProgram (OB5.sig 511) (Rolling1588.groups false 88 2)) at hs
      simp only [Rolling1588.groups, PacketSequence.program, Bool.false_eq_true, if_false,
        Six505.rename_append, wires_append, Finset.mem_union] at hs
      have hs' : q ∈ wires (renameProgram (OB5.sig 511) (Rolling1588.packet false 89)) ∨ q ∈ wires (renameProgram (OB5.sig 511) (Rolling1588.packet false 88)) := by
        rcases hs with (h0 | h1) | h2
        · simp [renameProgram, wires] at h0
        · exact Or.inl h1
        · exact Or.inr h2
      exact hs'.elim (hreg 89 (by simp)) (hreg 88 (by simp))
  have hp88 := hp86_0.through (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) hpkt88_clr hpkt88_86 m88
  have hbef : FieldBank86_1542.frameB 86 (TailB1Bank86.row86 F.x) (StairArchiveNativeCut.canonical false false) (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r)) :=
    bcols_88 ▸ frame86_of_cut 88 F.x (TailB1Bank86.row86 F.x) hp88.row86_lt origin ctx tr hp88.row86_chron X88 Y88 s88 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r)) hcf88 htag88
      (fun q hq hne => hag88 _ (field86_disj_all q hq hne).2.1 (field86_disj_all q hq hne).1 (field86_disj_all q hq hne).2.2)
  have hmid : FieldBank86_1542.frameB 86 (TailB1Bank86.row86 F.x) StairArchiveNativeCut.middle (run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r))) := by
    rw [hd15_87]
    exact bcols_87 ▸ frame86_of_cut 87 F.x (TailB1Bank86.row86 F.x) hp88.row86_lt origin ctx tr hp88.row86_chron X87 Y87 s87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r))) hcf87 htag87
      (fun q hq hne => hag87 _ (field86_disj_all q hq hne).2.1 (field86_disj_all q hq hne).1 (field86_disj_all q hq hne).2.2)
  have haft : FieldBank86_1542.frameB 86 (TailB1Bank86.row86 F.x) (StairArchiveNativeCut.canonical true true) (run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r)))) := by
    rw [hd15_86]
    exact bcols_86 ▸ frame86_of_cut 86 F.x (TailB1Bank86.row86 F.x) hp88.row86_lt origin ctx tr hp88.row86_chron X86 Y86 s86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r)))) hcf86 htag86
      (fun q hq hne => hag86 _ (field86_disj_all q hq hne).2.1 (field86_disj_all q hq hne).1 (field86_disj_all q hq hne).2.2)
  have hot := oten86_paired_step_false F.x (TailB1Bank86.row86 F.x) hp88.row86_lt hp88.row86_chron
    (StockRowVector.rows F.x p) (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn a)) (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r)) mOten m87 m86 rfl rfl hp88.paired22 (actual86_port hp88) (stock86_port hp88) hbef hmid haft
  have hp86_22 : StockArchiveBanks.Paired false F.x (WindowFieldMask.mask bank86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r)))) (run (FieldBank86_1542.oten1542 86 false) mOten (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn a)))) (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r)))) (StockRowVector.rows F.x p) := by
    have hrew : (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r)))) = run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup FieldBank86_1542.hostPlan1542_d15 false 15 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r))) := hd15_86.symm
    rw [hrew]; exact hot.1
  have hp86_act : ∀ i : Fin 16, (run (FieldBank86_1542.oten1542 86 false) mOten (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn a))).basis (bank86Port i) =
      (get (ArchivePortAction.code true) i.val).testBit (TailB1Bank86.row86 F.x) := hot.2.1
  -- 3. Run `ah0 ++ headMid ++ D26'` identically on both sides (avoids `archives` and `bank86`!):
  have hmid_clr : ExteriorPorts.Clear (ah0 ++ headMid ++ D26') := fun q hq u => by
    apply WindowExitReady.beforeOdd q hq
    have hsp : PackCutOddExit.AhOdd 14 85 4 = (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) ++ (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) ++ (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) ++ ah0 := by
      have hp1 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 88 2 := rfl
      have hp2 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 87 1 := rfl
      have hp3 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 86 1 := rfl
      have hp4 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 (0 + 1) := rfl
      have hreb_nil : ∀ a b, StairLoan.rebindMany a b [] = [] := fun a b => by induction a generalizing b with | nil => simp [StairLoan.rebindMany] | cons _ _ ih => cases b <;> simp [StairLoan.rebindMany, StairLoanField7Transport.rename_nil, ih]
      simp only [PackCutOddExit.AhOdd, ah0, OddFullPass.P1LifeLoan.hostedGroup,
        OddFullPass.P1LifeLoan.placedGroups, OddFullPass.P1LifeLoan.groups, PacketSequence.program,
        Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil,
        ← hp1, ← hp2, ← hp3, ← hp4, Six505.rename_append, StairLoanField7Transport.rename_nil, PackCutShape.rebindMany_append, hreb_nil, List.append_assoc]
    have hm19 : StairReplay.movedReverse w 431 19 = StairReplay.movedReverse w 441 9 ++
        (Rolling1588.Integer.unpackFirst w true 440 ++ W.ReverseCarry.compactReceiverTick w 440) ++ StairReplay.movedReverse w 431 9 := by
      have s1 := PackCutExit.movedReverse_add w 431 10 9
      rw [show 10 + 9 = 19 from rfl, show 431 + 10 = 441 from rfl] at s1
      have s2 := PackCutExit.movedReverse_add w 431 9 1
      rw [show 9 + 1 = 10 from rfl, show 431 + 9 = 440 from rfl] at s2
      rw [s1, s2, show StairReplay.movedReverse w 440 1 = Rolling1588.Integer.unpackFirst w true 440 ++ W.ReverseCarry.compactReceiverTick w 440 by simp only [StairReplay.movedReverse, List.nil_append]]; try simp only [List.append_assoc]
    have hcp : StairField13V3Clean.cp = StairConcreteAssembly.checkpointPrimitives := rfl
    rw [WindowExitPieces.beforeGroupOdd, ExteriorPorts.placedShape, hcp]
    simp only [Six505.rename_append, wires_append, Finset.mem_union]
    right; right; rw [renameProgram_support]
    refine Finset.mem_image.mpr ⟨q, ?_, fieldEquiv_arch q hq⟩
    rw [PackCutOddExit.cutRowOddPk_eq0, hsp]
    simp only [headMid, D26', Fh, show PackCutExitRows.segW 425 = w from rfl,
      show 5 * 85 = 425 from rfl, show 425 + 5 + 1 = 431 from rfl, show 450 - (425 + 5) - 1 = 19 from rfl,
      hm19, wires_append, Finset.mem_union] at u ⊢
    repeat' (rcases u with u | u)
    all_goals simp only [Finset.mem_union, u, true_or, or_true]
  have hmid_86 : avoids (ah0 ++ headMid ++ D26') bank86 := by
    have hnod := StairPhysicalPrimitives.midSegmentMap_pool_nodup 87 (by decide)
    have hmr9 : avoids (StairReplay.movedReverse w 441 9) bank86 := by
      have hc : (List.range' 441 9).all (fun j =>
          (fun ws : List Wire => bank86List.all (fun q => !ws.contains q && decide (History5.packDue j = true → ∀ i : Fin 10, q ≠ History5.historyMap w (j - 5) i))) (W.compactSkywalkTickLayout w j).wires) = true := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      intro q hq u
      have hall : ∀ j ∈ List.range' 441 9, q ∉ (W.compactSkywalkTickLayout w j).wires ∧
          (History5.packDue j = true → ∀ i : Fin 10, q ≠ History5.historyMap w (j - 5) i) := fun j hj => by
        have h1 := List.all_eq_true.mp (List.all_eq_true.mp hc j hj) q (List.mem_toFinset.mp hq)
        generalize (W.compactSkywalkTickLayout w j).wires = ws at h1 ⊢
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
        exact ⟨fun hm => by have := List.contains_iff_mem.mpr hm; rw [h1.1] at this; exact Bool.false_ne_true this, h1.2⟩
      have aux : ∀ (i n : Nat), 441 ≤ i → i + n ≤ 450 → q ∉ wires (StairReplay.movedReverse w i n) := by
        intro i n; induction n generalizing i with
        | zero => intro _ _; simp [StairReplay.movedReverse, wires]
        | succ n ih =>
          intro hlo hhi hm; simp only [StairReplay.movedReverse, wires_append, Finset.mem_union] at hm
          have hj := hall i (List.mem_range'_1.mpr ⟨hlo, by omega⟩)
          rcases hm with hr | (hu | ht)
          · exact ih (i + 1) (by omega) (by omega) hr
          · obtain ⟨hdue, idx, eq⟩ := StairPhysicalPrimitives.unpackFirst_wires w i (by omega) q hu
            exact hj.2 hdue idx eq
          · exact hj.1 (List.mem_toFinset.mp (W.ReverseCarry.compactReceiverTick_support w i (by omega) hnod ht))
      exact aux 441 9 (le_refl 441) (le_refl 450) u
    have hhd : avoids (PackCutExitRows.headX 62 450 ++ D26') bank86 := by
      let freeB86 (q : Wire) : Bool := !(40961911991768722545877778645333869486632340436799411740555393592865310287472486256690193333659463989013060125769184691002677499207520995985893720948896853727449428262277893077155482625292796388233085168554028249870255766590778647800300019084259042806340346313847759134894732434666133347554056854073995756578854119223723847575860077199696047113295199205792220580363637453789657249204375378123903909196084419244548338688817311364168390268724333305538242198123908192653638996236992821756128395264 : Nat).testBit q
      have hfree : ∀ q ∈ bank86List, freeB86 q = false := by
        have hc : bank86List.all (fun q => !freeB86 q) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        intro q hq; simpa using List.all_eq_true.mp hc q hq
      have av : ∀ {P : Program}, StairWireCheck.allSites freeB86 P = true → avoids P bank86 := fun h q hq u => by
        have s := StairWireCheck.allSites_sound freeB86 _ h q u; rw [hfree q (List.mem_toFinset.mp hq)] at s; exact Bool.false_ne_true s
      have h1 : avoids (checkpointPrimitives.unpack 62) bank86 := fun q hq u => by
        have hc : (rowSites 62).all (fun z => !bank86List.contains z) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        have hmem := StairPhysicalPhase.unpack_inside 62 (by decide) q u
        have h1 := List.all_eq_true.mp hc q hmem
        rw [List.contains_iff_mem.mpr (List.mem_toFinset.mp hq)] at h1; simp at h1
      have h2 : avoids (renameProgram (OB5.sig 450) (Rolling1588.unpackAtTick true 450)) bank86 := av (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel))
      have h3 : avoids (checkpointPrimitives.orientR 450) bank86 := av (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel))
      have h4 : avoids D26' bank86 := av (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel))
      intro q hq u; simp only [PackCutExitRows.headX, wires_append, Finset.mem_union] at u
      rcases u with ((u | u) | u) | u
      · exact h1 q hq u
      · exact h2 q hq u
      · exact h3 q hq u
      · exact h4 q hq u
    have hah : avoids ah0 bank86 := by
      intro q hq u
      have hsub : ah0.Sublist (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 85 1) := by
        rw [PackCutOddExit.oddHostedGroup_false_tail 14 85 0]
        exact List.sublist_append_left _ _
      have hu2 := OddFullPass.P1LifeLoan.hostedGroup_wires_sub OddFullPass.P1LifeLoan.hostPlan1542 false 14 85 1 (by decide) (PackCutSub.wires_sub hsub q u)
      rcases StairWireCheck.rebindMany_support (StairSchedule.exclusiveRoles.drop 14) (OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 1) _ _ hu2 with hh | hr | hi
      · have hc : (OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 1).all (fun z => !bank86List.contains z) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        have h1 := List.all_eq_true.mp hc q hh; simp [List.contains_iff_mem, List.mem_toFinset.mp hq] at h1
      · have hc : bank86List.all (fun z => decide (z ∉ StairSchedule.exclusiveRoles)) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        exact of_decide_eq_true (List.all_eq_true.mp hc q (List.mem_toFinset.mp hq)) (List.mem_of_mem_drop hr)
      · have hpk : wires (renameProgram (OB5.sig 511) (Rolling1588.groups false 85 1)) =
            wires (renameProgram (OB5.sig 511) (Rolling1588.packet false 85)) := by
          simp [Rolling1588.groups, PacketSequence.program, Six505.rename_append, wires_append]
        have hs := StairLoanGroupSupport.placedGroups_sub false 14 (by decide) 85 1 hi
        change q ∈ wires (renameProgram (OB5.sig 511) (Rolling1588.groups false 85 1)) at hs
        rw [hpk, renameProgram_support] at hs; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hs
        rw [Rolling1588.packet, renameProgram_support] at hv; obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hv
        have hcov := StairArchiveInactive.cover_read 85 (Rolling1588.basePacket_readSites_support false 85 (by decide) hw')
        have hgeom : (shifted (Placement5.pi 85)).symm (OB5.sig 511 q) = w' := by
          rw [← eq, OB5.sig_invol 511 (by decide), Equiv.symm_apply_apply]
        have hm : (StairArchiveInactive.cover 85).all (fun w0 => !bank86List.contains (OB5.sig 511 (shifted (Placement5.pi 85) w0))) = true := by
          (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
        have h1' := List.all_eq_true.mp hm w' hcov
        rw [eq] at h1'; simp [List.contains_iff_mem, List.mem_toFinset.mp hq] at h1'
    intro q hq u; simp only [headMid, wires_append, Finset.mem_union] at u
    rcases u with (u | (u | u)) | u
    · exact hah q hq u
    · exact hhd q hq (by simp [wires_append, u])
    · exact hmr9 q hq u
    · exact hhd q hq (by simp [wires_append, u])
  let mMid := FlagEntry.pfx (measurementCount (ah0 ++ headMid)) mAhHead ++ mD26
  have hp_mid_22 := paired_mask_through (ah0 ++ headMid ++ D26') mMid hp86_22 hmid_clr hmid_86
  have hp_mid_act : ∀ i : Fin 16, (run (ah0 ++ headMid ++ D26') mMid (run (FieldBank86_1542.oten1542 86 false) mOten (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn a)))).basis (bank86Port i) =
      (get (ArchivePortAction.code true) i.val).testBit (TailB1Bank86.row86 F.x) := fun i =>
    (run_preserves_outside _ mMid (run (FieldBank86_1542.oten1542 86 false) mOten (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn a))) _ (hmid_86 _ ((bank86_mem_port _).mpr ⟨i, rfl⟩))).trans (hp86_act i)
  -- 4. Commute `D26'` past `ArchiveSeg87.restoreP ++ compactReceiverTick w 440` (B1 side) AND past `unpackFirst 440 ++ compactReceiverTick 440 ++ movedReverse w 431 9` (stock side)!
  have hD26_disj_b1 : Disjoint (wires D26') (wires (ArchiveSeg87.restoreP ++ W.ReverseCarry.compactReceiverTick w 440)) := by
    apply Finset.disjoint_left.mpr; intro q h1 h2
    dsimp only [D26'] at h1; rw [renameProgram_support] at h1; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
    have hlt : i < 10 := of_decide_eq_true (StairWireCheck.allSites_sound (fun w => decide (w < 10)) PackCutExit.D26 (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) i hi)
    simp only [MeasuredCodec5.label, dif_pos hlt, wires_append, Finset.mem_union] at h2
    have hc : (List.finRange 10).all (fun j => decide (Fh j ∉ ArchiveSeg87.codePortsList ∧ Fh j ∉ (W.compactSkywalkTickLayout w 440).wires)) = true := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have hj := of_decide_eq_true (List.all_eq_true.mp hc ⟨i, hlt⟩ (List.mem_finRange _))
    exact h2.elim (fun u => hj.1 (List.mem_toFinset.mp (ArchiveSeg87.restore_cover u)))
      (fun u => hj.2 (List.mem_toFinset.mp (W.ReverseCarry.compactReceiverTick_support w 440 (by decide) (StairPhysicalPrimitives.midSegmentMap_pool_nodup 87 (by decide)) u)))
  have hD26_disj_stk : Disjoint (wires D26') (wires (Rolling1588.Integer.unpackFirst w true 440 ++
      W.ReverseCarry.compactReceiverTick w 440 ++ StairReplay.movedReverse w 431 9)) := by
    apply Finset.disjoint_left.mpr; intro q h1 h2
    dsimp only [D26'] at h1; rw [renameProgram_support] at h1; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
    have hlt : i < 10 := of_decide_eq_true (StairWireCheck.allSites_sound (fun w => decide (w < 10)) PackCutExit.D26 (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) i hi)
    have hmem : MeasuredCodec5.label Fh i ∈ (Finset.range 10).image (MeasuredCodec5.label Fh) :=
      Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hlt, rfl⟩
    have hm19 : StairReplay.movedReverse w 431 19 = StairReplay.movedReverse w 441 9 ++
        (Rolling1588.Integer.unpackFirst w true 440 ++ W.ReverseCarry.compactReceiverTick w 440) ++ StairReplay.movedReverse w 431 9 := by
      have s1 := PackCutExit.movedReverse_add w 431 10 9
      rw [show 10 + 9 = 19 from rfl, show 431 + 10 = 441 from rfl] at s1
      have s2 := PackCutExit.movedReverse_add w 431 9 1
      rw [show 9 + 1 = 10 from rfl, show 431 + 9 = 440 from rfl] at s2
      rw [s1, s2, show StairReplay.movedReverse w 440 1 = Rolling1588.Integer.unpackFirst w true 440 ++ W.ReverseCarry.compactReceiverTick w 440 by simp only [StairReplay.movedReverse, List.nil_append]]; try simp only [List.append_assoc]
    apply PackCutExitRows.mid0 (MeasuredCodec5.label Fh i) hmem
    simp only [show PackCutExitRows.segW 425 = w from rfl, show 5 * 85 + 5 + 1 = 431 from rfl,
      show 450 - (5 * 85 + 5) - 1 = 19 from rfl, hm19, wires_append, Finset.mem_union] at h2 ⊢
    repeat' (rcases h2 with h2 | h2)
    all_goals simp only [h2, true_or, or_true]
  -- 5. Discharge `bank86` using `seg87_bridge`'s exact inverse `R_b1`!
  -- `hrev_mid_eq` gives `u_z` with `Decoded 87 F.x p u_z.basis`, `run P_stk [] u_z = zeroHigh (run (ah0 ++ headMid ++ D26') mMid (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r)))))`, AND `run R_stk [] (zeroHigh (run (ah0 ++ headMid ++ D26') mMid (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r)))))) = u_z`!
  obtain ⟨u_z, hdec_z, hs35_z, hPstk_eq, hRstk_eq⟩ := hrev_mid_eq
  let mRb1 := FlagEntry.pfx (measurementCount (ArchiveSeg87.restoreP ++ W.ReverseCarry.compactReceiverTick w 440)) mRest440 ++ mCoreR
  have h35_eq : seg87S35 = (List.range 35).map (fun i => ArchiveSeg87.rawPortsList.getD (122 + i) 0) := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  have hbr_z := seg87_bridge F.x good u_z [] [] hdec_z (fun q hq => hs35_z q (h35_eq ▸ hq))
  -- On `zeroHigh (mask archives (run (ah0 ++ headMid ++ D26') mMid (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r))))) (run (ah0 ++ headMid ++ D26') mMid (run (FieldBank86_1542.oten1542 86 false) mOten (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn a)))))`, `outB1 = run P_b1 [] u_z` is IDENTICAL to `zeroHigh (mask archives (run (ah0 ++ headMid ++ D26') mMid (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r))))) (run (ah0 ++ headMid ++ D26') mMid (run (FieldBank86_1542.oten1542 86 false) mOten (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn a)))))`!
  have houtB1_eq_xsp := outB1_eq_xsp_build F.x P_b1 P_stk u_z (run (ah0 ++ headMid ++ D26') mMid (run (FieldBank86_1542.oten1542 86 false) mOten (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn a)))) (run (ah0 ++ headMid ++ D26') mMid (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r))))) seg87_wires_low.1 seg87_wires_low.2.2 hbr_z.1 hbr_z.2.1 hbr_z.2.2.2.2.1 hPstk_eq hp_mid_22 hp_mid_act
  -- Therefore `run R_b1 mRb1 (zeroHigh (WindowFieldMask.mask StockArchiveBanks.archives.toFinset (run (ah0 ++ headMid ++ D26') mMid (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r))))) (run (ah0 ++ headMid ++ D26') mMid (run (FieldBank86_1542.oten1542 86 false) mOten (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn a)))))) = u_z = run R_stk [] (zeroHigh (run (ah0 ++ headMid ++ D26') mMid (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r))))))`!
  have hRb1_z : run R_b1 mRb1 (StairField2V3SegSpec.zeroHigh (WindowFieldMask.mask StockArchiveBanks.archives.toFinset (run (ah0 ++ headMid ++ D26') mMid (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r))))) (run (ah0 ++ headMid ++ D26') mMid (run (FieldBank86_1542.oten1542 86 false) mOten (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn a)))))) = u_z := by
    rw [← houtB1_eq_xsp]; exact hbr_z.2.2.2.2.2.2 mRb1
  have hRb1_clr : ExteriorPorts.Clear R_b1 := by
    intro q hq u; simp only [R_b1, wires_append, Finset.mem_union] at u
    rcases u with (u | u) | u
    · have hc : ArchiveSeg87.codePortsList.all FieldBank86Proof.notArchB1 = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact FieldBank86Proof.not_mem_archives_of_notArchB1 q (List.all_eq_true.mp hc q (List.mem_toFinset.mp (ArchiveSeg87.restore_cover u))) hq
    · have hc : (W.compactSkywalkTickLayout w 440).wires.all FieldBank86Proof.notArchB1 = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact FieldBank86Proof.not_mem_archives_of_notArchB1 q (List.all_eq_true.mp hc q (List.mem_toFinset.mp (W.ReverseCarry.compactReceiverTick_support w 440 (by decide) (StairPhysicalPrimitives.midSegmentMap_pool_nodup 87 (by decide)) u))) hq
    · rw [renameProgram_support] at u; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp u
      have hc : coreDomList.all (fun a' => FieldBank86Proof.notArchB1 (phiSeg87 a')) = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      exact FieldBank86Proof.not_mem_archives_of_notArchB1 _ (List.all_eq_true.mp hc z (List.mem_toFinset.mp (coreCutD_scope.2 hz))) hq
  have hRstk_low : ∀ q ∈ wires R_stk, q < base 4000 := by
    intro q hq
    apply StairField2V3TripLT42.rev_low 87 62 (by decide) q
    change q ∈ wires (StairSchedule.reverseSegment StairConcreteAssembly.checkpointPrimitives 87 62 425 450)
    have hm19 : StairReplay.movedReverse w 431 19 = StairReplay.movedReverse w 441 9 ++
        (Rolling1588.Integer.unpackFirst w true 440 ++ W.ReverseCarry.compactReceiverTick w 440) ++ StairReplay.movedReverse w 431 9 := by
      have s1 := PackCutExit.movedReverse_add w 431 10 9
      rw [show 10 + 9 = 19 from rfl, show 431 + 10 = 441 from rfl] at s1
      have s2 := PackCutExit.movedReverse_add w 431 9 1
      rw [show 9 + 1 = 10 from rfl, show 431 + 9 = 440 from rfl] at s2
      rw [s1, s2, show StairReplay.movedReverse w 440 1 = Rolling1588.Integer.unpackFirst w true 440 ++ W.ReverseCarry.compactReceiverTick w 440 by simp only [StairReplay.movedReverse, List.nil_append]]; try simp only [List.append_assoc]
    rw [PackCutExitRows.seg0]
    simp only [PackCutExitRows.segW, show StairPhysicalPrimitives.segmentOf 426 = 87 by decide,
      show StairPhysicalPrimitivesFix505.revSegmentMap 87 = w from rfl,
      show 5 * 85 + 5 + 1 = 431 from rfl, show 450 - (5 * 85 + 5) - 1 = 19 from rfl, hm19]
    simp only [R_stk, wires_append, Finset.mem_union] at hq ⊢
    rcases hq with ((((u | u) | u) | u) | u) | u
    all_goals simp only [u, true_or, or_true]
  have hRstk_clr : ExteriorPorts.Clear R_stk := fun q hq u => by
    apply WindowExitReady.beforeOdd q hq
    have hm19 : StairReplay.movedReverse w 431 19 = StairReplay.movedReverse w 441 9 ++
        (Rolling1588.Integer.unpackFirst w true 440 ++ W.ReverseCarry.compactReceiverTick w 440) ++ StairReplay.movedReverse w 431 9 := by
      have s1 := PackCutExit.movedReverse_add w 431 10 9
      rw [show 10 + 9 = 19 from rfl, show 431 + 10 = 441 from rfl] at s1
      have s2 := PackCutExit.movedReverse_add w 431 9 1
      rw [show 9 + 1 = 10 from rfl, show 431 + 9 = 440 from rfl] at s2
      rw [s1, s2, show StairReplay.movedReverse w 440 1 = Rolling1588.Integer.unpackFirst w true 440 ++ W.ReverseCarry.compactReceiverTick w 440 by simp only [StairReplay.movedReverse, List.nil_append]]; try simp only [List.append_assoc]
    have hcp : StairField13V3Clean.cp = StairConcreteAssembly.checkpointPrimitives := rfl
    rw [WindowExitPieces.beforeGroupOdd, ExteriorPorts.placedShape, hcp]
    simp only [Six505.rename_append, wires_append, Finset.mem_union]
    right; right; rw [renameProgram_support]
    refine Finset.mem_image.mpr ⟨q, ?_, fieldEquiv_arch q hq⟩
    rw [PackCutOddExit.cutRowOddPk_eq0]
    simp only [R_stk, show PackCutExitRows.segW 425 = w from rfl, show 5 * 85 + 5 + 1 = 431 from rfl,
      show 450 - (5 * 85 + 5) - 1 = 19 from rfl, hm19, wires_append, Finset.mem_union] at u ⊢
    repeat' (rcases u with u | u)
    all_goals simp only [Finset.mem_union, u, true_or, or_true]
  -- Transfer `run R_b1 mRb1 (zeroHigh (WindowFieldMask.mask StockArchiveBanks.archives.toFinset (run (ah0 ++ headMid ++ D26') mMid (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r))))) (run (ah0 ++ headMid ++ D26') mMid (run (FieldBank86_1542.oten1542 86 false) mOten (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn a)))))) = run R_stk [] (zeroHigh (run (ah0 ++ headMid ++ D26') mMid (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r))))))` to `run R_b1 mRb1 (run (ah0 ++ headMid ++ D26') mMid (run (FieldBank86_1542.oten1542 86 false) mOten (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn a))))` vs `run R_stk [] (run (ah0 ++ headMid ++ D26') mMid (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r)))))`!
  have hp_after_R := paired_after_R_build R_b1 R_stk mRb1 (run (ah0 ++ headMid ++ D26') mMid (run (FieldBank86_1542.oten1542 86 false) mOten (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn a)))) (run (ah0 ++ headMid ++ D26') mMid (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r))))) u_z hp_mid_22 seg87_wires_low.2.1 hRstk_low hRb1_clr hRstk_clr hRb1_z hRstk_eq
  -- 6. Run `checkpointPrimitives.pack 87` identically on both sides -> `Paired false F.x`!
  have hpack_clr : ExteriorPorts.Clear (checkpointPrimitives.pack 87) := fun q hq u => by
    have hc : (rowSites 87).all FieldBank86Proof.notArchB1 = true := by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    exact FieldBank86Proof.not_mem_archives_of_notArchB1 q (List.all_eq_true.mp hc q (StairPhysicalPhase.pack_inside 87 (by decide) q u)) hq
  have hp_end := hp_after_R.through (checkpointPrimitives.pack 87) hpack_clr mPack
  let nRow0 := FlagEntry.pfx (measurementCount (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2)) m88 ++
    (FlagEntry.pfx (measurementCount (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1)) m87 ++
     (FlagEntry.pfx (measurementCount (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1)) m86 ++
      (FlagEntry.pfx (measurementCount (ah0 ++ headMid)) mAhHead ++
       (FlagEntry.pfx (measurementCount (Rolling1588.Integer.unpackFirst w true 440 ++ W.ReverseCarry.compactReceiverTick w 440 ++ StairReplay.movedReverse w 431 9)) [] ++
        (FlagEntry.pfx (measurementCount D26') mD26 ++
         (FlagEntry.pfx (measurementCount (W.ReverseCarry.compactReceiverTick w 430 ++ StairReplay.movedReverse w 426 4 ++ checkpointPrimitives.tickReverse 425)) [] ++ mPack))))))
  refine ⟨nRow0, ?_⟩
  apply ExteriorPorts.pairUnpull ExteriorPorts.fieldEquiv ExteriorPorts.fieldFix
  rw [run_rename _ ExteriorPorts.fieldEquiv.injective, run_rename _ ExteriorPorts.fieldEquiv.injective]
  have hb1_run : run cutRow0Pk_B1 mRow0 (pullIn a) = run (checkpointPrimitives.pack 87) mPack (run R_b1 mRb1 (run (ah0 ++ headMid ++ D26') mMid (run (FieldBank86_1542.oten1542 86 false) mOten (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn a))))) := by
    have hsh : cutRow0Pk_B1 = (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) ++ (FieldBank86_1542.oten1542 86 false ++ ((ah0 ++ headMid) ++
        ((ArchiveSeg87.restoreP ++ W.ReverseCarry.compactReceiverTick w 440) ++
        (D26' ++ (renameProgram phiSeg87 core425RD ++ checkpointPrimitives.pack 87))))) := by
      simp only [cutRow0Pk_B1, ah0, headMid, D26', Fh, show PackCutExitRows.segW 425 = w from rfl, List.append_assoc]
    rw [hsh, run_append, run_append, run_append, run_append, run_append, run_append]
    have hcomm := run_commute_disj D26' (ArchiveSeg87.restoreP ++ W.ReverseCarry.compactReceiverTick w 440) hD26_disj_b1 mD26 mRest440
      (run (ah0 ++ headMid) mAhHead (run (FieldBank86_1542.oten1542 86 false) mOten (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn a))))
    have h1 : run (renameProgram phiSeg87 core425RD) mCoreR
        (run D26' mD26 (run (ArchiveSeg87.restoreP ++ W.ReverseCarry.compactReceiverTick w 440) mRest440 (run (ah0 ++ headMid) mAhHead (run (FieldBank86_1542.oten1542 86 false) mOten (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn a)))))) =
        run R_b1 mRb1 (run (ah0 ++ headMid ++ D26') mMid (run (FieldBank86_1542.oten1542 86 false) mOten (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn a)))) := by
      rw [← hcomm]; simp only [R_b1, mRb1, mMid, Stair44PointSecond.joinRecords]
    exact congrArg (run (checkpointPrimitives.pack 87) mPack) h1
  have hstk_run : run (PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4) nRow0 (pullIn r) =
      run (checkpointPrimitives.pack 87) mPack (run R_stk [] (run (ah0 ++ headMid ++ D26') mMid (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r)))))) := by
    have hsp : PackCutOddExit.AhOdd 14 85 4 = (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) ++ ((OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) ++ ((OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) ++ ah0)) := by
      have hp1 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 88 2 := rfl
      have hp2 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 87 1 := rfl
      have hp3 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 86 1 := rfl
      have hp4 : OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 5 = OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 (0 + 1) := rfl
      have hreb_nil : ∀ a b, StairLoan.rebindMany a b [] = [] := fun a b => by induction a generalizing b with | nil => simp [StairLoan.rebindMany] | cons _ _ ih => cases b <;> simp [StairLoan.rebindMany, StairLoanField7Transport.rename_nil, ih]
      simp only [PackCutOddExit.AhOdd, ah0, OddFullPass.P1LifeLoan.hostedGroup,
        OddFullPass.P1LifeLoan.placedGroups, OddFullPass.P1LifeLoan.groups, PacketSequence.program,
        Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil,
        ← hp1, ← hp2, ← hp3, ← hp4, Six505.rename_append, StairLoanField7Transport.rename_nil, PackCutShape.rebindMany_append, hreb_nil, List.append_assoc]
    have hm19 : StairReplay.movedReverse w 431 19 = StairReplay.movedReverse w 441 9 ++
        (Rolling1588.Integer.unpackFirst w true 440 ++ W.ReverseCarry.compactReceiverTick w 440 ++ StairReplay.movedReverse w 431 9) := by
      have s1 := PackCutExit.movedReverse_add w 431 10 9
      rw [show 10 + 9 = 19 from rfl, show 431 + 10 = 441 from rfl] at s1
      have s2 := PackCutExit.movedReverse_add w 431 9 1
      rw [show 9 + 1 = 10 from rfl, show 431 + 9 = 440 from rfl] at s2
      rw [s1, s2, show StairReplay.movedReverse w 440 1 = Rolling1588.Integer.unpackFirst w true 440 ++ W.ReverseCarry.compactReceiverTick w 440 by simp only [StairReplay.movedReverse, List.nil_append]]; try simp only [List.append_assoc]
    have hsh : PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4 =
        (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) ++ ((OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) ++ ((OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) ++ ((ah0 ++ headMid) ++
          ((Rolling1588.Integer.unpackFirst w true 440 ++ W.ReverseCarry.compactReceiverTick w 440 ++ StairReplay.movedReverse w 431 9) ++
           (D26' ++ ((W.ReverseCarry.compactReceiverTick w 430 ++ StairReplay.movedReverse w 426 4 ++ checkpointPrimitives.tickReverse 425) ++
            checkpointPrimitives.pack 87)))))) := by
      rw [PackCutOddExit.cutRowOddPk_eq0, hsp]
      simp only [headMid, D26', Fh, show PackCutExitRows.segW 425 = w from rfl,
        show 5 * 85 = 425 from rfl, show 425 + 5 + 1 = 431 from rfl, show 450 - (425 + 5) - 1 = 19 from rfl,
        hm19, List.append_assoc]
    dsimp only [nRow0]; rw [hsh, Stair44PointSecond.joinRecords, Stair44PointSecond.joinRecords,
        Stair44PointSecond.joinRecords, Stair44PointSecond.joinRecords, Stair44PointSecond.joinRecords,
        Stair44PointSecond.joinRecords, Stair44PointSecond.joinRecords]
    have hcomm := run_commute_disj D26' (Rolling1588.Integer.unpackFirst w true 440 ++
      W.ReverseCarry.compactReceiverTick w 440 ++ StairReplay.movedReverse w 431 9) hD26_disj_stk mD26 []
      (run (ah0 ++ headMid) mAhHead (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r)))))
    rw [← hcomm]
    have hR : run (W.ReverseCarry.compactReceiverTick w 430 ++ StairReplay.movedReverse w 426 4 ++ checkpointPrimitives.tickReverse 425) []
        (run (Rolling1588.Integer.unpackFirst w true 440 ++ W.ReverseCarry.compactReceiverTick w 440 ++ StairReplay.movedReverse w 431 9) [] (run (ah0 ++ headMid ++ D26') mMid (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r)))))) =
        run R_stk [] (run (ah0 ++ headMid ++ D26') mMid (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r))))) := by
      simp only [R_stk, List.append_assoc, run_append, run_take, List.drop_nil, List.take_nil]
    have hmid_y : run D26' mD26 (run (ah0 ++ headMid) mAhHead (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r))))) = (run (ah0 ++ headMid ++ D26') mMid (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 86 1) m86 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 87 1) m87 (run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 88 2) m88 (pullIn r))))) := by
      simp only [mMid, Stair44PointSecond.joinRecords]
    rw [hmid_y, hR]
  change StockArchiveBanks.Paired false F.x (run cutRow0Pk_B1 mRow0 (pullIn a))
    (run (PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4) nRow0 (pullIn r)) _
  rwa [hb1_run, hstk_run]

end ECDSAAdd.Entrant.StairPacket.Seg87Core


section
/-! ### Section 4: `TailB1Replay` — Division (`entryOddB1NC`), Multiplication (`exitOddB1NC`), and `contractsB1NC` -/

namespace ECDSAAdd.Entrant.StairPacket.TailB1Replay


open ECDSAAdd.Entrant.StairPacket.WindowKernelReplay
open ECDSAAdd.Entrant.StairPacket.WindowStartStates
open ECDSAAdd.Entrant.StairPacket.ExteriorDivReady

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Secp256k1
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairConcreteAssembly
open ECDSAAdd.Entrant.Rolling1588Lifetime
open ECDSAAdd.Entrant.StairField2V3Seg
open ECDSAAdd.Entrant.StairField2V3LastRecX
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.StockArchiveBanks
open ECDSAAdd.Entrant.StairPacket.WindowStockHead
open ECDSAAdd.Entrant.StairPacket.WindowStartStates
open ECDSAAdd.Entrant.StairPacket.ExteriorPorts
open ECDSAAdd.Entrant.StairPacket.ExteriorDivPieces
open ECDSAAdd.Entrant.StairPacket.WindowExitPieces
open ECDSAAdd.Entrant.StairPacket.WindowFieldMask
open ECDSAAdd.Entrant.StairPacket.WindowFieldJourney
open ECDSAAdd.Entrant.StairPacket.WindowMiddleContract
open ECDSAAdd.Entrant.StairPacket.WindowKernelReplay
open ECDSAAdd.Entrant.StairPacket.TailB1
open ECDSAAdd.Entrant.StairPacket.TailB1Bank86
open ECDSAAdd.Entrant.StairPacket.TailB1Kernel
open ECDSAAdd.Entrant.StairPacket.TailB1WalkEndpoints
open ECDSAAdd.Entrant.StairPacket.FieldBank86Proof
open ECDSAAdd.Entrant.StairPacket.Seg87Core

set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

attribute [local irreducible] run measurementCount wires renameProgram

def divHeadB1NC : Program :=
  divBeforeB1NC ++ renameProgram phaseHost Stair44Outer.reverseEnd

def mulHeadB1NC : Program :=
  mulBeforeB1NC

theorem divB1NC_head_split :
    divisionB1NC = divHeadB1NC ++
      renameProgram phaseHost (backwardFalseB1 65 ++
        renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base)) := by
  simp only [divisionB1NC, divHeadB1NC, divAfterB1NC, Six505.rename_append, List.append_assoc]

theorem mulB1NC_head_split (k : Nat) :
    multiplicationB1NC k = mulHeadB1NC ++ renameProgram phaseHost (mulAfterB1NC k) := rfl

private theorem div_after_row0_carry {x rows} :
    Relates
      (renameProgram fieldEquiv
        (PackCutOdd.cutRowOdd 62 47 450 465 23 90 2 ++
        (PackCutOdd.cutRowOdd 47 32 465 480 31 93 2 ++
        (PackCutOdd.cutRowOdd 32 22 480 490 37 96 1 ++
        (PackCutOdd.cutRowOdd 22 12 490 500 42 98 1 ++ StairSchedule.forwardLast StairConcreteAssembly.checkpointPrimitives)))) ++
        WindowFieldParity.setup ++ betweenOddNC ++ WindowFieldParity.setup ++ post)
      (renameProgram fieldEquiv
        (PackCutOdd.cutRowOdd 62 47 450 465 23 90 2 ++
        (PackCutOdd.cutRowOdd 47 32 465 480 31 93 2 ++
        (PackCutOdd.cutRowOdd 32 22 480 490 37 96 1 ++
        (PackCutOdd.cutRowOdd 22 12 490 500 42 98 1 ++ StairSchedule.forwardLast StairConcreteAssembly.checkpointPrimitives)))) ++
        StairSchedule.paritySetup ++ betweenOddNC ++ StairSchedule.paritySetup ++ post)
      (fun a r => Paired86 false x a r rows)
      (fun a r => Paired86 false x a r rows) := by
  have h86 := Seg87Core.bank86_clear_after_row0_div
  have h86_tail : avoids (renameProgram fieldEquiv
      (PackCutOdd.cutRowOdd 62 47 450 465 23 90 2 ++
      (PackCutOdd.cutRowOdd 47 32 465 480 31 93 2 ++
      (PackCutOdd.cutRowOdd 32 22 480 490 37 96 1 ++
      (PackCutOdd.cutRowOdd 22 12 490 500 42 98 1 ++ StairSchedule.forwardLast StairConcreteAssembly.checkpointPrimitives))))) bank86 :=
    fun q hq u => h86.1 q hq (by rw [wires_append, Finset.mem_union]; exact Or.inl u)
  have h22_tail : Clear (renameProgram fieldEquiv
      (PackCutOdd.cutRowOdd 62 47 450 465 23 90 2 ++
      (PackCutOdd.cutRowOdd 47 32 465 480 31 93 2 ++
      (PackCutOdd.cutRowOdd 32 22 480 490 37 96 1 ++
      (PackCutOdd.cutRowOdd 22 12 490 500 42 98 1 ++ StairSchedule.forwardLast StairConcreteAssembly.checkpointPrimitives))))) := by
    intro q hq used
    apply preOddCutUFree q hq
    simp only [preOddCutU, rawTailOddCut, Six505.rename_append, wires_append, Finset.mem_union] at used ⊢
    repeat' (rcases used with used | used)
    all_goals simp only [Finset.mem_union, used, true_or, or_true]
  have pass86 : ∀ {P : Program}, Clear P → avoids P bank86 →
      Relates P P (fun a r => Paired86 false x a r rows) (fun a r => Paired86 false x a r rows) :=
    fun c22 c86 a r h m => ⟨m, h.through _ c22 c86 m⟩
  have par86 : Relates WindowFieldParity.setup StairSchedule.paritySetup
      (fun a r => Paired86 false x a r rows) (fun a r => Paired86 false x a r rows) :=
    fun a r h m => ⟨m, setup_through86 h m m⟩
  exact ExteriorPorts.compose (ExteriorPorts.compose (ExteriorPorts.compose (ExteriorPorts.compose
    (pass86 h22_tail h86_tail) par86) (pass86 betweenOddNCFree h86.2.1)) par86) (pass86 postFree h86.2.2)

theorem entryOddB1NC
    (hn : (skywalkSharedWires base).Nodup) (hlo : History5.HistoryAbove base)
    (ho : ∀ q ∈ [base 2400, base 2409, base 2410], q ∉ skywalkSharedWires base)
    (hf : MixedTranscriptReplayLayout base (base 2400) (base 2409) (base 2410) (mixedTranscriptTape base))
    (x : Nat) (Y : Fp) (hx0 : 0 < x) (hx : x < p) (s tOdd : State) (m : List Bool)
    (hin : SkywalkArithmeticInput base x Y.val s.basis)
    (hg0 : s.basis (base 2409) = false) (hs0 : s.basis (base 2410) = false)
    (hph : tOdd.phase = s.phase)
    (hsame : ∀ q, q ∉ wireBlock base 2056 256 → tOdd.basis q = s.basis q)
    (hval : regValue (wireBlock base 2056 256) tOdd.basis = P1Life.oddWord (Y / 2)) :
    ∃ old, Paired86 false x (pullState phaseHost (run divHeadB1NC m tOdd))
      (pullState phaseHost (run OddStockLockstep.stockOddDivHeadCutNC old tOdd)) (StockRowVector.rows x p) := by
  let tStd := OddStockLockstep.stdOfOdd tOdd Y
  have hag : OddStockLockstep.AgreeOutsideR tOdd tStd := ECDSAAdd.Entrant.StairPacket.WindowKernelReplay.stdOfOdd_agree tOdd Y
  let FStd : EntryFrame tStd :=
    ⟨hn, hlo, ho, hf, x, Y, hx0, hx, s, hin, hg0, hs0, hph,
      fun q hq => (hag.2 q hq).symm.trans (hsame q hq),
      ECDSAAdd.Entrant.StairPacket.WindowKernelReplay.stdOfOdd_val tOdd Y⟩
  obtain ⟨old0, ff⟩ := ECDSAAdd.Entrant.StairPacket.ExteriorDivReady.starts_odd FStd hag hval m
  let tape0 := joinTapes ExteriorDivReady.prefixROdd old0 []
  obtain ⟨nOld0, Yh0, hag0, -, -⟩ := OddStockLockstep.stockOddDivHeadCutNC_agree_oldDivHead FStd hag hval tape0
  have native0 := WindowEndBytes.div_native FStd nOld0
  have known : ∀ b, nativeAt false b (StockRowVector.rows x p b)
      (run OddStockLockstep.stockOddDivHeadCutNC tape0 tOdd) := fun b j =>
    (hag0.2 _ (OddStockLockstep.archives_not_fieldR b j)).trans (WindowReturningBytes.nativeUnpull native0.bytes b j)
  unfold tape0 at known
  rw [ExteriorDivReady.stockOddShapeCutNC, joined] at known
  have hkeep : WindowReturningBytes.Keeps (WindowReturningTail.program preOddCutU betweenOddNC post StairSchedule.paritySetup) :=
    WindowReturningBytes.both (WindowReturningBytes.both (WindowReturningBytes.both
      (WindowReturningBytes.both (WindowReturningBytes.untouched preOddCutUFree) WindowReturningBytes.parity)
      (WindowReturningBytes.untouched betweenOddNCFree)) WindowReturningBytes.parity) (WindowReturningBytes.untouched postFree)
  have here := WindowReturningBytes.nativeBack hkeep known
  have pair0 : Paired false x (run ExteriorDivReady.prefixWOdd m tOdd)
      (run ExteriorDivReady.prefixROdd old0 tOdd) (StockRowVector.rows x p) :=
    pairFinished ff native0.ids here
  let mAfterPre := m.drop (measurementCount ExteriorDivReady.prefixWOdd)
  let mRow0 := mAfterPre.take (measurementCount (renameProgram fieldEquiv cutRow0_B1))
  let mRest := mAfterPre.drop (measurementCount (renameProgram fieldEquiv cutRow0_B1))
  obtain ⟨nRow0, pair86_row0⟩ := Seg87Core.cutRow0_div_step FStd hag hval
    (run ExteriorDivReady.prefixWOdd m tOdd) (run ExteriorDivReady.prefixROdd old0 tOdd) old0 mRow0 rfl pair0
  obtain ⟨nRest, pair86_end⟩ := div_after_row0_carry _ _ pair86_row0 mRest
  let nFull := joinTapes (ExteriorDivReady.prefixROdd ++ renameProgram fieldEquiv (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4))
    (joinTapes ExteriorDivReady.prefixROdd old0 nRow0) nRest
  refine ⟨nFull, ?_⟩
  have hnew_sh : divHeadB1NC = (ExteriorDivReady.prefixWOdd ++ renameProgram fieldEquiv cutRow0_B1) ++
      (renameProgram fieldEquiv
        (PackCutOdd.cutRowOdd 62 47 450 465 23 90 2 ++
        (PackCutOdd.cutRowOdd 47 32 465 480 31 93 2 ++
        (PackCutOdd.cutRowOdd 32 22 480 490 37 96 1 ++
        (PackCutOdd.cutRowOdd 22 12 490 500 42 98 1 ++ StairSchedule.forwardLast StairConcreteAssembly.checkpointPrimitives)))) ++
        WindowFieldParity.setup ++ betweenOddNC ++ WindowFieldParity.setup ++ post) := by
    simp only [divHeadB1NC, divBeforeB1NC, entryFieldHostedCutNCB1, entryLowPrefixCutUB1, entryTailPrefixCutB1,
      ExteriorDivReady.prefixWOdd, ExteriorDivReady.beginW, WindowStartStates.opening, ExteriorDivReady.pack,
      ExteriorDivPieces.beforeGroupOdd, betweenOddNC, post, ← ExteriorPorts.placedShape, StairField13V3.fieldRename_append,
      Six505.rename_append, List.append_assoc]
  have hold_sh : OddStockLockstep.stockOddDivHeadCutNC =
      (ExteriorDivReady.prefixROdd ++ renameProgram fieldEquiv (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4)) ++
      (renameProgram fieldEquiv
        (PackCutOdd.cutRowOdd 62 47 450 465 23 90 2 ++
        (PackCutOdd.cutRowOdd 47 32 465 480 31 93 2 ++
        (PackCutOdd.cutRowOdd 32 22 480 490 37 96 1 ++
        (PackCutOdd.cutRowOdd 22 12 490 500 42 98 1 ++ StairSchedule.forwardLast StairConcreteAssembly.checkpointPrimitives)))) ++
        StairSchedule.paritySetup ++ betweenOddNC ++ StairSchedule.paritySetup ++ post) := by
    rw [ExteriorDivReady.stockOddShapeCutNC]
    simp only [WindowReturningTail.program, preOddCutU, rawTailOddCut, Six505.rename_append, List.append_assoc]
  rw [hnew_sh, hold_sh, run_append (ExteriorDivReady.prefixWOdd ++ renameProgram fieldEquiv cutRow0_B1),
      run_append ExteriorDivReady.prefixWOdd, joined, joined]
  simp only [measurementCount_append, List.take_take, List.drop_drop]
  rw [Nat.min_eq_left (by omega), run_take]
  have hmRow0_eq : List.drop (measurementCount ExteriorDivReady.prefixWOdd)
      (List.take (measurementCount ExteriorDivReady.prefixWOdd + measurementCount (renameProgram fieldEquiv cutRow0_B1)) m) = mRow0 := by
    simp only [mRow0, mAfterPre, List.drop_take, Nat.add_sub_cancel_left]
  have hmRest_eq : List.drop (measurementCount ExteriorDivReady.prefixWOdd + measurementCount (renameProgram fieldEquiv cutRow0_B1)) m = mRest := by
    simp only [mRest, mAfterPre, List.drop_drop]
  rw [hmRow0_eq, hmRest_eq]
  exact pair86_pull phaseHost phaseFix (fun q hq => (bank86_fixed q hq).1) pair86_end

theorem divisionB1NC_odd : SqOddContract.EntryCorrectOddNC divisionB1NC := by
  intro hn hl ho hf x Y hx0 hx s tOdd m input hg hs phase eq val
  let tStd := OddStockLockstep.stdOfOdd tOdd Y
  have hag := ECDSAAdd.Entrant.StairPacket.WindowKernelReplay.stdOfOdd_agree tOdd Y
  let FStd : EntryFrame tStd :=
    ⟨hn, hl, ho, hf, x, Y, hx0, hx, s, input, hg, hs, phase,
      fun q hq => (hag.2 q hq).symm.trans (eq q hq), ECDSAAdd.Entrant.StairPacket.WindowKernelReplay.stdOfOdd_val tOdd Y⟩
  obtain ⟨head, v⟩ := entryOddB1NC hn hl ho hf x Y hx0 hx s tOdd m input hg hs phase eq val
  obtain ⟨nOld, Yh, hAgHead, hValOdd, hValOld⟩ :=
    OddStockLockstep.stockOddDivHeadCutNC_agree_oldDivHead FStd hag val head
  obtain ⟨s0, enc, st0, hpool0⟩ := WindowStockHead.div_endpoint FStd nOld
  rw [congrArg (Rolling1588TickGap.forward false 1) (show (505 : Nat) = 440 + 65 from rfl)] at hpool0
  have hpoolOdd : StockInverseReplay.poolEq
      (pullState phaseHost (run OddStockLockstep.stockOddDivHeadCutNC head tOdd))
      (run (Rolling1588TickGap.forward false 1 (440 + 65)) enc s0) := by
    intro q hq
    have hq_notR : phaseHost q ∉ OddStockLockstep.fieldR :=
      OddStockLockstep.fieldR_disjoint_pool (phaseHost q) (Stair44DivTerm.host_pool q (List.mem_toFinset.mp hq))
    rw [ECDSAAdd.Entrant.StairPacket.WindowKernelReplay.pullState_basis_tail]
    have hhp := hpool0 q hq
    rw [ECDSAAdd.Entrant.StairPacket.WindowKernelReplay.pullState_basis_tail] at hhp
    exact (hAgHead.2 (phaseHost q) hq_notR).trans hhp
  obtain ⟨oldB, hclose⟩ := TailB1WalkEndpoints.closedFalseB1 65 x hx0 hx (by decide) s0
    (pullState phaseHost (run divHeadB1NC m tOdd))
    (pullState phaseHost (run OddStockLockstep.stockOddDivHeadCutNC head tOdd))
    (m.drop (measurementCount divHeadB1NC)) enc st0 v hpoolOdd
  let suffix := (m.drop (measurementCount divHeadB1NC)).drop (measurementCount (backwardFalseB1 65))
  let post := FlagEntry.pfx (measurementCount (Stair44WalkRun.backward false (425 + 65))) oldB ++ suffix
  have hdiv_eq : run divisionB1NC m tOdd =
      run (renameProgram phaseHost (Stair44WalkRun.backward false 490 ++
        renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base)))
        post (run OddStockLockstep.stockOddDivHeadCutNC head tOdd) := by
    rw [divB1NC_head_split, run_append divHeadB1NC, run_take]
    apply MappedCompressed.pullState_perm_injective phaseHost
    rw [run_rename _ phaseHost.injective, run_rename _ phaseHost.injective,
        congrArg (Stair44WalkRun.backward false) (show (490 : Nat) = 425 + 65 from rfl)]
    dsimp only [post]
    rw [Stair44PointSecond.joinRecords, run_append, run_take]
    exact congrArg (run (renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base)) suffix) hclose
  let mFull := WindowFieldJourney.joinTapes oldDivHead nOld post
  have hold_eq : run Stair44Kernel.division mFull tStd =
      run (renameProgram phaseHost (Stair44WalkRun.backward false 490 ++
        renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base)))
        post (run oldDivHead nOld tStd) := by
    rw [old_div_head_split, WindowFieldJourney.joined]
  have hout := OddStockLockstep.divNCOut_run _ OddStockLockstep.divRawTail_notFieldR
    ⟨Yh, hAgHead, hValOdd, hValOld⟩ post
  rw [← hdiv_eq, ← hold_eq] at hout
  obtain ⟨Yh', hAg, hRo, hRs⟩ := hout
  have old := Stair44Kernel.division_correct hn hl ho hf x Y hx0 hx s tStd mFull input hg hs phase
    (fun q hq => (hag.2 q hq).symm.trans (eq q hq)) (ECDSAAdd.Entrant.StairPacket.WindowKernelReplay.stdOfOdd_val tOdd Y)
  have h2 : 2 * Yh' = skywalkArithmeticResult true x Y := ZMod.val_injective _ (hRs.symm.trans old.2.1)
  have hY : Yh' = skywalkArithmeticResult true x Y / 2 := by
    rw [← h2, mul_div_cancel_left₀ _ (by decide : (2 : Fp) ≠ 0)]
  dsimp only
  refine ⟨hAg.1.trans old.1, ?_, fun q hq => (hAg.2 q hq).trans (old.2.2 q hq)⟩
  rw [hRo, hY]; rfl

theorem exitOddB1NC (k : Nat) {s t : State} (F : ExitFrame k s)
    (hag : OddStockLockstep.AgreeOutsideR t s)
    (hval : regValue OddStockLockstep.fieldR t.basis = P1Life.oddWord (F.Y / 2))
    (m : List Bool) :
    ∃ old, Paired true F.x (pullState phaseHost (run mulHeadB1NC m t))
      (pullState phaseHost (run OddStockLockstep.stockOddMulHeadNC old t))
      (StockRowVector.rows F.x p) := by
  let beginWB1 := renameProgram phaseHost (openWalkFalseB1 64 ++ Stair44Outer.forwardEnd)
  let mRef0 := FlagEntry.pfx (measurementCount (Stair44Kernel.openR false 489)) m ++ m.drop (measurementCount (openWalkFalseB1 64))
  have hbeg86 : Paired86 false F.x (run beginWB1 m t) (run Stair44Kernel.mulLead mRef0 t) (StockRowVector.rows F.x p) := by
    apply pair86_unpull phaseHost phaseFix (fun q hq => (bank86_fixed q hq).1)
    dsimp only [beginWB1, mRef0]
    rw [Stair44Kernel.mulLead, run_rename _ phaseHost.injective, run_rename _ phaseHost.injective,
      OddStockLockstep.mulPullPhaseHost_odd k F hag, show Stair44Kernel.finishM = Stair44Outer.forwardEnd from rfl,
      run_append (openWalkFalseB1 64), run_take, Stair44PointSecond.joinRecords]
    have hfw : Paired86 false F.x
        (run (openWalkFalseB1 64) m t)
        (run (Stair44Kernel.openR false 489) m t) (StockRowVector.rows F.x p) := by
      let m0 := m.take (measurementCount Stair44Kernel.firstR)
      have hin_t : SkywalkArithmeticInput base F.x (regValue OddStockLockstep.fieldR t.basis) t.basis :=
        FrontierEntry1591Kernel.paired_input F.x F.Y.val s t F.input hag.2
      have hst := Rolling1588.Integer.stage_one base false F.x p _
        (FrontierEntry1591Native.caller_first_stageW base F.sharedNodup F.x _ F.x_pos F.x_lt t m0 hin_t)
      have hpull_first : pullState Stair44WalkMap.first t = t := by
        have hs := ECDSAAdd.Entrant.StairPacket.WindowStartStates.fixed F.x F.Y.val s F.input
        apply State.extensionality _ _ (by rfl)
        funext q
        change t.basis (Stair44WalkMap.first q) = t.basis q
        by_cases hr : q ∈ OddStockLockstep.fieldR
        · rw [WindowPointSecond.walkFirst_fix_numerator q hr]
        · have hnr : Stair44WalkMap.first q ∉ OddStockLockstep.fieldR := fun hm =>
            hr (Stair44WalkMap.first.injective (WindowPointSecond.walkFirst_fix_numerator _ hm) ▸ hm)
          rw [hag.2 _ hnr, hag.2 _ hr]; exact congrFun (congrArg State.basis hs) q
      have heq := run_rename Stair44WalkMap.first Stair44WalkMap.first.injective (FrontierEntry1591Native.forward base) m0 t
      rw [hpull_first] at heq
      simp only [openWalkFalseB1, Stair44Kernel.openR, run_append]
      exact TailB1WalkEndpoints.openedFalseB1 64 F.x F.x_pos F.x_lt (by decide) _ _ _ hst heq
    have hfe22 : Clear Stair44Outer.forwardEnd := ExteriorPorts.forwardEnd_free
    have hfe86 : avoids Stair44Outer.forwardEnd bank86 := by
      have h := Seg87Core.bank86_clear_before_row0_mul.1
      intro q hq used; apply h q hq
      rw [renameProgram_support]; exact Finset.mem_image.mpr ⟨q, used, (bank86_fixed q (List.mem_toFinset.mp hq)).1⟩
    exact hfw.through Stair44Outer.forwardEnd hfe22 hfe86 _
  let leadPreW := WindowFieldParity.setup ++ beforeParityOddNC ++ WindowFieldParity.setup ++
    (StairSchedule.hostedX ++ WindowParityCaller.signWin ++
      renameProgram fieldEquiv
        (StairSchedule.reverseLast StairConcreteAssembly.checkpointPrimitives ++
          PackCutOddExit.cutRowOddPk 22 12 490 500 42 98 1 ++
          PackCutOddExit.cutRowOddPk 32 22 480 490 37 96 1 ++
          PackCutOddExit.cutRowOddPk 47 32 465 480 31 93 2 ++
          PackCutOddExit.cutRowOddPk 62 47 450 465 23 90 2))
  let leadPreR := StairSchedule.paritySetup ++ beforeParityOddNC ++ StairSchedule.paritySetup ++
    (StairSchedule.hostedX ++ WindowParityCaller.signWin ++
      renameProgram fieldEquiv
        (StairSchedule.reverseLast StairConcreteAssembly.checkpointPrimitives ++
          PackCutOddExit.cutRowOddPk 22 12 490 500 42 98 1 ++
          PackCutOddExit.cutRowOddPk 32 22 480 490 37 96 1 ++
          PackCutOddExit.cutRowOddPk 47 32 465 480 31 93 2 ++
          PackCutOddExit.cutRowOddPk 62 47 450 465 23 90 2))
  have hlead_pass : Relates leadPreW leadPreR (fun a r => Paired86 false F.x a r (StockRowVector.rows F.x p))
      (fun a r => Paired86 false F.x a r (StockRowVector.rows F.x p)) := by
    have h86 := Seg87Core.bank86_clear_before_row0_mul
    have h22_bg : Clear (StairSchedule.hostedX ++ WindowParityCaller.signWin ++
        renameProgram fieldEquiv
          (StairSchedule.reverseLast StairConcreteAssembly.checkpointPrimitives ++
            PackCutOddExit.cutRowOddPk 22 12 490 500 42 98 1 ++
            PackCutOddExit.cutRowOddPk 32 22 480 490 37 96 1 ++
            PackCutOddExit.cutRowOddPk 47 32 465 480 31 93 2 ++
            PackCutOddExit.cutRowOddPk 62 47 450 465 23 90 2)) := by
      intro q hq used; apply WindowExitReady.beforeOddS q hq
      have hcp : StairField13V3Clean.cp = StairConcreteAssembly.checkpointPrimitives := rfl
      rw [beforeGroupOddS, ExteriorPorts.placedShape, hcp]
      simp only [Six505.rename_append, wires_append, Finset.mem_union] at used ⊢
      repeat' (rcases used with used | used)
      all_goals first | exact used | simp only [Finset.mem_union, used, true_or, or_true]
    have pass86 : ∀ {P : Program}, Clear P → avoids P bank86 →
        Relates P P (fun a r => Paired86 false F.x a r (StockRowVector.rows F.x p))
          (fun a r => Paired86 false F.x a r (StockRowVector.rows F.x p)) :=
      fun c22 c86 a r h u => ⟨u, h.through _ c22 c86 u⟩
    have par86 : Relates WindowFieldParity.setup StairSchedule.paritySetup
        (fun a r => Paired86 false F.x a r (StockRowVector.rows F.x p))
        (fun a r => Paired86 false F.x a r (StockRowVector.rows F.x p)) :=
      fun a r h u => ⟨u, setup_through86 h u u⟩
    exact ExteriorPorts.compose (ExteriorPorts.compose (ExteriorPorts.compose par86
      (pass86 WindowExitOuter.preOddNC h86.2.1)) par86) (pass86 h22_bg h86.2.2)
  let m1 := m.drop (measurementCount beginWB1)
  let mLead := m1.take (measurementCount leadPreW)
  let mAfterLead := m1.drop (measurementCount leadPreW)
  let mRow0 := mAfterLead.take (measurementCount (renameProgram fieldEquiv cutRow0Pk_B1))
  let mAfterRow0 := mAfterLead.drop (measurementCount (renameProgram fieldEquiv cutRow0Pk_B1))
  obtain ⟨nLead, pair86_lead⟩ := hlead_pass _ _ hbeg86 mLead
  have href_lead : run leadPreR nLead (run Stair44Kernel.mulLead mRef0 t) =
      run (StairField2V3Replay.exitReferenceOpening ++ leadPreR)
        (joinTapes StairField2V3Replay.exitReferenceOpening mRef0 nLead) t := by
    rw [joined, OddStockLockstep.leadM_odd k F hag]
  obtain ⟨nRow0, pair22_cut21⟩ := Seg87Core.cutRow0_mul_step k F hag hval
    (run leadPreW mLead (run beginWB1 m t)) (run leadPreR nLead (run Stair44Kernel.mulLead mRef0 t))
    (joinTapes StairField2V3Replay.exitReferenceOpening mRef0 nLead) mRow0 href_lead pair86_lead
  let u21 := joinTapes (StairField2V3Replay.exitReferenceOpening ++ leadPreR)
    (joinTapes StairField2V3Replay.exitReferenceOpening mRef0 nLead) nRow0
  have hcut21_ocut : WindowExitReplay.RCutOdd F.x (StockRowVector.rows F.x p)
      (run (renameProgram fieldEquiv cutRow0Pk_B1) mRow0 (run leadPreW mLead (run beginWB1 m t)))
      (run (renameProgram fieldEquiv (PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4)) nRow0
        (run leadPreR nLead (run Stair44Kernel.mulLead mRef0 t))) := by
    refine ⟨pair22_cut21, ?_⟩
    have hsh : (StairField2V3Replay.exitReferenceOpening ++ leadPreR) ++
        renameProgram fieldEquiv (PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4) =
        OddStockLockstep.stockOddMulPrefix21NC := by
      have hcp : StairField13V3Clean.cp = StairConcreteAssembly.checkpointPrimitives := rfl
      simp only [OddStockLockstep.stockOddMulPrefix21NC, OddStockLockstep.stockOddMulLeadingNC,
        OddStockLockstep.stockOddMulBeforeParityNC, OddStockLockstep.stockOddMulBeforeGroup,
        leadPreR, beforeParityOddNC, hcp, ← ExteriorPorts.placedShape, StairField13V3.fieldRename_append, Six505.rename_append, List.append_assoc]
    have h := (OddStockLockstep.stockOddMulNC_cut21 k F hag hval u21).2
    rw [← hsh, joined, ← href_lead] at h
    exact h
  have hkeep := ExteriorPorts.pass (rows := fieldRows (StockRowVector.rows F.x p)) (cs := WindowExitReplay.C1)
    (P := afterGroupOdd ++ WindowExitStages.unpack)
    (fun q h => WindowExitOuter.endPartOdd q ((whole_iff q).mp h))
  obtain ⟨nTail, outFits⟩ := (ExteriorPorts.compose (ECDSAAdd.Entrant.StairPacket.WindowExitReplay.windowOddRel F.x (StockRowVector.rows F.x p)) hkeep)
    _ _ hcut21_ocut mAfterRow0
  let nFull := joinTapes (Stair44Kernel.mulLead ++ leadingOddNC StairSchedule.paritySetup)
    (joinTapes (Stair44Kernel.mulLead ++ leadPreR) (joinTapes Stair44Kernel.mulLead mRef0 nLead) nRow0) nTail
  have hpaired := fitsPull phaseHost phaseHost.injective phaseFix outFits
  obtain ⟨nOld, hAg, _⟩ := OddStockLockstep.stockOddMulHeadNC_agree_oldMulHead k F hag hval nFull
  have nativeOld := WindowEndBytes.mul_native425 k F nOld
  have nativeOdd : ∀ b, nativeAt true b (StockRowVector.rows F.x p b)
      (pullState phaseHost (run OddStockLockstep.stockOddMulHeadNC nFull t)) := by
    intro b i
    have hnotR : phaseHost (siteAt b i) ∉ OddStockLockstep.fieldR :=
      OddStockLockstep.fieldR_disjoint_pool _
        (Stair44DivTerm.host_pool _ (List.mem_toFinset.mp (StockInverseReplay.archives_pool _ (StockArchiveBanks.mem b i))))
    have hb := nativeOld.bytes b i
    rw [ECDSAAdd.Entrant.StairPacket.WindowExitReplay.pullState_basis_exit] at hb ⊢
    exact (hAg.2 (phaseHost (siteAt b i)) hnotR).trans hb
  refine ⟨nFull, ?_⟩
  have hmul_eq : run mulHeadB1NC m t =
      run (WindowExitReplay.gW ++ (afterGroupOdd ++ WindowExitStages.unpack)) mAfterRow0
        (run (renameProgram fieldEquiv cutRow0Pk_B1) mRow0
          (run leadPreW mLead (run beginWB1 m t))) := by
    have hsh : mulHeadB1NC = (((beginWB1 ++ leadPreW) ++ renameProgram fieldEquiv cutRow0Pk_B1) ++
        (WindowExitReplay.gW ++ (afterGroupOdd ++ WindowExitStages.unpack))) := by
      simp only [mulHeadB1NC, mulBeforeB1NC, exitFieldHostedNCB1, exitLowSuffixUB1, exitHeadSuffixB1,
        beginWB1, leadPreW, beforeParityOddNC, WindowExitReplay.gW, afterGroupOdd, WindowExitStages.unpack,
        ← ExteriorPorts.placedShape, StairField13V3.fieldRename_append, Six505.rename_append, List.append_assoc]
    rw [hsh, run_append ((beginWB1 ++ leadPreW) ++ renameProgram fieldEquiv cutRow0Pk_B1),
        run_append (beginWB1 ++ leadPreW), run_append beginWB1]
    simp only [measurementCount_append, List.take_take, List.drop_drop, Nat.add_assoc]
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), run_take]
    have hmLead_eq : List.drop (measurementCount beginWB1)
        (List.take (measurementCount beginWB1 + measurementCount leadPreW) m) = mLead := by
      simp only [mLead, m1, List.drop_take, Nat.add_sub_cancel_left]
    have hmRow0_eq : List.drop (measurementCount beginWB1 + measurementCount leadPreW)
        (List.take (measurementCount beginWB1 + (measurementCount leadPreW + measurementCount (renameProgram fieldEquiv cutRow0Pk_B1))) m) = mRow0 := by
      simp only [mRow0, mAfterLead, m1, List.drop_drop, List.drop_take, Nat.add_assoc]
      rw [show measurementCount beginWB1 + (measurementCount leadPreW + measurementCount (renameProgram fieldEquiv cutRow0Pk_B1)) -
        (measurementCount beginWB1 + measurementCount leadPreW) = measurementCount (renameProgram fieldEquiv cutRow0Pk_B1) by omega]
    have hmAfter_eq : List.drop (measurementCount beginWB1 + (measurementCount leadPreW + measurementCount (renameProgram fieldEquiv cutRow0Pk_B1))) m = mAfterRow0 := by
      simp only [mAfterRow0, mAfterLead, m1, List.drop_drop, Nat.add_assoc]
    rw [hmLead_eq, hmRow0_eq, hmAfter_eq]
  have hstk_eq : run OddStockLockstep.stockOddMulHeadNC nFull t =
      run (WindowExitReplay.gROdd ++ (afterGroupOdd ++ WindowExitStages.unpack)) nTail
        (run (renameProgram fieldEquiv (PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4)) nRow0
          (run leadPreR nLead (run Stair44Kernel.mulLead mRef0 t))) := by
    have hsh : OddStockLockstep.stockOddMulHeadNC =
        ((Stair44Kernel.mulLead ++ leadingOddNC StairSchedule.paritySetup) ++
          (WindowExitReplay.gROdd ++ (afterGroupOdd ++ WindowExitStages.unpack))) := by
      simp only [OddStockLockstep.stockOddMulHeadNC, OddStockLockstep.stockOddMulLeadingNC,
        OddStockLockstep.stockOddMulBeforeParityNC, OddStockLockstep.stockOddMulBeforeGroup,
        OddStockLockstep.stockOddMulAfterGroup, leadingOddNC, beforeParityOddNC, beforeGroupOddS,
        WindowExitReplay.gROdd, afterGroupOdd, WindowExitStages.unpack,
        JointOdd1588.hostedFirstPacketOdd, StairConcreteAssembly.hostPlan, StairField13V3.fieldRename_append, List.append_assoc]
    have hlsh : Stair44Kernel.mulLead ++ leadingOddNC StairSchedule.paritySetup =
        (Stair44Kernel.mulLead ++ leadPreR) ++ renameProgram fieldEquiv (PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4) := by
      have hcp : StairField13V3Clean.cp = StairConcreteAssembly.checkpointPrimitives := rfl
      simp only [leadingOddNC, beforeGroupOddS, leadPreR, hcp, ← ExteriorPorts.placedShape, StairField13V3.fieldRename_append, Six505.rename_append, List.append_assoc]
    rw [hsh, joined, hlsh, joined, joined]
  rw [hmul_eq, hstk_eq]
  rw [hstk_eq] at nativeOdd
  exact pairFinished hpaired nativeOld.ids nativeOdd

theorem multiplicationB1NC_odd :
    ∀ k, k < p → SqOddContract.ExitMatchesOddNC (renameProgram Stair44Kernel.outMap.symm (multiplicationB1NC k)) k := by
  intro k hk hn hlo ho hf x Y hx0 hx s t m input hg0 hs0 hph hsame hval
  let F : ExitFrame k s := ⟨hk, hn, hlo, ho, hf, x, Y, hx0, hx, input, hg0, hs0⟩
  have hag : OddStockLockstep.AgreeOutsideR t s := ⟨hph, hsame⟩
  have hval' : regValue OddStockLockstep.fieldR t.basis = P1Life.oddWord (F.Y / 2) := hval
  obtain ⟨head, v⟩ := exitOddB1NC k F hag hval' (m.take (measurementCount mulHeadB1NC))
  obtain ⟨nOld, hAgHead, hValHead⟩ := OddStockLockstep.stockOddMulHeadNC_agree_oldMulHead k F hag hval' head
  have hEndOdd : Endpoint425True x (pullState phaseHost (run OddStockLockstep.stockOddMulHeadNC head t)) := by
    obtain ⟨s0, enc, st, hpool⟩ := WindowStockHead.mul_endpoint425 k F nOld
    refine ⟨s0, enc, st, fun q hq => ?_⟩
    have hq_notR : phaseHost q ∉ OddStockLockstep.fieldR :=
      OddStockLockstep.fieldR_disjoint_pool (phaseHost q) (Stair44DivTerm.host_pool q (List.mem_toFinset.mp hq))
    rw [ECDSAAdd.Entrant.StairPacket.WindowKernelReplay.pullState_basis_tail]
    have hhp := hpool q hq
    rw [ECDSAAdd.Entrant.StairPacket.WindowKernelReplay.pullState_basis_tail] at hhp
    exact (hAgHead.2 (phaseHost q) hq_notR).trans hhp
  obtain ⟨post, htail⟩ := WindowKernelReplay.tailTrue425 x hx0 hx
    (run mulHeadB1NC (m.take (measurementCount mulHeadB1NC)) t)
    (run OddStockLockstep.stockOddMulHeadNC head t)
    (renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k))
    (m.drop (measurementCount mulHeadB1NC)) v hEndOdd
  have hmul_eq : run (multiplicationB1NC k) m t =
      run (renameProgram phaseHost ((WindowWalkCosts.firstUnpackTail ++ Stair44WalkRun.backward true 409) ++
        renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k)))
        post (run OddStockLockstep.stockOddMulHeadNC head t) := by
    rw [mulB1NC_head_split k, run_append mulHeadB1NC]; exact htail
  let mFull := WindowFieldJourney.joinTapes oldMulHead425 nOld post
  have hold_eq : run (Stair44Kernel.multiplication k) mFull s =
      run (renameProgram phaseHost ((WindowWalkCosts.firstUnpackTail ++ Stair44WalkRun.backward true 409) ++
        renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k)))
        post (run oldMulHead425 nOld s) := by
    rw [WindowMiddleContract.old_mul_head_split425 k, WindowFieldJourney.joined]
  have hAgFull : OddStockLockstep.AgreeOutsideR
      (run (multiplicationB1NC k) m t) (run (Stair44Kernel.multiplication k) mFull s) := by
    rw [hmul_eq, hold_eq]
    exact OddStockLockstep.agreeOutsideR_disjoint _ (OddStockLockstep.mulRawTail425_notFieldR k) hAgHead post
  have hValFull : regValue OddStockLockstep.fieldR (run (multiplicationB1NC k) m t).basis =
      P1Life.oddWord (Y * (x : Fp) / 2) := by
    rw [hmul_eq, ECDSAAdd.Entrant.StairPacket.WindowKernelReplay.regValue_run_disjoint_R_tail _ (OddStockLockstep.mulRawTail425_notFieldR k) post]
    exact hValHead
  have hren := run_rename Stair44Kernel.outMap.symm Stair44Kernel.outMap.symm.injective (multiplicationB1NC k) m t
  rw [WindowKernelReplay.outMap_clean_odd F hag] at hren
  have hout_eq : run (renameProgram Stair44Kernel.outMap.symm (multiplicationB1NC k)) m t =
      pullState Stair44Kernel.outMap (run (multiplicationB1NC k) m t) := by
    have h1 := congrArg (pullState Stair44Kernel.outMap) hren
    rwa [ECDSAAdd.Entrant.StairPacket.WindowKernelReplay.unpull_symm] at h1
  have hold_eq_m : run (Stair44Kernel.multiplication k) mFull s = run (Stair44Kernel.multiplication k) m s :=
    State.extensionality _ _ ((WindowKernelReplay.old_phase k F mFull).trans (WindowKernelReplay.old_phase k F m).symm)
      (Arithmetic.run_basis_records _ _ _ _ _ rfl)
  have href_eq : pullState Stair44Kernel.outMap (run (Stair44Kernel.multiplication k) mFull s) =
      ParityEven.put (run (ParityXExitInverse23Kernel.kernelX k) m s)
        ParityXExitInverse23Kernel.pkP (s.basis (base 2400) && decide (k < x)) := by
    rw [hold_eq_m, Stair44Kernel.mul_run k F m, ECDSAAdd.Entrant.StairPacket.WindowKernelReplay.unpull_symm]
    exact StairCallerReplay.hostedExit_pw Stair44Kernel.hostReplay k hk hn hlo ho hf x Y hx0 hx s m input hg0 hs0
  dsimp only
  rw [hout_eq, ← href_eq]
  refine ⟨by rw [ECDSAAdd.Entrant.StairPacket.WindowKernelReplay.pullState_phase_tail, ECDSAAdd.Entrant.StairPacket.WindowKernelReplay.pullState_phase_tail]; exact hAgFull.1, ?_, ?_⟩
  · exact (ECDSAAdd.Entrant.StairPacket.WindowKernelReplay.regValue_pull_eq_R_tail (⇑Stair44Kernel.outMap) OddStockLockstep.outMap_fix_fieldR _).trans hValFull
  · intro q hq
    have hnr : Stair44Kernel.outMap q ∉ OddStockLockstep.fieldR := fun hmem => by
      have hfix := OddStockLockstep.outMap_symm_fix_fieldR (Stair44Kernel.outMap q) hmem
      rw [Equiv.symm_apply_apply] at hfix
      exact hq (hfix.symm ▸ hmem)
    rw [ECDSAAdd.Entrant.StairPacket.WindowKernelReplay.pullState_basis_tail, ECDSAAdd.Entrant.StairPacket.WindowKernelReplay.pullState_basis_tail]
    exact hAgFull.2 (Stair44Kernel.outMap q) hnr

theorem contractsB1NC : TailB1Kernel.ContractsB1NC :=
  ⟨divSitesB1NC,
   StairPacket.WindowReleaseProof.multiplication 0 StairPacket.ExteriorCaller.exitFieldHosted_corrected,
   mulSitesB1NC, divisionB1NC_odd, multiplicationB1NC_odd, WindowParityCaller.squareNC_correct⟩

end ECDSAAdd.Entrant.StairPacket.TailB1Replay

end


section
/-! ### Section 5: `TailB1Dialog` & `TailB1Release.certificateB1NC` + Final `ECDSAAdd.Entrant` -/

namespace ECDSAAdd.Entrant.StairPacket.TailB1Dialog


open ECDSAAdd Arithmetic RecordedQuantum MeasuredCodec5 Baselines Secp256k1 ControlledPointLayout
  InputSentinel CompressedPointDialog CompressedAllocation CompressedFieldSupport
  EntryFuse EntryFuseFinite ExitFusionResearch FrontierEntry1591Callers BalancedField
  Challenge ParityCarry FlagEntry ParityFinalBothInverse23Out ParityEven ParityUniform
open FlagExit FlagTop FlagTop2 ControlPointEncodingDevelop ControlGenericPointDevelop
open ParityXExitInverse23Kernel ParityStageBothInverse23 A161Generic ParityXEntry
open MappedCompressed Stair44PointMap
open Stair44Kernel Stair44PlacedHead Stair44PointDivision Stair44PointSecond
open StairSemanticFinal StairConcreteAssembly
open AboveFieldTagDevelop.LT11Final AboveFieldPointDevelop.LT11Final
open StairPacket.TailB1 StairPacket.TailB1Kernel

set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

attribute [local irreducible] run measurementCount wires renameProgram fastConstAdd fusedY

private def partB1NC (cx cy : Fp) : Program :=
  Stair44PlacedHead.routed (-cx) (-cy) ++ divideB1NC

private def secondB1NC (P : Program) (cy cx : Fp) : Program :=
  P ++ multiplyB1NC cx.val ++ encodeY (EntryFuseOdd.exitYAllOdd layout cy)

private def logicalB1 (cx cy : Fp) : Program := renameProgram outer.symm (genericB1NC cx cy)
private def blockB1 (cx cy : Fp) : Program := renameProgram (FlagTop.rho layout) (logicalB1 cx cy)
private def borrowB1 (cx cy : Fp) : Program := renameProgram (Equiv.swap layout.doubleSelect layout.control) (blockB1 cx cy)
private def middleB1 (C : Point) (cx cy : Fp) : Program :=
  AboveFieldPointDevelop.encode C ++ AboveFieldPointDevelop.eraseB ++ borrowB1 cx cy ++ AboveFieldPointDevelop.loadB ++ AboveFieldPointDevelop.decode C
private def finiteLogB1 (C : Point) (cx cy : Fp) : Program :=
  FlagTop.stageNew layout C (pkW layout) ++ middleB1 C cx cy ++ ControlPointEncodingDevelop.borrowOut C
private def wrapperB1 (C : Point) (cx cy : Fp) : Program :=
  renameProgram (Wrapper5.U layout) (finiteLogB1 C cx cy)

theorem stageB1NC (H : TailB1Kernel.ContractsB1NC) (cx cy X Y : Fp) (G : Bool) (s : State) (m : List Bool)
    (v : PointDialogValues layout X Y G s.basis s.basis) (hx : X + (if G then -cx else 0) ≠ 0) :
    let e := if s.basis layout.core.generic then decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false
    let u := run (partB1NC cx cy) m (pullState Stair44PointMap.outer.symm (put s (pkW layout) e))
    u.phase = s.phase ∧ SqOddContract.PointDialogValuesOdd layout (X + (if G then -cx else 0))
      ((Y + (if G then -cy else 0)) / (X + (if G then -cx else 0))) G s.basis u.basis := by
  intro e u
  let P := fastConstAdd layout layout.point.x (-cx) ++ EntryFuseOdd.entryYAllOdd layout (-cy)
  let F := E1QubitPlacement.tickF layout
  let K := FrontierEntry1591Callers.entry divisionB1NC layout
  let Hm := Stair44PlacedHead.routed (-cx) (-cy)
  let r := m.drop (measurementCount Hm)
  have config := MappedCompressed.LaneA.laneLogical_config
  have above : History5.HistoryAbove base := by intro j hj; simp [base]
  have add := fastStep_addX layout layout_widths layout_nodup X Y G s.basis (-cx)
  have div := OddOuterBridge.division_stepD_oddNC divisionB1NC H.divSites H.enter
    layout layout_widths layout_nodup config.1 above config.2.1 config.2.2
    (X + (if G then -cx else 0)) Y (-cy) G s.basis hx
  have joint := add.seq div
  have equiv : (fastConstAdd layout layout.point.x (-cx) ++ (EntryFuseOdd.entryYAllOdd layout (-cy) ++ K)) = P ++ K :=
    (List.append_assoc _ _ _).symm
  rw [equiv] at joint
  have ans := joint s (pfx (measurementCount P) [] ++ (pfx (measurementCount Stair44Splits.tick) [] ++ r)) v
  rw [run_pre, show K = Stair44Splits.tick ++ divideB1NC from divB1NC_split, run_pre,
    show Stair44Splits.tick = renameProgram Stair44PointMap.integerFirst F from rfl,
    encodedTick _ _ (OddOuterBridge.prepClean_odd layout layout_widths layout_nodup (-cx) (-cy) X Y G s v)] at ans
  have tr := encoded_head X Y (-cx) (-cy) s (m.take (measurementCount Hm)) v.x v.y v.clean
  dsimp only at tr
  rw [show plain (-cx) (-cy) = EntryFuseOdd.entryYAllOdd layout (-cy) ++ entryXNew layout (pkW layout) (-cx) from rfl,
    OddOuterBridge.head_eq_odd layout layout_widths layout_nodup cx cy X Y G s _ v.x v.y v.generic v.clean (by decide +kernel)] at tr
  have replay : u = run divideB1NC r (pullState Stair44PointMap.integerFirst.symm (run F [] (run P [] s))) := by
    change run (Hm ++ divideB1NC) m _ = _
    rw [run_append]
    exact congrArg (run divideB1NC r) tr
  rw [replay]
  exact ans

theorem fullWordB1NC (H : TailB1Kernel.ContractsB1NC) (k X : Nat) (Y : Fp) (hk : k < p) (hp : 0 < X) (hx : X < p)
    (s t : State) (m : List Bool)
    (sx : regValue layout.point.x s.basis = X) (sy : regValue layout.point.y s.basis = Y.val)
    (sc : regValue layout.dialogPool s.basis = 0)
    (phase : t.phase = s.phase) (same : ∀ q, q ∉ layout.point.y → t.basis q = s.basis q)
    (half : regValue layout.point.y t.basis = EntryFuseOdd.oddWord (Y / 2)) :
    let C := FrontierEntry1591Callers.exit (multiplicationB1NC k) layout
    let out := pullState outer (run C m t)
    let ref := put (run (FrontierEntry1591Callers.exit (kernelX k) layout) m s)
      (wireFn2 layout pkP) (s.basis layout.core.generic && decide (k < X))
    out.phase = ref.phase ∧ regValue layout.point.y out.basis = EntryFuseOdd.oddWord (Y * (X : Fp) / 2) ∧
      ∀ q, q ∉ layout.point.y → out.basis q = ref.basis q := by
  intro C
  rcases placement2 layout layout_widths layout_nodup with ⟨_, dx, dy, g, _, sg, ss, _⟩
  have pk : pkP ∈ callerDomain := by
    have a := E1QubitPlacement.sw_logical 724 (by unfold E1QubitPlacement.Rng; omega)
    exact logical_sub_caller (by simpa [E1QubitPlacement.sw, pkP] using a)
  have config := MappedCompressed.LaneA.laneLogical_config
  have above : History5.HistoryAbove base := by intro j hj; simp [base]
  let normB1 := renameProgram outMap.symm (multiplicationB1NC k)
  have hnormSub : wires normB1 ⊆ callerDomain :=
    StairSemanticFinal.rename_caller outMap.symm ECDSAAdd.Entrant.StairPacket.WindowPointWord.keep (multiplicationB1NC k) (H.mulSites k)
  have W := OddOuterBridge.wordTransferOddNC layout (wireFn2 layout) k callerDomain
    (wireFn2_injOn_caller layout layout_widths layout_nodup) dx dy g (sharedWork_caller layout layout_widths)
    sg ss divisor_caller numerator_caller generic_caller pk X Y s t m sx sy sc phase same half
    normB1 (kernelX k) hnormSub ((kernelX_support k).trans logical_sub_caller)
    (fun a b records input hg hs hph hsame hval =>
      H.exit k hk config.1 above config.2.1 config.2.2 X Y hp hx a b records input hg hs hph hsame hval)
  have place : renameProgram (wireFn2 layout) normB1 = renameProgram outer.symm C :=
    StairPacket.WindowPointWord.transport (wireFn2 layout) outMap.symm outer.symm (multiplicationB1NC k) StairPacket.WindowPointWord.physInv
  have tc : regValue layout.dialogPool t.basis = 0 :=
    (regValue_congr _ _ _ (fun q hq => same q
      ((E1QubitPlacement.lay layout layout_widths layout_nodup q).2.1 hq).2)).trans sc
  have o : pullState outer.symm t = t := by
    have members : ∀ ab ∈ earlyPairs, ab.1 ∈ layout.dialogPool ∧ ab.2 ∈ layout.dialogPool := by decide +kernel
    have f : pullState outer t = t := (clean_chain earlyPairs id t t (fun ab h =>
      ⟨(regValue_zero _ _).mp tc _ (members ab h).1, (regValue_zero _ _).mp tc _ (members ab h).2⟩)).mpr rfl
    have u := congrArg (pullState outer.symm) f
    rw [Stair44PlacedHead.unpull] at u; exact u.symm
  rw [place] at W
  have e := run_rename outer.symm outer.symm.injective C m t
  rw [o] at e
  have e2 := congrArg (pullState outer) e.symm
  have unp : ∀ st, pullState outer (pullState outer.symm st) = st := fun st =>
    State.extensionality _ _ (by rfl) (funext fun q => by
      change st.basis (outer.symm (outer q)) = st.basis q
      rw [outer.symm_apply_apply])
  rw [unp] at e2
  simpa only [← e2] using W

theorem productCutB1NC (H : TailB1Kernel.ContractsB1NC) (cx X Y : Fp) (G : Bool) (origin : BasisState)
    (w v v' : State) (rm : List Bool)
    (values : PointDialogValues layout X Y G origin w.basis) (hp : 0 < X.val)
    (eq : v = pullState integerFirst.symm (run (E1QubitPlacement.tickF layout) [] w))
    (hph : v'.phase = v.phase) (hout : ∀ q, q ∉ layout.point.y → v'.basis q = v.basis q)
    (hy : regValue layout.point.y v'.basis = EntryFuseOdd.oddWord (Y / 2)) :
    let F := E1QubitPlacement.tickF layout
    let d := pfx (measurementCount F) [] ++ rm
    let a := run (FrontierEntry1591Callers.exit (kernelX cx.val) layout) d w
    let out := pullState outer (run (multiplyB1NC cx.val) rm v')
    out.phase = a.phase ∧ regValue layout.point.y out.basis = EntryFuseOdd.oddWord (Y * X / 2) ∧
      ∀ q, q ∉ layout.point.y → out.basis q = (put a (pkW layout) (G && decide (cx.val < X.val))).basis q := by
  intro F d a out
  let w' : State := ⟨w.phase, fun q => if q ∈ layout.point.y then v'.basis q else w.basis q⟩
  have w'same : ∀ q, q ∉ layout.point.y → w'.basis q = w.basis q := fun q hq => by simp only [w', if_neg hq]
  have w'y : regValue layout.point.y w'.basis = EntryFuseOdd.oddWord (Y / 2) :=
    (regValue_congr _ _ v'.basis (fun q hq => by simp only [w', if_pos hq])).trans hy
  have ww := fullWordB1NC H cx.val X.val Y cx.isLt hp X.isLt w w' d values.x values.y values.clean rfl w'same w'y
  have dt : d = pfx (measurementCount Stair44Splits.tick) [] ++ rm :=
    congrArg (fun z => pfx z [] ++ rm) (renameProgram_counts _ _).2.symm
  have tickv : run Stair44Splits.tick [] w = v := by
    rw [show Stair44Splits.tick = renameProgram integerFirst F from rfl, eq]
    exact encodedTick w [] values.clean
  have hmulSites0 : wires (StairPacket.WindowKernelPrograms.multiplication 0) ⊆ callerDomain :=
    StairPacket.WindowReleaseProof.multiplication 0 StairPacket.ExteriorCaller.exitFieldHosted_corrected
  have tickv' : run Stair44Splits.tick [] w' = v' := by
    have ag := StairPacket.WindowPointSecond.agreeOff_run layout.point.y Stair44Splits.tick
      (StairPacket.WindowPointSecond.tick_notY hmulSites0) (a := w') (b := w) rfl w'same []
    apply State.extensionality
    · rw [ag.1, tickv]; exact hph.symm
    · funext q
      by_cases hq : q ∈ layout.point.y
      · rw [run_preserves_outside _ [] w' q (fun hw => StairPacket.WindowPointSecond.tick_notY hmulSites0 q hw hq)]
        simp only [w', if_pos hq]
      · rw [ag.2 q hq, tickv, hout q hq]
  have hrun : run (FrontierEntry1591Callers.exit (multiplicationB1NC cx.val) layout) d w' =
      run (multiplyB1NC cx.val) rm v' := by
    rw [mulB1NC_split, dt, run_pre, tickv']
  have hX : ((X.val : Nat) : Fp) = X := ZMod.natCast_zmod_val X
  have hput_ph : ∀ (st : State) (q : Wire) (b : Bool), (put st q b).phase = st.phase := fun _ _ _ => rfl
  rcases ww with ⟨h1, h2, h3⟩
  have ha_eq : a = run (FrontierEntry1591Callers.exit (kernelX cx.val) layout) d w := rfl
  have hout_eq : out = pullState outer (run (multiplyB1NC cx.val) rm v') := rfl
  rw [hrun, hput_ph, ← ha_eq, ← hout_eq] at h1
  rw [hrun, hX, ← hout_eq] at h2
  rw [hrun, values.generic, pk_wire, ← ha_eq, ← hout_eq] at h3
  exact ⟨h1, h2, h3⟩

theorem actualB1NC (H : TailB1Kernel.ContractsB1NC) (P : Program) (k : Fp) (sq : SqOddContract.SquareOddNC P k)
    (cy cx X Y : Fp) (G : Bool) (origin : BasisState) (s s' : State)
    (v : PointDialogValues layout X Y G origin s.basis)
    (hph : s'.phase = s.phase) (hout : ∀ q, q ∉ layout.point.y → s'.basis q = s.basis q)
    (hy : regValue layout.point.y s'.basis = EntryFuseOdd.oddWord (Y / 2))
    (hx : X - (if G then Y * Y else 0) + (if G then (SquareCarryLoan719BF.K : Fp) else 0) + (if G then k else 0) ≠ 0)
    (m : List Bool) :
    ∃ n, run (secondB1NC P cy cx) m s' = pullState outer.symm (run (secondStageN layout k cy cx) n s) := by
  let square := Stair44Square.program k
  let mul := multiplyB1NC cx.val
  let A := SquareCarryLoan719BF.program layout ++ fastConstAdd layout layout.point.x k
  let Z := X - (if G then Y * Y else 0) + (if G then (SquareCarryLoan719BF.K : Fp) else 0)
  let X' := Z + (if G then k else 0)
  obtain ⟨w, ew⟩ : ∃ z : State, run A [] s = z := ⟨_, rfl⟩
  let F := E1QubitPlacement.tickF layout
  let u := run F [] w
  let sm := m.take (measurementCount P)
  let tail := m.drop (measurementCount P)
  let rm := tail.take (measurementCount mul)
  let ym := tail.drop (measurementCount mul)
  let d := pfx (measurementCount F) [] ++ rm
  obtain ⟨plainOut, ep⟩ : ∃ z : State, run (FrontierEntry1591Callers.exit (kernelX cx.val) layout) d w = z := ⟨_, rfl⟩
  let flag := G && decide (cx.val < X'.val)
  let oldSq := squareEntry layout k
  let oldMul := restXXN layout cx.val
  have sqA := SquareCarryLoan719BF.step layout layout_widths layout_nodup X Y G origin
  have add := fastStep_addX layout layout_widths layout_nodup Z Y G origin k
  have vw : PointDialogValues layout X' Y G origin w.basis := by rw [← ew]; exact ((sqA.seq add) s [] v).2
  have hp : 0 < X'.val := Nat.pos_of_ne_zero (fun eq => hx ((ZMod.val_eq_zero X').mp eq))
  have core : run oldSq [] s = u := stockCut k X Y G origin s w v ew
  have realSquare : run square sm s = pullState integerFirst.symm u := squareCut k X Y G origin s w sm v ew X'.val vw.x X'.isLt vw.clean
  have sqo := sq X Y G origin s s' sm v hph hout hy
  have nw : (pullState outer (run mul rm (run P sm s'))).phase = plainOut.phase ∧
      regValue layout.point.y (pullState outer (run mul rm (run P sm s'))).basis = EntryFuseOdd.oddWord (Y * X' / 2) ∧
      ∀ q, q ∉ layout.point.y → (pullState outer (run mul rm (run P sm s'))).basis q = (put plainOut (pkW layout) flag).basis q := by
    rw [← ep]
    exact productCutB1NC H cx X' Y G origin w (run square sm s) (run P sm s') rm vw hp realSquare sqo.1 sqo.2.2 sqo.2.1
  have o := exitX_correct layout layout_widths layout_nodup cx.val cx.isLt X'.val Y.val X'.isLt hp Y.isLt w d vw.x vw.y vw.clean
  rw [ep] at o
  have oc : regValue layout.dialogPool plainOut.basis = 0 := (regValue_congr _ _ _ (fun q hq =>
    o.2.2.2 q (((E1QubitPlacement.lay layout layout_widths layout_nodup q).2.1 hq).2)
      (((E1QubitPlacement.lay layout layout_widths layout_nodup q).2.1 hq).1))).trans vw.clean
  have oy : regValue layout.point.y plainOut.basis = centerWord ((Y * X') / 2) := by simpa only [ZMod.natCast_zmod_val] using o.2.1
  have stock := rest_pw layout layout_widths layout_nodup k cx X Y G origin s v hx [] rm
  have oldRest : run (restXX layout cx.val) rm (run oldSq [] s) = plainOut := by
    rw [← ep, exit_splitX, show d = pfx (measurementCount F) [] ++ rm from rfl, run_pre, core]
  rw [oldRest] at stock
  let actual := run mul rm (run P sm s')
  have final := OddOuterBridge.pointSecond_rejoin_odd ((Y * X') / 2) cy plainOut actual ym flag oy oc nw.1 nw.2.1 nw.2.2
  refine ⟨pfx (measurementCount oldSq) [] ++ (pfx (measurementCount oldMul) rm ++ ym), ?_⟩
  change run ((P ++ mul) ++ _) m s' = pullState outer.symm (run ((oldSq ++ oldMul) ++ _) _ s)
  rw [tripleRun P mul, chosenRun oldSq oldMul, stock]
  exact final

theorem genericB1NC_replay (H : TailB1Kernel.ContractsB1NC) (cx cy X Y : Fp) (G : Bool)
    (s : State) (e : Bool) (hv : PointDialogValues layout X Y G s.basis s.basis)
    (he : e = (if s.basis layout.core.generic then decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false))
    (hg : pkW layout ≠ layout.core.generic)
    (hx1 : X + (if G then -cx else 0) ≠ 0)
    (hx2 : (X + (if G then -cx else 0)) -
      (if G then ((Y + (if G then -cy else 0)) / (X + (if G then -cx else 0))) *
        ((Y + (if G then -cy else 0)) / (X + (if G then -cx else 0))) else 0) +
      (if G then (SquareCarryLoan719BF.K : Fp) else 0) + (if G then ReflectionE1.correction cx else 0) ≠ 0)
    (m : List Bool) :
    ∃ m', run (genericB1NC cx cy) m (pullState outer.symm (put s (pkW layout) e)) =
      pullState outer.symm (run (genericN layout cx cy) m' (put s (pkW layout) e)) := by
  subst e
  let Hm := partB1NC cx cy
  let H0 := (entryYAll layout (-cy) ++ entryXNew layout (pkW layout) (-cx)) ++ restEntry layout
  let flag := if s.basis layout.core.generic then decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false
  let s0 := put s (pkW layout) flag
  let s1 := run H0 [] s0
  have hv0 := entryStageAll_step layout layout_widths layout_nodup X Y (-cx) (-cy) G s.basis hx1 s (padE layout cy cx []) hv
  rw [← (head_pad layout layout_widths layout_nodup cx cy X Y s hv.x hv.y hv.clean hg).run_eq []] at hv0
  have hv1 := stageB1NC H cx cy X Y G s (m.take (measurementCount Hm)) hv hx1
  have ag := SqOddContract.agree_of_valuesOdd hv1 hv0
  obtain ⟨n, hn⟩ := actualB1NC H (WindowParityCaller.squareNC (ReflectionE1.correction cx))
    (ReflectionE1.correction cx) (H.square _) cy cx _ _ G s.basis s1 _ hv0.2 ag.1 ag.2.1 ag.2.2 hx2 (m.drop (measurementCount Hm))
  refine ⟨pfx (measurementCount H0) [] ++ n, ?_⟩
  have structureEq : genericB1NC cx cy = Hm ++ secondB1NC (WindowParityCaller.squareNC (ReflectionE1.correction cx)) cy cx := by
    simp only [Hm, partB1NC, secondB1NC, genericB1NC, Stair44PlacedHead.routed, OddOuterBridge.routedOdd, List.append_assoc]
  rw [structureEq, run_append, genericN, run_pre]
  exact hn

private theorem routed_genericB1_true (H : TailB1Kernel.ContractsB1NC) (X Y cx cy : Fp) (s : State) (e : Bool)
    (hv : PointDialogValues layout X Y true s.basis s.basis)
    (he : e = (if s.basis layout.core.generic then decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false))
    (hXc : X ≠ cx) (hd : cx - genericX X Y cx cy ≠ 0) (hg : pkW layout ≠ layout.core.generic) (m : List Bool) :
    ∃ m', run (logicalB1 cx cy) m (put s (pkW layout) e) = run (genericN layout cx cy) m' (put s (pkW layout) e) := by
  let a := genericSlope X Y cx cy; let d := cx - genericX X Y cx cy
  have hvv := generic_inplace_values X Y cx cy hXc
  have hd4 : (X - cx) - a * a + (SquareCarryLoan719BF.K : Nat) + ReflectionE1.correction cx = d := by
    have e' := hvv.2.1; change (X - cx) - a * a + 3 * cx = d at e'; rw [← e']; unfold ReflectionE1.correction; ring
  obtain ⟨m', hm'⟩ := genericB1NC_replay H cx cy X Y true s e hv he hg
    (by simpa only [if_true, ← sub_eq_add_neg] using sub_ne_zero.mpr hXc)
    (by simp only [if_true, ← sub_eq_add_neg]; rw [show (Y - cy) / (X - cx) = a from rfl, hd4]; exact hd) m
  exact ⟨m', MappedCompressed.pullState_perm_injective outer.symm (by rw [logicalB1, run_rename _ outer.symm.injective]; exact hm')⟩

private theorem routed_genericB1_false (H : TailB1Kernel.ContractsB1NC) (X Y cx cy : Fp) (s : State) (e : Bool)
    (hv : PointDialogValues layout X Y false s.basis s.basis)
    (he : e = (if s.basis layout.core.generic then decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false))
    (hX0 : X ≠ 0) (hg : pkW layout ≠ layout.core.generic) (m : List Bool) :
    ∃ m', run (logicalB1 cx cy) m (put s (pkW layout) e) = run (genericN layout cx cy) m' (put s (pkW layout) e) :=
  by
    obtain ⟨m', hm'⟩ := genericB1NC_replay H cx cy X Y false s e hv he hg
      (by simpa only [Bool.false_eq_true, if_false, add_zero] using hX0)
      (by simpa only [Bool.false_eq_true, if_false, add_zero, sub_zero] using hX0) m
    exact ⟨m', MappedCompressed.pullState_perm_injective outer.symm (by rw [logicalB1, run_rename _ outer.symm.injective]; exact hm')⟩

open Classical in
private theorem routed_blockB1_eq (H : TailB1Kernel.ContractsB1NC) {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (b : Bool) (R : Point) (t1 : State) (m2 : regValue layout.point.x t1.basis = codeX R)
    (t1y : regValue layout.point.y t1.basis = pointY R) (m3 : t1.basis layout.point.finite = false)
    (m4 : t1.basis layout.genericSelect = dialogOrdinary b R (.some hc))
    (hE' : t1.basis layout.core.equalNegY = false) (hD : t1.basis layout.doubleSelect = false)
    (hclean : regValue layout.dialogPool t1.basis = 0) (m : List Bool) :
    ∃ m', run (blockB1 cx cy) m (put t1 (pkW layout) (dialogOrdinary b R (.some hc) && decide ((triOf (.some hc)).A < codeX R))) =
      run (renameProgram (rho layout) (genericN layout cx cy)) m'
        (put t1 (pkW layout) (dialogOrdinary b R (.some hc) && decide ((triOf (.some hc)).A < codeX R))) := by
  have hC : (.some hc : Point) ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hc
  have hgen : pkW layout ≠ layout.core.generic := pk_flag _ (by simp [ControlledPointLayout.inPlaceFlags])
  have wrap : ∀ (X Y : Fp), X.val = codeX R → Y.val = pointY R →
      (PointDialogValues layout X Y (dialogOrdinary b R (.some hc)) (pullState (rho layout) t1).basis (pullState (rho layout) t1).basis →
        ∃ m', run (logicalB1 cx cy) m (put (pullState (rho layout) t1) (pkW layout)
            (if dialogOrdinary b R (.some hc) then decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false)) =
          run (genericN layout cx cy) m' (put (pullState (rho layout) t1) (pkW layout)
            (if dialogOrdinary b R (.some hc) then decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false))) →
      ∃ m', run (blockB1 cx cy) m (put t1 (pkW layout) (dialogOrdinary b R (.some hc) && decide ((triOf (.some hc)).A < codeX R))) =
        run (renameProgram (rho layout) (genericN layout cx cy)) m'
          (put t1 (pkW layout) (dialogOrdinary b R (.some hc) && decide ((triOf (.some hc)).A < codeX R))) := by
    intro X Y hXv hYv h
    have pvv := pulled_values t1 X Y (dialogOrdinary b R (.some hc)) (m2.trans hXv.symm) (t1y.trans hYv.symm) m3 m4 hE' hD hclean
    rw [flag_eq hc b R X hXv]
    obtain ⟨m', h'⟩ := h ⟨pvv.1, pvv.2.1, pvv.2.2.1, pvv.2.2.2, fun _ _ => rfl⟩
    exact ⟨m', rename_put_eqD (rho layout) rho_injective (pkW layout) rho_pk _ _ t1 _ m m' h'⟩
  by_cases hG : dialogOrdinary b R (.some hc) = true
  · obtain ⟨_, h0, h1, h2, h3⟩ := (dialogOrdinary_true b R _ hC).mp hG
    cases R with
    | zero => exact absurd rfl h0
    | @some x y hr =>
      have den := dialog_denominators_ne_zero hr hc h1 h2 h3
      apply wrap x y rfl rfl; intro hv; rw [hG] at hv
      exact routed_genericB1_true H x y cx cy _ _ hv (by rw [hv.generic, hG]) den.1 den.2 hgen m
  · have hG' : dialogOrdinary b R (.some hc) = false := by simpa using hG
    cases R with
    | zero =>
      apply wrap (FiniteFlagInterval.sentinel : Fp) 0 FiniteFlagInterval.sentinel_val rfl
      intro hv; rw [hG'] at hv
      exact routed_genericB1_false H _ 0 cx cy _ _ hv (by rw [hv.generic, hG']) FiniteFlagInterval.sentinel_ne_zero hgen m
    | @some x y hr =>
      apply wrap x y rfl rfl; intro hv; rw [hG'] at hv
      exact routed_genericB1_false H x y cx cy _ _ hv (by rw [hv.generic, hG']) (curve_x_ne_zero hr) hgen m

open Classical in
private theorem routed_formatB1 (H : TailB1Kernel.ContractsB1NC) {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (b : Bool) (R : Point) (s : State) (m : List Bool)
    (hx : regValue layout.point.x s.basis = formatX (.some hc) b (dialogOrdinary b R (.some hc)) R)
    (hy : regValue layout.point.y s.basis = AboveFieldTagDevelop.formatY (.some hc) b (dialogOrdinary b R (.some hc)) R)
    (hf : s.basis layout.point.finite = false) (hg : s.basis layout.genericSelect = dialogOrdinary b R (.some hc))
    (he : s.basis layout.core.equalNegY = false) (hd : s.basis layout.doubleSelect = false)
    (hz : ∀ q ∈ layout.dialogPool, q ≠ pkW layout → s.basis q = false)
    (hpk : s.basis (pkW layout) = (dialogOrdinary b R (.some hc) && decide ((triOf (.some hc)).A < ControlSentinelDevelop.ordinaryX R))) :
    let G := dialogOrdinary b R (.some hc)
    let O := if G then R + .some hc else R
    let t := run (blockB1 cx cy) m s
    t.phase = s.phase ∧ regValue layout.point.x t.basis = formatX (.some hc) b G O ∧
      regValue layout.point.y t.basis = AboveFieldTagDevelop.formatY (.some hc) b G O ∧ t.basis (pkW layout) = vB hc b R ∧
      ∀ q, q ∉ layout.point.x ++ layout.point.y → q ≠ pkW layout → t.basis q = s.basis q := by
  cases hG : dialogOrdinary b R (.some hc)
  · have hpk0 : s.basis (pkW layout) = false := by simpa only [hG, Bool.false_and] using hpk
    have hclean : regValue layout.dialogPool s.basis = 0 := (regValue_zero _ _).mpr (fun q hq => by
      by_cases hp : q = pkW layout
      · simpa only [hp] using hpk0
      · exact hz q hq hp)
    let X : Fp := formatX (.some hc) b false R; let Y : Fp := AboveFieldTagDevelop.formatY (.some hc) b false R
    have hXv : X.val = formatX (.some hc) b false R := ZMod.val_natCast_of_lt (AboveFieldTagDevelop.format_bounds (.some hc) b false R).1
    have hYv : Y.val = AboveFieldTagDevelop.formatY (.some hc) b false R := ZMod.val_natCast_of_lt (AboveFieldTagDevelop.format_bounds (.some hc) b false R).2
    have pv := pulled_values s X Y false (by simpa only [hXv, hG] using hx) (by simpa only [hYv, hG] using hy) hf (hg.trans hG) he hd hclean
    have hgen : pkW layout ≠ layout.core.generic := pk_flag _ (by simp [ControlledPointLayout.inPlaceFlags])
    have hput : put s (pkW layout) false = s := State.extensionality _ _ (by rfl) (funext fun q => by by_cases hp : q = pkW layout <;> simp [put, writeBit, hp, hpk0])
    obtain ⟨m', eq⟩ := routed_genericB1_false H X Y cx cy (pullState (rho layout) s) false ⟨pv.1, pv.2.1, pv.2.2.1, pv.2.2.2, fun _ _ => rfl⟩
      (by rw [pv.2.2.1]; rfl) (formatX_fp_ne_zero (.some hc) b false R) hgen m
    have hid : run (blockB1 cx cy) m s = s := by
      have lifted := rename_put_eqD (rho layout) rho_injective (pkW layout) rho_pk _ _ s false m m' eq
      rw [hput] at lifted; rw [blockB1, lifted]
      exact GenericFalseDevelop.mapped_false X Y cx cy s m' (by simpa only [hXv, hG] using hx) (by simpa only [hYv, hG] using hy) hf (hg.trans hG) he hd hclean (formatX_fp_ne_zero (.some hc) b false R)
    dsimp only; rw [hid]
    refine ⟨rfl, ?_, ?_, ?_, fun _ _ _ => rfl⟩
    · simpa only [hG, Bool.false_eq_true, if_false] using hx
    · simpa only [hG, Bool.false_eq_true, if_false] using hy
    · simpa only [vB, hG, Bool.false_and] using hpk0
  · have hx' : regValue layout.point.x s.basis = codeX R := by rw [codeX_ordinary]; simpa only [formatX, hG, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false] using hx
    have hy' : regValue layout.point.y s.basis = pointY R := by simpa only [AboveFieldTagDevelop.formatY, hG, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false] using hy
    have hpk' : s.basis (pkW layout) = (dialogOrdinary b R (.some hc) && decide ((triOf (.some hc)).A < codeX R)) := by simpa only [codeX_ordinary] using hpk
    let a := put s (pkW layout) false
    have ax : regValue layout.point.x a.basis = codeX R := (put_reg _ _ _ _ (by decide +kernel)).trans hx'
    have ay : regValue layout.point.y a.basis = pointY R := (put_reg _ _ _ _ (by decide +kernel)).trans hy'
    have af : a.basis layout.point.finite = false := by simpa [a, put, writeBit, Function.update_apply, show layout.point.finite ≠ pkW layout by decide +kernel] using hf
    have ag : a.basis layout.genericSelect = dialogOrdinary b R (.some hc) := by simpa [a, put, writeBit, Function.update_apply, show layout.genericSelect ≠ pkW layout by decide +kernel] using hg
    have ae : a.basis layout.core.equalNegY = false := by simpa [a, put, writeBit, Function.update_apply, show layout.core.equalNegY ≠ pkW layout by decide +kernel] using he
    have ad : a.basis layout.doubleSelect = false := by simpa [a, put, writeBit, Function.update_apply, show layout.doubleSelect ≠ pkW layout by decide +kernel] using hd
    have az : regValue layout.dialogPool a.basis = 0 := (regValue_zero _ _).mpr fun q hq => by
      by_cases hp : q = pkW layout
      · simp [a, put, writeBit, hp]
      · simpa [a, put, writeBit, Function.update_apply, hp] using hz q hq hp
    have restore : put a (pkW layout) (dialogOrdinary b R (.some hc) && decide ((triOf (.some hc)).A < codeX R)) = s :=
      State.extensionality _ _ (by rfl) (funext fun q => by
        by_cases hp : q = pkW layout
        · subst q; simp [a, put, writeBit, ← hpk']
        · simp [a, put, writeBit, hp])
    obtain ⟨m', eq⟩ := routed_blockB1_eq H hc b R a ax ay af ag ae ad az m
    rw [restore] at eq
    have h := generic_point_run hc b R a m' ax ay af ag ae ad az
    dsimp only at h ⊢; rw [eq]; rw [restore] at h
    have h' : (run (renameProgram (rho layout) (genericN layout cx cy)) m' s).phase = s.phase ∧
        regValue layout.point.x (run (renameProgram (rho layout) (genericN layout cx cy)) m' s).basis = codeX (if dialogOrdinary b R (.some hc) then R + .some hc else R) ∧
        regValue layout.point.y (run (renameProgram (rho layout) (genericN layout cx cy)) m' s).basis = pointY (if dialogOrdinary b R (.some hc) then R + .some hc else R) ∧
        (run (renameProgram (rho layout) (genericN layout cx cy)) m' s).basis (pkW layout) = vB hc b R ∧
        ∀ q, q ∉ layout.point.x ++ layout.point.y → q ≠ pkW layout → (run (renameProgram (rho layout) (genericN layout cx cy)) m' s).basis q = s.basis q :=
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun q hq hp => (h.2.2.2.2 q hq hp).trans (by simp [a, put, writeBit, hp])⟩
    simpa [hG, formatX, AboveFieldTagDevelop.formatY, codeX_ordinary] using h'

open Classical in
theorem routed_finiteB1 (H : TailB1Kernel.ContractsB1NC) {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (b : Bool) (R : Point) (s : State) (fresh : List Bool) (hs : encodes b R s.basis) :
    ∃ old, run (wrapperB1 (.some hc) cx cy) fresh s = run (AboveFieldPointDevelop.wrapperBorrow (.some hc) cx cy) old s := by
  let C : Point := .some hc
  let U : Equiv.Perm Wire := Wrapper5.U layout
  have midReplay : ∀ st, ControlPointEncodingDevelop.Staged C R b st → ∀ tape,
      ∃ old, run (middleB1 C cx cy) tape st = run (AboveFieldPointDevelop.middle C cx cy) old st := by
    intro st hv tape
    have eqH : middleB1 C cx cy = (AboveFieldPointDevelop.encode C ++ AboveFieldPointDevelop.eraseB) ++
        (borrowB1 cx cy ++ (AboveFieldPointDevelop.loadB ++ AboveFieldPointDevelop.decode C)) := by simp only [middleB1, List.append_assoc]
    have eqR : AboveFieldPointDevelop.middle C cx cy = (AboveFieldPointDevelop.encode C ++ AboveFieldPointDevelop.eraseB) ++
        (ControlPointEncodingDevelop.borrowGeneric cx cy ++ (AboveFieldPointDevelop.loadB ++ AboveFieldPointDevelop.decode C)) := by
      simp only [AboveFieldPointDevelop.middle, List.append_assoc]
    rw [eqH, eqR]; apply StairCallerGeneric.mid_replay; intro t b'
    let G := dialogOrdinary b R C
    have hG : G = ControlSentinelDevelop.generic C b R := ControlSentinelDevelop.generic_agrees C R b (WeierstrassCurve.Affine.Point.some_ne_zero hc)
    have hcorner : (b && !G) = true → ControlSentinelDevelop.corner C R := by
      rw [hG]; cases b <;> by_cases hr : ControlSentinelDevelop.corner C R <;> simp [ControlSentinelDevelop.generic, hr]
    have hgb : G = true → b = true := by rw [hG]; cases b <;> simp [ControlSentinelDevelop.generic]
    let me := t.take (measurementCount (AboveFieldPointDevelop.encode C))
    let ma := t.drop (measurementCount (AboveFieldPointDevelop.encode C))
    let a := run (AboveFieldPointDevelop.encode C) me st
    have hp := AboveFieldPointDevelop.encode_spec hc b G R st me hgb hcorner hv.x hv.y hv.control hv.generic
      (fun i => hv.clean _ (ControlPointEncodingDevelop.work_pool i) (ControlPointEncodingDevelop.work_off_pk i))
    have ha := hp.1
    have apool : ∀ q ∈ layout.dialogPool, q ≠ pkW layout → a.basis q = false := fun q hq hpq =>
      (ha.rest q (ControlPointEncodingDevelop.pool_off_xy q hq)).trans (hv.clean q hq hpq)
    have af : a.basis layout.point.finite = false := (ha.rest _ ControlPointEncodingDevelop.finite_off_xy).trans hv.finite
    have ag : a.basis layout.genericSelect = G := (ha.rest _ ControlPointEncodingDevelop.generic_off_xy).trans hv.generic
    have ab : a.basis layout.control = b := (ha.rest _ ControlPointEncodingDevelop.control_off_xy).trans hv.control
    have ae : a.basis layout.core.equalNegY = false := (ha.rest _ ControlPointEncodingDevelop.eneg_off_xy).trans hv.eneg
    have ad : a.basis layout.doubleSelect = false := (ha.rest _ ControlPointEncodingDevelop.double_off_xy).trans hv.double
    have apk : a.basis (pkW layout) = (G && decide ((triOf C).A < ControlSentinelDevelop.ordinaryX R)) :=
      (ha.rest _ (ControlPointEncodingDevelop.pool_off_xy _ (pk_pool layout layout_widths))).trans hv.parked
    let u := put a layout.control false
    have erase : run AboveFieldPointDevelop.eraseB ma a = u :=
      AboveFieldPointDevelop.eraseB_run a ma (formatX C b G R) (AboveFieldTagDevelop.formatY C b G R) ha.x ha.y af
        (fun q hq => apool _ (AboveFieldPointDevelop.marker_work_pool q hq) (AboveFieldPointDevelop.marker_work_off_pk q hq))
        (by rw [ag, AboveFieldPointDevelop.format_recover C b G R hgb]; exact ab)
    have ux : regValue layout.point.x u.basis = formatX C b G R := (put_reg _ _ _ _ (by decide +kernel)).trans ha.x
    have uy : regValue layout.point.y u.basis = AboveFieldTagDevelop.formatY C b G R := (put_reg _ _ _ _ (by decide +kernel)).trans ha.y
    have uf : u.basis layout.point.finite = false := (put_away a _ _ false ControlPointEncodingDevelop.finite_off_control).trans af
    have ug : u.basis layout.genericSelect = G := (put_away a _ _ false ControlPointEncodingDevelop.generic_off_control).trans ag
    have ue : u.basis layout.core.equalNegY = false := (put_away a _ _ false ControlPointEncodingDevelop.eneg_off_control).trans ae
    have ud : u.basis layout.doubleSelect = false := (put_away a _ _ false ControlPointEncodingDevelop.double_off_control).trans ad
    have ub : u.basis layout.control = false := put_at _ _ _
    have upool : ∀ q ∈ layout.dialogPool, q ≠ pkW layout → u.basis q = false := fun q hq hpq =>
      (put_away a _ _ false (ControlPointEncodingDevelop.pool_off_control q hq)).trans (apool q hq hpq)
    have upk : u.basis (pkW layout) = (G && decide ((triOf C).A < ControlSentinelDevelop.ordinaryX R)) :=
      (put_away a _ _ false ControlPointEncodingDevelop.pk_off_control).trans apk
    rw [run_append, erase]
    have gt := AboveFieldTagDevelop.generic_format_run hc b R u b' ux uy uf ug ue ud upool upk
    have ht := routed_formatB1 H hc b R u b' ux uy uf ug ue ud upool upk
    have gd : (run (ControlPointEncodingDevelop.genericBlock cx cy) b' u).basis layout.doubleSelect = false :=
      (gt.2.2.2.2 _ ControlPointEncodingDevelop.double_off_xy ControlPointEncodingDevelop.double_off_pk).trans ud
    have hd' : (run (blockB1 cx cy) b' u).basis layout.doubleSelect = false :=
      (ht.2.2.2.2 _ ControlPointEncodingDevelop.double_off_xy ControlPointEncodingDevelop.double_off_pk).trans ud
    rw [ControlPointEncodingDevelop.borrowGeneric_run cx cy u b' ub ud gd]
    have hsw : run (borrowB1 cx cy) b' u = run (blockB1 cx cy) b' u := by
      let perm := Equiv.swap layout.doubleSelect layout.control
      have pre : pullState perm u = u := FieldFrameOB5.pull_swap_zero _ _ u ud ub
      have postC := (ht.2.2.2.2 _ ControlPointEncodingDevelop.control_off_xy (by decide +kernel)).trans ub
      have post := FieldFrameOB5.pull_swap_zero _ _ _ hd' postC
      apply MappedCompressed.pullState_perm_injective perm
      rw [borrowB1, run_rename _ perm.injective, pre]; exact post.symm
    rw [hsw]
    apply State.extensionality _ _ (ht.1.trans gt.1.symm)
    funext q
    by_cases hqx : q ∈ layout.point.x
    · exact (regValue_eq_iff _ _ _).mp (ht.2.1.trans gt.2.1.symm) q hqx
    by_cases hqy : q ∈ layout.point.y
    · exact (regValue_eq_iff _ _ _).mp (ht.2.2.1.trans gt.2.2.1.symm) q hqy
    by_cases hqp : q = pkW layout
    · subst hqp; exact ht.2.2.2.1.trans gt.2.2.2.1.symm
    · exact (ht.2.2.2.2 q (by simp [hqx, hqy]) hqp).trans (gt.2.2.2.2 q (by simp [hqx, hqy]) hqp).symm
  have finiteReplay : ∀ t, encodes b R t.basis → ∀ tape,
      ∃ old, run (finiteLogB1 C cx cy) tape t = run (AboveFieldPointDevelop.finiteBorrow C cx cy) old t := fun t ht tape => by
    have hi := StairCallerMiddle.boundary_of_encodes b R t ht
    simpa only [finiteLogB1, AboveFieldPointDevelop.finiteBorrow, List.append_assoc] using
      (AboveFieldPointDevelop.LT11Final.append_replayD (FlagTop.stageNew layout C (pkW layout))
        (middleB1 C cx cy) (AboveFieldPointDevelop.middle C cx cy) (ControlPointEncodingDevelop.borrowOut C)
        (fun st => ControlPointEncodingDevelop.Staged C R b st) midReplay t tape
        (fun prefixTape => ControlPointEncodingDevelop.stage_values hc b R t prefixTape hi))
  have pulled_eq : pullState U s = s :=
    FieldFrameOB5.pull_swap_zero _ _ s (hs.2.2 _ (by decide +kernel)) (hs.2.2 _ (by decide +kernel))
  obtain ⟨old, outerEq⟩ := AboveFieldPointDevelop.LT11Final.rename_replayD U
    (finiteLogB1 C cx cy) (AboveFieldPointDevelop.finiteBorrow C cx cy) (fun t => encodes b R t.basis)
    finiteReplay s (by rw [pulled_eq]; exact hs) fresh
  exact ⟨old, outerEq⟩

theorem programB1NC_correct (K : TailB1Kernel.ContractsB1NC) (C : Point) (b : Bool) (R : Point) :
    Triple (encodes b R) (programB1NC C) (encodes b (if b then R + C else R)) := by
  intro s fresh hs
  cases C with
  | zero => exact AboveFieldPointDevelop.program_correct_Q .zero b R s fresh hs
  | @some cx cy hc =>
    let C : Point := .some hc
    obtain ⟨old, eq⟩ := routed_finiteB1 K hc b R s fresh hs
    have spec := AboveFieldPointDevelop.program_correct_Q C b R s old hs
    have hplaced : Stair44PointMap.encode (wrapperB1 C cx cy) = renameProgram (Wrapper5.U layout) (finiteB1NC C cx cy) := by
      have hbor : Stair44PointMap.encode (borrowB1 cx cy) = borrowGenericB1NC cx cy := by
        unfold borrowB1 blockB1 logicalB1
        rw [ECDSAAdd.Entrant.Window45Dialog.placed (Equiv.swap layout.doubleSelect layout.control) (Equiv.swap _ _).injective (by decide +kernel),
            ECDSAAdd.Entrant.Window45Dialog.placed (rho layout) rho_injective (by decide +kernel)]
        have undo (P : Program) : Stair44PointMap.encode (renameProgram outer.symm P) = P := by
          rw [Stair44PointMap.encode, renameProgram_comp]
          have idMap : (outer : Wire → Wire) ∘ outer.symm = id := funext outer.apply_symm_apply
          rw [idMap]; exact StairField2V3Win.renameProgram_id' P
        rw [undo]; rfl
      dsimp only [wrapperB1]
      rw [ECDSAAdd.Entrant.Window45Dialog.placed (Wrapper5.U layout) (Wrapper5.U _).injective (by decide +kernel)]
      congr 1
      simp only [finiteLogB1, middleB1, finiteB1NC, ECDSAAdd.Entrant.Window45Dialog.app, hbor, List.append_assoc]
    have same := run_rename outer outer.injective (wrapperB1 C cx cy) fresh s
    rw [ECDSAAdd.Entrant.Window45Dialog.outerClean hs, eq] at same
    change pullState outer (run (Stair44PointMap.encode (wrapperB1 C cx cy)) fresh s) = _ at same
    rw [hplaced] at same
    have strong := MappedCompressed.pullState_perm_injective outer
      (same.trans (ECDSAAdd.Entrant.Window45Dialog.outerClean spec.2).symm)
    exact strong ▸ spec

end ECDSAAdd.Entrant.StairPacket.TailB1Dialog

end

section

namespace ECDSAAdd.Entrant.StairPacket.TailB1Release

theorem certificateB1NC : Challenge.Certificate entryB1NC boundsB1NC :=
  certificateOfSemanticsNC (TailB1Dialog.programB1NC_correct TailB1Replay.contractsB1NC)

end ECDSAAdd.Entrant.StairPacket.TailB1Release

end

namespace ECDSAAdd.Entrant

def entry : Challenge.Entry := StairPacket.TailB1Release.entryB1NC
def bounds : Challenge.Bounds := StairPacket.TailB1Release.boundsB1NC
theorem certificate : Challenge.Certificate entry bounds := StairPacket.TailB1Release.certificateB1NC

end ECDSAAdd.Entrant
end
