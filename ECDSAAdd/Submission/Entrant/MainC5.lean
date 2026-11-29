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
import ECDSAAdd.Submission.Entrant.MainC4
-- (split from 6c298856 Main.lean lines 36974-49734; scoped state replayed)
section
section
section
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Entrant.Point1541
open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1 Baselines
open StairPacket StairConcreteAssembly StairPhysicalLayout

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

section Terminal45

open Secp256k1 BalancedField BalancedCircuit
open OddFullPass.P1LifeLoan (p1Seed prepareCompare exposure)

def literalShort (L : BalancedCircuit.Layout) (k : Nat) : Program :=
  StairLoan.literalConstAddLoan 45 StairLoan.retiredRoles (L.low.drop 3) (L.carry.take 251)
    (L.low.getD 2 0) L.one (k / 8) ++ [.X (L.low.getD 2 0)]

def compactShort (divide : Bool) : Program :=
  let roles := StairLoan.retiredRoles.take 38 ++ [base 696]
  let L := Q6EndpointCell.ports base (base 2409)
  StairLoan.rebindMany (LiteralTop.Bank.moved 44) (LiteralTop.Bank.hosts 44)
    (StairLoan.emitLoan 39 roles (LiteralTop.lower divide) (LiteralTop.smallTop divide)) ++ [.X (L.low.getD 2 0)]

def half45 (compact divide : Bool) : Program :=
  let L := Q6EndpointCell.ports base (base 2409)
  let short := if compact then compactShort divide
    else literalShort L (if divide then h.toNat else encodeWord 255 (-h))
  let setSign := [Instr.X (base 2409)]
  let prepareR := BalancedCleanup.prepareSign L.toLayout
  let compare := prepareCompare L ++ exposure L ++ OddFullPass.P1LifeLoan.compareBlockLoan 45 divide L ++
    (exposure L).reverse ++ (prepareCompare L).reverse
  let body := if divide then
      p1Seed L ++ OddFullPass.P1LifeLoan.rawAddLoan 45 L ++ OneReuse.newPrepare L ++
        rotateRight (BalancedCircuit.rawTarget L) ++ OddFullPass.P1LifeLoan.foldLoan 45 L ++
        prepareR ++ BiasedCircuit.flipBias L ++ compare ++
        Q6LifetimeResearch.move (base 760) L.rmsb short ++ prepareR.reverse
    else
      prepareR ++ Q6LifetimeResearch.move (base 760) L.rmsb short ++
        compare ++ BiasedInverse.unbiasView L ++ OddFullPass.P1LifeLoan.unfoldLoan 45 L ++
        rotateLeft (BalancedCircuit.rawTarget L) ++ [.CX L.parity L.r0] ++
        OddFullPass.P1LifeLoan.rawSubLoan 45 L
  setSign ++ body ++ setSign

def cell45 (compact divide : Bool) (j active : Nat) : Program :=
  let half := ControlLoan1589.loanWindow (Rolling1588.g j active) (base 2409)
    (Rolling1588.packetCarry j)
    (renameProgram (Equiv.swap (base 719) (Rolling1588.s j 2)) (half45 compact divide))
  let swap := SW.selW (Rolling1588.s j active) (base 2409) FrontierSW1591.swapBody
  if divide then half ++ swap else swap ++ half

def packet45 (compact divide : Bool) (j : Nat) : Program :=
  let cell := cell45 compact divide j
  let place := Rolling1588.onPacket j
  let body := if divide then
      cell 3 ++ cell 4 ++ place Rolling1588.bridge7 ++ cell 4 ++ cell 3 ++
        place Rolling1588.bridge5 ++ cell 4
    else
      cell 4 ++ place Rolling1588.bridge5 ++ cell 3 ++ cell 4 ++
        place Rolling1588.bridge7inv ++ cell 4 ++ cell 3
  renameProgram (shifted (Placement5.pi j))
    (place (Rolling1588.dp ++ ParityCodec5New.untwist) ++ body ++
      place (ParityCodec5New.twist ++ Rolling1588.ep))

def terminal45 (compact divide : Bool) : Program :=
  renameProgram (OB5.sig 511) (PacketSequence.program divide (packet45 compact divide) 100 2)

end Terminal45

section Endpoint45

open Secp256k1 BalancedField BalancedCircuit

def endDiv45 : Program :=
  let roles := StairBoundaryLoan.exclusiveHoles ++ [base 696]
  let hosts := OddFullPass.CompareDecoderOdd.rHosts44 ++ [DecoderBiasReuse.fixedLayout.R 57]
  let middle := StairLoan.rebindMany roles hosts OddFullPass.CompareDecoderOdd.window760Odd0
  CompareDecoder.BoundaryLoan.k5Wrap
    (OddFullPass.CompareDecoderOdd.k5PreOdd ++ middle ++ OddFullPass.CompareDecoderOdd.k5SufOdd)

def endMul45 : Program :=
  let L := Q6EndpointCell.ports base (base 2409)
  let roles := StairEndpointLoan44.roles44 ++ [base 696]
  let rebase := signComplement L.ymsb L.r
  let correction := rebase ++
    StairLoan.mappedSubLoan 45 roles (mappedConstant (some L.parity) 256 p)
      L.r (L.carry.take 255) L.one ++ rebase
  let body := OddFullPass.InverseTailCOdd.decisionOddLoan44 L ++
    OddFullPass.InverseTailCOdd.rawOddLoan44 L ++ correction ++
    [.CX L.r0 L.parity, .CX (L.ylow.headD L.ymsb) L.parity, .CX L.sign L.parity]
  let half := [Instr.X L.sign] ++ renameProgram (InverseTailC.borrowSwap L) body ++ [.X L.sign]
  renameProgram (Equiv.swap (base 760) (base 717))
    (renameProgram (shifted Placement5.pi0)
      (ControlLoan1589.loanWindow (base 510) (base 2409) (base 719)
        (half ++ List.replicate 256 (Instr.measureX (base 512) [] []))))

def endpoint45 (d : Bool) : Program :=
  if d then renameProgram (OB5.sig 511) endDiv45 ++ HalfFieldOB5.copyN
  else HalfFieldOB5.copyN ++ renameProgram (OB5.sig 511) endMul45

end Endpoint45

def flag : Wire := 9814
def outer : Wire := 4112
def sign : Wire := 4625
def transition : Wire := 4889
def terminal : Wire := 5458
def final : Wire := 4615

def held (host : Wire) (p : Program) : Program :=
  renameProgram (Equiv.swap flag host) p

def move (src dst : Wire) : Program := [.CX src dst, .CX dst src]

def placeState (host : Wire) (s : State) : State := pullState (Equiv.swap flag host) s

def kernel (p : Program) : Program :=
  renameProgram StairOuterPlacement.kernelPlace p

def low (p : Program) : Program := kernel (StairSchedule.fieldRename p)

def tail (p : Program) : Program := renameProgram StairOuterPlacement.outerPlace p

def phase (p : Program) : Program := renameProgram StairOuterPlacement.phasePlace p

def generic (p : Program) : Program := renameProgram StairSiteAvoidance.UG p

def point (p : Program) : Program :=
  renameProgram (Wrapper5.U layout) (Stair44PointMap.encode p)

def xorSign (controls : List Wire) : Program := controls.map (fun q => .CX q (base 510))

def pastPayload (b : Nat) : List Wire :=
  (List.range' 8 (8 * (startFor b / 5 - 1))).map
    (fun i => OB5.sig 511 (NewHistory5.payloadWire base i))

def canonicalBracket : Program :=
  low (xorSign ((List.finRange 8).map Prefix1590.payload0 ++ pastPayload 87))

def compactPort (i : Wire) : Wire :=
  ([86, 7, 8, 9, 10, 87, 11, 12, 13, 88, 89, 90].map WindowFieldCosts.tagPort).getD i i

def compactBracket (b : Nat) : Program := tail
  (renameProgram compactPort FourScratchPrefix.invV ++
    xorSign ([0, 1, 2, 3, 4, 6, 7, 8].map compactPort) ++
    renameProgram compactPort FourScratchPrefix.clearV ++ xorSign (pastPayload b))

def toSign (src : Wire) (b : Nat) : Program :=
  compactBracket b ++ move src sign

def fromSign (dst : Wire) (b : Nat) : Program :=
  move sign dst ++ compactBracket b

def firstPacket (divide : Bool) : Program :=
  low (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf divide)

structure Row where
  previous : Nat
  next : Nat
  deficit : Nat
  packet : Nat
  count : Nat

def rows : List Row :=
  [⟨87, 62, 14, 85, 5⟩, ⟨62, 47, 23, 90, 3⟩, ⟨47, 32, 31, 93, 3⟩,
   ⟨32, 22, 37, 96, 2⟩, ⟨22, 12, 42, 98, 2⟩]

def rowGroup (divide : Bool) (row : Row) : Program :=
  held sign (tail (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542
    divide row.deficit row.packet row.count))

def divideRow (row : Row) : Program :=
  fromSign transition row.previous ++
  held transition (tail (StairSchedule.forwardSegment checkpointPrimitives
    row.previous row.next (startFor row.previous) (startFor row.next))) ++
  toSign transition row.next ++ rowGroup true row

def multiplyRow (row : Row) : Program :=
  rowGroup false row ++ fromSign transition row.next ++
  held transition (tail (StairSchedule.reverseSegment checkpointPrimitives
    row.previous row.next (startFor row.previous) (startFor row.next))) ++
  toSign transition row.previous

def withTerminal (p : Program) : Program :=
  low FourScratchWindow.clearProgram ++ tail p ++ low FourScratchWindow.unprefix

def openTerminal : Program := kernel (WindowFieldParity.setup ++ StairSchedule.hostedX)
def closeDivision : Program := kernel (StairSchedule.hostedX ++ WindowFieldParity.setup)

/-- The checked literal depth-45 emitter and the stock packet rows. -/
def divisionField : Program :=
  canonicalBracket ++ move outer sign ++
  held sign (firstPacket true ++ low FourScratchWindow.clearProgram ++ tail (WindowFieldCosts.group84 true)) ++
  rows.flatMap divideRow ++ fromSign terminal 12 ++
  held terminal (tail (StairSchedule.forwardLast checkpointPrimitives) ++
    low FourScratchWindow.unprefix ++ openTerminal ++
    withTerminal (terminal45 false true ++ endpoint45 true) ++ closeDivision) ++
  move terminal outer

def multiplicationField : Program :=
  move outer terminal ++
  held terminal (openTerminal ++
    withTerminal (endpoint45 false ++ terminal45 false false) ++ openTerminal ++
    low FourScratchWindow.clearProgram ++ tail (StairSchedule.reverseLast checkpointPrimitives)) ++
  toSign terminal 12 ++ rows.reverse.flatMap multiplyRow ++
  held sign (tail (WindowFieldCosts.group84 false) ++ low FourScratchWindow.unprefix ++ firstPacket false) ++
  move sign outer ++ canonicalBracket

def beforeDivision (C : Point) (cx cy : Fp) : Program :=
  point (FlagTop.stageNew layout C (FlagEntry.pkW layout) ++
    AboveFieldPointDevelop.encode C ++ AboveFieldPointDevelop.eraseB) ++
  generic (Stair44PointMap.encodeY (EntryFuseOdd.entryYAllOdd layout (-cy)) ++
    Stair44PointMap.switchX (FlagEntry.entryXNew layout (FlagEntry.pkW layout) (-cx))) ++
  phase (WindowWalkCosts.forward true 4 ++ checkpointPrimitives.firstPack)

def divisionStock : Program := kernel WindowParityCaller.entryFieldHostedCutNC

def beforeSquare : Program := phase (Stair44Outer.reverseEnd ++
  WindowWalkCosts.backward false 85 ++
  renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base))

def squareStock (k : Fp) : Program := generic (SquareOdd.program k)

def afterSquare : Program := phase (WindowWalkCosts.forward false 84 ++ Stair44Outer.forwardEnd)

def multiplicationStock : Program :=
  kernel (WindowParityCaller.exitFieldHostedNC checkpointPrimitives)

def afterMultiplication (cx cy : Fp) : Program :=
  phase (checkpointPrimitives.firstUnpack ++ WindowWalkCosts.backward true 4) ++
  generic (Stair44PointMap.switchX (Stair44Outer.phasePlace (ParityXExitInverse23Kernel.x1N cx.val)) ++
    Stair44PointMap.encodeY (EntryFuseOdd.exitYAllOdd layout cy))

def pointExit (C : Point) : Program := point
  (AboveFieldPointDevelop.loadB ++ AboveFieldPointDevelop.decode C ++ ControlPointEncodingDevelop.borrowOut C)

def exitRoute (C : Point) : Program := move outer final ++ held final (pointExit C)

def finiteStock (C : Point) (cx cy : Fp) : Program :=
  beforeDivision C cx cy ++ divisionStock ++ beforeSquare ++ squareStock (ReflectionE1.correction cx) ++
  afterSquare ++ multiplicationStock ++ afterMultiplication cx cy ++ pointExit C

def finite (square : Fp → Program) (C : Point) (cx cy : Fp) : Program :=
  held outer (beforeDivision C cx cy) ++ divisionField ++ held outer beforeSquare ++
  square (ReflectionE1.correction cx) ++ held outer afterSquare ++ multiplicationField ++
  held outer (afterMultiplication cx cy) ++ exitRoute C

def program (square : Fp → Program) (C : Point) : Program := match C with
  | .zero => []
  | @WeierstrassCurve.Affine.Point.some _ _ _ cx cy hc => finite square (.some hc) cx cy

def entry (square : Fp → Program) : Challenge.Entry := fun C => normalizeProgram (program square C)

def bounds : Challenge.Bounds := ⟨2008783, 1446452, 1541, 67246311⟩

section
attribute [local irreducible] run wires measurementCount

theorem stock_shape {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    finiteStock (.some hc) cx cy = WindowParityCaller.programNC (.some hc) := by
  simp only [finiteStock, beforeDivision, divisionStock, beforeSquare, squareStock, afterSquare,
    multiplicationStock, afterMultiplication, pointExit, WindowParityCaller.programNC,
    WindowParityCaller.finiteNC, WindowParityCaller.borrowGenericNC, WindowParityCaller.genericNC,
    WindowParityCaller.divideNC, WindowParityCaller.squareNC, WindowParityCaller.multiplyNC,
    generic, kernel, phase, point, StairOuterPlacement.kernelPlace,
    StairOuterPlacement.phasePlace, Stair44Outer.kernelPlace, Stair44Outer.phasePlace,
    Six505.rename_append, renameProgram_comp, Function.comp_def, List.append_assoc]
  rfl

/-- An exact prefix state of the stock finite circuit. -/
def Reached (prior : Program) (b : Bool) (R : Point) (current : State) : Prop :=
  ∃ initial records, encodes b R initial.basis ∧ run prior records initial = current

/-- Every candidate tape has a stock tape with the same full state under the exit placement. -/
def Step (prior stock candidate : Program) (src dst : Wire) : Prop :=
  ∀ b R s, Reached prior b R s → ∀ fresh, ∃ old,
    run candidate fresh (placeState src s) = placeState dst (run stock old s)

theorem held_run (stock : Program) (host : Wire) (s : State) (tape : List Bool) :
    run (held host stock) tape (placeState host s) = placeState host (run stock tape s) := by
  unfold held placeState
  rw [StairRename.rename_run_conjugate _ (Equiv.swap flag host).injective
    (Equiv.swap_apply_self flag host)]
  rw [StairReplay.pullState_involutive _ (Equiv.swap_apply_self flag host)]

theorem hold_step (prior stock : Program) (host : Wire) :
    Step prior stock (held host stock) host host := by
  intro _ _ s _ tape
  exact ⟨tape, held_run stock host s tape⟩

theorem move_run (flag src dst : Wire) (hfs : flag ≠ src) (hfd : flag ≠ dst) (hsd : src ≠ dst)
    (s : State) (hs : s.basis src = false) (hd : s.basis dst = false) (records : List Bool) :
    run (move src dst) records (pullState (Equiv.swap flag src) s) =
      pullState (Equiv.swap flag dst) s := by
  apply State.extensionality
  · simp only [move, run, pullState]
  · funext q
    by_cases hqf : q = flag
    · subst q
      simp [move, run, pullState, writeBit, Equiv.swap_apply_def, hfs, hfs.symm, hfd, hfd.symm,
        hsd, hsd.symm, hs, hd]
    · by_cases hqs : q = src
      · subst q
        simp [move, run, pullState, writeBit, Equiv.swap_apply_def, hfs.symm, hfd.symm,
          hsd, hsd.symm, hs, hd]
      · by_cases hqd : q = dst
        · subst q
          simp [move, run, pullState, writeBit, Equiv.swap_apply_def, hfs.symm, hfd.symm,
            hsd, hsd.symm, hd]
        · simp [move, run, pullState, writeBit, Equiv.swap_apply_def, hfs.symm, hfd.symm,
            hsd, hsd.symm, hqf, hqs, hqd]

theorem exit_step_of_clean (prior : Program) (C : Point)
    (admission : ∀ b R s, Reached prior b R s →
      s.basis outer = false ∧ s.basis final = false) :
    Step prior (pointExit C) (exitRoute C) outer final := by
  intro b R s frame fresh
  obtain ⟨clearOuter, clearFinal⟩ := admission b R s frame
  have restore : run (move outer final) (fresh.take (measurementCount (move outer final)))
      (placeState outer s) = placeState final s :=
    move_run flag outer final (by decide) (by decide) (by decide)
      s clearOuter clearFinal _
  have count : measurementCount (move outer final) = 0 := by decide +kernel
  refine ⟨fresh, ?_⟩
  rw [exitRoute, run_append, restore, count, List.drop_zero]
  exact held_run _ _ _ _

theorem append_step {p x q y : Program} {src cut dst : Wire}
    (first : Step [] p x src cut) (next : Step p q y cut dst) :
    Step [] (p ++ q) (x ++ y) src dst := by
  intro b R s h tape
  obtain ⟨oldP, eqP⟩ := first b R s h (tape.take (measurementCount x))
  have follow : Reached p b R (run p oldP s) := by
    obtain ⟨init, records, ready, eq⟩ := h
    simp only [run] at eq
    subst init
    exact ⟨s, oldP, ready, rfl⟩
  obtain ⟨oldQ, eqQ⟩ := next b R _ follow (tape.drop (measurementCount x))
  refine ⟨WindowFieldJourney.joinTapes p oldP oldQ, ?_⟩
  rw [run_append, eqP, eqQ, WindowFieldJourney.joined]

/-- Only the changed state transitions are inputs. Whole integer walks and all outer CNOT frames
use the same stock tape under a wire exchange. -/
structure Replay (square : Fp → Program) {cx cy : Fp}
    (hc : curve.toAffine.Nonsingular cx cy) : Prop where
  division : Step (beforeDivision (.some hc) cx cy) divisionStock divisionField outer outer
  squared : Step (beforeDivision (.some hc) cx cy ++ divisionStock ++ beforeSquare)
    (squareStock (ReflectionE1.correction cx)) (square (ReflectionE1.correction cx)) outer outer
  multiply : Step (beforeDivision (.some hc) cx cy ++ divisionStock ++ beforeSquare ++
    squareStock (ReflectionE1.correction cx) ++ afterSquare)
    multiplicationStock multiplicationField outer outer
  exitClean : ∀ b R s, Reached (beforeDivision (.some hc) cx cy ++ divisionStock ++ beforeSquare ++
    squareStock (ReflectionE1.correction cx) ++ afterSquare ++ multiplicationStock ++
    afterMultiplication cx cy) b R s → s.basis outer = false ∧ s.basis final = false

theorem finite_step (square : Fp → Program) {cx cy : Fp}
    (hc : curve.toAffine.Nonsingular cx cy) (frames : Replay square hc) :
    Step [] (finiteStock (.some hc) cx cy) (finite square (.some hc) cx cy) outer final := by
  exact append_step
    (append_step
      (append_step
        (append_step
          (append_step
            (append_step
              (append_step (hold_step [] _ _) frames.division)
              (hold_step _ _ _))
            frames.squared)
          (hold_step _ _ _))
        frames.multiply)
      (hold_step _ _ _))
    (exit_step_of_clean _ _ frames.exitClean)

theorem encodes_keeps {b : Bool} {R : Point} {s : State} (host : Wire)
    (hHost : 514 ≤ host) (hs : encodes b R s.basis) : placeState host s = s :=
  FieldFrameOB5.pull_swap_zero _ _ s (hs.2.2 _ (by decide)) (hs.2.2 _ hHost)

theorem stock_correct (C : Point) (b : Bool) (R : Point) :
    Triple (encodes b R) (WindowParityCaller.programNC C) (encodes b (if b then R + C else R)) :=
  (normalize_triple _ _ _).mp (ECDSAAdd.Entrant.Point1541Stock.certificate.correct C b R)

theorem correct (square : Fp → Program)
    (replay : ∀ {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy), Replay square hc)
    (C : Point) (b : Bool) (R : Point) :
    Triple (encodes b R) (program square C) (encodes b (if b then R + C else R)) := by
  cases C with
  | zero =>
    have cs := stock_correct (C := .zero) b R
    exact cs
  | @some cx cy hc =>
    intro s tape hs
    have reached : Reached [] b R s := ⟨s, [], hs, by simp only [run]⟩
    obtain ⟨old, eq⟩ := finite_step square hc (replay hc) b R s reached tape
    rw [stock_shape hc, encodes_keeps outer (by decide) hs] at eq
    have result := stock_correct (.some hc) b R s old hs
    rw [encodes_keeps final (by decide) result.2] at eq
    change (run (finite square (.some hc) cx cy) tape s).phase = s.phase ∧
      encodes b (if b then R + .some hc else R) (run (finite square (.some hc) cx cy) tape s).basis
    rwa [eq]

end

open StairSiteAvoidance StairCertificate StairPhysicalInventory

section

attribute [local irreducible] wires toffoliCount measurementCount gateSlots

/-- Differences are measured before normalization, which removes the retained repeated control. -/
def CostBound (candidate reference : Program) (t m g : Nat) : Prop :=
  toffoliCount candidate ≤ toffoliCount reference + t ∧
  measurementCount candidate ≤ measurementCount reference + m ∧
  gateSlots candidate ≤ gateSlots reference + g

theorem costAppend {P Q p q : Program} {t u m n g h : Nat}
    (hp : CostBound P p t m g) (hq : CostBound Q q u n h) :
    CostBound (P ++ Q) (p ++ q) (t+u) (m+n) (g+h) := by
  obtain ⟨pt, pm, pg⟩ := hp
  obtain ⟨qt, qm, qg⟩ := hq
  simp only [CostBound, toffoliCount_append, measurementCount_append, gateSlots_append]
  exact ⟨by omega, by omega, by omega⟩

theorem costHold (host : Wire) (P : Program) : CostBound (held host P) P 0 0 0 := by
  simp only [CostBound, held, (renameProgram_counts _ _).1, (renameProgram_counts _ _).2,
    Baselines.rename_gateSlots, Nat.add_zero, le_rfl, and_self]

theorem costExit (C : Point) : CostBound (exitRoute C) (pointExit C) 0 0 2 := by
  obtain ⟨ht, hm, hg⟩ := costHold final (pointExit C)
  unfold CostBound at *
  simp only [exitRoute, toffoliCount_append, measurementCount_append, gateSlots_append]
  have zeroT : toffoliCount (move outer final) = 0 := by decide +kernel
  have zeroM : measurementCount (move outer final) = 0 := by decide +kernel
  have two : gateSlots (move outer final) = 2 := by decide +kernel
  rw [zeroT, zeroM, two]
  exact ⟨by omega, by omega, by omega⟩

structure Costs (square : Fp → Program) : Prop where
  division : CostBound divisionField divisionStock 318 276 18750
  multiply : CostBound multiplicationField multiplicationStock 319 277 18460
  squared : ∀ k, CostBound (square k) (squareStock k) 9 0 35
  squareRepeated : ∀ k, 1 ≤ repeatedControls (square k)

theorem finite_cost (square : Fp → Program) (C : Point) (cx cy : Fp) (d : Costs square) :
    CostBound (finite square C cx cy) (finiteStock C cx cy) 646 553 37247 := by
  exact costAppend
    (costAppend
      (costAppend
        (costAppend
          (costAppend
            (costAppend
              (costAppend (costHold outer _) d.division)
              (costHold outer _))
            (d.squared _))
          (costHold outer _))
        d.multiply)
      (costHold outer _))
    (costExit C)

def holes : List Wire := flag :: physicalHoles

theorem holes_ok : HoleList holes := by
  have outside : flag ∉ physicalHoles := by rw [physicalHoles_eq_nat]; decide +kernel
  have inside : flag ∈ StairHoleSupport.recordArena := by rw [recordArena_eq]; decide +kernel
  have ioFree : flag ∉ ioWires := by decide +kernel
  have oldFree : flag ∉ StairHoleSupport.oldHoles := by rw [oldHoles_eq]; decide +kernel
  have rest := holeList_of_physical_sub physicalHoles
    (by rw [physicalHoles_eq_nat]; decide +kernel) (fun _ h => h)
  refine ⟨List.nodup_cons.mpr ⟨outside, rest.nodup⟩, ?_, ?_, ?_⟩
  · intro q h
    rcases List.mem_cons.mp h with rfl | h
    · exact inside
    · exact rest.inside q h
  · intro q h
    rcases List.mem_cons.mp h with rfl | h
    · exact ioFree
    · exact rest.ioFree q h
  · intro q hOld hNew
    rcases List.mem_cons.mp hNew with rfl | hNew
    · exact oldFree hOld
    · exact rest.disjoint hOld hNew

/-- The allowed-wire proof for an unchanged stock interval needs only its map and one omission. -/
def Allowed (q : Wire) : Prop :=
  q ∈ StairHoleSupport.recordArena ∧ q ∉ StairHoleSupport.oldHoles ∧ q ∉ holes

theorem outer_allowed : Allowed outer := by
  unfold Allowed
  rw [recordArena_eq, oldHoles_eq, holes, physicalHoles_eq_nat]
  decide +kernel

theorem final_allowed : Allowed final := by
  unfold Allowed
  rw [recordArena_eq, oldHoles_eq, holes, physicalHoles_eq_nat]
  decide +kernel

theorem held_support (host : Wire) (P : Program)
    (allowed : Allowed host) (away : host ∉ wires P)
    (stock : PieceOK physicalHoles id P) : PieceOK holes id (held host P) := by
  have legal (q : Wire) (on : q ∈ wires (held host P)) : Allowed q := by
    unfold held at on
    rw [renameProgram_support] at on
    obtain ⟨baseWire, used, rfl⟩ := Finset.mem_image.mp on
    by_cases isFlag : baseWire = flag
    · subst baseWire
      rw [Equiv.swap_apply_left]
      exact allowed
    · have notHost : baseWire ≠ host := fun e => away (e ▸ used)
      rw [Equiv.swap_apply_of_ne_of_ne isFlag notHost]
      exact ⟨(stock.1 _ used).1, (stock.1 _ used).2, fun hit =>
        (List.mem_cons.mp hit).elim isFlag (stock.2 _ used)⟩
  exact ⟨fun q on => ⟨(legal q on).1, (legal q on).2.1⟩, fun q on => (legal q on).2.2⟩

theorem move_support : PieceOK holes id (move outer final) := by
  have sites : wires (move outer final) ⊆ {outer, final} := by decide +kernel
  have legal (q : Wire) (on : q ∈ wires (move outer final)) : Allowed q := by
    rcases Finset.mem_insert.mp (sites on) with rfl | h
    · exact outer_allowed
    · exact (Finset.mem_singleton.mp h).symm ▸ final_allowed
  exact ⟨fun q on => ⟨(legal q on).1, (legal q on).2.1⟩, fun q on => (legal q on).2.2⟩

theorem exit_support (C : Point) (stock : PieceOK physicalHoles id (pointExit C))
    (away : final ∉ wires (pointExit C)) : PieceOK holes id (exitRoute C) :=
  move_support.append (held_support final _ final_allowed away stock)

theorem outer_support (P : Program) (stock : PieceOK physicalHoles id P)
    (away : outer ∉ wires P) : PieceOK holes id (held outer P) :=
  held_support outer _ outer_allowed away stock

theorem support_of_holes {P : Program} (h : HolePlacement holes P) : PieceOK holes id P := by
  exact ⟨fun q hq => ⟨List.mem_toFinset.mp (h.insideArena (Finset.mem_union_right _ hq)),
    fun hOld => h.oldFree _ hOld hq⟩, fun q hq hh => h.holesFree q hh hq⟩

theorem stock_support {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    PieceOK physicalHoles id (WindowParityCaller.programNC (.some hc)) := by
  let f := PartialSites.forwardMixed_fits
  let r := PartialSites.reverseMixed_fits
  let weaken := @WindowSites.weaken
  apply ok_wrapper
  exact ((weaken (Stair44OuterSites.initial hc)).append (ok_generic
    ((((((weaken (Stair44OuterSites.entryY (-cy))).append (weaken (Stair44OuterSites.entryX (-cx)))).append
      (WindowSites.divisionSitesNC (f _) (r _))).append
      (weaken (WindowParityCaller.squareNC_sites (ReflectionE1.correction cx)))).append
      (WindowSites.multiplicationSitesNC cx.val (f _) (r _))).append
      (weaken (Stair44OuterSites.exitY cy))))).append
    (weaken (Stair44OuterSites.finalPart hc))

theorem support_split {P Q : Program} :
    PieceOK physicalHoles id (P ++ Q) ↔
      PieceOK physicalHoles id P ∧ PieceOK physicalHoles id Q := by
  constructor
  · intro h
    have inL (q : Wire) (use : q ∈ wires P) : q ∈ wires (P ++ Q) := by
      rw [wires_append]
      exact Finset.mem_union_left _ use
    have inR (q : Wire) (use : q ∈ wires Q) : q ∈ wires (P ++ Q) := by
      rw [wires_append]
      exact Finset.mem_union_right _ use
    exact ⟨⟨fun q use => h.1 q (inL q use), fun q use => h.2 q (inL q use)⟩,
      ⟨fun q use => h.1 q (inR q use), fun q use => h.2 q (inR q use)⟩⟩
  · intro h
    exact h.1.append h.2

theorem stock_outer_support {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    PieceOK physicalHoles id (beforeDivision (.some hc) cx cy) ∧
    PieceOK physicalHoles id beforeSquare ∧ PieceOK physicalHoles id afterSquare ∧
    PieceOK physicalHoles id (afterMultiplication cx cy) ∧
    PieceOK physicalHoles id (pointExit (.some hc)) := by
  have h := stock_support hc
  rw [← stock_shape hc] at h
  simp only [finiteStock, support_split] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨first, _⟩, preSq⟩, _⟩, postSq⟩, _⟩, postMul⟩, exit⟩
  exact ⟨first, preSq, postSq, postMul, exit⟩

structure Support (square : Fp → Program) {cx cy : Fp}
    (hc : curve.toAffine.Nonsingular cx cy) : Prop where
  before : PieceOK holes id (held outer (beforeDivision (.some hc) cx cy))
  division : PieceOK holes id divisionField
  beforeSq : PieceOK holes id (held outer beforeSquare)
  squared : PieceOK holes id (square (ReflectionE1.correction cx))
  afterSq : PieceOK holes id (held outer afterSquare)
  multiply : PieceOK holes id multiplicationField
  afterMul : PieceOK holes id (held outer (afterMultiplication cx cy))
  exit : PieceOK holes id (exitRoute (.some hc))

theorem program_support (square : Fp → Program)
    (s : ∀ {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy), Support square hc) (C : Point) :
    PieceOK holes id (program square C) := by
  cases C with
  | zero => exact pieceOK_nil _ _
  | @some cx cy hc =>
    let p := s hc
    exact ((((((p.before.append p.division).append p.beforeSq).append p.squared).append
      p.afterSq).append p.multiply).append p.afterMul).append p.exit

theorem program_width (square : Fp → Program)
    (s : ∀ {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy), Support square hc) (C : Point) :
    qubits (program square C) ≤ 1541 := by
  have h := qubits_le_holes holes holes_ok _ (holePlacement_of_ok (program_support square s C))
  have len : holes.length = 45 := by rw [holes, physicalHoles_eq_nat]; decide +kernel
  simpa only [len, show 1586 - 45 = 1541 from rfl] using h

structure Physical (square : Fp → Program) : Prop where
  divide : GatePhysical divisionField
  multiply : GatePhysical multiplicationField
  squared : ∀ k, GatePhysical (square k)

theorem held_physical (host : Wire) (P : Program) (hp : GatePhysical P) :
    GatePhysical (held host P) :=
  gatePhysical_rename _ (Equiv.swap flag host).injective _ hp

theorem exit_physical (C : Point) (h : GatePhysical (pointExit C)) :
    GatePhysical (exitRoute C) := by
  refine (gatePhysical_append _ _).mpr ⟨?_, held_physical _ _ h⟩
  simp [move, outer, final, GatePhysical, RecordedQuantum.PhysicalInstr, ProperGate]

theorem program_physical (square : Fp → Program) (d : Physical square) (C : Point) :
    GatePhysical (program square C) := by
  cases C with
  | zero => simp [program, GatePhysical]
  | @some cx cy hc =>
    have h := WindowPhysical.physicalNC (.some hc)
    rw [← stock_shape hc] at h
    simp only [finiteStock, gatePhysical_append] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨first, _⟩, preSq⟩, _⟩, postSq⟩, _⟩, postMul⟩, last⟩
    simp only [program, finite, gatePhysical_append]
    exact ⟨⟨⟨⟨⟨⟨⟨held_physical _ _ first, d.divide⟩, held_physical _ _ preSq⟩,
      d.squared _⟩, held_physical _ _ postSq⟩, d.multiply⟩, held_physical _ _ postMul⟩,
      exit_physical _ last⟩

theorem normalized_costs (square : Fp → Program) (d : Costs square) (C : Point) :
    toffoliCount (entry square C) ≤ 2008783 ∧
    measurementCount (entry square C) ≤ 1446452 ∧
    gateSlots (entry square C) ≤ 67246311 := by
  cases C with
  | zero => simp [entry, program, normalizeProgram, toffoliCount, measurementCount]
  | @some cx cy hc =>
    have stock := WindowParityCaller.metricsNC (.some hc)
    have deltas := finite_cost square (.some hc) cx cy d
    rw [stock_shape hc] at deltas
    obtain ⟨dt, dm, dg⟩ := deltas
    have repeated := d.squareRepeated (ReflectionE1.correction cx)
    have retained : 1 ≤ repeatedControls (program square (.some hc)) := by
      simp only [program, finite, SquareOdd.rc_append]
      omega
    have nt := normalize_toffoli_exact (program square (.some hc))
    have nm := normalize_measurements (program square (.some hc))
    have ng := normalize_slots (program square (.some hc))
    change toffoliCount (normalizeProgram (program square (.some hc))) ≤ _ ∧
      measurementCount (normalizeProgram (program square (.some hc))) ≤ _ ∧
      gateSlots (normalizeProgram (program square (.some hc))) ≤ _
    change toffoliCount (program square (.some hc)) ≤ _ at dt
    change measurementCount (program square (.some hc)) ≤ _ at dm
    change gateSlots (program square (.some hc)) ≤ _ at dg
    exact ⟨by omega, by omega, by omega⟩

/-- Point-level certificate. The local replay, support and count obligations precede this theorem;
each names the actual emitted circuit and its corresponding stock interval. -/
theorem certificate (square : Fp → Program)
    (replay : ∀ {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy), Replay square hc)
    (cost : Costs square)
    (support : ∀ {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy), Support square hc)
    (physical : Physical square) :
    Challenge.Certificate (entry square) bounds where
  correct C b R := (normalize_triple _ _ _).mpr (correct square replay C b R)
  physical C := Baselines.normalize_physical _ (program_physical square physical C)
  toffoli_le C := (normalized_costs square cost C).1
  measurements_le C := (normalized_costs square cost C).2.1
  qubits_le C := by
    change qubits (normalizeProgram (program square C)) ≤ 1541
    rw [normalize_qubits]
    exact program_width square support C
  gateSlots_le C := (normalized_costs square cost C).2.2

end

end ECDSAAdd.Entrant.Point1541
namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic MappedCompressed Secp256k1 BalancedField
open StairPacket StairConcreteAssembly
open WidthTerminal45 (EndpointReady Frame groupWith stockGroup group_run_eq place_run_eq)
open WidthTerminal45Endpoints (divEndpoint mulEndpoint)
open ECDSAAdd.Entrant.OddFullPassBridge (basePacketWith)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] run wires measurementCount

abbrev sig := OB5.sig 511

theorem literal_half_shape (d : Bool) :
    half45 false d = WidthTerminal45LiteralShort.half d := by
  cases d <;> simp only [half45, literalShort, WidthTerminal45LiteralShort.half,
    WidthTerminal45LiteralShort.body, WidthTerminal45LiteralShort.short,
    Bool.false_eq_true, if_true, if_false, List.append_assoc]

theorem literal_packet_shape (d : Bool) (k : Nat) :
    packet45 false d k = WidthTerminal45.packetWith d (WidthTerminal45LiteralShort.half d) k := by
  cases d <;> simp only [packet45, WidthTerminal45.packetWith, basePacketWith, cell45,
    RouteA.Rolling1588.cellWith, RouteA.Rolling1588.halfWindowWith, literal_half_shape,
    Bool.false_eq_true, if_true, if_false, List.append_assoc]

theorem literal_terminal_shape (d : Bool) :
    terminal45 false d = renameProgram sig (groupWith d (WidthTerminal45LiteralShort.half d)) := by
  have packet : packet45 false d = WidthTerminal45.packetWith d (WidthTerminal45LiteralShort.half d) :=
    funext (literal_packet_shape d)
  rw [terminal45, groupWith, packet]

theorem div_endpoint_shape : endpoint45 true = renameProgram sig divEndpoint ++ HalfFieldOB5.copyN := by
  simp only [endpoint45, if_true, endDiv45, divEndpoint, WidthTerminal45Endpoints.divCell,
    WidthTerminal45Endpoints.divWindow, WidthTerminal45Endpoints.divRoles,
    WidthTerminal45Endpoints.divHosts, List.append_assoc]

theorem mul_endpoint_shape : endpoint45 false = HalfFieldOB5.copyN ++ renameProgram sig mulEndpoint := by
  have raw : endMul45 = mulEndpoint := by
    simp only [endMul45, mulEndpoint, WidthTerminal45Endpoints.mulHalf, WidthTerminal45Endpoints.mulTail,
      WidthTerminal45Endpoints.mulBefore, WidthTerminal45Endpoints.mulAfter, WidthTerminal45Endpoints.mulCorrection,
      WidthTerminal45Endpoints.rebase, WidthTerminal45Endpoints.mulCore, WidthTerminal45Endpoints.mulRoles,
      WidthTerminal45Endpoints.bits, List.append_assoc]
  simp only [endpoint45, Bool.false_eq_true, if_false, raw]

def group44 (d : Bool) : Program :=
  OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 d 44 100 2

theorem group44_shape (d : Bool) : group44 d = renameProgram sig (stockGroup d) := by
  have withoutHosts (rs : List Wire) (P : Program) : StairLoan.rebindMany rs [] P = P := by
    cases rs <;> rfl
  have hosts : OddFullPass.P1LifeLoan.hostPlan1542.group d 44 100 2 = [] := rfl
  simpa only [group44, stockGroup, OddFullPass.P1LifeLoan.hostedGroup,
    OddFullPass.P1LifeLoan.placedGroups, hosts] using
      withoutHosts (StairSchedule.exclusiveRoles.drop 44) (renameProgram sig (stockGroup d))

def packetPlacement : Equiv.Perm Wire where
  toFun := sig
  invFun := sig
  left_inv := OB5.sig_invol 511 (by decide)
  right_inv := OB5.sig_invol 511 (by decide)

theorem terminal_group_replay (d : Bool) (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enable : origin (base 2400) = true) (X Y : Fp) (s : State) (m n : List Bool)
    (frame : Frame (if d then 100 else 102) origin X Y (pullState sig s)) :
    run (terminal45 false d) m s = run (group44 d) n s := by
  rw [literal_terminal_shape, group44_shape]
  apply StairLoan.renameProgram_run_eq_of packetPlacement
  exact group_run_eq d _ (WidthTerminal45LiteralShort.literal_half_law d)
    (WidthTerminal45LiteralShort.half_support d) origin ctx enable X Y _ m n frame

abbrev dec := DecoderBiasReuse.fixedLayout
abbrev mul := StairEndpointLoan44.endpointL
abbrev oddWord := OddFullPass.oddWord

structure DivEndpointInput (Y : Fp) (s : State) : Prop where
  ready : EndpointReady (pullState sig s)
  y : regValue dec.y (pullState sig s).basis = oddWord Y
  r : regValue dec.r (pullState sig s).basis =
    oddWord ((if (pullState sig s).basis (base 510) then 1 else 3) * Y)

structure MulEndpointInput (X : Fp) (s : State) : Prop where
  ready : EndpointReady (pullState sig s)
  r : regValue mul.r (pullState sig s).basis = oddWord X
  y : regValue mul.y (pullState sig s).basis = oddWord X

def stockDiv : Program :=
  renameProgram sig OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan ++ HalfFieldOB5.copyN

def stockMul : Program :=
  HalfFieldOB5.copyN ++ renameProgram sig OddFullPass.InverseTailCOdd.endPacket760OddLoan44

theorem div_endpoint_replay (Y : Fp) (s : State) (m : List Bool) (hadmission1541 : DivEndpointInput Y s) :
    ∃ n, run (endpoint45 true) m s = run stockDiv n s := by
  let new := renameProgram sig divEndpoint
  let old := renameProgram sig OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan
  obtain ⟨e, eq⟩ := WidthTerminal45.divEndpoint_placed_stock Y s (m.take (measurementCount new))
    hadmission1541.ready hadmission1541.y hadmission1541.r
  obtain ⟨n, joined⟩ := StairLoanInverse.join_records old HalfFieldOB5.copyN s e
    (m.drop (measurementCount new))
  refine ⟨n, ?_⟩
  rw [div_endpoint_shape]
  change run (new ++ HalfFieldOB5.copyN) m s = run (old ++ HalfFieldOB5.copyN) n s
  rw [run_append, joined, eq]

theorem mul_endpoint_replay (X : Fp) (s : State) (m : List Bool)
    (hadmission1541 : MulEndpointInput X (run HalfFieldOB5.copyN (m.take (measurementCount HalfFieldOB5.copyN)) s)) :
    ∃ n, run (endpoint45 false) m s = run stockMul n s := by
  let new := renameProgram sig mulEndpoint
  let old := renameProgram sig OddFullPass.InverseTailCOdd.endPacket760OddLoan44
  obtain ⟨e, eq⟩ := WidthTerminal45.mulEndpoint_placed_stock X _ (m.drop (measurementCount HalfFieldOB5.copyN))
    hadmission1541.ready hadmission1541.r hadmission1541.y
  obtain ⟨n, joined⟩ := StairLoanInverse.join_records HalfFieldOB5.copyN old s
    (m.take (measurementCount HalfFieldOB5.copyN)) e
  refine ⟨n, ?_⟩
  rw [mul_endpoint_shape]
  change run (HalfFieldOB5.copyN ++ new) m s = run (HalfFieldOB5.copyN ++ old) n s
  rw [run_append, joined, eq]

def terminalCandidate (d : Bool) : Program :=
  if d then terminal45 false true ++ endpoint45 true else endpoint45 false ++ terminal45 false false

def terminalReference (d : Bool) : Program :=
  if d then group44 true ++ stockDiv else stockMul ++ group44 false

theorem terminal_reference_shape (d : Bool) : terminalReference d =
    (if d then WindowParityCaller.entryTailSuffixOddNC OddFullPass.P1LifeLoan.hostPlan1542
    else WindowParityCaller.exitHeadPrefixOddNC OddFullPass.P1LifeLoan.hostPlan1542) := by
  cases d <;> simp only [terminalReference, WindowParityCaller.entryTailSuffixOddNC,
    WindowParityCaller.exitHeadPrefixOddNC, stockDiv, stockMul, group44,
    Bool.false_eq_true, if_true, if_false, List.append_assoc]

theorem division_terminal_replay (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enable : origin (base 2400) = true) (A B Y : Fp) (s : State) (m : List Bool)
    (frame : Frame 100 origin A B (pullState sig s))
    (atEnd : ∀ t, DivEndpointInput Y (run (group44 true) t s)) :
    ∃ n, run (terminalCandidate true) m s = run (terminalReference true) n s := by
  let start := m.take (measurementCount (terminal45 false true))
  let rest := m.drop (measurementCount (terminal45 false true))
  have group := terminal_group_replay true origin ctx enable A B s start [] frame
  obtain ⟨e, ends⟩ := div_endpoint_replay Y (run (group44 true) [] s) rest (atEnd [])
  obtain ⟨n, joined⟩ := StairLoanInverse.join_records (group44 true) stockDiv s [] e
  refine ⟨n, ?_⟩
  change run (terminal45 false true ++ endpoint45 true) m s = run (group44 true ++ stockDiv) n s
  rw [run_append, joined]
  change run (endpoint45 true) rest (run (terminal45 false true) start s) = _
  rw [group, ends]

theorem multiplication_terminal_replay (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enable : origin (base 2400) = true) (A B X : Fp) (s : State) (m : List Bool)
    (hadmission1541 : ∀ t, MulEndpointInput X (run HalfFieldOB5.copyN t s))
    (atGroup : ∀ t, Frame 102 origin A B (pullState sig (run stockMul t s))) :
    ∃ n, run (terminalCandidate false) m s = run (terminalReference false) n s := by
  let start := m.take (measurementCount (endpoint45 false))
  let rest := m.drop (measurementCount (endpoint45 false))
  obtain ⟨e, ends⟩ := mul_endpoint_replay X s start (hadmission1541 _)
  have group := terminal_group_replay false origin ctx enable A B (run stockMul e s) rest [] (atGroup e)
  obtain ⟨n, joined⟩ := StairLoanInverse.join_records stockMul (group44 false) s e []
  refine ⟨n, ?_⟩
  change run (endpoint45 false ++ terminal45 false false) m s = run (stockMul ++ group44 false) n s
  rw [run_append, joined]
  change run (terminal45 false false) rest (run (endpoint45 false) start s) = _
  rw [ends, group]

def terminalBefore (d : Bool) : Program :=
  if d then tail (StairSchedule.forwardLast checkpointPrimitives) ++
    low FourScratchWindow.unprefix ++ openTerminal ++ low FourScratchWindow.clearProgram
  else openTerminal ++ low FourScratchWindow.clearProgram

def terminalAfter (d : Bool) : Program :=
  if d then low FourScratchWindow.unprefix ++ closeDivision
  else low FourScratchWindow.unprefix ++ openTerminal ++ low FourScratchWindow.clearProgram ++
    tail (StairSchedule.reverseLast checkpointPrimitives)

def heldTerminal45 (d : Bool) : Program :=
  held terminal (terminalBefore d ++ (tail (terminalCandidate d) ++ terminalAfter d))

def stockTerminal45 (d : Bool) : Program :=
  terminalBefore d ++ (tail (terminalReference d) ++ terminalAfter d)

def terminalDomain : Finset Wire :=
  StairSemanticFinal.callerDomain.image StairField2V3Seg.fieldPlaceInv


/- Insert after terminalDomain. Check the eight terminal pieces before
   applying the final non-surjective placement. Both measurement
   correction lists are part of the checked operand set. -/

def terminalDomainList : List Wire :=
  (StairSemanticFinal.callerIndices.map base).map StairField2V3Seg.fieldPlaceInv

def terminalDomainMask : Nat :=
  0xe010000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000

/-- Candidate packets and endpoints share this set of raw wires. The stock
wire set also includes wire 1615. -/
def terminalWireMask (stock : Bool) : Nat :=
  let candidate := 0x2000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000034a5294a5294a5294a5294a5294a5294a5294a5294a5294a5214a5294a5297ff100000000000000000000000000000000000000000000000000000000000000005294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd00000000000020000000000000000000000000000000000000000000000000077ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  if stock then candidate ||| 2^1615 else candidate

def terminalWire (stock : Bool) (q : Wire) : Bool :=
  decide (q < 3000) && (terminalWireMask stock).testBit q

theorem terminal_wire_implies {stock : Bool} {test : Wire → Bool}
    (table : (List.range 3000).all (fun q => !(terminalWire stock q) || test q) = true)
    {q : Wire} (hit : terminalWire stock q = true) : test q = true := by
  have bound : q < 3000 := of_decide_eq_true (Bool.and_eq_true_iff.mp hit).1
  have checked := List.all_eq_true.mp table q (List.mem_range.mpr bound)
  simpa only [hit, Bool.not_true, Bool.false_or] using checked

theorem terminal_scan_implies {stock : Bool} {test : Wire → Bool} {P : Program}
    (table : (List.range 3000).all (fun q => !(terminalWire stock q) || test q) = true)
    (scan : StairWireCheck.allSites (terminalWire stock) P = true) :
    StairWireCheck.allSites test P = true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro q hq
  exact terminal_wire_implies table (List.all_eq_true.mp (List.all_eq_true.mp scan i hi) q hq)

theorem terminal_wire_domain (stock : Bool) :
    (List.range 3000).all (fun q => !(terminalWire stock q) || terminalDomainMask.testBit q) = true := by
  cases stock <;> decide +kernel

theorem terminal_mask_exact :
    StairLoan.maskOf terminalDomainList = terminalDomainMask := by
  decide +kernel

theorem terminal_scan_sites {P : Program}
    (check : StairWireCheck.allSites terminalDomainMask.testBit P = true) :
    wires P ⊆ terminalDomain := by
  intro q hq
  have bit := StairWireCheck.allSites_sound _ _ check q hq
  rw [← terminal_mask_exact] at bit
  have h : q ∈ terminalDomainList := StairLoan.mem_of_maskOf bit
  obtain ⟨v, hv, eq⟩ := List.mem_map.mp h
  exact Finset.mem_image.mpr ⟨v, List.mem_toFinset.mpr hv, eq⟩

theorem terminal_two_packets (d : Bool) (P : Nat → Program)
    (p100 : wires (renameProgram sig (P 100)) ⊆ terminalDomain)
    (p101 : wires (renameProgram sig (P 101)) ⊆ terminalDomain) :
    wires (renameProgram sig (PacketSequence.program d P 100 2)) ⊆ terminalDomain := by
  cases d <;> simp only [PacketSequence.program, Bool.false_eq_true, if_false, if_true,
    List.append_nil, List.nil_append, Six505.rename_append, wires_append, Finset.union_subset_iff]
  · exact ⟨p101, p100⟩
  · exact ⟨p100, p101⟩

theorem candidate_packet_scan (d : Bool) (k : Nat) (slot : k = 100 ∨ k = 101) :
    StairWireCheck.allSites (terminalWire false) (renameProgram sig (packet45 false d k)) = true := by
  rcases slot with rfl | rfl <;> cases d <;> as_aux_lemma => decide +kernel

theorem reference_packet_scan (d : Bool) (k : Nat) (slot : k = 100 ∨ k = 101) :
    StairWireCheck.allSites (terminalWire true) (renameProgram sig (OddFullPass.P1LifeLoan.packet d 44 k)) = true := by
  rcases slot with rfl | rfl <;> cases d <;> as_aux_lemma => decide +kernel

theorem candidate_endpoint_scan (d : Bool) :
    StairWireCheck.allSites (terminalWire false) (endpoint45 d) = true := by
  cases d <;> as_aux_lemma => decide +kernel

theorem reference_div_endpoint_scan : StairWireCheck.allSites (terminalWire true) stockDiv = true := by
  decide +kernel

theorem reference_mul_endpoint_scan : StairWireCheck.allSites (terminalWire true) stockMul = true := by
  decide +kernel

theorem candidate_packet_sites (d : Bool) (k : Nat) (slot : k = 100 ∨ k = 101) :
    wires (renameProgram sig (packet45 false d k)) ⊆ terminalDomain :=
  terminal_scan_sites (terminal_scan_implies (terminal_wire_domain false) (candidate_packet_scan d k slot))

theorem reference_packet_sites (d : Bool) (k : Nat) (slot : k = 100 ∨ k = 101) :
    wires (renameProgram sig (OddFullPass.P1LifeLoan.packet d 44 k)) ⊆ terminalDomain :=
  terminal_scan_sites (terminal_scan_implies (terminal_wire_domain true) (reference_packet_scan d k slot))

theorem candidate_group_sites (d : Bool) : wires (terminal45 false d) ⊆ terminalDomain :=
  terminal_two_packets d _ (candidate_packet_sites d 100 (Or.inl rfl))
    (candidate_packet_sites d 101 (Or.inr rfl))

theorem reference_group_sites (d : Bool) : wires (group44 d) ⊆ terminalDomain := by
  rw [group44_shape]
  exact terminal_two_packets d _ (reference_packet_sites d 100 (Or.inl rfl))
    (reference_packet_sites d 101 (Or.inr rfl))

theorem candidate_endpoint_sites (d : Bool) : wires (endpoint45 d) ⊆ terminalDomain :=
  terminal_scan_sites (terminal_scan_implies (terminal_wire_domain false) (candidate_endpoint_scan d))

theorem reference_div_endpoint_sites : wires stockDiv ⊆ terminalDomain :=
  terminal_scan_sites (terminal_scan_implies (terminal_wire_domain true) reference_div_endpoint_scan)

theorem reference_mul_endpoint_sites : wires stockMul ⊆ terminalDomain :=
  terminal_scan_sites (terminal_scan_implies (terminal_wire_domain true) reference_mul_endpoint_scan)

theorem terminalCandidate_sites (d : Bool) : wires (terminalCandidate d) ⊆ terminalDomain := by
  cases d <;> simp only [terminalCandidate, Bool.false_eq_true, if_false, if_true,
    wires_append, Finset.union_subset_iff]
  · exact ⟨candidate_endpoint_sites false, candidate_group_sites false⟩
  · exact ⟨candidate_group_sites true, candidate_endpoint_sites true⟩

theorem terminalReference_sites (d : Bool) : wires (terminalReference d) ⊆ terminalDomain := by
  cases d <;> simp only [terminalReference, Bool.false_eq_true, if_false, if_true,
    wires_append, Finset.union_subset_iff]
  · exact ⟨reference_mul_endpoint_sites, reference_group_sites false⟩
  · exact ⟨reference_group_sites true, reference_div_endpoint_sites⟩

section TerminalDomain

attribute [local irreducible] StairSemanticFinal.callerDomain
  StairOuterPlacement.fieldPlace StairField2V3Seg.fieldPlaceInv

theorem terminalDomain_mem (q : Wire) :
    q ∈ terminalDomain ↔ StairOuterPlacement.fieldPlace q ∈ StairSemanticFinal.callerDomain := by
  change q ∈ StairSemanticFinal.callerDomain.image StairField2V3Seg.fieldPlaceInv ↔ _
  refine Finset.mem_image.trans ?_
  constructor
  · rintro ⟨r, inside, eq⟩
    have forward : StairOuterPlacement.fieldPlace q = r :=
      (congrArg StairOuterPlacement.fieldPlace eq.symm).trans (StairField2V3Seg.fieldPlace_inv r)
    exact Eq.mp (congrArg (fun v : Wire => v ∈ StairSemanticFinal.callerDomain) forward.symm) inside
  · intro h
    exact ⟨StairOuterPlacement.fieldPlace q, h, StairField2V3Seg.inv_fieldPlace q⟩

end TerminalDomain

theorem tail_injective (a : Wire) (ha : a ∈ terminalDomain)
    (b : Wire) (hb : b ∈ terminalDomain)
    (eq : StairOuterPlacement.outerPlace a = StairOuterPlacement.outerPlace b) : a = b := by
  unfold StairOuterPlacement.outerPlace StairOuterPlacement.kernelPlace at eq
  have wiresEq := FlagTop.rho_injective
    ((Equiv.swap Baselines.layout.doubleSelect Baselines.layout.control).injective
      ((Wrapper5.U Baselines.layout).injective eq))
  apply StairField2V3Delta.fieldPlace_injective
  exact StairSemanticFinal.wireFn2_injOn_caller Baselines.layout Baselines.layout_widths Baselines.layout_nodup
    _ ((terminalDomain_mem a).mp ha) _ ((terminalDomain_mem b).mp hb) wiresEq

theorem division_field_terminal_shape : divisionField =
    canonicalBracket ++ move outer sign ++
    held sign (firstPacket true ++ low FourScratchWindow.clearProgram ++ tail (WindowFieldCosts.group84 true)) ++
    rows.flatMap divideRow ++ fromSign terminal 12 ++ heldTerminal45 true ++ move terminal outer := by
  simp only [divisionField, heldTerminal45, terminalBefore, terminalAfter, terminalCandidate,
    withTerminal, if_true, List.append_assoc]

theorem multiplication_field_terminal_shape : multiplicationField =
    move outer terminal ++ heldTerminal45 false ++ toSign terminal 12 ++ rows.reverse.flatMap multiplyRow ++
    held sign (tail (WindowFieldCosts.group84 false) ++ low FourScratchWindow.unprefix ++ firstPacket false) ++
    move sign outer ++ canonicalBracket := by
  simp only [multiplicationField, heldTerminal45, terminalBefore, terminalAfter, terminalCandidate,
    withTerminal, Bool.false_eq_true, if_false, List.append_assoc]

/-- The actual terminal interval while 5458 holds the selector. Use the
stock reference state to admit the two bodies. The unchanged outer records
stay with their original gates. -/
theorem held_terminal_replay (d : Bool) (s : State) (m : List Bool)
    (hadmission1541 :
      let u := pullState StairOuterPlacement.outerPlace
        (run (terminalBefore d) (m.take (measurementCount (terminalBefore d))) s)
      ∀ t, ∃ e, run (terminalCandidate d) t u = run (terminalReference d) e u) :
    ∃ n, run (heldTerminal45 d) m (placeState terminal s) = placeState terminal (run (stockTerminal45 d) n s) := by
  obtain ⟨n, eq⟩ := StairLoanInverse.replace_block_exists (terminalBefore d)
    (tail (terminalCandidate d)) (tail (terminalReference d)) (terminalAfter d) s m (fun t => by
      obtain ⟨e, same⟩ := hadmission1541 t
      exact ⟨e, place_run_eq StairOuterPlacement.outerPlace tail_injective
        (terminalCandidate_sites d) (terminalReference_sites d) t e _ same⟩)
  refine ⟨n, ?_⟩
  rw [heldTerminal45, stockTerminal45, held_run, eq]

end ECDSAAdd.Entrant.Point1541




namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1
open StairPacket StairConcreteAssembly StairPhysicalLayout

section

attribute [local irreducible] run measurementCount wires

def signCleared (s : State) : State := placeState sign (ParityEven.put s sign false)

def divisionFirstStock : Program :=
  firstPacket true ++ low FourScratchWindow.clearProgram ++ tail (WindowFieldCosts.group84 true)

def divisionRowsStock : Program :=
  tail (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4 ++
    PackCutOdd.cutRowOdd 62 47 450 465 23 90 2 ++
    PackCutOdd.cutRowOdd 47 32 465 480 31 93 2 ++
    PackCutOdd.cutRowOdd 32 22 480 490 37 96 1 ++
    PackCutOdd.cutRowOdd 22 12 490 500 42 98 1)

def divisionEndStock : Program :=
  tail (StairSchedule.forwardLast checkpointPrimitives) ++ low FourScratchWindow.unprefix ++
  openTerminal ++ withTerminal (WindowParityCaller.entryTailSuffixOddNC OddFullPass.P1LifeLoan.hostPlan1542) ++
  closeDivision

def divisionFirst : Program :=
  canonicalBracket ++ move outer sign ++ held sign divisionFirstStock

def divisionRows : Program := rows.flatMap divideRow

def divisionEnd : Program :=
  fromSign terminal 12 ++ held terminal (tail (StairSchedule.forwardLast checkpointPrimitives) ++
    low FourScratchWindow.unprefix ++ openTerminal ++
    withTerminal (terminal45 false true ++ endpoint45 true) ++ closeDivision) ++ move terminal outer

def multiplicationFirstStock : Program :=
  openTerminal ++ withTerminal (WindowParityCaller.exitHeadPrefixOddNC OddFullPass.P1LifeLoan.hostPlan1542) ++
    openTerminal ++ low FourScratchWindow.clearProgram ++ tail (StairSchedule.reverseLast checkpointPrimitives)

def multiplicationRowsStock : Program :=
  tail (PackCutOddExit.cutRowOddPk 22 12 490 500 42 98 1 ++
    PackCutOddExit.cutRowOddPk 32 22 480 490 37 96 1 ++
    PackCutOddExit.cutRowOddPk 47 32 465 480 31 93 2 ++
    PackCutOddExit.cutRowOddPk 62 47 450 465 23 90 2 ++
    PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4)

def multiplicationEndStock : Program :=
  tail (WindowFieldCosts.group84 false) ++ low FourScratchWindow.unprefix ++ firstPacket false

def multiplicationFirst : Program :=
  move outer terminal ++ held terminal (openTerminal ++
    withTerminal (endpoint45 false ++ terminal45 false false) ++ openTerminal ++
    low FourScratchWindow.clearProgram ++ tail (StairSchedule.reverseLast checkpointPrimitives)) ++
  toSign terminal 12

def multiplicationRows : Program := rows.reverse.flatMap multiplyRow

def multiplicationEnd : Program :=
  held sign multiplicationEndStock ++ move sign outer ++ canonicalBracket

theorem div_field_parts :
    divisionField = (divisionFirst ++ divisionRows) ++ divisionEnd := by
  simp only [divisionField, divisionFirst, divisionFirstStock, divisionRows, divisionEnd, List.append_assoc]

theorem mul_field_parts :
    multiplicationField = (multiplicationFirst ++ multiplicationRows) ++ multiplicationEnd := by
  simp only [multiplicationField, multiplicationFirst, multiplicationRows, multiplicationEnd,
    multiplicationEndStock, List.append_assoc]

theorem kernel_append (a b : Program) : kernel (a ++ b) = kernel a ++ kernel b :=
  Six505.rename_append _ a b

theorem kernel_field_rename (p : Program) : kernel (StairSchedule.fieldRename p) = low p := rfl

theorem low_append (a b : Program) : low (a ++ b) = low a ++ low b := by
  exact (congrArg kernel (StairField13V3.fieldRename_append a b)).trans (kernel_append _ _)

theorem low_borrow (p : Program) : low (renameProgram Prefix1590.borrow p) = tail p := by
  unfold low kernel tail
  simp only [StairField13V3.fieldRename_eq, renameProgram_comp]
  all_goals rfl

theorem tail_append (a b : Program) : tail (a ++ b) = tail a ++ tail b :=
  Six505.rename_append _ a b

theorem div_stock_parts :
    divisionStock = (divisionFirstStock ++ divisionRowsStock) ++ divisionEndStock := by
  simp only [divisionStock, divisionFirstStock, divisionRowsStock, divisionEndStock,
    WindowParityCaller.entryFieldHostedCutNC, WindowCallerCosts.entryLowPrefixCut,
    WindowCallerCosts.entryTailPrefixCut, WindowParityCaller.entryLowSuffixOddNC,
    openTerminal, closeDivision, withTerminal, firstPacket, JointOdd1588.hostedFirstPacketOdd,
    StairConcreteAssembly.hostPlan, kernel_append, kernel_field_rename, low_append, low_borrow,
    tail_append, List.append_assoc]

theorem mul_stock_parts :
    multiplicationStock =
      (multiplicationFirstStock ++ multiplicationRowsStock) ++ multiplicationEndStock := by
  simp only [multiplicationStock, multiplicationFirstStock, multiplicationRowsStock,
    multiplicationEndStock, WindowParityCaller.exitFieldHostedNC, WindowParityCaller.exitLowPrefixOddNC,
    WindowCallerCosts.exitLowSuffix, WindowCallerCosts.exitHeadSuffix,
    openTerminal, withTerminal, firstPacket, JointOdd1588.hostedFirstPacketOdd,
    StairConcreteAssembly.hostPlan, kernel_append, kernel_field_rename, low_append, low_borrow,
    tail_append, List.append_assoc]

/-- Replay between two encodings of the same stock cut state. The sign loan
can use a zero sign while a stock state still carries its checkpoint sign. -/
def FieldStep (prior stock candidate : Program) (input output : State → State) : Prop :=
  ∀ b R s, Reached prior b R s → ∀ fresh, ∃ old,
    run candidate fresh (input s) = output (run stock old s)

theorem append_field {prior P Q p q : Program} {src cut dst : State → State}
    (first : FieldStep prior P p src cut)
    (next : FieldStep (prior ++ P) Q q cut dst) :
    FieldStep prior (P ++ Q) (p ++ q) src dst := by
  intro b R s reach fresh
  obtain ⟨oldP, eqP⟩ := first b R s reach (fresh.take (measurementCount p))
  have after : Reached (prior ++ P) b R (run P oldP s) := by
    obtain ⟨initial, tape, encoded, same⟩ := reach
    exact ⟨initial, WindowFieldJourney.joinTapes prior tape oldP, encoded,
      (WindowFieldJourney.joined _ _ _ _ _).trans (congrArg (run P oldP) same)⟩
  obtain ⟨oldQ, eqQ⟩ := next b R _ after (fresh.drop (measurementCount p))
  refine ⟨WindowFieldJourney.joinTapes P oldP oldQ, ?_⟩
  rw [run_append, eqP, eqQ, WindowFieldJourney.joined]

theorem division_replay_of_parts (prior : Program)
    (first : FieldStep prior divisionFirstStock divisionFirst (placeState outer) signCleared)
    (mid : FieldStep (prior ++ divisionFirstStock) divisionRowsStock divisionRows
      signCleared signCleared)
    (last : FieldStep (prior ++ divisionFirstStock ++ divisionRowsStock) divisionEndStock
      divisionEnd signCleared (placeState outer)) :
    Step prior divisionStock divisionField outer outer := by
  rw [div_stock_parts, div_field_parts]
  exact append_field (append_field first mid) (by
    simpa only [← List.append_assoc] using last)

theorem multiplication_replay_of_parts (prior : Program)
    (first : FieldStep prior multiplicationFirstStock multiplicationFirst
      (placeState outer) signCleared)
    (mid : FieldStep (prior ++ multiplicationFirstStock) multiplicationRowsStock multiplicationRows
      signCleared signCleared)
    (last : FieldStep (prior ++ multiplicationFirstStock ++ multiplicationRowsStock)
      multiplicationEndStock multiplicationEnd signCleared (placeState outer)) :
    Step prior multiplicationStock multiplicationField outer outer := by
  rw [mul_stock_parts, mul_field_parts]
  exact append_field (append_field first mid) (by
    simpa only [← List.append_assoc] using last)

end

end ECDSAAdd.Entrant.Point1541


namespace ECDSAAdd.Entrant.WidthTerminalHandoff

open ECDSAAdd Arithmetic MappedCompressed Secp256k1
open StairPhysicalLayout StairOuterPlacement StairField2V3Couple
open StairField2V3RecScratch StairField2V3LastRecX StairField2V3Delta StairField2V3Seg StairField2V3Replay
open OddStockLockstep

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def terminal : Wire := 1615
def outer : Wire := base 717

theorem physical_terminal : outerPlace terminal = 5458 := by
  rw [StairPlaceFast.outerPlace_eqB]
  decide +kernel

theorem physical_outer : outerPlace outer = 4112 := by
  rw [StairPlaceFast.outerPlace_eqB]
  decide +kernel

theorem terminal_field_fixed : fieldPlace terminal = terminal := by
  rw [StairPlaceFast.fieldPlace_eqB]
  decide +kernel

theorem terminal_kernel : kernelPlace terminal = 5458 := by
  have placed := physical_terminal
  change kernelPlace (fieldPlace terminal) = 5458 at placed
  rwa [terminal_field_fixed] at placed

theorem terminal_outside : fieldPlace terminal ∉ Δv 12 := by
  intro mem
  simp only [Δv, List.mem_toFinset, List.mem_map] at mem
  obtain ⟨q, hq, eq⟩ := mem
  have same : q = terminal := by
    simpa only [inv_fieldPlace] using congrArg fieldPlaceInv eq
  exact (show terminal ∉ futurePayload 12 from by decide +kernel) (same ▸ hq)

theorem terminal_record (c : Nat) (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) (X Y : Fp) (s : State)
    (frame : Rolling1588.CutFrame c origin X Y (pullState (OB5.sig 511) s)) :
    s.basis terminal = false := by
  have zero := frame_zero c origin ctx X Y _ frame (OB5.sig 511 terminal) (by decide +kernel)
  change s.basis (OB5.sig 511 (OB5.sig 511 terminal)) = false at zero
  rwa [OB5.sig_invol 511 (by decide) terminal] at zero

theorem off_sites (q : Wire) (site : q = outer ∨ q = terminal) : Off q := by
  apply off_of_not_EP
  rcases site with rfl | rfl <;> decide +kernel

theorem terminal_from_frame (x c : Nat) (a std record : State)
    (odd : OddRel P1Life.oddWord P1Life.oddWord a std)
    (frame : FrameAt x c record) (agree : AgreeOutside (Δv 12) std record) :
    a.basis (fieldPlace terminal) = false := by
  obtain ⟨origin, X, Y, s, ctx, _, _, hframe, hrecord⟩ := frame
  exact ((pullIn_agreeRY odd.1).2 terminal (by decide +kernel)).trans
    ((agree.2 _ terminal_outside).trans
      ((hrecord terminal (off_sites terminal (Or.inr rfl))).trans (terminal_record c origin ctx X Y s hframe)))

/-- The hosted B12 group uses a model that carries the last record frame. -/
theorem terminal_after_group (plain hosted : Program) (s model : State) (m : List Bool)
    (rebound : run hosted m s = run plain m s)
    (reads : ∀ q ∈ wires plain, s.basis q = model.basis q)
    (before : s.basis terminal = false)
    (c : Nat) (origin : BasisState) (ctx : FrontierReplay1591.Context origin) (X Y : Fp)
    (frame : RouteA.Rolling1588.CutFrame P1Life.oddWord P1Life.oddWord c origin X Y
      (pullState (OB5.sig 511) (run plain m model))) :
    (run hosted m s).basis terminal = false := by
  rw [rebound]
  by_cases used : terminal ∈ wires plain
  · have zero := RouteA.Rolling1588.cutFrame_zero_region P1Life.oddWord P1Life.oddWord
      c origin ctx X Y _ frame (Placement5.H 181)
      (Or.inr (Placement5.H_region _ (by omega)))
    change (run plain m model).basis (OB5.sig 511 (base (Placement5.H 181))) = false at zero
    rw [show OB5.sig 511 (base (Placement5.H 181)) = terminal by decide +kernel] at zero
    exact ((run_local_increment plain s model m reads).2 _ used).trans zero
  · exact (run_preserves_outside plain m s _ used).trans before

theorem canonical_frame_clears (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (clean : regValue (skywalkSharedField base).a origin = 0) (Y : Fp) (s : State)
    (frame : Rolling1588Frame.EncodedCanonicalFrame false origin Y 0 s) (q : Wire)
    (site : q = outer ∨ q = terminal) : s.basis q = false := by
  have zero := StairBoundaryLoan.canonical_pulled_zero origin ctx clean Y
    (pullState (OB5.sig 511) s) frame (OB5.sig 511 q)
    (by rcases site with rfl | rfl <;> decide +kernel)
  change s.basis (OB5.sig 511 (OB5.sig 511 q)) = false at zero
  rwa [OB5.sig_invol 511 (by decide) q] at zero

theorem reference_opening_clears (k : Nat) {s : State}
    (F : StairConcreteAssembly.ExitFrame k s) (m : List Bool) (q : Wire)
    (site : q = outer ∨ q = terminal) :
    (run StairField2V3Replay.exitReferenceOpening m s).basis q = false := by
  have opening : run StairField2V3Replay.exitReferenceOpening m s =
      run (Rolling1588.firstPhase false) m s :=
    first_phase_hosted false F.sharedNodup F.historyAbove F.x F.Y.val F.x_pos F.x_lt s m F.input
  obtain ⟨origin, facts, legal, frames⟩ := Rolling1588Lifetime.first_prepared
    F.sharedNodup F.historyAbove F.selectorsAway F.x F.Y F.x_pos F.x_lt s m F.input
  have ctx := Rolling1588Lifetime.prepared_context F.sharedNodup F.selectorsAway
    F.transcript F.x F.Y s origin facts legal F.selectorG_zero F.selectorS_zero
  exact (congrArg (fun st : State => st.basis q) opening).trans
    (canonical_frame_clears origin.basis ctx facts.sourceZero F.Y
      (run (Rolling1588.firstPhase false) m s) (frames false) q site)

/-- At the actual multiplication opening cut, the archive occupies different wires. -/
theorem mul_opening_clears (k : Nat) {s t : State}
    (F : StairConcreteAssembly.ExitFrame k s) (agree : AgreeOutsideR t s) (m : List Bool)
    (q : Wire) (site : q = outer ∨ q = terminal) :
    (run StairPacket.WindowExitStages.beginW m t).basis q = false := by
  obtain ⟨n, paired⟩ := StairPacket.WindowExitStages.begin_pairNC k F agree m
  refine (paired.equality.2 q (by rcases site with rfl | rfl <;> decide +kernel)).trans ?_
  rw [StairPacket.WindowExitStages.begin_recordNC k F agree n]
  exact ((mulOpening_odd k F agree n).1.2 q (by rcases site with rfl | rfl <;> decide +kernel)).trans
    (reference_opening_clears k F n q site)

theorem endpoint_record_clears (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (X Y : Fp) (r : State) (frame : Rolling1588Frame.EncodedFieldFrame false origin X Y r)
    (q : Wire) (site : q = outer ∨ q = terminal) : r.basis q = false := by
  have region : Placement5.zeroRegion (OB5.sig 511 q - 16) := by
    unfold Placement5.zeroRegion
    rcases site with rfl | rfl <;> decide +kernel
  have placed : base (OB5.sig 511 q - 16) = OB5.sig 511 q := by
    rcases site with rfl | rfl <;> decide +kernel
  have zero := Rolling1588.encoded_zero_region base (base 2409) false ctx.hn (ctx.hp _ (by simp))
    origin ctx.env ctx.legal X Y (pullState (OB5.sig 511) r) frame _ region
  rw [placed] at zero
  change r.basis (OB5.sig 511 (OB5.sig 511 q)) = false at zero
  rwa [OB5.sig_invol 511 (by decide) q] at zero

/-- The two premises are the stock post-copy frame and the stock odd/reference agreement. -/
theorem after_copy_model (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (Y : Fp) (a b : State) (refFrame : Rolling1588Frame.EncodedFieldFrame false origin Y 0 b)
    (agree : AgreeOutsideR a b) (q : Wire) (site : q = outer ∨ q = terminal) : a.basis q = false :=
  (agree.2 q (by rcases site with rfl | rfl <;> decide +kernel)).trans
    (endpoint_record_clears origin ctx Y 0 b refFrame q site)

/-- Transport the local post-copy fact to the actual odd endpoint run and its tape. -/
theorem after_div_endpoint (p : Program) (m : List Bool) (a b model r : State)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin) (X Y : Fp)
    (odd : OddRel P1Life.oddWord P1Life.oddWord a b)
    (frame : Rolling1588Frame.EncodedFieldFrame false origin X Y r)
    (record : ∀ q, Off q → (pullIn b).basis q = r.basis q)
    (reads : ∀ q ∈ wires p, (pullIn a).basis q = model.basis q)
    (q : Wire) (site : q = outer ∨ q = terminal) (after : (run p m model).basis q = false) :
    (run (StairField2V3Entry.liftF p) m a).basis (fieldPlace q) = false := by
  rw [StairField2V3Seg.liftF_run]
  change (run p m (pullIn a)).basis (fieldPlaceInv (fieldPlace q)) = false
  rw [inv_fieldPlace]
  by_cases used : q ∈ wires p
  · exact ((run_local_increment p (pullIn a) model m reads).2 _ used).trans after
  · exact (run_preserves_outside p m (pullIn a) _ used).trans
      (((pullIn_agreeRY odd.1).2 q (by rcases site with rfl | rfl <;> decide +kernel)).trans
        ((record q (off_sites q site)).trans
          (endpoint_record_clears origin ctx X Y r frame q site)))

def divSuffix : Program :=
  StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.hostedX ++
    StairPacket.WindowFieldParity.setup

theorem suffix_sites : StairWireCheck.allSites
    (fun q => (q != fieldPlace outer) && (q != fieldPlace terminal)) divSuffix = true := by
  decide +kernel

theorem divSuffix_avoids :
    fieldPlace outer ∉ wires divSuffix ∧ fieldPlace terminal ∉ wires divSuffix := by
  constructor
  · intro used
    have site := StairWireCheck.allSites_sound _ _ suffix_sites _ used
    simp at site
  · intro used
    have site := StairWireCheck.allSites_sound _ _ suffix_sites _ used
    simp at site

theorem after_div_suffix (s : State) (m : List Bool)
    (q : Wire) (site : q = outer ∨ q = terminal) (before : s.basis (fieldPlace q) = false) :
    (run divSuffix m s).basis (fieldPlace q) = false := by
  have free : fieldPlace q ∉ wires divSuffix := by
    rcases site with rfl | rfl
    · exact divSuffix_avoids.1
    · exact divSuffix_avoids.2
  exact (run_preserves_outside divSuffix m s _ free).trans before

end ECDSAAdd.Entrant.WidthTerminalHandoff

namespace ECDSAAdd.Entrant.SquareAdmission938

open ECDSAAdd Arithmetic Secp256k1 Baselines StairSquareContract StairSquareAssembly

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
attribute [local irreducible] run renameProgram SquareOdd.fanY

theorem place_pool (q : Wire) (hq : q ∈ L0.dialogPool) :
    placeFn q ∈ L0.dialogPool := by
  unfold placeFn
  apply ControlLoan1589Square.pool L0 layout_widths
  apply Prefix1590Square.pool L0 layout_widths
  apply PrefixFrontierSquare1591.pool L0 layout_widths
  apply OwnDiagAll12PlacedQ7.pool L0 layout_widths
  apply OwnDiagAll12PlacedQ6.pool L0 layout_widths
  apply OwnQ5Square.pool L0 layout_widths
  apply OwnQ4Square.pool L0 layout_widths
  apply OwnGuardSquare.pool L0 layout_widths
  apply OwnPlusSquare.pool L0 layout_widths
  exact Square5Placement.block_pool L0 layout_widths 202 (le_refl _) q hq

theorem place_outside (q : Wire) (hq : q ∉ L0.dialogPool) :
    placeFn q = q := by
  rw [placeFn, Square5Placement.block_outside L0 layout_widths 202 (le_refl _) q hq,
    OwnPlusSquare.outside L0 layout_widths q hq, OwnGuardSquare.outside L0 layout_widths q hq,
    OwnQ4Square.outside L0 layout_widths q hq, OwnQ5Square.outside L0 layout_widths q hq,
    OwnDiagAll12PlacedQ6.outside L0 layout_widths q hq, OwnDiagAll12PlacedQ7.outside L0 layout_widths q hq,
    PrefixFrontierSquare1591.outside L0 layout_widths q hq, Prefix1590Square.outside L0 layout_widths q hq,
    ControlLoan1589Square.outside L0 layout_widths q hq]

theorem out_register : K0.core.out = L0.point.x :=
  (by decide +kernel : K0.core.out = List.range' 2 256).trans SquareOdd.x_eq.symm

/-- A pulled wire off the Y word has the same value as before the placed fan. -/
theorem pulled_fan_off (s : State) (records : List Bool) (q : Wire)
    (off : placeFn q ∉ L0.point.y) :
    (run (renameProgram StairSiteAvoidance.UG SquareOdd.fanY) records s).basis
        (StairSiteAvoidance.UG (SquareOdd.rotY (placeFn q))) =
      s.basis (StairSiteAvoidance.UG (placeFn q)) := by
  rw [(SquareOdd.rot_off (placeFn q) off).1]
  apply run_preserves_outside
  rw [renameProgram_support]
  intro used
  obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp used
  exact off ((StairSquareSites.UG_inj eq) ▸ SquareOdd.wires_fanY i hi)

/-- Range and clean-pool admission for the placed square's first branch. -/
theorem placed_fan_admission (s : State) (records : List Bool) (X : Fp)
    (x : regValue L0.point.x (pullState StairSiteAvoidance.UG s).basis = X.val)
    (clean : regValue L0.dialogPool (pullState StairSiteAvoidance.UG s).basis = 0) :
    let post := pullState (fun q => StairSiteAvoidance.UG (SquareOdd.rotY (placeFn q)))
      (run (renameProgram StairSiteAvoidance.UG SquareOdd.fanY) records s)
    regValue K0.core.out post.basis < SquareReduction.p ∧
      regValue L0.dialogPool post.basis = 0 := by
  intro post
  constructor
  · have agree (q : Wire) (hq : q ∈ L0.point.x) :
        post.basis q = (pullState StairSiteAvoidance.UG s).basis q := by
      have fixed := place_outside q (fun hp => (SquareOdd.pool_off q hp).1 hq)
      have h := pulled_fan_off s records q (by rw [fixed]; exact SquareOdd.x_not_y q hq)
      rw [fixed] at h
      change (run (renameProgram StairSiteAvoidance.UG SquareOdd.fanY) records s).basis
        (StairSiteAvoidance.UG (SquareOdd.rotY (placeFn q))) = s.basis (StairSiteAvoidance.UG q)
      rw [fixed]
      exact h
    have eq := (regValue_congr _ _ _ agree).trans x
    have prime : SquareReduction.p = p := by
      norm_num [SquareReduction.p, SquareReduction.B, SquareReduction.c, p]
    rw [out_register, eq, prime]
    exact X.isLt
  · apply (regValue_zero _ _).mpr
    intro q hq
    have hpool := place_pool q hq
    exact (pulled_fan_off s records q (SquareOdd.pool_off _ hpool).2).trans
      ((regValue_zero _ _).mp clean _ hpool)

end ECDSAAdd.Entrant.SquareAdmission938

namespace ECDSAAdd.Entrant.SquareAdmission938

open ECDSAAdd Arithmetic Challenge Secp256k1 Baselines MappedCompressed
open ControlledPointLayout CompressedPointDialog ParityEven FlagTop FlagEntry InputSentinel
open ControlPointEncodingDevelop AboveFieldPointDevelop StairPacket

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
attribute [local irreducible] run measurementCount renameProgram

def pointPrefix (C : Point) : Program :=
  FlagTop.stageNew layout C (pkW layout) ++ AboveFieldPointDevelop.encode C ++
    AboveFieldPointDevelop.eraseB

def borrowMap (q : Wire) : Wire :=
  Equiv.swap layout.doubleSelect layout.control (FlagTop.rho layout q)

theorem borrowMap_inj : Function.Injective borrowMap :=
  (Equiv.swap layout.doubleSelect layout.control).injective.comp FlagTop.rho_injective

theorem swap_commutes (f : Wire → Wire) (inj : Function.Injective f) (a b : Wire)
    (fa : f a = a) (fb : f b = b) (q : Wire) :
    f (Equiv.swap a b q) = Equiv.swap a b (f q) := by
  by_cases ha : q = a
  · subst q; simp [fa, fb]
  by_cases hb : q = b
  · subst q; simp [fa, fb]
  have na : f q ≠ a := fun eq => ha (inj (eq.trans fa.symm))
  have nb : f q ≠ b := fun eq => hb (inj (eq.trans fb.symm))
  simp [Equiv.swap_apply_def, ha, hb, na, nb]

theorem chain_commutes (f : Wire → Wire) (inj : Function.Injective f)
    (ps : List (Wire × Wire)) (fixed : ∀ t ∈ ps, f t.1 = t.1 ∧ f t.2 = t.2)
    (q : Wire) : f (Stair44PointMap.chain ps q) = Stair44PointMap.chain ps (f q) := by
  induction ps generalizing q with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨a, b⟩ := t
    have h := fixed (a,b) List.mem_cons_self
    change f (Stair44PointMap.chain ts (Equiv.swap a b q)) =
      Stair44PointMap.chain ts (Equiv.swap a b (f q))
    rw [ih (fun z hz => fixed z (List.mem_cons_of_mem _ hz)),
      swap_commutes f inj a b h.1 h.2]

theorem borrow_outer (q : Wire) :
    borrowMap (Stair44PointMap.outer q) = Stair44PointMap.outer (borrowMap q) :=
  chain_commutes borrowMap borrowMap_inj Stair44PointMap.earlyPairs (by decide +kernel) q

theorem before_prefix_pull (b : Bool) (R : Point) (initial : State)
    (valid : encodes b R initial.basis) :
    pullState (fun q => Wrapper5.U layout (Stair44PointMap.outer q)) initial = initial := by
  have wr : pullState (Wrapper5.U layout) initial = initial := by
    change pullState (Equiv.swap (layout.core.poolWire 684) (layout.core.poolWire 717)) initial = initial
    exact FieldFrameOB5.pull_swap_zero _ _ initial
      (valid.2.2 _ (by decide +kernel)) (valid.2.2 _ (by decide +kernel))
  have lower : ∀ ab ∈ Stair44PointMap.earlyPairs, 514 ≤ ab.1 ∧ 514 ≤ ab.2 := by decide +kernel
  have out : pullState Stair44PointMap.outer initial = initial :=
    (Stair44PointMap.clean_chain Stair44PointMap.earlyPairs id initial initial
      (fun ab hab => ⟨valid.2.2 _ (lower ab hab).1, valid.2.2 _ (lower ab hab).2⟩)).mpr rfl
  change pullState Stair44PointMap.outer (pullState (Wrapper5.U layout) initial) = _
  rw [wr, out]

open Classical in
theorem shaped_point {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (b : Bool) (R : Point) (initial : State) (records : List Bool)
    (valid : encodes b R initial.basis) :
    let u := run (pointPrefix (.some hc)) records initial
    ∃ (X Y : Fp) (G : Bool) (origin : State),
      PointDialogValues layout X Y G origin.basis origin.basis ∧
      G = dialogOrdinary b R (.some hc) ∧
      X.val = ControlPointEncodingDevelop.formatX (.some hc) b G R ∧
      Y.val = AboveFieldTagDevelop.formatY (.some hc) b G R ∧
      X + (if G then -cx else 0) ≠ 0 ∧
      pullState borrowMap u = put origin (pkW layout)
        (if origin.basis layout.core.generic then
          decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false) := by
  classical
  let C : Point := .some hc
  let G := dialogOrdinary b R C
  let stage := FlagTop.stageNew layout C (pkW layout)
  let enc := AboveFieldPointDevelop.encode C
  let tail := records.drop (measurementCount stage)
  let t := run stage (records.take (measurementCount stage)) initial
  let a := run enc (tail.take (measurementCount enc)) t
  let u := put a layout.control false
  let clean := put u (pkW layout) false
  let origin := pullState (FlagTop.rho layout) clean
  have st : Staged C R b t := stage_values hc b R initial _
    (StairCallerMiddle.boundary_of_encodes b R initial valid)
  have hc0 : C ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hc
  have gEq : G = ControlSentinelDevelop.generic C b R := ControlSentinelDevelop.generic_agrees C R b hc0
  have corner : (b && !G) = true → ControlSentinelDevelop.corner C R := by
    rw [gEq]
    cases b <;> by_cases hr : ControlSentinelDevelop.corner C R <;>
      simp [ControlSentinelDevelop.generic, hr]
  have gb : G = true → b = true := by
    rw [gEq]
    cases b <;> simp [ControlSentinelDevelop.generic]
  have encResult := AboveFieldTagDevelop.encode_spec hc b G R t (tail.take (measurementCount enc)) gb corner st.x st.y st.control
    st.generic (fun i => st.clean _ (work_pool i) (work_off_pk i))
  have ha : XYResult t a (formatX C b G R) (AboveFieldTagDevelop.formatY C b G R) := encResult.1
  have apool : ∀ q ∈ layout.dialogPool, q ≠ pkW layout → a.basis q = false :=
    fun q hq hp => (ha.rest q (pool_off_xy q hq)).trans (st.clean q hq hp)
  have af : a.basis layout.point.finite = false := (ha.rest _ finite_off_xy).trans st.finite
  have ag : a.basis layout.genericSelect = G := (ha.rest _ generic_off_xy).trans st.generic
  have ab : a.basis layout.control = b := (ha.rest _ control_off_xy).trans st.control
  have ae : a.basis layout.core.equalNegY = false := (ha.rest _ eneg_off_xy).trans st.eneg
  have ad : a.basis layout.doubleSelect = false := (ha.rest _ double_off_xy).trans st.double
  have apk : a.basis (pkW layout) = (G && decide ((triOf C).A < ControlSentinelDevelop.ordinaryX R)) :=
    (ha.rest _ (pool_off_xy _ (FlagEntry.pk_pool layout layout_widths))).trans st.parked
  have erased : run AboveFieldPointDevelop.eraseB (tail.drop (measurementCount enc)) a = u := by
    apply eraseB_run a _ _ _ ha.x ha.y af
      (fun q hq => apool _ (marker_work_pool q hq) (marker_work_off_pk q hq))
    rw [ag, format_recover C b G R gb]
    exact ab
  have pre : run (pointPrefix C) records initial = u := by
    simp only [pointPrefix, List.append_assoc]
    rw [run_append, run_append, erased]
  have ux := (put_reg layout.point.x a layout.control false (by decide +kernel)).trans ha.x
  have uy := (put_reg layout.point.y a layout.control false (by decide +kernel)).trans ha.y
  have uf := (put_away a _ _ false finite_off_control).trans af
  have ug := (put_away a _ _ false generic_off_control).trans ag
  have ue := (put_away a _ _ false eneg_off_control).trans ae
  have ud := (put_away a _ _ false double_off_control).trans ad
  have ucontrol := put_at a layout.control false
  have upool : ∀ q ∈ layout.dialogPool, q ≠ pkW layout → u.basis q = false :=
    fun q hq hp => (put_away a _ _ false (pool_off_control q hq)).trans (apool q hq hp)
  have upk := (put_away a _ _ false pk_off_control).trans apk
  have swap_zero : pullState (Equiv.swap layout.doubleSelect layout.control) u = u :=
    FieldFrameOB5.pull_swap_zero _ _ u ud ucontrol
  have cp : regValue layout.dialogPool clean.basis = 0 := by
    apply (regValue_zero _ _).mpr
    intro q hq
    by_cases h : q = pkW layout
    · subst q; exact put_at u _ _
    · exact (put_away u _ _ false h).trans (upool q hq h)
  let X : Fp := (formatX C b G R : Fp)
  let Y : Fp := (AboveFieldTagDevelop.formatY C b G R : Fp)
  have bounds := AboveFieldTagDevelop.format_bounds C b G R
  have Xv : X.val = formatX C b G R := ZMod.val_natCast_of_lt bounds.1
  have Yv : Y.val = AboveFieldTagDevelop.formatY C b G R := ZMod.val_natCast_of_lt bounds.2
  have cxv := (put_reg layout.point.x u (pkW layout) false (by decide +kernel)).trans (ux.trans Xv.symm)
  have cyv := (put_reg layout.point.y u (pkW layout) false (by decide +kernel)).trans (uy.trans Yv.symm)
  have p := FlagTop.pulled_values clean X Y G cxv cyv
    ((put_away u _ _ false (by decide +kernel)).trans uf)
    ((put_away u _ _ false (by decide +kernel)).trans ug)
    ((put_away u _ _ false (by decide +kernel)).trans ue)
    ((put_away u _ _ false (by decide +kernel)).trans ud) cp
  have values : PointDialogValues layout X Y G origin.basis origin.basis :=
    ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, fun _ _ => rfl⟩
  have Xcode (hg : G = true) : X.val = InputSentinel.codeX R := by
    simp only [Xv, ControlPointEncodingDevelop.formatX, hg,
      Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false, codeX_ordinary]
  have den : X + (if G then -cx else 0) ≠ 0 := by
    by_cases hg : G = true
    · obtain ⟨_, h0, h1, h2, h3⟩ := (dialogOrdinary_true b R C hc0).mp hg
      cases R with
      | zero => exact absurd rfl h0
      | @some x y hr =>
        have hX : X = x := ZMod.val_injective _ (Xcode hg)
        rw [hX, hg]
        simpa only [if_true, ← sub_eq_add_neg] using
          sub_ne_zero.mpr (dialog_denominators_ne_zero hr hc h1 h2 h3).1
    · have gf : G = false := by simpa using hg
      simpa only [X, gf, Bool.false_eq_true, if_false, add_zero] using
        ControlPointEncodingDevelop.formatX_fp_ne_zero C b G R
  have pk : u.basis (pkW layout) = (if origin.basis layout.core.generic then
      decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false) := by
    rw [values.generic, upk]
    by_cases hg : G = true
    · simpa only [G, C, codeX_ordinary] using FlagTop.flag_eq hc b R X (Xcode hg)
    · have gf : G = false := by simpa using hg
      simp only [gf, Bool.false_and, Bool.false_eq_true, if_false]
  have restore : put clean (pkW layout) (u.basis (pkW layout)) = u := by
    apply State.extensionality
    · rfl
    · funext q
      by_cases h : q = pkW layout
      · subst q; exact put_at _ _ _
      · rw [put_away _ _ _ _ h, put_away _ _ _ _ h]
  have pulled : pullState (FlagTop.rho layout) u = put origin (pkW layout) (u.basis (pkW layout)) := by
    have localPut := SquareOdd.pullState_write_at (FlagTop.rho layout) (pkW layout)
      (fun _ h => FlagTop.rho_injective h) clean.phase clean.basis (u.basis (pkW layout))
    rw [FlagTop.rho_pk] at localPut
    exact (congrArg (pullState (FlagTop.rho layout)) restore.symm).trans localPut
  dsimp only
  rw [pre]
  refine ⟨X, Y, G, origin, values, rfl, Xv, Yv, den, ?_⟩
  change pullState (FlagTop.rho layout) (pullState
    (Equiv.swap layout.doubleSelect layout.control) u) = _
  rw [swap_zero, pulled, pk]

def placedPointPrefix (C : Point) : Program :=
  renameProgram (Wrapper5.U layout) (Stair44PointMap.encode (pointPrefix C))

def stockPrefix (C : Point) (cx cy : Fp) : Program :=
  placedPointPrefix C ++ renameProgram StairSiteAvoidance.UG (WindowPointDivision.partNC cx cy)

open Classical in
theorem stock_prefix_inputs {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (b : Bool) (R : Point) (initial : State) (records : List Bool)
    (valid : encodes b R initial.basis) :
    let t := pullState StairSiteAvoidance.UG (run (stockPrefix (.some hc) cx cy) records initial)
    ∃ (X Y : Fp) (G : Bool) (origin : State),
      PointDialogValues layout X Y G origin.basis origin.basis ∧
      G = dialogOrdinary b R (.some hc) ∧
      X.val = ControlPointEncodingDevelop.formatX (.some hc) b G R ∧
      Y.val = AboveFieldTagDevelop.formatY (.some hc) b G R ∧
      X + (if G then -cx else 0) ≠ 0 ∧
      t = run (WindowPointDivision.partNC cx cy)
        (records.drop (measurementCount (placedPointPrefix (.some hc))))
        (pullState Stair44PointMap.outer.symm (put origin (pkW layout)
          (if origin.basis layout.core.generic then
            decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false))) := by
  let C : Point := .some hc
  let pointPhysical := placedPointPrefix C
  let pointRecords := records.take (measurementCount pointPhysical)
  let f (q : Wire) := Wrapper5.U layout (Stair44PointMap.outer q)
  let st := run pointPhysical pointRecords initial
  let t := run (pointPrefix C) pointRecords initial
  have pull_point : pullState f st = t := by
    have h := run_rename f ((Wrapper5.U layout).injective.comp Stair44PointMap.outer.injective)
      (pointPrefix C) pointRecords initial
    rw [before_prefix_pull b R initial valid] at h
    simpa only [st, pointPhysical, placedPointPrefix, Stair44PointMap.encode, renameProgram_comp] using h
  have lift : pullState StairSiteAvoidance.UG st =
      pullState Stair44PointMap.outer.symm (pullState borrowMap t) := by
    rw [← pull_point]
    apply State.extensionality
    · rfl
    funext q
    change st.basis (Wrapper5.U layout (borrowMap q)) =
      st.basis (Wrapper5.U layout (Stair44PointMap.outer
        (borrowMap (Stair44PointMap.outer.symm q))))
    rw [← borrow_outer, Equiv.apply_symm_apply]
  obtain ⟨X, Y, G, origin, values, gEq, xEq, yEq, den, parked⟩ := shaped_point hc b R initial pointRecords valid
  dsimp only
  refine ⟨X, Y, G, origin, values, gEq, xEq, yEq, den, ?_⟩
  simp only [stockPrefix]
  rw [run_append, run_rename _ StairSquareSites.UG_inj, lift, parked]

theorem stock_prefix_frame {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (b : Bool) (R : Point) (initial : State) (records : List Bool)
    (valid : encodes b R initial.basis) :
    let t := pullState StairSiteAvoidance.UG (run (stockPrefix (.some hc) cx cy) records initial)
    ∃ (X : Fp), regValue layout.point.x t.basis = X.val ∧ regValue layout.dialogPool t.basis = 0 := by
  obtain ⟨X, Y, G, origin, values, _, _, _, den, eq⟩ := stock_prefix_inputs hc b R initial records valid
  have division := WindowPointDivision.stageNC (WindowKernelReplay.division_oddNC ExteriorDivReady.entryOddNC)
    cx cy X Y G origin (records.drop (measurementCount (placedPointPrefix (.some hc)))) values den
  dsimp only
  rw [eq]
  exact ⟨_, division.2.x, division.2.clean⟩

end ECDSAAdd.Entrant.SquareAdmission938

namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1 Baselines
open StairPacket StairConcreteAssembly StairPhysicalLayout StairSquareContract StairSquareAssembly

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

theorem square_prefix_shape {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    beforeDivision (.some hc) cx cy ++ divisionStock ++ beforeSquare =
      SquareAdmission938.stockPrefix (.some hc) cx cy := by
  have kernel_map : StairOuterPlacement.kernelPlace =
      (fun q => StairSiteAvoidance.UG (wireFn2 layout q)) := rfl
  have phase_map : StairOuterPlacement.phasePlace =
      (fun q => StairSiteAvoidance.UG (wireFn2 layout (Rolling1588Lifetime.phaseHost q))) := rfl
  simp only [beforeDivision, divisionStock, beforeSquare, point, generic, kernel, phase,
    SquareAdmission938.stockPrefix, SquareAdmission938.placedPointPrefix, SquareAdmission938.pointPrefix,
    WindowPointDivision.partNC, Stair44PlacedHead.routed, OddOuterBridge.routedOdd,
    WindowParityCaller.divideNC, kernel_map, phase_map, Stair44Outer.kernelPlace, Stair44Outer.phasePlace,
    Six505.rename_append, renameProgram_comp, Function.comp_def, List.append_assoc]

/-- The actual stock prefix supplies exactly the two premises of the placed square. -/
theorem reached_square_admission {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (b : Bool) (R : Point) (s : State)
    (reached : Reached (beforeDivision (.some hc) cx cy ++ divisionStock ++ beforeSquare) b R s)
    (records : List Bool) :
    let post := pullState (fun q => StairSiteAvoidance.UG (SquareOdd.rotY (placeFn q)))
      (run (renameProgram StairSiteAvoidance.UG SquareOdd.fanY) records s)
    regValue K0.core.out post.basis < SquareReduction.p ∧
      regValue L0.dialogPool post.basis = 0 := by
  obtain ⟨initial, tape, encoded, eq⟩ := reached
  rw [square_prefix_shape hc] at eq
  obtain ⟨X, value, clean⟩ := SquareAdmission938.stock_prefix_frame hc b R initial tape encoded
  rw [eq] at value clean
  exact SquareAdmission938.placed_fan_admission s records X value clean

end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.SquareAdmission938

open ECDSAAdd Arithmetic MappedCompressed Secp256k1 BalancedField Baselines
open ControlledPointLayout CompressedPointDialog CompressedAllocation CompressedFieldSupport
open DirectSkywalk ParityEven StairSemanticFinal StairConcreteAssembly StairPacket Rolling1588Lifetime

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
attribute [local irreducible] run measurementCount wires renameProgram

def mulTick : Program := renameProgram phaseHost Stair44Kernel.firstR

def mulAfterTick : Program := renameProgram phaseHost
  (WindowWalkCosts.forward false 84 ++ Stair44Outer.forwardEnd)

theorem mul_begin_shape : WindowExitStages.beginW = mulTick ++ mulAfterTick := by
  simp only [WindowExitStages.beginW, WindowStartStates.opening, WindowKernelPrograms.openWalk,
    WindowExitStages.endF, mulTick, mulAfterTick, Six505.rename_append, List.append_assoc]

theorem mul_begin_support : wires WindowExitStages.beginW ⊆ callerDomain := by
  have good := WindowReleaseProof.multiplicationNC_sites 0
  rw [WindowMiddleContract.mul_head_splitNC, WindowExitStages.newShapeNC] at good
  intro q hq
  apply good
  simp only [WindowExitStages.newPNC, wires_append, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl hq))

theorem mul_tick_support : wires mulTick ⊆ callerDomain := by
  intro q hq
  apply mul_begin_support
  rw [mul_begin_shape, wires_append]
  exact Finset.mem_union_left _ hq

theorem mul_after_tick_support : wires mulAfterTick ⊆ callerDomain := by
  intro q hq
  apply mul_begin_support
  rw [mul_begin_shape, wires_append]
  exact Finset.mem_union_right _ hq

/-- The stock `actualNC` square output, at the input of the rest of beginW. -/
theorem square_output_tick (k X Y : Fp) (G : Bool) (origin : BasisState)
    (std odd w actual : State) (records : List Bool)
    (values : PointDialogValues layout X Y G origin std.basis)
    (ph : odd.phase = std.phase) (off : ∀ q, q ∉ layout.point.y → odd.basis q = std.basis q)
    (hy : regValue layout.point.y odd.basis = EntryFuseOdd.oddWord (Y / 2))
    (w_run : run (SquareCarryLoan719BF.program layout ++ fastConstAdd layout layout.point.x k) [] std = w)
    (actual_run : run (WindowParityCaller.squareNC k) records odd = actual) :
    let z := X - (if G then Y * Y else 0) + (if G then (SquareCarryLoan719BF.K : Fp) else 0)
    let x := z + (if G then k else 0)
    PointDialogValues layout x Y G origin w.basis ∧
    actual.phase = (run Stair44Splits.tick [] w).phase ∧
    regValue layout.point.y actual.basis = EntryFuseOdd.oddWord (Y / 2) ∧
    ∀ q, q ∉ layout.point.y → actual.basis q = (run Stair44Splits.tick [] w).basis q := by
  intro z x
  have sqA := SquareCarryLoan719BF.step layout layout_widths layout_nodup X Y G origin
  have add := fastStep_addX layout layout_widths layout_nodup z Y G origin k
  have vw : PointDialogValues layout x Y G origin w.basis := by
    rw [← w_run]
    exact ((sqA.seq add) std [] values).2
  have ref : run (Stair44Square.program k) records std = run Stair44Splits.tick [] w :=
    (Stair44PointSecond.squareCut k X Y G origin std w records values w_run x.val vw.x x.isLt vw.clean).trans
      (Stair44PlacedHead.encodedTick w [] vw.clean).symm
  have sq := WindowParityCaller.squareNC_correct k X Y G origin std odd records values ph off hy
  rw [actual_run, ref] at sq
  exact ⟨vw, sq⟩

/-- Build both real kernel inputs, and compare the executed first tick on all caller wires. -/
theorem mul_tick_frame (cx X Y : Fp) (G : Bool) (origin : BasisState) (w actual : State)
    (values : PointDialogValues layout X Y G origin w.basis) (nonzero : X ≠ 0)
    (phase : actual.phase = (run Stair44Splits.tick [] w).phase)
    (outside : ∀ q, q ∉ layout.point.y → actual.basis q = (run Stair44Splits.tick [] w).basis q)
    (half : regValue layout.point.y actual.basis = EntryFuseOdd.oddWord (Y / 2)) :
    ∃ (tStd : State) (F : ExitFrame cx.val tStd) (tOdd : State),
      OddStockLockstep.AgreeOutsideR tOdd tStd ∧
      regValue OddStockLockstep.fieldR tOdd.basis = P1Life.oddWord (F.Y / 2) ∧
      (run mulTick [] tOdd).phase = actual.phase ∧
      ∀ q ∈ callerDomain, (run mulTick [] tOdd).basis q = actual.basis (wireFn2 layout q) := by
  let wOdd : State := ⟨w.phase, fun q => if q ∈ layout.point.y then actual.basis q else w.basis q⟩
  have off (q : Wire) (hq : q ∉ layout.point.y) : wOdd.basis q = w.basis q := by
    simp only [wOdd, if_neg hq]
  have ry : regValue layout.point.y wOdd.basis = EntryFuseOdd.oddWord (Y / 2) :=
    (regValue_congr _ _ _ (fun q hq => by simp only [wOdd, if_pos hq])).trans half
  have mulSites : wires (WindowKernelPrograms.multiplication 0) ⊆ callerDomain :=
    WindowReleaseProof.multiplication 0 ExteriorCaller.exitFieldHosted_corrected
  have skipY := WindowPointSecond.tick_notY mulSites
  have tickOdd : run Stair44Splits.tick [] wOdd = actual := by
    have pair := WindowPointSecond.agreeOff_run layout.point.y Stair44Splits.tick skipY
      (a := wOdd) (b := w) rfl off []
    apply State.extensionality
    · exact pair.1.trans phase.symm
    · funext q
      by_cases hy : q ∈ layout.point.y
      · rw [run_preserves_outside _ [] wOdd q (fun h => skipY q h hy)]
        simp only [wOdd, if_pos hy]
      · exact (pair.2 q hy).trans (outside q hy).symm
  let f := wireFn2 layout
  let a := ECDSAAdd.Entrant.selInput callerDomain f w
  let b := ECDSAAdd.Entrant.selInput callerDomain f wOdd
  have aBits (q : Wire) (hq : q ∈ callerDomain) : a.basis q = w.basis (f q) := by
    simp only [a, ECDSAAdd.Entrant.selInput, if_pos hq]
  have bBits (q : Wire) (hq : q ∈ callerDomain) : b.basis q = wOdd.basis (f q) := by
    simp only [b, ECDSAAdd.Entrant.selInput, if_pos hq]
  have zero (q : Wire) (hq : f q ∈ layout.dialogPool) : a.basis q = false := by
    by_cases used : q ∈ callerDomain
    · exact (aBits q used).trans ((regValue_zero _ _).mp values.clean _ hq)
    · simp only [a, ECDSAAdd.Entrant.selInput, if_neg used]
  rcases placement2 layout layout_widths layout_nodup with ⟨_, dx, dy, _, _, sg, ss, _⟩
  have injective := wireFn2_injOn_caller layout layout_widths layout_nodup
  have input : SkywalkArithmeticInput base X.val Y.val a.basis := by
    refine ⟨?_, ?_, ?_⟩
    · change regValue (wireBlock base 770 256) a.basis = X.val
      rw [ECDSAAdd.Entrant.selRegMap f _ a.basis w.basis
        (fun q hq => aBits q (divisor_caller (List.mem_toFinset.mpr hq))), dx]
      exact values.x
    · change regValue (wireBlock base 2056 256) a.basis = Y.val
      rw [ECDSAAdd.Entrant.selRegMap f _ a.basis w.basis
        (fun q hq => aBits q (numerator_caller (List.mem_toFinset.mpr hq))), dy]
      exact values.y
    · intro q hq hn hr
      by_cases used : q ∈ callerDomain
      · exact zero q (sharedWork_caller layout layout_widths q hq used hn hr)
      · simp only [a, ECDSAAdd.Entrant.selInput, if_neg used]
  have same (q : Wire) (hq : q ∉ wireBlock base 2056 256) : b.basis q = a.basis q := by
    by_cases used : q ∈ callerDomain
    · rw [bBits q used, aBits q used]
      apply off
      rw [← dy]
      intro hit
      obtain ⟨r, hr, er⟩ := List.mem_map.mp hit
      exact hq ((injective q used r (numerator_caller (List.mem_toFinset.mpr hr)) er.symm) ▸ hr)
    · simp only [a, b, ECDSAAdd.Entrant.selInput, if_neg used]
  have logicalHalf : regValue (wireBlock base 2056 256) b.basis = EntryFuseOdd.oddWord (Y / 2) := by
    rw [ECDSAAdd.Entrant.selRegMap f _ b.basis wOdd.basis
      (fun q hq => bBits q (numerator_caller (List.mem_toFinset.mpr hq))), dy]
    exact ry
  have config := MappedCompressed.LaneA.laneLogical_config
  have above : History5.HistoryAbove base := by intro j hj; simp [base]
  have pos : 0 < X.val := Nat.pos_of_ne_zero (fun h => nonzero ((ZMod.val_eq_zero X).mp h))
  let F : ExitFrame cx.val a := ⟨cx.isLt, config.1, above, config.2.1, config.2.2,
    X.val, Y, pos, X.isLt, input, zero _ sg, zero _ ss⟩
  have played := run_rename_pool f callerDomain injective mulTick mul_tick_support [] b wOdd rfl bBits
  have tickShape : renameProgram f mulTick = Stair44Splits.tick := Stair44Splits.tick_eq
  rw [tickShape, tickOdd] at played
  exact ⟨a, F, b, ⟨rfl, same⟩, logicalHalf, played.1.symm, fun q hq => (played.2 q hq).symm⟩

end ECDSAAdd.Entrant.SquareAdmission938

namespace ECDSAAdd.Entrant.SquareAdmission938

open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1 BalancedField Baselines
open ControlledPointLayout CompressedPointDialog CompressedAllocation CompressedFieldSupport
open EntryFuse EntryFuseFinite FlagEntry FlagExit DirectSkywalk ParityEven ParityUniform ParityXEntry
open Stair44PlacedHead StairSemanticFinal StairPacket ParityStageBothInverse23

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
attribute [local irreducible] run measurementCount

def denominator (cx X : Fp) (G : Bool) : Fp := X + (if G then -cx else 0)

def slope (cx cy X Y : Fp) (G : Bool) : Fp :=
  (Y + (if G then -cy else 0)) / denominator cx X G

def mulDenominator (cx cy X Y : Fp) (G : Bool) : Fp :=
  denominator cx X G - (if G then slope cx cy X Y G * slope cx cy X Y G else 0) +
    (if G then (SquareCarryLoan719BF.K : Fp) else 0) + (if G then ReflectionE1.correction cx else 0)

open Classical in
theorem mul_denominator_nonzero {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (b : Bool) (R : Point) (X Y : Fp) (G : Bool)
    (hg : G = dialogOrdinary b R (.some hc))
    (hx : X.val = ControlPointEncodingDevelop.formatX (.some hc) b G R)
    (hy : Y.val = AboveFieldTagDevelop.formatY (.some hc) b G R)
    (nonzero : denominator cx X G ≠ 0) : mulDenominator cx cy X Y G ≠ 0 := by
  classical
  cases G with
  | false =>
    simpa only [mulDenominator, Bool.false_eq_true, if_false, sub_zero, add_zero] using nonzero
  | true =>
    have hC : (.some hc : Point) ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hc
    obtain ⟨_, hR, h1, h2, h3⟩ := (dialogOrdinary_true b R _ hC).mp hg.symm
    cases R with
    | zero => exact absurd rfl hR
    | @some x y hr =>
      have hX : X = x := by
        apply ZMod.val_injective _
        simpa only [ControlPointEncodingDevelop.formatX, Bool.not_true, Bool.and_false,
          Bool.false_eq_true, if_false, ← ControlPointEncodingDevelop.codeX_ordinary] using hx
      have hY : Y = y := by
        apply ZMod.val_injective _
        simpa only [AboveFieldTagDevelop.formatY, Bool.not_true, Bool.and_false,
          Bool.false_eq_true, if_false] using hy
      subst X
      subst Y
      have den := dialog_denominators_ne_zero hr hc h1 h2 h3
      have e := (generic_inplace_values x y cx cy den.1).2.1
      have he : (x - cx) - genericSlope x y cx cy * genericSlope x y cx cy + 3 * cx =
          cx - genericX x y cx cy := e
      have eq : mulDenominator cx cy x y true = cx - genericX x y cx cy := by
        simp only [mulDenominator, denominator, slope, if_true, ← sub_eq_add_neg]
        change (x - cx) - genericSlope x y cx cy * genericSlope x y cx cy +
          (SquareCarryLoan719BF.K : Fp) + ReflectionE1.correction cx = _
        rw [← he]
        unfold ReflectionE1.correction
        ring
      rw [eq]
      exact den.2

theorem canonical_division_frame (cx cy X Y : Fp) (G : Bool) (origin : State)
    (values : PointDialogValues layout X Y G origin.basis origin.basis)
    (positive : denominator cx X G ≠ 0) :
    let flag := if origin.basis layout.core.generic then
      decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false
    let H := (entryYAll layout (-cy) ++ entryXNew layout (pkW layout) (-cx)) ++ restEntry layout
    let std := run H [] (put origin (pkW layout) flag)
    std.phase = origin.phase ∧
      PointDialogValues layout (denominator cx X G) (slope cx cy X Y G) G origin.basis std.basis := by
  have sep : pkW layout ≠ layout.core.generic :=
    FlagTop.pk_flag _ (by simp [ControlledPointLayout.inPlaceFlags])
  have ref := entryStageAll_step layout layout_widths layout_nodup X Y (-cx) (-cy) G origin.basis positive
    origin (padE layout cy cx []) values
  rw [← (head_pad layout layout_widths layout_nodup cx cy X Y origin values.x values.y values.clean sep).run_eq []] at ref
  exact ref

end ECDSAAdd.Entrant.SquareAdmission938

namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1 Baselines
open StairPacket StairConcreteAssembly StairPhysicalLayout StairSemanticFinal CompressedPointDialog
open SquareAdmission938

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
attribute [local irreducible] run measurementCount renameProgram

theorem after_square_shape : afterSquare = renameProgram StairOuterPlacement.kernelPlace mulAfterTick := by
  simp only [afterSquare, phase, mulAfterTick, renameProgram_comp, Function.comp_def]
  rfl

theorem match_kernel_injective (a : Wire) (ha : a ∈ callerDomain)
    (b : Wire) (hb : b ∈ callerDomain)
    (eq : StairOuterPlacement.kernelPlace a = StairOuterPlacement.kernelPlace b) : a = b :=
  wireFn2_injOn_caller layout layout_widths layout_nodup a ha b hb
    (StairSquareSites.UG_inj eq)

theorem after_tick_matches (tOdd logical physical : State) (tape : List Bool)
    (placed : pullState StairSiteAvoidance.UG physical = logical)
    (phase : (run mulTick [] tOdd).phase = logical.phase)
    (bits : ∀ q ∈ callerDomain, (run mulTick [] tOdd).basis q = logical.basis (wireFn2 layout q)) :
    let a := run WindowExitStages.beginW (WindowFieldJourney.joinTapes mulTick [] tape) tOdd
    let s := run afterSquare tape physical
    a.phase = s.phase ∧ ∀ q ∈ callerDomain, a.basis q = s.basis (StairOuterPlacement.kernelPlace q) := by
  have inputPhase := phase.trans (congrArg State.phase placed).symm
  have inputBits (q : Wire) (hq : q ∈ callerDomain) :
      (run mulTick [] tOdd).basis q = physical.basis (StairOuterPlacement.kernelPlace q) :=
    (bits q hq).trans (congrArg (fun st : State => st.basis (wireFn2 layout q)) placed).symm
  have output := run_rename_pool StairOuterPlacement.kernelPlace callerDomain match_kernel_injective
    mulAfterTick mul_after_tick_support tape (run mulTick [] tOdd) physical inputPhase inputBits
  dsimp only
  rw [after_square_shape, mul_begin_shape, WindowFieldJourney.joined]
  exact ⟨output.1.symm, fun q hq => (output.2 q hq).symm⟩

/-- The multiplication starts at the real stock point state following the square and opening walk. -/
theorem reached_mul_opening {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (enabled : Bool) (R : Point) (s : State)
    (reached : Reached (beforeDivision (.some hc) cx cy ++ divisionStock ++ beforeSquare ++
      squareStock (ReflectionE1.correction cx) ++ afterSquare) enabled R s) :
    ∃ (tStd : State) (F : ExitFrame cx.val tStd) (tOdd : State) (tape : List Bool),
      OddStockLockstep.AgreeOutsideR tOdd tStd ∧
      regValue OddStockLockstep.fieldR tOdd.basis = P1Life.oddWord (F.Y / 2) ∧
      let a := run WindowExitStages.beginW tape tOdd
      a.phase = s.phase ∧ ∀ q ∈ callerDomain, a.basis q = s.basis (StairOuterPlacement.kernelPlace q) := by
  obtain ⟨initial, records, valid, eq⟩ := reached
  let k := ReflectionE1.correction cx
  let P := stockPrefix (.some hc) cx cy
  let divTape := records.take (measurementCount P)
  let sqAndAfter := records.drop (measurementCount P)
  let sqTape := sqAndAfter.take (measurementCount (squareStock k))
  let afterTape := sqAndAfter.drop (measurementCount (squareStock k))
  let divPhysical := run P divTape initial
  let odd := pullState StairSiteAvoidance.UG divPhysical
  let sqPhysical := run (squareStock k) sqTape divPhysical
  have emitted : beforeDivision (.some hc) cx cy ++ divisionStock ++ beforeSquare ++
      squareStock k ++ afterSquare = P ++ (squareStock k ++ afterSquare) := by
    change _ = stockPrefix (.some hc) cx cy ++ (squareStock k ++ afterSquare)
    rw [← square_prefix_shape hc]
    simp only [List.append_assoc]
  have done : s = run afterSquare afterTape sqPhysical := by
    rw [emitted, run_append, run_append] at eq
    exact eq.symm
  obtain ⟨X, Y, G, origin, values, gEq, xEq, yEq, den, divEq⟩ :=
    stock_prefix_inputs hc enabled R initial divTape valid
  have divOdd := WindowPointDivision.stageNC (WindowKernelReplay.division_oddNC ExteriorDivReady.entryOddNC)
    cx cy X Y G origin (divTape.drop (measurementCount (placedPointPrefix (.some hc)))) values den
  have hOdd : odd.phase = origin.phase ∧ SqOddContract.PointDialogValuesOdd layout
      (denominator cx X G) (slope cx cy X Y G) G origin.basis odd.basis := by
    dsimp only [odd, divPhysical]
    rw [divEq]
    exact divOdd
  let e := if origin.basis layout.core.generic then
    decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false
  let H := (ParityUniform.entryYAll layout (-cy) ++ FlagEntry.entryXNew layout (FlagEntry.pkW layout) (-cx)) ++
    ParityStageBothInverse23.restEntry layout
  let std := run H [] (ParityEven.put origin (FlagEntry.pkW layout) e)
  have divStd := canonical_division_frame cx cy X Y G origin values den
  have hStd : std.phase = origin.phase ∧ PointDialogValues layout
      (denominator cx X G) (slope cx cy X Y G) G origin.basis std.basis := divStd
  have ag := SqOddContract.agree_of_valuesOdd hOdd hStd
  let w := run (SquareCarryLoan719BF.program layout ++ fastConstAdd layout layout.point.x k) [] std
  let squareLogical := run (WindowParityCaller.squareNC k) sqTape odd
  have rawSquare := square_output_tick k (denominator cx X G) (slope cx cy X Y G)
    G origin.basis std odd w squareLogical sqTape hStd.2 ag.1 ag.2.1 ag.2.2 rfl rfl
  have squareMap : pullState StairSiteAvoidance.UG sqPhysical = squareLogical :=
    run_rename StairSiteAvoidance.UG StairSquareSites.UG_inj (WindowParityCaller.squareNC k) sqTape divPhysical
  have nonzero := mul_denominator_nonzero hc enabled R X Y G gEq xEq yEq den
  obtain ⟨tStd, F, tOdd, same, half, tickPhase, tickBits⟩ :=
    mul_tick_frame cx (mulDenominator cx cy X Y G) (slope cx cy X Y G) G origin.basis w squareLogical
      rawSquare.1 nonzero rawSquare.2.1 rawSquare.2.2.2 rawSquare.2.2.1
  refine ⟨tStd, F, tOdd, WindowFieldJourney.joinTapes mulTick [] afterTape, same, half, ?_⟩
  rw [done]
  exact after_tick_matches tOdd squareLogical sqPhysical afterTape squareMap tickPhase tickBits

end ECDSAAdd.Entrant.Point1541




section
set_option autoImplicit false

namespace ECDSAAdd.Entrant.OddStockLockstep

open ECDSAAdd Arithmetic RecordedQuantum Challenge MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3Couple StairField2V3Entry StairField2V3RecScratch StairField2V3ExitRec
open StairField2V3LastRecX StairField2V3EntryPlanR StairField2V3ExitPlanR
open StairField13V3 StairField13V3Clean StairOuterPlacement StairPhysicalLayout
open StairLoanExitReachX StairLoanField7Transport StairPacket

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

attribute [local irreducible] run measurementCount wires renameProgram cut Rolling1588TickGap.forward

/-- The exact odd state and its stock witness after a division piece. -/
def ForwardStockCut (tStd : State) (j : Nat) (a b : State) : Prop :=
  (∃ u, b = run (cut eps j) u tStd) ∧ OddRel P1Life.oddWord P1Life.oddWord a b

theorem forwardStockWalk {tStd : State} (j : Nat) (hj : j < 25) (P : Program) (hP : (eps[j]'(eL j hj)).L = P)
      (hnot : ∀ q ∈ wires P, q ∉ ryWires) :
      ∀ a b m', ForwardStockCut tStd j a b → ForwardStockCut tStd (j + 1) (run P m' a) (run P m' b) := by
    rintro a b m' ⟨⟨u, rfl⟩, hrel⟩
    refine ⟨⟨WindowFieldJourney.joinTapes (cut eps j) u m', ?_⟩, oddRel_disjoint P hnot hrel m'⟩
    rw [cut_succ eps j (eL j hj), hP, WindowFieldJourney.joined]

theorem forwardStockGroup {tStd : State} (F : EntryFrame tStd) (j B def_ start len : Nat) (hj : j < 25)
      (hL : (eps[j]'(eL j hj)).L = grpL StairConcrete.bestLoans def_ start len)
      (hB : B ∈ budgets) (hstartB : start + len ≤ startFor B / 5)
      (hd : def_ ≤ 43) (hdef0 : def_ ≠ 0) (h1 : 1 ≤ start) (hb : start + len ≤ 102)
      (hmem : (j, def_, start, len) ∈ [(3, 0, 1, 84), (5, 13, 85, 5), (7, 22, 90, 3), (9, 30, 93, 3),
          (11, 36, 96, 2), (13, 41, 98, 2), (17, 43, 100, 2)])
      (hsched : def_ = 43 ∨ (def_, start, len) ∈ [(0, 1, 84), (13, 85, 5), (22, 90, 3), (30, 93, 3),
          (36, 96, 2), (41, 98, 2)])
      (hpin : ∀ u, ∃ rec, FrameAt F.x start rec ∧ AgreeOutside (Δv B) (run (cut eps j) u tStd) rec) :
      ∀ a b m', ForwardStockCut tStd j a b →
        ForwardStockCut tStd (j + 1)
          (run (renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true (def_ + 1) start len)) m' a)
          (run (grpL StairConcrete.bestLoans def_ start len) m' b) := by
    rintro a b m' ⟨⟨u, rfl⟩, hrel⟩
    obtain ⟨rec, hframe, hagree⟩ := hpin u
    have hclIn : ∀ q ∈ (StairSchedule.exclusiveRoles.drop def_ ++ hostPlan.group true def_ start len).map lowMap,
        (run (cut eps j) u tStd).basis q = false :=
      entryClean_v3_inst.groupsBefore (j, def_, start, len) hmem tStd ⟨F⟩ u
    have hclOut : ∀ q ∈ (StairSchedule.exclusiveRoles.drop def_).map lowMap,
        (run (liftF (renameProgram (OB5.sig 511) (StairGroups.groups true def_ start len))) m' (run (cut eps j) u tStd)).basis q = false :=
      cleanCut_after (entryClean_v3_inst.groupsRolesAfter (j, def_, start, len) hmem)
        (by rw [cut_succ eps j (eL j hj), hL, grpL_eq]) tStd ⟨F⟩ u m'
    have hBne : B ≠ 0 := by rcases (by simpa [budgets] using hB : B = 87 ∨ B = 62 ∨ B = 47 ∨ B = 32 ∨ B = 22 ∨ B = 12) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have havoid : B ≠ 0 → ∀ q ∈ futurePayload B, q ∉ wires (renameProgram (OB5.sig 511) (Rolling1588.groups true start len)) :=
      fun _ => StairField2V3Groups.groups_avoid_payload true B hB len start (by omega)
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
          OddFullPass.P1LifeLoan.hostPlan1542.group true (def_ + 1) start len).map lowMap,
        (run (cut eps j) u tStd).basis q = false := by
      intro q hq
      apply hclIn q
      rw [List.mem_map] at hq ⊢
      obtain ⟨w, hw, rfl⟩ := hq
      refine ⟨w, ?_, rfl⟩
      rcases List.mem_append.mp hw with hr | hh
      · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (Nat.le_succ def_)).subset hr)
      · exact List.mem_append_right _ (hostPlan1542_group_sub true def_ start len hdef_mem w hh)
    have hclOut' : ∀ q ∈ (StairSchedule.exclusiveRoles.drop (def_ + 1)).map lowMap,
        (run (liftF (renameProgram (OB5.sig 511) (StairGroups.groups true def_ start len))) m' (run (cut eps j) u tStd)).basis q = false := by
      intro q hq
      apply hclOut q
      rw [List.mem_map] at hq ⊢
      obtain ⟨w, hw, rfl⟩ := hq
      exact ⟨w, (List.drop_sublist_drop_left _ (Nat.le_succ def_)).subset hw, rfl⟩
    have hstep := odd_hostedGroup_step true (def_ + 1) def_ start len B F.x (hpOdd := OddFullPass.P1LifeLoan.hostPlan1542)
      (by omega) hd h1 hb (Or.inr hB) havoid
      a (run (cut eps j) u tStd) rec m' hrel hframe (by simp only [hBne, if_false]; exact hagree)
      hclIn' hclOut' (hostPlan1542_group_notRY true def_ start len hdef_mem)
      (hostPlan1542_group_fresh_odd true def_ start len hd h1 hb hdef_mem hsched1542)
    rw [← grpL_eq] at hstep
    refine ⟨⟨WindowFieldJourney.joinTapes (cut eps j) u m', ?_⟩, hstep⟩
    rw [cut_succ eps j (eL j hj), hL, WindowFieldJourney.joined]

/-- A true record frame and its row relation at the ten forward handoff cuts. -/
theorem forwardStockFrames {tStd : State} (F : EntryFrame tStd) :
    ∀ (j B c : Nat), (j, B, c) ∈
      [(4, 87, 85), (5, 62, 85), (6, 62, 90), (7, 47, 90), (8, 47, 93),
        (9, 32, 93), (10, 32, 96), (11, 22, 96), (12, 22, 98), (13, 12, 98)] →
    ∀ u, ∃ rec, G F.x c rec ∧ RelX F.x B (run (cut eps j) u tStd) rec := by
  let V := StairLoanField7RR.entryReachTransportR_best StairOpenWiring.half760 F.x
  have pin_of {j B c : Nat} {Z R : Program} (hecut : cut eps j = Z)
      (hern : ∃ Q, CRel (EPreX F.x) (RowRelEn F.x B R) Z Q)
      (hg : ∀ t, ReachEn F.x R t → G F.x c t) :
      ∀ u, ∃ rec, G F.x c rec ∧
        RelX F.x B (run (cut eps j) u tStd) rec := by
    intro u
    obtain ⟨Q, hcr⟩ := hern
    obtain ⟨_, hrr⟩ := hcr tStd tStd ⟨⟨F, rfl⟩, rfl⟩ u
    rw [hecut]
    exact ⟨_, hg _ hrr.2, hrr.1⟩
  intro j B c hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with h | h | h | h | h | h | h | h | h | h
  all_goals rcases h with ⟨rfl, rfl, rfl⟩
  · exact pin_of ecut4 (ern4 F.x (StairOpenWiring.entryPlans F.x))
      (fun t ht => by
        obtain ⟨s0, m0, ⟨F0, fx⟩, rfl⟩ := V.r1 t ht
        rw [← fx]
        exact g_R1 s0 F0 m0)
  · exact pin_of ecut5 (ern5 F.x (StairOpenWiring.entryPlans F.x) V)
      (fun t ht => by
        obtain ⟨s0, m0, ⟨F0, fx⟩, rfl⟩ := V.r1 t ht
        rw [← fx]
        exact g_R1 s0 F0 m0)
  · exact pin_of ecut6 (ern6 F.x (StairOpenWiring.entryPlans F.x) V)
      (fun t ht => by
        obtain ⟨s0, m0, ⟨F0, fx⟩, rfl⟩ := V.r2 t ht
        rw [← fx]
        exact g_R2 s0 F0 m0)
  · exact pin_of ecut7 (ern7 F.x (StairOpenWiring.entryPlans F.x) V)
      (fun t ht => by
        obtain ⟨s0, m0, ⟨F0, fx⟩, rfl⟩ := V.r2 t ht
        rw [← fx]
        exact g_R2 s0 F0 m0)
  · exact pin_of ecut8 (ern8 F.x (StairOpenWiring.entryPlans F.x) V)
      (fun t ht => by
        obtain ⟨s0, m0, ⟨F0, fx⟩, rfl⟩ := V.r3 t ht
        rw [← fx]
        exact g_R3 s0 F0 m0)
  · exact pin_of ecut9 (ern9 F.x (StairOpenWiring.entryPlans F.x) V)
      (fun t ht => by
        obtain ⟨s0, m0, ⟨F0, fx⟩, rfl⟩ := V.r3 t ht
        rw [← fx]
        exact g_R3 s0 F0 m0)
  · exact pin_of ecut10 (ern10 F.x (StairOpenWiring.entryPlans F.x) V)
      (fun t ht => by
        obtain ⟨s0, m0, ⟨F0, fx⟩, rfl⟩ := V.r4 t ht
        rw [← fx]
        exact g_R4 s0 F0 m0)
  · exact pin_of ecut11 (ern11 F.x (StairOpenWiring.entryPlans F.x) V)
      (fun t ht => by
        obtain ⟨s0, m0, ⟨F0, fx⟩, rfl⟩ := V.r4 t ht
        rw [← fx]
        exact g_R4 s0 F0 m0)
  · exact pin_of ecut12 (ern12 F.x (StairOpenWiring.entryPlans F.x) V)
      (fun t ht => by
        obtain ⟨s0, m0, ⟨F0, fx⟩, rfl⟩ := V.r5 t ht
        rw [← fx]
        exact g_R5 s0 F0 m0)
  · exact pin_of ecut13 (ern13 F.x (StairOpenWiring.entryPlans F.x) V)
      (fun t ht => by
        obtain ⟨s0, m0, ⟨F0, fx⟩, rfl⟩ := V.r5 t ht
        rw [← fx]
        exact g_R5 s0 F0 m0)

end ECDSAAdd.Entrant.OddStockLockstep


namespace ECDSAAdd.Entrant.Forward1541Support

open ECDSAAdd ECDSAAdd.Arithmetic
open StairPhysicalLayout StairField2V3Seg StairField2V3Delta StairField2V3Couple
open StairField2V3LastRecX StairField2V3RecScratch StairOuterPlacement

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def dataSites : List Wire :=
  StairPacket.WindowFieldCosts.p0Sites.map StairPlaceFast.outerPlaceB
structure Row where
  before : Nat
  after : Nat
  start : Nat
  stop : Nat
  deficit : Nat
  first : Nat
  extra : Nat

def rows : List Row :=
  [⟨87, 62, 425, 450, 14, 85, 4⟩, ⟨62, 47, 450, 465, 23, 90, 2⟩,
   ⟨47, 32, 465, 480, 31, 93, 2⟩, ⟨32, 22, 480, 490, 37, 96, 1⟩,
   ⟨22, 12, 490, 500, 42, 98, 1⟩]

open MappedCompressed StairConcreteAssembly

def noData (q : Wire) : Bool := !dataSites.contains (StairPlaceFast.outerPlaceB q)

def transitionSites (q : Wire) : Bool :=
  noData q && (StairPlaceFast.outerPlaceB q != 4889)

def groupSites (q : Wire) : Bool :=
  noData q && (StairPlaceFast.outerPlaceB q != 4625)

abbrev FitsSites (test : Wire → Bool) (p : Program) : Prop :=
  ∀ q ∈ wires p, test q = true

theorem appendFits {test : Wire → Bool} {p q : Program}
    (hp : FitsSites test p) (hq : FitsSites test q) : FitsSites test (p ++ q) := by
  intro w used
  rw [wires_append, Finset.mem_union] at used
  exact used.elim (hp w) (hq w)

theorem stockTransitionPool :
    budgets.all (fun b => (StairPhysicalPrimitives.rowSitesL b).all transitionSites) = true := by
  decide +kernel

theorem inTransitionPool {b : Nat} {p : Program} (hb : b ∈ budgets)
    (h : ∀ q ∈ wires p, q ∈ StairPhysicalPrimitives.rowSitesL b) : FitsSites transitionSites p :=
  fun q used => List.all_eq_true.mp (List.all_eq_true.mp stockTransitionPool b hb) q (h q used)

theorem stockPacketPool :
    (List.range' 85 15).all (fun j => (StairArchiveInactive.cover j).all (fun q =>
      groupSites (OB5.sig 511 (shifted (Placement5.pi j) q)))) = true := by
  decide +kernel

theorem stockRolePool : StairSchedule.exclusiveRoles.all groupSites = true := by
  decide +kernel

theorem stockHostPool : budgets.all (fun b => (hosts b).all groupSites) = true := by
  decide +kernel

theorem recordPacketFits (d : Bool) (j : Nat) (lo : 85 ≤ j) (hi : j < 100) :
    FitsSites groupSites (renameProgram (OB5.sig 511) (Rolling1588.packet d j)) := by
  intro q used
  rw [renameProgram_support] at used
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp used
  rw [Rolling1588.packet, renameProgram_support] at hp
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
  exact List.all_eq_true.mp (List.all_eq_true.mp stockPacketPool j
    (List.mem_range'_1.mpr ⟨lo, by omega⟩)) r
    (StairArchiveInactive.cover_read j (Rolling1588.basePacket_readSites_support d j (by omega) hr))

theorem recordGroupsFit (d : Bool) (j n : Nat) (lo : 85 ≤ j) (hi : j + n ≤ 100) :
    FitsSites groupSites (renameProgram (OB5.sig 511) (Rolling1588.groups d j n)) := by
  induction n generalizing j with
  | zero => simp [FitsSites, Rolling1588.groups, PacketSequence.program, renameProgram, wires]
  | succ n ih =>
    have front := recordPacketFits d j lo (by omega)
    have rest := ih (j + 1) (by omega) (by omega)
    cases d
    · simpa only [Rolling1588.groups, PacketSequence.program, Bool.false_eq_true, if_false,
        Six505.rename_append] using appendFits rest front
    · simpa only [Rolling1588.groups, PacketSequence.program, if_true, Six505.rename_append] using
        appendFits front rest

def nominalGroup (d : Bool) (j : Row) : Program :=
  OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 d j.deficit j.first (j.extra + 1)

theorem nominalGroupFits (d : Bool) (j : Row) (hd : j.deficit ≤ 44)
    (lo : 85 ≤ j.first) (hi : j.first + (j.extra + 1) ≤ 100) :
    FitsSites groupSites (nominalGroup d j) := by
  intro q used
  have stock := OddFullPass.P1LifeLoan.hostedGroup_wires_sub
    OddFullPass.P1LifeLoan.hostPlan1542 d j.deficit j.first (j.extra + 1) hd used
  change q ∈ wires (StairLoan.rebindMany (StairSchedule.exclusiveRoles.drop j.deficit)
    (OddFullPass.P1LifeLoan.hostPlan1542.group d j.deficit j.first (j.extra + 1))
    (renameProgram (OB5.sig 511) (StairGroups.groups d j.deficit j.first (j.extra + 1)))) at stock
  rcases StairWireCheck.rebindMany_support _ _ _ _ stock with host | role | old
  · change q ∈ (if j.deficit = 44 then [] else
        hosts (OddFullPass.P1LifeLoan.budgetOfDeficit1542 j.deficit)) at host
    split_ifs at host
    · simp at host
    · exact List.all_eq_true.mp (List.all_eq_true.mp stockHostPool _
        (OddFullPass.P1LifeLoan.budgetOfDeficit1542_mem _)) q host
  · exact List.all_eq_true.mp stockRolePool q (List.mem_of_mem_drop role)
  · have sub := StairLoanGroupSupport.rename_sub (OB5.sig 511) _ _
      (StairLoanGroupSupport.groups_sub d j.deficit (by omega) j.first (j.extra + 1))
    exact recordGroupsFit d j.first (j.extra + 1) lo hi q (sub old)

def nominalDiv (j : Row) : Program :=
  StairSchedule.forwardSegment checkpointPrimitives j.before j.after j.start j.stop

theorem nominalDivFits (j : Row) (hb : j.before ∈ budgets) (hn : j.after ∈ budgets)
    (hs : j.start = startFor j.before) (hf : j.stop = endFor j.before)
    (ho : FitsSites transitionSites (checkpointPrimitives.orient j.stop))
    (hc : FitsSites transitionSites
      (renameProgram (OB5.sig j.stop) (Rolling1588.Integer.packFirst base true j.stop))) :
    FitsSites transitionSites (nominalDiv j) := by
  have hu := inTransitionPool hb (StairPhysicalPrimitives.unpack_rows j.before hb)
  have hp := inTransitionPool hn (StairPhysicalPrimitives.pack_rows j.after hn)
  have ht : FitsSites transitionSites (checkpointPrimitives.tickForward j.start) := by
    rw [hs]
    exact inTransitionPool hb (StairPhysicalPrimitives.tickForward_rows j.before hb)
  have hm : FitsSites transitionSites (checkpointPrimitives.middleForward
      (j.start + 1) (j.stop - j.start - 1)) := by
    rw [hs, hf]
    exact inTransitionPool hb (StairPhysicalPrimitives.middleForward_rows j.before hb)
  simpa only [FitsSites, nominalDiv, StairSchedule.forwardSegment, List.append_assoc] using
    appendFits (appendFits (appendFits (appendFits (appendFits hu ht) hm) ho) hc) hp

theorem divNominals (j : Row) (hj : j ∈ rows) : FitsSites transitionSites (nominalDiv j) := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · exact nominalDivFits ⟨87, 62, 425, 450, 14, 85, 4⟩
      (by decide) (by decide) rfl rfl
      (StairWireCheck.allSites_sound _ _ (by decide +kernel))
      (StairWireCheck.allSites_sound _ _ (by decide +kernel))
  · exact nominalDivFits ⟨62, 47, 450, 465, 23, 90, 2⟩
      (by decide) (by decide) rfl rfl
      (StairWireCheck.allSites_sound _ _ (by decide +kernel))
      (StairWireCheck.allSites_sound _ _ (by decide +kernel))
  · exact nominalDivFits ⟨47, 32, 465, 480, 31, 93, 2⟩
      (by decide) (by decide) rfl rfl
      (StairWireCheck.allSites_sound _ _ (by decide +kernel))
      (StairWireCheck.allSites_sound _ _ (by decide +kernel))
  · exact nominalDivFits ⟨32, 22, 480, 490, 37, 96, 1⟩
      (by decide) (by decide) rfl rfl
      (StairWireCheck.allSites_sound _ _ (by decide +kernel))
      (StairWireCheck.allSites_sound _ _ (by decide +kernel))
  · exact nominalDivFits ⟨22, 12, 490, 500, 42, 98, 1⟩
      (by decide) (by decide) rfl rfl
      (StairWireCheck.allSites_sound _ _ (by decide +kernel))
      (StairWireCheck.allSites_sound _ _ (by decide +kernel))

theorem groupNominals (d : Bool) (j : Row) (hj : j ∈ rows) :
    FitsSites groupSites (nominalGroup d j) := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    exact nominalGroupFits d _ (by decide) (by decide) (by decide)

theorem placedProtection (p : Program) (h : Wire)
    (fit : ∀ q ∈ wires p, (noData q && (StairPlaceFast.outerPlaceB q != h)) = true) :
    ∀ q ∈ wires (renameProgram StairOuterPlacement.outerPlace p), q ≠ h ∧ q ∉ dataSites := by
  intro q hq
  rw [renameProgram_support] at hq
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
  have both := fit r hr
  rw [Bool.and_eq_true] at both
  rw [StairPlaceFast.outerPlace_eqB]
  exact ⟨by simpa using both.2, by simpa [noData] using both.1⟩

def Protected (holder : Wire) (p : Program) : Prop :=
  ∀ q ∈ wires (renameProgram StairOuterPlacement.outerPlace p), q ≠ holder ∧ q ∉ dataSites

/-- The original row walk leaves 4889 free. The original hosted group omits the sign. -/
theorem nominalSites (j : Row) (hj : j ∈ rows) :
    Protected 4889 (nominalDiv j) ∧ Protected 4625 (nominalGroup true j) :=
  ⟨placedProtection _ _ (divNominals j hj), placedProtection _ _ (groupNominals true j hj)⟩

end ECDSAAdd.Entrant.Forward1541Support

namespace ECDSAAdd.Entrant.Forward1541Support
open ECDSAAdd Arithmetic MappedCompressed StairConcreteAssembly StairPhysicalLayout

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def nominalMul (j : Row) : Program :=
  StairSchedule.reverseSegment checkpointPrimitives j.before j.after j.start j.stop

theorem nominalMulFits (j : Row) (hb : j.before ∈ budgets) (hn : j.after ∈ budgets)
    (hs : j.start = startFor j.before) (hf : j.stop = StairPhysicalPrimitivesFix505.reverseEnd j.before)
    (ho : FitsSites transitionSites (checkpointPrimitives.orientR j.stop))
    (hc : FitsSites transitionSites (renameProgram (OB5.sig j.stop) (Rolling1588.unpackAtTick true j.stop))) :
    FitsSites transitionSites (nominalMul j) := by
  have hu := inTransitionPool hn (StairPhysicalPrimitives.unpack_rows j.after hn)
  have hp := inTransitionPool hb (StairPhysicalPrimitives.pack_rows j.before hb)
  have ht : FitsSites transitionSites (checkpointPrimitives.tickReverse j.start) := by
    rw [hs]
    exact inTransitionPool hb (StairPhysicalPrimitives.tickReverse_rows j.before hb)
  have hm : FitsSites transitionSites (checkpointPrimitives.middleReverse
      (j.start + 1) (j.stop - j.start - 1)) := by
    rw [hs, hf]
    exact inTransitionPool hb (StairPhysicalPrimitivesFix505.middleReverseFix_rows j.before hb)
  simpa only [FitsSites, nominalMul, StairSchedule.reverseSegment, List.append_assoc] using
    appendFits (appendFits (appendFits (appendFits (appendFits hu hc) ho) hm) ht) hp

theorem mulNominals (j : Row) (hj : j ∈ rows) : FitsSites transitionSites (nominalMul j) := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · exact nominalMulFits ⟨87, 62, 425, 450, 14, 85, 4⟩ (by decide) (by decide) rfl rfl
      (StairWireCheck.allSites_sound _ _ (by decide +kernel))
      (StairWireCheck.allSites_sound _ _ (by decide +kernel))
  · exact nominalMulFits ⟨62, 47, 450, 465, 23, 90, 2⟩ (by decide) (by decide) rfl rfl
      (StairWireCheck.allSites_sound _ _ (by decide +kernel))
      (StairWireCheck.allSites_sound _ _ (by decide +kernel))
  · exact nominalMulFits ⟨47, 32, 465, 480, 31, 93, 2⟩ (by decide) (by decide) rfl rfl
      (StairWireCheck.allSites_sound _ _ (by decide +kernel))
      (StairWireCheck.allSites_sound _ _ (by decide +kernel))
  · exact nominalMulFits ⟨32, 22, 480, 490, 37, 96, 1⟩ (by decide) (by decide) rfl rfl
      (StairWireCheck.allSites_sound _ _ (by decide +kernel))
      (StairWireCheck.allSites_sound _ _ (by decide +kernel))
  · exact nominalMulFits ⟨22, 12, 490, 500, 42, 98, 1⟩ (by decide) (by decide) rfl rfl
      (StairWireCheck.allSites_sound _ _ (by decide +kernel))
      (StairWireCheck.allSites_sound _ _ (by decide +kernel))

/-- The exact original reverse row and group omit their selector holders. -/
theorem reverseNominalSites (j : Row) (hj : j ∈ rows) :
    Protected 4889 (nominalMul j) ∧ Protected 4625 (nominalGroup false j) :=
  ⟨placedProtection _ _ (mulNominals j hj), placedProtection _ _ (groupNominals false j hj)⟩

end ECDSAAdd.Entrant.Forward1541Support



namespace ECDSAAdd.Entrant.PackCutRow
open ECDSAAdd ECDSAAdd.RecordedQuantum
open StairPacket.WindowFieldJourney (joinTapes joined)

attribute [local irreducible] run measurementCount

/-- Project a nominal row tape onto the cut row while preserving the entire state. -/
theorem row_restore (A E M D B : Program) (W : Finset Wire)
    (hE : wires E ⊆ W) (hD : wires D ⊆ W) (hM : ∀ q ∈ W, q ∉ wires M)
    (s : State) (m : List Bool)
    (trip : ∀ tA me md, run D md (run E me (run A tA s)) = run A tA s) :
    ∃ m', run (A ++ E ++ M ++ D ++ B) m s = run (A ++ M ++ B) m' s := by
  let tA := m.take (measurementCount A)
  let nA := m.drop (measurementCount A)
  let tE := nA.take (measurementCount E)
  let nE := nA.drop (measurementCount E)
  let tM := nE.take (measurementCount M)
  let nM := nE.drop (measurementCount M)
  let tD := nM.take (measurementCount D)
  let tB := nM.drop (measurementCount D)
  refine ⟨joinTapes A tA (joinTapes M tM tB), ?_⟩
  calc
    run (A ++ E ++ M ++ D ++ B) m s =
        run B tB (run D tD (run M tM (run E tE (run A tA s)))) := by
      simp only [List.append_assoc, run_append, tA, nA, tE, nE, tM, nM, tD, tB]
    _ = run B tB (run M tM (run A tA s)) :=
      congrArg (run B tB) (cancel_around E M D W hE hD hM _ tE tM tD (trip tA tE tD))
    _ = run (A ++ M ++ B) (joinTapes A tA (joinTapes M tM tB)) s := by
      rw [List.append_assoc, joined, joined]

end ECDSAAdd.Entrant.PackCutRow

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.PackCutOdd
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic.MappedCompressed
open PackCutRow PackCutShape PackCutTrip PackCutEntry

theorem entry_row_restore_odd (B N s f d first c : Nat)
    (h1 : s + 1 ≤ 5 * first + 5) (h2 : 5 * first + 5 + 1 ≤ f)
    (h5 : 5 * first + 5 ≠ 5) (hdue : History5.packDue (5 * first + 5) = true) (hf0 : first ≠ 0)
    (hF : Function.Injective (History5.historyMap
      (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (s + 1))) (5 * first)))
    (hdp : StairLoan.rebindMany (StairSchedule.exclusiveRoles.drop d)
        (OddFullPass.P1LifeLoan.hostPlan1542.group true d first (c + 1))
        (renameProgram (OB5.sig 511) (renameProgram (shifted (Placement5.pi first))
          (Rolling1588.onPacket first Rolling1588.dp))) =
      renameProgram (MeasuredCodec5.label (History5.historyMap
        (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (s + 1))) (5 * first)))
        Rolling1588.dp)
    (hdisj : ∀ q ∈ (Finset.range 10).image (MeasuredCodec5.label (History5.historyMap
        (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (s + 1))) (5 * first))),
      q ∉ wires (StairReplay.movedForward
          (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (s + 1)))
          (5 * first + 5 + 1) (f - (5 * first + 5) - 1) ++
        StairConcreteAssembly.checkpointPrimitives.orient f ++
        renameProgram (OB5.sig f) (Rolling1588.Integer.packFirst base true f) ++
        StairConcreteAssembly.checkpointPrimitives.pack N))
    (x0 : State)
    (hlegal : ∀ t1, MeasuredCodec5.legalAt (History5.historyMap
        (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (s + 1))) (5 * first))
      (run (StairConcreteAssembly.checkpointPrimitives.unpack B ++
          StairConcreteAssembly.checkpointPrimitives.tickForward s ++
          StairReplay.movedForward
            (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (s + 1)))
            (s + 1) (5 * first + 5 - (s + 1)) ++
          TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (s + 1)))
            (5 * first + 5)) t1 x0).basis)
    (m : List Bool) :
    ∃ m', run (StairSchedule.forwardSegment StairConcreteAssembly.checkpointPrimitives B N s f ++
        OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true d first (c + 1)) m x0 =
      run (cutRowOdd B N s f d first c) m' x0 := by
  set w := StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (s + 1)) with hw
  set F := History5.historyMap w (5 * first) with hFdef
  set p := StairConcreteAssembly.checkpointPrimitives with hpdef
  let A0 := p.unpack B ++ p.tickForward s ++ StairReplay.movedForward w (s + 1) (5 * first + 5 - (s + 1)) ++
    TickRanges.tick w (5 * first + 5)
  let E138' := renameProgram (MeasuredCodec5.label F) E138
  let ep' := renameProgram (MeasuredCodec5.label F) Rolling1588.ep
  let dp' := renameProgram (MeasuredCodec5.label F) Rolling1588.dp
  let Mrow := StairReplay.movedForward w (5 * first + 5 + 1) (f - (5 * first + 5) - 1) ++ p.orient f ++
    renameProgram (OB5.sig f) (Rolling1588.Integer.packFirst base true f) ++ p.pack N
  let Brow := StairLoan.rebindMany (StairSchedule.exclusiveRoles.drop d)
      (OddFullPass.P1LifeLoan.hostPlan1542.group true d first (c + 1))
      (renameProgram (OB5.sig 511) (renameProgram (shifted (Placement5.pi first)) (oddBasePacketTail d first)) ++
       renameProgram (OB5.sig 511) (OddFullPass.P1LifeLoan.groups true d (first + 1) c))
  let W := (Finset.range 10).image (MeasuredCodec5.label F)
  have hshape : StairSchedule.forwardSegment p B N s f ++
      OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true d first (c + 1) =
      (A0 ++ E138') ++ ep' ++ Mrow ++ dp' ++ Brow := by
    rw [forwardSegment_row B N s f first h1 h2 h5 hdue hf0, oddHostedGroup_true_head, hdp]
    simp only [A0, E138', ep', Mrow, dp', Brow, hpdef, hw, hFdef, List.append_assoc]
  have hcut : cutRowOdd B N s f d first c = (A0 ++ E138') ++ Mrow ++ Brow := by
    simp only [cutRowOdd, A0, E138', Mrow, Brow, hpdef, hw, hFdef, List.append_assoc]
  have hE : wires ep' ⊆ W := by
    intro q hq
    rw [renameProgram_support] at hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_image.mpr ⟨i, supp.2.1 hi, rfl⟩
  have hD : wires dp' ⊆ W := by
    intro q hq
    rw [renameProgram_support] at hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_image.mpr ⟨i, supp.2.2 hi, rfl⟩
  have trip : ∀ tA me md, run dp' md (run ep' me (run (A0 ++ E138') tA x0)) = run (A0 ++ E138') tA x0 := by
    intro tA me md
    rw [run_append]
    exact placed_trip F hF _ (hlegal _) _ me md
  rw [hshape, hcut]
  exact row_restore (A0 ++ E138') ep' Mrow dp' Brow W hE hD hdisj x0 m trip

end ECDSAAdd.Entrant.PackCutOdd

namespace ECDSAAdd.Entrant.PackCutEntryChain
open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open StairField2V3Replay StairField2V3Couple StairField2V3Entry
open StairField2V3ExitPlanR StairField2V3EntryPlanR
open StairLoanField7Transport StairLoanField7Values
open StairField2V3Delta StairField13V3 StairLoanField7RR

/-- Odd row 1: from the stock row relation at the row start, the cut odd row runs like the odd row on any state
whose ten due packet letters agree with the stock state's after the row's prefix. -/
theorem rowRestoreOdd1 (x : Nat) (plan : EntryPlanR P x) (V : EntryReachTransportR Lb x) (gsub : EntryGroupSub Lb)
    (slots : EntrySlotsClean P hp StairConcreteAssembly.EntryPre) (s : State) (hs : EntryPreX x s) (mP : List Bool)
    (a : State)
    (hagree : ∀ t1 (j : Fin 10),
      (run (StairConcreteAssembly.checkpointPrimitives.unpack 87 ++
          StairConcreteAssembly.checkpointPrimitives.tickForward 425 ++
          StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1))) (425 + 1) (5 * 85 + 5 - (425 + 1)) ++
          TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1))) (5 * 85 + 5)) t1 (StairField2V3Seg.pullIn a)).basis ((History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1))) (5 * 85)) j) =
      (run (StairConcreteAssembly.checkpointPrimitives.unpack 87 ++
          StairConcreteAssembly.checkpointPrimitives.tickForward 425 ++
          StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1))) (425 + 1) (5 * 85 + 5 - (425 + 1)) ++
          TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1))) (5 * 85 + 5)) t1 (StairField2V3Seg.pullIn (run (((entryPieces P hp).take 4).map Piece.H).flatten mP s))).basis
        ((History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1))) (5 * 85)) j))
    (m : List Bool) :
    ∃ m', run (StairSchedule.forwardSegment StairConcreteAssembly.checkpointPrimitives 87 62 425 450 ++
        OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 85 (4 + 1)) m (StairField2V3Seg.pullIn a) =
      run (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4) m' (StairField2V3Seg.pullIn a) := by
  obtain ⟨t, hrel⟩ := rowStart1 x plan V gsub slots s hs mP
  exact PackCutOdd.entry_row_restore_odd 87 62 425 450 14 85 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    PackCutRows.hF1 PackCutOdd.hdp1_1542 PackCutRows.hdisj1 (StairField2V3Seg.pullIn a)
    (fun t1 => (PackCutLegal.legalAt_congr _ _ _ (hagree t1)).mpr
      (PackCutBridge.legal_prefix x 87 62 (by decide) (R1L Lb)
        (fun t' h' => StairField2V3RecScratch.rec0 t' (reach_of_x x R1 t' (V.r1 t' h'))) _ t hrel 4
        (by decide) (by decide) (by decide) PackCutRows.hvirt1 PackCutRows.hntgt1 PackCutRows.hlow1 PackCutRows.hpk1 t1)) m

/-- Odd row 2: from the stock row relation at the row start, the cut odd row runs like the odd row on any state
whose ten due packet letters agree with the stock state's after the row's prefix. -/
theorem rowRestoreOdd2 (x : Nat) (plan : EntryPlanR P x) (V : EntryReachTransportR Lb x) (gsub : EntryGroupSub Lb)
    (slots : EntrySlotsClean P hp StairConcreteAssembly.EntryPre) (s : State) (hs : EntryPreX x s) (mP : List Bool)
    (a : State)
    (hagree : ∀ t1 (j : Fin 10),
      (run (StairConcreteAssembly.checkpointPrimitives.unpack 62 ++
          StairConcreteAssembly.checkpointPrimitives.tickForward 450 ++
          StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (450 + 1))) (450 + 1) (5 * 90 + 5 - (450 + 1)) ++
          TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (450 + 1))) (5 * 90 + 5)) t1 (StairField2V3Seg.pullIn a)).basis ((History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (450 + 1))) (5 * 90)) j) =
      (run (StairConcreteAssembly.checkpointPrimitives.unpack 62 ++
          StairConcreteAssembly.checkpointPrimitives.tickForward 450 ++
          StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (450 + 1))) (450 + 1) (5 * 90 + 5 - (450 + 1)) ++
          TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (450 + 1))) (5 * 90 + 5)) t1 (StairField2V3Seg.pullIn (run (((entryPieces P hp).take 6).map Piece.H).flatten mP s))).basis
        ((History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (450 + 1))) (5 * 90)) j))
    (m : List Bool) :
    ∃ m', run (StairSchedule.forwardSegment StairConcreteAssembly.checkpointPrimitives 62 47 450 465 ++
        OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 23 90 (2 + 1)) m (StairField2V3Seg.pullIn a) =
      run (PackCutOdd.cutRowOdd 62 47 450 465 23 90 2) m' (StairField2V3Seg.pullIn a) := by
  obtain ⟨t, hrel⟩ := rowStart2 x plan V gsub slots s hs mP
  exact PackCutOdd.entry_row_restore_odd 62 47 450 465 23 90 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    PackCutRows.hF2 PackCutOdd.hdp2_1542 PackCutRows.hdisj2 (StairField2V3Seg.pullIn a)
    (fun t1 => (PackCutLegal.legalAt_congr _ _ _ (hagree t1)).mpr
      (PackCutBridge.legal_prefix x 62 47 (by decide) (R2L Lb)
        (fun t' h' => StairField2V3RecScratch.rec1 t' (reach_of_x x R2 t' (V.r2 t' h'))) _ t hrel 4
        (by decide) (by decide) (by decide) PackCutRows.hvirt2 PackCutRows.hntgt2 PackCutRows.hlow2 PackCutRows.hpk2 t1)) m

/-- Odd row 3: from the stock row relation at the row start, the cut odd row runs like the odd row on any state
whose ten due packet letters agree with the stock state's after the row's prefix. -/
theorem rowRestoreOdd3 (x : Nat) (plan : EntryPlanR P x) (V : EntryReachTransportR Lb x) (gsub : EntryGroupSub Lb)
    (slots : EntrySlotsClean P hp StairConcreteAssembly.EntryPre) (s : State) (hs : EntryPreX x s) (mP : List Bool)
    (a : State)
    (hagree : ∀ t1 (j : Fin 10),
      (run (StairConcreteAssembly.checkpointPrimitives.unpack 47 ++
          StairConcreteAssembly.checkpointPrimitives.tickForward 465 ++
          StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (465 + 1))) (465 + 1) (5 * 93 + 5 - (465 + 1)) ++
          TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (465 + 1))) (5 * 93 + 5)) t1 (StairField2V3Seg.pullIn a)).basis ((History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (465 + 1))) (5 * 93)) j) =
      (run (StairConcreteAssembly.checkpointPrimitives.unpack 47 ++
          StairConcreteAssembly.checkpointPrimitives.tickForward 465 ++
          StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (465 + 1))) (465 + 1) (5 * 93 + 5 - (465 + 1)) ++
          TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (465 + 1))) (5 * 93 + 5)) t1 (StairField2V3Seg.pullIn (run (((entryPieces P hp).take 8).map Piece.H).flatten mP s))).basis
        ((History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (465 + 1))) (5 * 93)) j))
    (m : List Bool) :
    ∃ m', run (StairSchedule.forwardSegment StairConcreteAssembly.checkpointPrimitives 47 32 465 480 ++
        OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 31 93 (2 + 1)) m (StairField2V3Seg.pullIn a) =
      run (PackCutOdd.cutRowOdd 47 32 465 480 31 93 2) m' (StairField2V3Seg.pullIn a) := by
  obtain ⟨t, hrel⟩ := rowStart3 x plan V gsub slots s hs mP
  exact PackCutOdd.entry_row_restore_odd 47 32 465 480 31 93 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    PackCutRows.hF3 PackCutOdd.hdp3_1542 PackCutRows.hdisj3 (StairField2V3Seg.pullIn a)
    (fun t1 => (PackCutLegal.legalAt_congr _ _ _ (hagree t1)).mpr
      (PackCutBridge.legal_prefix x 47 32 (by decide) (R3L Lb)
        (fun t' h' => StairField2V3RecScratch.rec2 t' (reach_of_x x R3 t' (V.r3 t' h'))) _ t hrel 4
        (by decide) (by decide) (by decide) PackCutRows.hvirt3 PackCutRows.hntgt3 PackCutRows.hlow3 PackCutRows.hpk3 t1)) m

/-- Odd row 4: from the stock row relation at the row start, the cut odd row runs like the odd row on any state
whose ten due packet letters agree with the stock state's after the row's prefix. -/
theorem rowRestoreOdd4 (x : Nat) (plan : EntryPlanR P x) (V : EntryReachTransportR Lb x) (gsub : EntryGroupSub Lb)
    (slots : EntrySlotsClean P hp StairConcreteAssembly.EntryPre) (s : State) (hs : EntryPreX x s) (mP : List Bool)
    (a : State)
    (hagree : ∀ t1 (j : Fin 10),
      (run (StairConcreteAssembly.checkpointPrimitives.unpack 32 ++
          StairConcreteAssembly.checkpointPrimitives.tickForward 480 ++
          StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (480 + 1))) (480 + 1) (5 * 96 + 5 - (480 + 1)) ++
          TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (480 + 1))) (5 * 96 + 5)) t1 (StairField2V3Seg.pullIn a)).basis ((History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (480 + 1))) (5 * 96)) j) =
      (run (StairConcreteAssembly.checkpointPrimitives.unpack 32 ++
          StairConcreteAssembly.checkpointPrimitives.tickForward 480 ++
          StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (480 + 1))) (480 + 1) (5 * 96 + 5 - (480 + 1)) ++
          TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (480 + 1))) (5 * 96 + 5)) t1 (StairField2V3Seg.pullIn (run (((entryPieces P hp).take 10).map Piece.H).flatten mP s))).basis
        ((History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (480 + 1))) (5 * 96)) j))
    (m : List Bool) :
    ∃ m', run (StairSchedule.forwardSegment StairConcreteAssembly.checkpointPrimitives 32 22 480 490 ++
        OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 37 96 (1 + 1)) m (StairField2V3Seg.pullIn a) =
      run (PackCutOdd.cutRowOdd 32 22 480 490 37 96 1) m' (StairField2V3Seg.pullIn a) := by
  obtain ⟨t, hrel⟩ := rowStart4 x plan V gsub slots s hs mP
  exact PackCutOdd.entry_row_restore_odd 32 22 480 490 37 96 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    PackCutRows.hF4 PackCutOdd.hdp4_1542 PackCutRows.hdisj4 (StairField2V3Seg.pullIn a)
    (fun t1 => (PackCutLegal.legalAt_congr _ _ _ (hagree t1)).mpr
      (PackCutBridge.legal_prefix x 32 22 (by decide) (R4L Lb)
        (fun t' h' => StairField2V3RecScratch.rec3 t' (reach_of_x x R4 t' (V.r4 t' h'))) _ t hrel 4
        (by decide) (by decide) (by decide) PackCutRows.hvirt4 PackCutRows.hntgt4 PackCutRows.hlow4 PackCutRows.hpk4 t1)) m

/-- Odd row 5: from the stock row relation at the row start, the cut odd row runs like the odd row on any state
whose ten due packet letters agree with the stock state's after the row's prefix. -/
theorem rowRestoreOdd5 (x : Nat) (plan : EntryPlanR P x) (V : EntryReachTransportR Lb x) (gsub : EntryGroupSub Lb)
    (slots : EntrySlotsClean P hp StairConcreteAssembly.EntryPre) (s : State) (hs : EntryPreX x s) (mP : List Bool)
    (a : State)
    (hagree : ∀ t1 (j : Fin 10),
      (run (StairConcreteAssembly.checkpointPrimitives.unpack 22 ++
          StairConcreteAssembly.checkpointPrimitives.tickForward 490 ++
          StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (490 + 1))) (490 + 1) (5 * 98 + 5 - (490 + 1)) ++
          TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (490 + 1))) (5 * 98 + 5)) t1 (StairField2V3Seg.pullIn a)).basis ((History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (490 + 1))) (5 * 98)) j) =
      (run (StairConcreteAssembly.checkpointPrimitives.unpack 22 ++
          StairConcreteAssembly.checkpointPrimitives.tickForward 490 ++
          StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (490 + 1))) (490 + 1) (5 * 98 + 5 - (490 + 1)) ++
          TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (490 + 1))) (5 * 98 + 5)) t1 (StairField2V3Seg.pullIn (run (((entryPieces P hp).take 12).map Piece.H).flatten mP s))).basis
        ((History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (490 + 1))) (5 * 98)) j))
    (m : List Bool) :
    ∃ m', run (StairSchedule.forwardSegment StairConcreteAssembly.checkpointPrimitives 22 12 490 500 ++
        OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 42 98 (1 + 1)) m (StairField2V3Seg.pullIn a) =
      run (PackCutOdd.cutRowOdd 22 12 490 500 42 98 1) m' (StairField2V3Seg.pullIn a) := by
  obtain ⟨t, hrel⟩ := rowStart5 x plan V gsub slots s hs mP
  exact PackCutOdd.entry_row_restore_odd 22 12 490 500 42 98 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    PackCutRows.hF5 PackCutOdd.hdp5_1542 PackCutRows.hdisj5 (StairField2V3Seg.pullIn a)
    (fun t1 => (PackCutLegal.legalAt_congr _ _ _ (hagree t1)).mpr
      (PackCutBridge.legal_prefix x 22 12 (by decide) (R5L Lb)
        (fun t' h' => StairField2V3RecScratch.rec4 t' (reach_of_x x R5 t' (V.r5 t' h'))) _ t hrel 4
        (by decide) (by decide) (by decide) PackCutRows.hvirt5 PackCutRows.hntgt5 PackCutRows.hlow5 PackCutRows.hpk5 t1)) m

end ECDSAAdd.Entrant.PackCutEntryChain

namespace ECDSAAdd.Entrant.OddStockLockstep

open ECDSAAdd Arithmetic RecordedQuantum Challenge MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3Couple StairField2V3Entry StairField2V3RecScratch StairField2V3ExitRec
open StairField2V3LastRecX StairField2V3EntryPlanR StairField2V3ExitPlanR
open StairField13V3 StairField13V3Clean StairOuterPlacement StairPhysicalLayout
open StairLoanExitReachX StairLoanField7Transport StairPacket

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

attribute [local irreducible] run measurementCount wires renameProgram cut Rolling1588TickGap.forward


theorem oddRowRestore1 {tStd : State} (F : EntryFrame tStd) (u : List Bool) (a : State)
    (hag : AgreeRY a (run (cut eps 4) u tStd)) (m : List Bool) :
    ∃ m', run (liftF (StairSchedule.forwardSegment cp 87 62 425 450 ++
        OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 85 (4 + 1))) m a =
      run (liftF (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4)) m' a := by
  have hH : run ((((entryPieces checkpointPrimitives hostPlan).take 4).map Piece.H).flatten) u tStd =
      run (cut eps 4) u tStd := by
    unfold cut
    exact Stair44HostedCut.entry 4 tStd ⟨F⟩ u
  have hseg : StairSchedule.forwardSegment cp 87 62 425 450 = (StairConcreteAssembly.checkpointPrimitives.unpack 87 ++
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
        TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1))) (5 * 85 + 5))).Sublist (liftF (StairSchedule.forwardSegment cp 87 62 425 450)) := by
      rw [hseg]
      exact PackCutSub.rename_sub _ (PackCutSub.rename_sub _ (PackCutSub.rename_sub _ (List.sublist_append_left _ _)))
    intro q hq
    exact disjoint_ryWires_liftF forward425_notRY q (PackCutSub.wires_sub hsub q hq)
  have hq : ∀ jj : Fin 10, fieldPlace ((History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (425 + 1))) (5 * 85)) jj) ∉ ryWires := by
    intro jj
    exact (notRY_iff _).mp (by revert jj; decide)
  obtain ⟨m', h⟩ := PackCutEntryChain.rowRestoreOdd1 F.x (StairOpenWiring.entryPlans F.x)
    (StairLoanField7RR.entryReachTransportR_best StairOpenWiring.half760 F.x)
    StairLoanField7Transport.entryGroupSub_best
    (StairField13V3.entrySlotsClean_of _ _ _ (StairField13V3.entrySlots_of_v3 (StairField13V3.entrySlotsV3_of_parts
      (StairField13V3Fresh.entryParts_of_clean
        (StairField13V3Clean.entryClean_of_planR StairOpenWiring.entryPlans StairOpenWiring.half760))))) tStd ⟨F, rfl⟩ u a
    (fun t1 jj => by rw [hH]; exact pullIn_agree hag _ hP t1 _ (hq jj)) m
  exact ⟨m', by rw [liftF_run, liftF_run, h]⟩

theorem oddRowRestore2 {tStd : State} (F : EntryFrame tStd) (u : List Bool) (a : State)
    (hag : AgreeRY a (run (cut eps 6) u tStd)) (m : List Bool) :
    ∃ m', run (liftF (StairSchedule.forwardSegment cp 62 47 450 465 ++
        OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 23 90 (2 + 1))) m a =
      run (liftF (PackCutOdd.cutRowOdd 62 47 450 465 23 90 2)) m' a := by
  have hH : run ((((entryPieces checkpointPrimitives hostPlan).take 6).map Piece.H).flatten) u tStd =
      run (cut eps 6) u tStd := by
    unfold cut
    exact Stair44HostedCut.entry 6 tStd ⟨F⟩ u
  have hseg : StairSchedule.forwardSegment cp 62 47 450 465 = (StairConcreteAssembly.checkpointPrimitives.unpack 62 ++
        StairConcreteAssembly.checkpointPrimitives.tickForward 450 ++
        StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (450 + 1))) (450 + 1) (5 * 90 + 5 - (450 + 1)) ++
        TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (450 + 1))) (5 * 90 + 5)) ++
      (renameProgram (MeasuredCodec5.label (History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (450 + 1))) (5 * 90))) PackCutTrip.E138 ++
        renameProgram (MeasuredCodec5.label (History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (450 + 1))) (5 * 90))) Rolling1588.ep ++
        (StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (450 + 1)))
          (5 * 90 + 5 + 1) (465 - (5 * 90 + 5) - 1) ++ checkpointPrimitives.orient 465 ++
          renameProgram (OB5.sig 465) (Rolling1588.Integer.packFirst base true 465) ++ checkpointPrimitives.pack 47)) := by
    rw [PackCutShape.forwardSegment_row 62 47 450 465 90 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [List.append_assoc]
  have hP : ∀ q ∈ wires (liftF (StairConcreteAssembly.checkpointPrimitives.unpack 62 ++
        StairConcreteAssembly.checkpointPrimitives.tickForward 450 ++
        StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (450 + 1))) (450 + 1) (5 * 90 + 5 - (450 + 1)) ++
        TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (450 + 1))) (5 * 90 + 5))), q ∉ ryWires := by
    have hsub : (liftF (StairConcreteAssembly.checkpointPrimitives.unpack 62 ++
        StairConcreteAssembly.checkpointPrimitives.tickForward 450 ++
        StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (450 + 1))) (450 + 1) (5 * 90 + 5 - (450 + 1)) ++
        TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (450 + 1))) (5 * 90 + 5))).Sublist (liftF (StairSchedule.forwardSegment cp 62 47 450 465)) := by
      rw [hseg]
      exact PackCutSub.rename_sub _ (PackCutSub.rename_sub _ (PackCutSub.rename_sub _ (List.sublist_append_left _ _)))
    intro q hq
    exact disjoint_ryWires_liftF forward450_notRY q (PackCutSub.wires_sub hsub q hq)
  have hq : ∀ jj : Fin 10, fieldPlace ((History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (450 + 1))) (5 * 90)) jj) ∉ ryWires := by
    intro jj
    exact (notRY_iff _).mp (by revert jj; decide)
  obtain ⟨m', h⟩ := PackCutEntryChain.rowRestoreOdd2 F.x (StairOpenWiring.entryPlans F.x)
    (StairLoanField7RR.entryReachTransportR_best StairOpenWiring.half760 F.x)
    StairLoanField7Transport.entryGroupSub_best
    (StairField13V3.entrySlotsClean_of _ _ _ (StairField13V3.entrySlots_of_v3 (StairField13V3.entrySlotsV3_of_parts
      (StairField13V3Fresh.entryParts_of_clean
        (StairField13V3Clean.entryClean_of_planR StairOpenWiring.entryPlans StairOpenWiring.half760))))) tStd ⟨F, rfl⟩ u a
    (fun t1 jj => by rw [hH]; exact pullIn_agree hag _ hP t1 _ (hq jj)) m
  exact ⟨m', by rw [liftF_run, liftF_run, h]⟩

theorem oddRowRestore3 {tStd : State} (F : EntryFrame tStd) (u : List Bool) (a : State)
    (hag : AgreeRY a (run (cut eps 8) u tStd)) (m : List Bool) :
    ∃ m', run (liftF (StairSchedule.forwardSegment cp 47 32 465 480 ++
        OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 31 93 (2 + 1))) m a =
      run (liftF (PackCutOdd.cutRowOdd 47 32 465 480 31 93 2)) m' a := by
  have hH : run ((((entryPieces checkpointPrimitives hostPlan).take 8).map Piece.H).flatten) u tStd =
      run (cut eps 8) u tStd := by
    unfold cut
    exact Stair44HostedCut.entry 8 tStd ⟨F⟩ u
  have hseg : StairSchedule.forwardSegment cp 47 32 465 480 = (StairConcreteAssembly.checkpointPrimitives.unpack 47 ++
        StairConcreteAssembly.checkpointPrimitives.tickForward 465 ++
        StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (465 + 1))) (465 + 1) (5 * 93 + 5 - (465 + 1)) ++
        TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (465 + 1))) (5 * 93 + 5)) ++
      (renameProgram (MeasuredCodec5.label (History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (465 + 1))) (5 * 93))) PackCutTrip.E138 ++
        renameProgram (MeasuredCodec5.label (History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (465 + 1))) (5 * 93))) Rolling1588.ep ++
        (StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (465 + 1)))
          (5 * 93 + 5 + 1) (480 - (5 * 93 + 5) - 1) ++ checkpointPrimitives.orient 480 ++
          renameProgram (OB5.sig 480) (Rolling1588.Integer.packFirst base true 480) ++ checkpointPrimitives.pack 32)) := by
    rw [PackCutShape.forwardSegment_row 47 32 465 480 93 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [List.append_assoc]
  have hP : ∀ q ∈ wires (liftF (StairConcreteAssembly.checkpointPrimitives.unpack 47 ++
        StairConcreteAssembly.checkpointPrimitives.tickForward 465 ++
        StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (465 + 1))) (465 + 1) (5 * 93 + 5 - (465 + 1)) ++
        TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (465 + 1))) (5 * 93 + 5))), q ∉ ryWires := by
    have hsub : (liftF (StairConcreteAssembly.checkpointPrimitives.unpack 47 ++
        StairConcreteAssembly.checkpointPrimitives.tickForward 465 ++
        StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (465 + 1))) (465 + 1) (5 * 93 + 5 - (465 + 1)) ++
        TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (465 + 1))) (5 * 93 + 5))).Sublist (liftF (StairSchedule.forwardSegment cp 47 32 465 480)) := by
      rw [hseg]
      exact PackCutSub.rename_sub _ (PackCutSub.rename_sub _ (PackCutSub.rename_sub _ (List.sublist_append_left _ _)))
    intro q hq
    exact disjoint_ryWires_liftF forward465_notRY q (PackCutSub.wires_sub hsub q hq)
  have hq : ∀ jj : Fin 10, fieldPlace ((History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (465 + 1))) (5 * 93)) jj) ∉ ryWires := by
    intro jj
    exact (notRY_iff _).mp (by revert jj; decide)
  obtain ⟨m', h⟩ := PackCutEntryChain.rowRestoreOdd3 F.x (StairOpenWiring.entryPlans F.x)
    (StairLoanField7RR.entryReachTransportR_best StairOpenWiring.half760 F.x)
    StairLoanField7Transport.entryGroupSub_best
    (StairField13V3.entrySlotsClean_of _ _ _ (StairField13V3.entrySlots_of_v3 (StairField13V3.entrySlotsV3_of_parts
      (StairField13V3Fresh.entryParts_of_clean
        (StairField13V3Clean.entryClean_of_planR StairOpenWiring.entryPlans StairOpenWiring.half760))))) tStd ⟨F, rfl⟩ u a
    (fun t1 jj => by rw [hH]; exact pullIn_agree hag _ hP t1 _ (hq jj)) m
  exact ⟨m', by rw [liftF_run, liftF_run, h]⟩

theorem oddRowRestore4 {tStd : State} (F : EntryFrame tStd) (u : List Bool) (a : State)
    (hag : AgreeRY a (run (cut eps 10) u tStd)) (m : List Bool) :
    ∃ m', run (liftF (StairSchedule.forwardSegment cp 32 22 480 490 ++
        OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 37 96 (1 + 1))) m a =
      run (liftF (PackCutOdd.cutRowOdd 32 22 480 490 37 96 1)) m' a := by
  have hH : run ((((entryPieces checkpointPrimitives hostPlan).take 10).map Piece.H).flatten) u tStd =
      run (cut eps 10) u tStd := by
    unfold cut
    exact Stair44HostedCut.entry 10 tStd ⟨F⟩ u
  have hseg : StairSchedule.forwardSegment cp 32 22 480 490 = (StairConcreteAssembly.checkpointPrimitives.unpack 32 ++
        StairConcreteAssembly.checkpointPrimitives.tickForward 480 ++
        StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (480 + 1))) (480 + 1) (5 * 96 + 5 - (480 + 1)) ++
        TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (480 + 1))) (5 * 96 + 5)) ++
      (renameProgram (MeasuredCodec5.label (History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (480 + 1))) (5 * 96))) PackCutTrip.E138 ++
        renameProgram (MeasuredCodec5.label (History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (480 + 1))) (5 * 96))) Rolling1588.ep ++
        (StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (480 + 1)))
          (5 * 96 + 5 + 1) (490 - (5 * 96 + 5) - 1) ++ checkpointPrimitives.orient 490 ++
          renameProgram (OB5.sig 490) (Rolling1588.Integer.packFirst base true 490) ++ checkpointPrimitives.pack 22)) := by
    rw [PackCutShape.forwardSegment_row 32 22 480 490 96 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [List.append_assoc]
  have hP : ∀ q ∈ wires (liftF (StairConcreteAssembly.checkpointPrimitives.unpack 32 ++
        StairConcreteAssembly.checkpointPrimitives.tickForward 480 ++
        StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (480 + 1))) (480 + 1) (5 * 96 + 5 - (480 + 1)) ++
        TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (480 + 1))) (5 * 96 + 5))), q ∉ ryWires := by
    have hsub : (liftF (StairConcreteAssembly.checkpointPrimitives.unpack 32 ++
        StairConcreteAssembly.checkpointPrimitives.tickForward 480 ++
        StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (480 + 1))) (480 + 1) (5 * 96 + 5 - (480 + 1)) ++
        TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (480 + 1))) (5 * 96 + 5))).Sublist (liftF (StairSchedule.forwardSegment cp 32 22 480 490)) := by
      rw [hseg]
      exact PackCutSub.rename_sub _ (PackCutSub.rename_sub _ (PackCutSub.rename_sub _ (List.sublist_append_left _ _)))
    intro q hq
    exact disjoint_ryWires_liftF forward480_notRY q (PackCutSub.wires_sub hsub q hq)
  have hq : ∀ jj : Fin 10, fieldPlace ((History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (480 + 1))) (5 * 96)) jj) ∉ ryWires := by
    intro jj
    exact (notRY_iff _).mp (by revert jj; decide)
  obtain ⟨m', h⟩ := PackCutEntryChain.rowRestoreOdd4 F.x (StairOpenWiring.entryPlans F.x)
    (StairLoanField7RR.entryReachTransportR_best StairOpenWiring.half760 F.x)
    StairLoanField7Transport.entryGroupSub_best
    (StairField13V3.entrySlotsClean_of _ _ _ (StairField13V3.entrySlots_of_v3 (StairField13V3.entrySlotsV3_of_parts
      (StairField13V3Fresh.entryParts_of_clean
        (StairField13V3Clean.entryClean_of_planR StairOpenWiring.entryPlans StairOpenWiring.half760))))) tStd ⟨F, rfl⟩ u a
    (fun t1 jj => by rw [hH]; exact pullIn_agree hag _ hP t1 _ (hq jj)) m
  exact ⟨m', by rw [liftF_run, liftF_run, h]⟩

theorem oddRowRestore5 {tStd : State} (F : EntryFrame tStd) (u : List Bool) (a : State)
    (hag : AgreeRY a (run (cut eps 12) u tStd)) (m : List Bool) :
    ∃ m', run (liftF (StairSchedule.forwardSegment cp 22 12 490 500 ++
        OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 42 98 (1 + 1))) m a =
      run (liftF (PackCutOdd.cutRowOdd 22 12 490 500 42 98 1)) m' a := by
  have hH : run ((((entryPieces checkpointPrimitives hostPlan).take 12).map Piece.H).flatten) u tStd =
      run (cut eps 12) u tStd := by
    unfold cut
    exact Stair44HostedCut.entry 12 tStd ⟨F⟩ u
  have hseg : StairSchedule.forwardSegment cp 22 12 490 500 = (StairConcreteAssembly.checkpointPrimitives.unpack 22 ++
        StairConcreteAssembly.checkpointPrimitives.tickForward 490 ++
        StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (490 + 1))) (490 + 1) (5 * 98 + 5 - (490 + 1)) ++
        TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (490 + 1))) (5 * 98 + 5)) ++
      (renameProgram (MeasuredCodec5.label (History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (490 + 1))) (5 * 98))) PackCutTrip.E138 ++
        renameProgram (MeasuredCodec5.label (History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (490 + 1))) (5 * 98))) Rolling1588.ep ++
        (StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (490 + 1)))
          (5 * 98 + 5 + 1) (500 - (5 * 98 + 5) - 1) ++ checkpointPrimitives.orient 500 ++
          renameProgram (OB5.sig 500) (Rolling1588.Integer.packFirst base true 500) ++ checkpointPrimitives.pack 12)) := by
    rw [PackCutShape.forwardSegment_row 22 12 490 500 98 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [List.append_assoc]
  have hP : ∀ q ∈ wires (liftF (StairConcreteAssembly.checkpointPrimitives.unpack 22 ++
        StairConcreteAssembly.checkpointPrimitives.tickForward 490 ++
        StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (490 + 1))) (490 + 1) (5 * 98 + 5 - (490 + 1)) ++
        TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (490 + 1))) (5 * 98 + 5))), q ∉ ryWires := by
    have hsub : (liftF (StairConcreteAssembly.checkpointPrimitives.unpack 22 ++
        StairConcreteAssembly.checkpointPrimitives.tickForward 490 ++
        StairReplay.movedForward (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (490 + 1))) (490 + 1) (5 * 98 + 5 - (490 + 1)) ++
        TickRanges.tick (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (490 + 1))) (5 * 98 + 5))).Sublist (liftF (StairSchedule.forwardSegment cp 22 12 490 500)) := by
      rw [hseg]
      exact PackCutSub.rename_sub _ (PackCutSub.rename_sub _ (PackCutSub.rename_sub _ (List.sublist_append_left _ _)))
    intro q hq
    exact disjoint_ryWires_liftF forward490_notRY q (PackCutSub.wires_sub hsub q hq)
  have hq : ∀ jj : Fin 10, fieldPlace ((History5.historyMap (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (490 + 1))) (5 * 98)) jj) ∉ ryWires := by
    intro jj
    exact (notRY_iff _).mp (by revert jj; decide)
  obtain ⟨m', h⟩ := PackCutEntryChain.rowRestoreOdd5 F.x (StairOpenWiring.entryPlans F.x)
    (StairLoanField7RR.entryReachTransportR_best StairOpenWiring.half760 F.x)
    StairLoanField7Transport.entryGroupSub_best
    (StairField13V3.entrySlotsClean_of _ _ _ (StairField13V3.entrySlots_of_v3 (StairField13V3.entrySlotsV3_of_parts
      (StairField13V3Fresh.entryParts_of_clean
        (StairField13V3Clean.entryClean_of_planR StairOpenWiring.entryPlans StairOpenWiring.half760))))) tStd ⟨F, rfl⟩ u a
    (fun t1 jj => by rw [hH]; exact pullIn_agree hag _ hP t1 _ (hq jj)) m
  exact ⟨m', by rw [liftF_run, liftF_run, h]⟩

end ECDSAAdd.Entrant.OddStockLockstep

namespace ECDSAAdd.Entrant.Forward1541Tape
open ECDSAAdd Arithmetic MappedCompressed StairPacket
open StairOuterPlacement StairField2V3Entry StairSemanticFinal

attribute [local irreducible] run measurementCount wires

theorem kernel_inj (a : Wire) (ha : a ∈ callerDomain) (b : Wire) (hb : b ∈ callerDomain)
    (e : kernelPlace a = kernelPlace b) : a = b := by
  exact StairSemanticFinal.wireFn2_injOn_caller Baselines.layout Baselines.layout_widths
    Baselines.layout_nodup a ha b hb
    (FlagTop.rho_injective ((Equiv.swap Baselines.layout.doubleSelect Baselines.layout.control).injective
      ((Wrapper5.U Baselines.layout).injective e)))

/-- Working labels shared with the stock field. The custom archive bytes survive outside the row support. -/
def matchDomain : Finset Wire := callerDomain \ StockArchiveBanks.archives.toFinset

/-- The placed and logical states agree away from packed archive bytes. -/
def PlacedMatch (s a : State) : Prop :=
  a.phase = s.phase ∧ ∀ q ∈ callerDomain, q ∉ StockArchiveBanks.archives → a.basis q = s.basis (kernelPlace q)

theorem match_reads {s a : State} (h : PlacedMatch s a) :
    ∀ q ∈ matchDomain, a.basis q = s.basis (kernelPlace q) := by
  intro q hq
  obtain ⟨domain, outside⟩ := Finset.mem_sdiff.mp hq
  exact h.2 q domain (fun ha => outside (List.mem_toFinset.mpr ha))

theorem match_inj : ∀ a ∈ matchDomain, ∀ b ∈ matchDomain, kernelPlace a = kernelPlace b → a = b :=
  fun a ha b hb => kernel_inj a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1

theorem placed_match_run (P : Program) (hp : wires P ⊆ matchDomain)
    (m : List Bool) (s a : State) (h : PlacedMatch s a) :
    PlacedMatch (run (renameProgram kernelPlace P) m s) (run P m a) := by
  have matchRun := run_rename_pool kernelPlace matchDomain match_inj P hp m a s h.1 (match_reads h)
  exact ⟨matchRun.1.symm, fun q dom out => (matchRun.2 q (Finset.mem_sdiff.mpr ⟨dom, fun ha => out (List.mem_toFinset.mp ha)⟩)).symm⟩

/-- Carry a full-state tape equality through physical placement. -/
theorem place_tape_eq (P Q : Program) (hp : wires P ⊆ matchDomain) (hq : wires Q ⊆ matchDomain)
    (left right : List Bool) (s a : State) (matchIn : PlacedMatch s a)
    (same : run P left a = run Q right a) :
    run (renameProgram kernelPlace P) left s = run (renameProgram kernelPlace Q) right s := by
  have hP := run_rename_pool kernelPlace matchDomain match_inj P hp left a s matchIn.1 (match_reads matchIn)
  have hQ := run_rename_pool kernelPlace matchDomain match_inj Q hq right a s matchIn.1 (match_reads matchIn)
  apply State.extensionality
  · exact hP.1.trans ((congrArg State.phase same).trans hQ.1.symm)
  · funext w
    by_cases hit : w ∈ matchDomain.image kernelPlace
    · obtain ⟨q, hq', rfl⟩ := Finset.mem_image.mp hit
      exact (hP.2 q hq').trans ((congrArg (fun t => t.basis q) same).trans (hQ.2 q hq').symm)
    · exact (run_rename_pool_outside _ _ P hp left s w hit).trans
        (run_rename_pool_outside _ _ Q hq right s w hit).symm

end ECDSAAdd.Entrant.Forward1541Tape

namespace ECDSAAdd.Entrant.Forward1541Tape
open ECDSAAdd Arithmetic MappedCompressed StairPacket
open StairOuterPlacement StairField2V3Entry StairSemanticFinal

/-- A placement of a field-tail program factors through its logical caller state. -/
theorem tail_eq (p : Program) : renameProgram outerPlace p = renameProgram kernelPlace (liftF p) := by
  rw [liftF, ExteriorPorts.placedShape, renameProgram_comp]
  rfl

theorem liftF_domain (p : Program) (good : wires p ⊆ callerDomain)
    (clear : ExteriorPorts.Clear p) : wires (liftF p) ⊆ matchDomain := by
  have prim : wires (liftF p) ⊆ callerDomain := fieldRename_caller _ (borrow_caller _ good)
  have banks : ExteriorPorts.Clear (liftF p) := by
    simpa only [liftF, ExteriorPorts.placedShape] using ExteriorPorts.fieldMapped clear
  intro q used
  exact Finset.mem_sdiff.mpr ⟨prim used, fun archive => banks q (List.mem_toFinset.mp archive) used⟩

theorem tail_match_run (p : Program) (good : wires p ⊆ callerDomain) (clear : ExteriorPorts.Clear p)
    (m : List Bool) (s a : State) (h : PlacedMatch s a) :
    PlacedMatch (run (renameProgram outerPlace p) m s) (run (liftF p) m a) := by
  rw [tail_eq]
  exact placed_match_run _ (liftF_domain p good clear) m s a h

end ECDSAAdd.Entrant.Forward1541Tape

namespace ECDSAAdd.Entrant.Forward1541Tape
open ECDSAAdd Arithmetic MappedCompressed StairPacket StairOuterPlacement StairSemanticFinal

/-- The actual custom archive and logical native archive have the same XOR per bank. -/
def ArchiveParityMatch (s a : State) : Prop :=
  ∀ bank : StockArchiveBanks.Bank,
    TraceParity5.parity ((List.finRange 16).map
      (fun i => s.basis (kernelPlace (StockArchiveBanks.siteAt bank i)))) =
    TraceParity5.parity ((List.finRange 16).map (fun i => a.basis (StockArchiveBanks.siteAt bank i)))

/-- Every physical archive bit retains its value between the two states. -/
def ArchiveStateSame (s t : State) : Prop :=
  ∀ q ∈ StockArchiveBanks.archives, t.basis (kernelPlace q) = s.basis (kernelPlace q)

theorem archive_in_caller : ∀ q ∈ StockArchiveBanks.archives, q ∈ callerDomain := by
  have range : StockArchiveBanks.archives.all (fun q => decide (16 ≤ q ∧ q < 2330)) = true := by
    decide +kernel
  intro q hq
  have bounds := of_decide_eq_true (List.all_eq_true.mp range q hq)
  exact ExteriorCaller.callerDomain_of_range bounds.1 bounds.2

theorem archive_read_after (P : Program) (hp : wires P ⊆ matchDomain)
    (m : List Bool) (s : State) (q : Wire) (bank : q ∈ StockArchiveBanks.archives) :
    (run (renameProgram kernelPlace P) m s).basis (kernelPlace q) = s.basis (kernelPlace q) := by
  apply run_rename_pool_outside kernelPlace matchDomain P hp m s
  intro hit
  obtain ⟨r, used, eq⟩ := Finset.mem_image.mp hit
  obtain ⟨dom, absent⟩ := Finset.mem_sdiff.mp used
  have same := kernel_inj r dom q (archive_in_caller q bank) eq
  exact absent (List.mem_toFinset.mpr (same.symm ▸ bank))

theorem archive_match_run (P : Program) (hp : wires P ⊆ matchDomain)
    (m : List Bool) (s a : State) (par : ArchiveParityMatch s a) :
    ArchiveParityMatch (run (renameProgram kernelPlace P) m s) (run P m a) := by
  intro bank
  have physical : (List.finRange 16).map (fun i =>
      (run (renameProgram kernelPlace P) m s).basis (kernelPlace (StockArchiveBanks.siteAt bank i))) =
      (List.finRange 16).map (fun i => s.basis (kernelPlace (StockArchiveBanks.siteAt bank i))) := by
    apply List.map_congr_left
    intro i _
    exact archive_read_after P hp m s _ (StockArchiveBanks.mem bank i)
  have logical : (List.finRange 16).map (fun i => (run P m a).basis (StockArchiveBanks.siteAt bank i)) =
      (List.finRange 16).map (fun i => a.basis (StockArchiveBanks.siteAt bank i)) := by
    apply List.map_congr_left
    intro i _
    apply run_preserves_outside
    exact fun hit => (Finset.mem_sdiff.mp (hp hit)).2 (List.mem_toFinset.mpr (StockArchiveBanks.mem bank i))
  rw [physical, logical]
  exact par bank

open StairField2V3Entry in
theorem archive_match_tail (P : Program) (good : wires P ⊆ callerDomain) (clear : ExteriorPorts.Clear P)
    (m : List Bool) (s a : State) (par : ArchiveParityMatch s a) :
    ArchiveParityMatch (run (renameProgram outerPlace P) m s) (run (liftF P) m a) := by
  rw [tail_eq]
  exact archive_match_run _ (liftF_domain _ good clear) m s a par

theorem archive_state_tail (P : Program) (good : wires P ⊆ callerDomain) (clear : ExteriorPorts.Clear P)
    (m : List Bool) (s : State) : ArchiveStateSame s (run (renameProgram outerPlace P) m s) := by
  rw [tail_eq]
  exact archive_read_after _ (liftF_domain _ good clear) m s

end ECDSAAdd.Entrant.Forward1541Tape

section
namespace ECDSAAdd.Entrant.StairPacket.WindowFieldCosts
open ECDSAAdd Arithmetic MappedCompressed Stair44Resources StairConcreteAssembly
/-- The smallest-rail sign relocated into the last B87 rest letter. -/
def signHost : Wire := base 510

def signPayload : List Wire := (List.range' 1 84).flatMap pkSitesOf

def prefixDataPorts : List Nat := [0, 1, 2, 3, 4, 6, 7, 8]
def prefixEncodedPorts : List Nat := prefixDataPorts.drop 1

def prefixExpand (n : Nat) : Nat :=
  prefixEncodedPorts.zipIdx.foldl
    (fun acc p => if n.testBit p.2 then acc + 2 ^ p.1 else acc) 0

def prefixParityValue (n : Nat) : Bool :=
  let d := MeasuredCodec5.bitRun FourScratchPrefix.invV (prefixExpand n)
  TraceParity5.parity (prefixDataPorts.map d.testBit)

def prefixLoanSites : List Wire :=
  [tagPort 86, tagPort 7, tagPort 8, tagPort 9, tagPort 10, tagPort 87,
    tagPort 11, tagPort 12, tagPort 13, tagPort 88, tagPort 89, tagPort 90]

def prefixLoanPort (i : Nat) : Wire := prefixLoanSites[i]?.getD i

def xorIntoSign (xs : List Wire) : Program := xs.map fun q => .CX q signHost

def prefixParity : Program :=
  renameProgram prefixLoanPort FourScratchPrefix.invV ++
    xorIntoSign (prefixDataPorts.map prefixLoanPort) ++
    renameProgram prefixLoanPort FourScratchPrefix.clearV
end ECDSAAdd.Entrant.StairPacket.WindowFieldCosts

namespace ECDSAAdd.Entrant.CheckpointSignLoan

open ECDSAAdd

def xorBits : List Bool → Bool
  | [] => false
  | b :: bs => b ^^ xorBits bs

def into (target : Wire) (sources : List Wire) : Program :=
  sources.map fun q => .CX q target

def flip (q : Wire) (b : Bool) (s : State) : State :=
  ⟨s.phase, writeBit s.basis q (s.basis q ^^ b)⟩

theorem flip_at (q : Wire) (b : Bool) (s : State) :
    (flip q b s).basis q = (s.basis q ^^ b) := by
  simp [flip, writeBit]

theorem flip_off (q w : Wire) (h : w ≠ q) (b : Bool) (s : State) :
    (flip q b s).basis w = s.basis w := by
  simp [flip, writeBit, h]

theorem flip_false (q : Wire) (s : State) : flip q false s = s := by
  cases s
  simp [flip, writeBit]

theorem flip_flip (q : Wire) (a b : Bool) (s : State) :
    flip q b (flip q a s) = flip q (a ^^ b) s := by
  cases a <;> cases b <;> simp [flip, writeBit, Function.update_idem]

theorem into_measurementCount (target : Wire) (sources : List Wire) :
    measurementCount (into target sources) = 0 := by
  induction sources with
  | nil => rfl
  | cons x xs ih => exact ih

theorem run_into (target : Wire) (sources : List Wire) (h : target ∉ sources)
    (m : List Bool) (s : State) :
    run (into target sources) m s = flip target (xorBits (sources.map s.basis)) s := by
  induction sources generalizing s with
  | nil => exact (flip_false target s).symm
  | cons q qs ih =>
    have hn : ∀ r ∈ qs, r ≠ target := by
      intro r hr e
      exact h (List.mem_cons_of_mem _ (e ▸ hr))
    have ht : target ∉ qs := by
      intro hm
      exact hn target hm rfl
    let u := flip target (s.basis q) s
    have same : qs.map u.basis = qs.map s.basis := by
      apply List.map_congr_left
      intro r hr
      exact flip_off target r (hn r hr) _ _
    change run (into target qs) m u = flip target (s.basis q ^^ xorBits (qs.map s.basis)) s
    rw [ih ht, same, flip_flip]

theorem round_trip (target : Wire) (a b : Bool) (s : State) (h : a = b) :
    flip target b (flip target a s) = s := by
  rw [← h, flip_flip, Bool.xor_self, flip_false]

theorem clear_target (target : Wire) (b : Bool) (s : State) (h : s.basis target = b) :
    (flip target b s).basis target = false := by
  rw [flip_at, h, Bool.xor_self]

end ECDSAAdd.Entrant.CheckpointSignLoan


namespace ECDSAAdd.Entrant.CheckpointPrefixFinite

open ECDSAAdd Challenge
open _root_.ECDSAAdd.Entrant.CodecBitSliceVerify (Cols Rel get packBits pack_rows)
open _root_.ECDSAAdd.Entrant.MeasuredCodec5 (bitRun)

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false

abbrev bitsOf := MeasuredCodec5.bitsOf
def invV : Program := FourScratchPrefix.invV
def clearV : Program := FourScratchPrefix.clearV
def decoded : List Nat := [0, 1, 2, 3, 4, 6, 7, 8]
def packed : List Nat := decoded.drop 1
def expand (n : Nat) : Nat :=
  packed.zipIdx.foldl (fun acc p => if n.testBit p.2 then acc + 2 ^ p.1 else acc) 0
def parity (n : Nat) : Bool := (decoded.map (bitRun invV (expand n)).testBit).foldr (· ^^ ·) false
def initial (n : Nat) (b : Bool) : Nat := if b then expand n + 4096 else expand n
def final (n : Nat) (b : Bool) : Nat := initial n (b ^^ parity n)
def bracket : Program := invV ++ decoded.map (fun q => .CX q 12) ++ clearV
def used : List Nat := [0, 1, 2, 3, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 72, 73, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127]

def rows : List (Nat × Bool) := used.flatMap fun n => [(n,false),(n,true)]
def row (r : Nat) : Nat × Bool := (rows[r]?).getD (0,false)
def rawColumns : Cols := [0, 345083368128590617579509237112959869905330560315251764034428002880716, 405983917690345643379270502607314466949755229610076382586122302328816, 429680629582079116016823740028901829587320687171071560687523888631552, 431352565057909333347209311432980312283816490763838098950330465120256, 0, 431359146272675726024069090269738145037179870151499058997379196780544, 431359146674410236340527822235602948910347852120108263138641324277760, 431359146674410236714672241392314085585897452225821531167161434767360, 0, 0, 0, 0]
def inputColumns : Cols := [0, 345083368128590617579509237112959869905330560315251764034428002880716, 405983917690345643379270502607314466949755229610076382586122302328816, 429680629582079116016823740028901829587320687171071560687523888631552, 431352565057909333347209311432980312283816490763838098950330465120256, 0, 431359146272675726024069090269738145037179870151499058997379196780544, 431359146674410236340527822235602948910347852120108263138641324277760, 431359146674410236714672241392314085585897452225821531167161434767360, 0, 0, 0, 287572764449606824476448160928209393852129540507099439798438509324970]
def invertedColumns : Cols := [81216839089046446303320618930319777084989458408771558609346738797760, 325119182429462738101007938385232482339775104043806324665319543749839, 20323723222685895629530000504468585749592226943051933601983177490428, 429680629582079116016823740028901829587320687171071560687523888631552, 26933701778361197018290294217874584988938741063867830149013930036416, 0, 5061572013606073506372551935893514865499168103810708718083152015372, 26940117076774481745042336754095838560022516616438865324938757356736, 5061571621299474634887510789353068612972694563564325774757486391308, 0, 0, 0, 0]
def parityColumn := decoded.foldr (fun q v => get invertedColumns q ^^^ v) 0
def outputColumns : Cols := inputColumns.set 12 (get inputColumns 12 ^^^ parityColumn)
def mask : Nat := 2^228-1

theorem row_count : rows.length = 228 := by decide +kernel

theorem row_exists (n : Nat) (hn : n ∈ used) (b : Bool) :
    ∃ r : Fin 228, row r.val = (n,b) := by
  have hm : (n,b) ∈ rows := by
    unfold rows
    exact List.mem_flatMap.mpr ⟨n,hn,by cases b <;> simp⟩
  refine ⟨⟨rows.idxOf (n,b),row_count ▸ List.idxOf_lt_length_of_mem hm⟩,?_⟩
  simp only [row, List.getElem?_idxOf hm, Option.getD_some]

theorem row_word (value : Nat × Bool → Nat) (r : Fin 228) :
    ((rows.map value)[r.val]?).getD 0 = value (row r.val) := by
  have hr : r.val < rows.length := by rw [row_count]; exact r.isLt
  simp only [row, List.getElem?_map, List.getElem?_eq_getElem hr, Option.map_some, Option.getD_some]

theorem expand_bound : ∀ n : Fin 128, expand n.val < 4096 := by decide +kernel
theorem row_code_bound : ∀ r : Fin 228, (row r.val).1 < 128 := by decide +kernel

theorem raw_bound (r : Fin 228) : expand (row r.val).1 < 4096 :=
  expand_bound ⟨(row r.val).1,row_code_bound r⟩

theorem initial_bound (r : Fin 228) : initial (row r.val).1 (row r.val).2 < 2^13 := by
  have h := raw_bound r
  unfold initial
  split <;> omega

theorem initial_bit (n : Nat) (low : expand n < 4096) (b : Bool) (q : Nat) :
    (initial n b).testBit q = if q = 12 then b else (expand n).testBit q := by
  have h12 : (expand n).testBit 12 = false := Nat.testBit_lt_two_pow low
  cases b with
  | false =>
    by_cases hq : q = 12
    · simpa only [hq, initial, Bool.false_eq_true, if_false, if_true] using h12
    · simp only [initial, Bool.false_eq_true, if_false, if_neg hq]
  | true =>
    have hor : expand n + 4096 = expand n ||| 4096 := by
      have h := Nat.two_pow_add_eq_or_of_lt (i := 12) low 1
      simpa only [Nat.mul_one, Nat.add_comm, Nat.or_comm] using h
    simp only [initial, if_true, hor, Nat.testBit_or]
    by_cases hq : q = 12
    · subst q
      rw [h12, show (4096 : Nat).testBit 12 = true from rfl]
      rfl
    · rw [if_neg hq, show (4096 : Nat).testBit q = false from
          Nat.testBit_two_pow_of_ne (Ne.symm hq)]
      simp only [Bool.or_false]

theorem packed_rel (value : Nat × Bool → Nat) (cols : Cols)
    (len : cols.length = 13)
    (columns : ∀ q : Fin 13, get cols q.val = packBits ((rows.map value).map (fun x => x.testBit q.val)))
    (bound : ∀ r : Fin 228, value (row r.val) < 2^13) (r : Fin 228) :
    Rel cols (value (row r.val)) r.val := by
  intro q
  by_cases hq : q < 13
  · rw [columns ⟨q,hq⟩,pack_rows,row_word]
  · have colBound : cols.length ≤ q := len ▸ Nat.le_of_not_gt hq
    have hz : get cols q = 0 := by
      simp only [CodecBitSliceVerify.get, List.getElem?_eq_none colBound, Option.getD_none]
    rw [hz, Nat.zero_testBit]
    exact Nat.testBit_lt_two_pow ((bound r).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hq)))

theorem raw_rel (r : Fin 228) : Rel rawColumns (expand (row r.val).1) r.val := by
  refine packed_rel (fun p => expand p.1) rawColumns (by decide +kernel) (by decide +kernel) ?_ r
  intro r'
  have hb := raw_bound r'
  change expand (row r'.val).1 < 8192
  omega

theorem input_rel (r : Fin 228) :
    Rel inputColumns (initial (row r.val).1 (row r.val).2) r.val :=
  packed_rel (fun p => initial p.1 p.2) inputColumns
    (by decide +kernel) (by decide +kernel) initial_bound r

theorem inverse_check : CodecBitSliceVerify.eval mask invV rawColumns = (true,invertedColumns) := by
  decide +kernel

theorem bracket_check : CodecBitSliceVerify.eval mask bracket inputColumns = (true,outputColumns) := by
  decide +kernel

theorem mask_row (r : Fin 228) : mask.testBit r.val = true := by
  simp only [mask, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact r.isLt

theorem inverted_rel (r : Fin 228) :
    Rel invertedColumns (bitRun invV (expand (row r.val).1)) r.val := by
  have a := CodecBitSliceVerify.eval_sound mask r.val (mask_row r) invV rawColumns
    (expand (row r.val).1) (by decide +kernel) (raw_rel r) (congrArg Prod.fst inverse_check)
  simpa only [inverse_check] using a.2

theorem fold_columns (qs : List Nat) (cols : Cols) (x r : Nat) (h : Rel cols x r) :
    (qs.foldr (fun q v => get cols q ^^^ v) 0).testBit r =
      (qs.map x.testBit).foldr (· ^^ ·) false := by
  induction qs with
  | nil => exact Nat.zero_testBit _
  | cons q qs ih => simp only [List.foldr_cons, Nat.testBit_xor, ← h q, ih, List.map_cons]

theorem output_rel (r : Fin 228) :
    Rel outputColumns (final (row r.val).1 (row r.val).2) r.val := by
  intro q
  have hin := input_rel r q
  have hb := raw_bound r
  have hp : parityColumn.testBit r.val = parity (row r.val).1 :=
    fold_columns decoded invertedColumns _ _ (inverted_rel r)
  unfold final outputColumns
  rw [initial_bit _ hb, CodecBitSliceVerify.get_set inputColumns 12 _ (by decide +kernel) q]
  rw [initial_bit _ hb] at hin
  split_ifs at hin ⊢ with hq
  · subst q
    rw [Nat.testBit_xor, hp, ← hin]
  · exact hin

theorem checked_phase_and_basis (n : Nat) (hn : n ∈ used) (b ph : Bool) (m : List Bool) :
    run bracket m ⟨ph, bitsOf (initial n b)⟩ = ⟨ph, bitsOf (final n b)⟩ := by
  obtain ⟨r,hr⟩ := row_exists n hn b
  have low : Rel inputColumns (initial n b) r.val := by simpa only [hr] using input_rel r
  have high : Rel outputColumns (final n b) r.val := by simpa only [hr] using output_rel r
  have a := CodecBitSliceVerify.eval_sound mask r.val (mask_row r) bracket inputColumns
    (initial n b) (by decide +kernel) low (congrArg Prod.fst bracket_check)
  have atOut : Rel outputColumns (bitRun bracket (initial n b)) r.val := by
    simpa only [bracket_check] using a.2
  have result : bitRun bracket (initial n b) = final n b :=
    Nat.eq_of_testBit_eq fun q => (atOut q).trans (high q).symm
  rw [MeasuredCodec5.run_sim, MeasuredCodec5.sim_safe _ _ a.1, result]

theorem counts :
    toffoliCount bracket = 13 ∧ measurementCount bracket = 11 ∧ gateSlots bracket = 775 := by
  decide +kernel

end ECDSAAdd.Entrant.CheckpointPrefixFinite


namespace ECDSAAdd.Entrant.StairPacket.WindowFieldCosts

open Arithmetic MappedCompressed MeasuredCodec5
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000
attribute [local irreducible] run wires FourScratchPrefix.V FourScratchPrefix.invV FourScratchPrefix.clearV

def prefixIndex (i : Nat) : Nat :=
  ([7, 0, 1, 2, 3, 7, 4, 5, 6, 7, 7, 7] : List Nat)[i]?.getD 7

theorem expand_bit : ∀ (w : Fin 128) (i : Fin 12),
    (prefixExpand w).testBit i = w.val.testBit (prefixIndex i) := by decide +kernel

theorem prefix_index_at (i : Fin 12) (h : prefixIndex i < 7) :
    prefixEncodedPorts.getD (prefixIndex i) 0 = i.val := by
  have a : ∀ x : Fin 12, prefixIndex x < 7 →
      prefixEncodedPorts.getD (prefixIndex x) 0 = x.val := by decide +kernel
  exact a i h

theorem prefix_index_blank (i : Fin 12) (h : ¬ prefixIndex i < 7) :
    i.val ∈ [0, 5, 9, 10, 11] := by
  have a : ∀ x : Fin 12, ¬ prefixIndex x < 7 → x.val ∈ [0, 5, 9, 10, 11] := by decide +kernel
  exact a i h

theorem prefix_expand_basis (label : Nat → Wire) (s : State)
    (clear : ∀ i ∈ [0, 5, 9, 10, 11], s.basis (label i) = false)
    (i : Nat) (hi : i < 12) :
    bitsOf (prefixExpand (regValue (prefixEncodedPorts.map label) s.basis)) i = s.basis (label i) := by
  let w := regValue (prefixEncodedPorts.map label) s.basis
  have plen : prefixEncodedPorts.length = 7 := by decide +kernel
  have wlt : w < 128 := by
    have h := Arithmetic.regValue_lt (prefixEncodedPorts.map label) s.basis
    simpa only [List.length_map, plen] using h
  change (prefixExpand w).testBit i = s.basis (label i)
  have e := expand_bit ⟨w, wlt⟩ ⟨i, hi⟩
  change (prefixExpand w).testBit i = w.testBit (prefixIndex i) at e
  rw [e]
  by_cases h : prefixIndex i < 7
  · have atIdx := prefix_index_at ⟨i, hi⟩ h
    have hl : prefixIndex i < (prefixEncodedPorts.map label).length := by simp only [List.length_map, plen]; exact h
    have hl' : prefixIndex i < prefixEncodedPorts.length := by rw [plen]; exact h
    have hget : (prefixEncodedPorts.map label).getD (prefixIndex i) 0 = label i := by
      rw [List.getD_eq_getElem _ _ hl, List.getElem_map, ← List.getD_eq_getElem _ _ hl']
      rw [atIdx]
    have bit := Arithmetic.regValue_bit (prefixEncodedPorts.map label) (prefixIndex i) 0 s.basis hl
    rw [hget] at bit
    change (s.basis (label i)).toNat = w / 2 ^ prefixIndex i % 2 at bit
    rw [Nat.testBit_eq_decide_div_mod_eq, ← bit]
    cases s.basis (label i) <;> decide
  · have h7 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ prefixIndex i by omega)
    rw [Nat.testBit_lt_two_pow (wlt.trans_le h7)]
    exact (clear i (prefix_index_blank ⟨i, hi⟩ h)).symm

theorem sim_basis_eq_bitRun (P : Program) (m : List Bool) (ph : Bool) (x : Nat) :
    (MeasuredCodec5.sim P m ph x).2 = bitRun P x := by
  induction P generalizing m ph x with
  | nil => rfl
  | cons i p ih =>
    cases i <;> simp only [MeasuredCodec5.sim, bitRun, MeasuredCodec5.bitStep] <;> apply ih

theorem p0_site_shape : prefixEncodedPorts.map FourScratchWindow.label = p0Sites := by
  decide +kernel

theorem p0_parity_shape :
    prefixDataPorts.map FourScratchWindow.label = (List.range 8).map StairField2V3Win.pctrl := by
  decide +kernel

/-- Read the original eight-bit packet-zero parity from the seven-bit field code. -/
theorem prefixParityValue_correct (s1 : State) (cl : FourScratchWindow.Clean s1)
    (cn : StairField2V3Win.Canon s1) :
    prefixParityValue (regValue p0Sites (run FourScratchWindow.prefixProgram [] s1).basis) =
      TraceParity5.xorRange 8 (fun i => s1.basis (StairField2V3Win.pctrl i)) := by
  let b := run FourScratchWindow.prefixProgram [] s1
  let z := regValue p0Sites b.basis
  let decodedIn := run FourScratchPrefix.V [] (FourScratchWindow.pull s1)
  have bitMap := (FourScratchWindow.mapped_run FourScratchPrefix.V FourScratchPrefix.support.1 s1 []).2
  have clB := FourScratchWindow.prefix_clean s1 [] cl
  have zeroB := FourScratchWindow.prefix_zero s1 [] cl cn
  have blank (i : Nat) (hi : i ∈ [0, 5, 9, 10, 11]) :
      b.basis (FourScratchWindow.label i) = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact zeroB
    · exact clB.1
    · exact clB.2.1
    · exact clB.2.2.1
    · exact clB.2.2.2
  have matchLocal (q : Wire) (hq : q ∈ wires FourScratchPrefix.invV) :
      bitsOf (prefixExpand z) q = decodedIn.basis q := by
    have hlt := Finset.mem_range.mp (FourScratchPrefix.support.2.2 hq)
    rw [show z = regValue (prefixEncodedPorts.map FourScratchWindow.label) b.basis by rw [p0_site_shape]]
    exact (prefix_expand_basis FourScratchWindow.label b blank q hlt).trans (bitMap q hlt)
  have close : run FourScratchPrefix.invV [] decodedIn = FourScratchWindow.pull s1 :=
    FourScratchPrefix.invV_V _ _ _ cl ((FourScratchWindow.code_compat s1).symm ▸ cn)
  have inc := Arithmetic.run_local_increment FourScratchPrefix.invV
    ⟨false, bitsOf (prefixExpand z)⟩ decodedIn [] matchLocal
  have result (q : Nat) (hq : q ∈ prefixDataPorts) :
      (bitRun FourScratchPrefix.invV (prefixExpand z)).testBit q = s1.basis (FourScratchWindow.label q) := by
    have hlt : ∀ i ∈ prefixDataPorts, i < 12 := by decide +kernel
    have hmem : q ∈ wires FourScratchPrefix.invV := by
      rw [FourScratchPrefix.support_exact.2.2]
      exact Finset.mem_range.mpr (hlt q hq)
    have h := inc.2 q hmem
    rw [close, MeasuredCodec5.run_sim, sim_basis_eq_bitRun] at h
    exact h
  change TraceParity5.parity (prefixDataPorts.map (bitRun FourScratchPrefix.invV (prefixExpand z)).testBit) = _
  have mapEq : prefixDataPorts.map (bitRun FourScratchPrefix.invV (prefixExpand z)).testBit =
      prefixDataPorts.map (fun q => s1.basis (FourScratchWindow.label q)) :=
    List.map_congr_left result
  have controls : prefixDataPorts.map (fun q => s1.basis (FourScratchWindow.label q)) =
      (List.range 8).map (fun i => s1.basis (StairField2V3Win.pctrl i)) := by
    simpa only [List.map_map, Function.comp_def] using
      congrArg (List.map s1.basis) p0_parity_shape
  rw [mapEq, controls, TraceParity5.parity_range]

end ECDSAAdd.Entrant.StairPacket.WindowFieldCosts


namespace ECDSAAdd.Entrant.StairPacket.WindowFieldCosts

open Arithmetic MappedCompressed
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def checkpointPrefixPlace (q : Wire) : Wire :=
  if q = 12 then signHost else prefixLoanPort q

theorem checkpointPrefixPlace_lo {q : Wire} (hq : q < 12) :
    checkpointPrefixPlace q = prefixLoanPort q :=
  if_neg (Nat.ne_of_lt hq)

theorem checkpointPrefixPlace_end : checkpointPrefixPlace 12 = signHost := rfl

theorem checkpointPrefixPlace_inj :
    ∀ i j : Fin 13, checkpointPrefixPlace i = checkpointPrefixPlace j → i = j := by
  decide +kernel

theorem checkpointPrefix_support :
    wires CheckpointPrefixFinite.bracket ⊆ Finset.range 13 := by
  decide +kernel

theorem prefixLoanEncoded_eq : prefixEncodedPorts.map prefixLoanPort = p0Sites := by
  decide +kernel

theorem checkpointPrefix_used_eq : CheckpointPrefixFinite.used = TagPack1542.used7 := by
  decide +kernel

theorem checkpointPrefix_inv :
    CheckpointPrefixFinite.invV = FourScratchPrefix.invV := rfl

theorem checkpointPrefix_clear :
    CheckpointPrefixFinite.clearV = FourScratchPrefix.clearV := rfl

theorem checkpointPrefix_program :
    renameProgram checkpointPrefixPlace CheckpointPrefixFinite.bracket = prefixParity := by
  have placeSmall (P : Program) (support : wires P ⊆ Finset.range 12) :
      renameProgram checkpointPrefixPlace P = renameProgram prefixLoanPort P :=
    RouteA.Rolling1588.renameProgram_congr_on _ _ _ (fun q hq =>
      checkpointPrefixPlace_lo (Finset.mem_range.mp (support hq)))
  simp only [CheckpointPrefixFinite.bracket, renameProgram, List.map_append]
  change renameProgram checkpointPrefixPlace CheckpointPrefixFinite.invV ++
    renameProgram checkpointPrefixPlace (CheckpointPrefixFinite.decoded.map (fun q => .CX q 12)) ++
    renameProgram checkpointPrefixPlace CheckpointPrefixFinite.clearV = prefixParity
  rw [checkpointPrefix_inv, checkpointPrefix_clear,
    placeSmall _ FourScratchPrefix.support.2.2, placeSmall _ FourScratchPrefix.support.2.1]
  rfl

theorem parity_fold (xs : List Bool) :
    xs.foldr (· ^^ ·) false = TraceParity5.parity xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons, TraceParity5.parity, ih]

theorem checkpointPrefix_parity (n : Nat) :
    CheckpointPrefixFinite.parity n = prefixParityValue n := by
  change (CheckpointPrefixFinite.decoded.map
    (MeasuredCodec5.bitRun CheckpointPrefixFinite.invV (prefixExpand n)).testBit).foldr
    (· ^^ ·) false = prefixParityValue n
  rewrite [checkpointPrefix_inv, parity_fold]
  rfl

theorem checkpointPrefix_expand_lt :
    ∀ n : Fin 128, prefixExpand n < 4096 := by
  decide +kernel

theorem checkpointPrefix_initial_lo {n i : Nat} (hn : n < 128) (hi : i < 12) (b : Bool) :
    CheckpointPrefixFinite.bitsOf (CheckpointPrefixFinite.initial n b) i =
      MeasuredCodec5.bitsOf (prefixExpand n) i := by
  cases b
  · rfl
  · change (prefixExpand n + 4096).testBit i = (prefixExpand n).testBit i
    have he : 2 ^ 12 + prefixExpand n = 2 ^ 12 ||| prefixExpand n := by
      have h := Nat.shiftLeft_add_eq_or_of_lt (i := 12) (b := prefixExpand n)
        (checkpointPrefix_expand_lt ⟨n, hn⟩) 1
      exact h
    rw [Nat.add_comm, show (4096 : Nat) = 2 ^ 12 from rfl, he,
      Nat.testBit_or, Nat.testBit_two_pow_of_ne (by omega : 12 ≠ i), Bool.false_or]

theorem checkpointPrefix_initial_end {n : Nat} (hn : n < 128) (b : Bool) :
    CheckpointPrefixFinite.bitsOf (CheckpointPrefixFinite.initial n b) 12 = b := by
  have lo : (prefixExpand n).testBit 12 = false :=
    Nat.testBit_lt_two_pow (checkpointPrefix_expand_lt ⟨n, hn⟩)
  cases b
  · exact lo
  · change (prefixExpand n + 4096).testBit 12 = true
    rw [Nat.add_comm, show (4096 : Nat) = 2 ^ 12 from rfl, Nat.testBit_two_pow_add_eq, lo]
    rfl

/-- The placed prefix restores every bit except the sign and preserves the phase. -/
theorem prefixParity_run (s : State) (m : List Bool)
    (clean : ∀ i ∈ [0, 5, 9, 10, 11], s.basis (prefixLoanPort i) = false)
    (used : regValue p0Sites s.basis ∈ TagPack1542.used7) :
    run prefixParity m s =
      CheckpointSignLoan.flip signHost (prefixParityValue (regValue p0Sites s.basis)) s := by
  let n := regValue p0Sites s.basis
  let b := s.basis signHost
  let parity := prefixParityValue n
  have hn : n < 128 := by
    have h := Arithmetic.regValue_lt p0Sites s.basis
    have hlen : p0Sites.length = 7 := by simp [p0Sites]
    simpa only [hlen] using h
  have hUsed : n ∈ CheckpointPrefixFinite.used := checkpointPrefix_used_eq.symm ▸ used
  have bitLo (q : Wire) (hq : q < 12) :
      MeasuredCodec5.bitsOf (prefixExpand n) q = s.basis (prefixLoanPort q) := by
    rw [show n = regValue (prefixEncodedPorts.map prefixLoanPort) s.basis from
      congrArg (fun sites => regValue sites s.basis) prefixLoanEncoded_eq.symm]
    exact prefix_expand_basis prefixLoanPort s clean q hq
  have haveInput (q : Wire) (hq : q ∈ Finset.range 13) :
      CheckpointPrefixFinite.bitsOf (CheckpointPrefixFinite.initial n b) q =
        s.basis (checkpointPrefixPlace q) := by
    have hlt := Finset.mem_range.mp hq
    by_cases atSign : q = 12
    · subst q
      rw [checkpointPrefix_initial_end hn, checkpointPrefixPlace_end]
    · have hq' : q < 12 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) atSign
      rw [checkpointPrefix_initial_lo hn hq', checkpointPrefixPlace_lo hq']
      exact bitLo q hq'
  have h := run_rename_pool checkpointPrefixPlace (Finset.range 13)
    (fun i hi j hj eq => congrArg Fin.val
      (checkpointPrefixPlace_inj ⟨i, Finset.mem_range.mp hi⟩ ⟨j, Finset.mem_range.mp hj⟩ eq))
    CheckpointPrefixFinite.bracket checkpointPrefix_support m
    ⟨s.phase, CheckpointPrefixFinite.bitsOf (CheckpointPrefixFinite.initial n b)⟩ s rfl haveInput
  rw [CheckpointPrefixFinite.checked_phase_and_basis n hUsed b s.phase m,
    checkpointPrefix_program] at h
  refine State.extensionality (run prefixParity m s)
    (CheckpointSignLoan.flip signHost parity s) h.1 ?_
  funext q
  by_cases inside : q ∈ (Finset.range 13).image checkpointPrefixPlace
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp inside
    have hlt := Finset.mem_range.mp hi
    have result := h.2 i hi
    change (run prefixParity m s).basis (checkpointPrefixPlace i) =
      CheckpointPrefixFinite.bitsOf
        (CheckpointPrefixFinite.initial n (b ^^ CheckpointPrefixFinite.parity n)) i at result
    rw [checkpointPrefix_parity] at result
    by_cases atSign : i = 12
    · subst i
      rw [checkpointPrefix_initial_end hn, checkpointPrefixPlace_end] at result
      simpa only [CheckpointSignLoan.flip, writeBit, Function.update_self] using result
    · have hSmall : i < 12 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) atSign
      have hOff : checkpointPrefixPlace i ≠ signHost := by
        intro eq
        exact atSign (congrArg Fin.val (checkpointPrefixPlace_inj ⟨i, hlt⟩
          ⟨12, by decide⟩ (eq.trans checkpointPrefixPlace_end.symm)))
      rw [CheckpointSignLoan.flip_off _ _ hOff]
      rw [checkpointPrefixPlace_lo hSmall]
      rw [checkpointPrefix_initial_lo hn hSmall, checkpointPrefixPlace_lo hSmall] at result
      exact result.trans (bitLo i hSmall)
  · have hOff : q ≠ signHost := by
      intro eq
      apply inside
      exact Finset.mem_image.mpr ⟨12, by decide, checkpointPrefixPlace_end.trans eq.symm⟩
    rw [CheckpointSignLoan.flip_off _ _ hOff, ← checkpointPrefix_program]
    exact run_rename_pool_outside _ _ _ checkpointPrefix_support m s q inside
end ECDSAAdd.Entrant.StairPacket.WindowFieldCosts
end

open ECDSAAdd.Entrant.OddStockLockstep (v_in_used7)
open ECDSAAdd.Entrant.OddStockLockstep (v_safe_canon)
open ECDSAAdd.Entrant.OddStockLockstep (hlab_p0_1542)

namespace ECDSAAdd.Entrant.OddStockLockstep

open ECDSAAdd Arithmetic MappedCompressed
open StairPacket StairField2V3Seg

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem reverse_prefix_used (x : Nat) (record : State) (hwin : StairField2V3Win.WinT x record) :
    regValue WindowFieldCosts.p0Sites (pullIn record).basis ∈ TagPack1542.used7 := by
  obtain ⟨s1, _, _, _, _, _, cl, cn, _, _, _, _, pay⟩ := hwin
  let x10 := regValue ((List.range 10).map FourScratchWindow.label) s1.basis
  have hx10_lt : x10 < 1024 := by
    simpa [x10] using Arithmetic.regValue_lt ((List.range 10).map FourScratchWindow.label) s1.basis
  have hbit10 : ∀ q : Nat, q < 12 → (FourScratchWindow.pull s1).basis q = (MeasuredCodec5.bitsOf x10) q := by
    intro q hq
    by_cases h10 : q < 10
    · have hlen10 : ((List.range 10).map FourScratchWindow.label).length = 10 := by simp
      have hb := Arithmetic.regValue_bit ((List.range 10).map FourScratchWindow.label) q 0 s1.basis (by rw [hlen10]; exact h10)
      rw [List.getD_eq_getElem _ _ (by rw [hlen10]; exact h10), List.getElem_map, List.getElem_range] at hb
      change (s1.basis (FourScratchWindow.label q)).toNat = x10 / 2 ^ q % 2 at hb
      simp only [MeasuredCodec5.bitsOf, Nat.testBit_eq_decide_div_mod_eq, ← hb, FourScratchWindow.pull]
      cases s1.basis (FourScratchWindow.label q) <;> simp
    · have hhi : (MeasuredCodec5.bitsOf x10) q = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx10_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ q)))
      rw [hhi]
      have : q = 10 ∨ q = 11 := by omega
      rcases this with rfl | rfl
      · exact cl.2.2.1
      · exact cl.2.2.2
  have hx5 : x10.testBit 5 = false := (hbit10 5 (by decide)).symm.trans cl.1
  have hx9 : x10.testBit 9 = false := (hbit10 9 (by decide)).symm.trans cl.2.1
  have hx_can : Prefix1590Codec.codeOf (MeasuredCodec5.bitsOf x10) ∈ Prefix1590Codec.canonicalCodes := by
    have hcongr : Prefix1590Codec.codeOf (MeasuredCodec5.bitsOf x10) =
        Prefix1590Codec.codeOf (FourScratchWindow.pull s1).basis := by
      simp only [Prefix1590Codec.codeOf]
      rw [hbit10 0 (by decide), hbit10 1 (by decide), hbit10 2 (by decide), hbit10 3 (by decide),
          hbit10 4 (by decide), hbit10 6 (by decide), hbit10 7 (by decide), hbit10 8 (by decide)]
    rw [hcongr, FourScratchWindow.code_compat s1]
    exact cn
  have hfin := v_in_used7 ⟨x10, hx10_lt⟩ hx5 hx9 hx_can
  have hsafe := v_safe_canon ⟨x10, hx10_lt⟩ hx5 hx9 hx_can
  have hsim := MeasuredCodec5.run_sim FourScratchPrefix.V [] false x10
  rw [MeasuredCodec5.sim_safe _ _ hsafe] at hsim
  have hrun_v : ∀ q < 12, (run FourScratchWindow.prefixProgram [] s1).basis (FourScratchWindow.label q) =
      (MeasuredCodec5.bitRun FourScratchPrefix.V x10).testBit q := by
    intro q hq
    rw [FourScratchWindow.prefixProgram, (FourScratchWindow.mapped_run FourScratchPrefix.V FourScratchPrefix.support.1 s1 []).2 q hq]
    have hloc := Arithmetic.run_local_increment FourScratchPrefix.V (FourScratchWindow.pull s1)
      ⟨false, MeasuredCodec5.bitsOf x10⟩ [] (fun r hr => hbit10 r (Finset.mem_range.mp (FourScratchPrefix.support.1 hr)))
    by_cases hmem : q ∈ wires FourScratchPrefix.V
    · rw [hloc.2 q hmem, hsim]; rfl
    · rw [run_preserves_outside _ _ _ _ hmem, hbit10 q hq]
      change (⟨false, MeasuredCodec5.bitsOf x10⟩ : State).basis q = _
      rw [← run_preserves_outside FourScratchPrefix.V [] ⟨false, MeasuredCodec5.bitsOf x10⟩ q hmem, hsim]; rfl
  have hval_eq : regValue WindowFieldCosts.p0Sites (pullIn record).basis =
      (([1, 2, 3, 4, 6, 7, 8] : List Nat).zipIdx).foldl
        (fun acc p => if (MeasuredCodec5.bitRun FourScratchPrefix.V x10).testBit p.1 then acc + 2 ^ p.2 else acc) 0 := by
    have hbit_i : ∀ i : Fin 7,
        (pullIn record).basis (Prefix1590.payload0 ⟨i.val + 1, by omega⟩) =
        (MeasuredCodec5.bitRun FourScratchPrefix.V x10).testBit (([1, 2, 3, 4, 6, 7, 8] : List Nat)[i.val]'(by simp)) := by
      intro i
      rw [pay ⟨i.val + 1, by omega⟩ (Nat.succ_ne_zero _), hlab_p0_1542 i]
      exact hrun_v _ (by fin_cases i <;> decide)
    have hlist : WindowFieldCosts.p0Sites =
        [ Prefix1590.payload0 ⟨1, by decide⟩, Prefix1590.payload0 ⟨2, by decide⟩,
          Prefix1590.payload0 ⟨3, by decide⟩, Prefix1590.payload0 ⟨4, by decide⟩,
          Prefix1590.payload0 ⟨5, by decide⟩, Prefix1590.payload0 ⟨6, by decide⟩,
          Prefix1590.payload0 ⟨7, by decide⟩ ] := rfl
    rw [hlist]
    simp only [regValue, List.foldr_cons, List.foldr_nil]
    rw [hbit_i ⟨0, by decide⟩, hbit_i ⟨1, by decide⟩, hbit_i ⟨2, by decide⟩,
        hbit_i ⟨3, by decide⟩, hbit_i ⟨4, by decide⟩, hbit_i ⟨5, by decide⟩,
        hbit_i ⟨6, by decide⟩]
    have hfold : ∀ (idxs : List Nat) (f : Nat → Bool) (acc k : Nat),
        (idxs.zipIdx k).foldl (fun a p => if f p.1 = true then a + 2 ^ p.2 else a) acc =
        acc + 2 ^ k * List.foldr (fun idx a => (if f idx = true then 1 else 0) + 2 * a) 0 idxs := by
      intro idxs; induction idxs with
      | nil => intro f acc k; simp
      | cons idx idxs ih =>
        intro f acc k
        simp only [List.zipIdx_cons, List.foldl_cons, List.foldr_cons, ih]
        cases f idx <;> simp [Nat.pow_succ] <;> ring
    have h := hfold [1, 2, 3, 4, 6, 7, 8] (MeasuredCodec5.bitRun FourScratchPrefix.V x10).testBit 0 0
    simpa [List.foldr_cons, List.foldr_nil] using h.symm
  rw [hval_eq]
  exact List.contains_iff_mem.mp hfin

theorem reverse_prefix_parity (x : Nat) (record : State) (hwin : StairField2V3Win.WinT x record) :
    WindowFieldCosts.prefixParityValue (regValue WindowFieldCosts.p0Sites (pullIn record).basis) =
      TraceParity5.xorRange 5 (TraceParity5.rawS x) := by
  obtain ⟨s, c, origin, X, Y, ref, clean, canon, ctx, trace, frame, agree, payload⟩ := hwin
  have same : regValue WindowFieldCosts.p0Sites (pullIn record).basis =
      regValue WindowFieldCosts.p0Sites (run FourScratchWindow.prefixProgram [] s).basis := by
    apply regValue_congr
    intro q hq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    exact payload ⟨i.val + 1, by omega⟩ (Nat.succ_ne_zero i.val)
  rw [same, WindowFieldCosts.prefixParityValue_correct s clean canon]
  have traced := StairField2V3LastRecXPar.cut_packet c origin ctx X Y ref frame x trace 0 (by decide)
  simp only [Nat.mul_zero, Nat.zero_add] at traced
  refine Eq.trans ?_ traced
  apply TraceParity5.xorRange_congr
  intro i hi
  exact (agree ⟨i, hi⟩).symm

end ECDSAAdd.Entrant.OddStockLockstep

namespace ECDSAAdd.Entrant.Point1541
open ECDSAAdd Arithmetic MappedCompressed Secp256k1
open StairPacket StairConcreteAssembly StairPhysicalLayout
open StairOuterPlacement
section
attribute [local irreducible] run measurementCount wires

open CheckpointSignLoan (flip_off)
open StairOuterPlacement (outerPlace)

def packedPrefixSites : List Wire := WindowFieldCosts.p0Sites.map outerPlace
def physicalPast (b : Nat) : List Wire := (pastPayload b).map outerPlace

def compactDatum (b : Nat) (s : State) : Bool :=
  TraceParity5.parity ((physicalPast b).map s.basis) ^^
    WindowFieldCosts.prefixParityValue (regValue packedPrefixSites s.basis)

def prefixPool : Finset Wire :=
  insert WindowFieldCosts.signHost ((List.range 12).map WindowFieldCosts.prefixLoanPort).toFinset

theorem prefixPool_support : wires WindowFieldCosts.prefixParity ⊆ prefixPool := by
  decide +kernel

theorem prefixPool_injective (q : Wire) (hq : q ∈ prefixPool)
    (w : Wire) (hw : w ∈ prefixPool) (eq : outerPlace q = outerPlace w) : q = w := by
  have table : ∀ q ∈ prefixPool, ∀ w ∈ prefixPool,
      StairPlaceFast.outerPlaceB q = StairPlaceFast.outerPlaceB w → q = w := by decide +kernel
  rw [StairPlaceFast.outerPlace_eqB, StairPlaceFast.outerPlace_eqB] at eq
  exact table q hq w hw eq

theorem sign_outer : outerPlace WindowFieldCosts.signHost = sign := by
  rw [StairPlaceFast.outerPlace_eqB]
  decide +kernel

theorem sign_in_prefix : WindowFieldCosts.signHost ∈ prefixPool := by
  exact Finset.mem_insert_self _ _

theorem regValue_on_pull (sites : List Wire) (s : State) :
    regValue sites (pullState outerPlace s).basis = regValue (sites.map outerPlace) s.basis :=
  selRegMap outerPlace sites _ _ (fun _ _ => rfl)

theorem rename_flip (f : Wire → Wire) (pool : Finset Wire)
    (inj : ∀ a ∈ pool, ∀ b ∈ pool, f a = f b → a = b)
    (p : Program) (support : wires p ⊆ pool) (src : Wire) (mem : src ∈ pool)
    (m : List Bool) (s : State) (bit : Bool)
    (step : run p m (pullState f s) = CheckpointSignLoan.flip src bit (pullState f s)) :
    run (renameProgram f p) m s = CheckpointSignLoan.flip (f src) bit s := by
  have ran := run_rename_pool f pool inj p support m (pullState f s) s rfl (fun _ _ => rfl)
  rw [step] at ran
  apply State.extensionality
  · exact ran.1
  · funext q
    by_cases inside : q ∈ pool.image f
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp inside
      have out := ran.2 w hw
      by_cases h : w = src
      · subst w
        simpa only [CheckpointSignLoan.flip, pullState, writeBit, Function.update_self] using out
      · have away : f w ≠ f src := fun eq => h (inj w hw src mem eq)
        rw [flip_off _ _ away]
        exact out.trans (flip_off _ _ h _ _)
    · have away : q ≠ f src := fun eq => inside (Finset.mem_image.mpr ⟨src, mem, eq.symm⟩)
      rw [flip_off _ _ away]
      exact run_rename_pool_outside f pool p support m s q inside

theorem physicalPrefix_run (s : State) (m : List Bool)
    (clean : ∀ i ∈ [0, 5, 9, 10, 11], s.basis (outerPlace (compactPort i)) = false)
    (used : regValue packedPrefixSites s.basis ∈ TagPack1542.used7) :
    run (tail WindowFieldCosts.prefixParity) m s =
      CheckpointSignLoan.flip sign (WindowFieldCosts.prefixParityValue (regValue packedPrefixSites s.basis)) s := by
  let bit := WindowFieldCosts.prefixParityValue (regValue packedPrefixSites s.basis)
  have code : regValue WindowFieldCosts.p0Sites (pullState outerPlace s).basis =
      regValue packedPrefixSites s.basis := regValue_on_pull WindowFieldCosts.p0Sites s
  have step : run WindowFieldCosts.prefixParity m (pullState outerPlace s) =
      CheckpointSignLoan.flip WindowFieldCosts.signHost bit (pullState outerPlace s) := by
    have clean' : ∀ i ∈ [0, 5, 9, 10, 11],
        (pullState outerPlace s).basis (WindowFieldCosts.prefixLoanPort i) = false := by
      intro i hi
      have ports : compactPort i = WindowFieldCosts.prefixLoanPort i := by
        simp only [compactPort, WindowFieldCosts.prefixLoanPort, WindowFieldCosts.prefixLoanSites,
          List.map_cons, List.map_nil, List.getD_eq_getElem?_getD]
      exact (congrArg (fun q => s.basis (outerPlace q)) ports.symm).trans (clean i hi)
    have used' : regValue WindowFieldCosts.p0Sites (pullState outerPlace s).basis ∈ TagPack1542.used7 :=
      code.symm ▸ used
    exact (WindowFieldCosts.prefixParity_run (pullState outerPlace s) m clean' used').trans
      (congrArg (fun n => CheckpointSignLoan.flip WindowFieldCosts.signHost
        (WindowFieldCosts.prefixParityValue n) (pullState outerPlace s)) code)
  have ran := rename_flip outerPlace prefixPool prefixPool_injective WindowFieldCosts.prefixParity
    prefixPool_support WindowFieldCosts.signHost sign_in_prefix m s bit step
  exact ran.trans (congrArg (fun q => CheckpointSignLoan.flip q bit s) sign_outer)

theorem compactBracket_shape (b : Nat) : compactBracket b =
    tail WindowFieldCosts.prefixParity ++ CheckpointSignLoan.into sign (physicalPast b) := by
  have inside : compactBracket b = tail (WindowFieldCosts.prefixParity ++ xorSign (pastPayload b)) := by
    simp only [compactBracket, WindowFieldCosts.prefixParity, List.append_assoc]
    all_goals rfl
  rw [inside, tail_append]
  apply congrArg (tail WindowFieldCosts.prefixParity ++ ·)
  simp only [tail, xorSign, CheckpointSignLoan.into, physicalPast, renameProgram, List.map_map,
    Function.comp_def, renameInstr, show outerPlace (base 510) = sign from sign_outer]

theorem parity_eq (xs : List Bool) : CheckpointSignLoan.xorBits xs = TraceParity5.parity xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [CheckpointSignLoan.xorBits, TraceParity5.parity, ih]

theorem compactBracket_run (b : Nat) (s : State) (m : List Bool)
    (clean : ∀ i ∈ [0, 5, 9, 10, 11], s.basis (outerPlace (compactPort i)) = false)
    (used : regValue packedPrefixSites s.basis ∈ TagPack1542.used7)
    (away : sign ∉ physicalPast b) :
    run (compactBracket b) m s = CheckpointSignLoan.flip sign (compactDatum b s) s := by
  let bit := WindowFieldCosts.prefixParityValue (regValue packedPrefixSites s.basis)
  have stable : (physicalPast b).map (CheckpointSignLoan.flip sign bit s).basis = (physicalPast b).map s.basis := by
    apply List.map_congr_left
    intro q hq
    exact flip_off sign q (fun e => away (e ▸ hq)) bit s
  rw [compactBracket_shape, run_append, physicalPrefix_run s _ clean used,
    CheckpointSignLoan.run_into _ _ away]
  change CheckpointSignLoan.flip sign
    (CheckpointSignLoan.xorBits ((physicalPast b).map (CheckpointSignLoan.flip sign bit s).basis))
    (CheckpointSignLoan.flip sign bit s) =
    CheckpointSignLoan.flip sign (TraceParity5.parity ((physicalPast b).map s.basis) ^^ bit) s
  rw [stable, parity_eq, CheckpointSignLoan.flip_flip, Bool.xor_comm bit]

def scratchPorts : List Wire := [0, 5, 9, 10, 11].map (outerPlace ∘ compactPort)

def bracketRead (b : Nat) : List Wire :=
  scratchPorts ++ packedPrefixSites ++ physicalPast b

theorem regValue_congr_list (qs : List Wire) (s t : State)
    (same : ∀ q ∈ qs, s.basis q = t.basis q) : regValue qs s.basis = regValue qs t.basis := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change (if s.basis q then 1 else 0) + 2 * regValue qs s.basis =
      (if t.basis q then 1 else 0) + 2 * regValue qs t.basis
    rw [same q List.mem_cons_self, ih (fun a ha => same a (List.mem_cons_of_mem _ ha))]

structure BracketInput (b : Nat) (s : State) : Prop where
  clean : ∀ i ∈ [0, 5, 9, 10, 11], s.basis (outerPlace (compactPort i)) = false
  code : regValue packedPrefixSites s.basis ∈ TagPack1542.used7
  parity : s.basis sign = compactDatum b s

theorem bracketReads_congr (b : Nat) (s t : State)
    (same : ∀ q ∈ bracketRead b, t.basis q = s.basis q) (ready : BracketInput b s) :
    (∀ i ∈ [0, 5, 9, 10, 11], t.basis (outerPlace (compactPort i)) = false) ∧
      regValue packedPrefixSites t.basis ∈ TagPack1542.used7 ∧ compactDatum b t = compactDatum b s := by
  have code : regValue packedPrefixSites t.basis = regValue packedPrefixSites s.basis :=
    regValue_congr_list _ _ _ (fun q hq => same q (List.mem_append_left _ (List.mem_append_right _ hq)))
  have past : (physicalPast b).map t.basis = (physicalPast b).map s.basis :=
    List.map_congr_left (fun q hq => same q (List.mem_append_right _ hq))
  refine ⟨fun i hi => ?_, code.symm ▸ ready.code, by rw [compactDatum, compactDatum, code, past]⟩
  have mem : outerPlace (compactPort i) ∈ scratchPorts := List.mem_map.mpr ⟨i, hi, rfl⟩
  exact (same _ (List.mem_append_left _ (List.mem_append_left _ mem))).trans (ready.clean i hi)

theorem flip_on_placement (holder q : Wire) (hflag : q ≠ flag) (hh : q ≠ holder)
    (s : State) (v : Bool) :
    CheckpointSignLoan.flip q v (placeState holder s) = placeState holder (CheckpointSignLoan.flip q v s) := by
  let p := Equiv.swap flag holder
  have fixed : p q = q := Equiv.swap_apply_of_ne_of_ne hflag hh
  apply State.extensionality
  · rfl
  funext w
  change writeBit (fun a => s.basis (p a)) q (s.basis (p q) ^^ v) w =
    writeBit s.basis q (s.basis q ^^ v) (p w)
  by_cases hw : w = q
  · subst w
    rw [fixed]
    simp only [writeBit, Function.update_self]
  · have hp : p w ≠ q := fun eq => hw (p.injective (eq.trans fixed.symm))
    simp only [writeBit, Function.update_of_ne hw, Function.update_of_ne hp]

theorem erased_eq_flip (b : Nat) (s : State) (ready : BracketInput b s) :
    ParityEven.put s sign false = CheckpointSignLoan.flip sign (compactDatum b s) s := by
  simp only [ParityEven.put, CheckpointSignLoan.flip, ← ready.parity, Bool.xor_self]

theorem put_off_sign (s : State) (q : Wire) (hq : q ≠ sign) :
    (ParityEven.put s sign false).basis q = s.basis q := by
  simp only [ParityEven.put, writeBit, Function.update_of_ne hq]

theorem put_at_sign (s : State) : (ParityEven.put s sign false).basis sign = false :=
  by simp only [ParityEven.put, writeBit, Function.update_self]

theorem bracket_placed (b : Nat) (holder : Wire) (hflag : sign ≠ flag) (hh : sign ≠ holder)
    (s u : State) (m : List Bool) (ready : BracketInput b s)
    (away : sign ∉ physicalPast b)
    (place : ∀ q ∈ bracketRead b, q ≠ flag ∧ q ≠ holder)
    (same : ∀ q ∈ bracketRead b, u.basis q = s.basis q) :
    run (compactBracket b) m (placeState holder u) =
      placeState holder (CheckpointSignLoan.flip sign (compactDatum b s) u) := by
  have atPorts : ∀ q ∈ bracketRead b, (placeState holder u).basis q = s.basis q := by
    intro q hq
    obtain ⟨nf, nh⟩ := place q hq
    change u.basis ((Equiv.swap flag holder) q) = s.basis q
    rw [Equiv.swap_apply_of_ne_of_ne nf nh]
    exact same q hq
  obtain ⟨clean, code, datum⟩ := bracketReads_congr b s _ atPorts ready
  rw [compactBracket_run b _ m clean code away, datum, flip_on_placement _ _ hflag hh]

theorem toSign_run (b : Nat) (holder : Wire) (hf : flag ≠ sign) (hh : flag ≠ holder)
    (hs : sign ≠ holder) (s : State) (m : List Bool)
    (ready : BracketInput b s) (loan : s.basis holder = false)
    (away : sign ∉ physicalPast b)
    (place : ∀ q ∈ bracketRead b, q ≠ flag ∧ q ≠ holder) :
    run (toSign holder b) m (placeState holder s) = signCleared s := by
  rw [toSign, run_append, bracket_placed b holder hf.symm hs s s _ ready away place (fun _ _ => rfl),
    ← erased_eq_flip b s ready]
  exact move_run flag holder sign hh hf hs.symm _
    ((put_off_sign s holder hs.symm).trans loan) (put_at_sign s) _

theorem fromSign_run (b : Nat) (holder : Wire) (hf : flag ≠ sign) (hh : flag ≠ holder)
    (hs : sign ≠ holder) (s : State) (m : List Bool)
    (ready : BracketInput b s) (loan : s.basis holder = false)
    (away : sign ∉ physicalPast b)
    (place : ∀ q ∈ bracketRead b, q ≠ flag ∧ q ≠ holder)
    (preserve : ∀ q ∈ bracketRead b, q ≠ sign) :
    run (fromSign holder b) m (signCleared s) = placeState holder s := by
  rw [fromSign, run_append]
  change run (compactBracket b) _
    (run (move sign holder) _ (placeState sign (ParityEven.put s sign false))) = _
  have moved (tape : List Bool) : run (move sign holder) tape (placeState sign (ParityEven.put s sign false)) =
      placeState holder (ParityEven.put s sign false) :=
    move_run flag sign holder hf hh hs _ (put_at_sign s) ((put_off_sign s holder hs.symm).trans loan) tape
  rw [moved,
    bracket_placed b holder hf.symm hs s _ _ ready away place (fun q hq => put_off_sign _ _ (preserve q hq)),
    erased_eq_flip b s ready, CheckpointSignLoan.round_trip _ _ _ _ rfl]

theorem put_sign_run (p : Program) (away : sign ∉ wires p)
    (s : State) (m : List Bool) :
    run p m (ParityEven.put s sign false) = ParityEven.put (run p m s) sign false := by
  have localRun := run_measured_locality p (wires p) (fun _ h => h)
    (ParityEven.put s sign false) s m rfl
    (fun q hq => put_off_sign s q (fun h => away (h ▸ hq)))
  apply State.extensionality
  · exact localRun.1
  · funext q
    by_cases h : q = sign
    · subst q
      rw [run_preserves_outside _ _ _ _ away, put_at_sign, put_at_sign]
    · rw [put_off_sign _ _ h]
      by_cases used : q ∈ wires p
      · exact localRun.2 q used
      · rw [run_preserves_outside _ _ _ _ used, put_off_sign _ _ h,
          run_preserves_outside _ _ _ _ used]

def nominalMultiplyGroup (row : Row) : Program :=
  tail (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false
    row.deficit row.packet row.count)

def nominalMultiplySegment (row : Row) : Program :=
  tail (StairSchedule.reverseSegment checkpointPrimitives row.previous row.next
    (startFor row.previous) (startFor row.next))

theorem held_signCleared_run (p : Program) (s : State) (m : List Bool)
    (away : sign ∉ wires p) :
    run (held sign p) m (signCleared s) = signCleared (run p m s) := by
  unfold signCleared
  rw [held_run, put_sign_run p away]

/-- The literal reverse row restores the stock checkpoint sign across its nominal
reverse walk. The cut tape follows from the separate nominal-to-cut theorem. -/
theorem multiplyRow_nominal (row : Row) (s : State) (m : List Bool)
    (signAway : sign ∉ wires (nominalMultiplyGroup row))
    (groupReady : ∀ tape, let g := run (nominalMultiplyGroup row) tape s
      BracketInput row.next g ∧ g.basis transition = false)
    (exitReady : ∀ head rest,
      let e := run (nominalMultiplySegment row) rest (run (nominalMultiplyGroup row) head s)
      BracketInput row.previous e ∧ e.basis transition = false)
    (reads : ∀ b ∈ [row.next, row.previous], ∀ q ∈ bracketRead b,
      q ≠ flag ∧ q ≠ transition ∧ q ≠ sign) :
    ∃ tape, run (multiplyRow row) m (signCleared s) = signCleared
      (run (nominalMultiplyGroup row ++ nominalMultiplySegment row) tape s) := by
  let head := m.take (measurementCount (rowGroup false row))
  let rest := m.drop (measurementCount (rowGroup false row))
  let first := rest.take (measurementCount (fromSign transition row.next))
  let middle := rest.drop (measurementCount (fromSign transition row.next))
  let segment := middle.take (measurementCount (held transition (nominalMultiplySegment row)))
  let last := middle.drop (measurementCount (held transition (nominalMultiplySegment row)))
  have next := reads row.next (by simp)
  have prev := reads row.previous (by simp)
  have noSign (b : Nat) (hb : b ∈ [row.next, row.previous]) : sign ∉ physicalPast b := by
    intro h
    exact (reads b hb sign (List.mem_append_right _ h)).2.2 rfl
  have g := groupReady head
  have e := exitReady head segment
  have h1 := held_signCleared_run (nominalMultiplyGroup row) s head signAway
  have h2 := fromSign_run row.next transition (by decide) (by decide) (by decide) _ first g.1 g.2
    (noSign _ (by simp)) (fun q h => ⟨(next q h).1, (next q h).2.1⟩) (fun q h => (next q h).2.2)
  have h3 := held_run (nominalMultiplySegment row) transition
    (run (nominalMultiplyGroup row) head s) segment
  have h4 := toSign_run row.previous transition (by decide) (by decide) (by decide) _ last e.1 e.2
    (noSign _ (by simp)) (fun q h => ⟨(prev q h).1, (prev q h).2.1⟩)
  refine ⟨WindowFieldJourney.joinTapes (nominalMultiplyGroup row) head segment, ?_⟩
  rw [WindowFieldJourney.joined]
  calc
    run (multiplyRow row) m (signCleared s) =
        run (toSign transition row.previous) last
          (run (held transition (nominalMultiplySegment row)) segment
            (run (fromSign transition row.next) first (run (rowGroup false row) head (signCleared s)))) := by
      simp only [multiplyRow, List.append_assoc, run_append, head, rest, first, middle, segment, last,
        nominalMultiplySegment]
    _ = _ := by
      change run (toSign transition row.previous) last
        (run (held transition (nominalMultiplySegment row)) segment
          (run (fromSign transition row.next) first
            (run (held sign (nominalMultiplyGroup row)) head (signCleared s)))) = _
      rw [h1, h2, h3, h4]

end
end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.Forward1541Tape

open ECDSAAdd Arithmetic MappedCompressed StairPacket StairOuterPlacement
open CodecBitSliceVerify (get Cols)
open WindowFieldParity (parity)

theorem bankParity_value (bank : StockArchiveBanks.Bank) (s : State) (cs : Cols) (row : Nat)
    (read : ∀ i : Fin 16, s.basis (StockArchiveBanks.siteAt bank i) = (get cs i).testBit row) :
    TraceParity5.parity ((List.finRange 16).map (fun i => s.basis (StockArchiveBanks.siteAt bank i))) =
      (parity cs).testBit row := by
  rw [parity, ← WindowFieldParity.reduce]
  congr 1
  conv_rhs => rw [← List.map_coe_finRange_eq_range, List.map_map]
  exact List.map_congr_left (fun i _ => read i)

/-- The stock codec already proves that the encoded and native banks have the same parity. -/
theorem archive_match_paired {d x rows} {a b s : State}
    (paired : StockArchiveBanks.Paired d x a b rows)
    (view : ∀ bank i, s.basis (kernelPlace (StockArchiveBanks.siteAt bank i)) =
      a.basis (StockArchiveBanks.siteAt bank i)) : ArchiveParityMatch s b := by
  intro bank
  have bits : (List.finRange 16).map (fun i => s.basis (kernelPlace (StockArchiveBanks.siteAt bank i))) =
      (List.finRange 16).map (fun i => a.basis (StockArchiveBanks.siteAt bank i)) :=
    List.map_congr_left (fun i _ => view bank i)
  rw [bits, bankParity_value _ _ _ _ (paired.custom bank), bankParity_value _ _ _ _ (paired.stock bank),
    WindowFieldParity.matchedParity]

end ECDSAAdd.Entrant.Forward1541Tape

namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic MappedCompressed StairPacket StairPhysicalLayout
open StairOuterPlacement StairField2V3Seg Forward1541Tape

section ArchiveParity

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def bankWires (bank : StockArchiveBanks.Bank) : List Wire :=
  (List.finRange 16).map (StockArchiveBanks.siteAt bank)

def bankWiresInOrder : List Wire := (List.finRange 22).flatMap bankWires

def inBank (q : Wire) : Bool := (StairLoan.maskOf bankWiresInOrder).testBit q

theorem inBank_eq (q : Wire) : inBank q = true ↔ q ∈ StockArchiveBanks.archives := by
  simp only [inBank, StairLoan.testBit_maskOf, decide_eq_true_eq, bankWiresInOrder, bankWires]
  constructor
  · intro hit
    obtain ⟨bank, _, used⟩ := List.mem_flatMap.mp hit
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp used
    exact StockArchiveBanks.mem bank i
  · intro hit
    obtain ⟨bank, i, rfl⟩ := StockArchiveBanks.bank_rep q hit
    exact List.mem_flatMap.mpr ⟨bank, List.mem_finRange bank,
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩

theorem pastBanks (b : Nat) (hb : b ∈ budgets) :
    (pastPayload b).filter inBank = bankWiresInOrder := by
  simp only [budgets, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem parity_append_list (a b : List Bool) :
    TraceParity5.parity (a ++ b) = (TraceParity5.parity a ^^ TraceParity5.parity b) := by
  induction a with
  | nil => simp only [List.nil_append, TraceParity5.parity, Bool.false_xor]
  | cons q a ih => simp only [List.cons_append, TraceParity5.parity, ih, Bool.xor_assoc]

theorem parity_perm_list {a b : List Bool} (ordered : a.Perm b) :
    TraceParity5.parity a = TraceParity5.parity b := by
  induction ordered with
  | nil => rfl
  | cons _ _ ih => rw [TraceParity5.parity, TraceParity5.parity, ih]
  | swap a b t => simp only [TraceParity5.parity, ← Bool.xor_assoc, Bool.xor_comm a b]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem parity_bankList (banks : List StockArchiveBanks.Bank) (a s : State)
    (par : ArchiveParityMatch s a) :
    TraceParity5.parity ((banks.flatMap bankWires).map (s.basis ∘ outerPlace)) =
      TraceParity5.parity ((banks.flatMap bankWires).map (pullIn a).basis) := by
  induction banks with
  | nil => rfl
  | cons bank banks ih =>
    have read : ∀ i : Fin 16,
        fieldPlace (StockArchiveBanks.siteAt bank i) = StockArchiveBanks.siteAt bank i :=
      ExteriorPorts.fieldFix bank
    have one : TraceParity5.parity ((bankWires bank).map (s.basis ∘ outerPlace)) =
        TraceParity5.parity ((bankWires bank).map (pullIn a).basis) := by
      simpa only [bankWires, List.map_map, Function.comp_def, outerPlace, pullIn, read] using par bank
    rw [List.flatMap_cons, List.map_append, List.map_append, parity_append_list, parity_append_list, one, ih]

/-- Complete encoded banks contribute their stock parity. Other past wires agree individually. -/
theorem parity_past (b : Nat) (hb : b ∈ budgets) (s a : State)
    (par : ArchiveParityMatch s a)
    (view : ∀ q ∈ pastPayload b, q ∉ StockArchiveBanks.archives →
      s.basis (outerPlace q) = (pullIn a).basis q) :
    TraceParity5.parity ((physicalPast b).map s.basis) =
      TraceParity5.parity ((pastPayload b).map (pullIn a).basis) := by
  change TraceParity5.parity (((pastPayload b).map outerPlace).map s.basis) = _
  rw [List.map_map]
  have perm := List.filter_append_perm inBank (pastPayload b)
  rw [← parity_perm_list (perm.map (s.basis ∘ outerPlace)),
    ← parity_perm_list (perm.map (pullIn a).basis), pastBanks b hb,
    List.map_append, List.map_append, parity_append_list, parity_append_list]
  have rest : ((pastPayload b).filter (fun q => !(inBank q))).map (s.basis ∘ outerPlace) =
      ((pastPayload b).filter (fun q => !(inBank q))).map (pullIn a).basis := by
    apply List.map_congr_left
    intro q hq
    obtain ⟨used, away⟩ := List.mem_filter.mp hq
    exact view q used (fun h => by simp only [(inBank_eq q).mpr h, Bool.not_true, Bool.false_eq_true] at away)
  rw [bankWiresInOrder, parity_bankList _ a s par, rest]

end ArchiveParity

end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.CheckpointSign

open Arithmetic MappedCompressed Secp256k1
open StairPhysicalLayout StairField2V3Seg StairField2V3ExitPlanR
open StairField2V3Unpack StairBridgeDomain StairOuterPlacement

theorem geometry (B : Nat) (row : B ∈ budgets) :
    base 510 ∈ futurePayload B ∧
      (restLetters B).idxOf (base 510) = B - 2 ∧ B - 2 < (restLetters B).length ∧
      base 510 ∉ StairCodec.reg (physicalLayout B).A (StairCodec.bitWidth B) := by
  simp only [budgets, List.mem_cons, List.not_mem_nil, or_false] at row
  rcases row with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem cmp_sign (x B : Nat) (row : B ∈ budgets) :
    cmpBits B x (base 510) = realSign x p (startFor B) := by
  obtain ⟨_, index, bound, notLength⟩ := geometry B row
  dsimp only [cmpBits]
  rw [StairField2V3Codec.registerBasis_not_mem _ _ _ notLength, Bool.or_false]
  simp only [StairCodec.registerBasis, index, bound, if_true]
  exact word_sign _ _ _ (compactF_lt _ _ _)

theorem stored_sign (x B : Nat) (row : B ∈ budgets) (a b : BasisState)
    (frame : CvX x B a b) : a (fieldPlace (base 510)) = realSign x p (startFor B) := by
  obtain ⟨_, _, bits⟩ := frame
  exact (bits _ (geometry B row).1).2.trans (cmp_sign x B row)

end ECDSAAdd.Entrant.CheckpointSign

namespace ECDSAAdd.Entrant.SelectorHistory

open Arithmetic MappedCompressed Secp256k1
open StairField2V3Seg StairBridgeDomain StairPhysicalLayout

def priorBits (n : Nat) : List Wire :=
  (List.range' 8 (8 * n)).map (fun i => OB5.sig 511 (NewHistory5.payloadWire base i))

theorem prior_parity (n c x : Nat) (bound : n < 102) (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) (trace : TraceOK x origin)
    (X Y : Fp) (record actual : State)
    (frame : Rolling1588.CutFrame c origin X Y (pullState (OB5.sig 511) record))
    (agree : ∀ q ∈ priorBits n, actual.basis q = record.basis q) :
    TraceParity5.parity ((priorBits n).map actual.basis) =
      TraceParity5.xorRange n (fun j => TraceParity5.xorRange 5
        (fun i => TraceParity5.rawS x (5 * (j + 1) + i))) := by
  simp only [priorBits, List.range'_eq_map_range, List.map_map, Function.comp_def,
    TraceParity5.parity_range]
  rw [Nat.mul_comm 8 n, TraceParity5.xorRange_group]
  apply TraceParity5.xorRange_congr
  intro j hj
  refine Eq.trans ?_ (StairField2V3LastRecXPar.cut_packet c origin ctx X Y record frame x trace
    (j + 1) (by omega))
  apply TraceParity5.xorRange_congr
  intro i hi
  have index : 8 + (8 * j + i) = 8 * (j + 1) + i := by omega
  rw [index]
  apply agree
  exact List.mem_map.mpr ⟨8 * (j + 1) + i,
    List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩

theorem sign_eq_raw (x count : Nat) (bound : count ≤ 512) :
    realSign x p count = TraceParity5.xorRange count (TraceParity5.rawS x) := by
  let start := SkywalkRails.encode false false (x : Int) (p : Int)
  have initial : TraceParity5.smallSign start = false := by
    simp [start, TraceParity5.smallSign_encode, SkywalkRails.signed, SkywalkRails.neg]
  have primeOdd : (SkywalkNat.init x p).v % 2 = 1 := by
    change p % 2 = 1
    norm_num [p]
  have sign := TraceParity5.trace_telescope count false false (SkywalkNat.init x p)
    p_prime.pos primeOdd
  change TraceParity5.swapParity (SkywalkTrace.trace count start) =
    (TraceParity5.smallSign start ^^ TraceParity5.smallSign (SkywalkTrace.next^[count] start)) at sign
  rw [initial, Bool.false_xor] at sign
  have same (r : SkywalkRails.State) : checkpointSign r = TraceParity5.smallSign r := by
    cases hg : r.g <;> simp [checkpointSign, TraceParity5.smallSign, hg]
  rw [realSign, same, realRails, ← sign]
  have indexed := TraceParity5.swapParity_index (SkywalkTrace.trace count start) (false, false)
  rw [SkywalkTrace.trace_length] at indexed
  refine indexed.symm.trans ?_
  apply TraceParity5.xorRange_congr
  intro i hi
  change ((SkywalkTrace.trace count start).getD i (false, false)).2 =
    ((SkywalkTrace.trace 512 start).getD i (false, false)).2
  rw [SkywalkTrace.trace_getD_code count start i hi,
    SkywalkTrace.trace_getD_code 512 start i (by omega)]

theorem sign_from_packets (x n : Nat) (bound : n < 102) (prefixBit : Bool)
    (prefixOK : prefixBit = TraceParity5.xorRange 5 (TraceParity5.rawS x)) :
    realSign x p ((n + 1) * 5) =
      (prefixBit ^^ TraceParity5.xorRange n (fun j => TraceParity5.xorRange 5
        (fun i => TraceParity5.rawS x (5 * (j + 1) + i)))) := by
  rw [sign_eq_raw x _ (by omega), StairField2V3LastRecX.split_first, prefixOK]

end ECDSAAdd.Entrant.SelectorHistory

namespace ECDSAAdd.Entrant.Point1541
open ECDSAAdd Arithmetic MappedCompressed Secp256k1
open StairPacket StairConcreteAssembly StairPhysicalLayout
section
attribute [local irreducible] run measurementCount wires

section ReverseFrameAdmission

open ECDSAAdd Arithmetic MappedCompressed Secp256k1 StairPacket StairPhysicalLayout
open StairField2V3LastRecX StairField2V3RecScratch StairField2V3Seg
open StairField2V3Delta StairField2V3Replay StairField2V3Couple StairOuterPlacement OddStockLockstep SelectorHistory StairField2V3ExitPlanR

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def completePackets (b : Nat) : Nat := startFor b / 5 - 1

def unrelated (b : Nat) : List Wire :=
  futurePayload b ++ ryWires ++ E ++ (List.finRange 8).map Prefix1590.payload0

theorem completedTable :
    budgets.all (fun b =>
      let blocked := StairLoan.maskOf (unrelated b)
      (priorBits (completePackets b)).all (fun q => !(blocked.testBit q))) = true := by
  decide +kernel

theorem oldHistory (b : Nat) (hb : b ∈ budgets) (q : Wire)
    (hq : q ∈ priorBits (completePackets b)) : q ∉ futurePayload b ∧ q ∉ ryWires ∧ Off q := by
  have clean := List.all_eq_true.mp (List.all_eq_true.mp completedTable b hb) q hq
  rw [StairLoan.testBit_maskOf] at clean
  have miss : q ∉ unrelated b := by simpa using clean
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun hp => miss (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp)))
  · exact fun hp => miss (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp)))
  · exact fun hp => miss (List.mem_append_left _ (List.mem_append_right _ hp))
  · intro i same
    have hit : q ∈ (List.finRange 8).map Prefix1590.payload0 :=
      List.mem_map.mpr ⟨i, List.mem_finRange i, same.symm⟩
    exact miss (List.mem_append_right _ hit)

theorem deltaAway (b : Nat) (q : Wire) (hq : q ∉ futurePayload b) :
    fieldPlace q ∉ Δv b := by
  intro used
  simp only [Δv, List.mem_toFinset, List.mem_map] at used
  obtain ⟨r, hr, equal⟩ := used
  have same := congrArg fieldPlaceInv equal
  simp only [inv_fieldPlace] at same
  exact hq (same ▸ hr)

def cleanLogical : List Wire := 1046 :: [0, 5, 9, 10, 11].map compactPort

theorem cleanReadTable :
    ∀ q ∈ cleanLogical, q ∉ ryWires ∧ Off q ∧ ZeroClass (OB5.sig 511 q) ∧
      OB5.sig 511 (OB5.sig 511 q) = q ∧ ∀ b ∈ budgets, q ∉ futurePayload b := by
  unfold Off
  decide +kernel

theorem cleanLogical_at (b c x : Nat) (hb : b ∈ budgets) (a std record : State)
    (odd : OddRel P1Life.oddWord P1Life.oddWord a std)
    (frame : FrameAt x c record) (agree : AgreeOutside (Δv b) std record)
    (q : Wire) (hq : q ∈ cleanLogical) : (pullIn a).basis q = false := by
  obtain ⟨noRail, off, cls, inv, noFuture⟩ := cleanReadTable q hq
  obtain ⟨origin, X, Y, model, ctx, _, _, hframe, matchFrame⟩ := frame
  have z := frame_zero c origin ctx X Y _ hframe (OB5.sig 511 q) cls
  change model.basis (OB5.sig 511 (OB5.sig 511 q)) = false at z
  rw [inv] at z
  exact ((pullIn_agreeRY odd.1).2 q noRail).trans
    ((agree.2 _ (deltaAway b q (noFuture b hb))).trans ((matchFrame q off).trans z))

def prefixCodeAt (x : Nat) (s : State) : Prop :=
  regValue packedPrefixSites s.basis ∈ TagPack1542.used7 ∧
    WindowFieldCosts.prefixParityValue (regValue packedPrefixSites s.basis) =
      TraceParity5.xorRange 5 (TraceParity5.rawS x)

theorem prefixCode_run (p : Program) (s : State) (m : List Bool) (x : Nat)
    (free : ∀ q ∈ packedPrefixSites, q ∉ wires p) (before : prefixCodeAt x s) :
    prefixCodeAt x (run p m s) := by
  have same := regValue_congr_list packedPrefixSites (run p m s) s
    (fun q hq => run_preserves_outside p m s q (free q hq))
  simpa only [prefixCodeAt, same] using before

theorem bracketDomain (q : Wire) (lo : 16 ≤ q) (hi : q < 2330) :
    fieldPlace q ∈ StairSemanticFinal.callerDomain := by
  have hq := ExteriorCaller.callerDomain_of_range lo hi
  exact StairSemanticFinal.preserves_paritySwap _
    (StairSemanticFinal.preserves_hostSwap _ (StairSemanticFinal.preserves_borrow _ hq))

theorem readRange : budgets.all (fun b =>
    (cleanLogical ++ (base 510 :: priorBits (completePackets b))).all
      (fun q => decide (16 ≤ q ∧ q < 2330))) = true := by
  decide +kernel

theorem codeRange : WindowFieldCosts.p0Sites.all
    (fun q => decide (16 ≤ q ∧ q < 2330)) = true := by
  decide +kernel

theorem bankOff_head : ∀ q ∈ base 510 :: cleanLogical,
    q ∉ StockArchiveBanks.archives := by decide +kernel

theorem bankOff_code : ∀ q ∈ WindowFieldCosts.p0Sites,
    q ∉ StockArchiveBanks.archives := by decide +kernel

theorem bankOff_field (q : Wire) (away : q ∉ StockArchiveBanks.archives) :
    fieldPlace q ∉ StockArchiveBanks.archives := by
  intro used
  obtain ⟨b, i, eq⟩ := StockArchiveBanks.bank_rep _ used
  have same : q = StockArchiveBanks.siteAt b i := ExteriorPorts.fieldEquiv.injective
    (eq.symm.trans (ExteriorPorts.fieldFix b i).symm)
  exact away (same.symm ▸ StockArchiveBanks.mem b i)

theorem prefixAway : budgets.all (fun b => WindowFieldCosts.p0Sites.all
    (fun q => !ryWires.contains q && !(futurePayload b).contains q)) = true := by
  decide +kernel

theorem prefixCode_from_window (b x : Nat) (hb : b ∈ budgets)
    (a std record phys : State) (odd : OddRel P1Life.oddWord P1Life.oddWord a std)
    (agree : AgreeOutside (Δv b) std record) (hwin : StairField2V3Win.WinT x record)
    (placed : ∀ q ∈ WindowFieldCosts.p0Sites,
      phys.basis (outerPlace q) = (pullIn a).basis q) : prefixCodeAt x phys := by
  have placedCode : regValue packedPrefixSites phys.basis =
      regValue WindowFieldCosts.p0Sites (pullIn a).basis := by
    change regValue (WindowFieldCosts.p0Sites.map outerPlace) phys.basis = _
    rw [← regValue_on_pull WindowFieldCosts.p0Sites phys]
    apply regValue_congr_list
    intro q hq
    exact placed q hq
  have code : regValue WindowFieldCosts.p0Sites (pullIn a).basis =
      regValue WindowFieldCosts.p0Sites (pullIn record).basis := by
    apply regValue_congr_list
    intro q hq
    have away := List.all_eq_true.mp (List.all_eq_true.mp prefixAway b hb) q hq
    simp only [Bool.and_eq_true] at away
    exact ((pullIn_agreeRY odd.1).2 q (by simpa using away.1)).trans
      (agree.2 _ (deltaAway b q (by simpa using away.2)))
  rw [prefixCodeAt, placedCode, code]
  exact ⟨reverse_prefix_used x record hwin, reverse_prefix_parity x record hwin⟩

theorem prefixCode_placed (b x : Nat) (hb : b ∈ budgets) (a std record phys : State)
    (odd : OddRel P1Life.oddWord P1Life.oddWord a std)
    (agree : AgreeOutside (Δv b) std record) (hwin : StairField2V3Win.WinT x record)
    (placed : Forward1541Tape.PlacedMatch phys a) : prefixCodeAt x phys := by
  apply prefixCode_from_window b x hb a std record phys odd agree hwin
  intro q hq
  have bounds := of_decide_eq_true (List.all_eq_true.mp codeRange q hq)
  exact (placed.2 _ (bracketDomain q bounds.1 bounds.2) (bankOff_field q (bankOff_code q hq))).symm

/-- Admission at either end of a reverse transition. The only carried code is the
packet-zero word. The old cut frame supplies the packed sign and all six clean wires. -/
theorem bracketInput_from_frame (b c x : Nat) (hb : b ∈ budgets) (a std record phys : State)
    (odd : OddRel P1Life.oddWord P1Life.oddWord a std)
    (cv : CvX x b std.basis record.basis)
    (frame : FrameAt x c record) (agree : AgreeOutside (Δv b) std record)
    (headView : ∀ q ∈ base 510 :: cleanLogical, phys.basis (outerPlace q) = (pullIn a).basis q)
    (pastView : ∀ q ∈ pastPayload b, q ∉ StockArchiveBanks.archives →
      phys.basis (outerPlace q) = (pullIn a).basis q)
    (par : Forward1541Tape.ArchiveParityMatch phys a)
    (code : prefixCodeAt x phys) : BracketInput b phys ∧ phys.basis transition = false := by
  have clear (q : Wire) (hq : q ∈ cleanLogical) : phys.basis (outerPlace q) = false :=
    (headView q (List.mem_cons_of_mem _ hq)).trans (cleanLogical_at b c x hb a std record odd frame agree q hq)
  have prefixReady (i : Wire) (hi : i ∈ [0, 5, 9, 10, 11]) :
      phys.basis (outerPlace (compactPort i)) = false :=
    clear _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
  have transitionReady : phys.basis transition = false := by
    have eq : outerPlace 1046 = transition := by rw [StairPlaceFast.outerPlace_eqB]; decide +kernel
    rw [← eq]
    exact clear _ List.mem_cons_self
  refine ⟨⟨prefixReady, code.1, ?_⟩, transitionReady⟩
  obtain ⟨origin, X, Y, model, ctx, _, trace, hframe, matchFrame⟩ := frame
  let n := completePackets b
  have progress : n < 102 ∧ (n + 1) * 5 = startFor b := by
    simp only [budgets, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hpar := prior_parity n c x progress.1 origin ctx trace X Y model model hframe (fun _ _ => rfl)
  have hbits : (priorBits n).map (pullIn a).basis = (priorBits n).map model.basis := by
    apply List.map_congr_left
    intro q hq
    obtain ⟨hFuture, hRails, hOff⟩ := oldHistory b hb q hq
    exact ((pullIn_agreeRY odd.1).2 q hRails).trans
      ((agree.2 _ (deltaAway b q hFuture)).trans (matchFrame q hOff))
  have hpast := parity_past b hb phys a par pastView
  change _ = TraceParity5.parity ((priorBits n).map (pullIn a).basis) at hpast
  rw [hbits] at hpast
  have stored := headView (base 510) List.mem_cons_self
  rw [show outerPlace (base 510) = sign from sign_outer] at stored
  have agreeRails := (pullIn_agreeRY odd.1).2 (base 510) (by decide +kernel)
  have signData := CheckpointSign.stored_sign x b hb std.basis record.basis cv
  have raw := sign_from_packets x n progress.1 _ code.2
  rw [progress.2, ← hpar] at raw
  exact stored.trans (agreeRails.trans (signData.trans (raw.trans (by
    rw [compactDatum, hpast, Bool.xor_comm]))))

theorem bracketInput_placed (b c x : Nat) (hb : b ∈ budgets) (a std record phys : State)
    (odd : OddRel P1Life.oddWord P1Life.oddWord a std)
    (cv : CvX x b std.basis record.basis)
    (frame : FrameAt x c record) (agree : AgreeOutside (Δv b) std record)
    (placed : Forward1541Tape.PlacedMatch phys a) (par : Forward1541Tape.ArchiveParityMatch phys a)
    (code : prefixCodeAt x phys) :
    BracketInput b phys ∧ phys.basis transition = false := by
  have read (q : Wire) (used : q ∈ cleanLogical ++ (base 510 :: priorBits (completePackets b)))
      (off : q ∉ StockArchiveBanks.archives) : phys.basis (outerPlace q) = (pullIn a).basis q := by
    have bounds := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp readRange b hb) q used)
    exact (placed.2 _ (bracketDomain q bounds.1 bounds.2) (bankOff_field q off)).symm
  refine bracketInput_from_frame b c x hb a std record phys odd cv frame agree ?_ ?_ par code
  · intro q hq
    apply read q _ (bankOff_head q hq)
    rcases List.mem_cons.mp hq with rfl | inClean
    · exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_left _ inClean
  · intro q hq off
    exact read q (List.mem_append_right _ (List.mem_cons_of_mem _ hq)) off

end ReverseFrameAdmission

end
end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.Point1541
open ECDSAAdd Arithmetic StairPacket StairConcreteAssembly StairPhysicalLayout

section
attribute [local irreducible] run measurementCount wires

theorem row_sign_commute (p : Program) (hs : sign ∉ wires p)
    (s : State) (m : List Bool) :
    run p m (ParityEven.put s sign false) = ParityEven.put (run p m s) sign false := by
  have localRun := run_measured_locality p (wires p) (fun _ h => h)
    (ParityEven.put s sign false) s m rfl (fun q hq => by
      have hne : q ≠ sign := fun he => hs (he ▸ hq)
      simp [ParityEven.put, writeBit, Function.update_of_ne hne])
  apply State.extensionality
  · exact localRun.1
  · funext q
    by_cases eq : q = sign
    · subst q
      rw [run_preserves_outside p m _ sign hs]
      simp [ParityEven.put, writeBit]
    · by_cases used : q ∈ wires p
      · simpa [ParityEven.put, writeBit, Function.update_of_ne eq] using localRun.2 q used
      · rw [run_preserves_outside p m _ q used]
        simp only [ParityEven.put, writeBit, Function.update_of_ne eq,
          run_preserves_outside p m s q used]

theorem forward_row_join (openSign walk closeSign group : Program) (s : State) (m : List Bool)
    (leave : ∀ t, run openSign t (signCleared s) = placeState transition s)
    (arrive : ∀ t u, run closeSign u (placeState transition (run walk t s)) =
      signCleared (run walk t s)) (omitSign : sign ∉ wires group) :
    ∃ tape, run (openSign ++ held transition walk ++ closeSign ++ held sign group) m (signCleared s) =
      signCleared (run (walk ++ group) tape s) := by
  let tOpen := m.take (measurementCount openSign)
  let afterOpen := m.drop (measurementCount openSign)
  let tWalk := afterOpen.take (measurementCount (held transition walk))
  let afterWalk := afterOpen.drop (measurementCount (held transition walk))
  let tClose := afterWalk.take (measurementCount closeSign)
  let tGroup := afterWalk.drop (measurementCount closeSign)
  refine ⟨WindowFieldJourney.joinTapes walk tWalk tGroup, ?_⟩
  have afterGroup : run (held sign group) tGroup (signCleared (run walk tWalk s)) =
      signCleared (run group tGroup (run walk tWalk s)) := by
    unfold signCleared
    rw [held_run, row_sign_commute group omitSign]
  calc
    run (openSign ++ held transition walk ++ closeSign ++ held sign group) m (signCleared s) =
        run (held sign group) tGroup (run closeSign tClose
          (run (held transition walk) tWalk (run openSign tOpen (signCleared s)))) := by
      simp only [List.append_assoc, run_append, tOpen, afterOpen, tWalk, afterWalk, tClose, tGroup]
    _ = signCleared (run group tGroup (run walk tWalk s)) := by
      rw [leave, held_run, arrive, afterGroup]
    _ = signCleared (run (walk ++ group) (WindowFieldJourney.joinTapes walk tWalk tGroup) s) := by
      rw [WindowFieldJourney.joined]

abbrev forwardWalk (j : Row) : Program :=
  tail (StairSchedule.forwardSegment checkpointPrimitives
    j.previous j.next (startFor j.previous) (startFor j.next))

abbrev forwardGroup (j : Row) : Program :=
  tail (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542
    true j.deficit j.packet j.count)

/-- One emitted forward row, using its real bracket tapes and the original stock cut tape. -/
theorem divide_row_replay (j : Row) (cut : Program) (s : State) (m : List Bool)
    (leave : ∀ t, run (fromSign transition j.previous) t (signCleared s) = placeState transition s)
    (arrive : ∀ t u, run (toSign transition j.next) u (placeState transition (run (forwardWalk j) t s)) =
      signCleared (run (forwardWalk j) t s))
    (omitSign : sign ∉ wires (forwardGroup j))
    (project : ∀ t, ∃ u, run (forwardWalk j ++ forwardGroup j) t s = run cut u s) :
    ∃ old, run (divideRow j) m (signCleared s) = signCleared (run cut old s) := by
  obtain ⟨nominal, same⟩ := forward_row_join (fromSign transition j.previous)
    (forwardWalk j) (toSign transition j.next) (forwardGroup j) s m leave arrive omitSign
  obtain ⟨old, projected⟩ := project nominal
  exact ⟨old, same.trans (congrArg signCleared projected)⟩

end
end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.Point1541
open ECDSAAdd Arithmetic MappedCompressed StairPacket StairField2V3Seg
open StairPhysicalLayout StairOuterPlacement StairField2V3LastRecX StairField2V3Delta StairField2V3Entry
open StairField2V3ExitPlanR StairField13V3Clean
open StairConcreteAssembly OddStockLockstep Forward1541Tape StairSemanticFinal

section
attribute [local irreducible] run measurementCount wires

/-- A cut with the standard frame, actual odd rails, and physical caller placement. -/
def ForwardCut (tStd : State) (i : Nat) (s : State) : Prop :=
  ∃ a std, PlacedMatch s a ∧ ArchiveParityMatch s a ∧ ForwardStockCut tStd i a std

/-- Both selector moves at an admitted compact-sign cut, on every measurement tape. -/
def ForwardSignHandoffs : Prop :=
  ∀ b x c (s a std ref : State), b ∈ budgets → PlacedMatch s a → ArchiveParityMatch s a →
    OddRel P1Life.oddWord P1Life.oddWord a std → G x c ref → RelX x b std ref →
    s.basis transition = false ∧
    (∀ tape, run (fromSign transition b) tape (signCleared s) = placeState transition s) ∧
    (∀ tape, run (toSign transition b) tape (placeState transition s) = signCleared s)

abbrev forwardWalkRaw (j : Row) : Program :=
  StairSchedule.forwardSegment checkpointPrimitives j.previous j.next
    (startFor j.previous) (startFor j.next)

abbrev forwardGroupRaw (j : Row) : Program :=
  OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true j.deficit j.packet j.count

abbrev forwardCutRaw (j : Row) : Program :=
  PackCutOdd.cutRowOdd j.previous j.next (startFor j.previous) (startFor j.next)
    j.deficit j.packet (j.count - 1)

/-- The native bank bits also remain fixed across a stock row. -/
def NativeArchiveStateSame (initial final : State) : Prop :=
  ∀ q ∈ StockArchiveBanks.archives, final.basis q = initial.basis q

theorem forwardFinish
    {tStd : State} (j : Row) (i : Nat)
    (cutDomain : wires (forwardCutRaw j) ⊆ callerDomain)
    (cutClear : ExteriorPorts.Clear (forwardCutRaw j))
    (walk : ∀ a std tape, ForwardStockCut tStd i a std → ∃ std',
      ForwardStockCut tStd (i + 1) (run (liftF (forwardWalkRaw j)) tape a) std')
    (group : ∀ a std tape, ForwardStockCut tStd (i + 1) a std → ∃ std',
      ForwardStockCut tStd (i + 2) (run (liftF (forwardGroupRaw j)) tape a) std')
    (s a std : State) (same : PlacedMatch s a) (parity : ArchiveParityMatch s a)
    (ready : ForwardStockCut tStd i a std) (nominal old : List Bool)
    (eq : run (liftF (forwardWalkRaw j ++ forwardGroupRaw j)) nominal a =
      run (liftF (forwardCutRaw j)) old a) :
    let finish := run (tail (forwardCutRaw j)) old s
    ∃ a' std', PlacedMatch finish a' ∧ ArchiveParityMatch finish a' ∧
      ForwardStockCut tStd (i + 2) a' std' ∧ NativeArchiveStateSame a a' ∧ ArchiveStateSame s finish := by
  let before := nominal.take (measurementCount (liftF (forwardWalkRaw j)))
  let after := nominal.drop (measurementCount (liftF (forwardWalkRaw j)))
  obtain ⟨stdWalk, reachedWalk⟩ := walk a std before ready
  obtain ⟨stdEnd, reachedEnd⟩ := group _ _ after reachedWalk
  have cutEnd : ForwardStockCut tStd (i + 2) (run (liftF (forwardCutRaw j)) old a) stdEnd := by
    rw [← eq, liftF_append, run_append]
    exact reachedEnd
  have native : NativeArchiveStateSame a (run (liftF (forwardCutRaw j)) old a) := by
    intro q inArchive
    apply run_preserves_outside
    intro used
    exact (Finset.mem_sdiff.mp (liftF_domain _ cutDomain cutClear used)).2
      (List.mem_toFinset.mpr inArchive)
  exact ⟨_, stdEnd, tail_match_run _ cutDomain cutClear old s a same,
    archive_match_tail _ cutDomain cutClear old s a parity, cutEnd, native,
    archive_state_tail _ cutDomain cutClear old s⟩

theorem forwardStockStep
    {tStd : State} (j : Row) (i : Nat)
    (cutDomain : wires (forwardCutRaw j) ⊆ callerDomain)
    (cutClear : ExteriorPorts.Clear (forwardCutRaw j))
    (walk : ∀ a std tape, ForwardStockCut tStd i a std → ∃ std',
      ForwardStockCut tStd (i + 1) (run (liftF (forwardWalkRaw j)) tape a) std')
    (group : ∀ a std tape, ForwardStockCut tStd (i + 1) a std → ∃ std',
      ForwardStockCut tStd (i + 2) (run (liftF (forwardGroupRaw j)) tape a) std')
    (expand : ∀ a std old, ForwardStockCut tStd i a std → ∃ nominal,
      run (liftF (forwardCutRaw j)) old a = run (liftF (forwardWalkRaw j ++ forwardGroupRaw j)) nominal a)
    (s a std : State) (same : PlacedMatch s a) (parity : ArchiveParityMatch s a)
    (atCut : ForwardStockCut tStd i a std) (old : List Bool) :
    let finish := run (tail (forwardCutRaw j)) old s
    ∃ a' std', PlacedMatch finish a' ∧ ArchiveParityMatch finish a' ∧
      ForwardStockCut tStd (i + 2) a' std' ∧ NativeArchiveStateSame a a' ∧ ArchiveStateSame s finish := by
  obtain ⟨nominal, eq⟩ := expand a std old atCut
  exact forwardFinish j i cutDomain cutClear walk group s a std same parity atCut nominal old eq.symm

theorem forwardStep
    {tStd : State} (F : EntryFrame tStd) (j : Row) (i : Nat) (handoff : ForwardSignHandoffs)
    (beforeB : j.previous ∈ budgets) (afterB : j.next ∈ budgets)
    (beforeIdx : (i, j.previous, j.packet) ∈
      [(4, 87, 85), (5, 62, 85), (6, 62, 90), (7, 47, 90), (8, 47, 93),
        (9, 32, 93), (10, 32, 96), (11, 22, 96), (12, 22, 98), (13, 12, 98)])
    (afterIdx : (i + 1, j.next, j.packet) ∈
      [(4, 87, 85), (5, 62, 85), (6, 62, 90), (7, 47, 90), (8, 47, 93),
        (9, 32, 93), (10, 32, 96), (11, 22, 96), (12, 22, 98), (13, 12, 98)])
    (walkDomain : wires (forwardWalkRaw j) ⊆ callerDomain)
    (groupDomain : wires (forwardGroupRaw j) ⊆ callerDomain)
    (cutDomain : wires (forwardCutRaw j) ⊆ callerDomain)
    (walkClear : ExteriorPorts.Clear (forwardWalkRaw j))
    (groupClear : ExteriorPorts.Clear (forwardGroupRaw j))
    (cutClear : ExteriorPorts.Clear (forwardCutRaw j))
    (awayFromHost : sign ∉ wires (forwardGroup j))
    (walk : ∀ a std tape, ForwardStockCut tStd i a std → ∃ std',
      ForwardStockCut tStd (i + 1) (run (liftF (forwardWalkRaw j)) tape a) std')
    (group : ∀ a std tape, ForwardStockCut tStd (i + 1) a std → ∃ std',
      ForwardStockCut tStd (i + 2) (run (liftF (forwardGroupRaw j)) tape a) std')
    (projection : ∀ a std tape, ForwardStockCut tStd i a std → ∃ old,
      run (liftF (forwardWalkRaw j ++ forwardGroupRaw j)) tape a =
        run (liftF (forwardCutRaw j)) old a)
    (s : State) (ready : ForwardCut tStd i s) (fresh : List Bool) :
    ∃ old, run (divideRow j) fresh (signCleared s) = signCleared (run (tail (forwardCutRaw j)) old s) ∧
      ForwardCut tStd (i + 2) (run (tail (forwardCutRaw j)) old s) ∧
      ArchiveStateSame s (run (tail (forwardCutRaw j)) old s) := by
  obtain ⟨a, std, placed, archived, atCut⟩ := ready
  obtain ⟨u, rfl⟩ := atCut.1
  obtain ⟨ref, frame, related⟩ := forwardStockFrames F _ _ _ beforeIdx u
  have leave := (handoff _ _ _ s a _ ref beforeB placed archived atCut.2 frame related).2.1
  have arrive (t m : List Bool) :
      run (toSign transition j.next) m (placeState transition (run (forwardWalk j) t s)) =
        signCleared (run (forwardWalk j) t s) := by
    obtain ⟨std', cut'⟩ := walk a _ t atCut
    have placed' := tail_match_run (forwardWalkRaw j) walkDomain walkClear t s a placed
    have archived' := archive_match_tail (forwardWalkRaw j) walkDomain walkClear t s a archived
    obtain ⟨u', rfl⟩ := cut'.1
    obtain ⟨ref', frame', related'⟩ := forwardStockFrames F _ _ _ afterIdx u'
    exact (handoff _ _ _ _ _ _ ref' afterB placed' archived' cut'.2 frame' related').2.2 m
  obtain ⟨nominal, ran⟩ := forward_row_join (fromSign transition j.previous) (forwardWalk j)
    (toSign transition j.next) (forwardGroup j) s fresh leave arrive awayFromHost
  obtain ⟨old, eq⟩ := projection a _ nominal atCut
  obtain ⟨aEnd, stdEnd, placedEnd, parEnd, cutEnd, _, saved⟩ :=
    forwardFinish j i cutDomain cutClear walk group s a _ placed archived atCut nominal old eq
  have domain : wires (forwardWalkRaw j ++ forwardGroupRaw j) ⊆ callerDomain := by
    rw [wires_append]
    exact Finset.union_subset walkDomain groupDomain
  have clear := ExteriorPorts.both walkClear groupClear
  have projected := place_tape_eq _ _ (liftF_domain _ domain clear) (liftF_domain _ cutDomain cutClear)
    nominal old s a placed eq
  rw [← tail_eq, ← tail_eq, Six505.rename_append] at projected
  exact ⟨old, ran.trans (congrArg signCleared projected), ⟨aEnd, stdEnd, placedEnd, parEnd, cutEnd⟩, saved⟩

end
end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.Point1541
open ECDSAAdd Arithmetic MappedCompressed StairPacket StairField2V3Seg
open StairPhysicalLayout StairOuterPlacement StairField2V3LastRecX StairField2V3Delta
open StairField2V3Entry StairField2V3EntryPlanR StairLoanField7Transport StairField2V3Couple StairField2V3Replay
open StairConcreteAssembly OddStockLockstep Forward1541Tape StairSemanticFinal
open StairField13V3 StairField13V3Clean

section
attribute [local irreducible] run measurementCount wires

def RowReplay (tStd : State) (i j : Nat) (stock cand : Program) : Prop :=
  ∀ s, ForwardCut tStd i s → ∀ fresh, ∃ old,
    run cand fresh (signCleared s) = signCleared (run stock old s) ∧
    ForwardCut tStd j (run stock old s) ∧ ArchiveStateSame s (run stock old s)

theorem rowReplay_append {tStd : State} {i j k : Nat} {S T P Q : Program}
    (left : RowReplay tStd i j S P) (right : RowReplay tStd j k T Q) :
    RowReplay tStd i k (S ++ T) (P ++ Q) := by
  intro s ready fresh
  obtain ⟨oldP, eqP, after, bankP⟩ := left s ready (fresh.take (measurementCount P))
  obtain ⟨oldQ, eqQ, finish, bankQ⟩ := right _ after (fresh.drop (measurementCount P))
  refine ⟨WindowFieldJourney.joinTapes S oldP oldQ, ?_⟩
  rw [run_append, eqP, eqQ, WindowFieldJourney.joined]
  exact ⟨rfl, finish, fun q hq => (bankQ q hq).trans (bankP q hq)⟩

/-- Preserve the forward cut on every stock tape, and keep both archive encodings. -/
def StockRowReplay (tStd : State) (i j : Nat) (stock : Program) : Prop :=
  ∀ s a std, PlacedMatch s a → ArchiveParityMatch s a → ForwardStockCut tStd i a std →
    ∀ tape, let finish := run stock tape s
    ∃ a' std', PlacedMatch finish a' ∧ ArchiveParityMatch finish a' ∧ ForwardStockCut tStd j a' std' ∧
      NativeArchiveStateSame a a' ∧ ArchiveStateSame s finish

theorem stockRowReplay_append {tStd : State} {i j k : Nat} {S T : Program}
    (before : StockRowReplay tStd i j S) (after : StockRowReplay tStd j k T) :
    StockRowReplay tStd i k (S ++ T) := by
  intro s a std placed parity ready tape
  obtain ⟨amid, stdmid, placeMid, parityMid, cutMid, nativeP, archiveP⟩ :=
    before s a std placed parity ready (tape.take (measurementCount S))
  obtain ⟨out, ref, placeEnd, parityEnd, cutEnd, nativeQ, archiveQ⟩ :=
    after _ amid stdmid placeMid parityMid cutMid (tape.drop (measurementCount S))
  simp only [run_append]
  exact ⟨out, ref, placeEnd, parityEnd, cutEnd,
    fun q hq => (nativeQ q hq).trans (nativeP q hq),
    fun q hq => (archiveQ q hq).trans (archiveP q hq)⟩

abbrev divRow1 : Row := ⟨87, 62, 14, 85, 5⟩

theorem divRow1_replay {tStd : State} (F : EntryFrame tStd) (handoff : ForwardSignHandoffs) :
    RowReplay tStd 4 6 (tail (forwardCutRaw divRow1)) (divideRow divRow1) ∧
    StockRowReplay tStd 4 6 (tail (forwardCutRaw divRow1)) := by
  have walkDom : wires (forwardWalkRaw divRow1) ⊆ callerDomain :=
    StairSemanticFinal.fseg_caller 87 62 (by decide) (by decide) (by decide) (by decide)
  have groupDom : wires (forwardGroupRaw divRow1) ⊆ callerDomain :=
    OddFullPass.P1LifeLoan.hostedGroup_wires_sub_1542 true 14 85 5 (by decide) (by decide)
  have cutSub : (forwardCutRaw divRow1).Sublist (forwardWalkRaw divRow1 ++ forwardGroupRaw divRow1) :=
    PackCutOdd.row_subOdd 87 62 425 450 14 85 4
      (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp1_1542
  have parentDom : wires (forwardWalkRaw divRow1 ++ forwardGroupRaw divRow1) ⊆ callerDomain := by
    rw [wires_append]
    exact Finset.union_subset walkDom groupDom
  have cutDom : wires (forwardCutRaw divRow1) ⊆ callerDomain :=
    fun q hq => parentDom (PackCutSub.wires_sub cutSub q hq)
  have walkClear : ExteriorPorts.Clear (forwardWalkRaw divRow1) := ExteriorPorts.forward425
  have groupClear : ExteriorPorts.Clear (forwardGroupRaw divRow1) :=
    ExteriorPorts.groups1542 true 14 85 5 (by decide) (by decide) (by decide)
      (List.all_eq_true.mp (by decide +kernel))
  have cutClear : ExteriorPorts.Clear (forwardCutRaw divRow1) :=
    fun q archive used => ExteriorPorts.both walkClear groupClear q archive (PackCutSub.wires_sub cutSub q used)
  have awayFromHost : sign ∉ wires (forwardGroup divRow1) := by
    intro hit
    have facts := Forward1541Support.nominalSites ⟨87, 62, 425, 450, 14, 85, 4⟩ (by simp [Forward1541Support.rows])
    exact (facts.2 sign hit).1 rfl
  have walk (a std : State) (m : List Bool) (ready : ForwardStockCut tStd 4 a std) :
      ∃ std', ForwardStockCut tStd 5 (run (liftF (forwardWalkRaw divRow1)) m a) std' :=
    ⟨_, forwardStockWalk 4 (by decide) _ e4_L
      (disjoint_ryWires_liftF forward425_notRY) a std m ready⟩
  have group (a std : State) (m : List Bool) (ready : ForwardStockCut tStd 5 a std) :
      ∃ std', ForwardStockCut tStd 6 (run (liftF (forwardGroupRaw divRow1)) m a) std' := by
    have pin (u : List Bool) : ∃ ref, FrameAt F.x 85 ref ∧
        AgreeOutside (Δv 62) (run (cut eps 5) u tStd) ref := by
      obtain ⟨ref, h, hrel⟩ := forwardStockFrames F 5 62 85 (by decide) u
      exact ⟨ref, h.1, hrel.1⟩
    have step := forwardStockGroup F 5 62 13 85 5 (by decide) e5_L
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp) (Or.inr (by simp)) pin a std m ready
    refine ⟨run (grpL StairConcrete.bestLoans 13 85 5) m std, ?_⟩
    simpa only [forwardGroupRaw, liftF, ExteriorPorts.placedShape] using step
  constructor
  · exact forwardStep F divRow1 4 handoff (by decide) (by decide) (by decide) (by decide)
      walkDom groupDom cutDom walkClear groupClear cutClear awayFromHost walk group (fun a std m ready => by
        obtain ⟨u, rfl⟩ := ready.1
        exact oddRowRestore1 F u a ready.2.1 m)
  · exact forwardStockStep divRow1 4 cutDom cutClear walk group (fun a std m ready => by
      obtain ⟨u, rfl⟩ := ready.1
      exact oddRowCut1 F u a ready.2.1 m)


abbrev divRow2 : Row := ⟨62, 47, 23, 90, 3⟩

theorem divRow2_replay {tStd : State} (F : EntryFrame tStd) (handoff : ForwardSignHandoffs) :
    RowReplay tStd 6 8 (tail (forwardCutRaw divRow2)) (divideRow divRow2) ∧
    StockRowReplay tStd 6 8 (tail (forwardCutRaw divRow2)) := by
  have walkDom : wires (forwardWalkRaw divRow2) ⊆ callerDomain :=
    StairSemanticFinal.fseg_caller 62 47 (by decide) (by decide) (by decide) (by decide)
  have groupDom : wires (forwardGroupRaw divRow2) ⊆ callerDomain :=
    OddFullPass.P1LifeLoan.hostedGroup_wires_sub_1542 true 23 90 3 (by decide) (by decide)
  have cutSub : (forwardCutRaw divRow2).Sublist (forwardWalkRaw divRow2 ++ forwardGroupRaw divRow2) :=
    PackCutOdd.row_subOdd 62 47 450 465 23 90 2
      (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp2_1542
  have parentDom : wires (forwardWalkRaw divRow2 ++ forwardGroupRaw divRow2) ⊆ callerDomain := by
    rw [wires_append]
    exact Finset.union_subset walkDom groupDom
  have cutDom : wires (forwardCutRaw divRow2) ⊆ callerDomain :=
    fun q hq => parentDom (PackCutSub.wires_sub cutSub q hq)
  have walkClear : ExteriorPorts.Clear (forwardWalkRaw divRow2) := ExteriorPorts.forward450
  have groupClear : ExteriorPorts.Clear (forwardGroupRaw divRow2) :=
    ExteriorPorts.groups1542 true 23 90 3 (by decide) (by decide) (by decide)
      (List.all_eq_true.mp (by decide +kernel))
  have cutClear : ExteriorPorts.Clear (forwardCutRaw divRow2) :=
    fun q archive used => ExteriorPorts.both walkClear groupClear q archive (PackCutSub.wires_sub cutSub q used)
  have awayFromHost : sign ∉ wires (forwardGroup divRow2) := by
    intro hit
    have facts := Forward1541Support.nominalSites ⟨62, 47, 450, 465, 23, 90, 2⟩ (by simp [Forward1541Support.rows])
    exact (facts.2 sign hit).1 rfl
  have walk (a std : State) (m : List Bool) (ready : ForwardStockCut tStd 6 a std) :
      ∃ std', ForwardStockCut tStd 7 (run (liftF (forwardWalkRaw divRow2)) m a) std' :=
    ⟨_, forwardStockWalk 6 (by decide) _ e6_L
      (disjoint_ryWires_liftF forward450_notRY) a std m ready⟩
  have group (a std : State) (m : List Bool) (ready : ForwardStockCut tStd 7 a std) :
      ∃ std', ForwardStockCut tStd 8 (run (liftF (forwardGroupRaw divRow2)) m a) std' := by
    have pin (u : List Bool) : ∃ ref, FrameAt F.x 90 ref ∧
        AgreeOutside (Δv 47) (run (cut eps 7) u tStd) ref := by
      obtain ⟨ref, h, hrel⟩ := forwardStockFrames F 7 47 90 (by decide) u
      exact ⟨ref, h.1, hrel.1⟩
    have step := forwardStockGroup F 7 47 22 90 3 (by decide) e7_L
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp) (Or.inr (by simp)) pin a std m ready
    refine ⟨run (grpL StairConcrete.bestLoans 22 90 3) m std, ?_⟩
    simpa only [forwardGroupRaw, liftF, ExteriorPorts.placedShape] using step
  constructor
  · exact forwardStep F divRow2 6 handoff (by decide) (by decide) (by decide) (by decide)
      walkDom groupDom cutDom walkClear groupClear cutClear awayFromHost walk group (fun a std m ready => by
        obtain ⟨u, rfl⟩ := ready.1
        exact oddRowRestore2 F u a ready.2.1 m)
  · exact forwardStockStep divRow2 6 cutDom cutClear walk group (fun a std m ready => by
      obtain ⟨u, rfl⟩ := ready.1
      exact oddRowCut2 F u a ready.2.1 m)


abbrev divRow3 : Row := ⟨47, 32, 31, 93, 3⟩

theorem divRow3_replay {tStd : State} (F : EntryFrame tStd) (handoff : ForwardSignHandoffs) :
    RowReplay tStd 8 10 (tail (forwardCutRaw divRow3)) (divideRow divRow3) ∧
    StockRowReplay tStd 8 10 (tail (forwardCutRaw divRow3)) := by
  have walkDom : wires (forwardWalkRaw divRow3) ⊆ callerDomain :=
    StairSemanticFinal.fseg_caller 47 32 (by decide) (by decide) (by decide) (by decide)
  have groupDom : wires (forwardGroupRaw divRow3) ⊆ callerDomain :=
    OddFullPass.P1LifeLoan.hostedGroup_wires_sub_1542 true 31 93 3 (by decide) (by decide)
  have cutSub : (forwardCutRaw divRow3).Sublist (forwardWalkRaw divRow3 ++ forwardGroupRaw divRow3) :=
    PackCutOdd.row_subOdd 47 32 465 480 31 93 2
      (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp3_1542
  have parentDom : wires (forwardWalkRaw divRow3 ++ forwardGroupRaw divRow3) ⊆ callerDomain := by
    rw [wires_append]
    exact Finset.union_subset walkDom groupDom
  have cutDom : wires (forwardCutRaw divRow3) ⊆ callerDomain :=
    fun q hq => parentDom (PackCutSub.wires_sub cutSub q hq)
  have walkClear : ExteriorPorts.Clear (forwardWalkRaw divRow3) := ExteriorPorts.forward465
  have groupClear : ExteriorPorts.Clear (forwardGroupRaw divRow3) :=
    ExteriorPorts.groups1542 true 31 93 3 (by decide) (by decide) (by decide)
      (List.all_eq_true.mp (by decide +kernel))
  have cutClear : ExteriorPorts.Clear (forwardCutRaw divRow3) :=
    fun q archive used => ExteriorPorts.both walkClear groupClear q archive (PackCutSub.wires_sub cutSub q used)
  have awayFromHost : sign ∉ wires (forwardGroup divRow3) := by
    intro hit
    have facts := Forward1541Support.nominalSites ⟨47, 32, 465, 480, 31, 93, 2⟩ (by simp [Forward1541Support.rows])
    exact (facts.2 sign hit).1 rfl
  have walk (a std : State) (m : List Bool) (ready : ForwardStockCut tStd 8 a std) :
      ∃ std', ForwardStockCut tStd 9 (run (liftF (forwardWalkRaw divRow3)) m a) std' :=
    ⟨_, forwardStockWalk 8 (by decide) _ e8_L
      (disjoint_ryWires_liftF forward465_notRY) a std m ready⟩
  have group (a std : State) (m : List Bool) (ready : ForwardStockCut tStd 9 a std) :
      ∃ std', ForwardStockCut tStd 10 (run (liftF (forwardGroupRaw divRow3)) m a) std' := by
    have pin (u : List Bool) : ∃ ref, FrameAt F.x 93 ref ∧
        AgreeOutside (Δv 32) (run (cut eps 9) u tStd) ref := by
      obtain ⟨ref, h, hrel⟩ := forwardStockFrames F 9 32 93 (by decide) u
      exact ⟨ref, h.1, hrel.1⟩
    have step := forwardStockGroup F 9 32 30 93 3 (by decide) e9_L
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp) (Or.inr (by simp)) pin a std m ready
    refine ⟨run (grpL StairConcrete.bestLoans 30 93 3) m std, ?_⟩
    simpa only [forwardGroupRaw, liftF, ExteriorPorts.placedShape] using step
  constructor
  · exact forwardStep F divRow3 8 handoff (by decide) (by decide) (by decide) (by decide)
      walkDom groupDom cutDom walkClear groupClear cutClear awayFromHost walk group (fun a std m ready => by
        obtain ⟨u, rfl⟩ := ready.1
        exact oddRowRestore3 F u a ready.2.1 m)
  · exact forwardStockStep divRow3 8 cutDom cutClear walk group (fun a std m ready => by
      obtain ⟨u, rfl⟩ := ready.1
      exact oddRowCut3 F u a ready.2.1 m)


abbrev divRow4 : Row := ⟨32, 22, 37, 96, 2⟩

theorem divRow4_replay {tStd : State} (F : EntryFrame tStd) (handoff : ForwardSignHandoffs) :
    RowReplay tStd 10 12 (tail (forwardCutRaw divRow4)) (divideRow divRow4) ∧
    StockRowReplay tStd 10 12 (tail (forwardCutRaw divRow4)) := by
  have walkDom : wires (forwardWalkRaw divRow4) ⊆ callerDomain :=
    StairSemanticFinal.fseg_caller 32 22 (by decide) (by decide) (by decide) (by decide)
  have groupDom : wires (forwardGroupRaw divRow4) ⊆ callerDomain :=
    OddFullPass.P1LifeLoan.hostedGroup_wires_sub_1542 true 37 96 2 (by decide) (by decide)
  have cutSub : (forwardCutRaw divRow4).Sublist (forwardWalkRaw divRow4 ++ forwardGroupRaw divRow4) :=
    PackCutOdd.row_subOdd 32 22 480 490 37 96 1
      (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp4_1542
  have parentDom : wires (forwardWalkRaw divRow4 ++ forwardGroupRaw divRow4) ⊆ callerDomain := by
    rw [wires_append]
    exact Finset.union_subset walkDom groupDom
  have cutDom : wires (forwardCutRaw divRow4) ⊆ callerDomain :=
    fun q hq => parentDom (PackCutSub.wires_sub cutSub q hq)
  have walkClear : ExteriorPorts.Clear (forwardWalkRaw divRow4) := ExteriorPorts.forward480
  have groupClear : ExteriorPorts.Clear (forwardGroupRaw divRow4) :=
    ExteriorPorts.groups1542 true 37 96 2 (by decide) (by decide) (by decide)
      (List.all_eq_true.mp (by decide +kernel))
  have cutClear : ExteriorPorts.Clear (forwardCutRaw divRow4) :=
    fun q archive used => ExteriorPorts.both walkClear groupClear q archive (PackCutSub.wires_sub cutSub q used)
  have awayFromHost : sign ∉ wires (forwardGroup divRow4) := by
    intro hit
    have facts := Forward1541Support.nominalSites ⟨32, 22, 480, 490, 37, 96, 1⟩ (by simp [Forward1541Support.rows])
    exact (facts.2 sign hit).1 rfl
  have walk (a std : State) (m : List Bool) (ready : ForwardStockCut tStd 10 a std) :
      ∃ std', ForwardStockCut tStd 11 (run (liftF (forwardWalkRaw divRow4)) m a) std' :=
    ⟨_, forwardStockWalk 10 (by decide) _ e10_L
      (disjoint_ryWires_liftF forward480_notRY) a std m ready⟩
  have group (a std : State) (m : List Bool) (ready : ForwardStockCut tStd 11 a std) :
      ∃ std', ForwardStockCut tStd 12 (run (liftF (forwardGroupRaw divRow4)) m a) std' := by
    have pin (u : List Bool) : ∃ ref, FrameAt F.x 96 ref ∧
        AgreeOutside (Δv 22) (run (cut eps 11) u tStd) ref := by
      obtain ⟨ref, h, hrel⟩ := forwardStockFrames F 11 22 96 (by decide) u
      exact ⟨ref, h.1, hrel.1⟩
    have step := forwardStockGroup F 11 22 36 96 2 (by decide) e11_L
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp) (Or.inr (by simp)) pin a std m ready
    refine ⟨run (grpL StairConcrete.bestLoans 36 96 2) m std, ?_⟩
    simpa only [forwardGroupRaw, liftF, ExteriorPorts.placedShape] using step
  constructor
  · exact forwardStep F divRow4 10 handoff (by decide) (by decide) (by decide) (by decide)
      walkDom groupDom cutDom walkClear groupClear cutClear awayFromHost walk group (fun a std m ready => by
        obtain ⟨u, rfl⟩ := ready.1
        exact oddRowRestore4 F u a ready.2.1 m)
  · exact forwardStockStep divRow4 10 cutDom cutClear walk group (fun a std m ready => by
      obtain ⟨u, rfl⟩ := ready.1
      exact oddRowCut4 F u a ready.2.1 m)


abbrev divRow5 : Row := ⟨22, 12, 42, 98, 2⟩

theorem divRow5_replay {tStd : State} (F : EntryFrame tStd) (handoff : ForwardSignHandoffs) :
    RowReplay tStd 12 14 (tail (forwardCutRaw divRow5)) (divideRow divRow5) ∧
    StockRowReplay tStd 12 14 (tail (forwardCutRaw divRow5)) := by
  have walkDom : wires (forwardWalkRaw divRow5) ⊆ callerDomain :=
    StairSemanticFinal.fseg_caller 22 12 (by decide) (by decide) (by decide) (by decide)
  have groupDom : wires (forwardGroupRaw divRow5) ⊆ callerDomain :=
    OddFullPass.P1LifeLoan.hostedGroup_wires_sub_1542 true 42 98 2 (by decide) (by decide)
  have cutSub : (forwardCutRaw divRow5).Sublist (forwardWalkRaw divRow5 ++ forwardGroupRaw divRow5) :=
    PackCutOdd.row_subOdd 22 12 490 500 42 98 1
      (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp5_1542
  have parentDom : wires (forwardWalkRaw divRow5 ++ forwardGroupRaw divRow5) ⊆ callerDomain := by
    rw [wires_append]
    exact Finset.union_subset walkDom groupDom
  have cutDom : wires (forwardCutRaw divRow5) ⊆ callerDomain :=
    fun q hq => parentDom (PackCutSub.wires_sub cutSub q hq)
  have walkClear : ExteriorPorts.Clear (forwardWalkRaw divRow5) := ExteriorPorts.forward490
  have groupClear : ExteriorPorts.Clear (forwardGroupRaw divRow5) :=
    ExteriorPorts.groups1542 true 42 98 2 (by decide) (by decide) (by decide)
      (List.all_eq_true.mp (by decide +kernel))
  have cutClear : ExteriorPorts.Clear (forwardCutRaw divRow5) :=
    fun q archive used => ExteriorPorts.both walkClear groupClear q archive (PackCutSub.wires_sub cutSub q used)
  have awayFromHost : sign ∉ wires (forwardGroup divRow5) := by
    intro hit
    have facts := Forward1541Support.nominalSites ⟨22, 12, 490, 500, 42, 98, 1⟩ (by simp [Forward1541Support.rows])
    exact (facts.2 sign hit).1 rfl
  have walk (a std : State) (m : List Bool) (ready : ForwardStockCut tStd 12 a std) :
      ∃ std', ForwardStockCut tStd 13 (run (liftF (forwardWalkRaw divRow5)) m a) std' :=
    ⟨_, forwardStockWalk 12 (by decide) _ e12_L
      (disjoint_ryWires_liftF forward490_notRY) a std m ready⟩
  have group (a std : State) (m : List Bool) (ready : ForwardStockCut tStd 13 a std) :
      ∃ std', ForwardStockCut tStd 14 (run (liftF (forwardGroupRaw divRow5)) m a) std' := by
    have pin (u : List Bool) : ∃ ref, FrameAt F.x 98 ref ∧
        AgreeOutside (Δv 12) (run (cut eps 13) u tStd) ref := by
      obtain ⟨ref, h, hrel⟩ := forwardStockFrames F 13 12 98 (by decide) u
      exact ⟨ref, h.1, hrel.1⟩
    have step := forwardStockGroup F 13 12 41 98 2 (by decide) (show (eps[13]'(eL 13 (by decide))).L = grpL StairConcrete.bestLoans 41 98 2 from rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp) (Or.inr (by simp)) pin a std m ready
    refine ⟨run (grpL StairConcrete.bestLoans 41 98 2) m std, ?_⟩
    simpa only [forwardGroupRaw, liftF, ExteriorPorts.placedShape] using step
  constructor
  · exact forwardStep F divRow5 12 handoff (by decide) (by decide) (by decide) (by decide)
      walkDom groupDom cutDom walkClear groupClear cutClear awayFromHost walk group (fun a std m ready => by
        obtain ⟨u, rfl⟩ := ready.1
        exact oddRowRestore5 F u a ready.2.1 m)
  · exact forwardStockStep divRow5 12 cutDom cutClear walk group (fun a std m ready => by
      obtain ⟨u, rfl⟩ := ready.1
      exact oddRowCut5 F u a ready.2.1 m)


theorem divisionRowsStock_shape :
    divisionRowsStock = tail (forwardCutRaw divRow1) ++ tail (forwardCutRaw divRow2) ++
      tail (forwardCutRaw divRow3) ++ tail (forwardCutRaw divRow4) ++ tail (forwardCutRaw divRow5) := by
  simp only [divisionRowsStock, tail, forwardCutRaw, Six505.rename_append, List.append_assoc]
  rfl

/-- The exact five forward rows, ending with the sign clear at stock cut 14. -/
theorem forwardRowsFrom4 {tStd : State} (F : EntryFrame tStd) (handoff : ForwardSignHandoffs) :
    RowReplay tStd 4 14 divisionRowsStock divisionRows := by
  have replay := rowReplay_append (divRow1_replay F handoff).1 (rowReplay_append (divRow2_replay F handoff).1
    (rowReplay_append (divRow3_replay F handoff).1 (rowReplay_append (divRow4_replay F handoff).1
      (divRow5_replay F handoff).1)))
  have emittedShape : divisionRows = divideRow divRow1 ++ divideRow divRow2 ++
      divideRow divRow3 ++ divideRow divRow4 ++ divideRow divRow5 := by
    simp only [divisionRows, rows, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [divisionRowsStock_shape, emittedShape]
  simpa only [List.append_assoc] using replay

/-- Preserve the true cut frame and both bank layouts on every stock row tape. -/
theorem forwardStockRowsFrom4 {tStd : State} (F : EntryFrame tStd) (handoff : ForwardSignHandoffs) :
    StockRowReplay tStd 4 14 divisionRowsStock := by
  rw [divisionRowsStock_shape]
  have replay := stockRowReplay_append (divRow1_replay F handoff).2
    (stockRowReplay_append (divRow2_replay F handoff).2
      (stockRowReplay_append (divRow3_replay F handoff).2
        (stockRowReplay_append (divRow4_replay F handoff).2 (divRow5_replay F handoff).2)))
  simpa only [List.append_assoc] using replay

/-- Lift the verified row chain to the actual point field once its reached cut 4 is paired. -/
theorem forward_field_step (prior : Program) (handoff : ForwardSignHandoffs)
    (anchor : ∀ b R s, Reached (prior ++ divisionFirstStock) b R s →
      ∃ tStd, EntryPre tStd ∧ ForwardCut tStd 4 s) :
    FieldStep (prior ++ divisionFirstStock) divisionRowsStock divisionRows signCleared signCleared := by
  intro b R s reach m
  obtain ⟨tStd, ⟨F⟩, frame⟩ := anchor b R s reach
  obtain ⟨old, eq, _⟩ := forwardRowsFrom4 F handoff s frame m
  exact ⟨old, eq⟩

end
end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.Point1541
open ECDSAAdd Arithmetic MappedCompressed StairPacket
open StairPhysicalLayout StairOuterPlacement StairField2V3LastRecX StairField2V3Delta
open OddStockLockstep Forward1541Tape

def bracketLogical (b : Nat) : List Wire :=
  [0, 5, 9, 10, 11].map compactPort ++ WindowFieldCosts.p0Sites ++ pastPayload b

theorem bracketRead_map (b : Nat) : bracketRead b = (bracketLogical b).map StairPlaceFast.outerPlaceB := by
  have placeEq : outerPlace = StairPlaceFast.outerPlaceB := funext StairPlaceFast.outerPlace_eqB
  simp only [bracketRead, scratchPorts, packedPrefixSites, physicalPast, bracketLogical, List.map_append,
      List.map_map, Function.comp_def, placeEq]

theorem forwardBracket_safe (b : Nat) (hb : b ∈ budgets) :
    ∀ q ∈ bracketRead b, q ≠ flag ∧ q ≠ transition ∧ q ≠ sign := by
  have safe : budgets.all (fun n => (bracketLogical n).all (fun q =>
      let w := StairPlaceFast.outerPlaceB q
      decide (w ≠ flag ∧ w ≠ transition ∧ w ≠ sign))) = true := by decide +kernel
  intro q hq
  rw [bracketRead_map] at hq
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp safe b hb) w hw)

/-- Real checkpoint frames admit both forward brackets, with matching archive XOR. -/
theorem forwardSignHandoffs : ForwardSignHandoffs := by
  intro b x c s a std ref hb same archived odd frame related
  have code := prefixCode_placed b x hb a std ref s odd related.1 frame.2.2 same
  obtain ⟨ready, zero⟩ := bracketInput_placed b c x hb a std ref s odd related.2 frame.1 related.1 same archived code
  have reads := forwardBracket_safe b hb
  have away : sign ∉ physicalPast b := fun h =>
    (reads sign (List.mem_append_right _ h)).2.2 rfl
  have placed : ∀ q ∈ bracketRead b, q ≠ flag ∧ q ≠ transition :=
    fun q hq => ⟨(reads q hq).1, (reads q hq).2.1⟩
  exact ⟨zero, fun tape => fromSign_run b transition (by decide) (by decide) (by decide)
      s tape ready zero away placed (fun q hq => (reads q hq).2.2),
    fun tape => toSign_run b transition (by decide) (by decide) (by decide)
      s tape ready zero away placed⟩

end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.OddStockLockstep

open ECDSAAdd Arithmetic RecordedQuantum Challenge MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3Couple StairField2V3Entry StairField2V3RecScratch StairField2V3ExitRec
open StairField2V3LastRecX StairField2V3EntryPlanR StairField2V3ExitPlanR
open StairField13V3 StairField13V3Clean StairOuterPlacement StairPhysicalLayout
open StairLoanExitReachX StairLoanField7Transport StairPacket

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
attribute [local irreducible] run measurementCount wires renameProgram cut

abbrev terminalEntryGroup := grpL StairConcrete.bestLoans 41 98 2

theorem terminal_entry_track {s : State} (F : EntryFrame s) :
    ∃ Q, CRel (EPreX F.x) (RowRelEn F.x 12 (R6L StairConcrete.bestLoans))
      (ES13 ++ terminalEntryGroup) Q := by
  let V := StairLoanField7RR.entryReachTransportR_best StairOpenWiring.half760 F.x
  obtain ⟨Q, h13⟩ := ern13 F.x (StairOpenWiring.entryPlans F.x) V
  exact ⟨_, crel_append h13 (sharedEn F.x 12 terminalEntryGroup
    (R5L StairConcrete.bestLoans) (away_of_sub _ _ _ entryGroupSub_best.2.2.2.2.2
      (grp_away 12 (by decide) 98 2 (by decide))))⟩

theorem terminal_entry_cut14 :
    cut eps 14 = ES13 ++ terminalEntryGroup := by
  rw [cut_succ eps 13 (eL 13 (by decide)), ecut13]
  rfl

/-- The checked division record at the last compact sign bracket. -/
theorem terminal_entry_frame14 {s : State} (F : EntryFrame s) (m : List Bool) :
    ∃ rec, G F.x 100 rec ∧ RelX F.x 12 (run (cut eps 14) m s) rec := by
  let V := StairLoanField7RR.entryReachTransportR_best StairOpenWiring.half760 F.x
  obtain ⟨Q, h14⟩ := terminal_entry_track F
  obtain ⟨_, h⟩ := h14 s s ⟨⟨F, rfl⟩, rfl⟩ m
  obtain ⟨s0, n, ⟨F0, hx⟩, recEq⟩ := V.r6 _ h.2
  refine ⟨run R6 n s0, ?_, ?_⟩
  · rw [← hx]
    exact g_R6 s0 F0 n
  · rw [terminal_entry_cut14, ← recEq]
    exact h.1

/-- After the physical last walk the standard reference is exactly at the
first uncompressed terminal packet. -/
theorem terminal_entry_frame17 {s : State} (F : EntryFrame s) (m : List Bool) :
    ∃ (s0 : State) (F0 : EntryFrame s0) (tape : List Bool),
      F0.x = F.x ∧ run (cut eps 17) m s = run R6 tape s0 := by
  let V := StairLoanField7RR.entryReachTransportR_best StairOpenWiring.half760 F.x
  obtain ⟨Q, h14⟩ := terminal_entry_track F
  have shape : cut eps 17 = (ES13 ++ terminalEntryGroup) ++ lastSeg cp := by
    rw [cut_succ eps 16 (eL 16 (by decide)), cut_succ eps 15 (eL 15 (by decide)),
      cut_succ eps 14 (eL 14 (by decide)), terminal_entry_cut14,
      show (eps[14]'(eL 14 (by decide))).L = liftF (StairSchedule.forwardLast cp) from rfl,
      show (eps[15]'(eL 15 (by decide))).L =
        StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.paritySetup from rfl,
      show (eps[16]'(eL 16 (by decide))).L =
        StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram from rfl]
    simp only [lastSeg, List.append_assoc]
  obtain ⟨old, h⟩ := h14 s s ⟨⟨F, rfl⟩, rfl⟩
    (m.take (measurementCount (ES13 ++ terminalEntryGroup)))
  obtain ⟨rest, eq⟩ := (StairOpenWiring.entryPlans F.x).lastStep _ _
    ⟨h.1, V.r6 _ h.2⟩ (m.drop (measurementCount (ES13 ++ terminalEntryGroup)))
  obtain ⟨s0, tape, ⟨F0, hx⟩, same⟩ := V.r6 _ h.2
  refine ⟨s0, F0, tape, hx, ?_⟩
  rw [shape, run_append, eq]
  exact (by simp [run] : run [] rest _ = _).trans same

/-- The three unchanged pieces preserve the actual odd/reference relation. -/
theorem terminal_entry_walk {s : State} (a b : State) (m : List Bool)
    (h : ForwardStockCut s 14 a b) :
    ForwardStockCut s 17 (run (lastSeg cp) m a) (run (lastSeg cp) m b) := by
  let P := liftF (StairSchedule.forwardLast cp)
  let Q := StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.paritySetup
  let T := StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram
  have shape : lastSeg cp = P ++ (Q ++ T) := by
    simp only [lastSeg, P, Q, T, List.append_assoc]
  have p := forwardStockWalk 14 (by decide) P (by rfl)
    (disjoint_ryWires_liftF forwardLast_notRY) a b (m.take (measurementCount P)) h
  let rest := m.drop (measurementCount P)
  have q := forwardStockWalk 15 (by decide) Q (by rfl)
    (disjoint_ryWires_append (disjoint_ryWires_fieldRename unprefix_notRY) paritySetup_notRY)
    _ _ (rest.take (measurementCount Q)) p
  have t := forwardStockWalk 16 (by decide) T (by rfl)
    (disjoint_ryWires_append hostedX_notRY (disjoint_ryWires_fieldRename clearProgram_notRY))
    _ _ (rest.drop (measurementCount Q)) q
  simpa only [shape, run_append, rest] using t

/-- The checked multiplication record after the reverse last walk. -/
theorem terminal_exit_frame11 (k : Nat) {s : State} (F : ExitFrame k s) (m : List Bool) :
    ∃ rec, FrameAt F.x 100 rec ∧ AgreeOutside (Δv 12) (run (cut (xps k) 11) m s) rec ∧
      CvX F.x 12 (run (cut (xps k) 11) m s).basis rec.basis ∧
      StairField2V3Win.WinT F.x rec := by
  rw [xcut11, run_append]
  obtain ⟨Q, h⟩ := rch11 k F.x (StairOpenWiring.exitPlans k F.x) StairOpenWiring.half760
  obtain ⟨_, rel, reachable⟩ := h _ _ ⟨⟨s, F, rfl, _, rfl⟩, rfl⟩ _
  obtain ⟨s0, records, admitted, recEq⟩ := reachX_head StairOpenWiring.half760 k F.x _ reachable
  obtain ⟨frame, win⟩ := StairField2V3ExitRec.inv_head_w k F.x s0 admitted records
  exact ⟨_, WindowFieldView.exitFrame 100 F.x _ (recEq.symm ▸ frame), rel.1, rel.2, recEq.symm ▸ win⟩

end ECDSAAdd.Entrant.OddStockLockstep

namespace ECDSAAdd.Entrant.OddStockLockstep

open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3Couple StairField2V3Entry StairField2V3RecScratch
open StairField2V3LastRecX StairField2V3EntryPlanR StairField13V3 StairField13V3Clean StairPacket

open StairLoanField7Transport

open ECDSAAdd.Entrant.OddStockLockstep (div_cut18_frame)
open ECDSAAdd.Entrant.OddStockLockstep (groupsBefore_eps)
open ECDSAAdd.Entrant.OddStockLockstep (groupsRolesAfter_eps)
open ECDSAAdd.Entrant.OddStockLockstep (grpL_eq)
open ECDSAAdd.Entrant.OddStockLockstep (grp_eq)

section

attribute [local irreducible] run measurementCount wires renameProgram cut

abbrev divGroupRef := grpL StairConcrete.bestLoans 43 100 2
abbrev divGroupOdd := OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 44 100 2

/-- The exact stock group restores the odd/reference relation and provides the
record values required by the division endpoint. -/
theorem terminal_entry_group18 {s : State} (F : EntryFrame s)
    (a : State) (u m : List Bool)
    (odd : OddRel P1Life.oddWord P1Life.oddWord a (run (cut eps 17) u s)) :
    let b := run (cut eps 17) u s
    OddRel P1Life.oddWord P1Life.oddWord (run (liftF divGroupOdd) m a) (run divGroupRef m b) ∧
      ∃ (origin : BasisState) (_ctx : FrontierReplay1591.Context origin),
        origin (base 2400) = true ∧ ∃ X Y rec,
        (Replay5.endPayload true origin (X, Y)).1 = Y ∧
        Rolling1588Frame.EncodedFieldFrame false origin X Y rec ∧
        ∀ q, Off q → (pullIn (run divGroupRef m b)).basis q = rec.basis q := by
  intro b
  obtain ⟨s0, F0, nR6, hx, same⟩ := terminal_entry_frame17 F u
  have ready : FrameAt F.x 100 b := by
    change FrameAt F.x 100 (run (cut eps 17) u s)
    rw [same, ← hx]
    exact (g_R6 s0 F0 nR6).1
  have cleanIn := groupsBefore_eps 17 43 100 2 (by simp) s ⟨F⟩ u
  have cleanOut : ∀ q ∈ (StairSchedule.exclusiveRoles.drop 43).map lowMap,
      (run (liftF (renameProgram (OB5.sig 511) (StairGroups.groups true 43 100 2))) m b).basis q = false :=
    cleanCut_after (groupsRolesAfter_eps 17 43 100 2 (by simp))
      (by rw [cut_succ eps 17 (eL 17 (by decide)),
        show (eps[17]'(eL 17 (by decide))).L = divGroupRef from rfl, divGroupRef, grpL_eq]) s ⟨F⟩ u m
  have cleanIn44 : ∀ q ∈ (StairSchedule.exclusiveRoles.drop 44 ++
      OddFullPass.P1LifeLoan.hostPlan1542.group true 44 100 2).map lowMap, b.basis q = false := by
    intro q hq
    apply cleanIn
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    refine List.mem_map.mpr ⟨r, ?_, rfl⟩
    rcases List.mem_append.mp hr with role | host
    · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (by decide : 43 ≤ 44)).subset role)
    · exact List.mem_append_right _ (hostPlan1542_group_sub true 43 100 2 (by decide) r host)
  have cleanOut44 : ∀ q ∈ (StairSchedule.exclusiveRoles.drop 44).map lowMap,
      (run (liftF (renameProgram (OB5.sig 511) (StairGroups.groups true 43 100 2))) m b).basis q = false := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact cleanOut _ (List.mem_map.mpr ⟨r, (List.drop_sublist_drop_left _ (by decide : 43 ≤ 44)).subset hr, rfl⟩)
  have group := odd_hostedGroup_step true 44 43 100 2 0 F.x
    (hpOdd := OddFullPass.P1LifeLoan.hostPlan1542) (by decide) (by decide) (by decide)
    (by decide) (Or.inl rfl) (fun h => absurd rfl h) a b b m odd ready
    (by simp only [if_true]) cleanIn44 cleanOut44 (hostPlan1542_group_notRY true 43 100 2 (by decide))
    (hostPlan1542_group_fresh_odd true 43 100 2 (by decide) (by decide) (by decide) (by decide) (Or.inl rfl))
  rw [← grpL_eq, ← ExteriorPorts.placedShape] at group
  refine ⟨group, ?_⟩
  have bEq : b = run R6 nR6 s0 := same
  rw [bEq]
  have groupEq : run divGroupRef m (run R6 nR6 s0) = run (grp 100 2) m (run R6 nR6 s0) := by
    obtain ⟨orig, X, Y, rec, ctx, en, _, frame, agree⟩ := (g_R6 s0 F0 nR6).1
    have sites : wires (renameProgram (OB5.sig 511) (StairGroups.groups true 43 100 2)) ⊆
        wires (renameProgram (OB5.sig 511) (Rolling1588.groups true 100 2)) := by
      rw [renameProgram_support, renameProgram_support]
      exact Finset.image_subset_image (StairLoanGroupSupport.groups_sub true 43 (by decide) 100 2)
    have replay : run (renameProgram (OB5.sig 511) (StairGroups.groups true 43 100 2)) m rec =
        run (renameProgram (OB5.sig 511) (Rolling1588.groups true 100 2)) m rec := by
      apply pullState_sig511_injective
      rw [run_rename (OB5.sig 511) (OB5.sig_injective 511 (by decide)),
        run_rename (OB5.sig 511) (OB5.sig_injective 511 (by decide))]
      exact StairLoanReplay.groups_run_eq StairOpenWiring.half760 true 43 100 2 (by decide)
        (by decide) (by decide) orig ctx en X Y (pullState (OB5.sig 511) rec) m m frame
    rw [divGroupRef, grpL_eq, grp_eq, liftF_run, liftF_run]
    exact congrArg pullOut (local_eq_of_sub _ _ sites (pullIn (run R6 nR6 s0)) rec m
      (fun q hq => agree q (groups_off 100 2 (by decide) (by decide) q hq)) replay)
  rw [groupEq, ← WindowFieldJourney.joined R6 (grp 100 2) nR6 m s0]
  obtain ⟨origin, ctx, en, X, Y, rec, payload, frame, reads⟩ :=
    div_cut18_frame F0 (WindowFieldJourney.joinTapes R6 nR6 m)
  exact ⟨origin, ctx, en, X, Y, rec, payload, frame, reads⟩

end

end ECDSAAdd.Entrant.OddStockLockstep

namespace ECDSAAdd.Entrant.OddStockLockstep

open ECDSAAdd Arithmetic RecordedQuantum Challenge MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3Couple StairField2V3Entry StairField2V3RecScratch StairField2V3ExitRec
open StairField2V3LastRecX StairField2V3EntryPlanR StairField2V3ExitPlanR
open StairField13V3 StairField13V3Clean StairOuterPlacement StairPhysicalLayout
open StairLoanExitReachX StairLoanField7Transport StairPacket
open ECDSAAdd.Entrant.OddStockLockstep (sig511_511_mul)
open ECDSAAdd.Entrant.OddStockLockstep (exitGroupsBefore_xps)
open ECDSAAdd.Entrant.OddStockLockstep (exitGroupsRolesAfter_xps)

section

attribute [local irreducible] run measurementCount wires renameProgram cut

def TerminalMulCut (k : Nat) (s : State) (j : Nat) (a b : State) : Prop :=
  (∃ tape, b = run (cut (xps k) j) tape s) ∧ OddRel P1Life.oddWord P1Life.oddWord a b

def terminalMulStockCore : Program :=
  HalfFieldOB5.copyN ++ renameProgram (OB5.sig 511) OddFullPass.InverseTailCOdd.endPacket760OddLoan44

def terminalMulStdCore : Program :=
  StairConcrete.bestLoans.center ++ HalfFieldOB5.copyN ++
    StairSchedule.placedEndPacket StairConcrete.bestLoans false 68

theorem terminal_mul_cut7_shape (k : Nat) : cut (xps k) 7 = mulP03 ++ liftF terminalMulStdCore := by
  rw [cut_succ (xps k) 6 (xL k 6 (by decide)), cut_succ (xps k) 5 (xL k 5 (by decide)),
    cut_succ (xps k) 4 (xL k 4 (by decide)), cut_succ (xps k) 3 (xL k 3 (by decide)),
    cut_succ (xps k) 2 (xL k 2 (by decide)), cut_succ (xps k) 1 (xL k 1 (by decide)),
    cut_succ (xps k) 0 (xL k 0 (by decide)), cut_zero,
    x0_L, x1_L, x2_L, x3_L, x4_L, x5_L, x6_L]
  simp only [terminalMulStdCore, mulP03, liftF_append, List.nil_append, List.append_assoc]

theorem terminal_mul_cut4_record (k : Nat) {s : State} (F : ExitFrame k s) (m0 : List Bool) :
    ∃ (origin : BasisState) (_ctx : FrontierReplay1591.Context origin),
      origin (base 2400) = true ∧ TraceOK F.x origin ∧ regValue (skywalkSharedField base).a origin = 0 ∧
      ∃ s_rec, Rolling1588Frame.EncodedCanonicalFrame false origin F.Y 0 s_rec ∧
        ∀ q, Off q → (pullIn (run mulP03 m0 s)).basis q = s_rec.basis q := by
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
  have codes := Rolling1588.canonical_prefix_codes origin' ctx' F.Y 0 (force v) input' F.x F.x_pos F.x_lt trace'
  have clean := FourScratchWindow.canonical_clean origin' ctx' ha' F.Y (force v) input' codes.1 codes.2.1
  have z768 := Rolling1588.canonical_768_zero origin' ctx' F.Y 0 (force v) input'
  have enabled : origin' (base 2400) = true := by simp [origin', writeBit]
  refine ⟨origin', ctx', enabled, ⟨F.x_pos, F.x_lt, trace', ctx'.legal⟩, ha', force v, input', ?_⟩
  intro q hq
  have hb4_eq : run mulP03 m0 s = run (StairSchedule.fieldRename FourScratchWindow.clearProgram)
      (mRest.drop (measurementCount (StairSchedule.paritySetup ++ StairSchedule.hostedX)))
      (run (StairSchedule.paritySetup ++ StairSchedule.hostedX)
        (mRest.take (measurementCount (StairSchedule.paritySetup ++ StairSchedule.hostedX))) v) := by
    have hsh : mulP03 = StairField2V3Replay.exitReferenceOpening ++
        ((StairSchedule.paritySetup ++ StairSchedule.hostedX) ++
          StairSchedule.fieldRename FourScratchWindow.clearProgram) := by
      simp only [mulP03, List.append_assoc]
    rw [hsh, run_append, run_append, hopen, hv]
  rw [hb4_eq, field_pullIn]
  exact window_agree _ (force v) _ (hosted_agree_force v flags.1 in511 flags.2 in1542 work parity _)
    clean codes.2.2 z768 q hq.1 hq.2

theorem terminal_run_suffix (P Q R : Program) (head rest : List Bool) (u v : State)
    (shape : R = P ++ Q) (center : run P head u = v) :
    run R (WindowFieldJourney.joinTapes P head rest) u = run Q rest v := by
  rw [shape, WindowFieldJourney.joined, center]

theorem terminal_stock_run_shape (P Q R : Program) :
    liftF (P ++ Q ++ R) = liftF P ++ liftF (Q ++ R) := by
  rw [List.append_assoc, liftF_append]

theorem terminal_mul_cut7_witness (k : Nat) (s : State) (m n : List Bool) :
    run (liftF terminalMulStdCore) n (run mulP03 m s) =
      run (cut (xps k) 7) (WindowFieldJourney.joinTapes mulP03 m n) s :=
  (terminal_run_suffix mulP03 (liftF terminalMulStdCore) _ m n s _
    (terminal_mul_cut7_shape k) rfl).symm

theorem terminal_mul_odd_suffix (m : List Bool) (b a : State)
    (centered : run (liftF OddFullPass.HalfConvertOdd.center760OddLoan) [] b = a)
    (core : OddRel P1Life.oddWord P1Life.oddWord
      (run (liftF (OddFullPass.HalfConvertOdd.center760OddLoan ++ HalfFieldOB5.copyN ++
        renameProgram (OB5.sig 511) OddFullPass.InverseTailCOdd.endPacket760OddLoan44))
        (WindowFieldJourney.joinTapes (liftF OddFullPass.HalfConvertOdd.center760OddLoan) [] m) b)
      (run (liftF terminalMulStdCore)
        (WindowFieldJourney.joinTapes (liftF OddFullPass.HalfConvertOdd.center760OddLoan) [] m) b)) :
    OddRel P1Life.oddWord P1Life.oddWord (run (liftF terminalMulStockCore) m a)
      (run (liftF terminalMulStdCore)
        (WindowFieldJourney.joinTapes (liftF OddFullPass.HalfConvertOdd.center760OddLoan) [] m) b) := by
  have h := terminal_run_suffix (liftF OddFullPass.HalfConvertOdd.center760OddLoan)
    (liftF terminalMulStockCore) _ [] m b a (terminal_stock_run_shape _ _ _) centered
  exact h ▸ core

theorem terminal_mul_stock_relation (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (zero : regValue (skywalkSharedField base).a origin = 0) (en : origin (base 2400) = true)
    (Y : Fp) (b a rec : State) (m : List Bool)
    (frame : Rolling1588Frame.EncodedCanonicalFrame false origin Y 0 rec)
    (reads : ∀ q, Off q → (pullIn b).basis q = rec.basis q)
    (agree : AgreeOutsideR a b) (value : regValue fieldR a.basis = P1Life.oddWord (Y / 2)) :
    OddRel P1Life.oddWord P1Life.oddWord (run (liftF terminalMulStockCore) m a)
      (run (liftF terminalMulStdCore)
        (WindowFieldJourney.joinTapes (liftF OddFullPass.HalfConvertOdd.center760OddLoan) [] m) b) := by
  apply terminal_mul_odd_suffix
  · exact mulCenter_absorb origin ctx zero Y b rec frame reads a agree value []
  · unfold terminalMulStdCore
    exact mulHeadCore_step origin ctx zero en Y b rec _ frame reads

/-- The NC endpoint uses the pre-centered numerator at cut 4. The
comparison starts with the same standard cut as the pinned stock replay. -/
theorem terminal_mul_stock_cut7 (k : Nat) {s t : State} (F : ExitFrame k s)
    (agree : AgreeOutsideR t s) (value : regValue fieldR t.basis = P1Life.oddWord (F.Y / 2))
    (before endpoint : List Bool) :
    ∃ b, TerminalMulCut k s 7
      (run (liftF terminalMulStockCore) endpoint (run mulP03 before t)) b := by
  let tape := WindowFieldJourney.joinTapes (liftF OddFullPass.HalfConvertOdd.center760OddLoan) [] endpoint
  refine ⟨run (liftF terminalMulStdCore) tape (run mulP03 before s),
    ⟨⟨WindowFieldJourney.joinTapes mulP03 before tape, terminal_mul_cut7_witness k s before tape⟩, ?_⟩⟩
  obtain ⟨origin, ctx, enable, _, zero, rec, frame, reads⟩ := terminal_mul_cut4_record k F before
  have h4 := mulP03_agree k F agree before
  exact terminal_mul_stock_relation origin ctx zero enable F.Y _ _ rec endpoint
    frame reads h4.1 (h4.2.trans value)

theorem terminal_std_end_shape : StairConcrete.bestLoans.endPacket false 68 =
    StairEndpointLoan44.endPacket760Loan44 false := by
  simp only [StairConcrete.bestLoans, StairConcrete.endPacket, Bool.false_eq_true, if_false, if_true]
theorem terminal_std_center_shape : StairConcrete.bestLoans.center = StairBoundaryLoan.center760Loan := rfl

theorem terminal_std_support : wires terminalMulStdCore ⊆ wires headCore := by
  have left : wires StairConcrete.bestLoans.center ⊆ wires R2SqEp760.center760 := by
    rw [terminal_std_center_shape]
    exact StairLoanConverterSupport.center760Loan_sub
  have right : wires (StairSchedule.placedEndPacket StairConcrete.bestLoans false 68) ⊆
      wires (renameProgram (OB5.sig 511) (R2SqEp760.endPacket760 false)) := by
    rw [StairSchedule.placedEndPacket, terminal_std_end_shape, renameProgram_support, renameProgram_support]
    exact Finset.image_subset_image StairEndpointLoan44.endPacket760Loan44_support
  simp only [terminalMulStdCore, headCore, wires_append]
  exact Finset.union_subset_union (Finset.union_subset_union left (Finset.Subset.refl _)) right

theorem terminal_std_reference (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (zero : regValue (skywalkSharedField base).a origin = 0) (en : origin (base 2400) = true)
    (Y : Fp) (rec : State) (input : Rolling1588Frame.EncodedCanonicalFrame false origin Y 0 rec)
    (m : List Bool) : ∃ n, run terminalMulStdCore m rec = run headCore n rec := by
  let afterCenter := m.drop (measurementCount StairConcrete.bestLoans.center)
  let copy := afterCenter.take (measurementCount HalfFieldOB5.copyN)
  let last := afterCenter.drop (measurementCount HalfFieldOB5.copyN)
  let n := WindowFieldJourney.joinTapes R2SqEp760.center760 []
    (WindowFieldJourney.joinTapes HalfFieldOB5.copyN copy last)
  have frameCopy := (Rolling1588HalfFieldOB5.copy_fill ctx.hn origin (Y / 2)
    (run R2SqEp760.center760 [] rec) copy
    (R2SqEp760.center760_frame origin ctx zero Y rec [] input).2).2
  have same : run terminalMulStdCore m rec = run headCore n rec := by
    have stock : run terminalMulStdCore m rec =
        run (StairSchedule.placedEndPacket StairConcrete.bestLoans false 68) last
          (run HalfFieldOB5.copyN copy
            (run StairConcrete.bestLoans.center (m.take (measurementCount StairConcrete.bestLoans.center)) rec)) := by
      rw [terminalMulStdCore, List.append_assoc, run_append StairConcrete.bestLoans.center,
        run_append HalfFieldOB5.copyN]
    have reference : run headCore n rec =
        run (renameProgram (OB5.sig 511) (R2SqEp760.endPacket760 false)) last
          (run HalfFieldOB5.copyN copy (run R2SqEp760.center760 [] rec)) := by
      simp only [headCore, List.append_assoc, n, WindowFieldJourney.joined]
    have center : run StairConcrete.bestLoans.center (m.take (measurementCount StairConcrete.bestLoans.center)) rec =
        run R2SqEp760.center760 [] rec := by
      rw [terminal_std_center_shape]
      exact StairBoundaryLoan.center760Loan_run_eq origin ctx zero Y rec _ [] input
    rw [stock, reference, center]
    change run (StairSchedule.placedEndPacket StairConcrete.bestLoans false 68) last _
      = run (renameProgram (OB5.sig 511) (R2SqEp760.endPacket760 false)) last _
    rw [StairSchedule.placedEndPacket, terminal_std_end_shape]
    apply pullState_sig511_injective
    rw [run_rename (OB5.sig 511) (OB5.sig_injective 511 (by decide)),
      run_rename (OB5.sig 511) (OB5.sig_injective 511 (by decide))]
    exact StairEndpointLoan44.endPacket760Loan44_run_eq false origin ctx en
      (Y / 2) (Y / 2) rfl _ last last frameCopy
  exact ⟨n, same⟩

theorem terminal_cut_view (P Q C : Program) (shape : C = P ++ liftF Q)
    (m : List Bool) (s : State) :
    pullIn (run C m s) =
      run Q (m.drop (measurementCount P)) (pullIn (run P (m.take (measurementCount P)) s)) := by
  rw [shape, run_append P, pullIn_liftF]

theorem terminal_std_frame (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (zero : regValue (skywalkSharedField base).a origin = 0) (en : origin (base 2400) = true)
    (Y : Fp) (rec b : State) (input : Rolling1588Frame.EncodedCanonicalFrame false origin Y 0 rec)
    (reads : ∀ q, Off q → b.basis q = rec.basis q) (m : List Bool) :
    ∃ X Z out, Rolling1588.CutFrame 102 origin X Z (pullState (OB5.sig 511) out) ∧
      ∀ q, Off q → (run terminalMulStdCore m b).basis q = out.basis q := by
  obtain ⟨n, same⟩ := terminal_std_reference origin ctx zero en Y rec input m
  obtain ⟨X, Z, frame⟩ := headCore_frame origin ctx zero en Y rec input n
  refine ⟨X, Z, run headCore n rec, frame, ?_⟩
  intro q hq
  exact (run_agree_offP terminalMulStdCore (fun w hw => headCore_off w (terminal_std_support hw))
    b rec m reads q hq).trans (congrArg (fun v : State => v.basis q) same)

theorem terminal_frame_transport (x : Nat) (Y : Fp) (b t : State) (m : List Bool)
    (view : t = run terminalMulStdCore m b)
    (record : ∃ (origin : BasisState) (_ctx : FrontierReplay1591.Context origin),
      origin (base 2400) = true ∧ TraceOK x origin ∧ regValue (skywalkSharedField base).a origin = 0 ∧
      ∃ rec, Rolling1588Frame.EncodedCanonicalFrame false origin Y 0 rec ∧
        ∀ q, Off q → b.basis q = rec.basis q) :
    ∃ (origin : BasisState) (_ctx : FrontierReplay1591.Context origin),
      origin (base 2400) = true ∧ TraceOK x origin ∧ ∃ X Z rec,
      Rolling1588.CutFrame 102 origin X Z (pullState (OB5.sig 511) rec) ∧
      ∀ q, Off q → t.basis q = rec.basis q := by
  obtain ⟨origin, ctx, en, trace, zero, rec, input, reads⟩ := record
  obtain ⟨X, Z, out, frame, agree⟩ := terminal_std_frame origin ctx zero en Y rec b input reads m
  exact ⟨origin, ctx, en, trace, X, Z, out, frame,
    fun q hq => (congrArg (fun v : State => v.basis q) view).trans (agree q hq)⟩

theorem terminal_mul_stock_frame7 (k : Nat) {s : State} (F : ExitFrame k s) (u : List Bool) :
    ∃ (origin : BasisState) (_ctx : FrontierReplay1591.Context origin),
      origin (base 2400) = true ∧ TraceOK F.x origin ∧ ∃ X Y rec,
      Rolling1588.CutFrame 102 origin X Y (pullState (OB5.sig 511) rec) ∧
      ∀ q, Off q → (pullIn (run (cut (xps k) 7) u s)).basis q = rec.basis q := by
  exact terminal_frame_transport F.x F.Y
    (pullIn (run mulP03 (u.take (measurementCount mulP03)) s)) (pullIn (run (cut (xps k) 7) u s))
    (u.drop (measurementCount mulP03))
    (terminal_cut_view mulP03 terminalMulStdCore _ (terminal_mul_cut7_shape k) u s)
    (terminal_mul_cut4_record k F (u.take (measurementCount mulP03)))

abbrev ReverseMulCut := TerminalMulCut

theorem reverse_nominal_group_lockstep (k : Nat) {s : State} (F : ExitFrame k s)
    (j B def_ start len : Nat) (hj : j < 25)
    (hL : ((xps k)[j]'(xL k j hj)).L = grpFL StairConcrete.bestLoans def_ start len)
    (hB : B = 0 ∨ B ∈ budgets) (hstartB : B ≠ 0 → start + len ≤ startFor B / 5)
    (hd : def_ ≤ 43) (hdef0 : def_ ≠ 0) (h1 : 1 ≤ start) (hb : start + len ≤ 102)
    (hmem : (j, def_, start, len) ∈ [(7, 43, 100, 2), (11, 41, 98, 2), (13, 36, 96, 2),
        (15, 30, 93, 3), (17, 22, 90, 3), (19, 13, 85, 5), (21, 0, 1, 84)])
    (hsched : def_ = 43 ∨ (def_, start, len) ∈ [(0, 1, 84), (13, 85, 5), (22, 90, 3), (30, 93, 3),
        (36, 96, 2), (41, 98, 2)])
    (hpin : ∀ u, ∃ rec, FrameAt F.x (start + len) rec ∧ (if B = 0 then run (cut (xps k) j) u s = rec else AgreeOutside (Δv B) (run (cut (xps k) j) u s) rec)) :
    ∀ a b m', ReverseMulCut k s j a b →
      ReverseMulCut k s (j + 1)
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

def terminalMulStockGroup : Program :=
  OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 44 100 2

theorem terminal_mul_stock_cut8 (k : Nat) {s : State} (F : ExitFrame k s) (a b : State)
    (m : List Bool) (cut7 : TerminalMulCut k s 7 a b) :
    TerminalMulCut k s 8 (run (liftF terminalMulStockGroup) m a)
      (run (grpFL StairConcrete.bestLoans 43 100 2) m b) := by
  have pin (u : List Bool) : FrameAt F.x 102 (run (cut (xps k) 7) u s) := by
    obtain ⟨origin, ctx, en, trace, X, Y, rec, frame, reads⟩ := terminal_mul_stock_frame7 k F u
    exact ⟨origin, X, Y, rec, ctx, en, trace, frame, reads⟩
  have step := reverse_nominal_group_lockstep k F 7 0 43 100 2 (by decide) (x7_L k)
    (Or.inl rfl) (fun h => absurd rfl h) (by decide) (by decide) (by decide) (by decide)
    (by simp) (Or.inl rfl) (fun u => ⟨_, pin u, by simp only [if_true]⟩) a b m cut7
  have placed : liftF terminalMulStockGroup = renameProgram ExteriorPorts.fieldEquiv terminalMulStockGroup :=
    ExteriorPorts.placedShape _
  rw [placed]
  exact step

def terminalMulSuffix (setup : Program) : Program :=
  (StairSchedule.fieldRename FourScratchWindow.unprefix ++ setup) ++
    ((StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram) ++
      liftF (StairSchedule.reverseLast cp))

theorem terminal_mul_stock_cut11 (k : Nat) {s : State} (a b : State) (m : List Bool)
    (cut8 : TerminalMulCut k s 8 a b) :
    TerminalMulCut k s 11 (run (terminalMulSuffix StairSchedule.paritySetup) m a)
      (run (terminalMulSuffix StairSchedule.paritySetup) m b) := by
  have step (j : Nat) (hj : j < 25) (P : Program) (shape : ((xps k)[j]'(xL k j hj)).L = P)
      (notRY : ∀ q ∈ wires P, q ∉ ryWires) (u v : State) (t : List Bool)
      (h : TerminalMulCut k s j u v) :
      TerminalMulCut k s (j + 1) (run P t u) (run P t v) := by
    obtain ⟨⟨old, rfl⟩, rel⟩ := h
    refine ⟨⟨WindowFieldJourney.joinTapes (cut (xps k) j) old t, ?_⟩, oddRel_disjoint P notRY rel t⟩
    rw [cut_succ (xps k) j (xL k j hj), shape, WindowFieldJourney.joined]
  let P := StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.paritySetup
  let Q := StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram
  let R := liftF (StairSchedule.reverseLast cp)
  have h8 := step 8 (by decide) P (x8_L k)
    (disjoint_ryWires_append (disjoint_ryWires_fieldRename unprefix_notRY) paritySetup_notRY)
    a b (m.take (measurementCount P)) cut8
  let rest := m.drop (measurementCount P)
  have h9 := step 9 (by decide) Q (x9_L k)
    (disjoint_ryWires_append hostedX_notRY (disjoint_ryWires_fieldRename clearProgram_notRY))
    _ _ (rest.take (measurementCount Q)) h8
  have h10 := step 10 (by decide) R (x10_L k)
    (disjoint_ryWires_liftF reverseLast_notRY) _ _ (rest.drop (measurementCount Q)) h9
  simpa only [terminalMulSuffix, run_append, P, Q, R, rest] using h10

end

end ECDSAAdd.Entrant.OddStockLockstep

namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic MappedCompressed Secp256k1
open StairPacket StairConcreteAssembly StairPhysicalLayout

section

attribute [local irreducible] run measurementCount wires

theorem division_end_stock_shape : divisionEndStock = stockTerminal45 true := by
  simp only [divisionEndStock, stockTerminal45, terminalBefore, terminalAfter,
    terminalReference, stockDiv, group44, withTerminal, WindowParityCaller.entryTailSuffixOddNC,
    if_true, Six505.rename_append, tail, List.append_assoc]

theorem multiplication_first_stock_shape : multiplicationFirstStock = stockTerminal45 false := by
  simp only [multiplicationFirstStock, stockTerminal45, terminalBefore, terminalAfter,
    terminalReference, stockMul, group44, withTerminal, WindowParityCaller.exitHeadPrefixOddNC,
    Bool.false_eq_true, if_false, Six505.rename_append, tail, List.append_assoc]

theorem division_end_candidate_shape :
    divisionEnd = fromSign terminal 12 ++ (heldTerminal45 true ++ move terminal outer) := by
  simp only [divisionEnd, heldTerminal45, terminalBefore, terminalAfter, terminalCandidate,
    withTerminal, if_true, Six505.rename_append, tail, List.append_assoc]

theorem multiplication_first_candidate_shape :
    multiplicationFirst = move outer terminal ++ (heldTerminal45 false ++ toSign terminal 12) := by
  simp only [multiplicationFirst, heldTerminal45, terminalBefore, terminalAfter, terminalCandidate,
    withTerminal, Bool.false_eq_true, if_false, Six505.rename_append, tail, List.append_assoc]

theorem terminal_bracket_sites :
    ∀ q ∈ bracketRead 12, q ≠ flag ∧ q ≠ terminal ∧ q ≠ sign := by
  rw [bracketRead_map]
  have scan : ((bracketLogical 12).map StairPlaceFast.outerPlaceB).all (fun q => decide (q ≠ flag ∧ q ≠ terminal ∧ q ≠ sign)) = true :=
    by decide +kernel
  exact fun q hq => of_decide_eq_true (List.all_eq_true.mp scan q hq)

theorem terminal_past_away : sign ∉ physicalPast 12 := by
  intro hit
  exact (terminal_bracket_sites sign
    (List.mem_append_right _ hit)).2.2 rfl

theorem to_terminal_sign (s : State) (t : List Bool) (ready : BracketInput 12 s)
    (loan : s.basis terminal = false) :
    run (toSign terminal 12) t (placeState terminal s) = signCleared s :=
  toSign_run 12 terminal (by decide) (by decide) (by decide) s t ready loan terminal_past_away
    (fun q h => ⟨(terminal_bracket_sites q h).1, (terminal_bracket_sites q h).2.1⟩)

theorem from_terminal_sign (s : State) (t : List Bool) (ready : BracketInput 12 s)
    (loan : s.basis terminal = false) :
    run (fromSign terminal 12) t (signCleared s) = placeState terminal s :=
  fromSign_run 12 terminal (by decide) (by decide) (by decide) s t ready loan terminal_past_away
    (fun q h => ⟨(terminal_bracket_sites q h).1, (terminal_bracket_sites q h).2.1⟩)
    (fun q h => (terminal_bracket_sites q h).2.2)

theorem division_end_run (s : State) (fresh : List Bool)
    (ready : BracketInput 12 s) (loan : s.basis terminal = false)
    (body : ∀ tape, ∃ old, run (heldTerminal45 true) tape (placeState terminal s) =
      placeState terminal (run (stockTerminal45 true) old s))
    (exit : ∀ tape, let r := run (stockTerminal45 true) tape s
      r.basis terminal = false ∧ r.basis outer = false) :
    ∃ old, run divisionEnd fresh (signCleared s) = placeState outer (run divisionEndStock old s) := by
  let tailTape := fresh.drop (measurementCount (fromSign terminal 12))
  obtain ⟨old, same⟩ := body (tailTape.take (measurementCount (heldTerminal45 true)))
  obtain ⟨ht, ho⟩ := exit old
  refine ⟨old, ?_⟩
  rw [division_end_candidate_shape, division_end_stock_shape, run_append, from_terminal_sign _ _ ready loan]
  change run (heldTerminal45 true ++ move terminal outer) tailTape (placeState terminal s) = _
  rw [run_append, same]
  exact move_run flag terminal outer (by decide) (by decide) (by decide) _ ht ho _

theorem multiplication_first_run (s : State) (fresh : List Bool)
    (outerClear : s.basis outer = false) (terminalClear : s.basis terminal = false)
    (body : ∀ tape, ∃ old, run (heldTerminal45 false) tape (placeState terminal s) =
      placeState terminal (run (stockTerminal45 false) old s))
    (exit : ∀ tape, let r := run (stockTerminal45 false) tape s
      BracketInput 12 r ∧ r.basis terminal = false) :
    ∃ old, run multiplicationFirst fresh (placeState outer s) =
      signCleared (run multiplicationFirstStock old s) := by
  let bodyTape := fresh.drop (measurementCount (move outer terminal))
  obtain ⟨old, same⟩ := body (bodyTape.take (measurementCount (heldTerminal45 false)))
  obtain ⟨ready, loan⟩ := exit old
  refine ⟨old, ?_⟩
  have moved (t : List Bool) : run (move outer terminal) t (placeState outer s) = placeState terminal s :=
    move_run flag outer terminal (by decide) (by decide) (by decide) s outerClear terminalClear t
  rw [multiplication_first_candidate_shape, multiplication_first_stock_shape, run_append, moved]
  change run (heldTerminal45 false ++ toSign terminal 12) bodyTape (placeState terminal s) = _
  rw [run_append, same]
  exact to_terminal_sign _ _ ready loan

end

end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic MappedCompressed Secp256k1
open StairPacket StairConcreteAssembly StairField2V3Seg StairField2V3RecScratch
open OddStockLockstep BalancedField

section

attribute [local irreducible] run measurementCount wires

theorem terminal_group_on_caller (d : Bool) (a rec : State)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (en : origin (base 2400) = true) (X Y : Fp)
    (frame : WidthTerminal45.Frame (if d then 100 else 102) origin X Y (pullState sig rec))
    (reads : ∀ q ∈ wires (terminal45 false d) ∪ wires (group44 d), a.basis q = rec.basis q)
    (m n : List Bool) :
    run (terminal45 false d) m a = run (group44 d) n a :=
  WidthTerminal45.model_run_eq m n a rec reads (terminal_group_replay d origin ctx en X Y rec m n frame)

theorem terminal_div_endpoint_on_caller (a rec : State) (Y : Fp)
    (frame : DivEndpointInput Y rec)
    (reads : ∀ q ∈ wires (endpoint45 true) ∪ wires stockDiv, a.basis q = rec.basis q)
    (m : List Bool) :
    ∃ n, run (endpoint45 true) m a = run stockDiv n a := by
  obtain ⟨n, same⟩ := div_endpoint_replay Y rec m frame
  exact ⟨n, WidthTerminal45.model_run_eq m n a rec reads same⟩

theorem terminal_mul_endpoint_on_caller (a rec : State) (X : Fp)
    (frame : ∀ t, MulEndpointInput X (run HalfFieldOB5.copyN t rec))
    (reads : ∀ q ∈ wires (endpoint45 false) ∪ wires stockMul, a.basis q = rec.basis q)
    (m : List Bool) :
    ∃ n, run (endpoint45 false) m a = run stockMul n a := by
  obtain ⟨n, same⟩ := mul_endpoint_replay X rec m (frame _)
  exact ⟨n, WidthTerminal45.model_run_eq m n a rec reads same⟩

/-- Admit a terminal odd model on the read sites from the standard frame and
the odd/reference relation. The caller can have different bits elsewhere. -/
theorem terminal_group_model (d : Bool) (a b rec : State)
    (origin : BasisState) (X Y : Fp)
    (odd : OddRel P1Life.oddWord P1Life.oddWord a b)
    (frame : Rolling1588.CutFrame (if d then 100 else 102) origin X Y (pullState sig rec))
    (agree : ∀ q, Off q → (pullIn b).basis q = rec.basis q) :
    let u := spliceRY (pullIn a) rec
    WidthTerminal45.Frame (if d then 100 else 102) origin X Y (pullState sig u) ∧
      ∀ q, Off q → (pullIn a).basis q = u.basis q := by
  have values := cutFrame_std_values _ origin X Y _ frame
  rw [pullState_sig511_regValue_R, pullState_sig511_regValue_Y] at values
  have stdR : regValue fieldR b.basis = centerWord X := by
    rw [← pullIn_regValue_R]
    exact (regValue_congr _ _ _ (fun q hq =>
      agree q (ryWires_off q ((mem_ryWires_iff q).mpr (Or.inl hq))))).trans values.1
  have stdY : regValue fieldY b.basis = centerWord Y := by
    rw [← pullIn_regValue_Y]
    exact (regValue_congr _ _ _ (fun q hq =>
      agree q (ryWires_off q ((mem_ryWires_iff q).mpr (Or.inr hq))))).trans values.2
  have hR : regValue fieldR (pullIn a).basis = P1Life.oddWord X := by
    rw [pullIn_regValue_R]
    exact odd.2.1 X stdR
  have hY : regValue fieldY (pullIn a).basis = P1Life.oddWord Y := by
    rw [pullIn_regValue_Y]
    exact odd.2.2 Y stdY
  refine ⟨cutFrame_spliceRY _ _ _ origin X Y (pullIn a) rec frame hR hY, ?_⟩
  intro q off
  by_cases hq : q ∈ ryWires
  · simp only [spliceRY, hq, if_true]
  · simp only [spliceRY, hq, if_false]
    exact ((pullIn_agreeRY odd.1).2 q hq).trans (agree q off)

theorem division_body_on_caller (a : State)
    (groups : ∀ m n, run (terminal45 false true) m a = run (group44 true) n a)
    (endpoint : ∀ tape m, ∃ n,
      run (endpoint45 true) m (run (group44 true) tape a) =
        run stockDiv n (run (group44 true) tape a))
    (m : List Bool) :
    ∃ n, run (terminalCandidate true) m a = run (terminalReference true) n a := by
  let firstTape := m.take (measurementCount (terminal45 false true))
  let suffix := m.drop (measurementCount (terminal45 false true))
  obtain ⟨e, same⟩ := endpoint [] suffix
  obtain ⟨n, joined⟩ := StairLoanInverse.join_records (group44 true) stockDiv a [] e
  refine ⟨n, ?_⟩
  change run (terminal45 false true ++ endpoint45 true) m a = run (group44 true ++ stockDiv) n a
  rw [run_append, joined]
  change run (endpoint45 true) suffix (run (terminal45 false true) firstTape a) = _
  rw [groups firstTape [], same]

theorem multiplication_body_on_caller (a : State)
    (endpoint : ∀ m, ∃ n, run (endpoint45 false) m a = run stockMul n a)
    (groups : ∀ tape m n, run (terminal45 false false) m (run stockMul tape a) =
      run (group44 false) n (run stockMul tape a))
    (m : List Bool) :
    ∃ n, run (terminalCandidate false) m a = run (terminalReference false) n a := by
  let firstTape := m.take (measurementCount (endpoint45 false))
  let suffix := m.drop (measurementCount (endpoint45 false))
  obtain ⟨e, same⟩ := endpoint firstTape
  obtain ⟨n, joined⟩ := StairLoanInverse.join_records stockMul (group44 false) a e []
  refine ⟨n, ?_⟩
  change run (endpoint45 false ++ terminal45 false false) m a = run (stockMul ++ group44 false) n a
  rw [run_append, joined]
  change run (terminal45 false false) suffix (run (endpoint45 false) firstTape a) = _
  rw [same, groups e suffix []]

end

end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic MappedCompressed Secp256k1 BalancedField
open StairPacket StairConcreteAssembly StairField2V3Seg StairField2V3RecScratch
open OddStockLockstep
open ECDSAAdd.Entrant.OddStockLockstep (q6Clean_of_encoded5)
open ECDSAAdd.Entrant.OddStockLockstep (q6Clean_of_agreeRY)
open ECDSAAdd.Entrant.OddStockLockstep (base_not_ryWires_of_zeroRegion)
open ECDSAAdd.Entrant.OddStockLockstep (fixedLayout_r_eq)
open ECDSAAdd.Entrant.OddStockLockstep (fixedLayout_y_eq)
open ECDSAAdd.Entrant.OddStockLockstep (endpointL_r_eq)
open ECDSAAdd.Entrant.OddStockLockstep (endpointL_y_eq)
open ECDSAAdd.Entrant.OddStockLockstep (allEncode_510_free)

section

attribute [local irreducible] run measurementCount wires

theorem terminal_endpoint_ready (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (X Y : Fp) (u rec : State)
    (frame : Rolling1588Frame.EncodedFieldFrame false origin X Y rec)
    (agree : AgreeRY u rec) :
    WidthTerminal45.EndpointReady (pullState sig u) := by
  have h := pullState_sig511_agreeRY agree
  have zero := Rolling1588.encoded_zero_region base (base 2409) false ctx.hn (ctx.hp _ (by simp))
    origin ctx.env ctx.legal X Y _ frame
  have packet := Placement5.shifted_zero_boundary Placement5.pi0 Placement5.pi0_outside
    (pullState sig u) (fun q hq =>
      (h.2 (base q) (base_not_ryWires_of_zeroRegion q hq)).trans (zero q hq))
  have cleanFlag : (pullState sig rec).basis (base 2409) = false := by
    obtain ⟨raw, _, pair, encoded⟩ := frame
    have away : base 2409 ∉ wires (Rolling1588.allEncode base false 102) := fun hw =>
      absurd (List.mem_toFinset.mp (Rolling1588.allEncode_history_support base false 102 (by decide) hw))
        (by decide +kernel)
    rw [encoded, run_preserves_outside _ [] raw _ away]
    exact (pair.2.2 _ (by decide +kernel) (by decide +kernel)).trans ctx.hg0
  exact ⟨q6Clean_of_agreeRY h (q6Clean_of_encoded5 origin ctx X Y _ frame),
    (h.2 _ (by decide +kernel)).trans cleanFlag, packet,
    (h.2 _ (by decide +kernel)).trans (R2SqEp760.encoded5_760 origin ctx X Y _ frame),
    (h.2 _ (by decide +kernel)).trans (R2SqEp760.encoded5_717 origin ctx X Y _ frame)⟩

theorem terminal_div_endpoint_input (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (en : origin (base 2400) = true) (X Y : Fp) (u rec : State)
    (frame : Rolling1588Frame.EncodedFieldFrame false origin X Y rec)
    (hend : (Replay5.endPayload true origin (X, Y)).1 = Y)
    (agree : AgreeRY u rec)
    (r : regValue fieldR u.basis = P1Life.oddWord X)
    (y : regValue fieldY u.basis = P1Life.oddWord Y) :
    DivEndpointInput Y u := by
  refine ⟨terminal_endpoint_ready origin ctx X Y u rec frame agree, ?_, ?_⟩
  · rw [fixedLayout_y_eq, pullState_sig511_regValue_Y]
    exact y
  · rw [fixedLayout_r_eq, pullState_sig511_regValue_R, r]
    have selector : (pullState sig u).basis (base 510) = origin (base 510) := by
      refine ((pullState_sig511_agreeRY agree).2 _ (by decide +kernel)).trans ?_
      obtain ⟨raw, _, pair, encoded⟩ := frame
      rw [encoded, run_preserves_outside _ [] raw _ (allEncode_510_free false)]
      exact pair.2.2 _ (by decide +kernel) (by decide +kernel)
    rw [selector]
    apply congrArg P1Life.oddWord
    have half : (X + (if origin (base 510) then Y else -Y)) / 2 = Y := by
      simpa only [Replay5.endPayload, mixedTranscriptBit, en, if_true] using hend
    have htwo : (2 : Fp) ≠ 0 := by decide
    have all := (div_eq_iff htwo).mp half
    cases test : origin (base 510) <;>
      simp only [test, Bool.false_eq_true, if_true, if_false] at all ⊢ <;>
      linear_combination all

theorem terminal_mul_endpoint_input (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (X : Fp) (u rec : State)
    (frame : Rolling1588Frame.EncodedFieldFrame false origin X X rec)
    (agree : AgreeRY u rec)
    (r : regValue fieldR u.basis = P1Life.oddWord X)
    (y : regValue fieldY u.basis = P1Life.oddWord X) :
    MulEndpointInput X u := by
  refine ⟨terminal_endpoint_ready origin ctx X X u rec frame agree, ?_, ?_⟩
  · rw [endpointL_r_eq, pullState_sig511_regValue_R]
    exact r
  · rw [endpointL_y_eq, pullState_sig511_regValue_Y]
    exact y

end

end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic MappedCompressed
open StairPacket StairConcreteAssembly StairSemanticFinal StairField2V3Seg StairField2V3RecScratch
open StairOuterPlacement

section

attribute [local irreducible] run measurementCount wires

def terminalSite (q : Wire) : Bool :=
  let field := StairPlaceFast.fieldPlaceB q
  !(StairLoan.maskOf EP).testBit q &&
    !(StairLoan.maskOf StockArchiveBanks.archives).testBit field

theorem terminal_wire_read (stock : Bool) :
    (List.range 3000).all (fun q => !(terminalWire stock q) || terminalSite q) = true := by
  cases stock <;> decide +kernel

def TerminalSites (P : Program) : Prop :=
  wires P ⊆ terminalDomain ∧
  (∀ q ∈ wires P, Off q) ∧
  (∀ q ∈ wires P, StairOuterPlacement.fieldPlace q ∉ StockArchiveBanks.archives)

theorem terminalSite_sound {P : Program} (domain : wires P ⊆ terminalDomain)
    (scan : StairWireCheck.allSites terminalSite P = true) : TerminalSites P := by
  refine ⟨domain, ?_, ?_⟩
  · intro q hq
    have off := (Bool.and_eq_true_iff.mp (StairWireCheck.allSites_sound _ _ scan q hq)).1
    apply off_of_not_EP
    simpa only [Bool.not_eq_true', StairLoan.testBit_maskOf, decide_eq_false_iff_not] using off
  · intro q hq
    have away := (Bool.and_eq_true_iff.mp (StairWireCheck.allSites_sound _ _ scan q hq)).2
    rw [StairPlaceFast.fieldPlace_eqB]
    simpa only [Bool.not_eq_true', StairLoan.testBit_maskOf, decide_eq_false_iff_not] using away

theorem terminal_two_scans (d : Bool) (P : Nat → Program)
    (p100 : StairWireCheck.allSites terminalSite (renameProgram sig (P 100)) = true)
    (p101 : StairWireCheck.allSites terminalSite (renameProgram sig (P 101)) = true) :
    StairWireCheck.allSites terminalSite (renameProgram sig (PacketSequence.program d P 100 2)) = true := by
  simp only [StairWireCheck.allSites] at p100 p101
  cases d <;> simp only [PacketSequence.program, Bool.false_eq_true, if_false, if_true,
    List.append_nil, List.nil_append, Six505.rename_append, StairWireCheck.allSites,
    List.all_append, p100, p101, Bool.true_and]

theorem candidate_packet_read_scan (d : Bool) (j : Nat) (hit : j = 100 ∨ j = 101) :
    StairWireCheck.allSites terminalSite (renameProgram sig (packet45 false d j)) = true :=
  terminal_scan_implies (terminal_wire_read false) (candidate_packet_scan d j hit)

theorem reference_packet_read_scan (d : Bool) (j : Nat) (hit : j = 100 ∨ j = 101) :
    StairWireCheck.allSites terminalSite (renameProgram sig (OddFullPass.P1LifeLoan.packet d 44 j)) = true :=
  terminal_scan_implies (terminal_wire_read true) (reference_packet_scan d j hit)

theorem group45_sites (d : Bool) : TerminalSites (terminal45 false d) :=
  terminalSite_sound (candidate_group_sites d)
    (terminal_two_scans d _ (candidate_packet_read_scan d 100 (Or.inl rfl))
      (candidate_packet_read_scan d 101 (Or.inr rfl)))

theorem group44_sites (d : Bool) : TerminalSites (group44 d) := by
  apply terminalSite_sound (reference_group_sites d)
  rw [group44_shape]
  exact terminal_two_scans d _ (reference_packet_read_scan d 100 (Or.inl rfl))
    (reference_packet_read_scan d 101 (Or.inr rfl))

theorem endpoint45_sites (d : Bool) : TerminalSites (endpoint45 d) :=
  terminalSite_sound (candidate_endpoint_sites d)
    (terminal_scan_implies (terminal_wire_read false) (candidate_endpoint_scan d))

theorem stockDiv_sites : TerminalSites stockDiv :=
  terminalSite_sound reference_div_endpoint_sites
    (terminal_scan_implies (terminal_wire_read true) reference_div_endpoint_scan)

theorem stockMul_sites : TerminalSites stockMul :=
  terminalSite_sound reference_mul_endpoint_sites
    (terminal_scan_implies (terminal_wire_read true) reference_mul_endpoint_scan)

theorem terminal_physical_read {s a : State} (h : Forward1541Tape.PlacedMatch s a)
    (q : Wire) (hq : q ∈ terminalDomain)
    (away : fieldPlace q ∉ StockArchiveBanks.archives) :
    (pullState outerPlace s).basis q = (pullIn a).basis q :=
  (h.2 (fieldPlace q) ((terminalDomain_mem q).mp hq) away).symm

theorem terminal_physical_zero {s a : State} (h : Forward1541Tape.PlacedMatch s a)
    (q : Wire) (hq : q ∈ terminalDomain) (away : fieldPlace q ∉ StockArchiveBanks.archives)
    (zero : (pullIn a).basis q = false) : s.basis (outerPlace q) = false :=
  (terminal_physical_read h q hq away).trans zero

def TerminalReadMatch (s a : State) : Prop :=
  ∀ q ∈ terminalDomain, StairOuterPlacement.fieldPlace q ∉ StockArchiveBanks.archives →
    s.basis q = a.basis q

theorem terminal_read_run (P : Program) (sites : TerminalSites P)
    (m : List Bool) {s a : State} (same : TerminalReadMatch s a) :
    TerminalReadMatch (run P m s) (run P m a) := by
  have inc := run_local_increment P s a m
    (fun q hq => same q (sites.1 hq) (sites.2.2 q hq))
  intro q hq away
  by_cases hw : q ∈ wires P
  · exact inc.2 q hw
  · rw [run_preserves_outside P m s q hw, run_preserves_outside P m a q hw]
    exact same q hq away

theorem terminal_union_reads {P Q : Program} {s a model : State}
    (p : TerminalSites P) (q : TerminalSites Q) (same : TerminalReadMatch s a)
    (reads : ∀ w, Off w → a.basis w = model.basis w) :
    ∀ w ∈ wires P ∪ wires Q, s.basis w = model.basis w := by
  intro w hw
  rcases Finset.mem_union.mp hw with left | right
  · exact (same w (p.1 left) (p.2.2 w left)).trans (reads w (p.2.1 w left))
  · exact (same w (q.1 right) (q.2.2 w right)).trans (reads w (q.2.1 w right))

end

end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic MappedCompressed Secp256k1
open StairPacket StairConcreteAssembly StairField2V3LastRecX StairField2V3Seg StairOuterPlacement
open StairSemanticFinal StockArchiveBanks StairField2V3Entry

section

attribute [local irreducible] run measurementCount wires

def terminalKernelStart (d : Bool) (setup : Program) : Program :=
  (if d then liftF (StairSchedule.forwardLast checkpointPrimitives) ++
    StairSchedule.fieldRename FourScratchWindow.unprefix else []) ++
  (setup ++ StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram)

theorem terminal_before_kernel (d : Bool) :
    terminalBefore d = kernel (terminalKernelStart d WindowFieldParity.setup) := by
  cases d <;>
    simp only [terminalBefore, terminalKernelStart, openTerminal, low, kernel, tail, Forward1541Tape.tail_eq,
      Bool.false_eq_true, if_false, if_true, List.nil_append, Six505.rename_append, List.append_assoc]

theorem division_before_reference :
    terminalKernelStart true StairSchedule.paritySetup = lastSeg checkpointPrimitives := by
  simp only [terminalKernelStart, lastSeg, if_true, List.append_assoc]

theorem multiplication_before_reference :
    StairField2V3Replay.exitReferenceOpening ++ terminalKernelStart false StairSchedule.paritySetup =
      OddStockLockstep.mulP03 := by
  simp only [OddStockLockstep.mulP03, terminalKernelStart, Bool.false_eq_true, if_false,
    List.nil_append, List.append_assoc]

theorem terminal_kernel_start_domain (d : Bool) :
    wires (terminalKernelStart d WindowFieldParity.setup) ⊆ callerDomain := by
  apply allCaller_sound
  cases d <;> decide +kernel

theorem terminal_match_all_run (P : Program) (dom : wires P ⊆ callerDomain) (m : List Bool)
    {s a : State} (phase : a.phase = s.phase)
    (reads : ∀ q ∈ callerDomain, a.basis q = s.basis (kernelPlace q)) :
    let s' := run (kernel P) m s
    let a' := run P m a
    a'.phase = s'.phase ∧ ∀ q ∈ callerDomain, a'.basis q = s'.basis (kernelPlace q) := by
  have h := run_rename_pool kernelPlace callerDomain Forward1541Tape.kernel_inj P dom m a s phase reads
  exact ⟨h.1.symm, fun q hq => (h.2 q hq).symm⟩

theorem paired_terminal_setup {x : Nat} {a r : State} {rows : Bank → Nat}
    (P Q : Program) (clearP : ExteriorPorts.Clear P) (clearQ : ExteriorPorts.Clear Q)
    (pair : Paired false x a r rows) (m : List Bool) :
    ∃ n, Paired false x (run (P ++ (WindowFieldParity.setup ++ Q)) m a)
      (run (P ++ (StairSchedule.paritySetup ++ Q)) n r) rows := by
  let head := m.take (measurementCount P)
  let rest := m.drop (measurementCount P)
  let setupTape := rest.take (measurementCount WindowFieldParity.setup)
  let tailTape := rest.drop (measurementCount WindowFieldParity.setup)
  have one := pair.through P clearP head
  have two := WindowFieldParity.setup_through one setupTape setupTape
  have three := two.through Q clearQ tailTape
  let n := WindowFieldJourney.joinTapes P head
    (WindowFieldJourney.joinTapes StairSchedule.paritySetup setupTape tailTape)
  refine ⟨n, ?_⟩
  rw [WindowFieldJourney.joined P (StairSchedule.paritySetup ++ Q) head
      (WindowFieldJourney.joinTapes StairSchedule.paritySetup setupTape tailTape) r,
    WindowFieldJourney.joined StairSchedule.paritySetup Q setupTape tailTape (run P head r)]
  rw [run_append P (WindowFieldParity.setup ++ Q) m a,
    run_append WindowFieldParity.setup Q rest (run P head a)]
  exact three

theorem terminal_kernel_start_pair (d : Bool) {x : Nat} {a r : State} {rows : Bank → Nat}
    (pair : Paired false x a r rows) (m : List Bool) :
    ∃ n, Paired false x (run (terminalKernelStart d WindowFieldParity.setup) m a)
      (run (terminalKernelStart d StairSchedule.paritySetup) n r) rows := by
  let P := if d then liftF (StairSchedule.forwardLast checkpointPrimitives) ++
    StairSchedule.fieldRename FourScratchWindow.unprefix else []
  have preClear : ExteriorPorts.Clear P := by
    cases d
    · intro q archive
      simp [P, wires]
    · simpa only [P, if_true, liftF, ExteriorPorts.placedShape] using
        (ExteriorPorts.both (ExteriorPorts.fieldMapped ExteriorPorts.forwardLast)
          (ExteriorPorts.fieldRename_free ExteriorPorts.unprefixSafe))
  let X := StairSchedule.hostedX
  let F := StairSchedule.fieldRename FourScratchWindow.clearProgram
  have tailClear : ExteriorPorts.Clear (X ++ F) :=
    ExteriorPorts.both WindowExitOuter.hostedX (ExteriorPorts.fieldRename_free ExteriorPorts.clearSafe)
  simpa only [terminalKernelStart, P, X, F, List.append_assoc] using
    paired_terminal_setup P (X ++ F) preClear tailClear pair m

theorem terminal_kernel_start_match (d : Bool) {x : Nat} {s a r : State} {rows : Bank → Nat}
    (phase : a.phase = s.phase)
    (reads : ∀ q ∈ callerDomain, a.basis q = s.basis (kernelPlace q))
    (pair : Paired false x a r rows) (m : List Bool) :
    ∃ n, Forward1541Tape.PlacedMatch (run (terminalBefore d) m s)
      (run (terminalKernelStart d StairSchedule.paritySetup) n r) := by
  obtain ⟨n, afterPair⟩ := terminal_kernel_start_pair d pair m
  rw [terminal_before_kernel]
  have after := terminal_match_all_run _ (terminal_kernel_start_domain d) m phase reads
  exact ⟨n, afterPair.equality.1.symm.trans after.1,
    fun q dom away => (afterPair.equality.2 q away).symm.trans (after.2 q dom)⟩

theorem full_to_paired_match {d : Bool} {x : Nat} {s a r : State} {rows : Bank → Nat}
    (phase : a.phase = s.phase)
    (reads : ∀ q ∈ callerDomain, a.basis q = s.basis (kernelPlace q))
    (pair : Paired d x a r rows) :
    Forward1541Tape.PlacedMatch s r ∧ Forward1541Tape.ArchiveParityMatch s r := by
  refine ⟨⟨pair.equality.1.symm.trans phase,
    fun q dom away => (pair.equality.2 q away).symm.trans (reads q dom)⟩, ?_⟩
  apply Forward1541Tape.archive_match_paired pair
  intro bank i
  have site : ∀ b : Bank, ∀ j : Fin 16, callerNat (siteAt b j) = true := by decide +kernel
  exact (reads _ (callerNat_sound _ (site bank i))).symm

end

end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic MappedCompressed Secp256k1 BalancedField
open StairPacket StairConcreteAssembly StairField2V3Seg StairField2V3RecScratch
open StairField2V3LastRecX StairField2V3Couple StairField2V3Delta StairField2V3EntryPlanR
open StairOuterPlacement
open OddStockLockstep StockArchiveBanks StairField2V3Entry StairField13V3 StairField13V3Clean

section

attribute [local irreducible] run measurementCount wires

theorem div_endpoint_model (a b rec : State) (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) (en : origin (base 2400) = true)
    (X Y : Fp) (odd : OddRel P1Life.oddWord P1Life.oddWord a b)
    (frame : Rolling1588Frame.EncodedFieldFrame false origin X Y rec)
    (payload : (Replay5.endPayload true origin (X, Y)).1 = Y)
    (agree : ∀ q, Off q → (pullIn b).basis q = rec.basis q) :
    let model := spliceRY (pullIn a) rec
    DivEndpointInput Y model ∧ ∀ q, Off q → (pullIn a).basis q = model.basis q := by
  have v := encodedFieldFrame_values false origin X Y rec frame
  have r : regValue fieldR b.basis = centerWord X := by
    rw [← pullIn_regValue_R]
    exact (regValue_congr _ _ _ (fun q hq =>
      agree q (ryWires_off q ((mem_ryWires_iff q).mpr (Or.inl hq))))).trans v.1
  have y : regValue fieldY b.basis = centerWord Y := by
    rw [← pullIn_regValue_Y]
    exact (regValue_congr _ _ _ (fun q hq =>
      agree q (ryWires_off q ((mem_ryWires_iff q).mpr (Or.inr hq))))).trans v.2
  let model := spliceRY (pullIn a) rec
  have modelR : regValue fieldR model.basis = P1Life.oddWord X := by
    dsimp only [model]
    rw [spliceRY_regValue_R, pullIn_regValue_R]
    exact odd.2.1 X r
  have modelY : regValue fieldY model.basis = P1Life.oddWord Y := by
    dsimp only [model]
    rw [spliceRY_regValue_Y, pullIn_regValue_Y]
    exact odd.2.2 Y y
  refine ⟨terminal_div_endpoint_input origin ctx en X Y model rec frame payload
    ⟨rfl, fun q hq => by simp only [model, spliceRY, hq, if_false]⟩ modelR modelY, ?_⟩
  intro q off
  by_cases hq : q ∈ ryWires
  · simp only [model, spliceRY, hq, if_true]
  · simp only [model, spliceRY, hq, if_false]
    exact ((pullIn_agreeRY odd.1).2 q hq).trans (agree q off)

theorem terminal_group_from_match (d : Bool) (x : Nat) (u a b : State)
    (physical : TerminalReadMatch u (pullIn a)) (odd : OddRel P1Life.oddWord P1Life.oddWord a b)
    (atFrame : FrameAt x (if d then 100 else 102) b) (m n : List Bool) :
    run (terminal45 false d) m u = run (group44 d) n u := by
  obtain ⟨origin, X, Y, rec, ctx, en, _, frame, agree⟩ := atFrame
  obtain ⟨ready, reads⟩ := terminal_group_model d a b rec origin X Y odd frame agree
  exact terminal_group_on_caller d u _ origin ctx en X Y ready
    (terminal_union_reads (group45_sites d) (group44_sites d) physical reads) m n

theorem terminal_div_from_match (u a b : State) (m : List Bool)
    (physical : TerminalReadMatch u (pullIn a))
    (odd : OddRel P1Life.oddWord P1Life.oddWord a b)
    (record : ∃ (origin : BasisState) (_ctx : FrontierReplay1591.Context origin),
      origin (base 2400) = true ∧ ∃ X Y rec,
        (Replay5.endPayload true origin (X, Y)).1 = Y ∧
        Rolling1588Frame.EncodedFieldFrame false origin X Y rec ∧
        ∀ q, Off q → (pullIn b).basis q = rec.basis q) :
    ∃ n, run (endpoint45 true) m u = run stockDiv n u := by
  obtain ⟨origin, ctx, en, X, Y, rec, payload, frame, agree⟩ := record
  obtain ⟨ready, reads⟩ := div_endpoint_model a b rec origin ctx en X Y odd frame payload agree
  exact terminal_div_endpoint_on_caller u _ Y ready
    (terminal_union_reads (endpoint45_sites true) stockDiv_sites physical reads) m

theorem terminal_group_read_next (d : Bool) (u a : State) (m : List Bool)
    (physical : TerminalReadMatch u (pullIn a)) :
    TerminalReadMatch (run (group44 d) m u) (pullIn (run (liftF (group44 d)) m a)) := by
  rw [pullIn_liftF]
  exact terminal_read_run (group44 d) (group44_sites d) m physical

theorem terminal_stock_frame17 {s : State} (F : EntryFrame s) (m : List Bool) :
    FrameAt F.x 100 (run (cut eps 17) m s) := by
  obtain ⟨s0, F0, tape, hx, same⟩ := terminal_entry_frame17 F m
  rw [same, ← hx]
  exact (g_R6 s0 F0 tape).1

theorem division_at_cut17 {tStd : State} (F : EntryFrame tStd) (u a17 b17 : State)
    (cut17 : ForwardStockCut tStd 17 a17 b17) (physicalReads : TerminalReadMatch u (pullIn a17)) :
    ∀ tape, ∃ old, run (terminalCandidate true) tape u = run (terminalReference true) old u := by
  obtain ⟨⟨n17, rfl⟩, odd17⟩ := cut17
  apply division_body_on_caller u
  · exact terminal_group_from_match true F.x u a17 _ physicalReads odd17 (terminal_stock_frame17 F n17)
  · intro m n
    have step := terminal_entry_group18 F a17 n17 m odd17
    exact terminal_div_from_match (run (group44 true) m u) (run (liftF (group44 true)) m a17) _ n
      (terminal_group_read_next true u a17 m physicalReads) step.1 step.2

theorem division_terminal_call {tStd : State} (F : EntryFrame tStd)
    (s a b actual : State) (prefixTape : List Bool) {rows : Bank → Nat}
    (phase : actual.phase = s.phase)
    (physical : ∀ q ∈ StairSemanticFinal.callerDomain, actual.basis q =
      s.basis (kernelPlace q))
    (pair : Paired false F.x actual a rows) (cut14 : ForwardStockCut tStd 14 a b) :
    let u := pullState outerPlace (run (terminalBefore true) prefixTape s)
    ∀ tape, ∃ old, run (terminalCandidate true) tape u = run (terminalReference true) old u := by
  intro u
  obtain ⟨old, archive⟩ := terminal_kernel_start_match true phase physical pair prefixTape
  rw [division_before_reference] at archive
  let a17 := run (lastSeg checkpointPrimitives) old a
  have physicalReads : TerminalReadMatch u (pullIn a17) := fun q dom away =>
    terminal_physical_read archive q dom away
  exact division_at_cut17 F u a17 (run (lastSeg checkpointPrimitives) old b)
    (terminal_entry_walk a b old cut14) physicalReads

theorem division_loan_scope (q : Wire)
    (site : q = WidthTerminalHandoff.outer ∨ q = WidthTerminalHandoff.terminal) :
    q ∈ terminalDomain ∧ StairOuterPlacement.fieldPlace q ∉ StockArchiveBanks.archives ∧ Off q := by
  rcases site with rfl | rfl <;>
    rw [terminalDomain_mem, StairPlaceFast.fieldPlace_eqB] <;>
    refine ⟨StairSemanticFinal.callerNat_sound _ (by decide +kernel), by decide +kernel,
      off_of_not_EP _ (by decide +kernel)⟩

theorem division_stock_endpoint_clears (a b rec : State) (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) (en : origin (base 2400) = true)
    (X Y : Fp) (odd : OddRel P1Life.oddWord P1Life.oddWord a b)
    (frame : Rolling1588Frame.EncodedFieldFrame false origin X Y rec)
    (payload : (Replay5.endPayload true origin (X, Y)).1 = Y)
    (agree : ∀ q, Off q → (pullIn b).basis q = rec.basis q)
    (s : State) (reads : TerminalReadMatch s (pullIn a)) (m : List Bool) (q : Wire)
    (site : q = WidthTerminalHandoff.outer ∨ q = WidthTerminalHandoff.terminal) :
    (run stockDiv m s).basis q = false := by
  let model := spliceRY (pullIn a) rec
  obtain ⟨ready, readModel⟩ := div_endpoint_model a b rec origin ctx en X Y odd frame payload agree
  obtain ⟨dom, away, off⟩ := division_loan_scope q site
  have zeroRec : rec.basis q = false := by
    have region : Placement5.zeroRegion (sig q - 16) := by
      rcases site with rfl | rfl <;> unfold Placement5.zeroRegion Placement5.workRegion Placement5.holeRegion <;> decide +kernel
    have same : base (sig q - 16) = sig q := by
      rcases site with rfl | rfl <;> decide +kernel
    have zero := Rolling1588.encoded_zero_region base (base 2409) false ctx.hn (ctx.hp _ (by simp))
      origin ctx.env ctx.legal X Y _ frame _ region
    rw [same] at zero
    change rec.basis (OB5.sig 511 (OB5.sig 511 q)) = false at zero
    rwa [OB5.sig_invol 511 (by decide) q] at zero
  have hry : q ∉ ryWires := by rcases site with rfl | rfl <;> decide +kernel
  have hsr : sig q ∉ fieldR := by rcases site with rfl | rfl <;> decide +kernel
  have modelZero : model.basis q = false := by
    simpa only [model, spliceRY, hry, if_false] using zeroRec
  let endP := renameProgram sig OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan
  let endTape := m.take (measurementCount endP)
  let copyTape := m.drop (measurementCount endP)
  have ep := OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan_frame Y
    (pullState sig model) endTape ready.ready.clean ready.ready.flag ready.y ready.r
    ready.ready.packet ready.ready.work ready.ready.hole
  have afterEnd : (run endP endTape model).basis q = false := by
    have e := ep.2.2 (sig q) hsr
    rw [← run_rename sig (OB5.sig_injective 511 (by decide))] at e
    change (run endP endTape model).basis (OB5.sig 511 (OB5.sig 511 q)) =
      model.basis (OB5.sig 511 (OB5.sig 511 q)) at e
    rw [OB5.sig_invol 511 (by decide) q] at e
    exact e.trans modelZero
  have afterCopy : (run stockDiv m model).basis q = false := by
    have notY : q ∉ fieldY := by rcases site with rfl | rfl <;> decide +kernel
    change (run (endP ++ HalfFieldOB5.copyN) m model).basis q = false
    rw [run_append]
    exact ((copyN_step ctx.hn (run endP endTape model) copyTape).2.1 q notY).trans afterEnd
  have onStock (w : Wire) (hw : w ∈ wires stockDiv) : s.basis w = model.basis w :=
    (reads w (stockDiv_sites.1 hw) (stockDiv_sites.2.2 w hw)).trans
      (readModel w (stockDiv_sites.2.1 w hw))
  by_cases used : q ∈ wires stockDiv
  · exact ((run_local_increment stockDiv s model m onStock).2 q used).trans afterCopy
  · rw [run_preserves_outside _ _ _ _ used]
    exact (reads q dom away).trans ((readModel q off).trans modelZero)

theorem division_terminal_after_clean (q : Wire)
    (site : q = outer ∨ q = terminal) : q ∉ wires (terminalAfter true) := by
  intro hit
  have scan : StairWireCheck.allSites (fun w => (w != outer) && (w != terminal))
      (terminalAfter true) = true := by decide +kernel
  have bad := StairWireCheck.allSites_sound _ _ scan _ hit
  rcases site with rfl | rfl <;> simp at bad

theorem division_clear_from_match (u a b : State) (m : List Bool)
    (physical : TerminalReadMatch u (pullIn a))
    (odd : OddRel P1Life.oddWord P1Life.oddWord a b)
    (record : ∃ (origin : BasisState) (_ctx : FrontierReplay1591.Context origin),
      origin (base 2400) = true ∧ ∃ X Y rec,
        (Replay5.endPayload true origin (X, Y)).1 = Y ∧
        Rolling1588Frame.EncodedFieldFrame false origin X Y rec ∧
        ∀ q, Off q → (pullIn b).basis q = rec.basis q)
    (q : Wire) (site : q = WidthTerminalHandoff.outer ∨ q = WidthTerminalHandoff.terminal) :
    (run stockDiv m u).basis q = false := by
  obtain ⟨origin, ctx, en, X, Y, rec, payload, frame, agree⟩ := record
  exact division_stock_endpoint_clears a b rec origin ctx en X Y odd frame payload agree u physical m q site

theorem division_clear_body {tStd : State} (F : EntryFrame tStd) (u a b : State)
    (cut : ForwardStockCut tStd 17 a b) (physicalReads : TerminalReadMatch u (pullIn a)) :
    ∀ m n q, (q = WidthTerminalHandoff.outer ∨ q = WidthTerminalHandoff.terminal) →
      (run stockDiv n (run (group44 true) m u)).basis q = false := by
  obtain ⟨⟨n17, rfl⟩, odd17⟩ := cut
  intro m n q site
  have step := terminal_entry_group18 F a n17 m odd17
  exact division_clear_from_match (run (group44 true) m u) (run (liftF (group44 true)) m a) _ n
    (terminal_group_read_next true u a m physicalReads) step.1 step.2 q site

def LoanSitesClear (P : Program) (s : State) : Prop :=
  ∀ m q, (q = WidthTerminalHandoff.outer ∨ q = WidthTerminalHandoff.terminal) →
    (run P m s).basis q = false

theorem loan_clear_append (P Q : Program) (s : State)
    (clear : ∀ m n q, (q = WidthTerminalHandoff.outer ∨ q = WidthTerminalHandoff.terminal) →
      (run Q n (run P m s)).basis q = false) : LoanSitesClear (P ++ Q) s := by
  intro m q site
  rw [run_append P Q m s]
  exact clear _ _ q site

theorem division_clear_at_cut {tStd : State} (F : EntryFrame tStd) (u a b : State)
    (cut : ForwardStockCut tStd 17 a b) (reads : TerminalReadMatch u (pullIn a)) :
    LoanSitesClear (terminalReference true) u := by
  rw [terminalReference, if_pos rfl]
  exact loan_clear_append (group44 true) stockDiv u (division_clear_body F u a b cut reads)

theorem division_clear_after_prefix {tStd : State} (F : EntryFrame tStd)
    (s a b actual : State) (prefixTape : List Bool) {rows : Bank → Nat}
    (phase : actual.phase = s.phase)
    (physical : ∀ q ∈ StairSemanticFinal.callerDomain, actual.basis q =
      s.basis (kernelPlace q))
    (pair : Paired false F.x actual a rows) (cut14 : ForwardStockCut tStd 14 a b) :
    let u := pullState outerPlace (run (terminalBefore true) prefixTape s)
    LoanSitesClear (terminalReference true) u := by
  intro u
  obtain ⟨old, archive⟩ := terminal_kernel_start_match true phase physical pair prefixTape
  rw [division_before_reference] at archive
  let a17 := run (lastSeg checkpointPrimitives) old a
  have physicalReads : TerminalReadMatch u (pullIn a17) := fun q dom away =>
    terminal_physical_read archive q dom away
  exact division_clear_at_cut F u a17 (run (lastSeg checkpointPrimitives) old b)
    (terminal_entry_walk a b old cut14) physicalReads

theorem division_place_clear (P : Program) (v : State) (cover : wires P ⊆ terminalDomain)
    (clear : LoanSitesClear P (pullState outerPlace v)) (m : List Bool) (q : Wire)
    (site : q = WidthTerminalHandoff.outer ∨ q = WidthTerminalHandoff.terminal) :
    (run (tail P) m v).basis (outerPlace q) = false := by
  have placed := run_rename_pool outerPlace terminalDomain tail_injective P cover
    m (pullState outerPlace v) v rfl (fun _ _ => rfl)
  exact (placed.2 q (division_loan_scope q site).1).trans (clear m q site)

theorem clear_at_terminal_sites (P : Program) (v : State) (cover : wires P ⊆ terminalDomain)
    (clear : LoanSitesClear P (pullState outerPlace v)) (m : List Bool) :
    (run (tail P) m v).basis terminal = false ∧ (run (tail P) m v).basis outer = false := by
  have atTerminal := division_place_clear P v cover clear m WidthTerminalHandoff.terminal (Or.inr rfl)
  have atOuter := division_place_clear P v cover clear m WidthTerminalHandoff.outer (Or.inl rfl)
  rw [WidthTerminalHandoff.physical_terminal] at atTerminal
  rw [WidthTerminalHandoff.physical_outer] at atOuter
  exact ⟨atTerminal, atOuter⟩

theorem terminal_clean_sequence (P K Q : Program) (s : State) (m : List Bool)
    (mid : ∀ n i, (run K i (run P n s)).basis terminal = false ∧
      (run K i (run P n s)).basis outer = false)
    (last : ∀ q, (q = outer ∨ q = terminal) → q ∉ wires Q) :
    (run (P ++ (K ++ Q)) m s).basis terminal = false ∧
    (run (P ++ (K ++ Q)) m s).basis outer = false := by
  simp only [run_append P, run_append K]
  rw [run_preserves_outside Q _ _ terminal (last _ (Or.inr rfl)),
    run_preserves_outside Q _ _ outer (last _ (Or.inl rfl))]
  exact mid _ _

def OutputSitesClear (P : Program) (s : State) : Prop :=
  ∀ m, (run P m s).basis terminal = false ∧ (run P m s).basis outer = false

theorem sequence_from_logical (P K Q : Program) (s : State) (cover : wires K ⊆ terminalDomain)
    (cuts : ∀ n, LoanSitesClear K (pullState outerPlace (run P n s)))
    (last : ∀ q, (q = outer ∨ q = terminal) → q ∉ wires Q) :
    OutputSitesClear (P ++ (tail K ++ Q)) s :=
  fun m => terminal_clean_sequence P (tail K) Q s m
    (fun n i => clear_at_terminal_sites K (run P n s) cover (cuts n) i) last

theorem division_output_record {tStd : State} (F : EntryFrame tStd)
    (s a b actual : State) {rows : Bank → Nat}
    (phase : actual.phase = s.phase)
    (physical : ∀ q ∈ StairSemanticFinal.callerDomain, actual.basis q = s.basis (kernelPlace q))
    (pair : Paired false F.x actual a rows) (cut14 : ForwardStockCut tStd 14 a b)
    : OutputSitesClear (stockTerminal45 true) s := by
  unfold stockTerminal45
  exact sequence_from_logical (terminalBefore true) (terminalReference true) (terminalAfter true) s
    (terminalReference_sites true) (fun n => division_clear_after_prefix F s a b actual n phase physical pair cut14)
    division_terminal_after_clean

theorem division_terminal_stock_exit {tStd : State} (F : EntryFrame tStd)
    (s a b actual : State) {rows : Bank → Nat}
    (phase : actual.phase = s.phase)
    (physical : ∀ q ∈ StairSemanticFinal.callerDomain, actual.basis q = s.basis (kernelPlace q))
    (pair : Paired false F.x actual a rows) (cut14 : ForwardStockCut tStd 14 a b)
    (tape : List Bool) :
    let out := run (stockTerminal45 true) tape s
    out.basis terminal = false ∧ out.basis outer = false := by
  exact division_output_record F s a b actual phase physical pair cut14 tape

end

end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic MappedCompressed Secp256k1 BalancedField
open StairPacket StairConcreteAssembly StairField2V3Seg StairField2V3RecScratch StairOuterPlacement
open OddStockLockstep StockArchiveBanks StairField2V3Entry

section

attribute [local irreducible] run measurementCount wires

theorem mul_model_from_record (Y : Fp) (a rec : State) (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) (zero : regValue (skywalkSharedField base).a origin = 0)
    (frame : Rolling1588Frame.EncodedCanonicalFrame false origin Y 0 rec)
    (same : ∀ q, Off q → q ∉ fieldR → a.basis q = rec.basis q)
    (value : regValue fieldR a.basis = P1Life.oddWord (Y / 2)) :
    ∃ model, (∀ q, Off q → a.basis q = model.basis q) ∧
      ∀ m, MulEndpointInput (Y / 2) (run HalfFieldOB5.copyN m model) := by
  let model := spliceRY a rec
  let std := run R2SqEp760.center760 [] rec
  have hf := R2SqEp760.center760_frame origin ctx zero Y rec [] frame
  have keeps := Rolling1588Frame.canonical_field_outside false origin ctx zero Y (Y / 2)
    rec std frame hf.2 hf.1
  have modelR : regValue fieldR model.basis = P1Life.oddWord (Y / 2) :=
    (spliceRY_regValue_R a rec).trans value
  have modelY : regValue fieldY model.basis = 0 := by
    dsimp only [model]
    rw [spliceRY_regValue_Y]
    have equal : regValue fieldY a.basis = regValue fieldY std.basis :=
      regValue_congr _ _ _ (fun q hq =>
        have off := ryWires_off q ((mem_ryWires_iff q).mpr (Or.inr hq))
        have away : q ∉ fieldR := fun hr => fieldR_disjoint_fieldY q hr hq
        (same q off away).trans (keeps q away).symm)
    exact equal.trans ((encodedFieldFrame_values false origin (Y / 2) 0 std hf.2).2.trans
      HalfField.centerWord_zero)
  refine ⟨model, ?_, ?_⟩
  · intro q off
    by_cases hq : q ∈ ryWires
    · simp only [model, spliceRY, hq, if_true]
    · simp only [model, spliceRY, hq, if_false]
      exact same q off (fun hr => hq ((mem_ryWires_iff _).mpr (Or.inl hr)))
  · intro m
    let stdCopy := run HalfFieldOB5.copyN m std
    let oddCopy := run HalfFieldOB5.copyN m model
    have stdFrame := (Rolling1588HalfFieldOB5.copy_fill ctx.hn origin (Y / 2) std m hf.2).2
    have copied := copyN_step ctx.hn model m
    have stdKeep := copyN_step ctx.hn std m
    have modelAgree : AgreeRY oddCopy stdCopy := by
      refine ⟨copied.1.trans (hf.1.symm.trans stdKeep.1.symm), ?_⟩
      intro q hq
      have nR : q ∉ fieldR := fun hr => hq ((mem_ryWires_iff _).mpr (Or.inl hr))
      have nY : q ∉ fieldY := fun hy => hq ((mem_ryWires_iff _).mpr (Or.inr hy))
      rw [copied.2.1 q nY, stdKeep.2.1 q nY]
      simpa only [model, spliceRY, hq, if_false] using (keeps q nR).symm
    have r : regValue fieldR oddCopy.basis = P1Life.oddWord (Y / 2) :=
      (regValue_congr _ _ _ (fun q hq => copied.2.1 q (fieldR_disjoint_fieldY q hq))).trans modelR
    have y : regValue fieldY oddCopy.basis = P1Life.oddWord (Y / 2) := by
      rw [copied.2.2, modelY, modelR, Nat.zero_xor]
    exact terminal_mul_endpoint_input origin ctx (Y / 2) oddCopy stdCopy stdFrame modelAgree r y

theorem mul_model_transport (x : Nat) (Y : Fp) (a b : State)
    (joined : AgreeOutsideR a b) (value : regValue fieldR a.basis = P1Life.oddWord (Y / 2))
    (record : ∃ (origin : BasisState) (_ctx : FrontierReplay1591.Context origin),
      origin (base 2400) = true ∧ TraceOK x origin ∧ regValue (skywalkSharedField base).a origin = 0 ∧
      ∃ rec, Rolling1588Frame.EncodedCanonicalFrame false origin Y 0 rec ∧
        ∀ q, Off q → (pullIn b).basis q = rec.basis q) :
    ∃ model, (∀ q, Off q → (pullIn a).basis q = model.basis q) ∧
      ∀ m, MulEndpointInput (Y / 2) (run HalfFieldOB5.copyN m model) := by
  obtain ⟨origin, ctx, _, _, zero, rec, frame, reads⟩ := record
  apply mul_model_from_record Y (pullIn a) rec origin ctx zero frame
  · intro q off away
    have hnot : StairOuterPlacement.fieldPlace q ∉ fieldR := by
      intro hit
      have f := fieldPlace_fix_ryWires _ ((mem_ryWires_iff _).mpr (Or.inl hit))
      exact away (StairField2V3Delta.fieldPlace_injective f ▸ hit)
    exact (joined.2 _ hnot).trans (reads q off)
  · exact (pullIn_regValue_R a).trans value

theorem mul_endpoint_model (k : Nat) {s t : State} (F : ExitFrame k s)
    (agree : AgreeOutsideR t s) (value : regValue fieldR t.basis = P1Life.oddWord (F.Y / 2))
    (tape : List Bool) :
    ∃ model, (∀ q, Off q → (pullIn (run mulP03 tape t)).basis q = model.basis q) ∧
      ∀ m, MulEndpointInput (F.Y / 2) (run HalfFieldOB5.copyN m model) := by
  have joined := mulP03_agree k F agree tape
  exact mul_model_transport F.x F.Y (run mulP03 tape t) (run mulP03 tape s) joined.1
    (joined.2.trans value) (terminal_mul_cut4_record k F tape)

theorem multiplication_group_at_cut7 (k : Nat) {st : State} (F : ExitFrame k st) (u a b : State)
    (physical : TerminalReadMatch u (pullIn a)) (cut7 : TerminalMulCut k st 7 a b)
    (m n : List Bool) : run (terminal45 false false) m u = run (group44 false) n u := by
  obtain ⟨⟨tape, rfl⟩, odd⟩ := cut7
  obtain ⟨origin, ctx, en, trace, X, Y, rec, frame, reads⟩ := terminal_mul_stock_frame7 k F tape
  exact terminal_group_from_match false F.x u a _ physical odd ⟨origin, X, Y, rec, ctx, en, trace, frame, reads⟩ m n

theorem multiplication_at_opening (k : Nat) {tStd tOdd : State} (F : ExitFrame k tStd)
    (agree : AgreeOutsideR tOdd tStd) (value : regValue fieldR tOdd.basis = P1Life.oddWord (F.Y / 2))
    (u : State) (before : List Bool) (actual : TerminalReadMatch u (pullIn (run mulP03 before tOdd))) :
    ∀ tape, ∃ old, run (terminalCandidate false) tape u = run (terminalReference false) old u := by
  obtain ⟨model, modelReads, endpointAdmit⟩ := mul_endpoint_model k F agree value before
  have endpoint (m : List Bool) : ∃ n, run (endpoint45 false) m u = run stockMul n u :=
    terminal_mul_endpoint_on_caller u model (F.Y / 2) endpointAdmit
      (terminal_union_reads (endpoint45_sites false) stockMul_sites actual modelReads) m
  refine multiplication_body_on_caller u endpoint ?_
  intro old m n
  obtain ⟨b, cut7⟩ := terminal_mul_stock_cut7 k F agree value before old
  have stockRead := terminal_read_run stockMul stockMul_sites old actual
  change TerminalReadMatch (run stockMul old u) (run terminalMulStockCore old (pullIn (run mulP03 before tOdd))) at stockRead
  rw [← pullIn_liftF] at stockRead
  exact multiplication_group_at_cut7 k F _ _ b stockRead cut7 m n

theorem terminal_kernel_read_match (d : Bool) {x : Nat} {s actual ref : State} {rows : Bank → Nat}
    (phase : actual.phase = s.phase)
    (physical : ∀ q ∈ StairSemanticFinal.callerDomain, actual.basis q = s.basis (kernelPlace q))
    (pair : Paired false x actual ref rows) (m : List Bool) :
    ∃ n, TerminalReadMatch (pullState outerPlace (run (terminalBefore d) m s))
      (pullIn (run (terminalKernelStart d StairSchedule.paritySetup) n ref)) := by
  obtain ⟨n, matchAt⟩ := terminal_kernel_start_match d phase physical pair m
  exact ⟨n, fun q dom away => terminal_physical_read matchAt q dom away⟩

theorem multiplication_join_read (u t : State) (op prep : List Bool)
    (reads : TerminalReadMatch u (pullIn (run (terminalKernelStart false StairSchedule.paritySetup) prep
      (run StairField2V3Replay.exitReferenceOpening op t)))) :
    ∃ m, TerminalReadMatch u (pullIn (run mulP03 m t)) := by
  refine ⟨WindowFieldJourney.joinTapes StairField2V3Replay.exitReferenceOpening op prep, ?_⟩
  rw [← multiplication_before_reference, WindowFieldJourney.joined]
  exact reads

theorem multiplication_opening_reads {x : Nat} {actual s t : State} {rows : Bank → Nat}
    (phase : actual.phase = s.phase)
    (physical : ∀ q ∈ StairSemanticFinal.callerDomain, actual.basis q = s.basis (kernelPlace q))
    (opened : ∃ op, Paired false x actual (run WindowExitStages.beginR op t) rows)
    (same : ∀ op, run WindowExitStages.beginR op t = run StairField2V3Replay.exitReferenceOpening op t)
    (pre : List Bool) :
    ∃ m, TerminalReadMatch (pullState outerPlace (run (terminalBefore false) pre s)) (pullIn (run mulP03 m t)) := by
  obtain ⟨op, pair⟩ := opened
  rw [same op] at pair
  obtain ⟨prep, reads⟩ := terminal_kernel_read_match false phase physical pair pre
  exact multiplication_join_read _ t op prep reads

theorem multiplication_from_opening_reads (k : Nat) {tStd tOdd : State} (F : ExitFrame k tStd)
    (agree : AgreeOutsideR tOdd tStd) (value : regValue fieldR tOdd.basis = P1Life.oddWord (F.Y / 2))
    (u : State) (h : ∃ m, TerminalReadMatch u (pullIn (run mulP03 m tOdd))) :
    ∀ tape, ∃ old, run (terminalCandidate false) tape u = run (terminalReference false) old u := by
  obtain ⟨m, reads⟩ := h
  exact multiplication_at_opening k F agree value u m reads

theorem multiplication_terminal_call (k : Nat) {tStd tOdd : State} (F : ExitFrame k tStd)
    (agree : AgreeOutsideR tOdd tStd)
    (value : regValue fieldR tOdd.basis = P1Life.oddWord (F.Y / 2))
    (s : State) (opening prefixTape : List Bool)
    (phase : (run WindowExitStages.beginW opening tOdd).phase = s.phase)
    (physical : ∀ q ∈ StairSemanticFinal.callerDomain,
      (run WindowExitStages.beginW opening tOdd).basis q = s.basis (kernelPlace q)) :
    let u := pullState outerPlace (run (terminalBefore false) prefixTape s)
    ∀ tape, ∃ old, run (terminalCandidate false) tape u = run (terminalReference false) old u := by
  intro u
  exact multiplication_from_opening_reads k F agree value u
    (multiplication_opening_reads phase physical (WindowExitStages.begin_pairNC k F agree opening)
      (WindowExitStages.begin_recordNC k F agree) prefixTape)

end

end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic MappedCompressed Secp256k1
open StairPacket StairConcreteAssembly StairField2V3Seg StairField2V3Delta StairField2V3LastRecX
open StairOuterPlacement StairSemanticFinal OddStockLockstep StockArchiveBanks StairField2V3Entry
open StairField2V3Replay StairField2V3ExitPlanR StairField13V3Clean

section

attribute [local irreducible] run measurementCount wires

theorem terminal_reference_clear (d : Bool) :
    wires (liftF (terminalReference d)) ⊆ callerDomain ∧ ExteriorPorts.Clear (liftF (terminalReference d)) := by
  have split (P Q : Program) (p : TerminalSites P) (q : TerminalSites Q) :
      TerminalSites (P ++ Q) := by
    constructor
    · rw [wires_append]
      exact Finset.union_subset p.1 q.1
    · constructor
      · intro w hw
        rw [wires_append] at hw
        exact (Finset.mem_union.mp hw).elim (p.2.1 w) (q.2.1 w)
      · intro w hw
        rw [wires_append] at hw
        exact (Finset.mem_union.mp hw).elim (p.2.2 w) (q.2.2 w)
  have h : TerminalSites (terminalReference d) := by
    cases d
    · exact split _ _ stockMul_sites (group44_sites false)
    · exact split _ _ (group44_sites true) stockDiv_sites
  have geom : liftF (terminalReference d) =
      renameProgram StairOuterPlacement.fieldPlace (terminalReference d) :=
    ExteriorPorts.placedShape _
  constructor
  · intro w hw
    rw [geom, renameProgram_support] at hw
    obtain ⟨q, used, rfl⟩ := Finset.mem_image.mp hw
    exact (terminalDomain_mem q).mp (h.1 used)
  · intro w archive hw
    rw [geom, renameProgram_support] at hw
    obtain ⟨q, used, rfl⟩ := Finset.mem_image.mp hw
    exact h.2.2 q used archive

theorem multiplication_after_kernel :
    terminalAfter false = kernel (terminalMulSuffix WindowFieldParity.setup) := by
  simp only [terminalAfter, terminalMulSuffix, low, openTerminal, kernel, tail, Forward1541Tape.tail_eq,
    Bool.false_eq_true, if_false, Six505.rename_append, List.append_assoc]

theorem multiplication_after_pair {x : Nat} {a r : State} {rows : Bank → Nat}
    (pair : Paired false x a r rows) (m : List Bool) :
    ∃ n, Paired false x (run (terminalMulSuffix WindowFieldParity.setup) m a)
      (run (terminalMulSuffix StairSchedule.paritySetup) n r) rows := by
  let P := StairSchedule.fieldRename FourScratchWindow.unprefix
  let Q := (StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram) ++
    liftF (StairSchedule.reverseLast checkpointPrimitives)
  have hP := ExteriorPorts.fieldRename_free ExteriorPorts.unprefixSafe
  have hQ : ExteriorPorts.Clear Q := by
    apply ExteriorPorts.both
    · exact ExteriorPorts.both WindowExitOuter.hostedX
        (ExteriorPorts.fieldRename_free ExteriorPorts.clearSafe)
    · simpa only [liftF, ExteriorPorts.placedShape] using
        ExteriorPorts.fieldMapped ExteriorPorts.reverseLast
  simpa only [terminalMulSuffix, P, Q, List.append_assoc] using
    paired_terminal_setup P Q hP hQ pair m

theorem multiplication_after_domain :
    wires (terminalMulSuffix WindowFieldParity.setup) ⊆ callerDomain :=
  allCaller_sound _ (by decide +kernel)

/-- The stock endpoint and reverse walk produce the exact B12 frame, with
the encoded archive carried by the real point circuit. -/
theorem multiplication_terminal_exit_frame (k : Nat) {tStd tOdd : State} (F : ExitFrame k tStd)
    (agree : AgreeOutsideR tOdd tStd)
    (value : regValue fieldR tOdd.basis = P1Life.oddWord (F.Y / 2))
    (s : State) (opening m : List Bool)
    (phase : (run WindowExitStages.beginW opening tOdd).phase = s.phase)
    (physical : ∀ q ∈ callerDomain,
      (run WindowExitStages.beginW opening tOdd).basis q = s.basis (kernelPlace q)) :
    let out := run (stockTerminal45 false) m s
    ∃ a b rec,
      Forward1541Tape.PlacedMatch out a ∧ Forward1541Tape.ArchiveParityMatch out a ∧
      TerminalMulCut k tStd 11 a b ∧
      FrameAt F.x 100 rec ∧ AgreeOutside (Δv 12) b rec ∧ CvX F.x 12 b.basis rec.basis ∧
      StairField2V3Win.WinT F.x rec := by
  intro out
  let start := terminalKernelStart false WindowFieldParity.setup
  let core := liftF (terminalReference false)
  let suffix := terminalMulSuffix WindowFieldParity.setup
  let pre := m.take (measurementCount (terminalBefore false))
  let rest := m.drop (measurementCount (terminalBefore false))
  let tape := rest.take (measurementCount (tail (terminalReference false)))
  let last := rest.drop (measurementCount (tail (terminalReference false)))
  obtain ⟨openingRef, p0⟩ := WindowExitStages.begin_pairNC k F agree opening
  rw [WindowExitStages.begin_recordNC k F agree openingRef] at p0
  obtain ⟨prep, p4⟩ := terminal_kernel_start_pair false p0 pre
  let before := WindowFieldJourney.joinTapes StairField2V3Replay.exitReferenceOpening openingRef prep
  have prepEq : run mulP03 before tOdd =
      run (terminalKernelStart false StairSchedule.paritySetup) prep
        (run StairField2V3Replay.exitReferenceOpening openingRef tOdd) := by
    rw [← multiplication_before_reference]
    simp only [before, WindowFieldJourney.joined]
  rw [← prepEq] at p4
  have p8 := p4.through core (terminal_reference_clear false).2 tape
  obtain ⟨after, p11⟩ := multiplication_after_pair p8 last
  let endTape := tape.take (measurementCount (liftF terminalMulStockCore))
  let groupTape := tape.drop (measurementCount (liftF terminalMulStockCore))
  obtain ⟨b7, odd7⟩ := terminal_mul_stock_cut7 k F agree value before endTape
  have odd8 := terminal_mul_stock_cut8 k F _ b7 groupTape odd7
  have odd11 := terminal_mul_stock_cut11 k _ _ after odd8
  obtain ⟨⟨stdTape, stdRun⟩, odd⟩ := odd11
  obtain ⟨rec, frame, same, cv, win⟩ := terminal_exit_frame11 k F stdTape
  have full := terminal_match_all_run start (terminal_kernel_start_domain false) pre phase physical
  have middle := terminal_match_all_run core (terminal_reference_clear false).1 tape full.1 full.2
  have finish := terminal_match_all_run suffix multiplication_after_domain last middle.1 middle.2
  have eqOut : out = run (kernel suffix) last (run (kernel core) tape (run (kernel start) pre s)) := by
    change run (stockTerminal45 false) m s = _
    rw [stockTerminal45, run_append (terminalBefore false), run_append (tail (terminalReference false))]
    change run (terminalAfter false) last
      (run (tail (terminalReference false)) tape (run (terminalBefore false) pre s)) = _
    rw [multiplication_after_kernel, terminal_before_kernel, tail, Forward1541Tape.tail_eq]
    rfl
  rw [← eqOut] at finish
  have linked := full_to_paired_match finish.1 finish.2 p11
  have refRun : run core tape (run mulP03 before tOdd) =
      run (liftF terminalMulStockGroup) groupTape
        (run (liftF terminalMulStockCore) endTape (run mulP03 before tOdd)) := by
    change run (liftF (terminalMulStockCore ++ terminalMulStockGroup)) tape _ = _
    rw [liftF_append, run_append]
  rw [refRun] at linked
  rw [stdRun] at odd
  exact ⟨_, _, rec, linked.1, linked.2, ⟨⟨stdTape, rfl⟩, odd⟩, frame, same, cv, win⟩

end

end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1
open StairPacket StairConcreteAssembly StairPhysicalLayout StairSemanticFinal
open StairField2V3Seg StairField2V3RecScratch StairField2V3Couple StairField2V3Delta
open StairField2V3LastRecX StairOuterPlacement OddStockLockstep StockArchiveBanks
open StairField2V3Replay StairField2V3ExitPlanR

section

attribute [local irreducible] run measurementCount wires

theorem terminal_bracket_from_frame (x : Nat) (s a b rec : State)
    (placed : Forward1541Tape.PlacedMatch s a)
    (archive : Forward1541Tape.ArchiveParityMatch s a)
    (odd : OddRel P1Life.oddWord P1Life.oddWord a b)
    (frame : FrameAt x 100 rec) (agree : AgreeOutside (Δv 12) b rec)
    (cv : CvX x 12 b.basis rec.basis) (win : StairField2V3Win.WinT x rec) :
    BracketInput 12 s ∧ s.basis terminal = false ∧ prefixCodeAt x s := by
  have code := prefixCode_placed 12 x (by decide) a b rec s odd agree win placed
  have ready := bracketInput_placed 12 100 x (by decide) a b rec s odd cv frame agree placed archive code
  have loan := WidthTerminalHandoff.terminal_from_frame x 100 a b rec odd frame agree
  obtain ⟨dom, noArchive, _⟩ := division_loan_scope WidthTerminalHandoff.terminal (Or.inr rfl)
  have physical := terminal_physical_zero placed WidthTerminalHandoff.terminal dom noArchive loan
  exact ⟨ready.1, by simpa only [WidthTerminalHandoff.physical_terminal] using physical, code⟩

theorem opening_terminal_holders (k : Nat) {tStd tOdd : State} (F : ExitFrame k tStd)
    (agree : AgreeOutsideR tOdd tStd) (s : State) (opening : List Bool)
    (physical : ∀ q ∈ callerDomain,
      (run WindowExitStages.beginW opening tOdd).basis q = s.basis (kernelPlace q)) :
    s.basis outer = false ∧ s.basis terminal = false := by
  have outerSite : WidthTerminalHandoff.outer ∈ callerDomain :=
    callerNat_sound _ (by decide +kernel)
  have terminalSite : WidthTerminalHandoff.terminal ∈ callerDomain :=
    callerNat_sound _ (by decide +kernel)
  have outerPhysical : kernelPlace WidthTerminalHandoff.outer = outer := by
    rw [StairPlaceFast.kernelPlace_eqB]
    decide +kernel
  have one := (physical _ outerSite).symm.trans
    (WidthTerminalHandoff.mul_opening_clears k F agree opening _ (Or.inl rfl))
  have two := (physical _ terminalSite).symm.trans
    (WidthTerminalHandoff.mul_opening_clears k F agree opening _ (Or.inr rfl))
  exact ⟨by simpa only [outerPhysical] using one,
    by simpa only [WidthTerminalHandoff.terminal_kernel] using two⟩

def multiplicationPrior {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) : Program :=
  beforeDivision (.some hc) cx cy ++ divisionStock ++ beforeSquare ++
    squareStock (ReflectionE1.correction cx) ++ afterSquare

theorem multiplication_first_step {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    FieldStep (multiplicationPrior hc) multiplicationFirstStock multiplicationFirst
      (placeState outer) signCleared := by
  intro b R s reach fresh
  obtain ⟨tStd, F, tOdd, opening, agree, value, phase, physical⟩ := reached_mul_opening hc b R s reach
  obtain ⟨cleanOuter, cleanTerminal⟩ := opening_terminal_holders cx.val F agree s opening physical
  refine multiplication_first_run s fresh cleanOuter cleanTerminal ?_ ?_
  · intro tape
    exact held_terminal_replay false s tape
      (multiplication_terminal_call cx.val F agree value s opening _ phase physical)
  · intro tape
    obtain ⟨a, std, rec, placed, archive, cut11, frame, same, cv, win⟩ :=
      multiplication_terminal_exit_frame cx.val F agree value s opening tape phase physical
    obtain ⟨ready, loan, _⟩ :=
      terminal_bracket_from_frame F.x _ a std rec placed archive cut11.2 frame same cv win
    exact ⟨ready, loan⟩

theorem reached_multiplication_rows {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (b : Bool) (R : Point) (s : State)
    (reach : Reached (multiplicationPrior hc ++ multiplicationFirstStock) b R s) :
    ∃ (tStd : State) (F : ExitFrame cx.val tStd) (a std : State),
      Forward1541Tape.PlacedMatch s a ∧ Forward1541Tape.ArchiveParityMatch s a ∧
      TerminalMulCut cx.val tStd 11 a std ∧ prefixCodeAt F.x s := by
  obtain ⟨initial, records, encoded, eq⟩ := reach
  let before := records.take (measurementCount (multiplicationPrior hc))
  let last := records.drop (measurementCount (multiplicationPrior hc))
  let v := run (multiplicationPrior hc) before initial
  have atOpen : Reached (multiplicationPrior hc) b R v :=
    ⟨initial, before, encoded, rfl⟩
  have arrived : run (stockTerminal45 false) last v = s := by
    rw [run_append, multiplication_first_stock_shape] at eq
    exact eq
  obtain ⟨std, F, odd, opening, agree, value, phase, physical⟩ := reached_mul_opening hc b R v atOpen
  obtain ⟨a, b', rec, placed, archive, cut11, frame, same, cv, win⟩ :=
    multiplication_terminal_exit_frame cx.val F agree value v opening last phase physical
  rw [arrived] at placed archive
  have code := prefixCode_placed 12 F.x (by decide) a b' rec s cut11.2 same win placed
  exact ⟨std, F, a, b', placed, archive, cut11, code⟩

def divisionTerminalPrior {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) : Program :=
  beforeDivision (.some hc) cx cy ++ divisionFirstStock ++ divisionRowsStock

/-- The row exit includes a witness for the real custom archive and the
canonical stock tape. A filtered field view alone omits the setup inputs. -/
def DivisionTerminalAnchor (s : State) : Prop :=
  ∃ (tStd : State) (F : EntryFrame tStd) (a b actual : State) (rows : Bank → Nat),
    actual.phase = s.phase ∧
    (∀ q ∈ callerDomain, actual.basis q = s.basis (kernelPlace q)) ∧
    Paired false F.x actual a rows ∧ ForwardStockCut tStd 14 a b

theorem division_end_step_from_reached_cut {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (anchor : ∀ b R s, Reached (divisionTerminalPrior hc) b R s → DivisionTerminalAnchor s) :
    FieldStep (divisionTerminalPrior hc) divisionEndStock divisionEnd signCleared (placeState outer) := by
  intro b R s reach fresh
  obtain ⟨tStd, F, a, std, actual, rows, phase, physical, pair, cut14⟩ := anchor b R s reach
  obtain ⟨⟨tape, stdRun⟩, odd⟩ := cut14
  have restored : ForwardStockCut tStd 14 a std := ⟨⟨tape, stdRun⟩, odd⟩
  obtain ⟨rec, g, rel⟩ := terminal_entry_frame14 F tape
  have rel' : RelX F.x 12 std rec := stdRun.symm ▸ rel
  obtain ⟨placed, archive⟩ := full_to_paired_match phase physical pair
  obtain ⟨ready, loan, _⟩ :=
    terminal_bracket_from_frame F.x s a std rec placed archive odd g.1 rel'.1 rel'.2 g.2.2
  refine division_end_run s fresh ready loan ?_ ?_
  · intro fresh
    exact held_terminal_replay true s fresh
      (division_terminal_call F s a std actual _ phase physical pair restored)
  · exact division_terminal_stock_exit F s a std actual phase physical pair restored

end

end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1
open StairPacket StairConcreteAssembly StairSemanticFinal StairOuterPlacement
open OddStockLockstep StockArchiveBanks Forward1541Tape

section

attribute [local irreducible] run measurementCount wires

def DivisionSeed (s : State) : Prop :=
  ∃ (tStd : State) (F : EntryFrame tStd) (a b actual : State) (rows : Bank → Nat),
    actual.phase = s.phase ∧
    (∀ q ∈ callerDomain, actual.basis q = s.basis (kernelPlace q)) ∧
    Paired false F.x actual a rows ∧ ForwardStockCut tStd 4 a b

def terminalArchiveView (s a : State) : State :=
  ⟨s.phase, fun q => if q ∈ archives then s.basis (kernelPlace q) else a.basis q⟩

theorem division_terminal_keep_pair {x : Nat} {rows : Bank → Nat} {s out a a14 actual : State}
    (reads : ∀ q ∈ callerDomain, actual.basis q = s.basis (kernelPlace q))
    (pair : Paired false x actual a rows)
    (placed : PlacedMatch out a14) (archive : ArchiveStateSame s out)
    (recordArchive : ∀ q ∈ archives, a14.basis q = a.basis q) :
    Paired false x (terminalArchiveView out a14) a14 rows ∧
      ∀ q ∈ callerDomain, (terminalArchiveView out a14).basis q = out.basis (kernelPlace q) := by
  have block (bank : Bank) (j : Fin 16) : siteAt bank j ∈ callerDomain := by
    have checkAll : ∀ v : Bank, ∀ i : Fin 16, callerNat (siteAt v i) = true := by decide +kernel
    exact callerNat_sound _ (checkAll bank j)
  refine ⟨⟨⟨placed.1.symm, ?_⟩, pair.labels, ?_, ?_⟩, ?_⟩
  · intro q away
    change q ∉ archives at away
    simp only [terminalArchiveView, away, if_false]
  · intro bank j
    change (terminalArchiveView out a14).basis (siteAt bank j) = _
    rw [show (terminalArchiveView out a14).basis (siteAt bank j) =
      out.basis (kernelPlace (siteAt bank j)) by
        simp only [terminalArchiveView, StockArchiveBanks.mem, if_true]]
    exact (archive _ (StockArchiveBanks.mem bank j)).trans
      ((reads _ (block bank j)).symm.trans (pair.custom bank j))
  · intro bank j
    exact (recordArchive _ (StockArchiveBanks.mem bank j)).trans (pair.stock bank j)
  · intro q domain
    by_cases used : q ∈ archives
    · simp only [terminalArchiveView, used, if_true]
    · simpa only [terminalArchiveView, used, if_false] using placed.2 q domain used

theorem division_terminal_anchor_from_stock_rows {cx cy : Fp}
    (hc : curve.toAffine.Nonsingular cx cy)
    (seed : ∀ b R s, Reached (beforeDivision (.some hc) cx cy ++ divisionFirstStock) b R s → DivisionSeed s)
    (enabled : Bool) (R : Point) (out : State)
    (reached : Reached (divisionTerminalPrior hc) enabled R out) : DivisionTerminalAnchor out := by
  obtain ⟨init, tape, enc, same⟩ := reached
  let P := beforeDivision (.some hc) cx cy ++ divisionFirstStock
  let first := tape.take (measurementCount P)
  let last := tape.drop (measurementCount P)
  let s := run P first init
  have hseed : Reached P enabled R s := ⟨init, first, enc, rfl⟩
  have outEq : run divisionRowsStock last s = out := by
    change run (P ++ divisionRowsStock) tape init = out at same
    rw [run_append] at same
    exact same
  obtain ⟨tStd, F, a, std, actual, labels, phase, reads, pair, atFour⟩ := seed enabled R s hseed
  obtain ⟨placed, archive⟩ := full_to_paired_match phase reads pair
  obtain ⟨a14, std14, matchOut, _, atEnd, native, packed⟩ :=
    forwardStockRowsFrom4 F forwardSignHandoffs s a std placed archive atFour last
  rw [outEq] at matchOut packed
  obtain ⟨samePair, actualRead⟩ := division_terminal_keep_pair reads pair matchOut packed native
  exact ⟨tStd, F, a14, std14, terminalArchiveView out a14, labels, rfl, actualRead, samePair, atEnd⟩

theorem division_end_step_from_stock_rows {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (seed : ∀ b R s, Reached (beforeDivision (.some hc) cx cy ++ divisionFirstStock) b R s → DivisionSeed s) :
    FieldStep (divisionTerminalPrior hc) divisionEndStock divisionEnd signCleared (placeState outer) :=
  division_end_step_from_reached_cut hc (division_terminal_anchor_from_stock_rows hc seed)

end

end ECDSAAdd.Entrant.Point1541


set_option Elab.async false
set_option stderrAsMessages false

def geometryMarker (label : String) : IO Unit := do
  let ticks ← IO.monoMsNow
  let err ← IO.getStderr
  err.putStrLn s!"entry geometry ms={ticks} {label}"
  err.flush

namespace ECDSAAdd.Entrant.Canonical1541EarlyGeometry

open ECDSAAdd Arithmetic MappedCompressed
open StairPacket StairPhysicalLayout StairOuterPlacement StairField2V3Delta

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

abbrev address := WindowFieldParity.addr
def earlyAddresses : List Wire := (List.range 672).map address
def disturbed : List Wire :=
  (futurePayload 87).map fieldPlace ++ StairField2V3JuncRef.pk84 ++ StairField2V3JuncRef.Zref


theorem separation :
    (WindowBankCheck.maskOf earlyAddresses &&& WindowBankCheck.maskOf disturbed) = 0 := by
  decide +kernel


theorem placement :
    (List.range 672).all (fun i =>
      decide (OB5.sig 424 (address i) = NewHistory5.payloadWire base i)) = true := by
  decide +kernel


theorem away (q : Wire) (hq : q ∈ earlyAddresses) : q ∉ disturbed := by
  intro used
  have h := congrArg (fun n : Nat => n.testBit q) separation
  simp only [Nat.testBit_and, WindowBankCheck.testBit_maskOf hq,
    WindowBankCheck.testBit_maskOf used, Bool.and_self, Nat.zero_testBit] at h
  exact Bool.noConfusion h

theorem excludeParts (q : Wire) (future packet cleared : List Wire)
    (unused : q ∉ future ++ packet ++ cleared) :
    q ∉ future.toFinset ∧ q ∉ packet ∧ q ∉ cleared := by
  simpa only [List.mem_append, List.mem_toFinset, not_or, and_assoc] using unused


theorem earlyGeometry (i : Fin 672) :
    address i.val ∉ Δv 87 ∧ address i.val ∉ StairField2V3JuncRef.pk84 ∧
    address i.val ∉ StairField2V3JuncRef.Zref ∧
    Rolling1588Lifetime.phaseHost (address i.val) = address i.val ∧
    OB5.sig 424 (address i.val) = NewHistory5.payloadWire base i.val := by
  have hi := List.mem_range.mpr i.isLt
  have unused := away (address i.val) (List.mem_map.mpr ⟨i.val, hi, rfl⟩)
  have payload : address i.val ∈ FrontierEntry1591Kernel.payloadControls := by
    change address i.val ∈ (List.range 816).map address
    exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr (Nat.lt_trans i.isLt (by decide)), rfl⟩
  have fixed := StairField2V3JuncRef.ph_controls _ payload
  have put := of_decide_eq_true (List.all_eq_true.mp placement i.val hi)
  obtain ⟨keepFuture, keepPacket, keepCleared⟩ :=
    excludeParts (address i.val) ((futurePayload 87).map fieldPlace)
      StairField2V3JuncRef.pk84 StairField2V3JuncRef.Zref unused
  exact ⟨keepFuture, keepPacket, keepCleared, fixed, put⟩


end ECDSAAdd.Entrant.Canonical1541EarlyGeometry

set_option Elab.async false
set_option stderrAsMessages false

namespace ECDSAAdd.Entrant.Canonical1541Raw425Explicit

open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1
open StairField2V3Seg StairConcreteAssembly TraceParity5

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
attribute [local irreducible] run Rolling1588.allEncode W.compactSkywalkForward

theorem recordedSign (x i : Nat) (hi : i < 425) :
    (StairField2V3JuncRefWalk.cw x i).2 = rawS x i := by
  simp only [rawS, SkywalkTrace.trace_getD_code 512 _ i (by omega : i < 512)]

theorem stockRaw425 (x : Nat) (t0 : State)
    (hadmission1541 : StairField2V3Final.Adm StairField2V3JuncSel2.ExtraSel x t0) :
    ∃ raw : State,
      (∀ q, t0.basis (Rolling1588Lifetime.phaseHost q) =
        (run (Rolling1588.allEncode base true 84) [] raw).basis (OB5.sig 424 q)) ∧
      NewHistory5.RawLegal base 84 raw.basis ∧
      ∀ i, i < 425 → raw.basis (base (1028 + i)) = rawS x i := by
  obtain ⟨s1, first, _, oldPacket, _⟩ := StairField2V3JuncRef.adm_closed _ x t0 hadmission1541
  obtain ⟨pPositive, pOdd, _, _⟩ := StackOB5.prime_facts x hadmission1541.1 hadmission1541.2.1
  refine ⟨run (W.compactSkywalkForward base 1 424) [] s1, oldPacket, ?_, ?_⟩
  · intro j hj
    exact W.stage_group_legal base base_pool_nodup x ECDSAAdd.p 425 (5 * j)
      pPositive pOdd (by omega) (by decide)
      (run (W.compactSkywalkForward base 1 424) [] s1).basis
      (StairField2V3JuncRefWalk.stage425 x hadmission1541.1 hadmission1541.2.1 s1 first).2
  · intro i hi
    exact (StairField2V3JuncRefWalk.raw425_past x hadmission1541.1 hadmission1541.2.1 s1 first i hi).2.trans
      (recordedSign x i hi)


end ECDSAAdd.Entrant.Canonical1541Raw425Explicit

set_option Elab.async false
set_option stderrAsMessages false

def parityMarker (label : String) : IO Unit := do
  let ticks ← IO.monoMsNow
  let err ← IO.getStderr
  err.putStrLn s!"packet parity ms={ticks} {label}"
  err.flush


namespace ECDSAAdd.Entrant.Canonical1541StockParity

open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1
open StairPacket StockArchiveBanks ExteriorDivReady StairConcreteAssembly
open StairPhysicalLayout StairOuterPlacement StairField2V3Seg StairField2V3Delta TraceParity5

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
attribute [local irreducible] run measurementCount wires Rolling1588.allEncode W.compactSkywalkForward
  StairField2V3Entry.selJ0 xorRange recVal

abbrev addr := WindowFieldParity.addr

def signHost : Wire := base 510


theorem earlyGeometry : ∀ i : Fin 672,
    addr i.val ∉ Δv 87 ∧ addr i.val ∉ StairField2V3JuncRef.pk84 ∧
    addr i.val ∉ StairField2V3JuncRef.Zref ∧
    Rolling1588Lifetime.phaseHost (addr i.val) = addr i.val ∧
    OB5.sig 424 (addr i.val) = NewHistory5.payloadWire base i.val :=
  Canonical1541EarlyGeometry.earlyGeometry


theorem endGeometry : ∀ i : Fin 8,
    addr (8 * 84 + i.val) ∈ StairField2V3JuncRef.pk84 := by
  decide +kernel


theorem hostGeometry : signHost ∈ futurePayload 87 ∧ fieldPlace signHost = signHost := by
  decide +kernel


theorem encode_eq (n : Nat) :
    Rolling1588.allEncodeCut base 0 n = Rolling1588.allEncode base true n := by
  induction n with
  | zero => simp only [Rolling1588.allEncodeCut, Rolling1588.allEncode]
  | succ n ih => simp only [Rolling1588.allEncodeCut, Rolling1588.allEncode, ih,
      Nat.zero_le, decide_true]


theorem xorRange_of_packets (n w v : Nat) (payload signs : Nat → Bool)
    (early : ∀ j, j < n → xorRange w (fun i => payload (w * j + i)) =
      xorRange v (fun i => signs (v * j + i)))
    (last : xorRange w (fun i => payload (w * n + i)) =
      xorRange v (fun i => signs (v * n + i))) :
    xorRange ((n + 1) * w) payload = xorRange ((n + 1) * v) signs := by
  have packets (j : Nat) (hj : j < n + 1) : xorRange w (fun i => payload (w * j + i)) =
      xorRange v (fun i => signs (v * j + i)) := by
    by_cases before : j < n
    · exact early j before
    · have equal : j = n := by omega
      subst j
      exact last
  exact (xorRange_group (n + 1) w payload).trans
    ((xorRange_congr (n + 1) (fun j => xorRange w (fun i => payload (w * j + i)))
      (fun j => xorRange v (fun i => signs (v * j + i))) packets).trans
      (xorRange_group (n + 1) v signs).symm)


theorem xorRange_680_425 (payload signs : Nat → Bool)
    (early : ∀ j, j < 84 → xorRange 8 (fun i => payload (8 * j + i)) =
      xorRange 5 (fun i => signs (5 * j + i)))
    (last : xorRange 8 (fun i => payload (8 * 84 + i)) =
      xorRange 5 (fun i => signs (5 * 84 + i))) :
    xorRange 680 payload = xorRange 425 signs := by
  change xorRange ((84 + 1) * 8) payload = xorRange ((84 + 1) * 5) signs
  exact xorRange_of_packets 84 8 5 payload signs early last


theorem xorPacket_transport (a b p q : Nat → Bool)
    (payload : ∀ i, i < 8 → a i = p i) (encoded : xorRange 8 p = xorRange 5 q)
    (signs : ∀ i, i < 5 → q i = b i) : xorRange 8 a = xorRange 5 b :=
  (xorRange_congr 8 a p payload).trans (encoded.trans (xorRange_congr 5 q b signs))


theorem encoded_packet_parity (raw : State) (n j : Nat) (bound : 5 * n ≤ 512)
    (hj : j < n) (legal : NewHistory5.RawLegal base n raw.basis) :
    xorRange 8 (fun i => (run (Rolling1588.allEncode base true n) [] raw).basis
      (NewHistory5.payloadWire base (8 * j + i))) =
      xorRange 5 (fun i => raw.basis (base (1028 + 5 * j + i))) :=
  (congrArg (fun p : Program => xorRange 8 (fun i =>
    (run p [] raw).basis (NewHistory5.payloadWire base (8 * j + i)))) (encode_eq n)).symm.trans
      (StairField2V3LastRecXPar.cut_packet_parity base 0 base_pool_nodup n j bound hj raw legal)


theorem earlyStockPacket (x : Nat) (s t0 raw : State)
    (hold : ∀ q, q ∉ Δv 87 → q ∉ StairField2V3JuncRef.pk84 →
      s.basis q = if q ∈ StairField2V3JuncRef.Zref then false else t0.basis q)
    (oldPacket : ∀ q, t0.basis (Rolling1588Lifetime.phaseHost q) =
      (run (Rolling1588.allEncode base true 84) [] raw).basis (OB5.sig 424 q))
    (legal : NewHistory5.RawLegal base 84 raw.basis)
    (rawSign : ∀ i, i < 425 → raw.basis (base (1028 + i)) = rawS x i)
    (j : Nat) (hj : j < 84) :
    xorRange 8 (fun i => s.basis (addr (8 * j + i))) =
      xorRange 5 (fun i => rawS x (5 * j + i)) := by
  let encoded := (run (Rolling1588.allEncode base true 84) [] raw).basis
  have hPayload (i : Nat) (hi : i < 8) :
      s.basis (addr (8 * j + i)) = encoded (NewHistory5.payloadWire base (8 * j + i)) := by
    let k : Fin 672 := ⟨8 * j + i, by omega⟩
    obtain ⟨awayD, awayP, awayZ, phase, substSite⟩ := earlyGeometry k
    have keep : s.basis (addr k.val) = t0.basis (addr k.val) :=
      (hold (addr k.val) awayD awayP).trans (if_neg awayZ)
    exact keep.trans ((congrArg t0.basis phase.symm).trans
      ((oldPacket (addr k.val)).trans (congrArg encoded substSite)))
  have hSign (i : Nat) (hi : i < 5) :
      raw.basis (base (1028 + 5 * j + i)) = rawS x (5 * j + i) :=
    (congrArg (fun n => raw.basis (base n)) (Nat.add_assoc 1028 (5 * j) i)).trans
      (rawSign (5 * j + i) (by omega))
  exact xorPacket_transport
    (fun i => s.basis (addr (8 * j + i))) (fun i => rawS x (5 * j + i))
    (fun i => encoded (NewHistory5.payloadWire base (8 * j + i)))
    (fun i => raw.basis (base (1028 + 5 * j + i))) hPayload
    (encoded_packet_parity raw 84 j (by decide) hj legal) hSign


theorem lastStockPacket (x : Nat) (s : State) (origin : BasisState)
    (trace : TraceOK x origin)
    (newPacket : ∀ q ∈ StairField2V3JuncRef.pk84, s.basis q = recVal origin q) :
    xorRange 8 (fun i => s.basis (addr (8 * 84 + i))) =
      xorRange 5 (fun i => rawS x (5 * 84 + i)) := by
  let src : State := ⟨false, origin⟩
  let encoded := (run (Rolling1588.allEncode base true 102) [] src).basis
  have hPayload (i : Nat) (hi : i < 8) :
      s.basis (addr (8 * 84 + i)) = encoded (NewHistory5.payloadWire base (8 * 84 + i)) := by
    let k := 8 * 84 + i
    have site : OB5.sig 511 (addr k) = NewHistory5.payloadWire base k :=
      OB5.sig_invol 511 (by decide) (NewHistory5.payloadWire base k)
    have current : s.basis (addr k) = recVal origin (addr k) :=
      newPacket (addr k) (endGeometry ⟨i, hi⟩)
    have code : recVal origin (addr k) = encoded (OB5.sig 511 (addr k)) :=
      StairField2V3LastRec.recVal_defLR origin (addr k)
    exact current.trans (code.trans (congrArg encoded site))
  have hSign (i : Nat) (hi : i < 5) :
      origin (base (1028 + 5 * 84 + i)) = rawS x (5 * 84 + i) :=
    (congrArg (fun n => origin (base n)) (Nat.add_assoc 1028 (5 * 84) i)).trans
      (StairField2V3LastRecXPar.rawS_origin x origin trace (5 * 84 + i) (by omega))
  exact xorPacket_transport
    (fun i => s.basis (addr (8 * 84 + i))) (fun i => rawS x (5 * 84 + i))
    (fun i => encoded (NewHistory5.payloadWire base (8 * 84 + i)))
    (fun i => origin (base (1028 + 5 * 84 + i))) hPayload
    (encoded_packet_parity src 102 84 (by decide) (by decide) trace.2.2.2) hSign


theorem parity425_stock (x : Nat) (t0 : State)
    (hadmission1541 : StairField2V3Final.Adm StairField2V3JuncSel2.ExtraSel x t0)
    (tape : List Bool) :
    (run (StairField2V3Entry.selJ0 checkpointPrimitives) tape t0).basis signHost =
      cmpBits 87 x signHost ∧
    xorRange 680 (fun i =>
      (run (StairField2V3Entry.selJ0 checkpointPrimitives) tape t0).basis (addr i)) =
      xorRange 425 (rawS x) := by
  obtain ⟨_, hold, newPacket, checkpoint⟩ := StairField2V3JuncSel2.junc_sel_ref x t0 hadmission1541 tape
  obtain ⟨raw, oldPacket, legal, rawSign⟩ := Canonical1541Raw425Explicit.stockRaw425 x t0 hadmission1541
  obtain ⟨_, _, origin, trace, _, _⟩ := StairField2V3JuncRef.junc_ref x t0
    ⟨hadmission1541.1, hadmission1541.2.1, trivial, hadmission1541.2.2.2⟩ []
  refine ⟨(congrArg (run (StairField2V3Entry.selJ0 checkpointPrimitives) tape t0).basis
    hostGeometry.2.symm).trans (checkpoint signHost hostGeometry.1), ?_⟩
  exact xorRange_680_425
    (fun i => (run (StairField2V3Entry.selJ0 checkpointPrimitives) tape t0).basis (addr i)) (rawS x)
    (earlyStockPacket x (run (StairField2V3Entry.selJ0 checkpointPrimitives) tape t0) t0 raw
      hold oldPacket legal rawSign)
    (lastStockPacket x (run (StairField2V3Entry.selJ0 checkpointPrimitives) tape t0) origin trace
      (newPacket origin trace))



end ECDSAAdd.Entrant.Canonical1541StockParity

-- Diagnostic copy of the real first-stage theorem. The separate geometry
-- supplies the finite entry facts. Markers locate costly proof declarations.
set_option Elab.async false
set_option stderrAsMessages false

def firstStageMarker (label : String) : IO Unit := do
  let ticks ← IO.monoMsNow
  let err ← IO.getStderr
  err.putStrLn s!"first stage ms={ticks} {label}"
  err.flush


/- Standalone first18/R4 fixture. It bundles CanonicalFirstPack,
   CanonicalPlacedEntry, CanonicalRelocatedStage, and the checked two-CX move.
   The additions are the spare-bit proof and the exact stock caller relation. -/


open ECDSAAdd.Entrant.StairPacket.ExteriorDivReady (begin_pair_odd)


namespace ECDSAAdd.Entrant.CanonicalFirstPack

open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1
open StairPacket StockArchiveBanks ExteriorDivReady StairConcreteAssembly
open StairPhysicalLayout StairOuterPlacement StairField2V3Seg StairField2V3Delta TraceParity5

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
attribute [local irreducible] run measurementCount wires Rolling1588.allEncode W.compactSkywalkForward xorRange


abbrev addr := WindowFieldParity.addr

def signHost : Wire := base 510

def controls : List Wire := (List.range 680).map addr

def bracket : Program := ParityHost5.setup controls signHost


theorem controls_shape : controls =
    (List.finRange 8).map Prefix1590.payload0 ++ (List.range' 8 672).map addr := by
  decide +kernel


theorem earlyGeometry : ∀ i : Fin 672,
    addr i.val ∉ Δv 87 ∧ addr i.val ∉ StairField2V3JuncRef.pk84 ∧
    addr i.val ∉ StairField2V3JuncRef.Zref ∧
    Rolling1588Lifetime.phaseHost (addr i.val) = addr i.val ∧
    OB5.sig 424 (addr i.val) = NewHistory5.payloadWire base i.val :=
  Canonical1541EarlyGeometry.earlyGeometry


theorem endGeometry : ∀ i : Fin 8,
    addr (8 * 84 + i.val) ∈ StairField2V3JuncRef.pk84 := by
  decide +kernel


theorem hostGeometry : signHost ∈ futurePayload 87 ∧ fieldPlace signHost = signHost := by
  decide +kernel


theorem parity425_stock (x : Nat) (t0 : State)
    (hadmission1541 : StairField2V3Final.Adm StairField2V3JuncSel2.ExtraSel x t0)
    (tape : List Bool) :
    let s := run (StairField2V3Entry.selJ0 checkpointPrimitives) tape t0
    s.basis signHost = cmpBits 87 x signHost ∧
    xorRange 680 (fun i => s.basis (addr i)) = xorRange 425 (rawS x) :=
  Canonical1541StockParity.parity425_stock x t0 hadmission1541 tape


def tailControls : List Wire := (List.range' 680 136).map addr

def clipped (s : State) : State :=
  ⟨s.phase, fun q => if (StairLoan.maskOf tailControls).testBit q then false else s.basis q⟩


theorem clipEarly : ∀ i : Fin 680,
    (StairLoan.maskOf tailControls).testBit (addr i.val) = false := by decide +kernel


theorem clipLate : ∀ i : Fin 136,
    (StairLoan.maskOf tailControls).testBit (addr (680 + i.val)) = true := by decide +kernel


theorem clipBank : ∀ (b : Bank) (i : Fin 16),
    (StairLoan.maskOf tailControls).testBit (siteAt b i) = false := by decide +kernel


theorem clipHost :
    (StairLoan.maskOf tailControls).testBit FrontierEntry1591Field.host = false := by decide +kernel



theorem xorRange_false (n : Nat) : xorRange n (fun _ => false) = false := by
  induction n with
  | zero => simp only [xorRange]
  | succ n ih => simp only [xorRange, ih, Bool.false_xor]


theorem parity_clipped (s : State) :
    WindowFieldParity.stockParity (clipped s) = xorRange 680 (fun i => s.basis (addr i)) := by
  change TraceParity5.parity (FrontierEntry1591Field.controls.map (clipped s).basis) = _
  rw [StairField2V3LastRecXPar.controls_parity, show (816 : Nat) = 680 + 136 from rfl, xorRange_add]
  change ((xorRange 680 (fun i => (clipped s).basis (addr i))) ^^
    (xorRange 136 (fun i => (clipped s).basis (addr (680 + i))))) = _
  have h0 : xorRange 680 (fun i => (clipped s).basis (addr i)) =
      xorRange 680 (fun i => s.basis (addr i)) := by
    apply xorRange_congr
    intro i hi
    simp only [clipped, clipEarly ⟨i, hi⟩, Bool.false_eq_true, if_false]
  have h1 : xorRange 136 (fun i => (clipped s).basis (addr (680 + i))) =
      xorRange 136 (fun _ => false) := by
    apply xorRange_congr
    intro i hi
    simp only [clipped, clipLate ⟨i, hi⟩, if_true]
  exact (congrArg₂ Bool.xor h0 (h1.trans (xorRange_false 136))).trans (Bool.xor_false _)


theorem setupAt (s : State) (tape : List Bool) :
    (run StairSchedule.paritySetup tape s).basis FrontierEntry1591Field.host =
      (s.basis FrontierEntry1591Field.host ^^ WindowFieldParity.stockParity s) := by
  let w := FrontierEntry1591Field.host
  have runEq : run StairSchedule.paritySetup tape s =
      ⟨s.phase, writeBit s.basis w (s.basis w ^^ WindowFieldParity.stockParity s)⟩ :=
    ParityHost5.setup_run FrontierEntry1591Field.controls w s tape FrontierEntry1591Field.host_not_controls
  exact (congrArg (fun t : State => t.basis w) runEq).trans (by
    simp only [writeBit, Function.update_self, w])


theorem equal_xor_head (a b x y : Bool) (head : a = b)
    (both : (a ^^ x) = (b ^^ y)) : x = y := by
  subst a
  cases b <;> simpa using both


theorem stockParity_pair {d x a s rows} (pair : Paired d x a s rows) :
    WindowFieldParity.stockParity a = WindowFieldParity.stockParity s := by
  let w := FrontierEntry1591Field.host
  have off : w ∉ archives := by
    intro used
    obtain ⟨b, i, eq⟩ := StockArchiveBanks.bank_rep _ used
    have away : ∀ (b : Bank) (i : Fin 16), siteAt b i ≠ FrontierEntry1591Field.host := by decide +kernel
    exact away b i eq
  have out : (run WindowFieldParity.setup [] a).basis w =
      (run StairSchedule.paritySetup [] s).basis w :=
    (WindowFieldParity.setup_through pair [] []).equality.2 w off
  have changeProgram :
      (run StairSchedule.paritySetup [] a).basis w = (run WindowFieldParity.setup [] a).basis w :=
    congrArg (fun P : Program => (run P [] a).basis w) StairPacket.WindowPhysical.setup_eqNC.symm
  exact equal_xor_head _ _ _ _ (pair.equality.2 w off)
    ((setupAt a []).symm.trans (changeProgram.trans (out.trans (setupAt s []))))


theorem paired_parity {d x a s rows} (pair : Paired d x a s rows) :
    xorRange 680 (fun i => a.basis (addr i)) = xorRange 680 (fun i => s.basis (addr i)) := by
  have cp : Paired d x (clipped a) (clipped s) rows := by
    refine ⟨⟨pair.equality.1, ?_⟩, pair.labels, ?_, ?_⟩
    · intro q hq
      simp only [clipped, pair.equality.2 q hq]
    · intro b i
      change (clipped a).basis (siteAt b i) = _
      simpa only [clipped, clipBank b i, Bool.false_eq_true, if_false] using pair.custom b i
    · intro b i
      simpa only [clipped, clipBank b i, Bool.false_eq_true, if_false] using pair.stock b i
  exact (parity_clipped a).symm.trans ((stockParity_pair cp).trans (parity_clipped s))



theorem stockShape : renameProgram Rolling1588Lifetime.phaseHost
    (StairSchedule.firstPhase StairField13V3Clean.cp) =
    StairField2V3Entry.prefixW ++ StairField2V3Entry.selJ0 checkpointPrimitives := by
  calc
    _ = StairField13V3.cut StairField13V3Clean.eps 1 := by
      rw [StairField13V3.cut_succ StairField13V3Clean.eps 0 (StairField13V3Clean.eL 0 (by decide)),
        StairField13V3Clean.cut_zero, List.nil_append, StairField13V3Clean.e0_L]
    _ = _ := StairField13V3Clean.ecut1


theorem signHost_cmp (x : Nat) :
    StairField2V3Seg.cmpBits 87 x signHost =
      StairBridgeDomain.realSign x ECDSAAdd.p 425 := by
  let z := StairBridgeDomain.realNatState x ECDSAAdd.p (startFor 87)
  let σ := StairBridgeDomain.realSign x ECDSAAdd.p (startFor 87)
  let f := StairCodec.compactF 87 (z.u - σ.toNat) z.v
  have hlen : 85 < (restLetters 87).length := by decide +kernel
  have hget : (restLetters 87)[85]'(by decide +kernel) = signHost := by decide +kernel
  have hnodup : (restLetters 87).Nodup := by decide +kernel
  have hbit := StairField2V3Codec.registerBasis_get (restLetters 87) hnodup (f + σ.toNat * 2 ^ 85) 85 hlen
  rw [hget] at hbit
  have hna : signHost ∉ StairCodec.reg (physicalLayout 87).A (StairCodec.bitWidth 87) := by
    decide +kernel
  change (StairCodec.registerBasis (restLetters 87) (f + σ.toNat * 2 ^ 85) signHost ||
    StairCodec.registerBasis (StairCodec.reg (physicalLayout 87).A (StairCodec.bitWidth 87))
      (StairCodec.natBitLength (z.u - σ.toNat)) signHost) = σ
  rw [hbit, StairField2V3Codec.registerBasis_not_mem _ _ _ hna, Bool.or_false]
  exact StairField2V3Unpack.word_sign f 85 σ (StairField2V3Unpack.compactF_lt 87 _ _)


theorem signHost_trace (x : Nat) :
    StairBridgeDomain.realSign x ECDSAAdd.p 425 = TraceParity5.xorRange 425 (TraceParity5.rawS x) := by
  let r := SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)
  have tel := TraceParity5.trace_telescope 425 false false (SkywalkNat.init x ECDSAAdd.p)
    (by norm_num [SkywalkNat.init, ECDSAAdd.p]) (by norm_num [SkywalkNat.init, ECDSAAdd.p])
  change TraceParity5.swapParity (SkywalkTrace.trace 425 r) =
    (TraceParity5.smallSign r ^^ TraceParity5.smallSign (SkywalkTrace.next^[425] r)) at tel
  have initial : TraceParity5.smallSign r = false := by
    rw [show r = SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int) from rfl,
      TraceParity5.smallSign_encode]
    simp [SkywalkRails.signed, SkywalkRails.neg]
  have current : TraceParity5.smallSign (SkywalkTrace.next^[425] r) =
      StairBridgeDomain.realSign x ECDSAAdd.p 425 := by
    change TraceParity5.smallSign (SkywalkTrace.next^[425] r) =
      StairBridgeDomain.checkpointSign (SkywalkTrace.next^[425] r)
    generalize (SkywalkTrace.next^[425] r) = st
    unfold TraceParity5.smallSign StairBridgeDomain.checkpointSign
    split <;> simp_all
  rw [initial, Bool.false_xor, current] at tel
  have indexed := TraceParity5.swapParity_index (SkywalkTrace.trace 425 r) (false, false)
  rw [SkywalkTrace.trace_length] at indexed
  refine tel.symm.trans (indexed.symm.trans ?_)
  apply TraceParity5.xorRange_congr
  intro i hi
  change ((SkywalkTrace.trace 425 r).getD i (false, false)).2 =
    ((SkywalkTrace.trace 512 r).getD i (false, false)).2
  rw [SkywalkTrace.trace_getD_code 425 r i hi, SkywalkTrace.trace_getD_code 512 r i (by omega)]



theorem board_notFieldR :
    (∀ i : Fin 680, OddStockLockstep.notFieldR (addr i.val) = true) ∧
    OddStockLockstep.notFieldR signHost = true := by decide +kernel


theorem host_not_archive : signHost ∉ archives := by
  intro used
  obtain ⟨b, i, eq⟩ := StockArchiveBanks.bank_rep _ used
  have away : ∀ (b : Bank) (i : Fin 16), siteAt b i ≠ signHost := by decide +kernel
  exact away b i eq


/-- The exact new-window division entry has the canonical parity on the cut before
the odd first field packet. Both the entry tape and bracket tape are arbitrary. -/
theorem division_parity {tOdd tStd : State} (F : EntryFrame tStd)
    (hag : OddStockLockstep.AgreeOutsideR tOdd tStd) (entryTape : List Bool) :
    let a := run beginW entryTape tOdd
    a.basis signHost = xorRange 680 (fun i => a.basis (addr i)) := by
  dsimp only
  obtain ⟨n, pair⟩ := begin_pair_odd F hag entryTape
  let P := renameProgram Rolling1588Lifetime.phaseHost (StairSchedule.firstPhase StairField13V3Clean.cp)
  have oldEq : run beginR n tOdd = run P n tOdd := by
    rw [refBegin]
    exact OddStockLockstep.divLead_eq_firstPhase_odd F hag n
  have stdEq : run P n tStd =
      run (StairField2V3Entry.selJ0 checkpointPrimitives)
        (n.drop (measurementCount StairField2V3Entry.prefixW))
        (run StairField2V3Entry.prefixW n tStd) := by
    change run (renameProgram Rolling1588Lifetime.phaseHost
      (StairSchedule.firstPhase StairField13V3Clean.cp)) n tStd = _
    rw [stockShape, run_append, run_take]
  have hadm := StairField2V3ExitRecClose.adm_frame _ StairField2V3JuncSel2.extraSel_genuine
    tStd F n
  have hStd := parity425_stock F.x _ hadm (n.drop (measurementCount StairField2V3Entry.prefixW))
  dsimp only at hStd
  rw [← stdEq] at hStd
  have runSame : ∀ q, q ∉ OddStockLockstep.fieldR →
      (run P n tOdd).basis q = (run P n tStd).basis q := by
    intro q off
    by_cases touched : q ∈ wires P
    · exact (Arithmetic.run_local_increment P tOdd tStd n
        (fun w used => hag.2 w (OddStockLockstep.firstPhase_cp_notFieldR w used))).2 q touched
    · rw [run_preserves_outside _ _ _ _ touched, run_preserves_outside _ _ _ _ touched]
      exact hag.2 q off
  have hostSame := runSame signHost ((OddStockLockstep.notFieldR_iff _).mp board_notFieldR.2)
  have controlsSame : xorRange 680 (fun i => (run P n tOdd).basis (addr i)) =
      xorRange 680 (fun i => (run P n tStd).basis (addr i)) := by
    apply xorRange_congr
    intro i hi
    exact runSame _ ((OddStockLockstep.notFieldR_iff _).mp (board_notFieldR.1 ⟨i, hi⟩))
  calc
    _ = (run beginR n tOdd).basis signHost := pair.equality.2 _ host_not_archive
    _ = cmpBits 87 F.x signHost := by rw [oldEq, hostSame, hStd.1]
    _ = xorRange 425 (rawS F.x) := (signHost_cmp F.x).trans (signHost_trace F.x)
    _ = xorRange 680 (fun i => (run beginR n tOdd).basis (addr i)) := by
      rw [oldEq, controlsSame, hStd.2]
    _ = _ := (paired_parity pair).symm


theorem host_off : signHost ∉ controls := by decide +kernel


theorem clear_after_division {tOdd tStd : State} (F : EntryFrame tStd)
    (hag : OddStockLockstep.AgreeOutsideR tOdd tStd) (entryTape bracketTape : List Bool) :
    let a := run beginW entryTape tOdd
    run bracket bracketTape a = ⟨a.phase, writeBit a.basis signHost false⟩ := by
  dsimp only
  apply ParityHost5.setup_zero _ _ _ _ host_off
  rw [controls, List.map_map]
  exact (division_parity F hag entryTape).trans (parity_range 680 _).symm


def lowPlace (q : Wire) : Wire := kernelPlace (StairField13V3.fieldMap q)

def placedBracket : Program := ParityHost5.setup (controls.map lowPlace) 4625


theorem placedHost : lowPlace signHost = 4625 := by decide +kernel

theorem placedOff : (4625 : Wire) ∉ controls.map lowPlace := by decide +kernel


theorem placedBracket_shape :
    placedBracket = renameProgram kernelPlace (StairSchedule.fieldRename bracket) := by
  rw [StairField13V3.fieldRename_eq, renameProgram_comp]
  simp only [placedBracket, bracket, ParityHost5.setup, renameProgram, List.map_map]
  congr 1


/-- On the physical view of the same cut, the bracket preserves phase and clears
physical 4625. Only the sign and 680 controls are needed from the caller view. -/
theorem placed_clear {tOdd tStd : State} (F : EntryFrame tStd)
    (hag : OddStockLockstep.AgreeOutsideR tOdd tStd) (entryTape bracketTape : List Bool)
    (s : State) (view : ∀ q ∈ signHost :: controls,
      s.basis (lowPlace q) = (run beginW entryTape tOdd).basis q) :
    run placedBracket bracketTape s = ⟨s.phase, writeBit s.basis 4625 false⟩ := by
  apply ParityHost5.setup_zero _ _ _ _ placedOff
  have host := view signHost (List.mem_cons_self)
  rw [placedHost] at host
  rw [host, List.map_map]
  have cp : controls.map (s.basis ∘ lowPlace) = controls.map (run beginW entryTape tOdd).basis :=
    List.map_congr_left (fun q hq => view q (List.mem_cons_of_mem _ hq))
  rw [cp, controls, List.map_map]
  exact (division_parity F hag entryTape).trans (parity_range 680 _).symm



/-- Original physical 4112 is kernel zeroWire at this cut. -/
def divisionSpare : Wire := base 717


theorem spare425_stock (x : Nat) (t0 : State)
    (hadmission1541 : StairField2V3Final.Adm StairField2V3JuncSel2.ExtraSel x t0) (tape : List Bool) :
    (run (StairField2V3Entry.selJ0 checkpointPrimitives) tape t0).basis divisionSpare = false := by
  obtain ⟨_, hold, _, _⟩ := StairField2V3JuncSel2.junc_sel_ref x t0 hadmission1541 tape
  have keep := hold divisionSpare (by decide +kernel) (by decide +kernel)
  rw [if_neg (by decide +kernel : divisionSpare ∉ StairField2V3JuncRef.Zref)] at keep
  rw [keep]
  obtain ⟨s1, first, _, oldPacket, _⟩ := StairField2V3JuncRef.adm_closed _ x t0 hadmission1541
  have state := oldPacket divisionSpare
  rw [show Rolling1588Lifetime.phaseHost divisionSpare = divisionSpare from by decide +kernel,
    show OB5.sig 424 divisionSpare = divisionSpare from by decide +kernel] at state
  change t0.basis divisionSpare =
    (run (Rolling1588.allEncode base true 84) []
      (run (W.compactSkywalkForward base 1 424) [] s1)).basis (base 717) at state
  rw [state, StairField2V3JuncRefWalk.enc84_non _ 717 (by omega)]
  exact StairField2V3JuncRefWalk.raw425_zero x hadmission1541.1 hadmission1541.2.1 s1 first 717 (by omega)


/-- The old outer-holder location is still zero at the selected cut. -/
theorem division_spare {tOdd tStd : State} (F : EntryFrame tStd)
    (hag : OddStockLockstep.AgreeOutsideR tOdd tStd) (tape : List Bool) :
    (run beginW tape tOdd).basis divisionSpare = false := by
  obtain ⟨n, pair⟩ := begin_pair_odd F hag tape
  let P := renameProgram Rolling1588Lifetime.phaseHost (StairSchedule.firstPhase StairField13V3Clean.cp)
  have oldEq : run beginR n tOdd = run P n tOdd := by
    rw [refBegin]
    exact OddStockLockstep.divLead_eq_firstPhase_odd F hag n
  have std : (run P n tStd).basis divisionSpare = false := by
    change (run (renameProgram Rolling1588Lifetime.phaseHost
      (StairSchedule.firstPhase StairField13V3Clean.cp)) n tStd).basis divisionSpare = false
    rw [stockShape, run_append, run_take]
    have adm := StairField2V3ExitRecClose.adm_frame _ StairField2V3JuncSel2.extraSel_genuine tStd F n
    exact spare425_stock F.x _ adm _
  have same : (run P n tOdd).basis divisionSpare = (run P n tStd).basis divisionSpare := by
    by_cases touched : divisionSpare ∈ wires P
    · exact (Arithmetic.run_local_increment P tOdd tStd n
        (fun w used => hag.2 w (OddStockLockstep.firstPhase_cp_notFieldR w used))).2 _ touched
    · rw [run_preserves_outside _ _ _ _ touched, run_preserves_outside _ _ _ _ touched]
      exact hag.2 _ (by decide +kernel)
  rw [pair.equality.2 divisionSpare (by decide +kernel), oldEq, same, std]

end ECDSAAdd.Entrant.CanonicalFirstPack



open ECDSAAdd.Entrant.OddOuterBridge (mapped_regNC)
open ECDSAAdd.Entrant.StairPacket.WindowKernelReplay (stdOfOdd_val)
open ECDSAAdd.Entrant.StairPacket.WindowKernelReplay (stdOfOdd_agree)


namespace ECDSAAdd.Entrant.CanonicalPlacedEntry

open ECDSAAdd Arithmetic Challenge Secp256k1 MappedCompressed Baselines
open CompressedPointDialog CompressedAllocation CompressedFieldSupport
open FlagEntry ParityEven Stair44PointMap EntryFuseOdd StairConcreteAssembly EntryFuse
open StairPacket ExteriorDivReady StairSemanticFinal MappedCompressed.LaneA
open CanonicalFirstPack

set_option maxRecDepth 20000
set_option maxHeartbeats 3200000
attribute [local irreducible] run wires measurementCount


def coreMap := wireFn2 layout

def topMap := StairSiteAvoidance.UG

def holdMap : Wire → Wire := Equiv.swap (9814 : Wire) 4112 ∘ topMap


def integerBody : Program := renameProgram coreMap
  (renameProgram Rolling1588Lifetime.phaseHost
    (WindowWalkCosts.forward true 4 ++ checkpointPrimitives.firstPack))


def routedPrefix (cx cy : Fp) : Program := Stair44PlacedHead.routed (-cx) (-cy) ++ integerBody

def physicalPrefix (cx cy : Fp) : Program := renameProgram holdMap (routedPrefix cx cy)


theorem beginSplit : FrontierEntry1591Callers.entry beginW layout =
    Stair44Splits.tick ++ integerBody := by
  have shape : beginW = renameProgram Rolling1588Lifetime.phaseHost Stair44Kernel.firstR ++
      renameProgram Rolling1588Lifetime.phaseHost
        (WindowWalkCosts.forward true 4 ++ checkpointPrimitives.firstPack) := by
    simp only [beginW, WindowStartStates.opening, pack, WindowKernelPrograms.openWalk,
      Six505.rename_append, List.append_assoc]
  rw [FrontierEntry1591Callers.entry, shape, Six505.rename_append]
  change Stair44Outer.phasePlace Stair44Kernel.firstR ++ integerBody = _
  rw [Stair44Splits.tick_eq]


theorem beginSupport : wires beginW ⊆ callerDomain := by
  have shape : WindowKernelPrograms.divisionNC =
      (beginW ++ WindowParityCaller.entryFieldHostedCutNC) ++
        renameProgram Rolling1588Lifetime.phaseHost WindowKernelPrograms.divAfter := by
    simp only [WindowKernelPrograms.divisionNC, WindowKernelPrograms.divBeforeNC,
      beginW, WindowStartStates.opening, pack, Six505.rename_append]
  have h := WindowReleaseProof.divisionNC_sites
  rw [shape, wires_append, wires_append] at h
  exact fun q hq => h (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hq))))


theorem boardGeometry :
    (signHost :: controls).all (fun q => decide (16 ≤ q ∧ q < 2330) &&
      decide (holdMap (coreMap q) = lowPlace q)) = true := by decide +kernel


theorem boardAt (q : Wire) (hq : q ∈ signHost :: controls) :
    q ∈ callerDomain ∧ holdMap (coreMap q) = lowPlace q := by
  have h := List.all_eq_true.mp boardGeometry q hq
  have bounds : 16 ≤ q ∧ q < 2330 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  obtain ⟨lo, hi⟩ := bounds
  have below (n : Nat) (h : n < 2330) : n - 16 < 2314 := by omega
  have mem := base_mem_caller (q - 16) (Or.inl (below q hi))
  have same : base (q - 16) = q := Nat.sub_add_cancel lo
  exact ⟨same ▸ mem, of_decide_eq_true (Bool.and_eq_true_iff.mp h).2⟩


theorem holdInjective : Function.Injective holdMap :=
  (Equiv.swap (9814 : Wire) 4112).injective.comp
    ((Wrapper5.U layout).injective.comp
      ((Equiv.swap layout.doubleSelect layout.control).injective.comp FlagTop.rho_injective))


def flag (X cx : Fp) (s : State) : Bool :=
  if s.basis layout.core.generic then decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val)
  else false


def callerPre (X cx : Fp) (s : State) : State :=
  pullState outer.symm (put s (pkW layout) (flag X cx s))


def unfused (cx cy : Fp) : Program :=
  fastConstAdd layout layout.point.x (-cx) ++ entryYAllOdd layout (-cy)


def prefixTape (cx cy : Fp) (m : List Bool) : List Bool :=
  pfx (measurementCount Stair44Splits.tick) [] ++
    m.drop (measurementCount (Stair44PlacedHead.routed (-cx) (-cy)))


/-- Uses the same fused head and first-tick state as the registered NC caller. -/
theorem replayPrefix (cx cy X Y : Fp) (G : Bool) (s : State) (m : List Bool)
    (v : PointDialogValues layout X Y G s.basis s.basis)
    (hpk : pkW layout ≠ layout.core.generic) :
    run (routedPrefix cx cy) m (callerPre X cx s) =
      run (FrontierEntry1591Callers.entry beginW layout) (prefixTape cx cy m)
        (run (unfused cx cy) [] s) := by
  let H := Stair44PlacedHead.routed (-cx) (-cy)
  let w := run (unfused cx cy) [] s
  have hH := Stair44PlacedHead.encoded_head X Y (-cx) (-cy) s
    (m.take (measurementCount H)) v.x v.y v.clean
  dsimp only at hH
  rw [show Stair44PlacedHead.plain (-cx) (-cy) =
      entryYAllOdd layout (-cy) ++ entryXNew layout (pkW layout) (-cx) from rfl,
    OddOuterBridge.head_eq_odd layout layout_widths layout_nodup cx cy X Y G s
      _ v.x v.y v.generic v.clean hpk] at hH
  have hclean : regValue layout.dialogPool w.basis = 0 :=
    OddOuterBridge.prepClean_odd layout layout_widths layout_nodup (-cx) (-cy) X Y G s v
  have hTick := Stair44PlacedHead.encodedTick w [] hclean
  have hL : run H (m.take (measurementCount H)) (callerPre X cx s) =
      run Stair44Splits.tick [] w := hH.trans hTick.symm
  rw [routedPrefix, run_append, hL, beginSplit, prefixTape, FlagExit.run_pre]


def pullCaller (s : State) : State := laneLogicalInput callerDomain coreMap s


theorem replay_on_sites (f g l : Wire → Wire) (hf : Function.Injective f) (S : Finset Wire)
    (hg : ∀ a ∈ S, ∀ b ∈ S, g a = g b → a = b) (output : List Wire)
    (sites : ∀ q ∈ output, q ∈ S ∧ f (g q) = l q)
    (P K : Program) (m n : List Bool) (physical w logical : State)
    (cover : wires K ⊆ S) (phase : logical.phase = w.phase)
    (bits : ∀ q ∈ S, logical.basis q = w.basis (g q))
    (replay : run P m (pullState f physical) = run (renameProgram g K) n w) :
    ∀ q ∈ output, (run (renameProgram f P) m physical).basis (l q) = (run K n logical).basis q := by
  have transport := run_rename_pool g S hg K cover n logical w phase bits
  have equality := (run_rename f hf P m physical).trans replay
  intro q hq
  obtain ⟨dom, place⟩ := sites q hq
  rw [← place]
  exact (congrFun (congrArg State.basis equality) (g q)).trans (transport.2 q dom)

theorem replay_on_input (f g l : Wire → Wire) (hf : Function.Injective f) (S : Finset Wire)
    (hg : ∀ a ∈ S, ∀ b ∈ S, g a = g b → a = b) (output : List Wire)
    (sites : ∀ q ∈ output, q ∈ S ∧ f (g q) = l q)
    (P K : Program) (m n : List Bool) (physical w : State) (cover : wires K ⊆ S)
    (replay : run P m (pullState f physical) = run (renameProgram g K) n w) :
    ∀ q ∈ output, (run (renameProgram f P) m physical).basis (l q) =
      (run K n (laneLogicalInput S g w)).basis q :=
  replay_on_sites f g l hf S hg output sites P K m n physical w (laneLogicalInput S g w) cover rfl
    (fun q hq => by simp only [laneLogicalInput, if_pos hq]) replay

theorem physical_replay (P K : Program) (m n : List Bool) (physical w : State)
    (cover : wires K ⊆ callerDomain)
    (replay : run P m (pullState holdMap physical) = run (renameProgram coreMap K) n w) :
    ∀ q ∈ signHost :: controls, (run (renameProgram holdMap P) m physical).basis (lowPlace q) =
      (run K n (pullCaller w)).basis q := by
  unfold pullCaller
  exact replay_on_input holdMap coreMap lowPlace holdInjective callerDomain
    (wireFn2_injOn_caller layout layout_widths layout_nodup) (signHost :: controls) boardAt
    P K m n physical w cover replay

/-- The run transport includes both measurement correction lists through
`run_rename_pool`. The loan permutation fixes all 681 output sites. -/
theorem physical_basis (cx cy X Y : Fp) (G : Bool) (s physical : State) (m : List Bool)
    (v : PointDialogValues layout X Y G s.basis s.basis)
    (hpk : pkW layout ≠ layout.core.generic)
    (carried : pullState holdMap physical = callerPre X cx s) :
    ∀ q ∈ signHost :: controls,
      (run (physicalPrefix cx cy) m physical).basis (lowPlace q) =
        (run beginW (prefixTape cx cy m) (pullCaller (run (unfused cx cy) [] s))).basis q := by
  apply physical_replay (routedPrefix cx cy) beginW m (prefixTape cx cy m) physical
    (run (unfused cx cy) [] s) beginSupport
  rw [carried]
  exact replayPrefix cx cy X Y G s m v hpk

theorem frame_from_placement (L : ControlledPointLayout) (f : Wire → Wire) (domain : Finset Wire)
    (injective : ∀ a ∈ domain, ∀ b ∈ domain, f a = f b → a = b)
    (divisor : (wireBlock base 770 256).map f = L.point.x)
    (numerator : (wireBlock base 2056 256).map f = L.point.y)
    (shared : ∀ q ∈ skywalkSharedWires base, q ∈ domain → q ∉ wireBlock base 770 256 →
      q ∉ wireBlock base 2056 256 → f q ∈ L.dialogPool)
    (selG : f (base 2409) ∈ L.dialogPool) (selS : f (base 2410) ∈ L.dialogPool)
    (dx : (wireBlock base 770 256).toFinset ⊆ domain) (dy : (wireBlock base 2056 256).toFinset ⊆ domain)
    (X : Nat) (Y : Fp) (s t : State)
    (hX0 : 0 < X) (hX : X < ECDSAAdd.p)
    (hx : regValue L.point.x s.basis = X) (hy : regValue L.point.y s.basis = Y.val)
    (clean : regValue L.dialogPool s.basis = 0)
    (phase : t.phase = s.phase) (same : ∀ q, q ∉ L.point.y → t.basis q = s.basis q) :
    let tOdd := laneLogicalInput domain f t
    let tStd := OddStockLockstep.stdOfOdd tOdd Y
    ∃ _F : EntryFrame tStd, OddStockLockstep.AgreeOutsideR tOdd tStd := by
  dsimp only
  let a := laneLogicalInput domain f s
  let b := laneLogicalInput domain f t
  let c := OddStockLockstep.stdOfOdd b Y
  have aBits (q : Wire) (hq : q ∈ domain) : a.basis q = s.basis (f q) := if_pos hq
  have bBits (q : Wire) (hq : q ∈ domain) : b.basis q = t.basis (f q) := if_pos hq
  have zero (q : Wire) (hq : f q ∈ L.dialogPool) : a.basis q = false := by
    change (if q ∈ domain then s.basis (f q) else false) = false
    split
    · exact (regValue_zero _ _).mp clean _ hq
    · rfl
  have input : SkywalkArithmeticInput base X Y.val a.basis := by
    refine ⟨?_, ?_, ?_⟩
    · change regValue (wireBlock base 770 256) a.basis = X
      rw [mapped_regNC f _ a.basis s.basis
          (fun q hq => aBits q (dx (List.mem_toFinset.mpr hq))), divisor]
      exact hx
    · change regValue (wireBlock base 2056 256) a.basis = Y.val
      rw [mapped_regNC f _ a.basis s.basis
          (fun q hq => aBits q (dy (List.mem_toFinset.mpr hq))), numerator]
      exact hy
    · intro q hq hdx hdy
      by_cases used : q ∈ domain
      · exact zero q (shared q hq used hdx hdy)
      · exact if_neg used
  have outside (q : Wire) (hq : q ∈ domain) (off : q ∉ wireBlock base 2056 256) :
      f q ∉ L.point.y := by
    rw [← numerator]
    intro bad
    obtain ⟨r, hr, he⟩ := List.mem_map.mp bad
    have eq : q = r := injective q hq r
      (dy (List.mem_toFinset.mpr hr)) he.symm
    exact off (eq ▸ hr)
  have paired : ∀ q, q ∉ wireBlock base 2056 256 → b.basis q = a.basis q := by
    intro q hq
    by_cases used : q ∈ domain
    · rw [bBits q used, aBits q used]
      exact same _ (outside q used hq)
    · simp only [a, b, laneLogicalInput, if_neg used]
  have cfg := laneLogical_config
  have above : History5.HistoryAbove base := by intro j hj; simp [base]
  have agree := stdOfOdd_agree b Y
  let F : EntryFrame c :=
    ⟨cfg.1, above, cfg.2.1, cfg.2.2, X, Y, hX0, hX, a, input, zero _ selG, zero _ selS, phase,
      fun q hq => (agree.2 q hq).symm.trans (paired q hq), stdOfOdd_val b Y⟩
  exact ⟨F, agree⟩

/-- The same projected genuine stock frame used by the first18 odd NC caller. -/
theorem makeFrame (X : Nat) (Y : Fp) (s t : State)
    (hX0 : 0 < X) (hX : X < ECDSAAdd.p)
    (hx : regValue layout.point.x s.basis = X) (hy : regValue layout.point.y s.basis = Y.val)
    (clean : regValue layout.dialogPool s.basis = 0)
    (phase : t.phase = s.phase) (same : ∀ q, q ∉ layout.point.y → t.basis q = s.basis q) :
    let tOdd := pullCaller t
    let tStd := OddStockLockstep.stdOfOdd tOdd Y
    ∃ _F : EntryFrame tStd, OddStockLockstep.AgreeOutsideR tOdd tStd := by
  have placement := placement2 layout layout_widths layout_nodup
  exact frame_from_placement layout coreMap callerDomain
    (wireFn2_injOn_caller layout layout_widths layout_nodup) placement.divisorMap placement.numeratorMap
    (sharedWork_caller layout layout_widths) placement.6 placement.7
    divisor_caller numerator_caller X Y s t hX0 hX hx hy clean phase same


theorem preparedFrame (cx cy X Y : Fp) (G : Bool) (s : State)
    (v : PointDialogValues layout X Y G s.basis s.basis)
    (hX : X + (if G then -cx else 0) ≠ 0) :
    let tOdd := pullCaller (run (unfused cx cy) [] s)
    let Z := Y + (if G then -cy else 0)
    ∃ _F : EntryFrame (OddStockLockstep.stdOfOdd tOdd Z),
      OddStockLockstep.AgreeOutsideR tOdd (OddStockLockstep.stdOfOdd tOdd Z) := by
  dsimp only
  let x := X + (if G then -cx else 0)
  let y := Y + (if G then -cy else 0)
  let u := run (fastConstAdd layout layout.point.x (-cx)) [] s
  let a := run (fastConstAdd layout layout.point.y (-cy)) [] u
  let b := run (entryYAllOdd layout (-cy)) [] u
  have av := fastStep_addX layout layout_widths layout_nodup X Y G s.basis (-cx) s [] v
  have bv := fastStep_addY layout layout_widths layout_nodup x Y G s.basis (-cy) u [] av.2
  have old := fastConstAdd_correct layout layout_widths layout_nodup layout.point.y (Or.inr rfl)
    (-cy) Y.val G Y.isLt u [] av.2.generic av.2.y av.2.clean
  have new := entryYAllOdd_correct layout layout_widths layout_nodup Y (-cy) u [] av.2.y av.2.clean
  have hphase : b.phase = a.phase := new.1.trans old.1.symm
  have same : ∀ q, q ∉ layout.point.y → b.basis q = a.basis q := by
    intro q hq
    exact (new.2.2 q hq).trans (old.2.2 q hq).symm
  have hx : 0 < x.val := Nat.pos_of_ne_zero (fun hz => hX ((ZMod.val_eq_zero x).mp hz))
  rw [unfused, run_append, List.take_nil, List.drop_nil]
  exact makeFrame x.val y a b hx x.isLt bv.2.x bv.2.y bv.2.clean hphase same


theorem clear_with_frame (odd std s : State) (entryTape tape : List Bool)
    (frame : ∃ _F : EntryFrame std, OddStockLockstep.AgreeOutsideR odd std)
    (view : ∀ q ∈ signHost :: controls, s.basis (lowPlace q) = (run beginW entryTape odd).basis q) :
    run placedBracket tape s = ⟨s.phase, writeBit s.basis 4625 false⟩ := by
  obtain ⟨F, agree⟩ := frame
  exact placed_clear F agree entryTape tape s view

theorem spare_with_frame (odd std : State) (entryTape : List Bool)
    (frame : ∃ _F : EntryFrame std, OddStockLockstep.AgreeOutsideR odd std) :
    (run beginW entryTape odd).basis divisionSpare = false := by
  obtain ⟨F, agree⟩ := frame
  exact division_spare F agree entryTape

theorem restore_write (s : State) (q : Wire) :
    put (put s q false) q (s.basis q) = s := by
  apply State.extensionality
  · rfl
  · funext w
    by_cases same : w = q
    · subst w
      simp only [put, writeBit, Function.update_self]
    · simp only [put, writeBit, Function.update_of_ne same]

/-- Clear the physical sign after the full fused prefix. The input condition is
the point-dialog caller state with its selector on the new outer holder. -/
theorem clear_after_physical_prefix (cx cy X Y : Fp) (G : Bool)
    (s physical : State) (m tape : List Bool)
    (v : PointDialogValues layout X Y G s.basis s.basis)
    (hX : X + (if G then -cx else 0) ≠ 0) (hpk : pkW layout ≠ layout.core.generic)
    (carried : pullState holdMap physical = callerPre X cx s) :
    let u := run (physicalPrefix cx cy) m physical
    run placedBracket tape u = ⟨u.phase, writeBit u.basis 4625 false⟩ := by
  exact clear_with_frame (pullCaller (run (unfused cx cy) [] s))
    (OddStockLockstep.stdOfOdd _ (Y + (if G then -cy else 0))) (run (physicalPrefix cx cy) m physical)
    (prefixTape cx cy m) tape (preparedFrame cx cy X Y G s v hX)
    (physical_basis cx cy X Y G s physical m v hpk carried)

def unparkedCaller (physical : State) : State := pullState outer (pullState holdMap physical)

def clearedCaller (physical : State) : State :=
  put (unparkedCaller physical) (pkW layout) false

theorem carried_of_flag (X cx : Fp) (physical : State)
    (parked : (unparkedCaller physical).basis (pkW layout) = flag X cx (clearedCaller physical)) :
    pullState holdMap physical = callerPre X cx (clearedCaller physical) := by
  have put_back : put (clearedCaller physical) (pkW layout) (flag X cx (clearedCaller physical)) =
      unparkedCaller physical := by
    rw [← parked]
    exact restore_write (unparkedCaller physical) (pkW layout)
  unfold callerPre
  rw [put_back, unparkedCaller, Stair44PlacedHead.unpull]

/-- The pre-head premise in the previous theorem follows from the actual pulled
point-dialog values and the parked comparison flag. -/
theorem clear_after_physical_of_frame (cx cy X Y : Fp) (G : Bool)
    (physical : State) (m tape : List Bool)
    (v : PointDialogValues layout X Y G (clearedCaller physical).basis (clearedCaller physical).basis)
    (hX : X + (if G then -cx else 0) ≠ 0)
    (parked : (unparkedCaller physical).basis (pkW layout) = flag X cx (clearedCaller physical)) :
    let u := run (physicalPrefix cx cy) m physical
    run placedBracket tape u = ⟨u.phase, writeBit u.basis 4625 false⟩ := by
  have hpk : pkW layout ≠ layout.core.generic :=
    FlagTop.pk_flag _ (by simp [ControlledPointLayout.inPlaceFlags])
  exact clear_after_physical_prefix cx cy X Y G _ physical m tape v hX hpk
    (carried_of_flag X cx physical parked)

theorem physical_spare_replay (P K : Program) (m n : List Bool) (physical w : State)
    (cover : wires K ⊆ callerDomain)
    (replay : run P m (pullState holdMap physical) = run (renameProgram coreMap K) n w)
    (clear : (run K n (pullCaller w)).basis divisionSpare = false) :
    (run (renameProgram holdMap P) m physical).basis 9814 = false := by
  have atSpare : ∀ q ∈ [divisionSpare], q ∈ callerDomain ∧ holdMap (coreMap q) = 9814 := by
    intro q mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨base_mem_caller _ (Or.inl (by decide)), by decide +kernel⟩
  have view := replay_on_input holdMap coreMap (fun _ => 9814) holdInjective callerDomain
    (wireFn2_injOn_caller layout layout_widths layout_nodup) [divisionSpare] atSpare
    P K m n physical w cover replay divisionSpare List.mem_cons_self
  exact view.trans clear

theorem physical_spare_of_frame (cx cy X Y : Fp) (G : Bool) (physical : State) (m : List Bool)
    (v : PointDialogValues layout X Y G (clearedCaller physical).basis (clearedCaller physical).basis)
    (hX : X + (if G then -cx else 0) ≠ 0)
    (parked : (unparkedCaller physical).basis (pkW layout) = flag X cx (clearedCaller physical)) :
    (run (physicalPrefix cx cy) m physical).basis 9814 = false := by
  let s := clearedCaller physical
  let w := run (unfused cx cy) [] s
  have hpk : pkW layout ≠ layout.core.generic :=
    FlagTop.pk_flag _ (by simp [ControlledPointLayout.inPlaceFlags])
  have replay : run (routedPrefix cx cy) m (pullState holdMap physical) =
      run (renameProgram coreMap beginW) (prefixTape cx cy m) w := by
    rw [carried_of_flag X cx physical parked]
    exact replayPrefix cx cy X Y G s m v hpk
  apply physical_spare_replay (routedPrefix cx cy) beginW m (prefixTape cx cy m) physical w beginSupport replay
  exact spare_with_frame (pullCaller w) (OddStockLockstep.stdOfOdd _ (Y + (if G then -cy else 0)))
    (prefixTape cx cy m) (preparedFrame cx cy X Y G s v hX)

end ECDSAAdd.Entrant.CanonicalPlacedEntry



open ECDSAAdd.Entrant.Window45Dialog (chainComm)
open ECDSAAdd.Entrant.Window45Dialog (outerClean)


namespace ECDSAAdd.Entrant.CanonicalRelocatedStage

open ECDSAAdd Arithmetic Challenge Secp256k1 Baselines
open InputSentinel CompressedPointDialog ControlPointEncodingDevelop
open CanonicalFirstPack CanonicalPlacedEntry Stair44PointMap
open FlagEntry FlagTop FlagExit ParityEven

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
attribute [local irreducible] run wires measurementCount layout


abbrev park := Equiv.swap (9814 : Wire) 4112

abbrev controlSwap := Equiv.swap layout.doubleSelect layout.control

abbrev pointPlace := (outer.trans (Wrapper5.U layout)).trans park


def logicalPrelude (C : Point) : Program :=
  FlagTop.stageNew layout C (pkW layout) ++ AboveFieldPointDevelop.encode C ++ AboveFieldPointDevelop.eraseB


def placedPrelude (C : Point) : Program := renameProgram pointPlace (logicalPrelude C)


theorem placedPrelude_shape (C : Point) :
    placedPrelude C = renameProgram park (renameProgram (Wrapper5.U layout)
      (Stair44PointMap.encode (logicalPrelude C))) := by
  simp only [placedPrelude, Stair44PointMap.encode, renameProgram_comp]
  rfl


theorem challengePlacement {b : Bool} {R : Point} {s : State}
    (hs : encodes b R s.basis) : pullState pointPlace s = s := by
  have hp : pullState park s = s :=
    FieldFrameOB5.pull_swap_zero _ _ s (hs.2.2 _ (by decide)) (hs.2.2 _ (by decide))
  have hu : pullState (Wrapper5.U layout) s = s := by
    change pullState (Equiv.swap (layout.core.poolWire 684) (layout.core.poolWire 717)) s = s
    exact FieldFrameOB5.pull_swap_zero _ _ s (hs.2.2 _ (by decide +kernel))
      (hs.2.2 _ (by decide +kernel))
  change pullState outer (pullState (Wrapper5.U layout) (pullState park s)) = s
  rw [hp, hu, outerClean hs]


theorem pullPrelude {b : Bool} {R : Point} {s : State}
    (hs : encodes b R s.basis) (C : Point) (tape : List Bool) :
    pullState pointPlace (run (placedPrelude C) tape s) = run (logicalPrelude C) tape s := by
  rw [placedPrelude, run_rename _ pointPlace.injective, challengePlacement hs]


theorem pullOrdinary (physical logical : State)
    (placed : pullState pointPlace physical = logical)
    (d : logical.basis layout.doubleSelect = false) (b : logical.basis layout.control = false) :
    unparkedCaller physical = pullState (FlagTop.rho layout) logical := by
  have r (q : Wire) : FlagTop.rho layout (outer q) = outer (FlagTop.rho layout q) :=
    chainComm _ FlagTop.rho_injective earlyPairs (by decide +kernel) q
  have c (q : Wire) : controlSwap (outer q) = outer (controlSwap q) :=
    chainComm _ controlSwap.injective earlyPairs (by decide +kernel) q
  have h : unparkedCaller physical =
      pullState (FlagTop.rho layout) (pullState controlSwap (pullState pointPlace physical)) := by
    apply State.extensionality
    · rfl
    · funext q
      change physical.basis (holdMap (outer q)) = physical.basis (pointPlace (controlSwap (FlagTop.rho layout q)))
      apply congrArg physical.basis
      simp only [holdMap, topMap, StairSiteAvoidance.UG, Function.comp_apply, pointPlace, Equiv.trans_apply]
      change park (Wrapper5.U layout (controlSwap (FlagTop.rho layout (outer q)))) =
        park (Wrapper5.U layout (outer (controlSwap (FlagTop.rho layout q))))
      rw [r q, c (FlagTop.rho layout q)]
  rw [h, placed, FieldFrameOB5.pull_swap_zero _ _ logical d b]

open Classical in
structure Erased (C R : Point) (b : Bool) (u : State) : Prop where
  x : regValue layout.point.x u.basis = formatX C b (dialogOrdinary b R C) R
  y : regValue layout.point.y u.basis = AboveFieldTagDevelop.formatY C b (dialogOrdinary b R C) R
  control : u.basis layout.control = false
  finite : u.basis layout.point.finite = false
  generic : u.basis layout.genericSelect = dialogOrdinary b R C
  eneg : u.basis layout.core.equalNegY = false
  double : u.basis layout.doubleSelect = false
  clean : ∀ q ∈ layout.dialogPool, q ≠ pkW layout → u.basis q = false
  parked : u.basis (pkW layout) =
    (dialogOrdinary b R C && decide ((triOf C).A < ControlSentinelDevelop.ordinaryX R))


theorem erased {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (b : Bool) (R : Point) (s : State) (tape : List Bool) (hs : encodes b R s.basis) :
    Erased (.some hc) R b (run (logicalPrelude (.some hc)) tape s) := by
  classical
  let C : Point := .some hc
  let G := dialogOrdinary b R C
  let S := FlagTop.stageNew layout C (pkW layout)
  let E := AboveFieldPointDevelop.encode C
  let n := tape.drop (measurementCount S)
  let st := run S (tape.take (measurementCount S)) s
  let a := run E (n.take (measurementCount E)) st
  have staged : Staged C R b st :=
    stage_values hc b R s _ (StairCallerMiddle.boundary_of_encodes b R s hs)
  have hg : G = ControlSentinelDevelop.generic C b R :=
    ControlSentinelDevelop.generic_agrees C R b (WeierstrassCurve.Affine.Point.some_ne_zero hc)
  have active : G = true → b = true := by
    rw [hg]
    cases b <;> simp [ControlSentinelDevelop.generic]
  have corner : (b && !G) = true → ControlSentinelDevelop.corner C R := by
    rw [hg]
    cases b <;> by_cases h : ControlSentinelDevelop.corner C R <;>
      simp [ControlSentinelDevelop.generic, h]
  have data := (AboveFieldPointDevelop.encode_spec hc b G R st (n.take (measurementCount E))
    active corner staged.x staged.y staged.control staged.generic
    (fun i => staged.clean _ (work_pool i) (work_off_pk i))).1
  have pool (q : Wire) (hq : q ∈ layout.dialogPool) (off : q ≠ pkW layout) : a.basis q = false :=
    (data.rest q (pool_off_xy q hq)).trans (staged.clean q hq off)
  have ea : run AboveFieldPointDevelop.eraseB (n.drop (measurementCount E)) a =
      put a layout.control false := by
    apply AboveFieldPointDevelop.eraseB_run a _ _ _ data.x data.y
      ((data.rest _ finite_off_xy).trans staged.finite)
      (fun q hq => pool _ (AboveFieldPointDevelop.marker_work_pool q hq)
        (AboveFieldPointDevelop.marker_work_off_pk q hq))
    rw [(data.rest _ generic_off_xy).trans staged.generic,
      AboveFieldPointDevelop.format_recover C b G R active]
    exact (data.rest _ control_off_xy).trans staged.control
  change Erased C R b (run (S ++ E ++ AboveFieldPointDevelop.eraseB) tape s)
  rw [List.append_assoc, run_append, run_append, ea]
  refine ⟨(put_reg _ a _ _ (by decide +kernel)).trans data.x,
    (put_reg _ a _ _ (by decide +kernel)).trans data.y, put_at _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (put_away a _ _ false finite_off_control).trans ((data.rest _ finite_off_xy).trans staged.finite)
  · exact (put_away a _ _ false generic_off_control).trans ((data.rest _ generic_off_xy).trans staged.generic)
  · exact (put_away a _ _ false eneg_off_control).trans ((data.rest _ eneg_off_xy).trans staged.eneg)
  · exact (put_away a _ _ false double_off_control).trans ((data.rest _ double_off_xy).trans staged.double)
  · intro q hq off
    exact (put_away a _ _ false (pool_off_control q hq)).trans (pool q hq off)
  · exact (put_away a _ _ false pk_off_control).trans
      ((data.rest _ (pool_off_xy _ (pk_pool layout layout_widths))).trans staged.parked)


theorem pullCleared (physical logical : State)
    (view : unparkedCaller physical = pullState (FlagTop.rho layout) logical) :
    clearedCaller physical = pullState (FlagTop.rho layout) (put logical (pkW layout) false) := by
  rw [clearedCaller, view]
  have h := pullState_write (FlagTop.rho layout) FlagTop.rho_injective
    logical.phase logical.basis (pkW layout) false
  rw [FlagTop.rho_pk] at h
  exact h.symm


open Classical in
theorem afterPrelude {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (b : Bool) (R : Point) (s : State) (tape : List Bool) (hs : encodes b R s.basis) :
    let C : Point := .some hc
    let G := dialogOrdinary b R C
    let X : Fp := formatX C b G R
    let Y : Fp := AboveFieldTagDevelop.formatY C b G R
    let t := run (placedPrelude C) tape s
    PointDialogValues layout X Y G (clearedCaller t).basis (clearedCaller t).basis ∧
    (unparkedCaller t).basis (pkW layout) = flag X cx (clearedCaller t) ∧
    X + (if G then -cx else 0) ≠ 0 := by
  classical
  dsimp only
  let C : Point := .some hc
  let G := dialogOrdinary b R C
  let X : Fp := formatX C b G R
  let Y : Fp := AboveFieldTagDevelop.formatY C b G R
  let t := run (placedPrelude C) tape s
  let u := run (logicalPrelude C) tape s
  let a := put u (pkW layout) false
  have fr := erased hc b R s tape hs
  have up : unparkedCaller t = pullState (FlagTop.rho layout) u :=
    pullOrdinary t u (pullPrelude hs C tape) fr.double fr.control
  have ca : clearedCaller t = pullState (FlagTop.rho layout) a := pullCleared t u up
  have xv : X.val = formatX C b G R :=
    ZMod.val_natCast_of_lt (AboveFieldTagDevelop.format_bounds C b G R).1
  have yv : Y.val = AboveFieldTagDevelop.formatY C b G R :=
    ZMod.val_natCast_of_lt (AboveFieldTagDevelop.format_bounds C b G R).2
  have ax : regValue layout.point.x a.basis = X.val :=
    (put_reg _ u _ _ (by decide +kernel)).trans (fr.x.trans xv.symm)
  have ay : regValue layout.point.y a.basis = Y.val :=
    (put_reg _ u _ _ (by decide +kernel)).trans (fr.y.trans yv.symm)
  have af : a.basis layout.point.finite = false :=
    (put_away u _ _ false finite_off_pk).trans fr.finite
  have ag : a.basis layout.genericSelect = G :=
    (put_away u _ _ false generic_off_pk).trans fr.generic
  have ae : a.basis layout.core.equalNegY = false :=
    (put_away u _ _ false eneg_off_pk).trans fr.eneg
  have ad : a.basis layout.doubleSelect = false :=
    (put_away u _ _ false double_off_pk).trans fr.double
  have az : regValue layout.dialogPool a.basis = 0 := by
    apply (regValue_zero _ _).mpr
    intro q hq
    by_cases eq : q = pkW layout
    · subst q; exact put_at _ _ _
    · exact (put_away u _ _ false eq).trans (fr.clean q hq eq)
  have pd := pulled_values a X Y G ax ay af ag ae ad az
  have vals : PointDialogValues layout X Y G (clearedCaller t).basis (clearedCaller t).basis := by
    rw [ca]
    exact ⟨pd.1, pd.2.1, pd.2.2.1, pd.2.2.2, fun _ _ => rfl⟩
  have pk : (unparkedCaller t).basis (pkW layout) = u.basis (pkW layout) := by
    rw [up]
    change u.basis (FlagTop.rho layout (pkW layout)) = _
    rw [FlagTop.rho_pk]
  have xCode (yes : G = true) : X.val = codeX R := by
    rw [xv, codeX_ordinary]
    simp [formatX, yes]
  refine ⟨vals, ?_, ?_⟩
  · change (unparkedCaller t).basis (pkW layout) = flag X cx (clearedCaller t)
    rw [pk, fr.parked, flag, vals.generic]
    by_cases yes : G = true
    · simpa only [codeX_ordinary] using flag_eq hc b R X (xCode yes)
    · have no : G = false := by cases he : G <;> simp_all
      change (G && _) = (if G = true then _ else false)
      simp only [no, Bool.false_and, Bool.false_eq_true, if_false]
  · change X + (if G then -cx else 0) ≠ 0
    by_cases yes : G = true
    · obtain ⟨_, rn, re, ri, rh⟩ :=
        (dialogOrdinary_true b R C (WeierstrassCurve.Affine.Point.some_ne_zero hc)).mp yes
      cases R with
      | zero => exact (rn rfl).elim
      | @some x y ht =>
        have xeq : X = x := ZMod.val_injective _ (xCode yes)
        simp only [yes, if_true, xeq, ← sub_eq_add_neg]
        exact sub_ne_zero.mpr (dialog_denominators_ne_zero ht hc re ri rh).1
    · have no : G = false := by cases he : G <;> simp_all
      rw [no]
      simp only [Bool.false_eq_true, if_false, add_zero]
      exact formatX_fp_ne_zero C b G R

/-- The literal relocated point prefix supplies both input premises of the
physical sign clear on every measurement record. -/
theorem clear_from_encoding {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (b : Bool) (R : Point) (s : State) (m tape : List Bool) (hs : encodes b R s.basis) :
    let u := run (placedPrelude (.some hc) ++ physicalPrefix cx cy) m s
    run placedBracket tape u = ⟨u.phase, writeBit u.basis 4625 false⟩ := by
  dsimp only
  rw [run_append, run_take]
  obtain ⟨vals, pk, hx⟩ := afterPrelude hc b R s m hs
  exact clear_after_physical_of_frame cx cy _ _ _ _ _ tape vals hx pk



theorem spare_from_encoding {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (b : Bool) (R : Point) (s : State) (m : List Bool) (hs : encodes b R s.basis) :
    (run (placedPrelude (.some hc) ++ physicalPrefix cx cy) m s).basis 9814 = false := by
  rw [run_append, run_take]
  obtain ⟨vals, pk, hx⟩ := afterPrelude hc b R s m hs
  exact physical_spare_of_frame cx cy _ _ _ _ _ vals hx pk

end ECDSAAdd.Entrant.CanonicalRelocatedStage



namespace ECDSAAdd.Entrant.SelectorHandoff

open Challenge StairCertificate StairPhysicalInventory StairPhysicalLayout


def move (src dst : Wire) : Program := [.CX src dst, .CX dst src]


theorem move_run (flag src dst : Wire) (hfs : flag ≠ src) (hfd : flag ≠ dst) (hsd : src ≠ dst)
    (s : State) (hs : s.basis src = false) (hd : s.basis dst = false) (records : List Bool) :
    run (move src dst) records (pullState (Equiv.swap flag src) s) =
      pullState (Equiv.swap flag dst) s := by
  apply State.extensionality
  · rfl
  · funext q
    by_cases hqf : q = flag
    · subst q
      simp [move, run, pullState, writeBit, Equiv.swap_apply_def, hfs, hfs.symm, hfd, hfd.symm,
        hsd, hsd.symm, hs, hd]
    · by_cases hqs : q = src
      · subst q
        simp [move, run, pullState, writeBit, Equiv.swap_apply_def, hfs.symm, hfd.symm,
          hsd, hsd.symm, hs, hd]
      · by_cases hqd : q = dst
        · subst q
          simp [move, run, pullState, writeBit, Equiv.swap_apply_def, hfs.symm, hfd.symm,
            hsd, hsd.symm, hd]
        · simp [move, run, pullState, writeBit, Equiv.swap_apply_def, hfs.symm, hfd.symm,
            hsd, hsd.symm, hqf, hqs, hqd]


end ECDSAAdd.Entrant.SelectorHandoff


namespace ECDSAAdd.Entrant.Canonical1541FirstStage

open ECDSAAdd Challenge Arithmetic Secp256k1
open CanonicalFirstPack CanonicalPlacedEntry CanonicalRelocatedStage
open SelectorHandoff
open Baselines

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
attribute [local irreducible] run measurementCount wires


def before (C : Point) (cx cy : Fp) : Program := placedPrelude C ++ physicalPrefix cx cy

def firstStage (C : Point) (cx cy : Fp) : Program :=
  before C cx cy ++ placedBracket ++ move 4112 4625


/-- Exact placed point entry, division prefix, sign clear and first selector transfer.
The reference has its sign cleared before the selector is moved onto that wire. -/
theorem firstStage_run {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (b : Bool) (R : Point) (s : State) (m : List Bool) (hs : encodes b R s.basis) :
    let parked := run (before (.some hc) cx cy) m s
    let stock := pullState park parked
    run (firstStage (.some hc) cx cy) m s =
      pullState (Equiv.swap (9814 : Wire) 4625) (ParityEven.put stock 4625 false) := by
  dsimp only
  let v := run (before (.some hc) cx cy) m s
  let stock := pullState park v
  let clear := ParityEven.put stock 4625 false
  let cutTape := m.drop (measurementCount (before (.some hc) cx cy))
  have zero := spare_from_encoding hc b R s m hs
  have clearOuter : clear.basis 4112 = false := by
    change writeBit (fun q => v.basis (park q)) 4625 false 4112 = false
    rw [writeBit, Function.update_of_ne (by decide : (4112 : Wire) ≠ 4625), Equiv.swap_apply_right]
    exact zero
  have clearSign : clear.basis 4625 = false := by simp [clear, ParityEven.put, writeBit]
  have parkSign : park 4625 = 4625 := by decide +kernel
  have undo : pullState park stock = v := StairField13V3.pullState_swap_swap _ _ _
  have comm := pullState_write park park.injective stock.phase stock.basis 4625 false
  rw [parkSign] at comm
  change pullState park clear = ParityEven.put (pullState park stock) 4625 false at comm
  rw [undo] at comm
  have sign := clear_from_encoding hc b R s m cutTape hs
  change run placedBracket cutTape v = ParityEven.put v 4625 false at sign
  have cnt : measurementCount placedBracket = 0 := (ParityHost5.setup_counts _ _).2.1
  have cat (P Q : Program) (rec : List Bool) (u : State) :
      run (P ++ Q) rec u = run Q (rec.drop (measurementCount P)) (run P rec u) := by rw [run_append, run_take]
  simp only [firstStage, List.append_assoc, cat, cnt, List.drop_zero]
  change run (move 4112 4625) cutTape (run placedBracket cutTape v) = _
  rw [sign, ← comm]
  exact move_run 9814 4112 4625 (by decide) (by decide) (by decide) clear
    clearOuter clearSign cutTape


def stockBefore (C : Point) (cx cy : Fp) : Program :=
  renameProgram (Wrapper5.U layout) (Stair44PointMap.encode (logicalPrelude C)) ++
    renameProgram topMap (routedPrefix cx cy)


theorem before_held (C : Point) (cx cy : Fp) :
    before C cx cy = renameProgram park (stockBefore C cx cy) := by
  simp only [before, stockBefore, placedPrelude_shape, physicalPrefix, holdMap,
    Six505.rename_append, renameProgram_comp]


theorem firstStage_stock {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (b : Bool) (R : Point) (s : State) (m : List Bool) (hs : encodes b R s.basis) :
    run (firstStage (.some hc) cx cy) m s = pullState (Equiv.swap (9814 : Wire) 4625)
      (ParityEven.put (run (stockBefore (.some hc) cx cy) m s) 4625 false) := by
  have clean : pullState park s = s :=
    FieldFrameOB5.pull_swap_zero _ _ s (hs.2.2 _ (by decide)) (hs.2.2 _ (by decide))
  have state : pullState park (run (before (.some hc) cx cy) m s) =
      run (stockBefore (.some hc) cx cy) m s := by
    rw [before_held, run_rename _ park.injective, clean]
  have h := firstStage_run hc b R s m hs
  dsimp only at h
  rwa [state] at h

end ECDSAAdd.Entrant.Canonical1541FirstStage




open ECDSAAdd.Entrant.StairPacket.WindowSites (packet_avoids_wire)
open ECDSAAdd.Entrant.StairPacket.WindowSites (ogroup_avoids_wire)
open ECDSAAdd.Entrant.StairPacket.ExteriorDivReady (begin_pair_odd)

namespace ECDSAAdd.Entrant.CanonicalFirstFieldSupport

open ECDSAAdd Arithmetic MappedCompressed Challenge Baselines
open StairPacket StairPacket.WindowFieldCosts StairConcreteAssembly
open StairOuterPlacement StairPhysicalLayout StairSemanticFinal
open Secp256k1 StairPacket.WindowFieldMask StairPacket.WindowFieldJourney

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
attribute [local irreducible] run wires StairArchiveInactive.packet

def sign : Wire := base 510

theorem coverTest : (List.range' 1 84).all (fun j =>
    !(StairArchiveInactive.cover j).contains (StairArchiveInactive.preimage j sign)) = true := by
  have pre : OB5.sig 511 (StairArchiveInactive.host.symm sign) = sign := by decide +kernel
  have covers : (List.range' 1 84).all (fun j => !(StairArchiveInactive.cover j).contains sign) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro j hj
  have bound := List.mem_range'_1.mp hj
  rw [WindowSites.preimage_const j (by omega) sign
    (by rw [pre]; decide) (by rw [pre]; decide) (by rw [pre]; decide), pre]
  exact List.all_eq_true.mp covers j hj

theorem opkOmits (d : Bool) (j : Nat) (lo : 1 ≤ j) (hi : j ≤ 84) :
    sign ∉ wires (opk d j) :=
  fun h => packet_avoids_wire sign coverTest d j lo hi (ot_opk_sub d j h)

theorem ogroupOmits (d : Bool) (j n : Nat) (lo : 1 ≤ j) (hi : j + n ≤ 85) :
    sign ∉ wires (ogroup d j n) :=
  ogroup_avoids_wire sign (opkOmits d) j n lo hi

theorem hookSites :
    WindowBankCheck.banks.all (fun j => !(StairArchiveRelease.fieldSites j).contains sign) = true := by
  decide +kernel

theorem hookOmits (j : Nat) (mem : j ∈ WindowBankCheck.banks)
    (op : StairArchiveRelease.Stage) : sign ∉ wires (StairArchiveRelease.fieldHook j op) := by
  intro used
  have range : j ∈ List.range' 1 83 := by
    simp only [WindowBankCheck.banks, List.mem_cons, List.not_mem_nil, or_false] at mem
    apply List.mem_range'_1.mpr
    omega
  rw [StairArchiveRelease.fieldHook, renameProgram_support] at used
  obtain ⟨x, hx, eq⟩ := Finset.mem_image.mp used
  have len : (StairArchiveRelease.fieldSites j).length = 121 := by
    have h := (ArchiveFieldScratch.layout_frame j range).2
    rwa [← StairArchiveRelease.field_layout, List.length_map] at h
  have lt : x < (StairArchiveRelease.fieldSites j).length :=
    len ▸ (Finset.mem_range.mp (StairArchiveRelease.sub op hx))
  have site : StairArchiveRelease.fieldPort j x ∈ StairArchiveRelease.fieldSites j := by
    simp only [StairArchiveRelease.fieldPort, List.getElem?_eq_getElem lt, Option.getD_some, List.getElem_mem]
  have no := List.all_eq_true.mp hookSites j mem
  rw [eq] at site
  simp only [List.contains_iff_mem.mpr site, Bool.not_true, Bool.false_eq_true] at no

theorem tenOmits (d : Bool) (j : Nat) (mem : j ∈ WindowBankCheck.banks) :
    sign ∉ wires (oten j (!d)) := by
  have bounds : 1 ≤ j ∧ j ≤ 83 := by
    simp only [WindowBankCheck.banks, List.mem_cons, List.not_mem_nil, or_false] at mem
    omega
  intro h
  simp only [oten, wires_append, Finset.mem_union] at h
  rcases h with h | h | h | h | h
  · exact hookOmits j mem _ h
  · cases d <;> simp only [ofirst, Bool.not_false, Bool.not_true, if_true, if_false,
      Bool.false_eq_true] at h
    · exact opkOmits false (j + 1) (by omega) (by omega) h
    · exact opkOmits true j bounds.1 (by omega) h
  · exact hookOmits j mem _ h
  · cases d <;> simp only [osecond, Bool.not_false, Bool.not_true, if_true, if_false,
      Bool.false_eq_true] at h
    · exact opkOmits false j bounds.1 (by omega) h
    · exact opkOmits true (j + 1) (by omega) (by omega) h
  · exact hookOmits j mem _ h

theorem notAppend {q : Wire} {a b : Program}
    (ha : q ∉ wires a) (hb : q ∉ wires b) : q ∉ wires (a ++ b) := by
  rw [wires_append]
  exact fun h => (Finset.mem_union.mp h).elim ha hb

theorem bodyOmits (d : Bool) : sign ∉ wires (group84Body d) := by
  have legs (j n : Nat) (lo : 10 ≤ j) (hi : j + n ≤ 85) : sign ∉ wires (rgroup d j n) :=
    rgroup_avoids d sign j n (by decide) (ogroupOmits d j n (by omega) hi)
  have orderedOmits (a b : Program) :
      sign ∉ wires (ordered d a b) ↔ sign ∉ wires a ∧ sign ∉ wires b := by
    cases d <;> simp only [ordered, Bool.false_eq_true, if_false, if_true, wires_append, Finset.mem_union, not_or]
    exact and_comm
  simp (disch := decide) only [group84Body, orderedOmits, tenOmits d, legs, and_self, not_false_eq_true]

theorem tagOmits (P : Program) (inside : ∀ q ∈ wires P, q < 105) :
    sign ∉ wires (renameProgram tagPort P) := by
  intro h
  rw [renameProgram_support] at h
  obtain ⟨x, hx, eq⟩ := Finset.mem_image.mp h
  have lt : x < tagSites.length := tagSites_length ▸ inside x hx
  have site : tagPort x ∈ tagSites := by
    simp only [tagPort, List.getElem?_eq_getElem lt, Option.getD_some, List.getElem_mem]
  exact (by decide +kernel : sign ∉ tagSites) (eq ▸ site)

theorem renameOmits (f : Wire → Wire) (inj : Function.Injective f)
    (P : Program) (q : Wire) (none : q ∉ wires P) :
    f q ∉ wires (renameProgram f P) := by
  rw [renameProgram_support]
  rintro h
  obtain ⟨w, hw, same⟩ := Finset.mem_image.mp h
  exact none (inj same ▸ hw)

/-- Complete group84 omits the compact sign. This includes tags, native/raw
packets, and both measurement correction lists. -/
theorem group84_omits (d : Bool) : sign ∉ wires (group84 d) := by
  have b : sign ∉ wires (renameProgram tagSwap (group84Body d)) := by
    have z := renameOmits tagSwap tagSwap.injective _ sign (bodyOmits d)
    rw [show tagSwap sign = sign from by decide +kernel] at z
    exact z
  have tags := notAppend (notAppend (tagOmits _ TagPack1542.packTagProg_wires_lt) b)
    (tagOmits _ TagPack1542.unpackTagProg_wires_lt)
  have first := ogroupOmits d 1 9 (by decide) (by decide)
  unfold group84
  cases d
  · exact notAppend tags first
  · exact notAppend first tags

theorem firstOddOmits (d : Bool) :
    sign ∉ wires (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf d) := by
  intro hit
  unfold JointOdd1588.hostedFirstPacketOdd at hit
  rcases StairWireCheck.rebindMany_support StairSchedule.exclusiveRoles (hostPlan.firstPacket d)
    (JointOdd1588.placedFirstPacketOdd WindowCallerCosts.oddFirstHalf d) sign hit with host | role | orig
  · exact (by cases d <;> decide +kernel : sign ∉ hostPlan.firstPacket d) host
  · exact (by decide +kernel : sign ∉ StairSchedule.exclusiveRoles) role
  · have bound := JointOdd1588.placedFirstPacketOdd_passSup
      WindowCallerCosts.oddFirstHalf d (WindowCallerCosts.oddFirstHalf_support d)
    exact (by decide +kernel : StairWireCheck.fpSup sign ≠ true)
      (StairWireCheck.allSites_sound _ _ bound _ orig)

theorem clearOmits : sign ∉ wires FourScratchWindow.clearProgram := by
  have b : StairWireCheck.allSites (fun q => q != sign) FourScratchWindow.clearProgram = true := by
    decide +kernel
  intro used
  have z := StairWireCheck.allSites_sound _ _ b _ used
  simp at z

def firstFieldKernel : Program := ExteriorDivPieces.beforeGroupOdd ++
  renameProgram ExteriorPorts.fieldEquiv (group84 true)
def firstField : Program := renameProgram kernelPlace firstFieldKernel

theorem firstFieldKernel_omits : sign ∉ wires firstFieldKernel := by
  have before : sign ∉ wires ExteriorDivPieces.beforeGroupOdd := by
    have h := notAppend (firstOddOmits true) clearOmits
    have z := renameOmits StairField13V3.fieldMap StairField13V3.fieldMap_injective _ sign h
    rw [show StairField13V3.fieldMap sign = sign from by decide +kernel,
      ← StairField13V3.fieldRename_eq] at z
    exact z
  have g := renameOmits ExteriorPorts.fieldEquiv ExteriorPorts.fieldEquiv.injective _ sign (group84_omits true)
  rw [show ExteriorPorts.fieldEquiv sign = sign from by decide +kernel] at g
  exact notAppend before g

theorem firstFieldKernel_support : wires firstFieldKernel ⊆ callerDomain := by
  have h := WindowReleaseProof.divisionNC_sites
  simp only [WindowMiddleContract.div_head_splitNC, ExteriorDivReady.newShapeOddCutNC,
    ExteriorDivReady.prefixWOdd, firstFieldKernel, wires_append, Finset.union_subset_iff] at h ⊢
  tauto

theorem fullPlaceInjective : ∀ a ∈ callerDomain, ∀ b ∈ callerDomain,
    kernelPlace a = kernelPlace b → a = b := by
  intro a ha b hb same
  apply wireFn2_injOn_caller layout layout_widths layout_nodup a ha b hb
  exact FlagTop.rho_injective ((Equiv.swap layout.doubleSelect layout.control).injective
    ((Wrapper5.U layout).injective same))

theorem firstField_omits_4625 : (4625 : Wire) ∉ wires firstField := by
  rw [firstField, renameProgram_support]
  rintro h
  obtain ⟨q, hq, placed⟩ := Finset.mem_image.mp h
  have signSite : sign ∈ callerDomain := base_mem_caller 510 (by decide)
  have signPlaced : kernelPlace sign = 4625 := by decide +kernel
  have same := fullPlaceInjective q (firstFieldKernel_support hq) sign signSite (placed.trans signPlaced.symm)
  exact firstFieldKernel_omits (same ▸ hq)

def nextScratch : Wire := base 1030

theorem nextScratch_placed : outerPlace nextScratch = 4889 := by decide +kernel

theorem renameHas (f : Wire → Wire) (P : Program) (q : Wire)
    (h : q ∈ wires P) : f q ∈ wires (renameProgram f P) := by
  rw [renameProgram_support]
  exact Finset.mem_image_of_mem _ h

/-- The third majority in the coherent prefix writes carry bit 3.
Reading a short instruction prefix avoids evaluating the complete adder. -/
def carryPrefix : Program :=
  let L := Q6EndpointCell.ports base (base 2409)
  let cs := (Q6Structural.q6Carry L).take 255
  CoherentTail.addPrefix (L.ylow.drop 1) (L.low.drop 1) (cs.drop 1)
    L.ymsb L.rmsb L.one (cs.getD 0 0)

theorem carryGate :
    (carryPrefix.take 15)[14]? = some (.CCX (base 2059) (base 514) (base 515)) := by
  decide +kernel

theorem carryInHalf : base 515 ∈ wires (R2Life760.half760 true) := by
  let L := Q6EndpointCell.ports base (base 2409)
  have h : base 515 ∈ wires (carryPrefix.take 15) := by decide +kernel
  have h0 := SixCarryPatchSupport.take_support carryPrefix 15 h
  have mv := renameHas (Equiv.swap (base 760) (L.low.getD 0 0)) carryPrefix (base 515) h0
  rw [show Equiv.swap (base 760) (L.low.getD 0 0) (base 515) = base 515 from by decide +kernel] at mv
  have raw : base 515 ∈ wires (Q6LifetimeResearch.rawAdd (base 760) L) := by
    simp only [Q6LifetimeResearch.rawAdd, Q6LifetimeResearch.move, wires_append, Finset.mem_union]
    tauto
  rw [R2Life760.half760_true]
  simp only [Q6LifetimeResearch.half, if_true, Q6LifetimeResearch.forward, wires_append, Finset.mem_union]
  tauto

theorem carryInBasePacket : base 515 ∈ wires (Rolling1588.basePacket true 1) := by
  let a := Equiv.swap (base 719) (Rolling1588.s 1 2)
  let b := Equiv.swap (Rolling1588.packetCarry 1) (Rolling1588.g 1 3)
  have h1 := renameHas a _ (base 515) carryInHalf
  rw [show a (base 515) = base 515 from by decide +kernel] at h1
  have h2 := renameHas b _ (base 515) h1
  rw [show b (base 515) = base 515 from by decide +kernel] at h2
  have half : base 515 ∈ wires (Rolling1588.halfWindow true 1 3 2) := by
    simp only [Rolling1588.halfWindow, ControlLoan1589.loanWindow, wires_append, Finset.mem_union]
    exact Or.inl (Or.inr h2)
  simp only [Rolling1588.basePacket, Rolling1588.cell, if_true, wires_append, Finset.mem_union]
  tauto

theorem nextScratch_surface : nextScratch ∈ WindowFieldView.surface := by
  have first := renameHas (shifted (Placement5.pi 1)) _ (base 515) carryInBasePacket
  rw [show shifted (Placement5.pi 1) (base 515) = nextScratch from by decide +kernel] at first
  have second := renameHas (OB5.sig 511) _ nextScratch first
  rw [show OB5.sig 511 nextScratch = nextScratch from by decide +kernel] at second
  have third := renameHas StairArchiveInactive.host _ nextScratch second
  rw [show StairArchiveInactive.host nextScratch = nextScratch from by decide +kernel] at third
  have packet : nextScratch ∈ wires (StairArchiveInactive.packet true 1) := by
    rw [StairArchiveInactive.packet, StairArchiveInactive.hosts_eq, StairGroups.packet_zero,
      Rolling1588.packet]
    exact third
  rw [WindowFieldView.surface]
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
    ⟨1, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, Finset.mem_union_right _ packet⟩)

theorem nextScratch_OCut (c : Nat) (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) (r : State)
    (h : WindowFieldView.OCut c origin r) : r.basis nextScratch = false := by
  obtain ⟨_, X, Y, ideal, frame, tracks⟩ := h
  have z := RouteA.Rolling1588.cutFrame_zero_region
    (WindowFieldView.oddCutWord c) (WindowFieldView.oddCutWord c) c origin ctx X Y
    (pullState WindowFieldView.wire ideal) frame 1030 (Or.inr (by unfold Placement5.holeRegion; decide))
  change ideal.basis (WindowFieldView.wire nextScratch) = false at z
  rw [show WindowFieldView.wire nextScratch = nextScratch from by decide +kernel] at z
  exact (tracks nextScratch nextScratch_surface (by decide)).trans z

/-- The actual selected first group's output is clean at the next selector
host. The parallel reference is at OCut 85 on the exact group tape. -/
theorem group84_nextScratch
    (x : Nat) (rows : Nat → Nat) (rb : ∀ j ∈ bankIds, rows j < 63145)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (en : origin (base 2400) = true) (tr : StairField2V3Seg.TraceOK x origin)
    (history : ∀ j ∈ bankIds, ArchiveStockRows.Chronology (5*j-5) x ECDSAAdd.p (rows j))
    (a r : State) (m : List Bool) (fit : Fits rows (initialCode true) a r)
    (cut : WindowFieldView.OCut 1 origin r) (tag : WindowFieldView.TagReady r) :
    (run (group84 true) m a).basis nextScratch = false := by
  have h := WindowFieldView.othree_run true x rows rb origin ctx en tr history m a r fit cut tag
  have rcut := WindowFieldView.oselected true 1 84 (by decide) (by decide) origin ctx en r
    (oreferenceTape1542 true m) cut
  exact (h.outside nextScratch (by decide +kernel)).trans
    (nextScratch_OCut 85 origin ctx _ rcut)

section FirstDivision

open ExteriorDivPieces ExteriorDivReady ExteriorPorts
open WindowStartStates Rolling1588Lifetime
attribute [local irreducible] measurementCount

theorem group_scratch_from_pair {x : Nat} {rows : StockArchiveBanks.Bank → Nat} (a r : State)
    (pair : StockArchiveBanks.Paired true x a r rows) (m : List Bool)
    (atCut : ∃ origin, FrontierReplay1591.Context origin ∧ origin (base 2400) = true ∧
      StairField2V3Seg.TraceOK x origin ∧ WindowFieldView.OCut 1 origin (pullState fieldEquiv r) ∧
        WindowFieldView.TagReady (pullState fieldEquiv r)) :
    (run (group84 true) m (pullState fieldEquiv a)).basis nextScratch = false := by
  obtain ⟨origin, ctx, en, tr, cut, tag⟩ := atCut
  obtain ⟨bound, history⟩ := ExteriorEntryCut.history pair.labels
  exact group84_nextScratch x _ bound origin ctx en tr history _ _ m
    (fitsPull fieldEquiv fieldEquiv.injective fieldFix (fits pair)) cut tag

theorem group_after_prefix (P : Program) (s : State) (m : List Bool)
    (clean : (run (group84 true) (m.drop (measurementCount P)) (pullState fieldEquiv (run P m s))).basis nextScratch = false) :
    (run (P ++ renameProgram fieldEquiv (group84 true)) m s).basis (fieldPlace nextScratch) = false := by
  change (pullState fieldEquiv (run (P ++ renameProgram fieldEquiv (group84 true)) m s)).basis nextScratch = false
  rw [run_append, run_take, run_rename _ fieldEquiv.injective]
  exact clean

def ScratchCut (x : Nat) (r : State) : Prop :=
  ∃ origin, FrontierReplay1591.Context origin ∧ origin (base 2400) = true ∧
    StairField2V3Seg.TraceOK x origin ∧ WindowFieldView.OCut 1 origin (pullState fieldEquiv r) ∧
      WindowFieldView.TagReady (pullState fieldEquiv r)

theorem group_scratch_for_cut (P : Program) (s : State) (m : List Bool) {x : Nat}
    {rows : StockArchiveBanks.Bank → Nat} (r : State)
    (pair : StockArchiveBanks.Paired true x (run P m s) r rows) (cut : ScratchCut x r) :
    (run (P ++ renameProgram fieldEquiv (group84 true)) m s).basis (fieldPlace nextScratch) = false :=
  group_after_prefix P s m (group_scratch_from_pair (run P m s) r pair _ cut)

theorem scratch_reference_shape {odd std : State} (F : EntryFrame std)
    (agree : OddStockLockstep.AgreeOutsideR odd std) (n : List Bool) :
    run (beginR ++ beforeGroupOdd) n odd = run OddStockLockstep.stockOddDivPrefix3 n odd := by
  have cp : StairField13V3Clean.cp = checkpointPrimitives := rfl
  have add : (405 : Nat) + 4 = 409 := rfl
  have count : measurementCount beginR = measurementCount
      (renameProgram phaseHost (StairSchedule.firstPhase StairField13V3Clean.cp)) := by
    rw [beginR, original, add, pack, cp, WindowStockHead.shapeD, measurementCount_append,
      (renameProgram_counts _ _).2, (renameProgram_counts _ _).2, (renameProgram_counts _ _).2,
      measurementCount_append, Stair44Kernel.open_count]
  have rest : beforeGroupOdd = OddStockLockstep.stockOddDivBeforeGroup := by
    simp only [beforeGroupOdd, OddStockLockstep.stockOddDivBeforeGroup,
      JointOdd1588.hostedFirstPacketOdd, StairConcreteAssembly.hostPlan]
  have head := OddStockLockstep.divLead_eq_firstPhase_odd F agree (n.take (measurementCount beginR))
  rw [← refBegin] at head
  rw [OddStockLockstep.stockOddDivPrefix3, run_append beginR,
    run_append (renameProgram phaseHost (StairSchedule.firstPhase StairField13V3Clean.cp)),
    ← count, rest, head]

theorem scratch_from_pair_cut {x : Nat} (s : State) (r : Prop)
    (cut : r ∧ ∃ origin, FrontierReplay1591.Context origin ∧ origin (base 2400) = true ∧
      StairField2V3Seg.TraceOK x origin ∧ WindowFieldView.OCut 1 origin (StairField2V3Seg.pullIn s) ∧
      WindowFieldView.TagReady (StairField2V3Seg.pullIn s)) : ScratchCut x s := by
  exact cut.2

theorem scratch_at_same {x : Nat} (r a : State) (equal : r = a) (cut : ScratchCut x a) : ScratchCut x r :=
  equal.symm ▸ cut

theorem scratch_reference_cut {odd std : State} (F : EntryFrame std)
    (agree : OddStockLockstep.AgreeOutsideR odd std)
    (numerator : regValue OddStockLockstep.fieldR odd.basis = P1Life.oddWord (F.Y / 2)) (n : List Bool) :
    ScratchCut F.x (run (beginR ++ beforeGroupOdd) n odd) := by
  exact scratch_at_same _ _ (scratch_reference_shape F agree n)
    (scratch_from_pair_cut (run OddStockLockstep.stockOddDivPrefix3 n odd) _
      (OddStockLockstep.stockOddDiv_cut3 F agree numerator n))

theorem prefix_pair_at {odd std : State} (F : EntryFrame std)
    (agree : OddStockLockstep.AgreeOutsideR odd std) (m : List Bool) :
    ∃ n, StockArchiveBanks.Paired true F.x (run (beginW ++ beforeGroupOdd) m odd)
      (run (beginR ++ beforeGroupOdd) n odd) (StockRowVector.rows F.x ECDSAAdd.p) := by
  obtain ⟨n0, pair0⟩ := begin_pair_odd F agree m
  refine ⟨joinTapes beginR n0 (m.drop (measurementCount beginW)), ?_⟩
  rw [run_append beginW, run_take, joined]
  exact pair0.through _ beforeOddFree _

theorem scratch_prefix_shape : prefixWOdd =
    (beginW ++ beforeGroupOdd) ++ renameProgram fieldEquiv (group84 true) := rfl

theorem same_program_zero (P Q : Program) (m : List Bool) (s : State) (w : Wire)
    (e : P = Q) (h : (run Q m s).basis w = false) : (run P m s).basis w = false := e.symm ▸ h

theorem group_cut_in_prefix (odd : State) (m n : List Bool) (x : Nat) (rows : StockArchiveBanks.Bank → Nat)
    (pair : StockArchiveBanks.Paired true x (run (beginW ++ beforeGroupOdd) m odd)
      (run (beginR ++ beforeGroupOdd) n odd) rows)
    (cut : ScratchCut x (run (beginR ++ beforeGroupOdd) n odd)) :
    (run prefixWOdd m odd).basis (fieldPlace nextScratch) = false := by
  have out := group_scratch_for_cut (beginW ++ beforeGroupOdd) odd m (x := x) (rows := rows)
    (run (beginR ++ beforeGroupOdd) n odd) pair cut
  exact same_program_zero prefixWOdd _ m odd (fieldPlace nextScratch) scratch_prefix_shape out

/-- With the genuine odd division entry, 4889's logical site is clean after
the actual selected packet prefix, for any records. -/
theorem division_nextScratch {odd std : State} (F : EntryFrame std)
    (agree : OddStockLockstep.AgreeOutsideR odd std)
    (numerator : regValue OddStockLockstep.fieldR odd.basis = P1Life.oddWord (F.Y / 2))
    (m : List Bool) : (run prefixWOdd m odd).basis (fieldPlace nextScratch) = false := by
  obtain ⟨n, pair⟩ := prefix_pair_at F agree m
  have cut := scratch_reference_cut F agree numerator n
  exact group_cut_in_prefix odd m n F.x (StockRowVector.rows F.x ECDSAAdd.p) pair cut

theorem placed_division_nextScratch {odd std : State} (F : EntryFrame std)
    (agree : OddStockLockstep.AgreeOutsideR odd std)
    (numerator : regValue OddStockLockstep.fieldR odd.basis = P1Life.oddWord (F.Y / 2))
    (physical : State) (phase : odd.phase = physical.phase)
    (basis : ∀ q ∈ callerDomain, odd.basis q = physical.basis (kernelPlace q))
    (m : List Bool) :
    (run (renameProgram kernelPlace prefixWOdd) m physical).basis 4889 = false := by
  have support : wires prefixWOdd ⊆ callerDomain := by
    have h := WindowReleaseProof.divisionNC_sites
    rw [WindowMiddleContract.div_head_splitNC, ExteriorDivReady.newShapeOddCutNC,
      wires_append, wires_append] at h
    exact fun q hq => h (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hq))))
  have site : fieldPlace nextScratch ∈ callerDomain := by
    rw [show fieldPlace nextScratch = nextScratch from by decide +kernel]
    exact base_mem_caller 1030 (by decide)
  have h := (run_rename_pool kernelPlace callerDomain fullPlaceInjective prefixWOdd support m odd
      physical phase basis).2 (fieldPlace nextScratch) site
  rw [show kernelPlace (fieldPlace nextScratch) = 4889 from nextScratch_placed] at h
  exact h.trans (division_nextScratch F agree numerator m)

end FirstDivision

end ECDSAAdd.Entrant.CanonicalFirstFieldSupport


open ECDSAAdd.Entrant.OddStockLockstep (lowMap_eq_fieldPlace)
open ECDSAAdd.Entrant.OddStockLockstep (grpL_eq)
open ECDSAAdd.Entrant.OddStockLockstep (groupsRolesAfter_eps)
open ECDSAAdd.Entrant.StairPacket.ExteriorDivReady (starts_odd)

namespace ECDSAAdd.Entrant.OddStockLockstep
open ECDSAAdd Arithmetic RecordedQuantum Challenge MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3Couple StairField2V3Entry StairField2V3RecScratch StairField2V3ExitRec
open StairField2V3LastRecX StairField2V3EntryPlanR StairField2V3ExitPlanR
open StairField13V3 StairField13V3Clean StairOuterPlacement StairPhysicalLayout
open StairLoanExitReachX StairLoanField7Transport StairPacket

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
attribute [local irreducible] run measurementCount wires renameProgram cut Rolling1588TickGap.forward


theorem forwardStockFirstGroup {tStd : State} (F : EntryFrame tStd) : ∀ a b m', ForwardStockCut tStd 3 a b →
    ForwardStockCut tStd 4 (run (renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup true 1 84)) m' a)
      (run (grpL StairConcrete.bestLoans 0 1 84) m' b) := by
  rintro a b m' ⟨⟨u, rfl⟩, hrel⟩
  obtain ⟨⟨rec, hframe, hagree⟩, hloan⟩ := entryCut3_pin_loan F u
  have hclIn : ∀ q ∈ (StairSchedule.exclusiveRoles ++ hostPlan.group true 0 1 84).map lowMap,
      (run (cut eps 3) u tStd).basis q = false := by
    intro q hq
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
    rw [hp_group true 0 1 84 (by decide)] at hw
    rw [lowMap_eq_fieldPlace]
    exact hloan w hw
  have hclOut' : ∀ q ∈ (StairSchedule.exclusiveRoles.drop 0).map lowMap,
      (run (liftF (renameProgram (OB5.sig 511) (StairGroups.groups true 0 1 84))) m' (run (cut eps 3) u tStd)).basis q = false :=
    cleanCut_after (groupsRolesAfter_eps 3 0 1 84 (List.Mem.head _))
      (by rw [cut_succ eps 3 (eL 3 (by decide)), e3_L, grpL_eq]) tStd ⟨F⟩ u m'
  have hclOut : ∀ q ∈ StairSchedule.exclusiveRoles.map lowMap,
      (run (liftF (renameProgram (OB5.sig 511) (StairGroups.groups true 0 1 84))) m' (run (cut eps 3) u tStd)).basis q = false :=
    fun q hq => hclOut' q (by simpa only [List.drop_zero] using hq)
  have hstep := odd_ogroup84_step true F.x a (run (cut eps 3) u tStd) rec m' hrel hframe hagree hclIn hclOut
  rw [← grpL_eq] at hstep
  refine ⟨⟨WindowFieldJourney.joinTapes (cut eps 3) u m', ?_⟩, hstep⟩
  rw [cut_succ eps 3 (eL 3 (by decide)), e3_L, WindowFieldJourney.joined]

end ECDSAAdd.Entrant.OddStockLockstep

namespace ECDSAAdd.Entrant.StairPacket.ExteriorDivReady
open ECDSAAdd Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly Rolling1588Lifetime
open StockArchiveBanks WindowStartStates ExteriorPorts ExteriorDivPieces WindowFieldMask WindowFieldJourney
open OddStockLockstep StairField2V3Seg
open StairField13V3Clean StairLoanField7Transport

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
attribute [local irreducible] run measurementCount wires

theorem firstReferenceHead {tOdd tStd : State} (F : EntryFrame tStd)
    (agree : AgreeOutsideR tOdd tStd) (m : List Bool) :
    run (beginR ++ beforeGroupOdd) m tOdd = run stockOddDivPrefix3 m tOdd :=
  CanonicalFirstFieldSupport.scratch_reference_shape F agree m

/-- The actual odd reference, with its stock cut-4 tape. -/
theorem firstReferenceCut {tOdd tStd : State} (F : EntryFrame tStd)
    (agree : AgreeOutsideR tOdd tStd)
    (num : regValue fieldR tOdd.basis = P1Life.oddWord (F.Y / 2)) (m : List Bool) :
    ∃ std, ForwardStockCut tStd 4 (run prefixROdd m tOdd) std := by
  let P := beginR ++ beforeGroupOdd
  let Q := renameProgram fieldEquiv (WindowFieldCosts.ogroup true 1 84)
  let head := m.take (measurementCount P)
  let tail := m.drop (measurementCount P)
  obtain ⟨n, same⟩ := (stockOddDiv_cut3 F agree num head).1
  have atHead : ForwardStockCut tStd 3 (run P head tOdd) (run (StairField13V3.cut eps 3) n tStd) :=
    ⟨⟨n, rfl⟩, (congrArg (fun v => OddRel P1Life.oddWord P1Life.oddWord v
      (run (StairField13V3.cut eps 3) n tStd)) (firstReferenceHead F agree head).symm).mp same⟩
  let std := run (grpL StairConcrete.bestLoans 0 1 84) tail (run (StairField13V3.cut eps 3) n tStd)
  have h := forwardStockFirstGroup F _ _ tail atHead
  have split : run prefixROdd m tOdd = run Q tail (run P head tOdd) := run_append P Q m tOdd
  exact ⟨std, (congrArg (fun v => ForwardStockCut tStd 4 v std) split.symm).mp h⟩

/-- The selected first group and its odd replay agree off the archive banks. -/
theorem selectedFirstCut {tOdd tStd : State} (F : EntryFrame tStd)
    (agree : AgreeOutsideR tOdd tStd)
    (num : regValue fieldR tOdd.basis = P1Life.oddWord (F.Y / 2)) (m : List Bool) :
    ∃ odd std,
      Paired false F.x (run prefixWOdd m tOdd) odd (StockRowVector.rows F.x p) ∧
      ForwardStockCut tStd 4 odd std := by
  obtain ⟨old, fitted⟩ := starts_odd F agree num m
  obtain ⟨std, cut4⟩ := firstReferenceCut F agree num old
  let tape := joinTapes prefixROdd old []
  obtain ⟨n, _, stockAgree, _, _⟩ := stockOddDivHeadCutNC_agree_oldDivHead F agree num tape
  have native := WindowEndBytes.div_native F n
  have after : ∀ b, nativeAt false b (StockRowVector.rows F.x p b)
      (run stockOddDivHeadCutNC tape tOdd) := by
    intro b i
    exact (stockAgree.2 _ (archives_not_fieldR b i)).trans
      (WindowReturningBytes.nativeUnpull native.bytes b i)
  unfold tape at after
  rw [stockOddShapeCutNC, joined] at after
  have keeps : WindowReturningBytes.Keeps
      (WindowReturningTail.program preOddCut betweenOddNC post StairSchedule.paritySetup) :=
    WindowReturningBytes.both
      (WindowReturningBytes.both (WindowReturningBytes.both
        (WindowReturningBytes.both (WindowReturningBytes.untouched preOddCutFree)
          WindowReturningBytes.parity) (WindowReturningBytes.untouched betweenOddNCFree))
        WindowReturningBytes.parity) (WindowReturningBytes.untouched postFree)
  have paired := pairFinished fitted native.ids (WindowReturningBytes.nativeBack keeps after)
  exact ⟨run prefixROdd old tOdd, std, paired, cut4⟩

end ECDSAAdd.Entrant.StairPacket.ExteriorDivReady


namespace ECDSAAdd.Entrant.Point1541
open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1 Baselines
open StairPacket StairConcreteAssembly StairPhysicalLayout StairField2V3Seg StairSemanticFinal
open ExteriorDivReady ExteriorPorts WindowFieldJourney OddStockLockstep Forward1541Tape
open FlagEntry EntryFuse EntryFuseOdd CompressedPointDialog ControlPointEncodingDevelop

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
attribute [local irreducible] run wires measurementCount

def afterBegin : Program := ExteriorDivPieces.beforeGroupOdd ++
  renameProgram fieldEquiv (WindowFieldCosts.group84 true)

theorem firstStockShape : divisionFirstStock = renameProgram StairOuterPlacement.kernelPlace afterBegin := by
  have groupShape := tail_eq (WindowFieldCosts.group84 true)
  rw [StairField2V3Entry.liftF, ExteriorPorts.placedShape] at groupShape
  simp only [divisionFirstStock, firstPacket, low, kernel, tail, groupShape, afterBegin,
    ExteriorDivPieces.beforeGroupOdd, JointOdd1588.hostedFirstPacketOdd, StairConcreteAssembly.hostPlan,
    StairField13V3.fieldRename_append, Six505.rename_append, List.append_assoc]

theorem placedFirstShape (C : Point) (cx cy : Fp) :
    beforeDivision C cx cy ++ divisionFirstStock =
      point (CanonicalRelocatedStage.logicalPrelude C) ++
      renameProgram CanonicalPlacedEntry.topMap (CanonicalPlacedEntry.routedPrefix cx cy ++
        renameProgram CanonicalPlacedEntry.coreMap afterBegin) := by
  simp only [beforeDivision, firstStockShape, CanonicalRelocatedStage.logicalPrelude,
    CanonicalPlacedEntry.routedPrefix, CanonicalPlacedEntry.integerBody,
    Stair44PlacedHead.routed, OddOuterBridge.routedOdd, generic, phase,
    Six505.rename_append, List.append_assoc, renameProgram_comp]
  rfl

theorem fullFirstSupport : wires prefixWOdd ⊆ callerDomain := by
  have h := WindowReleaseProof.divisionNC_sites
  rw [WindowMiddleContract.div_head_splitNC, newShapeOddCutNC, wires_append, wires_append] at h
  exact fun q hq => h (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hq))))

open MappedCompressed.LaneA

theorem numerator_at_placement (f : Wire → Wire) (domain : Finset Wire) (reg dest : List Wire)
    (inside : reg.toFinset ⊆ domain) (mapped : reg.map f = dest) (s : State) :
    regValue reg (laneLogicalInput domain f s).basis = regValue dest s.basis := by
  rw [← mapped]
  exact ECDSAAdd.Entrant.selRegMap f reg _ s.basis (fun q hq => if_pos (inside (List.mem_toFinset.mpr hq)))

theorem caller_numerator (s : State) :
    regValue OddStockLockstep.fieldR (CanonicalPlacedEntry.pullCaller s).basis = regValue layout.point.y s.basis := by
  unfold CanonicalPlacedEntry.pullCaller
  exact numerator_at_placement CanonicalPlacedEntry.coreMap callerDomain (wireBlock base 2056 256) layout.point.y
    numerator_caller (placement2 layout layout_widths layout_nodup).numeratorMap s

theorem preparedOddNumerator (cx cy X Y : Fp) (G : Bool) (clear : State)
    (v : PointDialogValues layout X Y G clear.basis clear.basis) :
    regValue fieldR (CanonicalPlacedEntry.pullCaller
      (run (CanonicalPlacedEntry.unfused cx cy) [] clear)).basis =
        P1Life.oddWord ((Y + (if G then -cy else 0)) / 2) := by
  let a := run (fastConstAdd layout layout.point.x (-cx)) [] clear
  let odd := run (entryYAllOdd layout (-cy)) [] a
  have ax := fastStep_addX layout layout_widths layout_nodup X Y G clear.basis (-cx) clear [] v
  have h := entryYAllOdd_correct layout layout_widths layout_nodup Y (-cy) a [] ax.2.y ax.2.clean
  have value : regValue layout.point.y odd.basis = P1Life.oddWord ((Y + (if G then -cy else 0)) / 2) := by
    rw [← ax.2.generic]
    exact h.2.1
  rw [CanonicalPlacedEntry.unfused, run_append, List.take_nil, List.drop_nil, caller_numerator]
  exact value

theorem lane_reads_at (D : Finset Wire) (f : Wire → Wire) (s : State) (q : Wire) (hq : q ∈ D) :
    (MappedCompressed.LaneA.laneLogicalInput D f s).basis q = s.basis (f q) := if_pos hq

theorem lane_phase_at (D : Finset Wire) (f : Wire → Wire) (s : State) :
    (MappedCompressed.LaneA.laneLogicalInput D f s).phase = s.phase := rfl

theorem caller_reads (s : State) (q : Wire) (hq : q ∈ callerDomain) :
    (CanonicalPlacedEntry.pullCaller s).basis q = s.basis (CanonicalPlacedEntry.coreMap q) :=
  lane_reads_at callerDomain CanonicalPlacedEntry.coreMap s q hq

theorem caller_phase (s : State) : (CanonicalPlacedEntry.pullCaller s).phase = s.phase :=
  lane_phase_at callerDomain CanonicalPlacedEntry.coreMap s

/-- Replay the actual selected first group, with full physical reads so the caller can read archives. -/
theorem placedFirstGroup
    (cx cy X Y : Fp) (G : Bool) (clear physical : State) (m : List Bool)
    (v : PointDialogValues layout X Y G clear.basis clear.basis)
    (carried : pullState CanonicalPlacedEntry.topMap physical = CanonicalPlacedEntry.callerPre X cx clear) :
    let P := CanonicalPlacedEntry.routedPrefix cx cy ++ renameProgram CanonicalPlacedEntry.coreMap afterBegin
    let out := run (renameProgram CanonicalPlacedEntry.topMap P) m physical
    let tOdd := CanonicalPlacedEntry.pullCaller (run (CanonicalPlacedEntry.unfused cx cy) [] clear)
    ∃ tape, (run prefixWOdd tape tOdd).phase = out.phase ∧
      ∀ q ∈ callerDomain, (run prefixWOdd tape tOdd).basis q =
        out.basis (StairOuterPlacement.kernelPlace q) := by
  intro P out tOdd
  let R := CanonicalPlacedEntry.routedPrefix cx cy
  let inner := run (CanonicalPlacedEntry.unfused cx cy) [] clear
  let headTape := CanonicalPlacedEntry.prefixTape cx cy (m.take (measurementCount R))
  let endTape := m.drop (measurementCount R)
  let tape := joinTapes beginW headTape endTape
  have hpk : pkW layout ≠ layout.core.generic :=
    FlagTop.pk_flag _ (by simp [ControlledPointLayout.inPlaceFlags])
  have first := CanonicalPlacedEntry.replayPrefix cx cy X Y G clear
    (m.take (measurementCount R)) v hpk
  have firstTapeCount : joinTapes (renameProgram CanonicalPlacedEntry.coreMap beginW) headTape endTape = tape := by
    simp only [tape, joinTapes, (renameProgram_counts _ _).2]
  have tailShape : prefixWOdd = beginW ++ afterBegin := List.append_assoc _ _ _
  have replay : run P m (CanonicalPlacedEntry.callerPre X cx clear) =
      run (renameProgram CanonicalPlacedEntry.coreMap prefixWOdd) tape inner := by
    change run (R ++ renameProgram CanonicalPlacedEntry.coreMap afterBegin) m _ = _
    rw [run_append R, first, tailShape, Six505.rename_append, ← firstTapeCount, joined]
    rfl
  have topInj : Function.Injective CanonicalPlacedEntry.topMap :=
    (Wrapper5.U layout).injective.comp
      ((Equiv.swap layout.doubleSelect layout.control).injective.comp FlagTop.rho_injective)
  have placed := (run_rename CanonicalPlacedEntry.topMap topInj P m physical).trans
    ((congrArg (run P m) carried).trans replay)
  have reads : ∀ q ∈ callerDomain, tOdd.basis q = inner.basis (CanonicalPlacedEntry.coreMap q) :=
    caller_reads inner
  have same := run_rename_pool CanonicalPlacedEntry.coreMap callerDomain
    (wireFn2_injOn_caller layout layout_widths layout_nodup) prefixWOdd fullFirstSupport
    tape tOdd inner (caller_phase inner) reads
  exact ⟨tape, same.1.symm.trans (congrArg State.phase placed).symm,
    fun q hq => (same.2 q hq).symm.trans
      (congrArg (fun st : State => st.basis (CanonicalPlacedEntry.coreMap q)) placed).symm⟩

def ForwardSeedState (s : State) : Prop :=
  ∃ (tStd : State) (F : EntryFrame tStd) (odd std actual : State) (rows : StockArchiveBanks.Bank → Nat),
        actual.phase = s.phase ∧
        (∀ q ∈ callerDomain, actual.basis q = s.basis (StairOuterPlacement.kernelPlace q)) ∧
        StockArchiveBanks.Paired false F.x actual odd rows ∧ ForwardStockCut tStd 4 odd std ∧
        s.basis transition = false

theorem pack_first_seed (s tStd : State) (F : EntryFrame tStd) (actual : State) (rows : StockArchiveBanks.Bank → Nat)
    (phase : actual.phase = s.phase)
    (reads : ∀ q ∈ callerDomain, actual.basis q = s.basis (StairOuterPlacement.kernelPlace q))
    (clear : s.basis transition = false)
    (cut : ∃ odd std, StockArchiveBanks.Paired false F.x actual odd rows ∧ ForwardStockCut tStd 4 odd std) :
    ForwardSeedState s := by
  obtain ⟨odd, std, pair, ref⟩ := cut
  exact ⟨tStd, F, odd, std, actual, rows, phase, reads, pair, ref, clear⟩

theorem scratch_caller : StairOuterPlacement.fieldPlace CanonicalFirstFieldSupport.nextScratch ∈ callerDomain := by
  rw [show StairOuterPlacement.fieldPlace CanonicalFirstFieldSupport.nextScratch =
    CanonicalFirstFieldSupport.nextScratch from by decide +kernel]
  exact StairSemanticFinal.base_mem_caller 1030 (by decide)

theorem seed_transition (actual s : State)
    (reads : ∀ q ∈ callerDomain, actual.basis q = s.basis (StairOuterPlacement.kernelPlace q))
    (clear : actual.basis (StairOuterPlacement.fieldPlace CanonicalFirstFieldSupport.nextScratch) = false) :
    s.basis transition = false := by
  rw [show transition = StairOuterPlacement.kernelPlace (StairOuterPlacement.fieldPlace CanonicalFirstFieldSupport.nextScratch)
    from CanonicalFirstFieldSupport.nextScratch_placed.symm]
  exact (reads _ scratch_caller).symm.trans clear

theorem seed_of_reference (s tOdd tStd : State) (F : EntryFrame tStd)
    (agree : AgreeOutsideR tOdd tStd) (numerator : regValue fieldR tOdd.basis = P1Life.oddWord (F.Y / 2))
    (tape : List Bool) (phase : (run prefixWOdd tape tOdd).phase = s.phase)
    (reads : ∀ q ∈ callerDomain, (run prefixWOdd tape tOdd).basis q = s.basis (StairOuterPlacement.kernelPlace q)) :
    ForwardSeedState s :=
  pack_first_seed s tStd F (run prefixWOdd tape tOdd) (StockRowVector.rows F.x ECDSAAdd.p) phase reads
    (seed_transition (run prefixWOdd tape tOdd) s reads (CanonicalFirstFieldSupport.division_nextScratch F agree numerator tape))
    (selectedFirstCut F agree numerator tape)

theorem seed_frame_data (cx cy X Y : Fp) (G : Bool) (clear : State)
    (v : PointDialogValues layout X Y G clear.basis clear.basis) (nonzero : X + (if G then -cx else 0) ≠ 0) :
    let tOdd := CanonicalPlacedEntry.pullCaller (run (CanonicalPlacedEntry.unfused cx cy) [] clear)
    let tStd := stdOfOdd tOdd (Y + (if G then -cy else 0))
    ∃ F : EntryFrame tStd, AgreeOutsideR tOdd tStd ∧ regValue fieldR tOdd.basis = P1Life.oddWord (F.Y / 2) := by
  dsimp only
  let tOdd := CanonicalPlacedEntry.pullCaller (run (CanonicalPlacedEntry.unfused cx cy) [] clear)
  let Z := Y + (if G then -cy else 0)
  let tStd := stdOfOdd tOdd Z
  obtain ⟨F, agree⟩ := CanonicalPlacedEntry.preparedFrame cx cy X Y G clear v nonzero
  have half : F.Y / 2 = Z / 2 :=
    centerWord_injective (F.numerator.symm.trans (stdOfOdd_val tOdd Z))
  have numerator : regValue fieldR tOdd.basis = P1Life.oddWord (F.Y / 2) :=
    (preparedOddNumerator cx cy X Y G clear v).trans (congrArg P1Life.oddWord half.symm)
  exact ⟨F, agree, numerator⟩

theorem seed_from_reads (s out tOdd tStd : State)
    (frame : ∃ F : EntryFrame tStd, AgreeOutsideR tOdd tStd ∧ regValue fieldR tOdd.basis = P1Life.oddWord (F.Y / 2))
    (eq : out = s)
    (first : ∃ tape, (run prefixWOdd tape tOdd).phase = out.phase ∧
      ∀ q ∈ callerDomain, (run prefixWOdd tape tOdd).basis q = out.basis (StairOuterPlacement.kernelPlace q)) :
    ForwardSeedState s := by
  subst s
  obtain ⟨F, agree, numerator⟩ := frame
  obtain ⟨tape, phase, reads⟩ := first
  exact seed_of_reference out tOdd tStd F agree numerator tape phase reads

theorem seed_of_prepared (cx cy X Y : Fp) (G : Bool) (clear physical s : State) (restTape : List Bool)
    (v : PointDialogValues layout X Y G clear.basis clear.basis)
    (nonzero : X + (if G then -cx else 0) ≠ 0)
    (carried : pullState CanonicalPlacedEntry.topMap physical = CanonicalPlacedEntry.callerPre X cx clear)
    (outEq : run (renameProgram CanonicalPlacedEntry.topMap (CanonicalPlacedEntry.routedPrefix cx cy ++
      renameProgram CanonicalPlacedEntry.coreMap afterBegin)) restTape physical = s) : ForwardSeedState s := by
  let tOdd := CanonicalPlacedEntry.pullCaller (run (CanonicalPlacedEntry.unfused cx cy) [] clear)
  let Z := Y + (if G then -cy else 0)
  let tStd := stdOfOdd tOdd Z
  exact seed_from_reads s _ tOdd tStd (seed_frame_data cx cy X Y G clear v nonzero) outEq
    (placedFirstGroup cx cy X Y G clear physical restTape v carried)

theorem transition_from_seed (s : State) (seed : ForwardSeedState s) :
    ∃ tStd, EntryPre tStd ∧ ForwardCut tStd 4 s ∧ s.basis transition = false := by
  obtain ⟨tStd, F, odd, std, actual, rows, fullPhase, fullRead, paired, cut4, clearTransition⟩ := seed
  have matchOdd : PlacedMatch s odd :=
    ⟨paired.equality.1.symm.trans fullPhase,
      fun q hq off => (paired.equality.2 q off).symm.trans (fullRead q hq)⟩
  have banks : ArchiveParityMatch s odd := archive_match_paired paired (fun bank i =>
    (fullRead _ (Forward1541Tape.archive_in_caller _ (StockArchiveBanks.mem bank i))).symm)
  exact ⟨tStd, ⟨F⟩, ⟨odd, std, matchOdd, banks, cut4⟩, clearTransition⟩

theorem division_from_seed (s : State) (seed : ForwardSeedState s) : DivisionSeed s := by
  obtain ⟨tStd, F, odd, std, actual, rows, phase, reads, paired, cut4, _⟩ := seed
  exact ⟨tStd, F, odd, std, actual, rows, phase, reads, paired, cut4⟩

open Classical in
/-- Admission at the real physical output of the first packet and group84. -/
theorem forwardAdmissionSeed {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    ∀ b R s, Reached (beforeDivision (.some hc) cx cy ++ divisionFirstStock) b R s →
      ForwardSeedState s := by
  intro b R s frame
  obtain ⟨initial, m, encoded, reached⟩ := frame
  let C : Point := .some hc
  let G := dialogOrdinary b R C
  let X : Fp := formatX C b G R
  let Y : Fp := AboveFieldTagDevelop.formatY C b G R
  let head := point (CanonicalRelocatedStage.logicalPrelude C)
  let preTape := m.take (measurementCount head)
  let restTape := m.drop (measurementCount head)
  let physical := run head preTape initial
  let staged := run (CanonicalRelocatedStage.placedPrelude C) preTape initial
  let clear := CanonicalPlacedEntry.clearedCaller staged
  let park := CanonicalRelocatedStage.park
  have h := CanonicalRelocatedStage.afterPrelude hc b R initial preTape encoded
  have parkIn : pullState park initial = initial :=
    FieldFrameOB5.pull_swap_zero _ _ initial (encoded.2.2 _ (by decide)) (encoded.2.2 _ (by decide))
  have unpark : pullState park staged = physical := by
    change pullState park (run (CanonicalRelocatedStage.placedPrelude C) preTape initial) = _
    rw [CanonicalRelocatedStage.placedPrelude_shape, run_rename _ park.injective, parkIn]
    rfl
  have carried : pullState CanonicalPlacedEntry.topMap physical = CanonicalPlacedEntry.callerPre X cx clear :=
    (congrArg (pullState CanonicalPlacedEntry.topMap) unpark.symm).trans
      (CanonicalPlacedEntry.carried_of_flag X cx staged h.2.1)
  have outEq := (congrArg (fun p => run p m initial) (placedFirstShape C cx cy)).symm.trans reached
  rw [run_append] at outEq
  exact seed_of_prepared cx cy X Y G clear physical s restTape h.1 h.2.2 carried outEq

theorem forwardAdmissionWithTransition {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    ∀ b R s, Reached (beforeDivision (.some hc) cx cy ++ divisionFirstStock) b R s →
      ∃ tStd, EntryPre tStd ∧ ForwardCut tStd 4 s ∧ s.basis transition = false := by
  intro b R s frame
  exact transition_from_seed s (forwardAdmissionSeed hc b R s frame)

theorem forwardAdmission {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    ∀ b R s, Reached (beforeDivision (.some hc) cx cy ++ divisionFirstStock) b R s →
      ∃ tStd, EntryPre tStd ∧ ForwardCut tStd 4 s := by
  intro b R s frame
  obtain ⟨tStd, pre, cut4, _⟩ := forwardAdmissionWithTransition hc b R s frame
  exact ⟨tStd, pre, cut4⟩

end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1
open StairPacket StairConcreteAssembly

theorem reached_division_seed {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    ∀ b R s, Reached (beforeDivision (.some hc) cx cy ++ divisionFirstStock) b R s → DivisionSeed s := by
  intro b R s reach
  exact division_from_seed s (forwardAdmissionSeed hc b R s reach)

theorem division_end_step {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    FieldStep (divisionTerminalPrior hc) divisionEndStock divisionEnd signCleared (placeState outer) :=
  division_end_step_from_stock_rows hc (reached_division_seed hc)

end ECDSAAdd.Entrant.Point1541



namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1
open StairPacket StairConcreteAssembly

section
attribute [local irreducible] run measurementCount wires

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
attribute [local irreducible] renameProgram

theorem entry_prefix_eq (C : Point) (cx cy : Fp) :
    Canonical1541FirstStage.stockBefore C cx cy = beforeDivision C cx cy := by
  simp only [Canonical1541FirstStage.stockBefore, beforeDivision, CanonicalRelocatedStage.logicalPrelude,
    CanonicalPlacedEntry.routedPrefix, CanonicalPlacedEntry.integerBody, CanonicalPlacedEntry.coreMap,
    CanonicalPlacedEntry.topMap, Stair44PlacedHead.routed, OddOuterBridge.routedOdd, point,
    generic, phase, StairSiteAvoidance.UG, StairOuterPlacement.phasePlace, StairOuterPlacement.kernelPlace,
    Six505.rename_append, renameProgram_comp, Function.comp_def, List.append_assoc]
  rfl

theorem entry_bracket_eq :
    CanonicalFirstPack.placedBracket = canonicalBracket := by
  rw [CanonicalFirstPack.placedBracket_shape]
  change low (xorSign CanonicalFirstPack.controls) = low (xorSign _)
  exact congrArg (fun qs => low (xorSign qs)) CanonicalFirstPack.controls_shape

theorem entry_stage_eq (C : Point) (cx cy : Fp) :
    Canonical1541FirstStage.firstStage C cx cy =
      held outer (beforeDivision C cx cy) ++ (canonicalBracket ++ move outer sign) := by
  rw [Canonical1541FirstStage.firstStage, Canonical1541FirstStage.before_held,
    entry_prefix_eq, entry_bracket_eq, List.append_assoc]
  rfl

/-- The real 680-control clear and the first transfer, on the same prior in the point certificate. -/
theorem canonical_step {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    ∀ b R s, Reached (beforeDivision (.some hc) cx cy) b R s → ∀ fresh,
      run (canonicalBracket ++ move outer sign) fresh (placeState outer s) =
        placeState sign (ParityEven.put s sign false) := by
  intro b R s input fresh
  obtain ⟨initial, old, encoded, rfl⟩ := input
  let prior := beforeDivision (.some hc) cx cy
  let heldPrefix := held outer prior
  have folded : placeState outer initial = initial := encodes_keeps _ (by decide) encoded
  have same : run heldPrefix old initial = placeState outer (run prior old initial) :=
    (congrArg (run heldPrefix old) folded.symm).trans (held_run prior outer initial old)
  have proof := Canonical1541FirstStage.firstStage_stock hc b R initial
    (WindowFieldJourney.joinTapes heldPrefix old fresh) encoded
  rw [entry_stage_eq, WindowFieldJourney.joined, same] at proof
  have retape :
      run prior (WindowFieldJourney.joinTapes heldPrefix old fresh) initial = run prior old initial := by
    have count : measurementCount heldPrefix = measurementCount prior := (renameProgram_counts _ _).2
    unfold WindowFieldJourney.joinTapes
    rw [count]
    let len := measurementCount prior
    let padded := (old ++ List.replicate len false).take len
    have plen : padded.length = len := by simp [padded]
    calc
      run prior (padded ++ fresh) initial =
          run prior ((padded ++ fresh).take len) initial :=
        (run_take prior _ initial).symm
      _ = run prior padded initial := by rw [← plen, List.take_left]
      _ = run prior old initial := TrimSquare.run_padTake prior old len initial rfl
  rw [entry_prefix_eq, retape] at proof
  exact proof

end
end ECDSAAdd.Entrant.Point1541


namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1 StairPacket

section

attribute [local irreducible] run measurementCount wires

/-- A stock gate interval that omits the sign wire commutes with clearing that bit. -/
theorem clear_sign_run (P : Program) (s : State) (m : List Bool)
    (off : sign ∉ wires P) :
    run P m (ParityEven.put s sign false) = ParityEven.put (run P m s) sign false := by
  have localRun := run_measured_locality P (wires P) (fun _ h => h)
    (ParityEven.put s sign false) s m rfl (fun w hw => by
      have away : w ≠ sign := fun eq => off (eq ▸ hw)
      simp only [ParityEven.put, writeBit, Function.update_of_ne away])
  apply State.extensionality
  · exact localRun.1
  · funext w
    by_cases atSign : w = sign
    · subst w
      rw [run_preserves_outside P m (ParityEven.put s sign false) sign off]
      simp only [ParityEven.put, writeBit, Function.update_self]
    · by_cases used : w ∈ wires P
      · simpa only [ParityEven.put, writeBit, Function.update_of_ne atSign] using localRun.2 w used
      · rw [run_preserves_outside P m (ParityEven.put s sign false) w used]
        change writeBit s.basis sign false w =
          writeBit (run P m s).basis sign false w
        simp only [writeBit, Function.update_of_ne atSign, run_preserves_outside P m s w used]

theorem division_first_step {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (off : sign ∉ wires divisionFirstStock) :
    FieldStep (beforeDivision (.some hc) cx cy) divisionFirstStock divisionFirst
      (placeState outer) signCleared := by
  intro b R s reach fresh
  let prior := canonicalBracket ++ move outer sign
  let old := fresh.drop (measurementCount prior)
  have opened := canonical_step hc b R s reach (fresh.take (measurementCount prior))
  refine ⟨old, ?_⟩
  change run (prior ++ held sign divisionFirstStock) fresh (placeState outer s) = _
  rw [run_append, opened]
  change run (held sign divisionFirstStock) old (placeState sign (ParityEven.put s sign false)) =
    placeState sign (ParityEven.put (run divisionFirstStock old s) sign false)
  rw [held_run, clear_sign_run _ _ _ off]

/-- Multiplication reaches the same canonical representation before the
last 680-CNOT bracket. It restores the physical stock sign after the move. -/
def CanonicalRestored (s : State) : Prop :=
  s.basis outer = false ∧
  ∀ tape, run canonicalBracket tape (placeState outer (ParityEven.put s sign false)) =
    placeState outer s

theorem multiplication_last_step (prior : Program)
    (off : sign ∉ wires multiplicationEndStock)
    (hadmission1541 : ∀ b R s, Reached (prior ++ multiplicationEndStock) b R s → CanonicalRestored s) :
    FieldStep prior multiplicationEndStock multiplicationEnd signCleared (placeState outer) := by
  intro b R s reach fresh
  let stockTape := fresh.take (measurementCount multiplicationEndStock)
  let r := run multiplicationEndStock stockTape s
  have next : Reached (prior ++ multiplicationEndStock) b R r := by
    obtain ⟨initial, tape, encoded, same⟩ := reach
    exact ⟨initial, WindowFieldJourney.joinTapes prior tape stockTape, encoded,
      (WindowFieldJourney.joined _ _ _ _ _).trans (congrArg (run multiplicationEndStock stockTape) same)⟩
  obtain ⟨clearOuter, canonical⟩ := hadmission1541 b R r next
  let cleared := ParityEven.put r sign false
  have zeroSign : cleared.basis sign = false := by simp [cleared, ParityEven.put, writeBit]
  have zeroOuter : cleared.basis outer = false := by
    simpa only [cleared, ParityEven.put, writeBit, Function.update_of_ne (by decide : outer ≠ sign)]
      using clearOuter
  have shift (tape : List Bool) : run (move sign outer) tape (placeState sign cleared) =
      placeState outer cleared :=
    move_run flag sign outer (by decide) (by decide) (by decide) cleared zeroSign zeroOuter tape
  have group (tape : List Bool) :
      run (held sign multiplicationEndStock) tape (signCleared s) =
        signCleared (run multiplicationEndStock tape s) := by
    unfold signCleared
    rw [held_run, clear_sign_run _ _ _ off]
  refine ⟨stockTape, ?_⟩
  have heldCount : measurementCount (held sign multiplicationEndStock) = measurementCount multiplicationEndStock :=
    (renameProgram_counts _ _).2
  simp only [multiplicationEnd, List.append_assoc, run_append, group, heldCount, stockTape]
  have tail : measurementCount (move sign outer) = 0 := by decide +kernel
  rw [tail, List.drop_zero]
  rw [show signCleared r = placeState sign cleared from rfl, shift]
  exact canonical _

end

end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.Point1541
open ECDSAAdd Secp256k1

/-- The real forward field rows entered from the stock point prefix. -/
theorem divisionRows_replay {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    FieldStep (beforeDivision (.some hc) cx cy ++ divisionFirstStock)
      divisionRowsStock divisionRows signCleared signCleared :=
  forward_field_step _ forwardSignHandoffs (forwardAdmission hc)

end ECDSAAdd.Entrant.Point1541

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

namespace ECDSAAdd.Entrant.PackCutExitBits
open ECDSAAdd Arithmetic RecordedQuantum MeasuredCodec5
open PackCutRow

theorem exit_row_restore_bits (A M Dh B : Program) (F : Fin 10 → Wire) (hF : Function.Injective F)
    (hdp : Dh = renameProgram (label F) Rolling1588.dp)
    (hM : ∀ q ∈ (Finset.range 10).image (label F), q ∉ wires M)
    (s : State) (m : List Bool)
    (hbits : ∀ tA, ∃ x, x < 1024 ∧ legalNat x = true ∧
      ∀ i : Fin 10, (run A tA s).basis (F i) = (bitRun PackCutExit.E138x x).testBit i) :
    ∃ m', run (A ++ renameProgram (label F) Rolling1588.ep ++ M ++ Dh ++ B) m s =
      run (A ++ M ++ B) m' s := by
  subst hdp
  have hE : wires (renameProgram (label F) Rolling1588.ep) ⊆ (Finset.range 10).image (label F) := by
    rw [renameProgram_support]; exact Finset.image_subset_image PackCutTrip.supp.2.1
  have hD : wires (renameProgram (label F) Rolling1588.dp) ⊆ (Finset.range 10).image (label F) := by
    rw [renameProgram_support]; exact Finset.image_subset_image PackCutTrip.supp.2.2
  refine PackCutRow.row_restore A _ M _ B _ hE hD hM s m ?_
  intro tA me md
  obtain ⟨x, hx, lx, hb⟩ := hbits tA
  exact placed_trip_bits F hF _ x hx lx hb me md

end ECDSAAdd.Entrant.PackCutExitBits

namespace ECDSAAdd.Entrant.PackCutOddExit
open ECDSAAdd Arithmetic MappedCompressed
open StairConcreteAssembly StairPhysicalLayout StairField2V3RecScratch OddStockLockstep

attribute [local irreducible] run measurementCount wires renameProgram

open MeasuredCodec5 PackCutExit
theorem oddExit_row_restore (def_ first c B x : Nat)
    (hdef : def_ ≤ 44) (h1 : 1 ≤ first) (hb : first + c + 1 ≤ 102)
    (hB_mem : B = 0 ∨ B ∈ budgets)
    (havoid_payload : B ≠ 0 → ∀ q ∈ futurePayload B,
      q ∉ wires (renameProgram (OB5.sig 511) (Rolling1588.groups false first (c + 1))))
    (a b record : State)
    (hrel : OddRel P1Life.oddWord P1Life.oddWord a b)
    (hframe : StairField2V3LastRecX.FrameAt x (first + (c + 1)) record)
    (hagree : if B = 0 then b = record else StairField2V3Replay.AgreeOutside (StairField2V3Delta.Δv B) b record)
    (hcleanIn : ∀ q ∈ (StairSchedule.exclusiveRoles.drop def_ ++ OddFullPass.P1LifeLoan.hostPlan1542.group false def_ first (c + 1)).map
      StairField13V3.lowMap, b.basis q = false)
    (hhosts_notRY : ∀ q ∈ OddFullPass.P1LifeLoan.hostPlan1542.group false def_ first (c + 1), q ∉ ryWires)
    (Fs : Fin 10 → Wire) (hFinj : Function.Injective Fs)
    (hsig : ∀ i, OB5.sig 511 (History5.historyMap base (5 * first) i) = Fs i)
    (hRH : ∀ i, Fs i ∉ StairSchedule.exclusiveRoles.drop def_ ++ OddFullPass.P1LifeLoan.hostPlan1542.group false def_ first (c + 1))
    (hOff : ∀ i, Off (Fs i)) (hfp : ∀ i, B ≠ 0 → Fs i ∉ futurePayload B) (hnRY : ∀ i, Fs i ∉ ryWires)
    (hF : ∀ i : Fin 10, History5.historyMap base (5 * first) i ∈
      NewHistory5.groupReadSites base (base 2400) (base 2409) (base 2410) (5 * first))
    (hfixF : ∀ i : Fin 10, Placement5.pi first (History5.historyId (5 * first) i) = History5.historyId (5 * first) i)
    (SEG M Bx : Program) (hseg : SEG = M ++ renameProgram (label Fs) Rolling1588.dp ++ Bx)
    (hM : ∀ q ∈ (Finset.range 10).image (label Fs), q ∉ wires M)
    (hep : StairLoan.rebindMany (StairSchedule.exclusiveRoles.drop def_) (OddFullPass.P1LifeLoan.hostPlan1542.group false def_ first (c + 1))
        (renameProgram (OB5.sig 511) (renameProgram (shifted (Placement5.pi first))
          (Rolling1588.onPacket first Rolling1588.ep))) = renameProgram (label Fs) Rolling1588.ep)
    (m : List Bool) :
    ∃ m', run
          (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false def_ first (c + 1) ++ SEG)
          m (StairField2V3Seg.pullIn a) =
        run (AhOdd def_ first c ++ M ++ Bx) m' (StairField2V3Seg.pullIn a) := by
  rw [oddHostedGroup_false_tail, hep, hseg]
  simpa only [AhOdd, List.append_assoc] using
    (PackCutExitBits.exit_row_restore_bits (AhOdd def_ first c) M _ Bx Fs hFinj rfl hM
      (StairField2V3Seg.pullIn a) m
      (fun tA => oddRow_bits def_ first c B x hdef h1 hb hB_mem havoid_payload a b record tA hrel hframe hagree
        hcleanIn hhosts_notRY Fs hsig hRH hOff hfp hnRY hF hfixF))

end ECDSAAdd.Entrant.PackCutOddExit

namespace ECDSAAdd.Entrant.PackCutOddExit
open ECDSAAdd Arithmetic MappedCompressed
open StairConcreteAssembly StairPhysicalLayout StairField2V3RecScratch OddStockLockstep StairPacket

attribute [local irreducible] run measurementCount wires renameProgram

open MeasuredCodec5 PackCutExit

theorem oddCutRow_restore (def_ first c B x : Nat)
    (hdef : def_ ≤ 44) (h1 : 1 ≤ first) (hb : first + c + 1 ≤ 102)
    (hB_mem : B = 0 ∨ B ∈ budgets)
    (havoid_payload : B ≠ 0 → ∀ q ∈ futurePayload B,
      q ∉ wires (renameProgram (OB5.sig 511) (Rolling1588.groups false first (c + 1))))
    (a b record : State)
    (hrel : OddRel P1Life.oddWord P1Life.oddWord a b)
    (hframe : StairField2V3LastRecX.FrameAt x (first + (c + 1)) record)
    (hagree : if B = 0 then b = record else StairField2V3Replay.AgreeOutside (StairField2V3Delta.Δv B) b record)
    (hcleanIn : ∀ q ∈ (StairSchedule.exclusiveRoles.drop def_ ++ OddFullPass.P1LifeLoan.hostPlan1542.group false def_ first (c + 1)).map
      StairField13V3.lowMap, b.basis q = false)
    (hhosts_notRY : ∀ q ∈ OddFullPass.P1LifeLoan.hostPlan1542.group false def_ first (c + 1), q ∉ ryWires)
    (Fs : Fin 10 → Wire) (hFinj : Function.Injective Fs)
    (hsig : ∀ i, OB5.sig 511 (History5.historyMap base (5 * first) i) = Fs i)
    (hRH : ∀ i, Fs i ∉ StairSchedule.exclusiveRoles.drop def_ ++ OddFullPass.P1LifeLoan.hostPlan1542.group false def_ first (c + 1))
    (hOff : ∀ i, Off (Fs i)) (hfp : ∀ i, B ≠ 0 → Fs i ∉ futurePayload B) (hnRY : ∀ i, Fs i ∉ ryWires)
    (hF : ∀ i : Fin 10, History5.historyMap base (5 * first) i ∈
      NewHistory5.groupReadSites base (base 2400) (base 2409) (base 2410) (5 * first))
    (hfixF : ∀ i : Fin 10, Placement5.pi first (History5.historyId (5 * first) i) = History5.historyId (5 * first) i)
    (SEG M Bx : Program) (hseg : SEG = M ++ renameProgram (label Fs) Rolling1588.dp ++ Bx)
    (hM : ∀ q ∈ (Finset.range 10).image (label Fs), q ∉ wires M)
    (hep : StairLoan.rebindMany (StairSchedule.exclusiveRoles.drop def_) (OddFullPass.P1LifeLoan.hostPlan1542.group false def_ first (c + 1))
        (renameProgram (OB5.sig 511) (renameProgram (shifted (Placement5.pi first))
          (Rolling1588.onPacket first Rolling1588.ep))) = renameProgram (label Fs) Rolling1588.ep)
    (m : List Bool) :
    ∃ m', run
      (renameProgram ExteriorPorts.fieldEquiv
        (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false def_ first (c + 1)) ++
        StairField2V3Entry.liftF SEG) m a =
      run (StairField2V3Entry.liftF (AhOdd def_ first c ++ M ++ Bx)) m' a := by
  obtain ⟨m', h⟩ := oddExit_row_restore def_ first c B x hdef h1 hb hB_mem havoid_payload a b record hrel hframe
    hagree hcleanIn hhosts_notRY Fs hFinj hsig hRH hOff hfp hnRY hF hfixF SEG M Bx hseg hM hep m
  refine ⟨m', ?_⟩
  rw [show renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false def_ first (c + 1)) =
      StairField2V3Entry.liftF (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false def_ first (c + 1)) from
      (ExteriorPorts.placedShape _).symm,
    ← StairField13V3Clean.liftF_append, StairField2V3Seg.liftF_run, StairField2V3Seg.liftF_run, h]

end ECDSAAdd.Entrant.PackCutOddExit

namespace ECDSAAdd.Entrant.PackCutOddExit

open ECDSAAdd Arithmetic MappedCompressed StairPacket StairConcreteAssembly StairPhysicalLayout
open StairField2V3Entry StairField2V3Delta StairField2V3Couple StairField2V3LastRecX
open StairField2V3Replay StairField13V3 OddStockLockstep

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
attribute [local irreducible] run renameProgram

theorem reverse_lift_shape (P : Program) :
    liftF P = renameProgram ExteriorPorts.fieldEquiv P := ExteriorPorts.placedShape P

theorem reverse98_tape (x : Nat) (a std rec : State)
    (hrel : OddRel P1Life.oddWord P1Life.oddWord a std)
    (hframe : FrameAt x 100 rec)
    (hagree : AgreeOutside (Δv 12) std rec)
    (hclean : ∀ q ∈ (StairSchedule.exclusiveRoles.drop 42 ++
      OddFullPass.P1LifeLoan.hostPlan1542.group false 42 98 (1 + 1)).map lowMap,
        std.basis q = false)
    (m' : List Bool) :
    ∃ old, run (liftF
        (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 42 98 (1 + 1) ++
        StairSchedule.reverseSegment checkpointPrimitives 22 12 490 500)) m' a =
      run (liftF (cutRowOddPk 22 12 490 500 42 98 1)) old a := by
  rw [StairField13V3Clean.liftF_append,
    reverse_lift_shape (OddFullPass.P1LifeLoan.hostedGroup
      OddFullPass.P1LifeLoan.hostPlan1542 false 42 98 (1 + 1))]
  have hrh11 : ∀ i, History5.historyMap (PackCutExitRows.segW 490) (5 * 98) i ∉
      StairSchedule.exclusiveRoles.drop 42 ++ OddFullPass.P1LifeLoan.hostPlan1542.group false 42 98 (1 + 1) := by
    intro i hm
    apply PackCutExitInst.rh4 i
    rcases List.mem_append.mp hm with hr | hh
    · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (by decide : 41 ≤ 42)).subset hr)
    · exact List.mem_append_right _ (hostPlan1542_group_sub false 41 98 (1 + 1) (by decide) _ hh)
  exact PackCutOddExit.oddCutRow_restore 42 98 1 12 x (by decide) (by decide)
    (by decide) (Or.inr (by decide))
    (fun _ => StairField2V3Groups.groups_avoid_payload false 12 (by decide) (1 + 1) 98 (by decide))
    a std rec hrel hframe hagree
    hclean
    (hostPlan1542_group_notRY false 41 98 (1 + 1) (by decide))
    (History5.historyMap (PackCutExitRows.segW 490) (5 * 98)) PackCutExitRows.inj4 PackCutExitInst.sig4
    hrh11 PackCutExitInst.off4 (fun i _ => PackCutExitInst.fp4 i) (by decide +kernel)
    PackCutExitInst.rs4 PackCutExitInst.fix4
    _ _ _ PackCutExitRows.seg4 PackCutExitRows.mid4 PackCutOddExit.hep4_1542 m'

theorem reverse96_tape (x : Nat) (a std rec : State)
    (hrel : OddRel P1Life.oddWord P1Life.oddWord a std)
    (hframe : FrameAt x 98 rec)
    (hagree : AgreeOutside (Δv 22) std rec)
    (hclean : ∀ q ∈ (StairSchedule.exclusiveRoles.drop 37 ++
      OddFullPass.P1LifeLoan.hostPlan1542.group false 37 96 (1 + 1)).map lowMap,
        std.basis q = false)
    (m' : List Bool) :
    ∃ old, run (liftF
        (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 37 96 (1 + 1) ++
        StairSchedule.reverseSegment checkpointPrimitives 32 22 480 490)) m' a =
      run (liftF (cutRowOddPk 32 22 480 490 37 96 1)) old a := by
  rw [StairField13V3Clean.liftF_append,
    reverse_lift_shape (OddFullPass.P1LifeLoan.hostedGroup
      OddFullPass.P1LifeLoan.hostPlan1542 false 37 96 (1 + 1))]
  have hrh13 : ∀ i, History5.historyMap (PackCutExitRows.segW 480) (5 * 96) i ∉
      StairSchedule.exclusiveRoles.drop 37 ++ OddFullPass.P1LifeLoan.hostPlan1542.group false 37 96 (1 + 1) := by
    intro i hm
    apply PackCutExitInst.rh3 i
    rcases List.mem_append.mp hm with hr | hh
    · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (by decide : 36 ≤ 37)).subset hr)
    · exact List.mem_append_right _ (hostPlan1542_group_sub false 36 96 (1 + 1) (by decide) _ hh)
  exact PackCutOddExit.oddCutRow_restore 37 96 1 22 x (by decide) (by decide)
    (by decide) (Or.inr (by decide))
    (fun _ => StairField2V3Groups.groups_avoid_payload false 22 (by decide) (1 + 1) 96 (by decide))
    a std rec hrel hframe hagree
    hclean
    (hostPlan1542_group_notRY false 36 96 (1 + 1) (by decide))
    (History5.historyMap (PackCutExitRows.segW 480) (5 * 96)) PackCutExitRows.inj3 PackCutExitInst.sig3
    hrh13 PackCutExitInst.off3 (fun i _ => PackCutExitInst.fp3 i) (by decide +kernel)
    PackCutExitInst.rs3 PackCutExitInst.fix3
    _ _ _ PackCutExitRows.seg3 PackCutExitRows.mid3 PackCutOddExit.hep3_1542 m'

theorem reverse93_tape (x : Nat) (a std rec : State)
    (hrel : OddRel P1Life.oddWord P1Life.oddWord a std)
    (hframe : FrameAt x 96 rec)
    (hagree : AgreeOutside (Δv 32) std rec)
    (hclean : ∀ q ∈ (StairSchedule.exclusiveRoles.drop 31 ++
      OddFullPass.P1LifeLoan.hostPlan1542.group false 31 93 (2 + 1)).map lowMap,
        std.basis q = false)
    (m' : List Bool) :
    ∃ old, run (liftF
        (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 31 93 (2 + 1) ++
        StairSchedule.reverseSegment checkpointPrimitives 47 32 465 480)) m' a =
      run (liftF (cutRowOddPk 47 32 465 480 31 93 2)) old a := by
  rw [StairField13V3Clean.liftF_append,
    reverse_lift_shape (OddFullPass.P1LifeLoan.hostedGroup
      OddFullPass.P1LifeLoan.hostPlan1542 false 31 93 (2 + 1))]
  have hrh15 : ∀ i, History5.historyMap (PackCutExitRows.segW 465) (5 * 93) i ∉
      StairSchedule.exclusiveRoles.drop 31 ++ OddFullPass.P1LifeLoan.hostPlan1542.group false 31 93 (2 + 1) := by
    intro i hm
    apply PackCutExitInst.rh2 i
    rcases List.mem_append.mp hm with hr | hh
    · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (by decide : 30 ≤ 31)).subset hr)
    · exact List.mem_append_right _ (hostPlan1542_group_sub false 30 93 (2 + 1) (by decide) _ hh)
  exact PackCutOddExit.oddCutRow_restore 31 93 2 32 x (by decide) (by decide)
    (by decide) (Or.inr (by decide))
    (fun _ => StairField2V3Groups.groups_avoid_payload false 32 (by decide) (2 + 1) 93 (by decide))
    a std rec hrel hframe hagree
    hclean
    (hostPlan1542_group_notRY false 30 93 (2 + 1) (by decide))
    (History5.historyMap (PackCutExitRows.segW 465) (5 * 93)) PackCutExitRows.inj2 PackCutExitInst.sig2
    hrh15 PackCutExitInst.off2 (fun i _ => PackCutExitInst.fp2 i) (by decide +kernel)
    PackCutExitInst.rs2 PackCutExitInst.fix2
    _ _ _ PackCutExitRows.seg2 PackCutExitRows.mid2 PackCutOddExit.hep2_1542 m'

theorem reverse90_tape (x : Nat) (a std rec : State)
    (hrel : OddRel P1Life.oddWord P1Life.oddWord a std)
    (hframe : FrameAt x 93 rec)
    (hagree : AgreeOutside (Δv 47) std rec)
    (hclean : ∀ q ∈ (StairSchedule.exclusiveRoles.drop 23 ++
      OddFullPass.P1LifeLoan.hostPlan1542.group false 23 90 (2 + 1)).map lowMap,
        std.basis q = false)
    (m' : List Bool) :
    ∃ old, run (liftF
        (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 23 90 (2 + 1) ++
        StairSchedule.reverseSegment checkpointPrimitives 62 47 450 465)) m' a =
      run (liftF (cutRowOddPk 62 47 450 465 23 90 2)) old a := by
  rw [StairField13V3Clean.liftF_append,
    reverse_lift_shape (OddFullPass.P1LifeLoan.hostedGroup
      OddFullPass.P1LifeLoan.hostPlan1542 false 23 90 (2 + 1))]
  have hrh17 : ∀ i, History5.historyMap (PackCutExitRows.segW 450) (5 * 90) i ∉
      StairSchedule.exclusiveRoles.drop 23 ++ OddFullPass.P1LifeLoan.hostPlan1542.group false 23 90 (2 + 1) := by
    intro i hm
    apply PackCutExitInst.rh1 i
    rcases List.mem_append.mp hm with hr | hh
    · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (by decide : 22 ≤ 23)).subset hr)
    · exact List.mem_append_right _ (hostPlan1542_group_sub false 22 90 (2 + 1) (by decide) _ hh)
  exact PackCutOddExit.oddCutRow_restore 23 90 2 47 x (by decide) (by decide)
    (by decide) (Or.inr (by decide))
    (fun _ => StairField2V3Groups.groups_avoid_payload false 47 (by decide) (2 + 1) 90 (by decide))
    a std rec hrel hframe hagree
    hclean
    (hostPlan1542_group_notRY false 22 90 (2 + 1) (by decide))
    (History5.historyMap (PackCutExitRows.segW 450) (5 * 90)) PackCutExitRows.inj1 PackCutExitInst.sig1
    hrh17 PackCutExitInst.off1 (fun i _ => PackCutExitInst.fp1 i) (by decide +kernel)
    PackCutExitInst.rs1 PackCutExitInst.fix1
    _ _ _ PackCutExitRows.seg1 PackCutExitRows.mid1 PackCutOddExit.hep1_1542 m'

theorem reverse85_tape (x : Nat) (a std rec : State)
    (hrel : OddRel P1Life.oddWord P1Life.oddWord a std)
    (hframe : FrameAt x 90 rec)
    (hagree : AgreeOutside (Δv 62) std rec)
    (hclean : ∀ q ∈ (StairSchedule.exclusiveRoles.drop 14 ++
      OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 (4 + 1)).map lowMap,
        std.basis q = false)
    (m' : List Bool) :
    ∃ old, run (liftF
        (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 85 (4 + 1) ++
        StairSchedule.reverseSegment checkpointPrimitives 87 62 425 450)) m' a =
      run (liftF (cutRowOddPk 87 62 425 450 14 85 4)) old a := by
  rw [StairField13V3Clean.liftF_append,
    reverse_lift_shape (OddFullPass.P1LifeLoan.hostedGroup
      OddFullPass.P1LifeLoan.hostPlan1542 false 14 85 (4 + 1))]
  have hrh19 : ∀ i, History5.historyMap (PackCutExitRows.segW 425) (5 * 85) i ∉
      StairSchedule.exclusiveRoles.drop 14 ++ OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 (4 + 1) := by
    intro i hm
    apply PackCutExitInst.rh0 i
    rcases List.mem_append.mp hm with hr | hh
    · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (by decide : 13 ≤ 14)).subset hr)
    · exact List.mem_append_right _ (hostPlan1542_group_sub false 13 85 (4 + 1) (by decide) _ hh)
  exact PackCutOddExit.oddCutRow_restore 14 85 4 62 x (by decide) (by decide)
    (by decide) (Or.inr (by decide))
    (fun _ => StairField2V3Groups.groups_avoid_payload false 62 (by decide) (4 + 1) 85 (by decide))
    a std rec hrel hframe hagree
    hclean
    (hostPlan1542_group_notRY false 13 85 (4 + 1) (by decide))
    (History5.historyMap (PackCutExitRows.segW 425) (5 * 85)) PackCutExitRows.inj0 PackCutExitInst.sig0
    hrh19 PackCutExitInst.off0 (fun i _ => PackCutExitInst.fp0 i) (by decide +kernel)
    PackCutExitInst.rs0 PackCutExitInst.fix0
    _ _ _ PackCutExitRows.seg0 PackCutExitRows.mid0 PackCutOddExit.hep0_1542 m'

end ECDSAAdd.Entrant.PackCutOddExit

open ECDSAAdd.Entrant.OddStockLockstep (exitGroupsBefore_xps)
open ECDSAAdd.Entrant.OddStockLockstep (exitGroupsRolesAfter_xps)

namespace ECDSAAdd.Entrant.OddStockLockstep

open ECDSAAdd Arithmetic RecordedQuantum Challenge MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3Couple StairField2V3Entry StairField2V3RecScratch StairField2V3ExitRec
open StairField2V3LastRecX StairField2V3EntryPlanR StairField2V3ExitPlanR
open StairField13V3 StairField13V3Clean StairOuterPlacement StairPhysicalLayout
open StairLoanExitReachX StairLoanField7Transport StairPacket
open StairField13V3Clean

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
attribute [local irreducible] run measurementCount wires renameProgram cut

theorem reverse_lift_segment (k : Nat) (s : State) (j : Nat) (hj : j < 25)
    (P : Program) (hP : ((xps k)[j]'(xL k j hj)).L = P)
    (hnot : ∀ q ∈ wires P, q ∉ ryWires) (a b : State) (m : List Bool)
    (before : ReverseMulCut k s j a b) :
    ReverseMulCut k s (j + 1) (run P m a) (run P m b) := by
  obtain ⟨⟨u, rfl⟩, hrel⟩ := before
  refine ⟨⟨WindowFieldJourney.joinTapes (cut (xps k) j) u m, ?_⟩, oddRel_disjoint P hnot hrel m⟩
  rw [cut_succ (xps k) j (xL k j hj), hP, WindowFieldJourney.joined]

theorem reverse_odd_clean (k j def_ start len : Nat) {s : State} (F : ExitFrame k s)
    (hmem : (j, def_, start, len) ∈ [(7, 43, 100, 2), (11, 41, 98, 2), (13, 36, 96, 2),
      (15, 30, 93, 3), (17, 22, 90, 3), (19, 13, 85, 5), (21, 0, 1, 84)])
    (hdef : def_ ∈ ([13, 22, 30, 36, 41, 43] : List Nat)) (u : List Bool) :
    ∀ q ∈ (StairSchedule.exclusiveRoles.drop (def_ + 1) ++
      OddFullPass.P1LifeLoan.hostPlan1542.group false (def_ + 1) start len).map lowMap,
        (run (cut (xps k) j) u s).basis q = false := by
  intro q hq
  apply exitGroupsBefore_xps k j def_ start len hmem s ⟨F⟩ u q
  rw [List.mem_map] at hq ⊢
  obtain ⟨site, hit, rfl⟩ := hq
  refine ⟨site, ?_, rfl⟩
  rcases List.mem_append.mp hit with hr | hh
  · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (Nat.le_succ def_)).subset hr)
  · exact List.mem_append_right _ (hostPlan1542_group_sub false def_ start len hdef site hh)

theorem pinReverseFrame (k : Nat) {s : State} (F : ExitFrame k s)
    {j B c : Nat} {Z Y : Program}
    (shape : cut (xps k) j = StairField2V3Replay.exitReferenceOpening ++ Z)
    (coupled : ∃ Q, CRel (XPreX k F.x) (RowRelL k F.x B Y) Z Q)
    (inv : ∀ t, ReachBy (ExitMiddleX k F.x) Y t → InvE F.x c t)
    (u : List Bool) : ∃ rec, FrameAt F.x c rec ∧ RelX F.x B (run (cut (xps k) j) u s) rec := by
  rw [shape, run_append]
  obtain ⟨Q, hcr⟩ := coupled
  obtain ⟨_, rel, reach⟩ := hcr _ _ ⟨⟨s, F, rfl, _, rfl⟩, rfl⟩ _
  exact ⟨_, WindowFieldView.exitFrame c F.x _ (inv _ reach), rel⟩

theorem pinReverseAfterGroup (k : Nat) {s : State} (F : ExitFrame k s)
    {j B c : Nat} {Z Y P : Program} (hj : j < 25)
    (shape : cut (xps k) j = StairField2V3Replay.exitReferenceOpening ++ Z)
    (part : ((xps k)[j]'(xL k j hj)).L = P)
    (coupled : ∃ Q, CRel (XPreX k F.x) (RowRelL k F.x B Y) Z Q)
    (away : ∀ q ∈ Δv B, q ∉ wires P)
    (inv : ∀ t, ReachBy (ExitMiddleX k F.x) (Y ++ P) t → InvE F.x c t)
    (u : List Bool) : ∃ rec, FrameAt F.x c rec ∧ RelX F.x B (run (cut (xps k) (j+1)) u s) rec := by
  apply pinReverseFrame k F (Z := Z ++ P) (Y := Y ++ P) (B := B) (c := c) _ _ inv u
  · rw [cut_succ (xps k) j (xL k j hj), part, shape, List.append_assoc]
  · obtain ⟨_, h⟩ := coupled
    exact ⟨_, crel_append h (sharedL k F.x B P Y away)⟩

theorem reverse_pin11 (k : Nat) {s : State} (F : ExitFrame k s) (u : List Bool) :
    ∃ rec, FrameAt F.x 100 rec ∧ RelX F.x 12 (run (cut (xps k) 11) u s) rec :=
  pinReverseFrame k F (xcut11 k) (rch11 k F.x (StairOpenWiring.exitPlans k F.x) StairOpenWiring.half760)
    (fun t ht => StairField2V3ExitRec.reach_head k F.x t
      (reachX_head StairOpenWiring.half760 k F.x t ht)) u

theorem reverse_pin12 (k : Nat) {s : State} (F : ExitFrame k s) (u : List Bool) :
    ∃ rec, FrameAt F.x 98 rec ∧ RelX F.x 12 (run (cut (xps k) 12) u s) rec :=
  pinReverseAfterGroup k F (by decide) (xcut11 k) (x11_L k) (rch11 k F.x (StairOpenWiring.exitPlans k F.x) StairOpenWiring.half760)
    (away_of_sub _ _ _ exitGroupSub_best.1 (grpF_away 12 (by decide) 98 2 (by decide)))
    (fun t ht => StairField2V3ExitRec.reach_YA k F.x t
      (reachX_A StairOpenWiring.half760 k F.x t ht)) u

theorem reverse_pin13 (k : Nat) {s : State} (F : ExitFrame k s) (u : List Bool) :
    ∃ rec, FrameAt F.x 98 rec ∧ RelX F.x 22 (run (cut (xps k) 13) u s) rec :=
  pinReverseFrame k F (xcut13 k) (rch13 k F.x (StairOpenWiring.exitPlans k F.x) StairOpenWiring.half760)
    (fun t ht => StairField2V3ExitRec.reach_YA k F.x t
      (reachX_A StairOpenWiring.half760 k F.x t ht)) u

theorem reverse_pin14 (k : Nat) {s : State} (F : ExitFrame k s) (u : List Bool) :
    ∃ rec, FrameAt F.x 96 rec ∧ RelX F.x 22 (run (cut (xps k) 14) u s) rec :=
  pinReverseAfterGroup k F (by decide) (xcut13 k) (x13_L k) (rch13 k F.x (StairOpenWiring.exitPlans k F.x) StairOpenWiring.half760)
    (away_of_sub _ _ _ exitGroupSub_best.2.1 (grpF_away 22 (by decide) 96 2 (by decide)))
    (fun t ht => StairField2V3ExitRec.reach_YB k F.x t
      (reachX_B StairOpenWiring.half760 k F.x t ht)) u

theorem reverse_pin15 (k : Nat) {s : State} (F : ExitFrame k s) (u : List Bool) :
    ∃ rec, FrameAt F.x 96 rec ∧ RelX F.x 32 (run (cut (xps k) 15) u s) rec :=
  pinReverseFrame k F (xcut15 k) (rch15 k F.x (StairOpenWiring.exitPlans k F.x) StairOpenWiring.half760)
    (fun t ht => StairField2V3ExitRec.reach_YB k F.x t
      (reachX_B StairOpenWiring.half760 k F.x t ht)) u

theorem reverse_pin16 (k : Nat) {s : State} (F : ExitFrame k s) (u : List Bool) :
    ∃ rec, FrameAt F.x 93 rec ∧ RelX F.x 32 (run (cut (xps k) 16) u s) rec :=
  pinReverseAfterGroup k F (by decide) (xcut15 k) (x15_L k) (rch15 k F.x (StairOpenWiring.exitPlans k F.x) StairOpenWiring.half760)
    (away_of_sub _ _ _ exitGroupSub_best.2.2.1 (grpF_away 32 (by decide) 93 3 (by decide)))
    (fun t ht => StairField2V3ExitRec.reach_YC k F.x t
      (reachX_C StairOpenWiring.half760 k F.x t ht)) u

theorem reverse_pin17 (k : Nat) {s : State} (F : ExitFrame k s) (u : List Bool) :
    ∃ rec, FrameAt F.x 93 rec ∧ RelX F.x 47 (run (cut (xps k) 17) u s) rec :=
  pinReverseFrame k F (xcut17 k) (rch17 k F.x (StairOpenWiring.exitPlans k F.x) StairOpenWiring.half760)
    (fun t ht => StairField2V3ExitRec.reach_YC k F.x t
      (reachX_C StairOpenWiring.half760 k F.x t ht)) u

theorem reverse_pin18 (k : Nat) {s : State} (F : ExitFrame k s) (u : List Bool) :
    ∃ rec, FrameAt F.x 90 rec ∧ RelX F.x 47 (run (cut (xps k) 18) u s) rec :=
  pinReverseAfterGroup k F (by decide) (xcut17 k) (x17_L k) (rch17 k F.x (StairOpenWiring.exitPlans k F.x) StairOpenWiring.half760)
    (away_of_sub _ _ _ exitGroupSub_best.2.2.2.1 (grpF_away 47 (by decide) 90 3 (by decide)))
    (fun t ht => StairField2V3ExitRec.reach_YD k F.x t
      (reachX_D StairOpenWiring.half760 k F.x t ht)) u

theorem reverse_pin19 (k : Nat) {s : State} (F : ExitFrame k s) (u : List Bool) :
    ∃ rec, FrameAt F.x 90 rec ∧ RelX F.x 62 (run (cut (xps k) 19) u s) rec :=
  pinReverseFrame k F (xcut19 k) (rch19 k F.x (StairOpenWiring.exitPlans k F.x) StairOpenWiring.half760)
    (fun t ht => StairField2V3ExitRec.reach_YD k F.x t
      (reachX_D StairOpenWiring.half760 k F.x t ht)) u

theorem reverse_pin20 (k : Nat) {s : State} (F : ExitFrame k s) (u : List Bool) :
    ∃ rec, FrameAt F.x 85 rec ∧ RelX F.x 62 (run (cut (xps k) 20) u s) rec :=
  pinReverseAfterGroup k F (by decide) (xcut19 k) (x19_L k) (rch19 k F.x (StairOpenWiring.exitPlans k F.x) StairOpenWiring.half760)
    (away_of_sub _ _ _ exitGroupSub_best.2.2.2.2.1 (grpF_away 62 (by decide) 85 5 (by decide)))
    (fun t ht => StairField2V3ExitRec.reach_YE k F.x t
      (reachX_E StairOpenWiring.half760 k F.x t ht)) u

theorem reverse_pin21 (k : Nat) {s : State} (F : ExitFrame k s) (u : List Bool) :
    ∃ rec, FrameAt F.x 85 rec ∧ RelX F.x 87 (run (cut (xps k) 21) u s) rec :=
  pinReverseFrame k F (xcut21 k) (rch21 k F.x (StairOpenWiring.exitPlans k F.x) StairOpenWiring.half760)
    (fun t ht => StairField2V3ExitRec.reach_YE k F.x t
      (reachX_E StairOpenWiring.half760 k F.x t ht)) u

end ECDSAAdd.Entrant.OddStockLockstep

namespace ECDSAAdd.Entrant.Point1541

section ReverseFieldRows

open ECDSAAdd Arithmetic MappedCompressed StairPacket StairConcreteAssembly StairPhysicalLayout
open Forward1541Tape StairField2V3Seg StairField2V3Entry StairSemanticFinal StairOuterPlacement StairField2V3ExitPlanR
open StairField2V3LastRecX StairField2V3Couple StairField13V3 StairField13V3Clean OddStockLockstep

def reverseGroupLogical (row : Row) : Program :=
  OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false
    row.deficit row.packet row.count

def reverseSegmentLogical (row : Row) : Program :=
  StairSchedule.reverseSegment checkpointPrimitives row.previous row.next
    (startFor row.previous) (startFor row.next)

def reverseStockLogical (row : Row) : Program :=
  PackCutOddExit.cutRowOddPk row.previous row.next (startFor row.previous) (startFor row.next)
    row.deficit row.packet (row.count - 1)

def reverseStockRow (row : Row) : Program := tail (reverseStockLogical row)

theorem reverseNominalToStock (row : Row) (s a : State) (m : List Bool)
    (placed : PlacedMatch s a)
    (groupDomain : wires (reverseGroupLogical row) ⊆ callerDomain)
    (segDomain : wires (reverseSegmentLogical row) ⊆ callerDomain)
    (cutDomain : wires (reverseStockLogical row) ⊆ callerDomain)
    (groupClear : ExteriorPorts.Clear (reverseGroupLogical row))
    (segClear : ExteriorPorts.Clear (reverseSegmentLogical row))
    (cutClear : ExteriorPorts.Clear (reverseStockLogical row))
    (signAway : sign ∉ wires (nominalMultiplyGroup row))
    (groupReady : ∀ tape, let g := run (nominalMultiplyGroup row) tape s
      BracketInput row.next g ∧ g.basis transition = false)
    (exitReady : ∀ head rest, let e := run (nominalMultiplySegment row) rest (run (nominalMultiplyGroup row) head s)
      BracketInput row.previous e ∧ e.basis transition = false)
    (reads : ∀ b ∈ [row.next, row.previous], ∀ q ∈ bracketRead b,
      q ≠ flag ∧ q ≠ transition ∧ q ≠ sign)
    (project : ∀ tape, ∃ old,
      run (liftF (reverseGroupLogical row ++ reverseSegmentLogical row)) tape a =
        run (liftF (reverseStockLogical row)) old a) :
    ∃ nominal old,
      run (multiplyRow row) m (signCleared s) = signCleared (run (reverseStockRow row) old s) ∧
      run (nominalMultiplyGroup row ++ nominalMultiplySegment row) nominal s =
        run (reverseStockRow row) old s := by
  obtain ⟨nominal, routed⟩ := multiplyRow_nominal row s m signAway groupReady exitReady reads
  have domain : wires (reverseGroupLogical row ++ reverseSegmentLogical row) ⊆ callerDomain := by
    rw [wires_append]
    exact Finset.union_subset groupDomain segDomain
  obtain ⟨old, eq⟩ := project nominal
  have same : run (tail (reverseGroupLogical row ++ reverseSegmentLogical row)) nominal s =
      run (reverseStockRow row) old s := by
    change run (renameProgram outerPlace _) nominal s = run (renameProgram outerPlace _) old s
    rw [tail_eq, tail_eq]
    exact place_tape_eq _ _ (liftF_domain _ domain (ExteriorPorts.both groupClear segClear))
      (liftF_domain _ cutDomain cutClear) nominal old s a placed eq
  rw [tail_append] at same
  exact ⟨nominal, old, routed.trans (congrArg signCleared same), same⟩

def ReverseRowsInput (k x j : Nat) (initial phys : State) : Prop :=
  ∃ a std, PlacedMatch phys a ∧ ArchiveParityMatch phys a ∧ ReverseMulCut k initial j a std ∧
    prefixCodeAt x phys

theorem bracket_of_reverse_cut {k x j b c : Nat} {initial phys : State} (hb : b ∈ budgets)
    (input : ReverseRowsInput k x j initial phys)
    (pin : ∀ u, ∃ rec, FrameAt x c rec ∧ RelX x b (run (cut (xps k) j) u initial) rec) :
    BracketInput b phys ∧ phys.basis transition = false := by
  obtain ⟨a, std, placed, banks, atCut, code⟩ := input
  obtain ⟨u, same⟩ := atCut.1
  obtain ⟨rec, frame, rel⟩ := pin u
  have odd := atCut.2
  rw [same] at odd
  exact bracketInput_placed b c x hb a _ rec phys odd rel.2 frame rel.1 placed banks code

/-- A single actual reverse row. Its nominal gate lists keep the custom archive bytes while
    the independent stock tape uses the cut row. The output carries the next actual cut. -/
theorem reverse_step_from_cut (row : Row) (k x j c₁ c₂ : Nat) (initial s : State)
    (entry : ReverseRowsInput k x j initial s) (m : List Bool)
    (hnext : row.next ∈ budgets) (hprev : row.previous ∈ budgets)
    (groupDomain : wires (reverseGroupLogical row) ⊆ callerDomain)
    (segDomain : wires (reverseSegmentLogical row) ⊆ callerDomain)
    (cutDomain : wires (reverseStockLogical row) ⊆ callerDomain)
    (groupClear : ExteriorPorts.Clear (reverseGroupLogical row))
    (segClear : ExteriorPorts.Clear (reverseSegmentLogical row))
    (cutClear : ExteriorPorts.Clear (reverseStockLogical row))
    (groupP0 : ∀ q ∈ packedPrefixSites, q ∉ wires (nominalMultiplyGroup row))
    (segP0 : ∀ q ∈ packedPrefixSites, q ∉ wires (nominalMultiplySegment row))
    (signAway : sign ∉ wires (nominalMultiplyGroup row))
    (reads : ∀ b ∈ [row.next, row.previous], ∀ q ∈ bracketRead b,
      q ≠ flag ∧ q ≠ transition ∧ q ≠ sign)
    (groupTrack : ∀ a std tape, ReverseMulCut k initial j a std →
      ∃ out, ReverseMulCut k initial (j + 1) (run (liftF (reverseGroupLogical row)) tape a) out)
    (segTrack : ∀ a std tape, ReverseMulCut k initial (j + 1) a std →
      ∃ out, ReverseMulCut k initial (j + 2) (run (liftF (reverseSegmentLogical row)) tape a) out)
    (groupFrame : ∀ u, ∃ rec, FrameAt x c₁ rec ∧ RelX x row.next (run (cut (xps k) (j + 1)) u initial) rec)
    (exitFrame : ∀ u, ∃ rec, FrameAt x c₂ rec ∧ RelX x row.previous (run (cut (xps k) (j + 2)) u initial) rec)
    (project : ∀ a std tape, ReverseMulCut k initial j a std → ∃ old,
      run (liftF (reverseGroupLogical row ++ reverseSegmentLogical row)) tape a =
        run (liftF (reverseStockLogical row)) old a) :
    ∃ old, run (multiplyRow row) m (signCleared s) = signCleared (run (reverseStockRow row) old s) ∧
      ReverseRowsInput k x (j + 2) initial (run (reverseStockRow row) old s) := by
  obtain ⟨a, std, placed, banks, atCut, code⟩ := entry
  have trackGroup (tape : List Bool) :
      ReverseRowsInput k x (j + 1) initial (run (nominalMultiplyGroup row) tape s) := by
    obtain ⟨out, ready⟩ := groupTrack a std tape atCut
    exact ⟨_, out, tail_match_run _ groupDomain groupClear tape s a placed,
      archive_match_tail _ groupDomain groupClear tape s a banks, ready,
      prefixCode_run _ s tape x groupP0 code⟩
  have trackExit (head rest : List Bool) :
      ReverseRowsInput k x (j + 2) initial
        (run (nominalMultiplySegment row) rest (run (nominalMultiplyGroup row) head s)) := by
    obtain ⟨a', std', place', bank', cut', code'⟩ := trackGroup head
    obtain ⟨out, ready⟩ := segTrack a' std' rest cut'
    exact ⟨_, out, tail_match_run _ segDomain segClear rest _ a' place',
      archive_match_tail _ segDomain segClear rest _ a' bank', ready,
      prefixCode_run _ _ rest x segP0 code'⟩
  have groupReady (tape : List Bool) :
      let g := run (nominalMultiplyGroup row) tape s
      BracketInput row.next g ∧ g.basis transition = false := by
    exact bracket_of_reverse_cut hnext (trackGroup tape) groupFrame
  have exitReady (head rest : List Bool) :
      let e := run (nominalMultiplySegment row) rest (run (nominalMultiplyGroup row) head s)
      BracketInput row.previous e ∧ e.basis transition = false := by
    exact bracket_of_reverse_cut hprev (trackExit head rest) exitFrame
  obtain ⟨tape, old, sound, same⟩ := reverseNominalToStock row s a m placed groupDomain segDomain
    cutDomain groupClear segClear cutClear signAway groupReady exitReady reads (fun tape => project a std tape atCut)
  refine ⟨old, sound, ?_⟩
  rw [← same, run_append]
  exact trackExit _ _

end ReverseFieldRows

section ReverseFieldComposition

open ECDSAAdd Arithmetic MappedCompressed StairPacket StairConcreteAssembly StairPhysicalLayout
open Forward1541Tape StairOuterPlacement StairSemanticFinal StairLoanField7Transport
open OddStockLockstep StairField2V3LastRecX StairField2V3Replay StairField2V3Couple
open StairField2V3Delta StairField2V3Entry StairField13V3 StairField13V3Clean

theorem prefixSites_eq : packedPrefixSites = Forward1541Support.dataSites := by
  exact List.map_congr_left (fun q _ => StairPlaceFast.outerPlace_eqB q)

def ReverseAdvance (k x start stop : Nat) (initial : State)
    (stock candidate : Program) : Prop :=
  ∀ s, ReverseRowsInput k x start initial s → ∀ m, ∃ old,
    run candidate m (signCleared s) = signCleared (run stock old s) ∧
    ReverseRowsInput k x stop initial (run stock old s)

theorem reverseAdvance_append {k x i j n : Nat} {initial : State} {P Q p q : Program}
    (left : ReverseAdvance k x i j initial P p) (right : ReverseAdvance k x j n initial Q q) :
    ReverseAdvance k x i n initial (P ++ Q) (p ++ q) := by
  intro s entry tape
  obtain ⟨head, rhead, new⟩ := left s entry (tape.take (measurementCount p))
  obtain ⟨last, rlast, exit⟩ := right _ new (tape.drop (measurementCount p))
  refine ⟨WindowFieldJourney.joinTapes P head last, ?_, ?_⟩
  · rw [run_append, rhead, rlast, WindowFieldJourney.joined]
  · rw [WindowFieldJourney.joined]
    exact exit

def reverseRow98 : Row := ⟨22, 12, 42, 98, 2⟩

theorem reverseAdvance98 (k : Nat) {initial : State} (F : ExitFrame k initial) :
    ReverseAdvance k F.x 11 13 initial (reverseStockRow reverseRow98) (multiplyRow reverseRow98) := by
  intro s entry m
  let row := reverseRow98
  have gDomain : wires (reverseGroupLogical row) ⊆ callerDomain :=
    OddFullPass.P1LifeLoan.hostedGroup_wires_sub_1542 false 42 98 2 (by decide) (by decide)
  have sDomain : wires (reverseSegmentLogical row) ⊆ callerDomain :=
    StairSemanticFinal.rseg_caller 22 12 (by decide) (by decide) (by decide) (by decide) rfl
  have gClear : ExteriorPorts.Clear (reverseGroupLogical row) :=
    ExteriorPorts.groups1542 false 42 98 2 (by decide) (by decide) (by decide)
      (List.all_eq_true.mp (by decide +kernel))
  have sClear : ExteriorPorts.Clear (reverseSegmentLogical row) := ExteriorPorts.reverse490
  have cutSub : wires (reverseStockLogical row) ⊆
      wires (reverseGroupLogical row) ∪ wires (reverseSegmentLogical row) := PackCutOddExit.cutRow4_wires
  have cDomain : wires (reverseStockLogical row) ⊆ callerDomain :=
    cutSub.trans (Finset.union_subset gDomain sDomain)
  have cClear : ExteriorPorts.Clear (reverseStockLogical row) := fun q archive used =>
    (Finset.mem_union.mp (cutSub used)).elim (gClear q archive) (sClear q archive)
  let supportRow : Forward1541Support.Row := ⟨22, 12, 490, 500, 42, 98, 1⟩
  have support := Forward1541Support.reverseNominalSites supportRow (by simp [supportRow, Forward1541Support.rows])
  have signOff : sign ∉ wires (nominalMultiplyGroup row) := fun used => (support.2 sign used).1 rfl
  have gp : ∀ q ∈ packedPrefixSites, q ∉ wires (nominalMultiplyGroup row) := fun q data used =>
    (support.2 q used).2 (prefixSites_eq ▸ data)
  have sp : ∀ q ∈ packedPrefixSites, q ∉ wires (nominalMultiplySegment row) := fun q data used =>
    (support.1 q used).2 (prefixSites_eq ▸ data)
  refine reverse_step_from_cut row k F.x 11 98 98 initial s entry m
    (by decide) (by decide) gDomain sDomain cDomain gClear sClear cClear gp sp signOff ?_ ?_ ?_
    (reverse_pin12 k F) (reverse_pin13 k F) ?_
  · intro b inRow
    apply forwardBracket_safe b
    rcases List.mem_cons.mp inRow with rfl | h
    · decide
    · rw [List.mem_singleton.mp h]
      decide
  · intro a std tape before
    have pin (u : List Bool) : ∃ rec, FrameAt F.x 100 rec ∧
        (if 12 = 0 then run (cut (xps k) 11) u initial = rec
          else AgreeOutside (Δv 12) (run (cut (xps k) 11) u initial) rec) := by
      obtain ⟨rec, frame, rel⟩ := reverse_pin11 k F u
      exact ⟨rec, frame, by simpa using rel.1⟩
    have step := reverse_nominal_group_lockstep k F 11 12 41 98 2 (by decide)
      (x11_L k) (Or.inr (by decide)) (fun _ => by decide) (by decide) (by decide) (by decide)
      (by decide) (by simp) (Or.inr (by simp)) pin a std tape before
    rw [show liftF (reverseGroupLogical row) = renameProgram ExteriorPorts.fieldEquiv (reverseGroupLogical row) from ExteriorPorts.placedShape _]
    exact ⟨run (grpFL StairConcrete.bestLoans 41 98 2) tape std, step⟩
  · intro a std tape before
    exact ⟨run (liftF (reverseSegmentLogical row)) tape std, reverse_lift_segment k initial 12 (by decide) _ (x12_L k)
      (disjoint_ryWires_liftF reverse490_notRY) a std tape before⟩
  · intro a std tape before
    obtain ⟨⟨u, same⟩, odd⟩ := before
    rw [same] at odd
    obtain ⟨rec, frame, rel⟩ := reverse_pin11 k F u
    exact PackCutOddExit.reverse98_tape F.x a _ rec odd frame rel.1
      (reverse_odd_clean k 11 41 98 2 F (by simp) (by decide) u) tape

def reverseRow96 : Row := ⟨32, 22, 37, 96, 2⟩

theorem reverseAdvance96 (k : Nat) {initial : State} (F : ExitFrame k initial) :
    ReverseAdvance k F.x 13 15 initial (reverseStockRow reverseRow96) (multiplyRow reverseRow96) := by
  intro s entry m
  let row := reverseRow96
  have gDomain : wires (reverseGroupLogical row) ⊆ callerDomain :=
    OddFullPass.P1LifeLoan.hostedGroup_wires_sub_1542 false 37 96 2 (by decide) (by decide)
  have sDomain : wires (reverseSegmentLogical row) ⊆ callerDomain :=
    StairSemanticFinal.rseg_caller 32 22 (by decide) (by decide) (by decide) (by decide) rfl
  have gClear : ExteriorPorts.Clear (reverseGroupLogical row) :=
    ExteriorPorts.groups1542 false 37 96 2 (by decide) (by decide) (by decide)
      (List.all_eq_true.mp (by decide +kernel))
  have sClear : ExteriorPorts.Clear (reverseSegmentLogical row) := ExteriorPorts.reverse480
  have cutSub : wires (reverseStockLogical row) ⊆
      wires (reverseGroupLogical row) ∪ wires (reverseSegmentLogical row) := PackCutOddExit.cutRow3_wires
  have cDomain : wires (reverseStockLogical row) ⊆ callerDomain :=
    cutSub.trans (Finset.union_subset gDomain sDomain)
  have cClear : ExteriorPorts.Clear (reverseStockLogical row) := fun q archive used =>
    (Finset.mem_union.mp (cutSub used)).elim (gClear q archive) (sClear q archive)
  let supportRow : Forward1541Support.Row := ⟨32, 22, 480, 490, 37, 96, 1⟩
  have support := Forward1541Support.reverseNominalSites supportRow (by simp [supportRow, Forward1541Support.rows])
  have signOff : sign ∉ wires (nominalMultiplyGroup row) := fun used => (support.2 sign used).1 rfl
  have gp : ∀ q ∈ packedPrefixSites, q ∉ wires (nominalMultiplyGroup row) := fun q data used =>
    (support.2 q used).2 (prefixSites_eq ▸ data)
  have sp : ∀ q ∈ packedPrefixSites, q ∉ wires (nominalMultiplySegment row) := fun q data used =>
    (support.1 q used).2 (prefixSites_eq ▸ data)
  refine reverse_step_from_cut row k F.x 13 96 96 initial s entry m
    (by decide) (by decide) gDomain sDomain cDomain gClear sClear cClear gp sp signOff ?_ ?_ ?_
    (reverse_pin14 k F) (reverse_pin15 k F) ?_
  · intro b inRow
    apply forwardBracket_safe b
    rcases List.mem_cons.mp inRow with rfl | h
    · decide
    · rw [List.mem_singleton.mp h]
      decide
  · intro a std tape before
    have pin (u : List Bool) : ∃ rec, FrameAt F.x 98 rec ∧
        (if 22 = 0 then run (cut (xps k) 13) u initial = rec
          else AgreeOutside (Δv 22) (run (cut (xps k) 13) u initial) rec) := by
      obtain ⟨rec, frame, rel⟩ := reverse_pin13 k F u
      exact ⟨rec, frame, by simpa using rel.1⟩
    have step := reverse_nominal_group_lockstep k F 13 22 36 96 2 (by decide)
      (x13_L k) (Or.inr (by decide)) (fun _ => by decide) (by decide) (by decide) (by decide)
      (by decide) (by simp) (Or.inr (by simp)) pin a std tape before
    rw [show liftF (reverseGroupLogical row) = renameProgram ExteriorPorts.fieldEquiv (reverseGroupLogical row) from ExteriorPorts.placedShape _]
    exact ⟨run (grpFL StairConcrete.bestLoans 36 96 2) tape std, step⟩
  · intro a std tape before
    exact ⟨run (liftF (reverseSegmentLogical row)) tape std, reverse_lift_segment k initial 14 (by decide) _ (x14_L k)
      (disjoint_ryWires_liftF reverse480_notRY) a std tape before⟩
  · intro a std tape before
    obtain ⟨⟨u, same⟩, odd⟩ := before
    rw [same] at odd
    obtain ⟨rec, frame, rel⟩ := reverse_pin13 k F u
    exact PackCutOddExit.reverse96_tape F.x a _ rec odd frame rel.1
      (reverse_odd_clean k 13 36 96 2 F (by simp) (by decide) u) tape

def reverseRow93 : Row := ⟨47, 32, 31, 93, 3⟩

theorem reverseAdvance93 (k : Nat) {initial : State} (F : ExitFrame k initial) :
    ReverseAdvance k F.x 15 17 initial (reverseStockRow reverseRow93) (multiplyRow reverseRow93) := by
  intro s entry m
  let row := reverseRow93
  have gDomain : wires (reverseGroupLogical row) ⊆ callerDomain :=
    OddFullPass.P1LifeLoan.hostedGroup_wires_sub_1542 false 31 93 3 (by decide) (by decide)
  have sDomain : wires (reverseSegmentLogical row) ⊆ callerDomain :=
    StairSemanticFinal.rseg_caller 47 32 (by decide) (by decide) (by decide) (by decide) rfl
  have gClear : ExteriorPorts.Clear (reverseGroupLogical row) :=
    ExteriorPorts.groups1542 false 31 93 3 (by decide) (by decide) (by decide)
      (List.all_eq_true.mp (by decide +kernel))
  have sClear : ExteriorPorts.Clear (reverseSegmentLogical row) := ExteriorPorts.reverse465
  have cutSub : wires (reverseStockLogical row) ⊆
      wires (reverseGroupLogical row) ∪ wires (reverseSegmentLogical row) := PackCutOddExit.cutRow2_wires
  have cDomain : wires (reverseStockLogical row) ⊆ callerDomain :=
    cutSub.trans (Finset.union_subset gDomain sDomain)
  have cClear : ExteriorPorts.Clear (reverseStockLogical row) := fun q archive used =>
    (Finset.mem_union.mp (cutSub used)).elim (gClear q archive) (sClear q archive)
  let supportRow : Forward1541Support.Row := ⟨47, 32, 465, 480, 31, 93, 2⟩
  have support := Forward1541Support.reverseNominalSites supportRow (by simp [supportRow, Forward1541Support.rows])
  have signOff : sign ∉ wires (nominalMultiplyGroup row) := fun used => (support.2 sign used).1 rfl
  have gp : ∀ q ∈ packedPrefixSites, q ∉ wires (nominalMultiplyGroup row) := fun q data used =>
    (support.2 q used).2 (prefixSites_eq ▸ data)
  have sp : ∀ q ∈ packedPrefixSites, q ∉ wires (nominalMultiplySegment row) := fun q data used =>
    (support.1 q used).2 (prefixSites_eq ▸ data)
  refine reverse_step_from_cut row k F.x 15 93 93 initial s entry m
    (by decide) (by decide) gDomain sDomain cDomain gClear sClear cClear gp sp signOff ?_ ?_ ?_
    (reverse_pin16 k F) (reverse_pin17 k F) ?_
  · intro b inRow
    apply forwardBracket_safe b
    rcases List.mem_cons.mp inRow with rfl | h
    · decide
    · rw [List.mem_singleton.mp h]
      decide
  · intro a std tape before
    have pin (u : List Bool) : ∃ rec, FrameAt F.x 96 rec ∧
        (if 32 = 0 then run (cut (xps k) 15) u initial = rec
          else AgreeOutside (Δv 32) (run (cut (xps k) 15) u initial) rec) := by
      obtain ⟨rec, frame, rel⟩ := reverse_pin15 k F u
      exact ⟨rec, frame, by simpa using rel.1⟩
    have step := reverse_nominal_group_lockstep k F 15 32 30 93 3 (by decide)
      (x15_L k) (Or.inr (by decide)) (fun _ => by decide) (by decide) (by decide) (by decide)
      (by decide) (by simp) (Or.inr (by simp)) pin a std tape before
    rw [show liftF (reverseGroupLogical row) = renameProgram ExteriorPorts.fieldEquiv (reverseGroupLogical row) from ExteriorPorts.placedShape _]
    exact ⟨run (grpFL StairConcrete.bestLoans 30 93 3) tape std, step⟩
  · intro a std tape before
    exact ⟨run (liftF (reverseSegmentLogical row)) tape std, reverse_lift_segment k initial 16 (by decide) _ (x16_L k)
      (disjoint_ryWires_liftF reverse465_notRY) a std tape before⟩
  · intro a std tape before
    obtain ⟨⟨u, same⟩, odd⟩ := before
    rw [same] at odd
    obtain ⟨rec, frame, rel⟩ := reverse_pin15 k F u
    exact PackCutOddExit.reverse93_tape F.x a _ rec odd frame rel.1
      (reverse_odd_clean k 15 30 93 3 F (by simp) (by decide) u) tape

def reverseRow90 : Row := ⟨62, 47, 23, 90, 3⟩

theorem reverseAdvance90 (k : Nat) {initial : State} (F : ExitFrame k initial) :
    ReverseAdvance k F.x 17 19 initial (reverseStockRow reverseRow90) (multiplyRow reverseRow90) := by
  intro s entry m
  let row := reverseRow90
  have gDomain : wires (reverseGroupLogical row) ⊆ callerDomain :=
    OddFullPass.P1LifeLoan.hostedGroup_wires_sub_1542 false 23 90 3 (by decide) (by decide)
  have sDomain : wires (reverseSegmentLogical row) ⊆ callerDomain :=
    StairSemanticFinal.rseg_caller 62 47 (by decide) (by decide) (by decide) (by decide) rfl
  have gClear : ExteriorPorts.Clear (reverseGroupLogical row) :=
    ExteriorPorts.groups1542 false 23 90 3 (by decide) (by decide) (by decide)
      (List.all_eq_true.mp (by decide +kernel))
  have sClear : ExteriorPorts.Clear (reverseSegmentLogical row) := ExteriorPorts.reverse450
  have cutSub : wires (reverseStockLogical row) ⊆
      wires (reverseGroupLogical row) ∪ wires (reverseSegmentLogical row) := PackCutOddExit.cutRow1_wires
  have cDomain : wires (reverseStockLogical row) ⊆ callerDomain :=
    cutSub.trans (Finset.union_subset gDomain sDomain)
  have cClear : ExteriorPorts.Clear (reverseStockLogical row) := fun q archive used =>
    (Finset.mem_union.mp (cutSub used)).elim (gClear q archive) (sClear q archive)
  let supportRow : Forward1541Support.Row := ⟨62, 47, 450, 465, 23, 90, 2⟩
  have support := Forward1541Support.reverseNominalSites supportRow (by simp [supportRow, Forward1541Support.rows])
  have signOff : sign ∉ wires (nominalMultiplyGroup row) := fun used => (support.2 sign used).1 rfl
  have gp : ∀ q ∈ packedPrefixSites, q ∉ wires (nominalMultiplyGroup row) := fun q data used =>
    (support.2 q used).2 (prefixSites_eq ▸ data)
  have sp : ∀ q ∈ packedPrefixSites, q ∉ wires (nominalMultiplySegment row) := fun q data used =>
    (support.1 q used).2 (prefixSites_eq ▸ data)
  refine reverse_step_from_cut row k F.x 17 90 90 initial s entry m
    (by decide) (by decide) gDomain sDomain cDomain gClear sClear cClear gp sp signOff ?_ ?_ ?_
    (reverse_pin18 k F) (reverse_pin19 k F) ?_
  · intro b inRow
    apply forwardBracket_safe b
    rcases List.mem_cons.mp inRow with rfl | h
    · decide
    · rw [List.mem_singleton.mp h]
      decide
  · intro a std tape before
    have pin (u : List Bool) : ∃ rec, FrameAt F.x 93 rec ∧
        (if 47 = 0 then run (cut (xps k) 17) u initial = rec
          else AgreeOutside (Δv 47) (run (cut (xps k) 17) u initial) rec) := by
      obtain ⟨rec, frame, rel⟩ := reverse_pin17 k F u
      exact ⟨rec, frame, by simpa using rel.1⟩
    have step := reverse_nominal_group_lockstep k F 17 47 22 90 3 (by decide)
      (x17_L k) (Or.inr (by decide)) (fun _ => by decide) (by decide) (by decide) (by decide)
      (by decide) (by simp) (Or.inr (by simp)) pin a std tape before
    rw [show liftF (reverseGroupLogical row) = renameProgram ExteriorPorts.fieldEquiv (reverseGroupLogical row) from ExteriorPorts.placedShape _]
    exact ⟨run (grpFL StairConcrete.bestLoans 22 90 3) tape std, step⟩
  · intro a std tape before
    exact ⟨run (liftF (reverseSegmentLogical row)) tape std, reverse_lift_segment k initial 18 (by decide) _ (x18_L k)
      (disjoint_ryWires_liftF reverse450_notRY) a std tape before⟩
  · intro a std tape before
    obtain ⟨⟨u, same⟩, odd⟩ := before
    rw [same] at odd
    obtain ⟨rec, frame, rel⟩ := reverse_pin17 k F u
    exact PackCutOddExit.reverse90_tape F.x a _ rec odd frame rel.1
      (reverse_odd_clean k 17 22 90 3 F (by simp) (by decide) u) tape

def reverseRow85 : Row := ⟨87, 62, 14, 85, 5⟩

set_option linter.constructorNameAsVariable false in
theorem reverseAdvance85 (k : Nat) {initial : State} (F : ExitFrame k initial) :
    ReverseAdvance k F.x 19 21 initial (reverseStockRow reverseRow85) (multiplyRow reverseRow85) := by
  intro s entry m
  let row := reverseRow85
  have gDomain : wires (reverseGroupLogical row) ⊆ callerDomain :=
    OddFullPass.P1LifeLoan.hostedGroup_wires_sub_1542 false 14 85 5 (by decide) (by decide)
  have sDomain : wires (reverseSegmentLogical row) ⊆ callerDomain :=
    StairSemanticFinal.rseg_caller 87 62 (by decide) (by decide) (by decide) (by decide) rfl
  have gClear : ExteriorPorts.Clear (reverseGroupLogical row) :=
    ExteriorPorts.groups1542 false 14 85 5 (by decide) (by decide) (by decide)
      (List.all_eq_true.mp (by decide +kernel))
  have sClear : ExteriorPorts.Clear (reverseSegmentLogical row) := ExteriorPorts.reverse425
  have cutSub : wires (reverseStockLogical row) ⊆
      wires (reverseGroupLogical row) ∪ wires (reverseSegmentLogical row) := PackCutOddExit.cutRow0_wires
  have cDomain : wires (reverseStockLogical row) ⊆ callerDomain :=
    cutSub.trans (Finset.union_subset gDomain sDomain)
  have cClear : ExteriorPorts.Clear (reverseStockLogical row) := fun q archive used =>
    (Finset.mem_union.mp (cutSub used)).elim (gClear q archive) (sClear q archive)
  let supportRow : Forward1541Support.Row := ⟨87, 62, 425, 450, 14, 85, 4⟩
  have support := Forward1541Support.reverseNominalSites supportRow (by simp [supportRow, Forward1541Support.rows])
  have signOff : sign ∉ wires (nominalMultiplyGroup row) := fun used => (support.2 sign used).1 rfl
  have gp : ∀ q ∈ packedPrefixSites, q ∉ wires (nominalMultiplyGroup row) := fun q data used =>
    (support.2 q used).2 (prefixSites_eq ▸ data)
  have sp : ∀ q ∈ packedPrefixSites, q ∉ wires (nominalMultiplySegment row) := fun q data used =>
    (support.1 q used).2 (prefixSites_eq ▸ data)
  refine reverse_step_from_cut row k F.x 19 85 85 initial s entry m
    (by decide) (by decide) gDomain sDomain cDomain gClear sClear cClear gp sp signOff ?_ ?_ ?_
    (reverse_pin20 k F) (reverse_pin21 k F) ?_
  · intro b inRow
    apply forwardBracket_safe b
    rcases List.mem_cons.mp inRow with rfl | h
    · decide
    · rw [List.mem_singleton.mp h]
      decide
  · intro a std tape before
    have pin (u : List Bool) : ∃ rec, FrameAt F.x 90 rec ∧
        (if 62 = 0 then run (cut (xps k) 19) u initial = rec
          else AgreeOutside (Δv 62) (run (cut (xps k) 19) u initial) rec) := by
      obtain ⟨rec, frame, rel⟩ := reverse_pin19 k F u
      exact ⟨rec, frame, by simpa using rel.1⟩
    have step := reverse_nominal_group_lockstep k F 19 62 13 85 5 (by decide)
      (x19_L k) (Or.inr (by decide)) (fun _ => by decide) (by decide) (by decide) (by decide)
      (by decide) (by simp) (Or.inr (by simp)) pin a std tape before
    rw [show liftF (reverseGroupLogical row) = renameProgram ExteriorPorts.fieldEquiv (reverseGroupLogical row) from ExteriorPorts.placedShape _]
    exact ⟨run (grpFL StairConcrete.bestLoans 13 85 5) tape std, step⟩
  · intro a std tape before
    exact ⟨run (liftF (reverseSegmentLogical row)) tape std, reverse_lift_segment k initial 20 (by decide) _ (x20_L k)
      (disjoint_ryWires_liftF reverse425_notRY) a std tape before⟩
  · intro a std tape before
    obtain ⟨⟨u, same⟩, odd⟩ := before
    rw [same] at odd
    obtain ⟨rec, frame, rel⟩ := reverse_pin19 k F u
    exact PackCutOddExit.reverse85_tape F.x a _ rec odd frame rel.1
      (reverse_odd_clean k 19 13 85 5 F (by simp) (by decide) u) tape


theorem multiplication_rows_from_cut11 (k : Nat) {initial : State} (F : ExitFrame k initial) :
    ReverseAdvance k F.x 11 21 initial multiplicationRowsStock multiplicationRows := by
  have chain := reverseAdvance_append
    (reverseAdvance_append (reverseAdvance_append (reverseAdvance_append (reverseAdvance98 k F)
      (reverseAdvance96 k F)) (reverseAdvance93 k F)) (reverseAdvance90 k F)) (reverseAdvance85 k F)
  simpa only [multiplicationRowsStock, multiplicationRows, rows, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    reverseStockRow, reverseStockLogical, reverseRow98, reverseRow96, reverseRow93, reverseRow90,
    reverseRow85, tail_append, List.append_assoc] using chain

theorem multiplication_rows_step (prior : Program) (k : Nat)
    (ready : ∀ b R s, Reached prior b R s →
      ∃ initial, ∃ F : ExitFrame k initial, ReverseRowsInput k F.x 11 initial s) :
    FieldStep prior multiplicationRowsStock multiplicationRows signCleared signCleared := by
  intro b R s reach tape
  obtain ⟨initial, F, cut⟩ := ready b R s reach
  obtain ⟨old, same, _⟩ := multiplication_rows_from_cut11 k F s cut tape
  exact ⟨old, same⟩

end ReverseFieldComposition

end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Secp256k1

theorem multiplication_rows_step_at {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    FieldStep (multiplicationPrior hc ++ multiplicationFirstStock)
      multiplicationRowsStock multiplicationRows signCleared signCleared := by
  apply multiplication_rows_step _ cx.val
  intro b R s reach
  exact reached_multiplication_rows hc b R s reach

end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.Canonical1541Exit

open ECDSAAdd Arithmetic RecordedQuantum Challenge MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3Couple StairField2V3Entry StairField2V3RecScratch StairField2V3ExitRec
open StairField2V3LastRecX StairField2V3EntryPlanR StairField2V3ExitPlanR
open StairField13V3 StairField13V3Clean StairOuterPlacement StairPhysicalLayout
open StairLoanExitReachX StairLoanField7Transport StairLoanField7R StairField2V3Final
open StairPacket OddStockLockstep


set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
attribute [local irreducible] run measurementCount wires renameProgram cut

abbrev oldGroup := renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup false 1 84)
abbrev undoPrefix := StairSchedule.fieldRename FourScratchWindow.unprefix
abbrev firstOdd := StairSchedule.fieldRename
  (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf false)

def oddReference : Program :=
  ((stockOddMulPrefix21 ++ oldGroup) ++ undoPrefix) ++ firstOdd

def oddReferenceNC : Program :=
  (stockOddMulPrefix21NC ++ oldGroup) ++ stockOddMulAfterGroup

/-- At cut 24 the two word encodings agree outside the numerator. -/
theorem oddReference_match (k : Nat) {s : State} (F : ExitFrame k s) (m : List Bool) :
    ∃ n, AgreeOutsideR (run oddReference m s) (run (cut (xps k) 24) n s) := by
  let P21 := stockOddMulPrefix21
  let POg := oldGroup
  let PUn := undoPrefix
  let PFp := firstOdd
  change ∃ n, AgreeOutsideR (run (((P21 ++ POg) ++ PUn) ++ PFp) m s) _
  let m123 := m.take (measurementCount ((P21 ++ POg) ++ PUn))
  let mFp := m.drop (measurementCount ((P21 ++ POg) ++ PUn))
  let m12 := m123.take (measurementCount (P21 ++ POg))
  let mUn := m123.drop (measurementCount (P21 ++ POg))
  let m21 := m12.take (measurementCount P21)
  let mOg := m12.drop (measurementCount P21)
  rw [run_append (((P21 ++ POg) ++ PUn)) PFp, run_append (P21 ++ POg) PUn,
    run_append P21 POg]
  obtain ⟨⟨u21, hrel21⟩, _⟩ := stockOddMul_cut21 k F m21
  let a21 := run P21 m21 s
  let a22 := run POg mOg a21
  let a23 := run PUn mUn a22
  let a24 := run PFp mFp a23
  obtain ⟨⟨rec21, hframe21, hagree21⟩, hloan21⟩ := exitCut21_pin_loan k F u21
  have hgrpFL0_eq : grpFL StairConcrete.bestLoans 0 1 84 =
      liftF (renameProgram (OB5.sig 511) (StairGroups.groups false 0 1 84)) := rfl
  have hclIn21 : ∀ q ∈ (StairSchedule.exclusiveRoles ++ hostPlan.group false 0 1 84).map lowMap,
      (run (cut (xps k) 21) u21 s).basis q = false := by
    intro q hq
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
    rw [hp_group false 0 1 84 (by decide)] at hw
    rw [show lowMap w = fieldPlace w from rfl]
    exact hloan21 w hw
  have hclOut21' : ∀ q ∈ (StairSchedule.exclusiveRoles.drop 0).map lowMap,
      (run (liftF (renameProgram (OB5.sig 511) (StairGroups.groups false 0 1 84))) mOg (run (cut (xps k) 21) u21 s)).basis q = false :=
    cleanCut_after (OddStockLockstep.exitGroupsRolesAfter_xps k 21 0 1 84 (by simp))
      (by rw [cut_succ (xps k) 21 (xL k 21 (by decide)), x21_L, hgrpFL0_eq]) s ⟨F⟩ u21 mOg
  have hclOut21 : ∀ q ∈ StairSchedule.exclusiveRoles.map lowMap,
      (run (liftF (renameProgram (OB5.sig 511) (StairGroups.groups false 0 1 84))) mOg (run (cut (xps k) 21) u21 s)).basis q = false :=
    fun q hq => hclOut21' q (by simpa only [List.drop_zero] using hq)
  have hrel22 := odd_ogroup84_step false F.x a21 (run (cut (xps k) 21) u21 s) rec21 mOg hrel21 hframe21 hagree21 hclIn21 hclOut21
  rw [← hgrpFL0_eq] at hrel22
  let u22 := WindowFieldJourney.joinTapes (cut (xps k) 21) u21 mOg
  have hb22 : run (grpFL StairConcrete.bestLoans 0 1 84) mOg (run (cut (xps k) 21) u21 s) = run (cut (xps k) 22) u22 s := by
    rw [cut_succ (xps k) 21 (xL k 21 (by decide)), x21_L, WindowFieldJourney.joined]
  rw [hb22] at hrel22
  have hrel23 := oddRel_disjoint PUn (disjoint_ryWires_fieldRename unprefix_notRY) hrel22 mUn
  let u23 := WindowFieldJourney.joinTapes (cut (xps k) 22) u22 mUn
  have hb23 : run PUn mUn (run (cut (xps k) 22) u22 s) =
      run (cut (xps k) 23) u23 s := by
    rw [cut_succ (xps k) 22 (xL k 22 (by decide)), x22_L, WindowFieldJourney.joined]
  rw [hb23] at hrel23
  have h23_pin : ∃ (Y0 : Fp) (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
      (en : origin (base 2400) = true)
      (tr : skywalkTapeControls origin (skywalkSharedTape base) =
        SkywalkTrace.trace 512 (SkywalkRails.encode false false (F.x : Int) (p : Int)))
      (s23 : State),
      Rolling1588Frame.EncodedFieldFrame true origin (Rolling1588.exitHeadPayload origin Y0).1
        (Rolling1588.exitHeadPayload origin Y0).2 s23 ∧
      (∀ q, StairWireCheck.fpSup q = true → (pullState fieldMap (run (cut (xps k) 23) u23 s)).basis q = s23.basis q) ∧
      (∀ q ∈ ryWires, (pullState fieldMap (run (cut (xps k) 23) u23 s)).basis q = s23.basis q) := by
    obtain ⟨Q21, hcr21⟩ := rch21 k F.x (StairOpenWiring.exitPlans k F.x) StairOpenWiring.half760
    have hcr23 : CRel (XPreX k F.x) (fun a b => AgreeOutside (Δv 87) a b ∧
        ReachE k F.x ((YE ++ StairField2V3ExitPlan.grpF 1 84) ++ StairSchedule.fieldRename FourScratchWindow.unprefix) b)
        XS23 ((Q21 ++ grpFL StairConcrete.bestLoans 0 1 84) ++ StairSchedule.fieldRename FourScratchWindow.unprefix) := by
      have h21' : CRel (XPreX k F.x) (fun a b => RelX F.x 87 a b ∧ ReachE k F.x YE b) XS21 Q21 :=
        crel_mono (fun _ _ w => w) (fun _ _ w => ⟨w.1, reachX_E StairOpenWiring.half760 k F.x _ w.2⟩) hcr21
      have hgrp0 : grpFL StairConcrete.bestLoans 0 1 84 = StairField2V3ExitPlan.grpF 1 84 := by
        simp only [grpFL, StairField2V3ExitPlan.grpF, StairSchedule.placedGroups, StairConcrete.bestLoans, StairGroups.groups_zero]
      have hstep21 : CRel (fun a b => RelX F.x 87 a b ∧ ReachE k F.x YE b)
          (fun a b => RelX F.x 87 a b ∧ ReachE k F.x (YE ++ StairField2V3ExitPlan.grpF 1 84) b)
          (grpFL StairConcrete.bestLoans 0 1 84) (grpFL StairConcrete.bestLoans 0 1 84) := by
        rintro a b ⟨hrel, ⟨s0, m0, hs0, rfl⟩⟩ m21
        have hs := shared_step (Δv 87) (CvX F.x 87) (cvX_local F.x 87)
          (grpFL StairConcrete.bestLoans 0 1 84)
          (away_of_sub _ _ _ exitGroupSub_best.2.2.2.2.2 (StairField2V3Delta.grpF_away 87 (by decide) 1 84 (by decide)))
          a (run YE m0 s0) hrel m21
        obtain ⟨n21, hn21⟩ := hs
        refine ⟨n21, hn21, s0, WindowFieldJourney.joinTapes YE m0 n21, hs0, ?_⟩
        rw [hgrp0, WindowFieldJourney.joined]
      have hstep22 : CRel (fun a b => RelX F.x 87 a b ∧ ReachE k F.x (YE ++ StairField2V3ExitPlan.grpF 1 84) b)
          (fun a b => AgreeOutside (Δv 87) a b ∧
            ReachE k F.x ((YE ++ StairField2V3ExitPlan.grpF 1 84) ++ StairSchedule.fieldRename FourScratchWindow.unprefix) b)
          (StairSchedule.fieldRename FourScratchWindow.unprefix)
          (StairSchedule.fieldRename FourScratchWindow.unprefix) := by
        rintro a b ⟨hrel, ⟨s0, m0, hs0, rfl⟩⟩ m22
        have hs := shared_step (Δv 87) (CvX F.x 87) (cvX_local F.x 87)
          (StairSchedule.fieldRename FourScratchWindow.unprefix)
          (away_of_sub _ _ _ unprefix_sub StairField2V3ExitPlanR.low_away)
          a (run (YE ++ StairField2V3ExitPlan.grpF 1 84) m0 s0) hrel m22
        obtain ⟨n22, hn22⟩ := hs
        refine ⟨n22, hn22.1, s0, WindowFieldJourney.joinTapes (YE ++ StairField2V3ExitPlan.grpF 1 84) m0 n22, hs0, ?_⟩
        rw [WindowFieldJourney.joined]
      exact crel_append (crel_append h21' hstep21) hstep22
    rw [xcut23 k, run_append]
    obtain ⟨_, hagree23, t0, mBody, ⟨s0, F0, fx0, mOpen, rfl⟩, hrec23⟩ :=
      hcr23 _ _ ⟨⟨s, F, rfl, _, rfl⟩, rfl⟩ _
    obtain ⟨origin, ctx, en, tr, s23, hfr23, hag23⟩ := OddStockLockstep.mul_cut23_frame k F0 mOpen mBody
    obtain ⟨r23, hr23⟩ : ∃ st, run ((YE ++ StairField2V3ExitPlan.grpF 1 84) ++ StairSchedule.fieldRename FourScratchWindow.unprefix)
        mBody (run StairField2V3Replay.exitReferenceOpening mOpen s0) = st := ⟨_, rfl⟩
    rw [hr23] at hrec23 hag23
    obtain ⟨c23, hc23⟩ : ∃ st, run XS23 (u23.drop (measurementCount StairField2V3Replay.exitReferenceOpening))
        (run StairField2V3Replay.exitReferenceOpening (u23.take (measurementCount StairField2V3Replay.exitReferenceOpening)) s) = st := ⟨_, rfl⟩
    rw [hc23] at hagree23 ⊢
    refine ⟨F0.Y, origin, ctx, en, by rw [← fx0]; exact tr, s23, hfr23, ?_, ?_⟩
    · intro q hq
      have h1 := hagree23.2 (fieldMap q) (fpSup_not_delta87 q hq)
      have h2 := hag23 q (fpSup_not_E q hq)
      exact (h1.trans (congrArg (fun st : State => st.basis (fieldMap q)) hrec23)).trans h2
    · intro q hq
      have h1 := hagree23.2 (fieldMap q) (ryWires_not_delta87 q hq)
      have h2 := hag23 q (ryWires_not_E q hq)
      exact (h1.trans (congrArg (fun st : State => st.basis (fieldMap q)) hrec23)).trans h2
  obtain ⟨Y0, origin, ctx, en, tr, s23, hfr23, hpb_fp, hpb_ry⟩ := h23_pin
  obtain ⟨P23, hP23⟩ : ∃ P : Fp × Fp, Rolling1588.exitHeadPayload origin Y0 = P := ⟨_, rfl⟩
  rw [hP23] at hfr23
  have hcleanIn23 : ∀ q ∈ (StairSchedule.exclusiveRoles ++ hostPlan.firstPacket false).map fieldMap,
      (run (cut (xps k) 23) u23 s).basis q = false :=
    OddStockLockstep.exitFirstBefore_xps k s ⟨F⟩ u23
  have hcleanOut23 : ∀ q ∈ StairSchedule.exclusiveRoles.map fieldMap,
      (run (StairSchedule.fieldRename (Rolling1588.placedFirstPacket false)) mFp (run (cut (xps k) 23) u23 s)).basis q = false :=
    cleanCut_after (OddStockLockstep.exitFirstRolesAfter_xps k)
      (by rw [cut_succ (xps k) 23 (xL k 23 (by decide))]; rfl) s ⟨F⟩ u23 mFp
  have hb23_vals : regValue fieldR (run (cut (xps k) 23) u23 s).basis = centerWord P23.1 ∧
      regValue fieldY (run (cut (xps k) 23) u23 s).basis = centerWord P23.2 := by
    have hvs := encodedFieldFrame_values true origin P23.1 P23.2 s23 hfr23
    constructor
    · rw [← pullState_fieldMap_regValue_R]
      exact (regValue_congr _ _ _ (fun q hq => hpb_ry q ((mem_ryWires_iff q).mpr (Or.inl hq)))).trans hvs.1
    · rw [← pullState_fieldMap_regValue_Y]
      exact (regValue_congr _ _ _ (fun q hq => hpb_ry q ((mem_ryWires_iff q).mpr (Or.inr hq)))).trans hvs.2
  have hz23 : FirstZero.FirstHyp false origin P23.1 P23.2 := by
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    rw [Prod.mk.eta, ← hP23]
    exact Rolling1588.exitHead_first_zero origin F.x Y0 F.x_pos F.x_lt tr
  have hfp23 := firstPacketOdd_step false true origin ctx en F.x F.x_lt tr P23.1 P23.2 hz23
    a23 (run (cut (xps k) 23) u23 s) s23 mFp hrel23.1 hfr23 hpb_fp hpb_ry
    (hrel23.2.1 _ hb23_vals.1) (by simp [JointOdd1588.firstYIn]; exact hrel23.2.2 _ hb23_vals.2)
    hcleanIn23 hcleanOut23
  have hpay_inv := Replay5.inverse_payload origin F.x (Y0 / 2) F.x_pos F.x_lt tr
  have hV_eq : Replay5.firstPayload false origin (P23.1, P23.2) = (Y0 / 2 * (F.x : Fp), 0) := by
    rw [Prod.mk.eta, ← hP23, Rolling1588.exitHeadPayload]
    simpa only [en, if_true] using hpay_inv
  have ha24_agR : AgreeOutsideR a24
      (run (StairSchedule.fieldRename (Rolling1588.placedFirstPacket false)) mFp (run (cut (xps k) 23) u23 s)) := by
    apply agreeOutsideR_of_agreeRY hfp23.1
    apply basis_eq_of_regValue_eq
    have h1 := hfp23.2.2.1
    have h2 := hfp23.2.2.2.2
    rw [hV_eq] at h1 h2
    simp only [JointOdd1588.firstYOut, HalfField.centerWord_zero] at h1 h2
    exact h1.trans h2.symm
  let u24 := WindowFieldJourney.joinTapes (cut (xps k) 23) u23 mFp
  have hb24_eq : run (StairSchedule.fieldRename (Rolling1588.placedFirstPacket false)) mFp (run (cut (xps k) 23) u23 s) =
      run (cut (xps k) 24) u24 s := by
    have hc24 : cut (xps k) 24 = cut (xps k) 23 ++ StairSchedule.fieldRename (Rolling1588.placedFirstPacket false) := by
      rw [cut_succ (xps k) 23 (xL k 23 (by decide))]; rfl
    rw [hc24, WindowFieldJourney.joined]
  exact ⟨u24, hb24_eq ▸ ha24_agR⟩

/-- The selected even-word cut is the row-425 pack on an admissible state. -/
theorem selectedPack (k : Nat) {s : State} (F : ExitFrame k s) (m : List Bool) :
    ∃ t0, StairField2V3Final.Adm StairField2V3JuncSel2.ExtraSel F.x t0 ∧
      run (cut (xps k) 24) m s = run (selJ0 checkpointPrimitives) [] t0 := by
  have shape : cut (xps k) 24 =
      exitReferenceOpening ++ Stair44MultiplyCut.lastRows := by
    unfold cut
    exact Stair44MultiplyCut.logical k
  rw [shape, run_append]
  obtain ⟨_, h⟩ := Stair44MultiplyCut.reached k F.x
  let u := run exitReferenceOpening (m.take (measurementCount exitReferenceOpening)) s
  have pre : ExitMiddleX k F.x u := ⟨s, F, rfl, _, rfl⟩
  obtain ⟨_, rel, ref⟩ := h u u ⟨pre, rfl⟩ (m.drop (measurementCount exitReferenceOpening))
  have ordinary := (exitReachTransportR_best StairOpenWiring.half760 k F.x).f _ ref
  obtain ⟨t0, records, adm, eq⟩ := StairField2V3ExitRecClose.closeRec_of
    StairField2V3JuncSel2.ExtraSel StairField2V3JuncSel2.extraSel_genuine k F.x _ ordinary
  rw [eq] at rel
  exact ⟨t0, adm, relX_unique F.x 87 _ _ _ rel (StairField2V3JuncSel2.junc F.x t0 adm [] records)⟩

theorem oddReferenceNC_eq (k : Nat) {s t : State} (F : ExitFrame k s)
    (hag : AgreeOutsideR t s) (hval : regValue fieldR t.basis = P1Life.oddWord (F.Y / 2))
    (m : List Bool) :
    ∃ n, run oddReferenceNC m t = run oddReference n s := by
  let tail := oldGroup ++ stockOddMulAfterGroup
  have nc : oddReferenceNC = stockOddMulPrefix21NC ++ tail := by
    simp only [oddReferenceNC, tail, List.append_assoc]
  have old : oddReference = stockOddMulPrefix21 ++ tail := by
    simp only [oddReference, tail, oldGroup, undoPrefix, firstOdd, stockOddMulAfterGroup,
      StairField13V3.fieldRename_append, List.append_assoc]
  rw [nc, old, run_append]
  have eq := prefix21NC_eq k F hag hval (m.take (measurementCount stockOddMulPrefix21NC))
  let head := m.take (measurementCount stockOddMulPrefix21NC)
  let oldTape := WindowFieldJourney.joinTapes mulP03 (head.take (measurementCount mulP03))
    (WindowFieldJourney.joinTapes (liftF OddFullPass.HalfConvertOdd.center760OddLoan) []
      (head.drop (measurementCount mulP03)))
  refine ⟨WindowFieldJourney.joinTapes stockOddMulPrefix21 oldTape
    (m.drop (measurementCount stockOddMulPrefix21NC)), ?_⟩
  rw [WindowFieldJourney.joined, eq]

end ECDSAAdd.Entrant.Canonical1541Exit


namespace ECDSAAdd.Entrant.Canonical1541Exit

open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1
open StairConcreteAssembly StairField2V3Replay Rolling1588Lifetime
open StairPacket StockArchiveBanks WindowExitPieces WindowExitStages
open WindowExitReplay WindowFieldMask WindowFieldJourney ExteriorPorts
open OddStockLockstep


set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
attribute [local irreducible] run measurementCount wires renameProgram

theorem exit_native_from_reads (x : Nat) (u v r : State)
    (full : v = run unpack [] u) (agree : AgreeOutsideR v r)
    (native : WindowEndBytes.Native true x (pullState phaseHost r)) :
    ∀ b, nativeAt true b (StockRowVector.rows x p b) u := by
  intro b i
  have archive := StockArchiveBanks.mem b i
  have off := WindowExitOuter.endPartOdd _ archive
  rw [wires_append, Finset.mem_union, not_or] at off
  have away : siteAt b i ∉ fieldR := fieldR_disjoint_pool _
    (List.mem_toFinset.mp (StockInverseReplay.archives_pool _ archive))
  have bit := native.bytes b i
  change r.basis (phaseHost (siteAt b i)) = _ at bit
  rw [phaseFix b i] at bit
  change u.basis (siteAt b i) = _
  have spent := run_preserves_outside unpack [] u (siteAt b i) off.2
  exact spent.symm.trans ((congrArg (fun z : State => z.basis (siteAt b i)) full.symm).trans
    ((agree.2 _ away).trans bit))

theorem exit_native_from_witness (x : Nat) (u v s : State) (Y : Fp)
    (full : v = run unpack [] u)
    (wit : ∃ n, AgreeOutsideR v (run WindowMiddleContract.oldMulHead n s) ∧
      regValue fieldR v.basis = P1Life.oddWord Y)
    (bytes : ∀ n, WindowEndBytes.Native true x (pullState phaseHost (run WindowMiddleContract.oldMulHead n s))) :
    ∀ b, nativeAt true b (StockRowVector.rows x p b) u := by
  obtain ⟨n, agree, _⟩ := wit
  exact exit_native_from_reads x u v _ full agree (bytes n)

theorem oddReferenceNC_native (k : Nat) {s t : State} (F : ExitFrame k s)
    (hag : AgreeOutsideR t s) (hval : regValue fieldR t.basis = P1Life.oddWord (F.Y / 2))
    (m : List Bool) :
    ∀ b, nativeAt true b (StockRowVector.rows F.x p b) (run oddReferenceNC m t) := by
  let old := ((Stair44Kernel.mulLead ++ stockOddMulLeadingNC) ++ oldGroup) ++ stockOddMulAfterGroup
  have inner : run old m t = run oddReferenceNC m t := by
    simp only [old, oddReferenceNC, stockOddMulPrefix21NC, List.append_assoc]
    rw [run_append Stair44Kernel.mulLead, run_append exitReferenceOpening,
      WindowStockHead.countM, leadM_odd k F hag]
  let tape := WindowFieldJourney.joinTapes old m []
  have full : run stockOddMulHeadNC tape t = run unpack [] (run oddReferenceNC m t) := by
    change run (old ++ unpack) (WindowFieldJourney.joinTapes old m []) t = _
    rw [WindowFieldJourney.joined, inner]
  exact exit_native_from_witness F.x (run oddReferenceNC m t) (run stockOddMulHeadNC tape t)
    s (F.Y * (F.x : Fp) / 2) full (stockOddMulHeadNC_agree_oldMulHead k F hag hval tape)
    (WindowEndBytes.mul_native k F)

/-- Carry the archive relation to the multiplication cut before the first unpack. -/
theorem windowExit_pair (k : Nat) {s t : State} (F : ExitFrame k s)
    (hag : AgreeOutsideR t s) (hval : regValue fieldR t.basis = P1Life.oddWord (F.Y / 2))
    (opening field : List Bool) :
    ∃ n, Paired true F.x
      (run (WindowParityCaller.exitFieldHostedNC checkpointPrimitives) field (run beginW opening t))
      (run oddReferenceNC n t) (StockRowVector.rows F.x p) := by
  let rows := StockRowVector.rows F.x p
  obtain ⟨pre, pair⟩ := begin_pairNC k F hag opening
  have law := WindowExitClear.leadingOddNC WindowExitOuter.preOddNC WindowExitReady.beforeOdd
  have next := WindowExitReplay.leadingOddRelNC law k F hag hval rows
  have safe : avoids afterGroupOdd allBanks := by
    intro q hq
    have off := WindowExitOuter.endPartOdd q ((whole_iff q).mp hq)
    rw [wires_append, Finset.mem_union, not_or] at off
    exact off.1
  have replay := ExteriorPorts.compose
    (ExteriorPorts.compose next (WindowExitReplay.windowOddRel F.x rows))
    (ExteriorPorts.pass (rows := fieldRows rows) (cs := C1) safe)
  obtain ⟨suffix, fits⟩ := replay _ _ ⟨pair, pre, begin_recordNC k F hag pre⟩ field
  have actualShape : (leadingOddNC WindowFieldParity.setup ++ gW) ++ afterGroupOdd =
      WindowParityCaller.exitFieldHostedNC checkpointPrimitives := correctedNC.symm
  rw [actualShape, begin_recordNC k F hag pre] at fits
  let n := WindowFieldJourney.joinTapes exitReferenceOpening pre suffix
  have refShape : oddReferenceNC =
      exitReferenceOpening ++ ((leadingOddNC StairSchedule.paritySetup ++ gROdd) ++ afterGroupOdd) := by
    have first : StairV3Primitives.hostPlan.firstPacket false = StairConcreteAssembly.hostPlan.firstPacket false := rfl
    simp only [oddReferenceNC, oldGroup, stockOddMulPrefix21NC, stockOddMulLeadingNC,
      stockOddMulBeforeParityNC, stockOddMulBeforeGroup, stockOddMulAfterGroup,
      leadingOddNC, beforeParityOddNC, beforeGroupOdd, gROdd, afterGroupOdd,
      JointOdd1588.hostedFirstPacketOdd, first, List.append_assoc]
  have refRun :
      run ((leadingOddNC StairSchedule.paritySetup ++ gROdd) ++ afterGroupOdd) suffix
          (run exitReferenceOpening pre t) = run oddReferenceNC n t := by
    rw [refShape, WindowFieldJourney.joined]
  rw [refRun] at fits
  exact ⟨n, pairFinished fits pair.labels (oddReferenceNC_native k F hag hval n)⟩

end ECDSAAdd.Entrant.Canonical1541Exit


namespace ECDSAAdd.Entrant.CanonicalFirstPack

open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1
open StairPacket StockArchiveBanks StairConcreteAssembly StairField2V3Seg StairField2V3Entry TraceParity5
open Canonical1541Exit OddStockLockstep

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
attribute [local irreducible] run measurementCount wires

/-- The stock multiplication cut has a zero outer site and the 680-control parity. -/
theorem multiplication_parity (k : Nat) {s t : State} (F : ExitFrame k s)
    (hag : AgreeOutsideR t s) (hval : regValue fieldR t.basis = P1Life.oddWord (F.Y / 2))
    (opening field : List Bool) :
    let a := run (WindowParityCaller.exitFieldHostedNC checkpointPrimitives) field
      (run WindowExitStages.beginW opening t)
    a.basis divisionSpare = false ∧
      a.basis signHost = xorRange 680 (fun i => a.basis (addr i)) := by
  dsimp only
  obtain ⟨r, pair⟩ := windowExit_pair k F hag hval opening field
  obtain ⟨m, eq⟩ := oddReferenceNC_eq k F hag hval r
  obtain ⟨n, agree⟩ := oddReference_match k F m
  obtain ⟨t0, adm, packed⟩ := selectedPack k F n
  rw [packed] at agree
  let ref := run (selJ0 checkpointPrimitives) [] t0
  have same (q : Wire) (off : q ∉ fieldR) :
      (run oddReferenceNC r t).basis q = ref.basis q := by
    rw [eq]
    exact agree.2 q off
  have parity := Canonical1541StockParity.parity425_stock F.x t0 adm []
  change ref.basis signHost = cmpBits 87 F.x signHost ∧
    xorRange 680 (fun i => ref.basis (addr i)) = xorRange 425 (rawS F.x) at parity
  constructor
  · have off : divisionSpare ∉ fieldR := (notFieldR_iff _).mp (by decide +kernel)
    rw [pair.equality.2 divisionSpare (by decide +kernel), same _ off]
    exact spare425_stock F.x t0 adm []
  · have off := (notFieldR_iff _).mp board_notFieldR.2
    have controls := xorRange_congr 680 (fun i => (run oddReferenceNC r t).basis (addr i))
      (fun i => ref.basis (addr i)) (fun i hi =>
        same _ ((notFieldR_iff _).mp (board_notFieldR.1 ⟨i, hi⟩)))
    rw [pair.equality.2 _ host_not_archive, same _ off, parity.1, paired_parity pair,
      controls, parity.2]
    exact (signHost_cmp F.x).trans (signHost_trace F.x)

end ECDSAAdd.Entrant.CanonicalFirstPack


namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1
open StairPacket StairConcreteAssembly StairOuterPlacement StairField13V3 TraceParity5
open CanonicalFirstPack Forward1541Tape StairSemanticFinal

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

section

attribute [local irreducible] run measurementCount wires

theorem multiplicationStock_domain :
    wires (WindowParityCaller.exitFieldHostedNC checkpointPrimitives) ⊆ callerDomain := by
  have h := WindowReleaseProof.multiplicationNC_sites 0
  simp only [WindowKernelPrograms.multiplicationNC, WindowKernelPrograms.mulBeforeNC,
    wires_append] at h
  exact fun _ hw => h (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hw)))

theorem canonical_board_geometry :
    (signHost :: controls).all (fun q => decide (16 ≤ q ∧ q < 2330 ∧ fieldMap q = q)) = true := by
  decide +kernel

theorem canonical_board_mem (q : Wire) (hq : q ∈ signHost :: controls) :
    q ∈ callerDomain ∧ fieldMap q = q := by
  obtain ⟨lo, hi, fixed⟩ := of_decide_eq_true (List.all_eq_true.mp canonical_board_geometry q hq)
  have below (n : Nat) (h : n < 2330) : n - 16 < 2314 := by omega
  have mem := base_mem_caller (q - 16) (Or.inl (below q hi))
  have same : base (q - 16) = q := Nat.sub_add_cancel lo
  exact ⟨same ▸ mem, fixed⟩

theorem canonical_outer_location : kernelPlace divisionSpare = outer := by
  rw [StairPlaceFast.kernelPlace_eqN]
  decide +kernel

theorem canonical_exit_bracket_eq : CanonicalFirstPack.placedBracket = canonicalBracket := by
  rw [CanonicalFirstPack.placedBracket_shape]
  change low (xorSign CanonicalFirstPack.controls) = low (xorSign _)
  exact congrArg (fun qs => low (xorSign qs)) CanonicalFirstPack.controls_shape

theorem canonical_controls_away :
    (controls.map lowPlace).all (fun q => decide (q ≠ flag ∧ q ≠ outer ∧ q ≠ sign)) = true := by
  have map_eq : controls.map lowPlace =
      controls.map (fun q => StairPlaceFast.kernelPlaceN (fieldMap q)) :=
    List.map_congr_left (fun _ _ => StairPlaceFast.kernelPlace_eqN _)
  rw [map_eq]
  decide +kernel

theorem restore_canonical (u : State) (tape : List Bool)
    (parity : u.basis sign = TraceParity5.parity ((controls.map lowPlace).map u.basis)) :
    run canonicalBracket tape (placeState outer (ParityEven.put u sign false)) = placeState outer u := by
  let swap := Equiv.swap flag outer
  let c := placeState outer (ParityEven.put u sign false)
  have signFixed : swap sign = sign :=
    Equiv.swap_apply_of_ne_of_ne (by decide : sign ≠ flag) (by decide : sign ≠ outer)
  have clearSign : c.basis sign = false := by
    change writeBit u.basis sign false (swap sign) = false
    rw [signFixed, writeBit, Function.update_self]
  have controlsSame : (controls.map lowPlace).map c.basis = (controls.map lowPlace).map u.basis := by
    apply List.map_congr_left
    intro q hq
    obtain ⟨noFlag, noOuter, noSign⟩ :=
      of_decide_eq_true (List.all_eq_true.mp canonical_controls_away q hq)
    change writeBit u.basis sign false (swap q) = u.basis q
    rw [show swap q = q from Equiv.swap_apply_of_ne_of_ne noFlag noOuter,
      writeBit, Function.update_of_ne noSign]
  have signOff : sign ∉ controls.map lowPlace := by
    intro h
    exact ((of_decide_eq_true (List.all_eq_true.mp canonical_controls_away sign h)).2.2) rfl
  change run canonicalBracket tape c = _
  rw [← canonical_exit_bracket_eq]
  change run (ParityHost5.setup (controls.map lowPlace) sign) tape c = _
  rw [ParityHost5.setup_run (controls.map lowPlace) sign c tape signOff,
      clearSign, Bool.false_xor, controlsSame, ← parity]
  apply State.extensionality
  · rfl
  · funext q
    change writeBit c.basis sign (u.basis sign) q = u.basis (swap q)
    by_cases eq : q = sign
    · subst q
      rw [writeBit, Function.update_self, signFixed]
    · have swapOff : swap q ≠ sign := fun h => eq (swap.injective (h.trans signFixed.symm))
      change writeBit (fun w => writeBit u.basis sign false (swap w)) sign (u.basis sign) q =
        u.basis (swap q)
      simp only [writeBit, Function.update_of_ne eq, Function.update_of_ne swapOff]

/-- Restore the sign and prove the outer loan is clean at the exact placed stock exit. -/
theorem canonical_from_parity (v a : State) (read : ∀ q ∈ callerDomain, a.basis q = v.basis (kernelPlace q))
    (h : a.basis divisionSpare = false ∧ a.basis signHost = xorRange 680 (fun i => a.basis (addr i))) :
    CanonicalRestored v := by
  constructor
  · rw [← canonical_outer_location, ← read divisionSpare
      (base_mem_caller 717 (Or.inl (by decide)))]
    exact h.1
  · intro tape
    apply restore_canonical
    have view (q : Wire) (hq : q ∈ signHost :: controls) :
        v.basis (lowPlace q) = a.basis q := by
      obtain ⟨mem, fixed⟩ := canonical_board_mem q hq
      change v.basis (kernelPlace (fieldMap q)) = a.basis q
      rw [fixed]
      exact (read q mem).symm
    have atSign := view signHost List.mem_cons_self
    rw [show lowPlace signHost = sign from CanonicalFirstPack.placedHost] at atSign
    have cp : (controls.map lowPlace).map v.basis = controls.map a.basis := by
      rw [List.map_map]
      exact List.map_congr_left (fun q hq => view q (List.mem_cons_of_mem _ hq))
    rw [atSign, cp, controls, List.map_map, parity_range]
    exact h.2

theorem placed_field_reads (P : Program) (cover : wires P ⊆ callerDomain) (m : List Bool) (a u : State)
    (phase : a.phase = u.phase) (read : ∀ q ∈ callerDomain, a.basis q = u.basis (kernelPlace q)) :
    ∀ q ∈ callerDomain, (run P m a).basis q = (run (kernel P) m u).basis (kernelPlace q) := by
  have transfer := run_rename_pool kernelPlace callerDomain Forward1541Tape.kernel_inj P cover m a u phase read
  exact fun q mem => (transfer.2 q mem).symm

theorem canonical_after_field (P : Program) (m : List Bool) (s u : State)
    (cover : wires P ⊆ callerDomain) (phase : s.phase = u.phase)
    (read : ∀ q ∈ callerDomain, s.basis q = u.basis (kernelPlace q))
    (parity : (run P m s).basis divisionSpare = false ∧
      (run P m s).basis signHost = xorRange 680 (fun i => (run P m s).basis (addr i))) :
    CanonicalRestored (run (kernel P) m u) :=
  canonical_from_parity _ _ (placed_field_reads P cover m s u phase read) parity

theorem multiplication_end_of_placed (k : Nat) {s t u : State} (F : ExitFrame k s)
    (hag : OddStockLockstep.AgreeOutsideR t s)
    (hval : regValue OddStockLockstep.fieldR t.basis = P1Life.oddWord (F.Y / 2))
    (opening field : List Bool)
    (phase : (run WindowExitStages.beginW opening t).phase = u.phase)
    (read : ∀ q ∈ callerDomain, (run WindowExitStages.beginW opening t).basis q = u.basis (kernelPlace q)) :
    CanonicalRestored (run multiplicationStock field u) := by
  unfold multiplicationStock
  exact canonical_after_field (WindowParityCaller.exitFieldHostedNC checkpointPrimitives) field
    (run WindowExitStages.beginW opening t) u multiplicationStock_domain phase read
    (multiplication_parity k F hag hval opening field)

end

end ECDSAAdd.Entrant.Point1541


namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1

section

attribute [local irreducible] run measurementCount

/-- The real stock point prefix restores the canonical sign before the first unpack. -/
theorem multiplication_end_admission {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    ∀ b R s, Reached (beforeDivision (.some hc) cx cy ++ divisionStock ++ beforeSquare ++
      squareStock (ReflectionE1.correction cx) ++ afterSquare ++ multiplicationFirstStock ++
      multiplicationRowsStock ++ multiplicationEndStock) b R s → CanonicalRestored s := by
  intro b R s reached
  let prior := beforeDivision (.some hc) cx cy ++ divisionStock ++ beforeSquare ++
    squareStock (ReflectionE1.correction cx) ++ afterSquare
  change Reached (prior ++ multiplicationFirstStock ++ multiplicationRowsStock ++
    multiplicationEndStock) b R s at reached
  have shape : prior ++ multiplicationFirstStock ++ multiplicationRowsStock ++
      multiplicationEndStock = prior ++ multiplicationStock := by
    rw [mul_stock_parts]
    simp only [List.append_assoc]
  rw [shape] at reached
  obtain ⟨initial, records, encoded, rfl⟩ := reached
  rw [run_append]
  let pre := records.take (measurementCount prior)
  let state := run prior pre initial
  have entry : Reached prior b R state := ⟨initial, pre, encoded, rfl⟩
  obtain ⟨tStd, F, tOdd, opening, agree, value, phase, read⟩ := reached_mul_opening hc b R state entry
  exact multiplication_end_of_placed cx.val F agree value opening
    (records.drop (measurementCount prior)) phase read

end

end ECDSAAdd.Entrant.Point1541


namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1 Baselines
open StairPacket StairConcreteAssembly StairPhysicalLayout Stair44Resources

/-- A reverse row restores the two measured codec pieces that the stock cut removed. -/
theorem reverse_row_cost (c : Cost) (A M B HG SEG CR : Program) (ef df : Wire → Wire)
    (heads : HG = A ++ renameProgram ef Rolling1588.ep)
    (segment : SEG = M ++ renameProgram df Rolling1588.dp ++ B)
    (cut : CR = A ++ M ++ B) :
    c.measure HG + c.measure SEG =
      c.measure CR + (c.measure Rolling1588.ep + c.measure Rolling1588.dp) := by
  rw [heads, segment, cut]
  simp only [c.append, c.rename]
  omega

def nominalReverseTail : Program :=
  StairSchedule.reverseLast checkpointPrimitives ++
    (rows.reverse.flatMap (fun r =>
      OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542
        false r.deficit r.packet r.count ++
      StairSchedule.reverseSegment checkpointPrimitives r.previous r.next
        (startFor r.previous) (startFor r.next))) ++
    WindowFieldCosts.group84 false

theorem reverse_nominal_cost (c : Cost) :
    c.measure nominalReverseTail =
      c.measure (WindowCallerCosts.exitHeadSuffix checkpointPrimitives) +
        5 * (c.measure Rolling1588.ep + c.measure Rolling1588.dp) := by
  have r0 := reverse_row_cost c _ _ _ _ _ _ _ _
    PackCutOddExit.hostedGroup_eq0 PackCutExitRows.seg0 PackCutOddExit.cutRowOddPk_eq0
  have r1 := reverse_row_cost c _ _ _ _ _ _ _ _
    PackCutOddExit.hostedGroup_eq1 PackCutExitRows.seg1 PackCutOddExit.cutRowOddPk_eq1
  have r2 := reverse_row_cost c _ _ _ _ _ _ _ _
    PackCutOddExit.hostedGroup_eq2 PackCutExitRows.seg2 PackCutOddExit.cutRowOddPk_eq2
  have r3 := reverse_row_cost c _ _ _ _ _ _ _ _
    PackCutOddExit.hostedGroup_eq3 PackCutExitRows.seg3 PackCutOddExit.cutRowOddPk_eq3
  have r4 := reverse_row_cost c _ _ _ _ _ _ _ _
    PackCutOddExit.hostedGroup_eq4 PackCutExitRows.seg4 PackCutOddExit.cutRowOddPk_eq4
  simp only [nominalReverseTail, WindowCallerCosts.exitHeadSuffix, rows, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, startFor, Nat.reduceSub, c.append]
  omega

def prefixBracket : Program :=
  renameProgram compactPort FourScratchPrefix.invV ++
    xorSign ([0, 1, 2, 3, 4, 6, 7, 8].map compactPort) ++
    renameProgram compactPort FourScratchPrefix.clearV

theorem prefixBracket_counts :
    toffoliCount prefixBracket = 13 ∧ measurementCount prefixBracket = 11 ∧
    gateSlots prefixBracket = 775 := by decide +kernel

theorem xorSign_cost (c : Cost) (qs : List Wire) :
    c.measure (xorSign qs) = qs.length * c.measure [.CX 0 1] := by
  have empty : c.measure [] = 0 := by
    have h := c.append [] []
    change c.measure [] = c.measure [] + c.measure [] at h
    omega
  induction qs with
  | nil => simpa only [xorSign, List.map_nil, List.length_nil, Nat.zero_mul] using empty
  | cons q qs ih =>
    let f (v : Wire) := if v = 0 then q else base 510
    have single : c.measure [.CX q (base 510)] = c.measure [.CX 0 1] :=
      c.rename f [.CX 0 1]
    change c.measure ([.CX q (base 510)] ++ xorSign qs) =
      (qs.length + 1) * c.measure [.CX 0 1]
    rw [c.append, single, ih, Nat.succ_mul]
    exact Nat.add_comm _ _

theorem compact_bracket_cost (c : Cost) (B : Nat) :
    c.measure (compactBracket B) = c.measure prefixBracket +
      8 * (startFor B / 5 - 1) * c.measure [.CX 0 1] := by
  change c.measure (tail (prefixBracket ++ xorSign (pastPayload B))) = _
  simp only [tail, c.rename, c.append, xorSign_cost, pastPayload, List.length_map,
    List.length_range']

end ECDSAAdd.Entrant.Point1541


namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1 Baselines
open StairPacket StairConcreteAssembly StairPhysicalLayout Stair44Resources
open BalancedField BalancedCircuit
open OddFullPass.P1LifeLoan (hostPlan1542 hostedGroup)

theorem rebind_cost (c : Cost) (rs hs : List Wire) (p : Program) :
    c.measure (StairLoan.rebindMany rs hs p) = c.measure p := by
  induction rs generalizing hs p with
  | nil => rfl
  | cons r rs ih =>
    cases hs with
    | nil => rfl
    | cons h hs => simp only [StairLoan.rebindMany, c.rename, ih]

theorem move_cost (c : Cost) (a b : Wire) :
    c.measure (move a b) = 2 * c.measure [.CX 0 1] := by
  have same (x y : Wire) : c.measure [.CX x y] = c.measure [.CX 0 1] :=
    c.rename (fun w => if w = 0 then x else y) [.CX 0 1]
  change c.measure ([.CX a b] ++ [.CX b a]) = _
  rw [c.append, same a b, same b a, Nat.two_mul]

theorem canon_cost (c : Cost) :
    c.measure canonicalBracket = 680 * c.measure [.CX 0 1] := by
  simp only [canonicalBracket, low, kernel, StairSchedule.fieldRename, StairSchedule.parityRename,
    c.rename, xorSign_cost, pastPayload, List.length_append, List.length_map, List.length_finRange,
    List.length_range']
  rfl

def stockTerminal (d : Bool) : Program := hostedGroup hostPlan1542 d 44 100 2

def stockEndpoint (d : Bool) : Program :=
  if d then renameProgram (OB5.sig 511) OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan ++
    HalfFieldOB5.copyN
  else HalfFieldOB5.copyN ++
    renameProgram (OB5.sig 511) OddFullPass.InverseTailCOdd.endPacket760OddLoan44

def commonCost (c : Cost) : Nat :=
  11 * c.measure prefixBracket + 8930 * c.measure [.CX 0 1] +
    5 * (c.measure Rolling1588.ep + c.measure Rolling1588.dp)

theorem division_formula (c : Cost) :
    c.measure divisionField + c.measure (stockTerminal true) + c.measure (stockEndpoint true) =
      c.measure divisionStock + commonCost c + c.measure (terminal45 false true) +
        c.measure (endpoint45 true) := by
  have stock := WindowCallerCosts.rows_cost c
  simp only [WindowCallerCosts.entryTailPrefix, c.append] at stock
  simp only [divisionField, divisionStock, WindowParityCaller.entryFieldHostedCutNC,
    WindowCallerCosts.entryLowPrefixCut, WindowParityCaller.entryLowSuffixOddNC,
    WindowParityCaller.entryTailSuffixOddNC, commonCost, stockTerminal, stockEndpoint, if_true,
    rows, List.flatMap_cons, List.flatMap_nil, List.append_nil, divideRow, rowGroup,
    fromSign, toSign, compact_bracket_cost, move_cost, canon_cost, held, firstPacket,
    JointOdd1588.hostedFirstPacketOdd, rebind_cost, low, tail, kernel, StairSchedule.fieldRename,
    StairSchedule.parityRename, openTerminal, closeDivision, withTerminal, c.rename, c.append]
  norm_num only [startFor, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul]
  omega

theorem multiplication_formula (c : Cost) :
    c.measure multiplicationField + c.measure (stockTerminal false) + c.measure (stockEndpoint false) =
      c.measure multiplicationStock + commonCost c + c.measure (terminal45 false false) +
        c.measure (endpoint45 false) := by
  have stock := reverse_nominal_cost c
  simp only [nominalReverseTail, rows, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, c.append,
    startFor, Nat.reduceSub] at stock
  simp only [multiplicationField, multiplicationStock, WindowParityCaller.exitFieldHostedNC,
    WindowCallerCosts.exitLowSuffix, WindowParityCaller.exitLowPrefixOddNC,
    WindowParityCaller.exitHeadPrefixOddNC, commonCost, stockTerminal, stockEndpoint,
    Bool.false_eq_true, if_false, rows, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, multiplyRow, rowGroup,
    fromSign, toSign, compact_bracket_cost, move_cost, canon_cost, held, firstPacket,
    JointOdd1588.hostedFirstPacketOdd, rebind_cost, low, tail, kernel, StairSchedule.fieldRename,
    StairSchedule.parityRename, openTerminal, withTerminal, c.rename, c.append]
  norm_num only [startFor, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul]
  omega

theorem codec_counts :
    toffoliCount Rolling1588.ep + toffoliCount Rolling1588.dp = 13 ∧
    measurementCount Rolling1588.ep + measurementCount Rolling1588.dp = 5 ∧
    gateSlots Rolling1588.ep + gateSlots Rolling1588.dp = 57 := by decide +kernel

theorem common_counts :
    commonCost tc = 208 ∧ commonCost mc = 146 ∧ commonCost slots = 17740 := by
  obtain ⟨pt, pm, pg⟩ := prefixBracket_counts
  obtain ⟨et, em, eg⟩ := codec_counts
  simp only [commonCost, show tc.measure = toffoliCount from rfl,
    show mc.measure = measurementCount from rfl, show slots.measure = gateSlots from rfl,
    pt, pm, pg, et, em, eg]
  decide +kernel

theorem terminal_cost (c : Cost) (d : Bool) (extra : Nat)
    (half : c.measure (half45 false d) =
      c.measure (OddFullPass.P1LifeLoan.half760OddLoan 44 d) + extra) :
    c.measure (terminal45 false d) = c.measure (stockTerminal d) + 10 * extra := by
  have z : c.measure [] = 0 := by
    have h := c.append [] []
    change c.measure [] = c.measure [] + c.measure [] at h
    omega
  cases d <;>
    simp only [terminal45, stockTerminal, hostedGroup, rebind_cost, OddFullPass.P1LifeLoan.placedGroups,
      OddFullPass.P1LifeLoan.groups, PacketSequence.program, packet45, OddFullPass.P1LifeLoan.packet,
      OddFullPass.P1LifeLoan.basePacket, cell45, OddFullPass.P1LifeLoan.cell,
      OddFullPass.P1LifeLoan.halfWindow, ControlLoan1589.loanWindow, SW.selW, Rolling1588.onPacket,
      Bool.false_eq_true, if_false, if_true, c.rename, c.append, half, z] <;> omega

theorem empty_cost (c : Cost) : c.measure [] = 0 := by
  have h := c.append [] []
  change c.measure [] = c.measure [] + c.measure [] at h
  omega

theorem ups_cost (c : Cost) (ls : List StairLoan.CarryLayer) :
    c.measure (StairLoan.emitUps ls) = (ls.map fun l => c.measure l.up).foldr (· + ·) 0 := by
  induction ls with
  | nil => exact empty_cost c
  | cons l ls ih => simp only [StairLoan.emitUps, c.append, List.map_cons, List.foldr_cons, ih]

theorem downs_cost (c : Cost) (ls : List StairLoan.CarryLayer) :
    c.measure (StairLoan.emitDowns ls) = (ls.map fun l => c.measure l.down).foldr (· + ·) 0 :=
  CompareDecoder.BoundaryLoan.k5_downs_fold ls _ _ 0 c.append (empty_cost c) Nat.add_comm

theorem erases_cost (c : Cost) (ls : List StairLoan.CarryLayer) :
    c.measure (StairLoan.emitErases ls) = (ls.map fun l => c.measure l.erase).foldr (· + ·) 0 :=
  CompareDecoder.BoundaryLoan.k5_erases_fold ls _ _ 0 c.append (empty_cost c) Nat.add_comm

abbrev terminalPorts := Q6EndpointCell.ports base (base 2409)

def changedHalf (c : Cost) (depth : Nat) (d : Bool) (short : Program) : Nat :=
  (if d then c.measure (OddFullPass.P1LifeLoan.rawAddLoan depth terminalPorts) +
      c.measure (OddFullPass.P1LifeLoan.foldLoan depth terminalPorts)
    else c.measure (OddFullPass.P1LifeLoan.rawSubLoan depth terminalPorts) +
      c.measure (OddFullPass.P1LifeLoan.unfoldLoan depth terminalPorts)) +
  c.measure (OddFullPass.P1LifeLoan.compareBlockLoan depth d terminalPorts) + c.measure short

def newShort (d : Bool) : Program := literalShort terminalPorts (LiteralTop.constant d)
def oldShort (d : Bool) : Program := LiteralTop.program 44 terminalPorts d

theorem old_short_eq (d : Bool) :
    OddFullPass.P1LifeLoan.shortConstAddLoan 44 terminalPorts (LiteralTop.constant d) = oldShort d := by
  cases d <;> rfl

theorem half_split (c : Cost) (d : Bool) :
    c.measure (half45 false d) + changedHalf c 44 d (oldShort d) =
      c.measure (OddFullPass.P1LifeLoan.half760OddLoan 44 d) + changedHalf c 45 d (newShort d) := by
  have pos : LiteralTop.constant true = h.toNat := rfl
  have neg : LiteralTop.constant false = encodeWord 255 (-h) := rfl
  have p := old_short_eq true
  have n := old_short_eq false
  rw [pos] at p
  rw [neg] at n
  cases d <;>
    simp only [half45, OddFullPass.P1LifeLoan.half760OddLoan, OddFullPass.P1LifeLoan.forwardLoan,
      OddFullPass.P1LifeLoan.inverseLoan, newShort, changedHalf, pos, neg, p, n,
      Bool.false_eq_true, if_false, if_true, Q6LifetimeResearch.move, c.rename, c.append,
      terminalPorts] <;> omega

theorem fold44_eq (d : Bool) :
    FoldLoanTop.choose 44 terminalPorts d = FoldLoanTop.program 44 d := by
  rw [FoldLoanTop.choose, if_pos (by decide : 44 ∈ FoldLoanTop.depths)]
  exact FoldLoanTop.placed_eq 44 d

theorem fold45_eq (d : Bool) :
    FoldLoanTop.choose 45 terminalPorts d = FoldLoanTop.stock 45 terminalPorts d := by
  rw [FoldLoanTop.choose, if_neg (by decide : 45 ∉ FoldLoanTop.depths)]

set_option linter.unusedSimpArgs false in
theorem changed_counts (d : Bool) :
    changedHalf tc 45 d (newShort d) = changedHalf tc 44 d (oldShort d) + 11 ∧
    changedHalf mc 45 d (newShort d) = changedHalf mc 44 d (oldShort d) + 13 ∧
    changedHalf slots 45 d (newShort d) = changedHalf slots 44 d (oldShort d) + (if d then 101 else 71) := by
  cases d <;> refine ⟨?_, ?_, ?_⟩
  all_goals as_aux_lemma =>
    simp only [changedHalf, newShort, oldShort, literalShort,
      OddFullPass.P1LifeLoan.rawAddLoan, OddFullPass.P1LifeLoan.rawSubLoan,
      OddFullPass.P1LifeLoan.compareBlockLoan, OddFullPass.P1LifeLoan.foldLoan,
      OddFullPass.P1LifeLoan.unfoldLoan, fold44_eq, fold45_eq, FoldLoanTop.stock,
      FoldLoanTop.program, FoldLoanTop.raw, FoldLoanTop.core, LiteralTop.program,
      StairLoan.literalConstAddLoan, show (45 : Nat) ≠ 0 by decide,
      StairLoan.addPrefixLoan, StairLoan.addTopLoan, StairLoan.compareLoan,
      StairLoan.mappedSubLoan, StairLoan.mappedAddLoan, StairLoan.emitLoan, StairLoan.emitSweep,
      Bool.false_eq_true, if_true, if_false, Q6LifetimeResearch.move,
      tc.rename, mc.rename, Stair44Resources.slots.rename,
      tc.append, mc.append, Stair44Resources.slots.append,
      rebind_cost, ups_cost, downs_cost, erases_cost]
    decide +kernel

theorem half_counts (d : Bool) :
    tc.measure (half45 false d) = tc.measure (OddFullPass.P1LifeLoan.half760OddLoan 44 d) + 11 ∧
    mc.measure (half45 false d) = mc.measure (OddFullPass.P1LifeLoan.half760OddLoan 44 d) + 13 ∧
    slots.measure (half45 false d) = slots.measure (OddFullPass.P1LifeLoan.half760OddLoan 44 d) +
      (if d then 101 else 71) := by
  obtain ⟨ht, hm, hg⟩ := changed_counts d
  have t := half_split tc d
  have m := half_split mc d
  have g := half_split slots d
  exact ⟨by omega, by omega, by omega⟩

theorem div_endpoint_cost (c : Cost) :
    c.measure (endpoint45 true) = c.measure (stockEndpoint true) := by
  simp only [endpoint45, stockEndpoint, if_true, endDiv45,
    OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan,
    OddFullPass.CompareDecoderOdd.cellDecoderOddLoan_k5, CompareDecoder.BoundaryLoan.k5Wrap,
    ControlLoan1589.loanWindow, c.append, c.rename, rebind_cost]

def endpointSub (depth : Nat) (roles : List Wire) : Program :=
  StairLoan.mappedSubLoan depth roles (mappedConstant (some terminalPorts.parity) 256 p)
    terminalPorts.r (terminalPorts.carry.take 255) terminalPorts.one

abbrev oldEndRoles := StairEndpointLoan44.roles44
abbrev newEndRoles := oldEndRoles ++ [base 696]

theorem endpoint_split (c : Cost) :
    c.measure (endpoint45 false) + c.measure (endpointSub 44 oldEndRoles) =
      c.measure (stockEndpoint false) + c.measure (endpointSub 45 newEndRoles) := by
  have old : c.measure (StairEndpointLoan44.correctionLoan44 terminalPorts) =
      c.measure (signComplement terminalPorts.ymsb terminalPorts.r) +
      c.measure (endpointSub 44 oldEndRoles) +
      c.measure (signComplement terminalPorts.ymsb terminalPorts.r) := by
    simp only [StairEndpointLoan44.correctionLoan44, endpointSub, c.append]
  simp only [endpoint45, stockEndpoint, endMul45, Bool.false_eq_true, if_false,
    OddFullPass.InverseTailCOdd.endPacket760OddLoan44, OddFullPass.InverseTailCOdd.paddedOddLoan44,
    OddFullPass.InverseTailCOdd.halfOddLoan44, OddFullPass.InverseTailCOdd.tailBorrowedOddLoan44,
    OddFullPass.InverseTailCOdd.tailProgramOddLoan44, ControlLoan1589.loanWindow, c.append, c.rename, old]
  simp only [endpointSub, terminalPorts, oldEndRoles, newEndRoles]
  omega

theorem mul_endpoint_cost :
    tc.measure (endpoint45 false) = tc.measure (stockEndpoint false) + 1 ∧
    mc.measure (endpoint45 false) = mc.measure (stockEndpoint false) + 1 ∧
    slots.measure (endpoint45 false) = slots.measure (stockEndpoint false) + 10 := by
  have exactSub :
      tc.measure (endpointSub 45 newEndRoles) = tc.measure (endpointSub 44 oldEndRoles) + 1 ∧
      mc.measure (endpointSub 45 newEndRoles) = mc.measure (endpointSub 44 oldEndRoles) + 1 ∧
      slots.measure (endpointSub 45 newEndRoles) = slots.measure (endpointSub 44 oldEndRoles) + 10 := by
    simp only [endpointSub, StairLoan.mappedSubLoan, StairLoan.mappedAddLoan, StairLoan.emitLoan,
      StairLoan.emitSweep, tc.append, mc.append, Stair44Resources.slots.append,
      rebind_cost, ups_cost, downs_cost, erases_cost]
    decide +kernel
  obtain ⟨ht, hm, hg⟩ := exactSub
  have t := endpoint_split tc
  have m := endpoint_split mc
  have g := endpoint_split slots
  exact ⟨by omega, by omega, by omega⟩

theorem division_measure_bound (c : Cost) (common delta : Nat)
    (hCommon : commonCost c = common)
    (hHalf : c.measure (half45 false true) =
      c.measure (OddFullPass.P1LifeLoan.half760OddLoan 44 true) + delta) :
    c.measure divisionField ≤ c.measure divisionStock + (common + 10 * delta) := by
  have h := division_formula c
  have t := terminal_cost c true delta hHalf
  have e := div_endpoint_cost c
  omega

theorem multiplication_measure_bound (c : Cost) (common delta endDelta : Nat)
    (hCommon : commonCost c = common)
    (hHalf : c.measure (half45 false false) =
      c.measure (OddFullPass.P1LifeLoan.half760OddLoan 44 false) + delta)
    (hEndpoint : c.measure (endpoint45 false) = c.measure (stockEndpoint false) + endDelta) :
    c.measure multiplicationField ≤ c.measure multiplicationStock + (common + 10 * delta + endDelta) := by
  have h := multiplication_formula c
  have t := terminal_cost c false delta hHalf
  omega

theorem bound_of_measures {A B : Program} {t m g : Nat}
    (ht : tc.measure A ≤ tc.measure B + t)
    (hm : mc.measure A ≤ mc.measure B + m)
    (hg : slots.measure A ≤ slots.measure B + g) : CostBound A B t m g :=
  ⟨ht, hm, hg⟩

section

attribute [local irreducible] divisionField divisionStock multiplicationField multiplicationStock
attribute [local irreducible] half45 terminal45 endpoint45 stockEndpoint stockTerminal commonCost
attribute [local irreducible] toffoliCount measurementCount gateSlots

theorem scalar_bound {a b x n : Nat} (h : a ≤ b + x) (hn : x = n) : a ≤ b + n :=
  (congrArg (fun k => a ≤ b + k) hn).mp h

theorem half_slots_exact (d : Bool) (n : Nat) (hn : (if d then 101 else 71) = n) :
    slots.measure (half45 false d) = slots.measure (OddFullPass.P1LifeLoan.half760OddLoan 44 d) + n :=
  (congrArg (fun k => slots.measure (half45 false d) =
    slots.measure (OddFullPass.P1LifeLoan.half760OddLoan 44 d) + k) hn).mp (half_counts d).2.2

theorem division_projection (c : Cost) (common delta n : Nat)
    (hn : common + 10 * delta = n) (hc : commonCost c = common)
    (hh : c.measure (half45 false true) =
      c.measure (OddFullPass.P1LifeLoan.half760OddLoan 44 true) + delta) :
    c.measure divisionField ≤ c.measure divisionStock + n :=
  scalar_bound (division_measure_bound c common delta hc hh) hn

theorem multiplication_projection (c : Cost) (common delta endDelta n : Nat)
    (hn : common + 10 * delta + endDelta = n) (hc : commonCost c = common)
    (hh : c.measure (half45 false false) =
      c.measure (OddFullPass.P1LifeLoan.half760OddLoan 44 false) + delta)
    (he : c.measure (endpoint45 false) = c.measure (stockEndpoint false) + endDelta) :
    c.measure multiplicationField ≤ c.measure multiplicationStock + n :=
  scalar_bound (multiplication_measure_bound c common delta endDelta hc hh he) hn

theorem division_t : tc.measure divisionField ≤ tc.measure divisionStock + 318 :=
  division_projection tc 208 11 318 rfl common_counts.1 (half_counts true).1

theorem division_m : mc.measure divisionField ≤ mc.measure divisionStock + 276 :=
  division_projection mc 146 13 276 rfl common_counts.2.1 (half_counts true).2.1

theorem division_g : slots.measure divisionField ≤ slots.measure divisionStock + 18750 :=
  division_projection slots 17740 101 18750 rfl common_counts.2.2 (half_slots_exact true 101 rfl)

theorem multiplication_t : tc.measure multiplicationField ≤ tc.measure multiplicationStock + 319 :=
  multiplication_projection tc 208 11 1 319 rfl common_counts.1 (half_counts false).1 mul_endpoint_cost.1

theorem multiplication_m : mc.measure multiplicationField ≤ mc.measure multiplicationStock + 277 :=
  multiplication_projection mc 146 13 1 277 rfl common_counts.2.1 (half_counts false).2.1 mul_endpoint_cost.2.1

theorem multiplication_g :
    slots.measure multiplicationField ≤ slots.measure multiplicationStock + 18460 :=
  multiplication_projection slots 17740 71 10 18460 rfl common_counts.2.2
    (half_slots_exact false 71 rfl) mul_endpoint_cost.2.2

theorem division_cost_exact : CostBound divisionField divisionStock 318 276 18750 :=
  bound_of_measures (A := divisionField) (B := divisionStock) (t := 318) (m := 276) (g := 18750)
    division_t division_m division_g

theorem multiplication_cost_exact : CostBound multiplicationField multiplicationStock 319 277 18460 :=
  bound_of_measures (A := multiplicationField) (B := multiplicationStock) (t := 319) (m := 277) (g := 18460)
    multiplication_t multiplication_m multiplication_g

end

end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.Point1541
open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1 BalancedField BalancedCircuit
open StairPacket StairConcreteAssembly StairPhysicalLayout StairSiteAvoidance StairPhysicalInventory
open ECDSAAdd.Entrant.StairPacket.WindowSites (hostedGroup1542_ok)

section FieldWidth1541

open StairSiteAvoidance StairPhysicalInventory StairPhysicalPrimitives StairPhysicalPrimitivesFix505

set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

abbrev RawFits (b : Wire → Bool) (P : Program) : Prop := ∀ q ∈ wires P, b q = true

theorem fits_append {b : Wire → Bool} {P Q : Program}
    (p : RawFits b P) (q : RawFits b Q) : RawFits b (P ++ Q) := by
  intro w hw
  rw [wires_append, Finset.mem_union] at hw
  exact hw.elim (p w) (q w)

theorem stock_low {H : List Wire} {P : Program}
    (h : PieceOK H StairSiteAvoidance.lowPlace P) : PieceOK H id (low P) :=
  PieceOK.rename (ok_field h)

theorem stock_tail {H : List Wire} {P : Program}
    (h : PieceOK H StairOuterPlacement.outerPlace P) : PieceOK H id (tail P) :=
  PieceOK.rename h

theorem stock_kernel {H : List Wire} {P : Program}
    (h : PieceOK H StairOuterPlacement.kernelPlace P) : PieceOK H id (kernel P) :=
  PieceOK.rename h

theorem goodB_to_piece {P : Program} {f : Wire → Wire}
    (h : RawFits (fun q => StairPhysicalLayout.kbGoodF (f q)) P) : PieceOK physicalHoles f P := by
  apply pieceOK_of_good (fun _ h => h)
  intro w hw
  have h' := StairPhysicalLayout.good_of_goodB _ (StairPhysicalLayout.kbGoodF_goodB _ (h w hw))
  simpa only [recordArena_eq, oldHoles_eq, physicalHoles_eq_nat] using h'

theorem low_eq_fast (q : Wire) : StairSiteAvoidance.lowPlace q = k6sp_lowB q := by
  unfold StairSiteAvoidance.lowPlace k6sp_lowB
  rw [StairPlaceFast.kernelPlace_eqB, StairPlaceFast.hostSwap_eqB, StairPlaceFast.swap_eq_sw,
    ← StairPlaceFast.swB_eq]
  rfl

theorem phys_omits (f : Wire → Wire) (P : Program) (host : Wire)
    (h : RawFits (fun q => !(Nat.beq (f q) host)) P) : host ∉ wires (renameProgram f P) := by
  rw [renameProgram_support]
  rintro hm
  obtain ⟨q, hq, eq⟩ := Finset.mem_image.mp hm
  have test := h q hq
  simp [eq] at test

theorem low_eq (P : Program) : low P = renameProgram StairSiteAvoidance.lowPlace P := by
  unfold low kernel StairSchedule.fieldRename StairSchedule.parityRename StairSiteAvoidance.lowPlace
  simp only [renameProgram_comp]
  rfl

theorem add_flag_omission {P : Program} (h : PieceOK physicalHoles id P)
    (out : flag ∉ wires P) : PieceOK holes id P := by
  refine ⟨h.1, fun q used hit => ?_⟩
  rcases List.mem_cons.mp hit with eq | rest
  · exact out (eq ▸ used)
  · exact h.2 q used rest

theorem legal_from_fast (q : Wire) (ok : StairPhysicalLayout.kbGoodF q = true)
    (away : q ≠ flag) : Allowed q := by
  obtain ⟨arena, old, new⟩ := StairPhysicalLayout.good_of_goodB q
    (StairPhysicalLayout.kbGoodF_goodB q ok)
  refine ⟨?_, ?_, ?_⟩
  · rw [recordArena_eq]; exact arena
  · rw [oldHoles_eq]; exact old
  · rw [holes, physicalHoles_eq_nat]
    exact fun h => (List.mem_cons.mp h).elim away new

theorem legal_sign : Allowed sign := legal_from_fast _ (by decide +kernel) (by decide)
theorem legal_transition : Allowed transition := legal_from_fast _ (by decide +kernel) (by decide)
theorem legal_terminal : Allowed terminal := legal_from_fast _ (by decide +kernel) (by decide)

theorem move_width (a b : Wire) (ha : Allowed a) (hb : Allowed b) : PieceOK holes id (move a b) := by
  have sites : wires (move a b) ⊆ {a, b} := by simp [move, wires, Instr.wires, Finset.union_comm]
  have legal (q : Wire) (on : q ∈ wires (move a b)) : Allowed q := by
    rcases Finset.mem_insert.mp (sites on) with rfl | h
    · exact ha
    · exact (Finset.mem_singleton.mp h).symm ▸ hb
  exact ⟨fun q on => ⟨(legal q on).1, (legal q on).2.1⟩, fun q on => (legal q on).2.2⟩

theorem stock_from_scan {P : Program} {f g : Wire → Wire}
    (eq : ∀ q, f q = g q) (h : StairWireCheck.allSites (fun q => StairPhysicalLayout.kbGoodF (g q)) P = true) :
    PieceOK physicalHoles f P :=
  goodB_to_piece (fun q use => by
    change StairPhysicalLayout.kbGoodF (f q) = true
    rw [eq q]
    exact StairWireCheck.allSites_sound _ _ h q use)

theorem no_host_from_scan {P : Program} {f g : Wire → Wire} {host : Wire}
    (eq : ∀ q, f q = g q) (h : StairWireCheck.allSites (fun q => !(Nat.beq (g q) host)) P = true) :
    host ∉ wires (renameProgram f P) :=
  phys_omits f P host (fun q use => by
    change (!(Nat.beq (f q) host)) = true
    rw [eq q]
    exact StairWireCheck.allSites_sound _ _ h q use)

theorem kernel_large (q : Nat) (hq : 3000 ≤ q) : StairPlaceFast.kernelPlaceB q = 9815 := by
  have hsw : StairPlaceFast.swB 785 1813 q = q := by
    simp [StairPlaceFast.swB, cond_eq_ite, Nat.beq_eq, show q ≠ 785 by omega, show q ≠ 1813 by omega]
  have hlt : ¬ q - 16 < 2314 := by omega
  have high : 11 < q - 16 - 2400 := by omega
  have metaZero : StairPlaceFast.metaB (q - 16 - 2400) = 0 := by
    simp only [StairPlaceFast.metaB, cond_eq_ite, Nat.beq_eq]
    split_ifs <;> omega
  have pool : StairPlaceFast.pwB (q - 16) = 0 := by
    unfold StairPlaceFast.pwB
    rw [cond_eq_ite]
    simpa only [Nat.blt_eq, if_neg hlt] using metaZero
  unfold StairPlaceFast.kernelPlaceB
  rw [hsw, pool]
  decide +kernel

theorem tail_large (q : Nat) (hq : 3000 ≤ q) : StairPlaceFast.outerPlaceB q = 9815 := by
  have fixed : StairPlaceFast.fieldPlaceB q = q := by
    simp [StairPlaceFast.fieldPlaceB, StairPlaceFast.swB, cond_eq_ite, Nat.beq_eq,
      show q ≠ 1813 by omega, show q ≠ 1559 by omega, show q ≠ 2426 by omega,
      show q ≠ 1558 by omega, show q ≠ 2425 by omega, show q ≠ 527 by omega,
      show q ≠ 784 by omega, show q ≠ 16 by omega]
  unfold StairPlaceFast.outerPlaceB
  rw [fixed]
  exact kernel_large q hq

theorem low_large (q : Nat) (hq : 3000 ≤ q) : k6sp_lowB q = 9815 := by
  have fixed : StairPlaceFast.swB 1813 1559 (StairPlaceFast.swB 2426 1558
      (StairPlaceFast.swB 2425 527 q)) = q := by
    simp [StairPlaceFast.swB, cond_eq_ite, Nat.beq_eq,
      show q ≠ 1813 by omega, show q ≠ 1559 by omega, show q ≠ 2426 by omega,
      show q ≠ 1558 by omega, show q ≠ 2425 by omega, show q ≠ 527 by omega]
  unfold k6sp_lowB
  rw [fixed]
  exact kernel_large q hq

theorem raw_bound {P : Program} {f g : Wire → Wire}
    (eq : ∀ q, f q = g q) (large : ∀ q, 3000 ≤ q → g q = 9815)
    (stock : PieceOK physicalHoles f P) : ∀ q ∈ wires P, q < 3000 := by
  intro q used
  by_contra neg
  have bound : (3000 : Nat) ≤ q := Nat.le_of_not_lt (show ¬ (q : Nat) < 3000 from neg)
  have h := (stock.1 q used).2
  rw [eq q, large q bound] at h
  exact h (by rw [oldHoles_eq]; decide)

theorem no_sign_placed {P : Program} {f g : Wire → Wire}
    (eq : ∀ q, f q = g q) (large : ∀ q, 3000 ≤ q → g q = 9815)
    (stock : PieceOK physicalHoles f P) (raw : base 510 ∉ wires P)
    (unique : (List.range 3000).all (fun q => !(Nat.beq (g q) sign) || Nat.beq q (base 510)) = true) :
    sign ∉ wires (renameProgram f P) := by
  rw [renameProgram_support]
  rintro used
  obtain ⟨q, hq, same⟩ := Finset.mem_image.mp used
  have test := List.all_eq_true.mp unique q (List.mem_range.mpr (raw_bound eq large stock q hq))
  rw [eq q] at same
  exact raw ((by simpa [same, Nat.beq_eq] using test : q = base 510) ▸ hq)

theorem first_stock (d : Bool) : PieceOK physicalHoles StairSiteAvoidance.lowPlace
    (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf d) :=
  JointOdd1588.hostedFirstPacketOdd_pieceOK _ _ (fun _ h => h) d (WindowCallerCosts.oddFirstHalf_support d)

theorem first_omits_sign (d : Bool) : sign ∉ wires (firstPacket d) := by
  unfold firstPacket
  rw [low_eq]
  exact no_sign_placed low_eq_fast low_large (first_stock d) (CanonicalFirstFieldSupport.firstOddOmits d) (by decide +kernel)

theorem group84_omits_sign (d : Bool) : sign ∉ wires (tail (WindowFieldCosts.group84 d)) :=
  no_sign_placed StairPlaceFast.outerPlace_eqB tail_large (WindowSites.group84_ok d)
    (CanonicalFirstFieldSupport.group84_omits d) (by decide +kernel)

theorem first_held_width (d : Bool) : PieceOK holes id (held sign (firstPacket d)) :=
  held_support sign _ legal_sign (first_omits_sign d) (stock_low (first_stock d))

theorem group84_held_width (d : Bool) : PieceOK holes id
    (held sign (tail (WindowFieldCosts.group84 d))) :=
  held_support sign _ legal_sign (group84_omits_sign d) (stock_tail (WindowSites.group84_ok d))

theorem clear_stock : PieceOK physicalHoles id (low FourScratchWindow.clearProgram) :=
  stock_low (ok_of_all (fun _ h => h) scratchClear_all)
theorem unprefix_stock : PieceOK physicalHoles id (low FourScratchWindow.unprefix) :=
  stock_low (ok_of_all (fun _ h => h) scratchUnprefix_all)

theorem clear_held_width (host : Wire) (legal : Allowed host)
    (test : StairWireCheck.allSites (fun q => !(Nat.beq (k6sp_lowB q) host))
      FourScratchWindow.clearProgram = true) : PieceOK holes id (held host (low FourScratchWindow.clearProgram)) := by
  apply held_support host _ legal _ clear_stock
  rw [low_eq]
  exact no_host_from_scan low_eq_fast test

theorem unprefix_held_width (host : Wire) (legal : Allowed host)
    (test : StairWireCheck.allSites (fun q => !(Nat.beq (k6sp_lowB q) host))
      FourScratchWindow.unprefix = true) : PieceOK holes id (held host (low FourScratchWindow.unprefix)) := by
  apply held_support host _ legal _ unprefix_stock
  rw [low_eq]
  exact no_host_from_scan low_eq_fast test

theorem omission_append {P Q : Program} {w : Wire}
    (p : w ∉ wires P) (q : w ∉ wires Q) : w ∉ wires (P ++ Q) := by
  rw [wires_append, Finset.mem_union]
  exact fun hit => hit.elim p q

theorem divisionFirstStock_omits_sign : sign ∉ wires
    (firstPacket true ++ low FourScratchWindow.clearProgram ++ tail (WindowFieldCosts.group84 true)) := by
  have clear : sign ∉ wires (low FourScratchWindow.clearProgram) := by
    rw [low_eq]
    exact no_host_from_scan low_eq_fast (by decide +kernel)
  exact omission_append (omission_append (first_omits_sign true) clear) (group84_omits_sign true)

theorem multiplicationEndStock_omits_sign : sign ∉ wires
    (tail (WindowFieldCosts.group84 false) ++ low FourScratchWindow.unprefix ++ firstPacket false) := by
  have undo : sign ∉ wires (low FourScratchWindow.unprefix) := by
    rw [low_eq]
    exact no_host_from_scan low_eq_fast (by decide +kernel)
  exact omission_append (omission_append (group84_omits_sign false) undo) (first_omits_sign false)

theorem canonical_bracket_width : PieceOK holes id canonicalBracket := by
  unfold canonicalBracket
  apply add_flag_omission (stock_low (stock_from_scan low_eq_fast (by decide +kernel)))
  rw [low_eq]
  exact no_host_from_scan low_eq_fast (by decide +kernel)

def rowBudgets : List Nat := [87, 62, 47, 32, 22, 12]

theorem compact_bracket_width (b : Nat) (hb : b ∈ rowBudgets) : PieceOK holes id (compactBracket b) := by
  simp only [rowBudgets, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold compactBracket
    apply add_flag_omission (stock_tail (stock_from_scan StairPlaceFast.outerPlace_eqB (by decide +kernel)))
    exact no_host_from_scan StairPlaceFast.outerPlace_eqB (by decide +kernel)

theorem to_width (host : Wire) (legal : Allowed host) (b : Nat) (hb : b ∈ rowBudgets) :
    PieceOK holes id (toSign host b) :=
  (compact_bracket_width b hb).append (move_width _ _ legal legal_sign)

theorem from_width (host : Wire) (legal : Allowed host) (b : Nat) (hb : b ∈ rowBudgets) :
    PieceOK holes id (fromSign host b) :=
  (move_width _ _ legal_sign legal).append (compact_bracket_width b hb)

def groupAvoidB (q : Wire) : Bool := !(Nat.beq (StairPlaceFast.outerPlaceB q) sign)

theorem late_packet_cover : (List.range' 85 15).all (fun j =>
    (StairArchiveInactive.cover j).all (fun q => groupAvoidB (OB5.sig 511 (shifted (Placement5.pi j) q)))) = true := by
  decide +kernel
theorem late_role_cover : StairSchedule.exclusiveRoles.all groupAvoidB = true := by decide +kernel
theorem late_host_cover : budgets.all (fun b => (hosts b).all groupAvoidB) = true := by decide +kernel

theorem record_packet_avoids (d : Bool) (j : Nat) (lo : 85 ≤ j) (hi : j < 100) :
    RawFits groupAvoidB (renameProgram (OB5.sig 511) (Rolling1588.packet d j)) := by
  intro q used
  rw [renameProgram_support] at used
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp used
  rw [Rolling1588.packet, renameProgram_support] at hp
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
  exact List.all_eq_true.mp (List.all_eq_true.mp late_packet_cover j
    (List.mem_range'_1.mpr ⟨lo, by omega⟩)) r
    (StairArchiveInactive.cover_read j (Rolling1588.basePacket_readSites_support d j (by omega) hr))

theorem record_groups_avoid (d : Bool) (j n : Nat) (lo : 85 ≤ j) (hi : j + n ≤ 100) :
    RawFits groupAvoidB (renameProgram (OB5.sig 511) (Rolling1588.groups d j n)) := by
  induction n generalizing j with
  | zero => simp [RawFits, Rolling1588.groups, PacketSequence.program, renameProgram, wires]
  | succ n ih =>
    have front := record_packet_avoids d j lo (by omega)
    have rest := ih (j + 1) (by omega) (by omega)
    cases d
    · simpa only [Rolling1588.groups, PacketSequence.program, Bool.false_eq_true, if_false,
        Six505.rename_append] using fits_append rest front
    · simpa only [Rolling1588.groups, PacketSequence.program, if_true, Six505.rename_append] using
        fits_append front rest

theorem nominal_group_avoids (d : Bool) (depth j n : Nat) (hd : depth ≤ 44)
    (lo : 85 ≤ j) (hi : j + n ≤ 100) : RawFits groupAvoidB
      (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 d depth j n) := by
  intro q used
  have stock := OddFullPass.P1LifeLoan.hostedGroup_wires_sub
    OddFullPass.P1LifeLoan.hostPlan1542 d depth j n hd used
  change q ∈ wires (StairLoan.rebindMany (StairSchedule.exclusiveRoles.drop depth)
    (OddFullPass.P1LifeLoan.hostPlan1542.group d depth j n)
    (renameProgram (OB5.sig 511) (StairGroups.groups d depth j n))) at stock
  rcases StairWireCheck.rebindMany_support _ _ _ _ stock with host | role | old
  · change q ∈ (if depth = 44 then [] else hosts (OddFullPass.P1LifeLoan.budgetOfDeficit1542 depth)) at host
    split_ifs at host
    · simp at host
    · exact List.all_eq_true.mp (List.all_eq_true.mp late_host_cover _
        (OddFullPass.P1LifeLoan.budgetOfDeficit1542_mem _)) q host
  · exact List.all_eq_true.mp late_role_cover q (List.mem_of_mem_drop role)
  · have sub := StairLoanGroupSupport.rename_sub (OB5.sig 511) _ _
      (StairLoanGroupSupport.groups_sub d depth (by omega) j n)
    exact record_groups_avoid d j n lo hi q (sub old)

theorem group_width (d : Bool) (row : Row) (h : row ∈ rows) : PieceOK holes id (rowGroup d row) := by
  have data : row.deficit ≤ 44 ∧ 85 ≤ row.packet ∧ row.packet + row.count ≤ 100 ∧
      (row.deficit, row.packet, row.count) ∈ ([(14, 85, 5), (23, 90, 3), (31, 93, 3),
        (37, 96, 2), (42, 98, 2), (44, 100, 2)] : List (Nat × Nat × Nat)) := by
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨depth, lo, hi, schedule⟩ := data
  have stock := hostedGroup1542_ok d row.deficit row.packet row.count schedule
  have awayFromHost := nominal_group_avoids d row.deficit row.packet row.count depth lo hi
  apply held_support sign _ legal_sign _ (stock_tail stock)
  apply phys_omits StairOuterPlacement.outerPlace _ sign
  intro w hw
  change (!(Nat.beq (StairOuterPlacement.outerPlace w) sign)) = true
  rw [StairPlaceFast.outerPlace_eqB]
  exact awayFromHost w hw

def tailAvoidB (holder q : Wire) : Bool := !(Nat.beq (StairPlaceFast.outerPlaceB q) holder)

theorem held_tail_from {P : Program} {host : Wire} (legal : Allowed host)
    (stock : PieceOK physicalHoles StairOuterPlacement.outerPlace P)
    (awayFromHost : RawFits (tailAvoidB host) P) : PieceOK holes id (held host (tail P)) := by
  apply held_support host _ legal _ (stock_tail stock)
  apply phys_omits StairOuterPlacement.outerPlace _ host
  intro q used
  change (!(Nat.beq (StairOuterPlacement.outerPlace q) host)) = true
  rw [StairPlaceFast.outerPlace_eqB]
  exact awayFromHost q used

theorem transition_pool : budgets.all (fun b => (rowSitesL b).all (tailAvoidB transition)) = true := by
  decide +kernel

theorem transition_pool_used {B : Nat} {P : Program} (hb : B ∈ budgets)
    (used : ∀ q ∈ wires P, q ∈ rowSitesL B) : RawFits (tailAvoidB transition) P :=
  fun q h => List.all_eq_true.mp (List.all_eq_true.mp transition_pool B hb) q (used q h)

theorem forward_raw_omits (B N : Nat) (hb : B ∈ budgets) (hn : N ∈ budgets)
    (e : endFor B = startFor N)
    (hpack : ∀ q ∈ wires (renameProgram (OB5.sig (endFor B))
      (Rolling1588.Integer.packFirst base true (endFor B))), q ∈ rowSitesL B) :
    RawFits (tailAvoidB transition) (StairSchedule.forwardSegment checkpointPrimitives B N (startFor B) (endFor B)) := by
  have orient : ∀ q ∈ wires (StairV3Primitives.orientF (endFor B)), q ∈ rowSitesL N := by
    rw [e]
    exact fun q hq => orientV3_rows N hn q
      (StairField2V3End.orientF_wires_sub N (StairField2V3End.endFacts N hn).2.1 hq)
  unfold StairSchedule.forwardSegment
  refine fits_append (fits_append (fits_append (fits_append (fits_append ?_ ?_) ?_) ?_) ?_) ?_
  · exact transition_pool_used hb (unpack_rows B hb)
  · exact transition_pool_used hb (tickForward_rows B hb)
  · exact transition_pool_used hb (middleForward_rows B hb)
  · exact transition_pool_used hn orient
  · exact transition_pool_used hb hpack
  · exact transition_pool_used hn (pack_rows N hn)

theorem reverse_raw_omits (B N : Nat) (hb : B ∈ budgets) (hn : N ∈ budgets)
    (e : endFor B = startFor N) (hre : reverseEnd B = endFor B)
    (hunpack : ∀ q ∈ wires (renameProgram (OB5.sig (endFor B))
      (Rolling1588.unpackAtTick true (endFor B))), q ∈ rowSitesL B) :
    RawFits (tailAvoidB transition) (StairSchedule.reverseSegment checkpointPrimitives B N (startFor B) (endFor B)) := by
  have orient := orientV3_rows N hn
  rw [← e] at orient
  have mid := middleReverseFix_rows B hb
  rw [hre] at mid
  unfold StairSchedule.reverseSegment
  exact fits_append (fits_append (fits_append (fits_append (fits_append
    (transition_pool_used hn (unpack_rows N hn)) (transition_pool_used hb hunpack))
    (transition_pool_used hn orient)) (transition_pool_used hb mid))
    (transition_pool_used hb (tickReverse_rows B hb))) (transition_pool_used hb (pack_rows B hb))

theorem fwd_piece (B N : Nat) (hb : B ∈ budgets) (hn : N ∈ budgets)
    (e : endFor B = startFor N)
    (hpack : ∀ q ∈ wires (renameProgram (OB5.sig (endFor B))
      (Rolling1588.Integer.packFirst base true (endFor B))), q ∈ rowSitesL B) : PieceOK holes id
      (held transition (tail (StairSchedule.forwardSegment checkpointPrimitives B N (startFor B) (startFor N)))) := by
  rw [← e]
  exact held_tail_from legal_transition
    (forwardSegment_ok (fun _ h => h) B N hb hn e hpack)
    (forward_raw_omits B N hb hn e hpack)

theorem rev_piece (B N : Nat) (hb : B ∈ budgets) (hn : N ∈ budgets)
    (e : endFor B = startFor N) (hre : reverseEnd B = endFor B)
    (hunpack : ∀ q ∈ wires (renameProgram (OB5.sig (endFor B))
      (Rolling1588.unpackAtTick true (endFor B))), q ∈ rowSitesL B) : PieceOK holes id
      (held transition (tail (StairSchedule.reverseSegment checkpointPrimitives B N (startFor B) (startFor N)))) := by
  rw [← e]
  exact held_tail_from legal_transition
    (reverseSegment_ok (fun _ h => h) B N hb hn e hre hunpack)
    (reverse_raw_omits B N hb hn e hre hunpack)

theorem row_budget_pair (row : Row) (mem : row ∈ rows) :
    row.previous ∈ rowBudgets ∧ row.next ∈ rowBudgets := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;> decide

theorem division_row_width (row : Row) (mem : row ∈ rows) : PieceOK holes id (divideRow row) := by
  have budget := row_budget_pair row mem
  have segment : PieceOK holes id (held transition (tail (StairSchedule.forwardSegment checkpointPrimitives
    row.previous row.next (startFor row.previous) (startFor row.next)))) := by
    have h := packEnd_rows
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact fwd_piece _ _ (by decide) (by decide) rfl h.1
    · exact fwd_piece _ _ (by decide) (by decide) rfl h.2.1
    · exact fwd_piece _ _ (by decide) (by decide) rfl h.2.2.1
    · exact fwd_piece _ _ (by decide) (by decide) rfl h.2.2.2.1
    · exact fwd_piece _ _ (by decide) (by decide) rfl h.2.2.2.2
  exact (((from_width _ legal_transition _ budget.1).append segment).append
    (to_width _ legal_transition _ budget.2)).append (group_width true row mem)

theorem multiplication_row_width (row : Row) (mem : row ∈ rows) : PieceOK holes id (multiplyRow row) := by
  have budget := row_budget_pair row mem
  have segment : PieceOK holes id (held transition (tail (StairSchedule.reverseSegment checkpointPrimitives
    row.previous row.next (startFor row.previous) (startFor row.next)))) := by
    have h := unpackEnd_rows
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact rev_piece _ _ (by decide) (by decide) rfl rfl h.1
    · exact rev_piece _ _ (by decide) (by decide) rfl rfl h.2.1
    · exact rev_piece _ _ (by decide) (by decide) rfl rfl h.2.2.1
    · exact rev_piece _ _ (by decide) (by decide) rfl rfl h.2.2.2.1
    · exact rev_piece _ _ (by decide) (by decide) rfl rfl h.2.2.2.2
  exact (((group_width false row mem).append (from_width _ legal_transition _ budget.2)).append
    segment).append (to_width _ legal_transition _ budget.1)

theorem flat_width {α : Type} {xs : List α} (piece : α → Program)
    (h : ∀ x ∈ xs, PieceOK holes id (piece x)) : PieceOK holes id (xs.flatMap piece) := by
  induction xs with
  | nil => exact pieceOK_nil _ _
  | cons x rest ih =>
    rw [List.flatMap_cons]
    exact (h x (by simp)).append (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem terminal_pool : (rowSitesL 12).all (tailAvoidB terminal) = true := by decide +kernel

theorem terminal_pool_used {P : Program}
    (cover : ∀ q ∈ wires P, q ∈ rowSitesL 12) : RawFits (tailAvoidB terminal) P :=
  fun q used => List.all_eq_true.mp terminal_pool q (cover q used)

theorem forward_last_width : PieceOK holes id
    (held terminal (tail (StairSchedule.forwardLast checkpointPrimitives))) := by
  apply held_tail_from legal_terminal (forwardLast_ok (fun _ h => h))
  unfold StairSchedule.forwardLast
  have last : RawFits (tailAvoidB terminal) checkpointPrimitives.forwardTerminal := by
    intro q used
    exact List.all_eq_true.mp (by decide +kernel : StairTerminalV3.forwardSites.all (tailAvoidB terminal) = true)
      q (List.mem_toFinset.mp (StairTerminalV3.forwardTerminalV3_wires used))
  exact fits_append (fits_append (fits_append (terminal_pool_used (unpack_rows 12 budget12))
    (terminal_pool_used (tickForward_rows 12 budget12)))
    (terminal_pool_used (middleForward_rows 12 budget12))) last

theorem reverse_last_width : PieceOK holes id
    (held terminal (tail (StairSchedule.reverseLast checkpointPrimitives))) := by
  apply held_tail_from legal_terminal (reverseLast_ok (fun _ h => h))
  unfold StairSchedule.reverseLast
  have last : RawFits (tailAvoidB terminal) checkpointPrimitives.reverseTerminal := by
    intro q used
    exact List.all_eq_true.mp (by decide +kernel : StairTerminalV3.reverseSites.all (tailAvoidB terminal) = true)
      q (List.mem_toFinset.mp (StairTerminalV3.reverseTerminalV3_wires used))
  exact fits_append (fits_append (fits_append last
    (terminal_pool_used (middleReverseFix_rows 12 budget12)))
    (terminal_pool_used (tickReverse_rows 12 budget12))) (terminal_pool_used (pack_rows 12 budget12))

theorem opening_width : PieceOK holes id (held terminal openTerminal) := by
  apply held_support terminal _ legal_terminal
  · unfold openTerminal kernel
    exact no_host_from_scan StairPlaceFast.kernelPlace_eqB (by decide +kernel)
  · unfold openTerminal
    rw [WindowPhysical.setup_eqNC]
    exact stock_kernel ((ok_of_all (fun _ h => h) paritySetup_all).append (ok_of_all (fun _ h => h) hostedX_all))

theorem closing_width : PieceOK holes id (held terminal closeDivision) := by
  apply held_support terminal _ legal_terminal
  · unfold closeDivision kernel
    exact no_host_from_scan StairPlaceFast.kernelPlace_eqB (by decide +kernel)
  · unfold closeDivision
    rw [WindowPhysical.setup_eqNC]
    exact stock_kernel ((ok_of_all (fun _ h => h) hostedX_all).append (ok_of_all (fun _ h => h) paritySetup_all))

theorem held_append (host : Wire) (p q : Program) :
    held host (p ++ q) = held host p ++ held host q := by
  unfold held
  exact Six505.rename_append _ _ _

theorem terminal_mask_sound :
    (List.range 3000).all (fun q => !(terminalWire false q) ||
      (StairPhysicalLayout.kbGoodF (StairPlaceFast.outerPlaceB q) && tailAvoidB terminal q)) = true := by
  decide +kernel

theorem terminal_tests_sound (q : Wire) (checked : terminalWire false q = true) :
    StairPhysicalLayout.kbGoodF (StairPlaceFast.outerPlaceB q) = true ∧ tailAvoidB terminal q = true :=
  Bool.and_eq_true_iff.mp (terminal_wire_implies terminal_mask_sound checked)

theorem from_terminal_check {P : Program}
    (chk : StairWireCheck.allSites (terminalWire false) P = true) : PieceOK holes id (held terminal (tail P)) := by
  have tests (q : Wire) (h : q ∈ wires P) :=
    terminal_tests_sound q (StairWireCheck.allSites_sound _ _ chk q h)
  refine held_tail_from legal_terminal ?_ (fun q h => (tests q h).2)
  apply goodB_to_piece
  intro q h
  change StairPhysicalLayout.kbGoodF (StairOuterPlacement.outerPlace q) = true
  rw [StairPlaceFast.outerPlace_eqB]
  exact (tests q h).1

theorem packet_held_width (d : Bool) (j : Nat) (h : j = 100 ∨ j = 101) :
    PieceOK holes id (held terminal (tail (renameProgram (OB5.sig 511) (packet45 false d j)))) :=
  from_terminal_check (candidate_packet_scan d j h)

theorem terminal_group_width (d : Bool) : PieceOK holes id (held terminal (tail (terminal45 false d))) := by
  have a := packet_held_width d 100 (Or.inl rfl)
  have b := packet_held_width d 101 (Or.inr rfl)
  unfold terminal45 tail
  cases d
  · simp only [PacketSequence.program, Bool.false_eq_true, if_false, List.nil_append,
      Six505.rename_append, held_append]
    exact b.append a
  · simp only [PacketSequence.program, if_true, List.append_nil,
      Six505.rename_append, held_append]
    exact a.append b

theorem endpoint_held_width (d : Bool) : PieceOK holes id (held terminal (tail (endpoint45 d))) :=
  from_terminal_check (candidate_endpoint_scan d)

theorem with_terminal_width (P Q : Program)
    (hP : PieceOK holes id (held terminal (tail P)))
    (hQ : PieceOK holes id (held terminal (tail Q))) :
    PieceOK holes id (held terminal (withTerminal (P ++ Q))) := by
  unfold withTerminal
  simp only [tail, Six505.rename_append, held_append]
  exact ((clear_held_width _ legal_terminal (by decide +kernel)).append (hP.append hQ)).append
    (unprefix_held_width _ legal_terminal (by decide +kernel))

/-- The entire selected division interval omits the point flag and the 44 release holes. -/
theorem divWidth : PieceOK holes id divisionField := by
  have front : PieceOK holes id (held sign (firstPacket true ++ low FourScratchWindow.clearProgram ++
      tail (WindowFieldCosts.group84 true))) := by
    simp only [held_append]
    exact ((first_held_width true).append (clear_held_width _ legal_sign (by decide +kernel))).append
      (group84_held_width true)
  have last : PieceOK holes id (held terminal (tail (StairSchedule.forwardLast checkpointPrimitives) ++
      low FourScratchWindow.unprefix ++ openTerminal ++ withTerminal (terminal45 false true ++ endpoint45 true) ++
      closeDivision)) := by
    simp only [held_append]
    exact (((forward_last_width.append (unprefix_held_width _ legal_terminal (by decide +kernel))).append
      opening_width).append (with_terminal_width _ _ (terminal_group_width true) (endpoint_held_width true))).append
      closing_width
  unfold divisionField
  exact (((((canonical_bracket_width.append (move_width _ _ outer_allowed legal_sign)).append front).append
    (flat_width _ division_row_width)).append (from_width _ legal_terminal 12 (by decide))).append last).append
    (move_width _ _ legal_terminal outer_allowed)

/-- The entire selected multiplication interval omits the point flag and the 44 release holes. -/
theorem mulWidth : PieceOK holes id multiplicationField := by
  have front : PieceOK holes id (held terminal (openTerminal ++
      withTerminal (endpoint45 false ++ terminal45 false false) ++ openTerminal ++
      low FourScratchWindow.clearProgram ++ tail (StairSchedule.reverseLast checkpointPrimitives))) := by
    simp only [held_append]
    exact (((opening_width.append (with_terminal_width _ _ (endpoint_held_width false)
      (terminal_group_width false))).append opening_width).append (clear_held_width _ legal_terminal (by decide +kernel))).append
      reverse_last_width
  have last : PieceOK holes id (held sign
      (tail (WindowFieldCosts.group84 false) ++ low FourScratchWindow.unprefix ++ firstPacket false)) := by
    simp only [held_append]
    exact ((group84_held_width false).append (unprefix_held_width _ legal_sign (by decide +kernel))).append
      (first_held_width false)
  unfold multiplicationField
  exact ((((((move_width _ _ outer_allowed legal_terminal).append front).append
    (to_width _ legal_terminal 12 (by decide))).append
    (flat_width _ (fun j hj => multiplication_row_width j (List.mem_reverse.mp hj)))).append last).append
    (move_width _ _ legal_sign outer_allowed)).append canonical_bracket_width

end FieldWidth1541

end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic RecordedQuantum MappedCompressed Secp256k1 BalancedField BalancedCircuit
open StairPacket StairConcreteAssembly StairPhysicalLayout StairRestSupport StairPhysicalV3

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem appendGate {P Q : Program} (p : GatePhysical P) (q : GatePhysical Q) :
    GatePhysical (P ++ Q) :=
  (gatePhysical_append P Q).mpr ⟨p, q⟩

theorem kernelGate {P : Program} (hp : Sound P) : GatePhysical (kernel P) := by
  have h := gatePhysical_rename StairSiteAvoidance.UG StairSquareSites.UG_inj _
    (StairPhysicalV3.rest_physical P hp)
  simpa only [renameProgram_comp] using h

theorem lowGate {P : Program} (hp : Sound P) : GatePhysical (low P) :=
  kernelGate (sound_fieldRename hp)

theorem tailGate {P : Program} (hp : Sound P) : GatePhysical (tail P) := by
  have h := kernelGate (sound_fieldRename (sound_borrow hp))
  simpa only [kernel, StairSchedule.fieldRename, StairSchedule.parityRename,
    renameProgram_comp] using h

theorem heldGate {P : Program} (host : Wire) (hp : GatePhysical P) :
    GatePhysical (held host P) :=
  gatePhysical_rename _ (Equiv.swap flag host).injective _ hp

theorem moveGate {src dst : Wire} (neq : src ≠ dst) : GatePhysical (move src dst) := by
  simp [move, GatePhysical, PhysicalInstr, ProperGate, neq, Ne.symm neq]

theorem finiteSound (P : Program) (proper : P.all CodecBitSliceVerify.physicalCheck = true)
    (domain : goodCheck P = true) : Sound P :=
  ⟨CodecBitSliceVerify.physical_of_check P proper, good_of_check P domain⟩

theorem firstGate (d : Bool) : GatePhysical (firstPacket d) := by
  apply lowGate
  unfold JointOdd1588.hostedFirstPacketOdd
  apply sound_rebindMany _ _ exclusiveRoles_indom (hostSlots_v3.firstPacket d)
  refine ⟨JointOdd1588.placedFirstPacketOdd_physical _ _ (WindowCallerCosts.oddFirstHalf_physical d), ?_⟩
  intro q hq
  have hsup := StairWireCheck.allSites_sound StairWireCheck.fpSup _
    (JointOdd1588.placedFirstPacketOdd_passSup WindowCallerCosts.oddFirstHalf d
      (WindowCallerCosts.oddFirstHalf_support d)) q hq
  rcases WindowCallerCosts.fpSup_bounds q hsup with h | rfl
  · exact Or.inl h
  · exact Or.inr (by decide)

theorem caller_inDom {q : Wire} (h : q ∈ StairSemanticFinal.callerDomain) : InDom q := by
  rw [StairSemanticFinal.callerDomain, List.mem_toFinset, List.mem_map] at h
  obtain ⟨i, hi, rfl⟩ := h
  simp only [StairSemanticFinal.callerIndices, List.mem_append, List.mem_range'_1,
    List.mem_cons, List.not_mem_nil, or_false] at hi
  unfold InDom InDomN MappedCompressed.base
  rcases hi with h | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨by omega, by omega⟩
  all_goals exact Or.inr (by decide)

theorem rowGroupGate (d : Bool) (r : Row) (hr : r ∈ rows) :
    GatePhysical (rowGroup d r) := by
  have hd : r.deficit ≤ 44 := by
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  have hc : r.packet + r.count ≤ 102 := by
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  exact heldGate sign (tailGate
    ⟨OddFullPass.P1LifeLoan.hostedGroup_physical _ d _ _ _ hc,
      fun _ h => caller_inDom (OddFullPass.P1LifeLoan.hostedGroup_wires_sub_1542 d _ _ _ hd hc h)⟩)

def primitiveSound : PrimitiveSlots checkpointPrimitives :=
  primitiveSlots_v3 primitiveChecks

theorem forwardGate (r : Row) (hr : r ∈ rows) :
    GatePhysical (tail (StairSchedule.forwardSegment checkpointPrimitives
      r.previous r.next (startFor r.previous) (startFor r.next))) := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    exact tailGate (sound_forwardSegment primitiveSound _ _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem reverseGate (r : Row) (hr : r ∈ rows) :
    GatePhysical (tail (StairSchedule.reverseSegment checkpointPrimitives
      r.previous r.next (startFor r.previous) (startFor r.next))) := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    exact tailGate (sound_reverseSegment primitiveSound _ _ _ _
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem canonicalGate : GatePhysical canonicalBracket := by
  apply lowGate
  exact finiteSound _ (by decide +kernel) (by decide +kernel)

theorem compactPrefixSound :
    Sound (renameProgram compactPort FourScratchPrefix.invV ++
      xorSign ([0, 1, 2, 3, 4, 6, 7, 8].map compactPort) ++
      renameProgram compactPort FourScratchPrefix.clearV) :=
  finiteSound _ (by decide +kernel) (by decide +kernel)

theorem pastSignSound (b : Nat) (hb : b ∈ [87, 62, 47, 32, 22, 12]) :
    Sound (xorSign (pastPayload b)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact finiteSound _ (by decide +kernel) (by decide +kernel)

theorem compactGate (b : Nat) (hb : b ∈ [87, 62, 47, 32, 22, 12]) :
    GatePhysical (compactBracket b) :=
  tailGate (sound_append compactPrefixSound (pastSignSound b hb))

theorem physicalRowBudgets (r : Row) (hr : r ∈ rows) :
    r.previous ∈ [87, 62, 47, 32, 22, 12] ∧ r.next ∈ [87, 62, 47, 32, 22, 12] := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

theorem toSignGate (src : Wire) (b : Nat) (hs : src ≠ sign)
    (hb : b ∈ [87, 62, 47, 32, 22, 12]) : GatePhysical (toSign src b) :=
  appendGate (compactGate b hb) (moveGate hs)

theorem fromSignGate (dst : Wire) (b : Nat) (ht : sign ≠ dst)
    (hb : b ∈ [87, 62, 47, 32, 22, 12]) : GatePhysical (fromSign dst b) :=
  appendGate (moveGate ht) (compactGate b hb)

theorem flatMapGate {α : Type} (xs : List α) (f : α → Program)
    (hx : ∀ x ∈ xs, GatePhysical (f x)) : GatePhysical (xs.flatMap f) := by
  induction xs with
  | nil => simp [GatePhysical]
  | cons x xs ih =>
    exact appendGate (hx x List.mem_cons_self)
      (ih (fun y hy => hx y (List.mem_cons_of_mem x hy)))

theorem divideRowsGate : GatePhysical (rows.flatMap divideRow) := by
  apply flatMapGate
  intro r hr
  obtain ⟨hprev, hnext⟩ := physicalRowBudgets r hr
  exact appendGate (appendGate (appendGate (fromSignGate transition _ (by decide) hprev)
    (heldGate transition (forwardGate r hr))) (toSignGate transition _ (by decide) hnext))
    (rowGroupGate true r hr)

theorem multiplyRowsGate : GatePhysical (rows.reverse.flatMap multiplyRow) := by
  apply flatMapGate
  intro r hr
  have hr := List.mem_reverse.mp hr
  obtain ⟨hprev, hnext⟩ := physicalRowBudgets r hr
  exact appendGate (appendGate (appendGate (rowGroupGate false r hr)
    (fromSignGate transition _ (by decide) hnext))
    (heldGate transition (reverseGate r hr))) (toSignGate transition _ (by decide) hprev)

theorem setupGate : GatePhysical openTerminal := by
  unfold openTerminal
  rw [WindowPhysical.setup_eqNC]
  exact kernelGate (sound_append sound_paritySetup sound_hostedX)

theorem closeGate : GatePhysical closeDivision := by
  unfold closeDivision
  rw [WindowPhysical.setup_eqNC]
  exact kernelGate (sound_append sound_hostedX sound_paritySetup)

section TerminalLegality

open OddFullPass.P1LifeLoan (half760OddLoan forwardLoan inverseLoan)

theorem literalShortGate (d : Bool) :
    GatePhysical (literalShort (Q6EndpointCell.ports base (base 2409))
      (if d then h.toNat else encodeWord 255 (-h))) := by
  apply CodecBitSliceVerify.physical_of_check
  cases d <;> decide +kernel

theorem halfGate (d : Bool) : GatePhysical (half45 false d) := by
  let L := Q6EndpointCell.ports base (base 2409)
  have old := OddFullPass.P1LifeLoan.half760OddLoan_physical 45 d
  have short : GatePhysical (Q6LifetimeResearch.move (base 760) L.rmsb
      (literalShort L (if d then h.toNat else encodeWord 255 (-h)))) :=
    gatePhysical_rename _ (Equiv.swap (base 760) L.rmsb).injective _ (literalShortGate d)
  cases d <;> simp only [half45, half760OddLoan, forwardLoan, inverseLoan, Bool.false_eq_true,
    if_false, if_true, List.append_assoc, gatePhysical_append] at old ⊢
  · exact ⟨old.1, old.2.1, short, old.2.2.2⟩
  · obtain ⟨sign1, seed, raw, prep, rot, fold, signPrep, flip, prepCmp, exp, cmp, revExp, revCmp,
      _, revSignPrep, sign2⟩ := old
    exact ⟨sign1, seed, raw, prep, rot, fold, signPrep, flip, prepCmp, exp, cmp, revExp, revCmp,
      short, revSignPrep, sign2⟩

theorem halfSound (d : Bool) : Sound (half45 false d) := by
  refine ⟨halfGate d, good_of_check _ ?_⟩
  cases d <;> decide +kernel

theorem cellSound (d : Bool) (j a : Nat) (hj : j < 102) (ha : a < 5)
    (old : Sound (StairGroups.cell d 45 j a 2)) : Sound (cell45 false d j a) := by
  have hg : InDom (Rolling1588.g j a) := by
    simp only [Rolling1588.g]
    exact indom_base _ (by omega)
  have hc : InDom (Rolling1588.packetCarry j) := by
    simp only [Rolling1588.packetCarry]
    exact indom_base _ (by omega)
  have hs : InDom (Rolling1588.s j 2) := by
    simp only [Rolling1588.s]
    exact indom_base _ (by omega)
  have gf : Rolling1588.g j a ≠ base 2409 := HostOB5.host_ne _ _ (by omega)
  let swap := Equiv.swap (base 719) (Rolling1588.s j 2)
  have half : Sound (renameProgram swap (half45 false d)) :=
    sound_rename swap swap.injective (indom_swap _ _ (by decide) hs) (halfSound d)
  have work : Sound (ControlLoan1589.loanWindow (Rolling1588.g j a) (base 2409)
      (Rolling1588.packetCarry j) (renameProgram swap (half45 false d))) :=
    ⟨ControlLoan1589.loanWindow_physical _ _ _ _ gf half.physical,
      good_loanWindow _ _ _ hg (by decide) hc half.good⟩
  cases d <;> simp only [cell45, StairGroups.cell, Bool.false_eq_true, if_false, if_true,
    WindowPhysical.app] at old ⊢
  · exact ⟨old.1, work⟩
  · exact ⟨work, old.2⟩

theorem packetSound (d : Bool) (j : Nat) (lo : 1 ≤ j) (hi : j < 102) :
    Sound (packet45 false d j) := by
  have old : Sound (StairGroups.basePacket d 45 j) :=
    ⟨loanBasePacket_physical d 45 j hi,
      good_stair_basePacket StairOpenWiring.half760 d 45 j (by decide) lo (by omega)⟩
  unfold packet45
  apply sound_rename _ (shifted (Placement5.pi j)).injective (indom_shifted_pi j hi)
  cases d <;> simp only [StairGroups.basePacket, Bool.false_eq_true, if_false, if_true,
    WindowPhysical.app] at old ⊢
  · exact ⟨⟨old.1.1, ⟨⟨⟨⟨⟨⟨cellSound false j 4 hi (by decide) old.1.2.1.1.1.1.1.1,
      old.1.2.1.1.1.1.1.2⟩, cellSound false j 3 hi (by decide) old.1.2.1.1.1.1.2⟩,
      cellSound false j 4 hi (by decide) old.1.2.1.1.1.2⟩, old.1.2.1.1.2⟩,
      cellSound false j 4 hi (by decide) old.1.2.1.2⟩,
      cellSound false j 3 hi (by decide) old.1.2.2⟩⟩, old.2⟩
  · exact ⟨⟨old.1.1, ⟨⟨⟨⟨⟨⟨cellSound true j 3 hi (by decide) old.1.2.1.1.1.1.1.1,
      cellSound true j 4 hi (by decide) old.1.2.1.1.1.1.1.2⟩, old.1.2.1.1.1.1.2⟩,
      cellSound true j 4 hi (by decide) old.1.2.1.1.1.2⟩,
      cellSound true j 3 hi (by decide) old.1.2.1.1.2⟩, old.1.2.1.2⟩,
      cellSound true j 4 hi (by decide) old.1.2.2⟩⟩, old.2⟩

theorem terminalSound (d : Bool) : Sound (terminal45 false d) := by
  unfold terminal45
  apply sound_sig 511 (by decide)
  have head := packetSound d 100 (by decide) (by decide)
  have last := packetSound d 101 (by decide) (by decide)
  cases d <;> simp only [PacketSequence.program, Bool.false_eq_true, if_false, if_true,
    List.append_nil, List.nil_append, WindowPhysical.app]
  · exact ⟨last, head⟩
  · exact ⟨head, last⟩

open OddFullPass.CompareDecoderOdd in
theorem endDivGate : GatePhysical endDiv45 := by
  have flat := CodecBitSliceVerify.physical_of_check k5FlatOdd k5FlatOdd_facts.2.2.2
  unfold endDiv45
  apply CompareDecoder.BoundaryLoan.k5Wrap_physical
  simp only [k5FlatOdd, gatePhysical_append] at flat
  exact appendGate (appendGate flat.1.1 (StairLoan.rebindMany_physical _ _ _ flat.1.2)) flat.2

theorem endMulGate : GatePhysical endMul45 := by
  let L := Q6EndpointCell.ports base (base 2409)
  let roles := StairEndpointLoan44.roles44 ++ [base 696]
  let bits := mappedConstant (some L.parity) 256 p
  have old := OddFullPass.InverseTailCOdd.endPacket760OddLoan44_physical
  unfold OddFullPass.InverseTailCOdd.endPacket760OddLoan44 at old
  have loan := unrename_physical _ _ (unrename_physical _ _ old)
  simp only [ControlLoan1589.loanWindow, gatePhysical_append] at loan
  have padded := unrename_physical _ _ loan.1.2
  simp only [OddFullPass.InverseTailCOdd.paddedOddLoan44, OddFullPass.InverseTailCOdd.halfOddLoan44,
    OddFullPass.InverseTailCOdd.tailBorrowedOddLoan44, gatePhysical_append] at padded
  have body := unrename_physical _ _ padded.1.1.2
  simp only [OddFullPass.InverseTailCOdd.tailProgramOddLoan44, gatePhysical_append] at body
  have rebase : GatePhysical (signComplement L.ymsb L.r) :=
    gp_left (gp_left body.1.2)
  have core : GatePhysical (StairLoan.mappedSubLoan 45 roles bits L.r (L.carry.take 255) L.one) := by
    apply StairLoanSupport.mappedSubLoan_physical_of_zero
    apply CodecBitSliceVerify.physical_of_check
    decide +kernel
  unfold endMul45
  apply gatePhysical_rename _ (Equiv.swap (base 760) (base 717)).injective
  apply gatePhysical_rename _ (shifted Placement5.pi0).injective
  apply ControlLoan1589.loanWindow_physical _ _ _ _ (by decide)
  exact appendGate (appendGate (appendGate padded.1.1.1
    (gatePhysical_rename _ (InverseTailC.borrowSwap L).injective _
      (appendGate (appendGate (appendGate body.1.1.1 body.1.1.2)
        (appendGate (appendGate rebase core) rebase)) body.2))) padded.1.2) padded.2

theorem endpointSound (d : Bool) : Sound (endpoint45 d) := by
  cases d
  · exact sound_append sound_copyN (sound_sig 511 (by decide)
      ⟨endMulGate, good_of_check _ (by decide +kernel)⟩)
  · exact sound_append (sound_sig 511 (by decide)
      ⟨endDivGate, good_of_check _ (by decide +kernel)⟩) sound_copyN

end TerminalLegality

theorem withTerminalGate {P : Program} (h : Sound P) : GatePhysical (withTerminal P) :=
  appendGate (appendGate (lowGate sound_clearProgram) (tailGate h)) (lowGate sound_unprefix)

theorem divPhysical : GatePhysical divisionField := by
  have first : GatePhysical
      (firstPacket true ++ low FourScratchWindow.clearProgram ++ tail (WindowFieldCosts.group84 true)) :=
    appendGate (appendGate (firstGate true) (lowGate sound_clearProgram))
      (tailGate (WindowPhysical.group84_ok true))
  have last : GatePhysical
      (tail (StairSchedule.forwardLast checkpointPrimitives) ++ low FourScratchWindow.unprefix ++
        openTerminal ++ withTerminal (terminal45 false true ++ endpoint45 true) ++ closeDivision) :=
    appendGate (appendGate (appendGate (appendGate (tailGate (sound_forwardLast primitiveSound))
      (lowGate sound_unprefix)) setupGate)
      (withTerminalGate (sound_append (terminalSound true) (endpointSound true)))) closeGate
  simp only [divisionField, gatePhysical_append]
  exact ⟨⟨⟨⟨⟨⟨canonicalGate, moveGate (by decide)⟩, heldGate sign first⟩, divideRowsGate⟩,
    fromSignGate terminal 12 (by decide) (by decide)⟩, heldGate terminal last⟩, moveGate (by decide)⟩

theorem mulPhysical : GatePhysical multiplicationField := by
  have first : GatePhysical
      (openTerminal ++ withTerminal (endpoint45 false ++ terminal45 false false) ++ openTerminal ++
        low FourScratchWindow.clearProgram ++ tail (StairSchedule.reverseLast checkpointPrimitives)) :=
    appendGate (appendGate (appendGate (appendGate setupGate
      (withTerminalGate (sound_append (endpointSound false) (terminalSound false)))) setupGate)
      (lowGate sound_clearProgram)) (tailGate (sound_reverseLast primitiveSound))
  have last : GatePhysical
      (tail (WindowFieldCosts.group84 false) ++ low FourScratchWindow.unprefix ++ firstPacket false) :=
    appendGate (appendGate (tailGate (WindowPhysical.group84_ok false)) (lowGate sound_unprefix))
      (firstGate false)
  simp only [multiplicationField, gatePhysical_append]
  exact ⟨⟨⟨⟨⟨⟨moveGate (by decide), heldGate terminal first⟩,
    toSignGate terminal 12 (by decide) (by decide)⟩, multiplyRowsGate⟩, heldGate sign last⟩,
    moveGate (by decide)⟩, canonicalGate⟩

end ECDSAAdd.Entrant.Point1541

namespace ECDSAAdd.Entrant.WidthReverse21Transport

open ECDSAAdd Arithmetic MappedCompressed Challenge
open StairPacket StairPacket.Shadow20.MergeCut StairOuterPlacement StairSemanticFinal

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option autoImplicit false

attribute [local irreducible] run wires toffoliCount measurementCount gateSlots
  Rolling1588.reverse Shadow20.MergeCut.reverse

abbrev stock (d : Bool) : Program := Shadow20.MergeCut.reverse d

def placeRest : Wire → Wire := phasePlace ∘ Stair44WalkMap.rest
def placeFirst : Wire → Wire := phasePlace ∘ Stair44WalkMap.first

def free (q : Wire) : Bool := (q != 4112) && (q != 9814)

theorem window_free (q : Wire) (covered : PartialSites.domain q = true) :
    free (placeRest q) = true := by
  have table : (List.range 1813).all (fun x =>
      !PartialSites.domain x || free (StairPlaceFast.phasePlaceB (Stair44WalkMap.rest x))) = true := by
    decide +kernel
  have row := List.all_eq_true.mp table q (List.mem_range.mpr (by
    have h := PartialSites.inside q covered
    exact Nat.lt_succ_of_le h.2))
  simpa only [placeRest, Function.comp_apply, StairPlaceFast.phasePlace_eqB,
    covered, Bool.not_true, Bool.false_or] using row

theorem integer_free (q : Wire) (h : StackOB5Base.Good q) :
    free (placeRest q) = true ∧ free (placeFirst q) = true := by
  let labels := List.range' 16 515 ++ List.range' 786 515 ++ List.range' 1556 257
  have table : labels.all (fun x =>
      free (StairPlaceFast.phasePlaceB (Stair44WalkMap.rest x)) &&
      free (StairPlaceFast.phasePlaceB (Stair44WalkMap.first x))) = true := by
    decide +kernel
  have covered : q ∈ labels := by
    obtain ⟨x, rfl, hx⟩ := (StackOB5Base.integerSites_mem q).mp h
    simp only [labels, List.mem_append, List.mem_range'_1, MappedCompressed.base]
    omega
  have row := List.all_eq_true.mp table q covered
  simpa only [placeRest, placeFirst, Function.comp_apply, StairPlaceFast.phasePlace_eqB,
    Bool.and_eq_true] using row

theorem reverse_integer (d : Bool) (i n : Nat) (lo : 1 ≤ i) (hi : i + n ≤ 512)
    (q : Wire) (used : q ∈ wires (Rolling1588.reverse d i n)) : StackOB5Base.Good q := by
  rw [Rolling1588.reverse_support_eq, NewStackOB5.reverse_support_eq] at used
  exact (StackOB5.support_gen i n lo hi).2 q used

theorem rename_free (f : Wire → Wire) (P : Program)
    (h : ∀ q ∈ wires P, free (f q) = true) :
    ∀ q ∈ wires (renameProgram f P), free q = true := by
  intro q used
  rw [renameProgram_support] at used
  obtain ⟨x, seen, rfl⟩ := Finset.mem_image.mp used
  exact h x seen

/-- The actual backward caller, with only its middle arithmetic replaced. -/
def placedBackward (d : Bool) (tail : Nat) (P : Program) : Program :=
  renameProgram placeRest (Rolling1588.reverse d 421 tail) ++ renameProgram placeRest P ++
  renameProgram placeRest (Rolling1588.reverse d 16 29) ++
  renameProgram placeFirst (Rolling1588.reverse d 1 15)

theorem stock_shape (d : Bool) (tail : Nat) :
    placedBackward d tail (stock d) = renameProgram phasePlace (WindowWalkCosts.backward d tail) := by
  simp only [placedBackward, WindowWalkCosts.backward, Six505.rename_append,
    ECDSAAdd.renameProgram_comp, placeRest, placeFirst, List.append_assoc]

theorem sites (d : Bool) (tail : Nat) (bound : 421 + tail ≤ 512) (P : Program)
    (sub : wires P ⊆ wires (stock d)) :
    ∀ q ∈ wires (placedBackward d tail P), free q = true := by
  intro q used
  simp only [placedBackward, List.append_assoc, wires_append, Finset.mem_union] at used
  rcases used with h | h | h | h
  · exact rename_free _ _ (fun x hx => (integer_free x (reverse_integer d 421 tail (by decide) bound x hx)).1) q h
  · exact rename_free _ _ (fun x hx => window_free x (PartialSites.reverse_domain d x (sub hx))) q h
  · exact rename_free _ _ (fun x hx => (integer_free x (reverse_integer d 16 29 (by decide) (by decide) x hx)).1) q h
  · exact rename_free _ _ (fun x hx => (integer_free x (reverse_integer d 1 15 (by decide) (by decide) x hx)).2) q h

theorem avoids (d : Bool) (tail : Nat) (bound : 421 + tail ≤ 512) (P : Program)
    (sub : wires P ⊆ wires (stock d)) :
    4112 ∉ wires (placedBackward d tail P) ∧ 9814 ∉ wires (placedBackward d tail P) := by
  constructor
  · intro used
    have h := sites d tail bound P sub 4112 used
    simp [free] at h
  · intro used
    have h := sites d tail bound P sub 9814 used
    simp [free] at h

theorem registered_calls :
    (4112 ∉ wires (renameProgram phasePlace (WindowWalkCosts.backward false 85)) ∧
     9814 ∉ wires (renameProgram phasePlace (WindowWalkCosts.backward false 85))) ∧
    (4112 ∉ wires (renameProgram phasePlace (WindowWalkCosts.backward true 4)) ∧
     9814 ∉ wires (renameProgram phasePlace (WindowWalkCosts.backward true 4))) := by
  rw [← stock_shape false 85, ← stock_shape true 4]
  exact ⟨avoids false 85 (by decide) (stock false) (Finset.Subset.refl _),
    avoids true 4 (by decide) (stock true) (Finset.Subset.refl _)⟩

end ECDSAAdd.Entrant.WidthReverse21Transport

namespace ECDSAAdd.Entrant.WidthReverse21Transport

open ECDSAAdd Arithmetic MappedCompressed StairPacket StairOuterPlacement

section
attribute [local irreducible] wires Rolling1588TickGap.forward Shadow20.MergeCut.forward

theorem forward_integer (d : Bool) (i n : Nat) (lo : 1 ≤ i) (hi : i + n ≤ 512)
    (q : Wire) (used : q ∈ wires (Rolling1588TickGap.forward d i n)) : StackOB5Base.Good q := by
  have support := Rolling1588TickGap.forward_support d i n hi used
  rw [Rolling1588.forward_support_eq, NewStackOB5.forward_support_eq] at support
  exact (StackOB5.support_gen i n lo hi).1 q support

theorem forwardPlacedFree (d : Bool) (tail : Nat) (hi : 421 + tail ≤ 512) :
    4112 ∉ wires (renameProgram phasePlace (WindowWalkCosts.forward d tail)) := by
  have h : ∀ q ∈ wires (renameProgram phasePlace (WindowWalkCosts.forward d tail)), free q = true := by
    intro q used
    simp only [WindowWalkCosts.forward, Six505.rename_append, renameProgram_comp,
      wires_append, Finset.mem_union] at used
    rcases used with head | ((early | middle) | last)
    · exact rename_free placeFirst _ (fun x hx =>
        (integer_free x (forward_integer d 1 15 (by decide) (by decide) x hx)).2) q head
    · exact rename_free placeRest _ (fun x hx =>
        (integer_free x (forward_integer d 16 29 (by decide) (by decide) x hx)).1) q early
    · exact rename_free placeRest _ (fun x hx =>
        window_free x (PartialSites.forward_domain d x hx)) q middle
    · exact rename_free placeRest _ (fun x hx =>
        (integer_free x (forward_integer d 421 tail (by decide) hi x hx)).1) q last
  intro used
  have impossible := h 4112 used
  simp [free] at impossible

end
end ECDSAAdd.Entrant.WidthReverse21Transport

namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic RecordedQuantum Challenge MappedCompressed Secp256k1 BalancedField Baselines
open StairPacket StairConcreteAssembly StairPhysicalLayout StairSiteEasy
open WidthReverse21Transport

section

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
attribute [local irreducible] wires renameProgram

theorem omitAppend {w : Wire} {P Q : Program}
    (p : w ∉ wires P) (q : w ∉ wires Q) : w ∉ wires (P ++ Q) := by
  rw [wires_append, Finset.mem_union, not_or]
  exact ⟨p, q⟩

theorem omitRename {w : Wire} {f : Wire → Wire} {P : Program}
    (h : ∀ q ∈ wires P, f q ≠ w) : w ∉ wires (renameProgram f P) := by
  intro used
  rw [renameProgram_support] at used
  obtain ⟨q, hq, eq⟩ := Finset.mem_image.mp used
  exact h q hq eq

theorem neqOfCheck {x y : Wire} (h : (x != y) = true) : x ≠ y := by
  intro eq
  subst x
  simp at h

theorem checkedList {wanted : Wire} {p : Wire → Wire} {sites : List Wire}
    (checked : sites.all (fun q => p q != wanted) = true) :
    ∀ q ∈ sites, p q ≠ wanted :=
  fun q hq => neqOfCheck (List.all_eq_true.mp checked q hq)

theorem stageMissing {w : Wire}
    (checked : stageList.all (fun q => StairPlaceFast.uB (Stair44PointMap.outer q) != w) = true) :
    ∀ q ∈ stageList, Wrapper5.U layout (Stair44PointMap.outer q) ≠ w := by
  intro q hq
  rw [StairPlaceFast.U_eqB]
  exact checkedList checked q hq

theorem entryPointMissing {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    4112 ∉ wires (point (FlagTop.stageNew layout (.some hc) (FlagEntry.pkW layout) ++
      AboveFieldPointDevelop.encode (.some hc) ++ AboveFieldPointDevelop.eraseB)) := by
  simp only [point, Stair44PointMap.encode, renameProgram_comp]
  apply omitRename
  intro q hq
  rw [wires_append, wires_append, Finset.mem_union, Finset.mem_union] at hq
  have missing := stageMissing (w := 4112) (by decide +kernel)
  rcases hq with (h | h) | h
  · have mem := ControlStageSupportDevelop.stage_support hc h
    rw [stagePorts_eq] at mem
    exact missing q (List.mem_toFinset.mp mem)
  · exact missing q (aux_stageList ((AboveFieldTagDevelop.encoding_support hc).1 h))
  · exact missing q (aux_stageList (AboveFieldPointDevelop.marker_support.1 h))

theorem outerOmitExit {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    final ∉ wires (pointExit (.some hc)) := by
  simp only [final, pointExit, point, Stair44PointMap.encode, renameProgram_comp]
  apply omitRename
  intro q hq
  rw [wires_append, wires_append, Finset.mem_union, Finset.mem_union] at hq
  have missing := stageMissing (w := 4615) (by decide +kernel)
  rcases hq with (h | h) | h
  · exact missing q (aux_stageList (AboveFieldPointDevelop.marker_support.2 h))
  · exact missing q (aux_stageList ((AboveFieldTagDevelop.encoding_support hc).2 h))
  · unfold ControlPointEncodingDevelop.borrowOut at h
    rw [renameProgram_support] at h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    have covered := OutSpareDevelop.output_support hc hy
    rw [outPorts_eq] at covered
    change Wrapper5.U layout (Stair44PointMap.outer
      ((Equiv.swap layout.doubleSelect (layout.core.poolWire 511)) y)) ≠ 4615
    rw [StairPlaceFast.U_eqB]
    exact checkedList (sites := outList)
      (p := fun z => StairPlaceFast.uB (Stair44PointMap.outer
        ((Equiv.swap layout.doubleSelect (layout.core.poolWire 511)) z)))
      (by decide +kernel) y (List.mem_toFinset.mp covered)

theorem genericYMissing (P : Program) (cover : ∀ q ∈ wires P, q ∈ yList) :
    4112 ∉ wires (generic (Stair44PointMap.encodeY P)) := by
  simp only [generic, Stair44PointMap.encodeY, renameProgram_comp]
  apply omitRename
  intro q hq
  change StairSiteAvoidance.UG (Stair44PointMap.duringY q) ≠ 4112
  rw [StairSiteEasy.UG_fast]
  exact checkedList (sites := yList) (p := fun z => StairPlaceFast.ugB (Stair44PointMap.duringY z))
    (by decide +kernel) q (cover q hq)

theorem entryYMissing (c : Fp) :
    4112 ∉ wires (generic (Stair44PointMap.encodeY (EntryFuseOdd.entryYAllOdd layout c))) :=
  genericYMissing _ fun _ hq => yList_mem (EntryFuse.fusedY_support layout layout_widths c
    (EntryFuseOdd.entryYAllOdd_wires layout layout_widths c hq))

theorem exitYMissing (c : Fp) :
    4112 ∉ wires (generic (Stair44PointMap.encodeY (EntryFuseOdd.exitYAllOdd layout c))) :=
  genericYMissing _ fun _ hq => yList_mem (ExitFusionResearch.exitY_support layout layout_widths c
    (EntryFuseOdd.exitYAllOdd_wires layout layout_widths c hq))

theorem placedXMap (q : Wire) (hq : q ∈ xList) :
    StairPlaceFast.ugB (Stair44PointMap.duringX (E1QubitPlacement.pmapR layout q)) ≠ 4112 :=
  checkedList (sites := xList)
    (p := fun z => StairPlaceFast.ugB (Stair44PointMap.duringX (E1QubitPlacement.pmapR layout z)))
    (by decide +kernel) q hq

theorem entryXMissing (c : Fp) :
    4112 ∉ wires (generic (Stair44PointMap.switchX (FlagEntry.entryXNew layout (FlagEntry.pkW layout) c))) := by
  simp only [generic, Stair44PointMap.switchX, renameProgram_comp]
  apply omitRename
  intro q hq
  change StairSiteAvoidance.UG (Stair44PointMap.duringX q) ≠ 4112
  rw [StairSiteEasy.UG_fast]
  let f := fun z => StairPlaceFast.ugB (Stair44PointMap.duringX z)
  change f q ≠ 4112
  let opening := FlagEntry.swp (FlagEntry.pkW layout) (E1QubitPlacement.pmapR layout (base 514))
  have checked : StairWireCheck.allSites (fun z => f z != 4112) opening = true := by decide +kernel
  have small (z : Wire) (hz : z ∈ wires opening) : f z ≠ 4112 :=
    neqOfCheck (StairWireCheck.allSites_sound _ _ checked z hz)
  have placed {P : Program} (cover : wires P ⊆ (tSites base (base 2400)).toFinset)
      (z : Wire) (hz : z ∈ wires (renameProgram (E1QubitPlacement.pmapR layout) P)) :
      f z ≠ 4112 := by
    rw [renameProgram_support] at hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact placedXMap x (List.mem_toFinset.mp (cover hx))
  unfold FlagEntry.entryXNew at hq
  split_ifs at hq
  · rw [wires_append, Finset.mem_union] at hq
    exact hq.elim (small q) (placed (tailX_tight base (base 2400) c.val) q)
  · rw [wires_append, wires_append, Finset.mem_union, Finset.mem_union] at hq
    rcases hq with h | h | h
    · exact placed ccx_tight q h
    · exact small q h
    · exact placed (evenTail_tight c.val) q h

theorem exitXMissing (k : Nat) : 4112 ∉ wires
    (generic (Stair44PointMap.switchX (Stair44Outer.phasePlace (ParityXExitInverse23Kernel.x1N k)))) := by
  simp only [generic, Stair44PointMap.switchX, Stair44Outer.phasePlace, Stair44Outer.kernelPlace,
    ParityXExitInverse23Kernel.x1N, renameProgram_comp]
  apply omitRename
  intro q hq
  change StairSiteAvoidance.UG (Stair44PointMap.duringX
    (Stair44OuterSites.phaseWire (ParityXExitInverse23Kernel.pi q))) ≠ 4112
  rw [StairSiteEasy.UG_fast]
  let f := fun z => StairPlaceFast.ugB (Stair44PointMap.duringX
    (Stair44OuterSites.phaseWire (ParityXExitInverse23Kernel.pi z)))
  change f q ≠ 4112
  unfold ParityXExit.programN at hq
  rw [wires_append, Finset.mem_union] at hq
  rcases hq with hq | hq
  · exact placedXMap q
      (List.mem_toFinset.mp (exitMerge_tight base (base 2400) k
        (ParityXExit.programAll_wires _ _ k (ParityXExit.prefix_sub _ _ k hq))))
  · have checked : StairWireCheck.allSites (fun z => f z != 4112)
        (FlagEntry.swp (base 514) (base 722)) = true := by decide +kernel
    exact neqOfCheck (StairWireCheck.allSites_sound _ _ checked q hq)

def phaseMiss (q : Wire) : Bool := StairPlaceFast.phasePlaceB q != 4112

theorem phaseOmit {P : Program} (h : ∀ q ∈ wires P, phaseMiss q = true) :
    4112 ∉ wires (phase P) := by
  unfold phase
  apply omitRename
  intro q hq
  rw [StairPlaceFast.phasePlace_eqB]
  exact neqOfCheck (h q hq)

theorem phaseSmall {P : Program} (h : StairWireCheck.allSites phaseMiss P = true) :
    4112 ∉ wires (phase P) :=
  phaseOmit (StairWireCheck.allSites_sound _ _ h)

def relabelMiss (q : Wire) : Bool :=
  phaseMiss (StairPlaceFast.phaseHostB (StairPlaceFast.fieldPlaceB q))

theorem relabelMiss_eq (q : Wire) :
    phaseMiss (phaseRelabel q) = relabelMiss q := by
  simp only [relabelMiss, StairSiteEasy.kbRelabel_eqB]

theorem phaseRelabelled {P : Program}
    (cover : ∀ q ∈ wires P, phaseMiss (phaseRelabel q) = true) :
    ∀ q ∈ wires (renameProgram phaseRelabel P), phaseMiss q = true := by
  intro q hq
  rw [renameProgram_support] at hq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  exact cover x hx

theorem codecSitesFree (q : Wire)
    (hq : q ∈ StairCodec.declaredSites (physicalLayout 87) 87) :
    phaseMiss (phaseRelabel q) = true := by
  rw [relabelMiss_eq]
  exact List.all_eq_true.mp (by decide +kernel :
    (StairCodec.declaredSites (physicalLayout 87) 87).all relabelMiss = true) q hq

theorem relabelSmall {P : Program} (checked : StairWireCheck.allSites relabelMiss P = true)
    (q : Wire) (hq : q ∈ wires P) : phaseMiss (phaseRelabel q) = true := by
  rw [relabelMiss_eq]
  exact StairWireCheck.allSites_sound _ _ checked q hq

theorem codecPackFree :
    4112 ∉ wires (phase (renameProgram phaseRelabel (StairPhysicalPrimitives.pack 87))) := by
  apply phaseOmit
  apply phaseRelabelled
  intro q hq
  simp only [StairPhysicalPrimitives.pack, wires_append, Finset.mem_union] at hq
  rcases hq with (hsign | hcodec) | hmove
  · exact relabelSmall (P := StairPhysicalPrimitives.signExt 87) (by decide +kernel) q hsign
  · exact codecSitesFree q (List.mem_toFinset.mp (StairCodec.pack_support (physicalLayout 87) 87
      (by decide) hcodec))
  · exact relabelSmall (P := relocate 87) (by decide +kernel) q hmove

theorem codecUnpackFree :
    4112 ∉ wires (phase (renameProgram phaseRelabel (StairPhysicalPrimitives.unpack 87))) := by
  apply phaseOmit
  apply phaseRelabelled
  intro q hq
  simp only [StairPhysicalPrimitives.unpack, wires_append, Finset.mem_union] at hq
  rcases hq with (hmove | hcodec) | hsign
  · exact relabelSmall (P := unrelocate 87) (by decide +kernel) q hmove
  · exact codecSitesFree q (List.mem_toFinset.mp (StairCodec.unpack_support (physicalLayout 87) 87
      (by decide) hcodec))
  · exact relabelSmall (P := StairPhysicalPrimitives.signExt 87) (by decide +kernel) q hsign

theorem phaseBMoveFree : ∀ q ∈ wires StairPhysicalLayout.phaseBMove, phaseMiss q = true :=
  StairWireCheck.allSites_sound phaseMiss StairPhysicalLayout.phaseBMove (by decide +kernel)

theorem orientationFree :
    4112 ∉ wires (phase (renameProgram StairV3Primitives.xRelabel (StairV3Primitives.orient 425))) := by
  apply phaseOmit
  intro q hq
  rcases Finset.mem_union.mp (StairV3Primitives.orientX_wires _ hq) with hMove | hOrient
  · exact phaseBMoveFree q hMove
  · refine phaseRelabelled (P := StairV3Primitives.orient 425) ?_ q hOrient
    intro z hz
    have covered : z ∈ kbOrientSites := by
      unfold StairV3Primitives.orient StairV3Primitives.orientFull at hz
      exact List.mem_toFinset.mp (swapRegisters_wires _ _ _ (by decide +kernel) hz)
    rw [relabelMiss_eq]
    exact List.all_eq_true.mp (by decide +kernel : kbOrientSites.all relabelMiss = true) z covered

theorem firstPacketFree :
    4112 ∉ wires (phase (renameProgram (OB5.sig 425) (Rolling1588.Integer.packFirst base true 425))) := by
  apply phaseOmit
  intro q hq
  rw [renameProgram_support] at hq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨_, k, rfl⟩ := StairPhysicalPrimitives.packFirst_wires base 425 (by decide) x hx
  have table : (List.finRange 10).all (fun j => phaseMiss (OB5.sig 425 (History5.historyMap base 420 j))) = true := by
    decide +kernel
  exact List.all_eq_true.mp table k (List.mem_finRange k)

theorem firstPackMissing : 4112 ∉ wires (phase checkpointPrimitives.firstPack) := by
  simp only [phase, checkpointPrimitives, StairV3Primitives.primitives, StairV3Primitives.firstPack,
    Six505.rename_append]
  exact omitAppend (omitAppend (omitAppend orientationFree firstPacketFree) (phaseOmit phaseBMoveFree))
    codecPackFree

theorem firstUnpackMissing : 4112 ∉ wires (phase checkpointPrimitives.firstUnpack) := by
  simp only [phase, checkpointPrimitives, StairV3Primitives.primitives, StairV3Primitives.firstUnpack,
    Six505.rename_append]
  exact omitAppend (omitAppend
    (omitAppend codecUnpackFree
      (phaseSmall (P := StairPhysicalPhase.phaseBReturn) (by decide +kernel)))
    (phaseSmall (P := renameProgram (OB5.sig 425) (Rolling1588.unpackAtTick true 425)) (by decide +kernel)))
    orientationFree

theorem phaseSigSites {P : Program} (tick : Nat) (labels : List Wire)
    (checked : labels.all (fun q => phaseMiss (OB5.sig tick q)) = true)
    (cover : wires P ⊆ labels.toFinset) :
    4112 ∉ wires (phase (renameProgram (OB5.sig tick) P)) := by
  apply phaseOmit
  intro q hq
  rw [renameProgram_support] at hq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  exact List.all_eq_true.mp checked x (List.mem_toFinset.mp (cover hx))

theorem reverseEndMissing : 4112 ∉ wires (phase Stair44Outer.reverseEnd) := by
  simp only [phase, Stair44Outer.reverseEnd, Six505.rename_append]
  have cand := phaseSigSites (P := InverseFive23.candidate15) 510 TerminalFiveDomain.sites
    (by decide +kernel) TerminalFiveSample.physical_support
  exact omitAppend (omitAppend (phaseSmall (by decide +kernel)) (phaseSmall (by decide +kernel)))
    (omitAppend (phaseSmall (P := renameProgram (OB5.sig 510) (Rolling1588.unpackAtTick false 510))
      (by decide +kernel)) cand)

theorem forwardEndMissing : 4112 ∉ wires (phase Stair44Outer.forwardEnd) := by
  simp only [phase, Stair44Outer.forwardEnd, Six505.rename_append]
  have cand : 4112 ∉ wires (phase Six505.merged6) :=
    phaseSigSites (P := Six505.cand6) 510 Six505.sites (by decide +kernel) Six505.csupport
  exact omitAppend (omitAppend (omitAppend cand (phaseSmall (by decide +kernel)))
    (phaseSmall (by decide +kernel))) (phaseSmall (by decide +kernel))

theorem nativeMissing :
    4112 ∉ wires (phase (renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base))) := by
  apply phaseOmit
  intro q hq
  rw [renameProgram_support] at hq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  have cover := (FrontierEntry1591Native.support base base_pool_nodup).2
    (FrontierEntry1591NativeH.wires_sub base base_pool_nodup hx)
  have use : x ≠ base 1797 ∧ x ∈ insert (base 511) (NativeFirstDirect.prefixSites base).toFinset :=
    Finset.mem_erase.mp cover
  rcases Finset.mem_insert.mp use.2 with rfl | inside
  · decide +kernel
  · have checked : (NativeFirstDirect.prefixSites base).all
        (fun z => (z == base 1797) || phaseMiss (Stair44WalkMap.first z)) = true := by
      decide +kernel
    have row := List.all_eq_true.mp checked x (List.mem_toFinset.mp inside)
    simp only [Bool.or_eq_true, beq_iff_eq] at row
    exact row.resolve_left use.1

theorem outerOmitBefore {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    outer ∉ wires (beforeDivision (.some hc) cx cy) := by
  simp only [outer, beforeDivision, generic, phase, Six505.rename_append]
  exact omitAppend (omitAppend (entryPointMissing hc)
    (omitAppend (entryYMissing (-cy)) (entryXMissing (-cx))))
    (omitAppend (forwardPlacedFree true 4 (by decide)) firstPackMissing)

theorem outerOmitBeforeSquare : outer ∉ wires beforeSquare := by
  simp only [outer, beforeSquare, phase, Six505.rename_append]
  exact omitAppend (omitAppend reverseEndMissing registered_calls.1.1) nativeMissing

theorem outerOmitAfterSquare : outer ∉ wires afterSquare := by
  simp only [outer, afterSquare, phase, Six505.rename_append]
  exact omitAppend (forwardPlacedFree false 84 (by decide)) forwardEndMissing

theorem outerOmitAfterMul (cx cy : Fp) : outer ∉ wires (afterMultiplication cx cy) := by
  simp only [outer, afterMultiplication, generic, phase, Six505.rename_append]
  exact omitAppend (omitAppend firstUnpackMissing registered_calls.2.1)
    (omitAppend (exitXMissing cx.val) (exitYMissing cy))

end
end ECDSAAdd.Entrant.Point1541


namespace ECDSAAdd.Entrant.Point1541
open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1 Baselines
open StairPacket StairConcreteAssembly StairPhysicalLayout
open InputSentinel CompressedPointDialog ControlPointEncodingDevelop
open FlagEntry FlagTop FlagExit ParityEven

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
attribute [local irreducible] run wires measurementCount layout

abbrev logicalPrelude := CanonicalRelocatedStage.logicalPrelude
abbrev Erased := CanonicalRelocatedStage.Erased

abbrev pointPerm : Equiv.Perm Wire :=
  Stair44PointMap.outer.trans (Wrapper5.U layout)

abbrev borrowPerm : Equiv.Perm Wire := Equiv.swap layout.doubleSelect layout.control

theorem exit_geometry :
    pointPerm 4112 = 4112 ∧ pointPerm 4835 = 4615 ∧
    layout.core.equalNegY = 4112 ∧ 4835 ∈ layout.dialogPool ∧
    4112 ∉ layout.point.x ++ layout.point.y ∧ 4835 ∉ layout.point.x ++ layout.point.y ∧
    4112 ≠ pkW layout ∧ 4835 ≠ pkW layout ∧
    borrowPerm 4112 = 4112 ∧ borrowPerm 4835 = 4835 := by decide +kernel

theorem stockGenericReplay : Window45Dialog.GenericReplay :=
  WindowGeneric.generic_eqDNC
    ⟨WindowReleaseProof.multiplication 0 ExteriorCaller.exitFieldHosted_corrected,
     WindowReleaseProof.multiplicationNC_sites,
     WindowKernelReplay.division_oddNC ExteriorDivReady.entryOddNC,
     WindowKernelReplay.multiplication_oddNC WindowExitReady.exitOddNC,
     WindowParityCaller.squareNC_correct⟩

theorem logical_borrow_clean {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (b : Bool) (R : Point) (u : State) (records : List Bool) (fr : Erased (.some hc) R b u) :
    (run (Window45Dialog.borrow cx cy) records u).basis 4112 = false ∧
    (run (Window45Dialog.borrow cx cy) records u).basis 4835 = false := by
  obtain ⟨_, _, he, mem, offX, offY, pkX, pkY, fixX, fixY⟩ := exit_geometry
  let t := run (Window45Dialog.block cx cy) records u
  let out := run (Window45Dialog.borrow cx cy) records u
  have inputSwap : pullState borrowPerm u = u :=
    FieldFrameOB5.pull_swap_zero _ _ u fr.double fr.control
  have outputSwap : pullState borrowPerm out = t :=
    (run_rename borrowPerm borrowPerm.injective (Window45Dialog.block cx cy) records u).trans
      (congrArg (run (Window45Dialog.block cx cy) records) inputSwap)
  have atFixed (q : Wire) (hq : borrowPerm q = q) : out.basis q = t.basis q :=
    (congrArg out.basis hq.symm).trans (congrArg (fun st : State => st.basis q) outputSwap)
  have rest := (AboveFieldTagDevelop.LT11Final.Window45.routed_hosted_format_runD
    stockGenericReplay hc b R u records fr.x fr.y fr.finite fr.generic fr.eneg fr.double fr.clean fr.parked).2.2.2.2
  have eneg : u.basis 4112 = false := (congrArg u.basis he.symm).trans fr.eneg
  exact ⟨(atFixed 4112 fixX).trans ((rest 4112 offX pkX).trans eneg),
    (atFixed 4835 fixY).trans ((rest 4835 offY pkY).trans (fr.clean 4835 mem pkY))⟩

theorem pull_point_initial {b : Bool} {R : Point} {s : State}
    (hs : encodes b R s.basis) : pullState pointPerm s = s := by
  have cleanU : pullState (Wrapper5.U layout) s = s := by
    change pullState (Equiv.swap (layout.core.poolWire 684) (layout.core.poolWire 717)) s = s
    exact FieldFrameOB5.pull_swap_zero _ _ s (hs.2.2 _ (by decide +kernel))
      (hs.2.2 _ (by decide +kernel))
  exact (congrArg (pullState Stair44PointMap.outer) cleanU).trans (Window45Dialog.outerClean hs)

theorem genericMap :
    StairSiteAvoidance.UG = (fun q : Wire => Wrapper5.U layout
      ((Equiv.swap layout.doubleSelect layout.control) (FlagTop.rho layout q))) := rfl

theorem kernelMap :
    StairOuterPlacement.kernelPlace = (fun q : Wire => Wrapper5.U layout
      ((Equiv.swap layout.doubleSelect layout.control) (FlagTop.rho layout (wireFn2 layout q)))) :=
  rfl

theorem phaseMap :
    StairOuterPlacement.phasePlace = (fun q : Wire => Wrapper5.U layout
      ((Equiv.swap layout.doubleSelect layout.control)
        (FlagTop.rho layout (wireFn2 layout (Rolling1588Lifetime.phaseHost q))))) := rfl

theorem exit_prefix_shape (C : Point) (cx cy : Fp) :
    beforeDivision C cx cy ++ divisionStock ++ beforeSquare ++ squareStock (ReflectionE1.correction cx) ++
      afterSquare ++ multiplicationStock ++ afterMultiplication cx cy =
    renameProgram pointPerm (logicalPrelude C ++ Window45Dialog.borrow cx cy) := by
  have shape : beforeDivision C cx cy ++ divisionStock ++ beforeSquare ++
      squareStock (ReflectionE1.correction cx) ++ afterSquare ++ multiplicationStock ++
      afterMultiplication cx cy =
      renameProgram (Wrapper5.U layout) (Stair44PointMap.encode (logicalPrelude C) ++
        WindowParityCaller.borrowGenericNC cx cy) := by
    simp only [beforeDivision, divisionStock, beforeSquare, squareStock, afterSquare,
      multiplicationStock, afterMultiplication, logicalPrelude, CanonicalRelocatedStage.logicalPrelude,
      WindowParityCaller.borrowGenericNC, WindowParityCaller.genericNC,
      WindowParityCaller.divideNC, WindowParityCaller.squareNC, WindowParityCaller.multiplyNC,
      generic, kernel, phase, point, genericMap, kernelMap, phaseMap,
      Stair44Outer.kernelPlace, Stair44Outer.phasePlace,
      Six505.rename_append, renameProgram_comp, Function.comp_def, List.append_assoc]
  have placed : Stair44PointMap.encode (Window45Dialog.borrow cx cy) =
      WindowParityCaller.borrowGenericNC cx cy := Window45Dialog.borrowPlaced cx cy
  have replaces := congrArg (fun p => renameProgram (Wrapper5.U layout)
    (Stair44PointMap.encode (logicalPrelude C) ++ p)) placed.symm
  exact shape.trans (replaces.trans (by
    simp only [Stair44PointMap.encode, Six505.rename_append, renameProgram_comp]; rfl))

/-- Both holders are clean after the exact generic part, for every stock measurement record. -/
theorem exit_clean {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    ∀ b R s, Reached (beforeDivision (.some hc) cx cy ++ divisionStock ++ beforeSquare ++
      squareStock (ReflectionE1.correction cx) ++ afterSquare ++ multiplicationStock ++
      afterMultiplication cx cy) b R s → s.basis outer = false ∧ s.basis final = false := by
  intro b R s ready
  obtain ⟨initial, records, encoded, reached⟩ := ready
  let first := logicalPrelude (.some hc)
  let body := Window45Dialog.borrow cx cy
  let preTape := records.take (measurementCount first)
  let bodyTape := records.drop (measurementCount first)
  let u := run first preTape initial
  let t := run body bodyTape u
  have placed : run (renameProgram pointPerm (first ++ body)) records initial = s :=
    (congrArg (fun p => run p records initial) (exit_prefix_shape (.some hc) cx cy)).symm.trans reached
  have view : pullState pointPerm s = t :=
    (congrArg (pullState pointPerm) placed.symm).trans
      ((run_rename pointPerm pointPerm.injective (first ++ body) records initial).trans
        ((congrArg (run (first ++ body) records) (pull_point_initial encoded)).trans
          (run_append first body records initial)))
  have bits : t.basis 4112 = false ∧ t.basis 4835 = false :=
    logical_borrow_clean hc b R u bodyTape (CanonicalRelocatedStage.erased hc b R initial preTape encoded)
  exact ⟨(congrArg s.basis exit_geometry.1.symm).trans
    ((congrArg (fun v : State => v.basis 4112) view).trans bits.1),
    (congrArg s.basis exit_geometry.2.1.symm).trans
      ((congrArg (fun v : State => v.basis 4835) view).trans bits.2)⟩

theorem replay_of_steps (square : Fp → Program) {cx cy : Fp}
    (hc : curve.toAffine.Nonsingular cx cy)
    (division : Step (beforeDivision (.some hc) cx cy) divisionStock divisionField outer outer)
    (squared : Step (beforeDivision (.some hc) cx cy ++ divisionStock ++ beforeSquare)
      (squareStock (ReflectionE1.correction cx)) (square (ReflectionE1.correction cx)) outer outer)
    (multiply : Step (beforeDivision (.some hc) cx cy ++ divisionStock ++ beforeSquare ++
      squareStock (ReflectionE1.correction cx) ++ afterSquare)
      multiplicationStock multiplicationField outer outer) : Replay square hc :=
  ⟨division, squared, multiply, exit_clean hc⟩

end ECDSAAdd.Entrant.Point1541
