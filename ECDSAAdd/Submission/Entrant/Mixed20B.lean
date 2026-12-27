import ECDSAAdd.Framework.RunAppendAgreement
import ECDSAAdd.Submission.Entrant.BOptimizations
import ECDSAAdd.Submission.Entrant.StairSideA
import ECDSAAdd.Submission.Entrant.QTop
import ECDSAAdd.Submission.Entrant.Stair44Stock
import Mathlib.Tactic
import ECDSAAdd.Framework.WireRenamePool
import ECDSAAdd.Submission.Entrant.CRT
import ECDSAAdd.Framework.RecordedPaths
import ECDSAAdd.Framework.MeasuredLocality
import ECDSAAdd.Submission.Entrant.MainP1
import ECDSAAdd.Challenge.Contract
import ECDSAAdd.Framework.Semantics
import ECDSAAdd.Framework.WireRename
import ECDSAAdd.Framework.WireRenameComposition
import ECDSAAdd.Submission.Entrant.Mixed20A

set_option linter.constructorNameAsVariable false
section
namespace ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.MappedCompressed ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairArchiveGates ECDSAAdd.Baselines ECDSAAdd.Challenge
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000
namespace TrimHigh
open Arithmetic MappedCompressed IntegerPacket Partial GateMirror Shadow WideReference Shadow20
open SkywalkNat IntegerHigh
set_option exponentiation.threshold 650
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open DeadJoin

theorem before_allW {P : Wire → Prop} (j : Fin 10) (h : AllW P (beforeRow20 (start20 j))) :
    AllW P (beforeWideTrim (start20 j)) :=
  fun g hg => h g (before_mem j g hg)

theorem beforeProper (j : Fin 10) (h : Proper (beforeRow20 (start20 j))) :
    Proper (beforeWideTrim (start20 j)) :=
  fun g hg => h g (before_mem j g hg)

end TrimHigh

def leaveP20RedOriginal (j : Fin 10) : Program :=
  GateMirror.forward (beforeRow20 (start20 j)) ++ barrel20 (start20 j) false ++
    GateMirror.forward (afterRow20 (start20 j))

def leaveInvP20RedOriginal (j : Fin 10) : Program :=
  inverse (afterRow20 (start20 j)) ++ barrel20 (start20 j) true ++
    inverse (beforeRow20 (start20 j))

namespace WideSelectorNormalized

open Arithmetic Partial GateMirror
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def fix2Core (s h : Nat) : List Gate :=
  let bs := (List.range 20).map (h + 786 + ·)
  let latchMake := .make (h + 786) (h + 787) 1557 ::
    ((List.range 18).map fun i => .make (1557 + i) (h + 788 + i) (1558 + i))
  let latchPop := ((List.range 18).map fun i => .pop (1557 + i) (h + 788 + i) (1558 + i)).reverse ++
    [.pop (h + 786) (h + 787) 1557]
  let glue : List Gate := [.make (h + 1582) (OB5.sig (s + 19) (s + 1044)) 1576,
    .cx (h + 1583) 1576, .make 1576 1575 1556, .cx (h + 1583) 1576,
    .pop (h + 1582) (OB5.sig (s + 19) (s + 1044)) 1576, .cx 1575 1556, .x 1556]
  let maskMake := (List.range 19).map fun i => .make (h + 786 + i) (1557 + i) (1558 + i)
  let maskPop := ((List.range 18).map fun i =>
    [.pop (h + 787 + i) (1558 + i) (1559 + i), .cx (1558 + i) (h + 787 + i)]).reverse.flatten
  let erasePop := (List.range 19).map fun i => .pop 1556 (s + h + 37 + i) (h + 787 + i)
  xsG bs ++ latchMake ++ glue ++ latchPop ++ xsG bs.reverse ++
  [.x 1557, .cx (s + h + 36) 1557] ++ maskMake ++ [.cx 1576 (h + 805)] ++ maskPop ++ erasePop ++
  [.pop (h + 786) 1557 1558, .cx (s + h + 36) 1557, .x 1557]

def fix2 (s h : Nat) : List Gate :=
  fix2Core s h ++ [.cx (s + h + 36) (h + 786)]

def fix10 (s : Nat) : List Gate :=
  [.cx (e0P20 s + 3) 1623, .cx (e0P20 s + 6) 1623, .cx 1601 1623, .cx 1602 1623,
   .cx (a0P20 s - 1) (b0P20 s - 1)]

def headC1Trim (s : Nat) : List Gate :=
  rowGates (e0P20 s + 6) ((moveRows20 s).drop 1) ++ leaveFix5Post20 s ++
  [.cx (e0P20 s + 6) (e0P20 s + 3)] ++ TrimHigh.core s

def beforeRow (s : Nat) : List Gate :=
  let h := sbP20 s
  firstRows20 s h ++ shortCell20 s h ++ headEnd20 s h ++
  [.pop (s + 35) (h + 807) (s + h + 57)] ++ ((fix0P20 s h).drop 67 ++ leaveFix1_20 s ++ fix2 s h) ++
  [.cx (h + 1583) 1559] ++ headC0_20 s ++
  [.make (tagsP20.getD 0 0) (a0P20 s - 1) (e0P20 s + 6), .cx (e0P20 s + 6) (a0P20 s - 1)] ++
  headC1Trim s

def tailD0 (s : Nat) : List Gate :=
  fix8P20 s ++ KeptParity20.placed20 s ++ CRTBarrel.wordPre 1624 (colsC20 s)

/-- Selector receiver, 20-tick port (idea: spariev 59c20890 `DI7Affine`, 15-tick `afterRest7S`):
in front of the pop of `1570` in `leaveFix12_20` the relation
`1570 ⊕ 1559 ⊕ 1561..1569 ⊕ e0P20+7 = 0` holds, so the pop is replaced by its XOR receiver. -/
def sel20Sources (s : Nat) : List Wire := 1559 :: ((List.range 9).map (1561 + ·) ++ [e0P20 s + 7])

def sel20Pop (s : Nat) : Gate := .pop 1560 (OB5.sig (s + 19) (s + 1044 + 9)) 1570

def sel20Recv (s : Nat) : List Gate := DI7Affine.clear false (sel20Sources s) 1570

/-- `leaveFix12_20` with its selector pop (index 21) replaced by the XOR receiver. -/
def leaveFix12S (s : Nat) : List Gate :=
  (leaveFix12_20 s).take 21 ++ (sel20Recv s ++ (leaveFix12_20 s).drop 22)

/-- Store chain, split around its innermost link. -/
def chainPre (c seq : Nat → Wire) (i : Nat) : Nat → List Gate
  | 0 => []
  | n+1 => .make (c i) (seq i) (c (i+1)) :: chainPre c seq (i+1) n

def chainPost (c seq : Nat → Wire) (i : Nat) : Nat → List Gate
  | 0 => []
  | n+1 => chainPost c seq (i+1) n ++ [.pop (c i) (seq i) (c (i+1))]

def chainSeq20 (s i : Nat) : Wire :=
  if i = 0 then a0P20 s + lowsP20 s - 2 else bankW20 s (lowsP20 s + i - 1)

def chainH20 (s : Nat) : Nat := liveW20 s - lowsP20 s

def chainHead20 (s : Nat) : List Gate := chainPre (storeWire20 s) (chainSeq20 s) 1 (chainH20 s - 1)

def chainTail20 (s : Nat) : List Gate := chainPost (storeWire20 s) (chainSeq20 s) 1 (chainH20 s - 1)

/-- The innermost link of `chainMid20`: the top carry is copied into the clean wire `1557`, negated, and
erased again. -/
def linkOld20 (s : Nat) : List Gate :=
  [.make (storeWire20 s (chainH20 s)) (chainSeq20 s (chainH20 s)) (storeWire20 s (chainH20 s + 1)),
   .cx (storeWire20 s (chainH20 s + 1)) 1557, .x 1557,
   .pop (storeWire20 s (chainH20 s)) (chainSeq20 s (chainH20 s)) (storeWire20 s (chainH20 s + 1))]

/-- Chain top: compute the top carry straight into `1557`. -/
def linkNew20 (s : Nat) : List Gate :=
  [.make (storeWire20 s (chainH20 s)) (chainSeq20 s (chainH20 s)) 1557, .x 1557]

def chainMidS (s : Nat) : List Gate := chainHead20 s ++ (linkNew20 s ++ chainTail20 s)

/-- Gates of the normalized tail that are not gates of the original tail. -/
def tailNew20 (s : Nat) : List Gate := sel20Recv s ++ linkNew20 s ++ lowNew20 s

def tailD1 (s : Nat) : List Gate :=
  CRTBarrel.wordPost 1624 (colsC20 s) ++ fix10 s ++ leaveFix11_20 s ++ leaveFix12S s ++
  [.cx (e0P20 s + 3) 1560, .cx 1559 1560]

def afterRow (s : Nat) : List Gate :=
  let top := a0P20 s + lowsP20 s - 2
  tailD0 s ++ tailD1 s ++ [.cx (e0P20 s + 4) 1559] ++ tailE0_20 s ++
  [.cx top 1559] ++ chainMidS s ++ [.cx top 1559] ++ tailE1_20S s

def g2Wire (s h : Nat) : Wire → Wire
  | 0 => h + 1583
  | 1 => 1575
  | 2 => 1556
  | 3 => h + 1582
  | 4 => OB5.sig (s + 19) (s + 1044)
  | _ => 1576

theorem g2WireInj : ∀ (j : Fin 10) (a b : Fin 6),
    g2Wire (start20 j) (sbP20 (start20 j)) a = g2Wire (start20 j) (sbP20 (start20 j)) b → a = b := by
  decide +kernel

def fix2Prefix (h : Nat) : List Gate :=
  let bs := (List.range 20).map (h + 786 + ·)
  let latchMake := .make (h + 786) (h + 787) 1557 ::
    ((List.range 18).map fun i => .make (1557 + i) (h + 788 + i) (1558 + i))
  xsG bs ++ latchMake

def fix2Tail (s h : Nat) : List Gate :=
  let bs := (List.range 20).map (h + 786 + ·)
  let latchPop := ((List.range 18).map fun i => .pop (1557 + i) (h + 788 + i) (1558 + i)).reverse ++
    [.pop (h + 786) (h + 787) 1557]
  let maskMake := (List.range 19).map fun i => .make (h + 786 + i) (1557 + i) (1558 + i)
  let maskPop := ((List.range 18).map fun i =>
    [.pop (h + 787 + i) (1558 + i) (1559 + i), .cx (1558 + i) (h + 787 + i)]).reverse.flatten
  let erasePop := (List.range 19).map fun i => .pop 1556 (s + h + 37 + i) (h + 787 + i)
  latchPop ++ xsG bs.reverse ++
  [.x 1557, .cx (s + h + 36) 1557] ++ maskMake ++ [.cx 1576 (h + 805)] ++ maskPop ++ erasePop ++
  [.pop (h + 786) 1557 1558, .cx (s + h + 36) 1557, .x 1557]

theorem originalFix2Parts (s h : Nat) :
    let wire := g2Wire s h
    fix2P20 s h = fix2Prefix h ++
      [.cx (wire 1) (wire 2), .x (wire 2), .ccx (wire 0) (wire 1) (wire 2), .make (wire 3) (wire 4) (wire 5),
       .ccx (wire 5) (wire 1) (wire 2), .pop (wire 3) (wire 4) (wire 5)] ++
      fix2Tail s h := by
  simp only [fix2P20, fix2Prefix, fix2Tail, g2Wire, List.append_assoc, List.cons_append, List.nil_append]

theorem normalizedFix2CoreParts (s h : Nat) :
    let wire := g2Wire s h
    fix2Core s h = fix2Prefix h ++
      [.make (wire 3) (wire 4) (wire 5), .cx (wire 0) (wire 5), .make (wire 5) (wire 1) (wire 2),
       .cx (wire 0) (wire 5), .pop (wire 3) (wire 4) (wire 5), .cx (wire 1) (wire 2), .x (wire 2)] ++
      fix2Tail s h := by
  simp only [fix2Core, fix2Prefix, fix2Tail, g2Wire, List.append_assoc]

def commonEntry (s : Nat) : List Gate :=
  let h := sbP20 s
  firstRows20 s h ++ shortCell20 s h ++ headEnd20 s h ++
    [.pop (s + 35) (h + 807) (s + h + 57)]

def beforeEntry (s : Nat) : List Gate := commonEntry s ++ headA1_20 s

def beforeEntryG2 (s : Nat) : List Gate :=
  let h := sbP20 s
  commonEntry s ++ ((fix0P20 s h).drop 67 ++ leaveFix1_20 s ++ fix2Core s h)

def copyCompanion (s : Nat) : List Gate := [.cx (a0P20 s - 1) (b0P20 s - 1)]

def beforeRestOriginal (s : Nat) : List Gate :=
  let h := sbP20 s
  [.cx (h + 1583) 1559] ++ headC0_20 s ++
    [.make (tagsP20.getD 0 0) (a0P20 s - 1) (e0P20 s + 6),
     .cx (e0P20 s + 6) (a0P20 s - 1)] ++ headC1_20 s

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.WideSelectorNormalized.beforeParts
def restBeforeAdjust (s : Nat) : List Gate :=
  let h := sbP20 s
  [.cx (h + 1583) 1559] ++ headC0_20 s ++
  [.make (tagsP20.getD 0 0) (a0P20 s - 1) (e0P20 s + 6),
    .cx (e0P20 s + 6) (a0P20 s - 1)] ++
  rowGates (e0P20 s + 6) ((moveRows20 s).drop 1) ++ leaveFix5Post20 s ++
  [.cx (e0P20 s + 6) (e0P20 s + 3)]

def restTrim (s : Nat) : List Gate := restBeforeAdjust s ++ TrimHigh.core s

theorem oldCoreBoundary (s : Nat) :
    TrimHigh.beforeCore s = beforeEntry s ++ restBeforeAdjust s := by
  simp only [TrimHigh.beforeCore, beforeEntry, commonEntry, restBeforeAdjust, List.append_assoc]

def beforeRest (s : Nat) : List Gate := restTrim s

theorem restTrimParts (s : Nat) :
    beforeRestOriginal s = restBeforeAdjust s ++ leaveAdjustCore20 s := by
  simp only [beforeRestOriginal, restBeforeAdjust, headC1_20, leaveAdjust20,
    List.append_assoc, List.cons_append, List.nil_append]

theorem wideTrimParts (s : Nat) :
    TrimHigh.beforeWideTrim s = beforeEntry s ++ beforeRest s := by
  simp only [TrimHigh.beforeWideTrim, oldCoreBoundary, beforeRest, restTrim, List.append_assoc]

theorem normalizedBeforeParts (s : Nat) :
    beforeRow s = beforeEntryG2 s ++ copyCompanion s ++ beforeRest s := by
  have a : a0P20 s - 1 = s + sbP20 s + 36 := by unfold a0P20; omega
  have b : b0P20 s - 1 = sbP20 s + 786 := by unfold b0P20; omega
  simp [beforeRow, beforeEntryG2, commonEntry, copyCompanion, beforeRest, restTrim, restBeforeAdjust, headC1Trim, fix2, a, b,
    List.append_assoc]

def joinCore (s : Nat) : List Gate :=
  KeptParity20.placed20 s ++ CRTBarrel.wordPre 1624 (colsC20 s) ++
    CRTBarrel.wordPost 1624 (colsC20 s) ++ fix10P20 s

def afterRestOld (s : Nat) : List Gate :=
  let top := a0P20 s + lowsP20 s - 2
  leaveFix11_20 s ++ leaveFix12_20 s ++
    [.cx (e0P20 s + 3) 1560, .cx 1559 1560, .cx (e0P20 s + 4) 1559] ++ tailE0_20 s ++
    [.cx top 1559] ++ chainMid20 s ++ [.cx top 1559] ++ tailE1_20 s

def afterRest (s : Nat) : List Gate :=
  let top := a0P20 s + lowsP20 s - 2
  leaveFix11_20 s ++ leaveFix12S s ++
    [.cx (e0P20 s + 3) 1560, .cx 1559 1560, .cx (e0P20 s + 4) 1559] ++ tailE0_20 s ++
    [.cx top 1559] ++ chainMidS s ++ [.cx top 1559] ++ tailE1_20S s

theorem afterParts (s : Nat) :
    afterRow20 s = fix8P20 s ++ glueG3_20 s ++ joinCore s ++ afterRestOld s := by
  simp [afterRow20, tailD0_20, tailD1_20, joinCore, afterRestOld, List.append_assoc]

theorem list_split_at {l : List Gate} {i : Nat} {g : Gate} (h : l[i]? = some g) :
    l = l.take i ++ g :: l.drop (i + 1) := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp h
  conv_lhs => rw [← List.take_append_drop i l]
  rw [List.drop_eq_getElem_cons hi, e]

theorem sel20_at : ∀ j : Fin 10, (leaveFix12_20 (start20 j))[21]? = some (sel20Pop (start20 j)) := by
  decide +kernel

theorem sel20_split (j : Fin 10) :
    leaveFix12_20 (start20 j) =
      (leaveFix12_20 (start20 j)).take 21 ++ sel20Pop (start20 j) :: (leaveFix12_20 (start20 j)).drop 22 :=
  list_split_at (sel20_at j)

theorem sel20_away : ∀ j : Fin 10, (sel20Sources (start20 j)).all (fun q => decide (q ≠ 1570)) = true := by
  decide +kernel

theorem sel20_proper : ∀ j : Fin 10, (tailNew20 (start20 j)).all proper = true := by
  decide +kernel

theorem chainG_split (c seq : Nat → Wire) (body : List Gate) (i n : Nat) :
    chainG c seq body i n = chainPre c seq i n ++ (body ++ chainPost c seq i n) := by
  induction n generalizing i with
  | zero => simp [chainG, chainPre, chainPost]
  | succ n ih => simp only [chainG, chainPre, chainPost, ih, List.cons_append, List.append_assoc]

theorem chainPre_succ (c seq : Nat → Wire) (i n : Nat) :
    chainPre c seq i (n + 1) = chainPre c seq i n ++ [.make (c (i + n)) (seq (i + n)) (c (i + n + 1))] := by
  induction n generalizing i with
  | zero => simp [chainPre]
  | succ n ih =>
    rw [chainPre, ih (i + 1), chainPre]
    simp only [show i + 1 + n = i + (n + 1) by omega, List.cons_append]

theorem chainPost_succ (c seq : Nat → Wire) (i n : Nat) :
    chainPost c seq i (n + 1) = [.pop (c (i + n)) (seq (i + n)) (c (i + n + 1))] ++ chainPost c seq i n := by
  induction n generalizing i with
  | zero => simp [chainPost]
  | succ n ih =>
    rw [chainPost, ih (i + 1), chainPost]
    simp only [show i + 1 + n = i + (n + 1) by omega, List.append_assoc]

theorem chainH20_pos : ∀ j : Fin 10, 1 ≤ chainH20 (start20 j) := by decide

theorem chain20_split (j : Fin 10) : chainMid20 (start20 j) =
    chainHead20 (start20 j) ++ (linkOld20 (start20 j) ++ chainTail20 (start20 j)) := by
  have hH := chainH20_pos j
  generalize start20 j = s at hH ⊢
  have e : chainMid20 s = chainG (storeWire20 s) (chainSeq20 s)
      [.cx (storeWire20 s (chainH20 s - 1 + 1 + 1)) 1557, .x 1557] 1 (chainH20 s - 1 + 1) := by
    rw [Nat.sub_add_cancel hH]; rfl
  rw [e, chainG_split, chainPre_succ, chainPost_succ]
  have h1 : 1 + (chainH20 s - 1) = chainH20 s := by omega
  simp only [chainHead20, chainTail20, linkOld20, h1, Nat.sub_add_cancel hH, List.append_assoc,
    List.cons_append, List.nil_append]

/-- The link wires are distinct (`x ≠ t`, `y ≠ t`, `x ≠ 1557`, `y ≠ 1557`, `t ≠ 1557`). -/
theorem link20_distinct : ∀ j : Fin 10,
    let s := start20 j
    storeWire20 s (chainH20 s) ≠ storeWire20 s (chainH20 s + 1) ∧
    chainSeq20 s (chainH20 s) ≠ storeWire20 s (chainH20 s + 1) ∧
    storeWire20 s (chainH20 s) ≠ 1557 ∧ chainSeq20 s (chainH20 s) ≠ 1557 ∧
    storeWire20 s (chainH20 s + 1) ≠ 1557 := by
  decide +kernel

/-- A short list of original-tail gates that already carry every new wire. -/
def tailWitness20 (s : Nat) : List Gate :=
  leaveFix11_20 s ++ leaveFix12_20 s ++ linkOld20 s ++ lowOld20 s ++ closeFlag20 s

/-- replay relief (helper-field): list membership as one bit test of a cached mask. -/
private theorem fieldHs20w_contains_mask (l : List Wire) (q : Wire) :
    l.contains q = (StairLoan.maskOf l).testBit q := by
  rw [StairLoan.testBit_maskOf]
  cases h : l.contains q <;> simp_all

theorem sel20_wires : ∀ j : Fin 10, (tailNew20 (start20 j)).all (fun g =>
    g.wires.all (fun q => ((tailWitness20 (start20 j)).flatMap Gate.wires).contains q)) = true := by
  (simp only [fieldHs20w_contains_mask]; decide +kernel)

theorem normalizedAfterParts (s : Nat) :
    afterRow s = fix8P20 s ++ joinCore s ++ copyCompanion s ++ afterRest s := by
  have last : fix10 s = fix10P20 s ++ copyCompanion s := rfl
  simp [afterRow, tailD0, tailD1, joinCore, afterRest, last, List.append_assoc]

open Arithmetic GateMirror Partial
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

private def oldG2Gates (w : Wire → Wire) : List Gate :=
  [.cx (w 1) (w 2), .x (w 2), .ccx (w 0) (w 1) (w 2), .make (w 3) (w 4) (w 5),
   .ccx (w 5) (w 1) (w 2), .pop (w 3) (w 4) (w 5)]

private def newG2Gates (w : Wire → Wire) : List Gate :=
  [.make (w 3) (w 4) (w 5), .cx (w 0) (w 5), .make (w 5) (w 1) (w 2),
   .cx (w 0) (w 5), .pop (w 3) (w 4) (w 5), .cx (w 1) (w 2), .x (w 2)]

private def entryHead (s : Nat) : List Gate :=
  let h := sbP20 s
  commonEntry s ++ ((fix0P20 s h).drop 67 ++ leaveFix1_20 s) ++ fix2Prefix h

private theorem entrySplit (s : Nat) :
    beforeEntry s = entryHead s ++ oldG2Gates (g2Wire s (sbP20 s)) ++ fix2Tail s (sbP20 s) := by
  simp only [beforeEntry, headA1_20, entryHead, originalFix2Parts, oldG2Gates, List.append_assoc]

private theorem entryG2Split (s : Nat) :
    beforeEntryG2 s = entryHead s ++ newG2Gates (g2Wire s (sbP20 s)) ++ fix2Tail s (sbP20 s) := by
  simp only [beforeEntryG2, entryHead, normalizedFix2CoreParts, newG2Gates, List.append_assoc]

private theorem properSplit {a b : List Gate} (h : Proper (a ++ b)) : Proper a ∧ Proper b :=
  ⟨fun _ hg => h _ (List.mem_append_left b hg), fun _ hg => h _ (List.mem_append_right a hg)⟩

private theorem changedProper : ∀ j : Fin 10,
    let s := start20 j
    (newG2Gates (g2Wire s (sbP20 s))).all proper = true ∧
    (copyCompanion s).all proper = true := by
  decide +kernel

def tailMidX20 (s : Nat) : List Gate :=
  [.cx (e0P20 s + 3) 1560, .cx 1559 1560, .cx (e0P20 s + 4) 1559] ++
    (tailE0_20 s ++ [.cx (a0P20 s + lowsP20 s - 2) 1559])

def tailEndY20 (s : Nat) : List Gate := [.cx (a0P20 s + lowsP20 s - 2) 1559] ++ tailE1_20 s

def tailEndY20S (s : Nat) : List Gate := [.cx (a0P20 s + lowsP20 s - 2) 1559] ++ tailE1_20S s

theorem afterRest_parts (s : Nat) :
    afterRest s = leaveFix11_20 s ++ (leaveFix12S s ++ (tailMidX20 s ++ (chainMidS s ++ tailEndY20S s))) := by
  simp only [afterRest, tailMidX20, tailEndY20S, List.append_assoc]

theorem afterRestOld_parts (s : Nat) :
    afterRestOld s = leaveFix11_20 s ++ (leaveFix12_20 s ++ (tailMidX20 s ++ (chainMid20 s ++ tailEndY20 s))) := by
  simp only [afterRestOld, tailMidX20, tailEndY20, List.append_assoc]

theorem tailWitness_sub (j : Fin 10) (g : Gate) (hg : g ∈ tailWitness20 (start20 j)) :
    g ∈ afterRestOld (start20 j) := by
  have sp := chain20_split j
  have sp3 := tailE1_20_low_split j
  generalize start20 j = s at sp sp3 hg ⊢
  rw [afterRestOld_parts]
  rcases List.mem_append.mp hg with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_append_left _ h)
      · refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ ?_)))
        rw [sp]; exact List.mem_append_right _ (List.mem_append_left _ h)
    · refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ ?_))))
      rw [sp3]; exact List.mem_append_right _ (List.mem_append_left _ h)
  · refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ ?_))))
    unfold tailE1_20
    exact List.mem_append_right _ (List.mem_append_left _ h)

theorem afterRest_mem (j : Fin 10) (g : Gate) (hg : g ∈ afterRest (start20 j)) :
    g ∈ tailNew20 (start20 j) ∨ g ∈ afterRestOld (start20 j) := by
  have sp := chain20_split j
  have sp3 := tailE1_20_low_split j
  generalize start20 j = s at sp sp3 hg ⊢
  have key3 : g ∈ tailEndY20S s → g ∈ lowNew20 s ∨ g ∈ tailEndY20 s := by
    intro h
    unfold tailEndY20S at h
    unfold tailEndY20
    rw [sp3]
    rcases List.mem_append.mp h with h | h
    · exact Or.inr (List.mem_append_left _ h)
    unfold tailE1_20S at h
    rcases List.mem_append.mp h with h | h
    · exact Or.inr (List.mem_append_right _ (List.mem_append_left _ h))
    rcases List.mem_append.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h)))
  have key : g ∈ leaveFix12S s → g ∈ sel20Recv s ∨ g ∈ leaveFix12_20 s := by
    intro h
    rcases List.mem_append.mp h with h | h
    · exact Or.inr (List.mem_of_mem_take h)
    rcases List.mem_append.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_of_mem_drop h)
  have key2 : g ∈ chainMidS s → g ∈ linkNew20 s ∨ g ∈ chainMid20 s := by
    intro h
    rw [sp]
    rcases List.mem_append.mp h with h | h
    · exact Or.inr (List.mem_append_left _ h)
    rcases List.mem_append.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_append_right _ (List.mem_append_right _ h))
  show g ∈ sel20Recv s ++ linkNew20 s ++ lowNew20 s ∨ _
  rw [afterRest_parts] at hg
  rw [afterRestOld_parts]
  rcases List.mem_append.mp hg with h | h
  · exact Or.inr (List.mem_append_left _ h)
  rcases List.mem_append.mp h with h | h
  · rcases key h with h' | h'
    · exact Or.inl (List.mem_append_left _ (List.mem_append_left _ h'))
    · exact Or.inr (List.mem_append_right _ (List.mem_append_left _ h'))
  rcases List.mem_append.mp h with h | h
  · exact Or.inr (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))
  rcases List.mem_append.mp h with h | h
  · rcases key2 h with h' | h'
    · exact Or.inl (List.mem_append_left _ (List.mem_append_right _ h'))
    · exact Or.inr (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_left _ h'))))
  · rcases key3 h with h' | h'
    · exact Or.inl (List.mem_append_right _ h')
    · exact Or.inr (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ h'))))

theorem properAfterRest (j : Fin 10) (old : Proper (afterRestOld (start20 j))) :
    Proper (afterRest (start20 j)) := fun g hg =>
  (afterRest_mem j g hg).elim (fun h => List.all_eq_true.mp (sel20_proper j) g h) (fun h => old g h)

theorem allWAfterRest {P : Wire → Prop} (j : Fin 10) (old : AllW P (afterRestOld (start20 j))) :
    AllW P (afterRest (start20 j)) := by
  intro g hg q hq
  rcases afterRest_mem j g hg with h | h
  · have found := List.all_eq_true.mp (List.all_eq_true.mp (sel20_wires j) g h) q hq
    obtain ⟨k, hk, hw⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp found)
    exact old k (tailWitness_sub j k hk) q hw
  · exact old g h q hq

theorem properNormalizedRows (j : Fin 10)
    (before : Proper (TrimHigh.beforeWideTrim (start20 j))) (after : Proper (afterRow20 (start20 j))) :
    Proper (beforeRow (start20 j)) ∧ Proper (afterRow (start20 j)) := by
  obtain ⟨g2, copy⟩ := changedProper j
  have properG2 := List.all_eq_true.mp g2
  have properCopy := List.all_eq_true.mp copy
  rw [wideTrimParts, entrySplit] at before
  rw [afterParts] at after
  obtain ⟨entry, rest⟩ := properSplit before
  obtain ⟨headThroughG2, suffix⟩ := properSplit entry
  obtain ⟨head, _⟩ := properSplit headThroughG2
  obtain ⟨joinPrefix, tail⟩ := properSplit after
  obtain ⟨gluePrefix, join⟩ := properSplit joinPrefix
  obtain ⟨early, _⟩ := properSplit gluePrefix
  rw [normalizedBeforeParts, entryG2Split, normalizedAfterParts]
  exact ⟨proper_append (proper_append (proper_append (proper_append head properG2) suffix) properCopy) rest,
    proper_append (proper_append (proper_append early join) properCopy) (properAfterRest j tail)⟩

private theorem g2AllW {P : Wire → Prop} (w : Wire → Wire) (old : AllW P (oldG2Gates w)) :
    AllW P (newG2Gates w) := by
  have hSide := old (.ccx (w 0) (w 1) (w 2)) (by simp [oldG2Gates])
  have hFar := old (.make (w 3) (w 4) (w 5)) (by simp [oldG2Gates])
  have h0 := hSide (w 0) (by simp [Gate.wires])
  have h1 := hSide (w 1) (by simp [Gate.wires])
  have h2 := hSide (w 2) (by simp [Gate.wires])
  have h3 := hFar (w 3) (by simp [Gate.wires])
  have h4 := hFar (w 4) (by simp [Gate.wires])
  have h5 := hFar (w 5) (by simp [Gate.wires])
  intro g hg q hq
  simp only [newG2Gates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq <;>
    rcases hq with rfl | rfl | rfl <;> assumption

private theorem copyAllW {P : Wire → Prop} (s : Nat)
    (a : P (a0P20 s - 1)) (b : P (b0P20 s - 1)) : AllW P (copyCompanion s) := by
  intro g hg q hq
  simp only [copyCompanion, List.mem_singleton] at hg
  subst g
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> assumption

theorem allWNormalizedBefore {P : Wire → Prop} (s : Nat) (old : AllW P (TrimHigh.beforeWideTrim s)) :
    AllW P (beforeRow s) := by
  let h := sbP20 s
  rw [wideTrimParts, entrySplit] at old
  rcases allW_append_iff.mp old with ⟨entry, rest⟩
  rcases allW_append_iff.mp entry with ⟨headThroughG2, tail⟩
  rcases allW_append_iff.mp headThroughG2 with ⟨head, glue⟩
  have prefixW := (allW_append_iff.mp (show AllW P (entryHead s) from head)).2
  have aAt : .cx (s + h + 36) 1557 ∈ fix2Tail s h := by
    simp only [fix2Tail, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]
  have bAt : .x (h + 786) ∈ fix2Prefix h := by
    unfold fix2Prefix
    apply List.mem_append_left
    change .x (h + 786) ∈ ((List.range 20).map (h + 786 + ·)).map Gate.x
    exact List.mem_map.mpr ⟨h + 786, List.mem_map.mpr ⟨0, by simp, by simp⟩, rfl⟩
  have aWire : a0P20 s - 1 = s + h + 36 := by unfold a0P20; omega
  have bWire : b0P20 s - 1 = h + 786 := by unfold b0P20; omega
  have a := tail _ aAt (s + h + 36) (by simp [Gate.wires])
  have b := prefixW _ bAt (h + 786) (by simp [Gate.wires])
  have copy := copyAllW (P := P) s (by simpa only [aWire] using a) (by simpa only [bWire] using b)
  rw [normalizedBeforeParts, entryG2Split]
  exact allW_append (allW_append (allW_append (allW_append head (g2AllW _ glue)) tail) copy) rest

theorem allWNormalizedAfter {P : Wire → Prop} (j : Fin 10) (old : AllW P (afterRow20 (start20 j))) :
    AllW P (afterRow (start20 j)) := by
  let s := start20 j
  rw [afterParts] at old
  rcases allW_append_iff.mp old with ⟨joinPrefix, rest⟩
  rcases allW_append_iff.mp joinPrefix with ⟨gluePrefix, join⟩
  rcases allW_append_iff.mp gluePrefix with ⟨early, glue⟩
  have aAt : .cx (a0P20 s - 1) 1557 ∈ afterRestOld s := by
    simp only [afterRestOld, tailE0_20, lowRest20_pub, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, true_or, or_true]
  have bAt : .ccx (tagsP20.getD 0 0) (bankW20 s 0) (b0P20 s - 1) ∈ glueG3_20 s := by
    simp [glueG3_20]
  have a := rest _ aAt (a0P20 s - 1) (by simp [Gate.wires])
  have b := glue _ bAt (b0P20 s - 1) (by simp [Gate.wires])
  rw [normalizedAfterParts]
  exact allW_append (allW_append (allW_append early join) (copyAllW s a b)) (allWAfterRest j rest)

end WideSelectorNormalized

def leaveP20BaselineRed (j : Fin 10) : Program :=
  let s := start20 j
  GateMirror.forward (TrimHigh.beforeWideTrim s) ++ barrel20 s false ++ GateMirror.forward (afterRow20 s)

def leaveInvP20BaselineRed (j : Fin 10) : Program :=
  let s := start20 j
  inverse (afterRow20 s) ++ barrel20 s true ++ inverse (TrimHigh.beforeWideTrim s)

def leaveP20Red (j : Fin 10) : Program :=
  let s := start20 j
  GateMirror.forward (WideSelectorNormalized.beforeRow s) ++ barrel20 s false ++ GateMirror.forward (WideSelectorNormalized.afterRow s)

def leaveInvP20Red (j : Fin 10) : Program :=
  let s := start20 j
  inverse (WideSelectorNormalized.afterRow s) ++ barrel20 s true ++ inverse (WideSelectorNormalized.beforeRow s)

namespace TrimHigh
open Arithmetic Partial GateMirror
theorem reducedWideCounts (j : Fin 10) :
    let saving := if selected (start20 j) then 1 else 0
    toffoliCount (leaveP20BaselineRed j) + saving = toffoliCount (leaveP20RedOriginal j) ∧
    toffoliCount (leaveInvP20BaselineRed j) + saving = toffoliCount (leaveInvP20RedOriginal j) ∧
    measurementCount (leaveP20BaselineRed j) + saving = measurementCount (leaveP20RedOriginal j) ∧
    measurementCount (leaveInvP20BaselineRed j) + saving = measurementCount (leaveInvP20RedOriginal j) ∧
    Challenge.gateSlots (leaveP20BaselineRed j) + 6 * saving = Challenge.gateSlots (leaveP20RedOriginal j) ∧
    Challenge.gateSlots (leaveInvP20BaselineRed j) + 6 * saving = Challenge.gateSlots (leaveInvP20RedOriginal j) := by
  obtain ⟨a,b,c,d,e,f⟩ := core_counts j
  simp only [leaveP20BaselineRed,leaveInvP20BaselineRed,leaveP20RedOriginal,leaveInvP20RedOriginal,
    beforeWideTrim,before_split,fwAppend,DeadJoin.inverse_append,toffoliCount_append,
    measurementCount_append,Challenge.gateSlots_append]
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩


end TrimHigh

theorem fix0P20_split5 (s h : Nat) :
    fix0P20 s h = firstRows20 s h ++ (cell21_20 s h ++ (headEnd20 s h ++
      ([.ccx (s + 35) (h + 807) (s + h + 57)] ++ (fix0P20 s h).drop 67))) := rfl

theorem leaveBefore20_split4 (s : Nat) :
    let h := sbP20 s
    leaveBefore20 s = firstRows20 s h ++ (cell21_20 s h ++ (headEnd20 s h ++
      ([.ccx (s + 35) (h + 807) (s + h + 57)] ++ (headA1_20 s ++
        ([.make (h + 1582) (h + 1583) 1559] ++ (headC0_20 s ++
          ([.cx (a0P20 s - 1 + 0) (e0P20 s + 6), .ccx (tagsP20.getD 0 0) (e0P20 s + 6) (a0P20 s - 1 + 0),
            .cx (a0P20 s - 1 + 0) (e0P20 s + 6)] ++ headC1_20 s))))))) := by
  have h5 : rowGates (e0P20 s + 6) (moveRows20 s) =
      [.cx (a0P20 s - 1 + 0) (e0P20 s + 6), .ccx (tagsP20.getD 0 0) (e0P20 s + 6) (a0P20 s - 1 + 0),
       .cx (a0P20 s - 1 + 0) (e0P20 s + 6)] ++ rowGates (e0P20 s + 6) ((moveRows20 s).drop 1) := rfl
  unfold leaveBefore20 leaveFix3_20 leaveFix5Move20 headA1_20 headC0_20 headC1_20
  dsimp only
  conv_lhs => rw [fix0P20_split5 s (sbP20 s), h5]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem columnsP20_snoc (s : Nat) (hL : lowsP20 s ≤ 21) :
    columnsP20 s = colsC20 s ++ [⟨false, none, a0P20 s - 1 + 21, bankW20 s 21⟩] := by
  unfold columnsP20 colsC20
  rw [show (22 : Nat) = 21 + 1 from rfl, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi; simp [hi]
  · simp [Nat.not_lt.mpr hL]

theorem storeWire20_01 (s : Nat) : storeWire20 s 0 = 1558 ∧ storeWire20 s 1 = 1559 := by
  unfold storeWire20 e0P20; dsimp only; constructor <;> (split_ifs <;> (try unfold Wire at *; omega))

theorem leaveAfter20_split4_red (s : Nat) (hL : lowsP20 s ≤ 21) :
    let top := a0P20 s + lowsP20 s - 2
    leaveAfter20 s = tailD0_20 s ++ (pairGM false 1624 (a0P20 s - 1 + 21) (bankW20 s 21) ++
      (tailD1_20 s ++ ([.pop (e0P20 s + 3) (e0P20 s + 4) 1559] ++ (tailE0_20 s ++
        ([.make 1558 top 1559] ++ (chainMid20 s ++ ([.pop 1558 top 1559] ++ tailE1_20 s))))))) := by
  obtain ⟨hsw0, hsw1⟩ := storeWire20_01 s
  have hw : wordGM 1624 (columnsP20 s) = CRTBarrel.wordPre 1624 (colsC20 s) ++
      (pairGM false 1624 (a0P20 s - 1 + 21) (bankW20 s 21) ++ CRTBarrel.wordPost 1624 (colsC20 s)) := by
    rw [columnsP20_snoc s hL]
    exact CRTWindow.wordGM_snoc 1624 ⟨false, none, a0P20 s - 1 + 21, bankW20 s 21⟩ rfl (colsC20 s)
  have hch : chainG (storeWire20 s) (fun i => if i = 0 then a0P20 s + lowsP20 s - 2 else bankW20 s (lowsP20 s + i - 1))
      [.cx (storeWire20 s (liveW20 s - lowsP20 s + 1)) 1557, .x 1557] 0 (liveW20 s - lowsP20 s + 1) =
      [.make 1558 (a0P20 s + lowsP20 s - 2) 1559] ++ (chainMid20 s ++ [.pop 1558 (a0P20 s + lowsP20 s - 2) 1559]) := by
    simp only [chainG, chainMid20, hsw0, hsw1, Nat.zero_add, ↓reduceIte, List.cons_append, List.nil_append]
  unfold leaveAfter20 leaveJoinMove20 leaveLowStore20 leaveStoreMapped20
    tailD0_20 tailD1_20 tailE0_20 lowRest20_pub storeHead20 tailE1_20
  dsimp only
  rw [hw, hch]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem replace_four_counts
    (a b c d e x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : List Gate) {cc mk pop slots : Nat}
    (old : Counts (a ++ (x₁ ++ (b ++ (x₂ ++ (c ++ (x₃ ++ (d ++ (x₄ ++ e)))))))) cc mk pop slots)
    (removed : Counts (x₁ ++ x₂ ++ x₃ ++ x₄) 3 1 0 8)
    (added : Counts (y₁ ++ y₂ ++ y₃ ++ y₄) 0 1 2 11) :
    Counts (a ++ y₁ ++ b ++ y₂ ++ c ++ y₃ ++ d ++ y₄ ++ e) (cc - 3) mk (pop + 2) (slots + 3) := by
  obtain ⟨o₁, o₂, o₃, o₄⟩ := old
  obtain ⟨r₁, r₂, r₃, r₄⟩ := removed
  obtain ⟨n₁, n₂, n₃, n₄⟩ := added
  constructor <;> simp only [List.countP_append, List.length_append] at * <;> omega

private theorem counts_beforeRow20 (s : Nat) (hw : 1 ≤ wpP20 s) :
    Counts (beforeRow20 s) 42 (wpP20 s + 78) (wpP20 s + 59) (5 * wpP20 s + 434) := by
  let h := sbP20 s
  have old := counts_leaveBefore20 s hw
  rw [leaveBefore20_split4 s] at old
  have changed := replace_four_counts (firstRows20 s h) (headEnd20 s h)
    (headA1_20 s) (headC0_20 s) (headC1_20 s)
    (cell21_20 s h) [.ccx (s + 35) (h + 807) (s + h + 57)]
    [.make (h + 1582) (h + 1583) 1559]
    [.cx (a0P20 s - 1 + 0) (e0P20 s + 6), .ccx (tagsP20.getD 0 0) (e0P20 s + 6) (a0P20 s - 1 + 0),
      .cx (a0P20 s - 1 + 0) (e0P20 s + 6)]
    (shortCell20 s h) [.pop (s + 35) (h + 807) (s + h + 57)] [.cx (h + 1583) 1559]
    [.make (tagsP20.getD 0 0) (a0P20 s - 1) (e0P20 s + 6), .cx (e0P20 s + 6) (a0P20 s - 1)]
    old ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
  exact changed.congr rfl rfl (by omega) (by omega)

private theorem counts_afterRow20 (s : Nat) (hL1 : 2 ≤ lowsP20 s) (hL2 : lowsP20 s ≤ 21)
    (hLW : lowsP20 s ≤ liveW20 s) (hn : 2 ≤ nextWp20 s) :
    Counts (afterRow20 s) (lowsP20 s + 10) (liveW20 s + 2 * lowsP20 s - 2)
      (liveW20 s + lowsP20 s + 59) (4 * liveW20 s + 9 * lowsP20 s + 290 + 3 * nextWp20 s) := by
  have h0 := counts_leaveAfter20 s hL1 (by omega) hLW hn
  rw [leaveAfter20_split4_red s hL2] at h0
  obtain ⟨hc, hm, hp, hl⟩ := h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [afterRow20, pairGM, Bool.false_eq_true, ↓reduceIte, List.countP_append, List.countP_cons, List.countP_nil, isCCX] at hc ⊢; omega
  · simp only [afterRow20, pairGM, Bool.false_eq_true, ↓reduceIte, List.countP_append, List.countP_cons, List.countP_nil, isMake] at hm ⊢; omega
  · simp only [afterRow20, pairGM, Bool.false_eq_true, ↓reduceIte, List.countP_append, List.countP_cons, List.countP_nil, isPop] at hp ⊢; omega
  · simp only [afterRow20, pairGM, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons, List.length_nil] at hl ⊢; omega

theorem leave20Red_original_counts (j : Fin 10) :
    let s := start20 j
    toffoliCount (leaveP20RedOriginal j) = wpP20 s + liveW20 s + 3 * lowsP20 s + 128 + barrel20T s false ∧
    toffoliCount (leaveInvP20RedOriginal j) = wpP20 s + liveW20 s + 2 * lowsP20 s + 170 + barrel20T s true ∧
    measurementCount (leaveP20RedOriginal j) = wpP20 s + liveW20 s + lowsP20 s + 118 + barrel20M s false ∧
    measurementCount (leaveInvP20RedOriginal j) = wpP20 s + liveW20 s + 2 * lowsP20 s + 76 + barrel20M s true ∧
    gateSlots (leaveP20RedOriginal j) = 6 * wpP20 s + 5 * liveW20 s + 10 * lowsP20 s + 842 + 3 * nextWp20 s + barrel20Slots s false ∧
    gateSlots (leaveInvP20RedOriginal j) = 6 * wpP20 s + 5 * liveW20 s + 11 * lowsP20 s + 800 + 3 * nextWp20 s + barrel20Slots s true := by
  have hg := geom20_facts j
  have hnw : ∀ k : Fin 10, 66 ≤ nextWp20 (start20 k) ∧ lowsP20 (start20 k) ≤ 21 := by decide
  obtain ⟨bt1, bt2, bm1, bm2, bs1, bs2⟩ := (counts_beforeRow20 (start20 j) (by omega)).programs
  obtain ⟨at1, at2, am1, am2, as1, as2⟩ :=
    (counts_afterRow20 (start20 j) (by omega) (hnw j).2 hg.2.2.2.2.2.2.2.2.2.2.2.2.1 (by have := (hnw j).1; omega)).programs
  obtain ⟨f1, f2, f3⟩ := barrel20_metrics j false
  obtain ⟨g1, g2, g3⟩ := barrel20_metrics j true
  dsimp only
  simp only [leaveP20RedOriginal, leaveInvP20RedOriginal, toffoliCount_append, measurementCount_append, gateSlots_append,
    bt1, bt2, bm1, bm2, bs1, bs2, at1, at2, am1, am2, as1, as2, f1, f2, f3, g1, g2, g3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem leave20BaselineRed_counts (j : Fin 10) :
    let s := start20 j
    toffoliCount (leaveP20BaselineRed j) = TrimHigh.adjustWidth s + liveW20 s + 3 * lowsP20 s + 128 + barrel20T s false ∧
    toffoliCount (leaveInvP20BaselineRed j) = TrimHigh.adjustWidth s + liveW20 s + 2 * lowsP20 s + 170 + barrel20T s true ∧
    measurementCount (leaveP20BaselineRed j) = TrimHigh.adjustWidth s + liveW20 s + lowsP20 s + 118 + barrel20M s false ∧
    measurementCount (leaveInvP20BaselineRed j) = TrimHigh.adjustWidth s + liveW20 s + 2 * lowsP20 s + 76 + barrel20M s true ∧
    gateSlots (leaveP20BaselineRed j) = 6 * TrimHigh.adjustWidth s + 5 * liveW20 s + 10 * lowsP20 s + 842 + 3 * nextWp20 s + barrel20Slots s false ∧
    gateSlots (leaveInvP20BaselineRed j) = 6 * TrimHigh.adjustWidth s + 5 * liveW20 s + 11 * lowsP20 s + 800 + 3 * nextWp20 s + barrel20Slots s true := by
  obtain ⟨a,b,c,d,e,f⟩ := leave20Red_original_counts j
  obtain ⟨a',b',c',d',e',f'⟩ := TrimHigh.reducedWideCounts j
  obtain ⟨w,ws⟩ := TrimHigh.widthDeltas j
  dsimp only
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

namespace WideSelectorNormalized
open Arithmetic Partial GateMirror
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

open Challenge

def countedLeave (j : Fin 10) : Program :=
  let s := start20 j
  GateMirror.forward (beforeRow s) ++ barrel20 s false ++ GateMirror.forward (afterRow s)

def countedUnleave (j : Fin 10) : Program :=
  let s := start20 j
  inverse (afterRow s) ++ barrel20 s true ++ inverse (beforeRow s)

private def oldG2 (s h : Nat) : List Gate :=
  [.cx 1575 1556, .x 1556, .ccx (h + 1583) 1575 1556, .make (h + 1582) (OB5.sig (s + 19) (s + 1044)) 1576,
    .ccx 1576 1575 1556, .pop (h + 1582) (OB5.sig (s + 19) (s + 1044)) 1576]

private def newG2 (s h : Nat) : List Gate :=
  [.make (h + 1582) (OB5.sig (s + 19) (s + 1044)) 1576,
    .cx (h + 1583) 1576, .make 1576 1575 1556, .cx (h + 1583) 1576,
    .pop (h + 1582) (OB5.sig (s + 19) (s + 1044)) 1576, .cx 1575 1556, .x 1556]

private def sharedFix2 (s h : Nat) (glue : List Gate) : List Gate :=
  let bs := (List.range 20).map (h + 786 + ·)
  let latchMake := .make (h + 786) (h + 787) 1557 ::
    ((List.range 18).map fun i => .make (1557 + i) (h + 788 + i) (1558 + i))
  let latchPop := ((List.range 18).map fun i => .pop (1557 + i) (h + 788 + i) (1558 + i)).reverse ++
    [.pop (h + 786) (h + 787) 1557]
  let maskMake := (List.range 19).map fun i => .make (h + 786 + i) (1557 + i) (1558 + i)
  let maskPop := ((List.range 18).map fun i =>
    [.pop (h + 787 + i) (1558 + i) (1559 + i), .cx (1558 + i) (h + 787 + i)]).reverse.flatten
  let erasePop := (List.range 19).map fun i => .pop 1556 (s + h + 37 + i) (h + 787 + i)
  xsG bs ++ latchMake ++ glue ++ latchPop ++ xsG bs.reverse ++
  [.x 1557, .cx (s + h + 36) 1557] ++ maskMake ++ [.cx 1576 (h + 805)] ++ maskPop ++ erasePop ++
  [.pop (h + 786) 1557 1558, .cx (s + h + 36) 1557, .x 1557]

private def firstCopy (s h : Nat) : List Gate := [.cx (s + h + 36) (h + 786)]

private theorem oldFix2Shape (s h : Nat) :
    fix2P20 s h = sharedFix2 s h (oldG2 s h) := by
  unfold fix2P20 sharedFix2 oldG2
  rfl

private theorem newFix2Shape (s h : Nat) :
    fix2Core s h = sharedFix2 s h (newG2 s h) := by
  unfold fix2Core sharedFix2 newG2
  rfl

private theorem oldG2Counts (s h : Nat) :
    Counts (oldG2 s h) 2 1 1 6 := ⟨rfl, rfl, rfl, rfl⟩

private theorem newG2Counts (s h : Nat) :
    Counts (newG2 s h) 0 2 1 7 := ⟨rfl, rfl, rfl, rfl⟩

private theorem copyCounts (s h : Nat) :
    Counts (firstCopy s h) 0 0 0 1 := ⟨rfl, rfl, rfl, rfl⟩

private theorem oldGlueCounts (s : Nat) :
    Counts (glueG3_20 s) 1 0 0 3 := ⟨rfl, rfl, rfl, rfl⟩

private theorem oldClearCounts (s : Nat) :
    Counts (fix10P20 s) 0 0 0 4 := ⟨rfl, rfl, rfl, rfl⟩

private theorem newClearCounts (s : Nat) :
    Counts (fix10 s) 0 0 0 5 := ⟨rfl, rfl, rfl, rfl⟩

private theorem fix2MetricChange (metric : List Gate → Nat)
    (additive : ∀ a b, metric (a ++ b) = metric a + metric b) (s h : Nat) :
    metric (fix2 s h) + metric (oldG2 s h) =
      metric (fix2P20 s h) + metric (newG2 s h) + metric (firstCopy s h) := by
  rw [show fix2 s h = fix2Core s h ++ firstCopy s h from rfl, newFix2Shape, oldFix2Shape]
  simp only [sharedFix2, additive]
  omega

attribute [local irreducible] fix2 fix2P20 oldG2 newG2 firstCopy glueG3_20 fix10 fix10P20

private theorem gateMetricChange (metric : List Gate → Nat)
    (additive : ∀ a b, metric (a ++ b) = metric a + metric b) (s : Nat)
    (shape : leaveFix12_20 s = (leaveFix12_20 s).take 21 ++ sel20Pop s :: (leaveFix12_20 s).drop 22)
    (shape2 : chainMid20 s = chainHead20 s ++ (linkOld20 s ++ chainTail20 s))
    (shape3 : tailE1_20 s = lowPre20 s ++ (lowOld20 s ++ (lowPost20 s ++ (leaveLowClose20 s ++ leaveClose20 s)))) :
    metric (beforeRow s) + metric (afterRow s) +
        (metric (oldG2 s (sbP20 s)) + metric (glueG3_20 s) + metric (fix10P20 s) + metric [sel20Pop s] +
          metric (linkOld20 s) + metric (lowOld20 s)) =
      metric (TrimHigh.beforeWideTrim s) + metric (afterRow20 s) +
        (metric (newG2 s (sbP20 s)) + metric (firstCopy s (sbP20 s)) + metric (fix10 s) +
          metric (sel20Recv s) + metric (linkNew20 s) + metric (lowNew20 s)) := by
  have fix := fix2MetricChange metric additive s (sbP20 s)
  have sh := congrArg metric shape
  rw [additive, show sel20Pop s :: (leaveFix12_20 s).drop 22 = [sel20Pop s] ++ (leaveFix12_20 s).drop 22 from rfl,
    additive] at sh
  have sh2 := congrArg metric shape2
  rw [additive, additive] at sh2
  have sh3 := congrArg metric shape3
  rw [additive, additive, additive, additive] at sh3
  simp only [beforeRow, TrimHigh.beforeWideTrim, TrimHigh.beforeCore, headC1Trim,
    headA1_20, afterRow, afterRow20, tailD0, tailD0_20,
    tailD1, tailD1_20, leaveFix12S, chainMidS, tailE1_20S, additive]
  omega

attribute [local irreducible] beforeRow TrimHigh.beforeWideTrim afterRow afterRow20 barrel20

private theorem popCounts (s : Nat) : Counts [sel20Pop s] 0 0 1 1 := ⟨rfl, rfl, rfl, rfl⟩

private theorem recvCounts (s : Nat) : Counts (sel20Recv s) 0 0 0 11 := ⟨rfl, rfl, rfl, rfl⟩

private theorem linkOldCounts (s : Nat) : Counts (linkOld20 s) 0 1 1 4 := ⟨rfl, rfl, rfl, rfl⟩

private theorem linkNewCounts (s : Nat) : Counts (linkNew20 s) 0 1 0 2 := ⟨rfl, rfl, rfl, rfl⟩

private theorem lowOldCounts (s : Nat) : Counts (lowOld20 s) 0 1 1 4 := ⟨rfl, rfl, rfl, rfl⟩

private theorem lowNewCounts (s : Nat) : Counts (lowNew20 s) 0 0 1 2 := ⟨rfl, rfl, rfl, rfl⟩

theorem normalizedCounts (j : Fin 10) :
    toffoliCount (countedLeave j) + 3 = toffoliCount (leaveP20BaselineRed j) ∧
    toffoliCount (countedUnleave j) + 5 = toffoliCount (leaveInvP20BaselineRed j) ∧
    measurementCount (countedLeave j) + 2 = measurementCount (leaveP20BaselineRed j) ∧
    measurementCount (countedUnleave j) = measurementCount (leaveInvP20BaselineRed j) ∧
    gateSlots (countedLeave j) = gateSlots (leaveP20BaselineRed j) + 4 ∧
    gateSlots (countedUnleave j) = gateSlots (leaveInvP20BaselineRed j) + 6 := by
  have shape := sel20_split j
  have shape2 := chain20_split j
  have shape3 := tailE1_20_low_split j
  simp only [countedLeave, countedUnleave, leaveP20BaselineRed, leaveInvP20BaselineRed,
    toffoliCount_append, measurementCount_append, gateSlots_append, toffoli_forward,
    toffoli_inverse, meas_forward, meas_inverse, slots_forward, slots_inverse]
  generalize start20 j = s at shape shape2 shape3 ⊢
  have cc := gateMetricChange (fun gs => gs.countP isCCX) (fun _ _ => List.countP_append) s shape shape2 shape3
  have mk := gateMetricChange (fun gs => gs.countP isMake) (fun _ _ => List.countP_append) s shape shape2 shape3
  have pop := gateMetricChange (fun gs => gs.countP isPop) (fun _ _ => List.countP_append) s shape shape2 shape3
  have len := gateMetricChange List.length (fun _ _ => List.length_append) s shape shape2 shape3
  have oldG2Spec := oldG2Counts s (sbP20 s)
  have newG2Spec := newG2Counts s (sbP20 s)
  have copySpec := copyCounts s (sbP20 s)
  simp only [oldG2Spec.ccx, newG2Spec.ccx, copySpec.ccx, (popCounts s).ccx, (recvCounts s).ccx, (linkOldCounts s).ccx, (linkNewCounts s).ccx,
    (lowOldCounts s).ccx, (lowNewCounts s).ccx,
    (oldGlueCounts s).ccx, (oldClearCounts s).ccx, (newClearCounts s).ccx] at cc
  simp only [oldG2Spec.make, newG2Spec.make, copySpec.make, (popCounts s).make, (recvCounts s).make, (linkOldCounts s).make, (linkNewCounts s).make,
    (lowOldCounts s).make, (lowNewCounts s).make,
    (oldGlueCounts s).make, (oldClearCounts s).make, (newClearCounts s).make] at mk
  simp only [oldG2Spec.pop, newG2Spec.pop, copySpec.pop, (popCounts s).pop, (recvCounts s).pop, (linkOldCounts s).pop, (linkNewCounts s).pop,
    (lowOldCounts s).pop, (lowNewCounts s).pop,
    (oldGlueCounts s).pop, (oldClearCounts s).pop, (newClearCounts s).pop] at pop
  simp only [oldG2Spec.len, newG2Spec.len, copySpec.len, (popCounts s).len, (recvCounts s).len, (linkOldCounts s).len, (linkNewCounts s).len,
    (lowOldCounts s).len, (lowNewCounts s).len,
    (oldGlueCounts s).len, (oldClearCounts s).len, (newClearCounts s).len] at len
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end WideSelectorNormalized

theorem leave20Red_counts (j : Fin 10) :
    let s := start20 j
    toffoliCount (leaveP20Red j) = TrimHigh.adjustWidth s + liveW20 s + 3 * lowsP20 s + 125 + barrel20T s false ∧
    toffoliCount (leaveInvP20Red j) = TrimHigh.adjustWidth s + liveW20 s + 2 * lowsP20 s + 165 + barrel20T s true ∧
    measurementCount (leaveP20Red j) = TrimHigh.adjustWidth s + liveW20 s + lowsP20 s + 116 + barrel20M s false ∧
    measurementCount (leaveInvP20Red j) = TrimHigh.adjustWidth s + liveW20 s + 2 * lowsP20 s + 76 + barrel20M s true ∧
    gateSlots (leaveP20Red j) = 6 * TrimHigh.adjustWidth s + 5 * liveW20 s + 10 * lowsP20 s + 846 + 3 * nextWp20 s + barrel20Slots s false ∧
    gateSlots (leaveInvP20Red j) = 6 * TrimHigh.adjustWidth s + 5 * liveW20 s + 11 * lowsP20 s + 806 + 3 * nextWp20 s + barrel20Slots s true := by
  have old := leave20BaselineRed_counts j
  have diff := WideSelectorNormalized.normalizedCounts j
  have f : WideSelectorNormalized.countedLeave j = leaveP20Red j := rfl
  have r : WideSelectorNormalized.countedUnleave j = leaveInvP20Red j := rfl
  rw [f, r] at diff
  dsimp only at old ⊢
  obtain ⟨tF, tR, mF, mR, sF, sR⟩ := old
  obtain ⟨dtF, dtR, dmF, dmR, dsF, dsR⟩ := diff
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem red20_patches_proper : ∀ j : Fin 10,
    let s := start20 j; let h := sbP20 s; let top := a0P20 s + lowsP20 s - 2
    (shortCell20 s h).all proper = true ∧
    proper (.pop (s + 35) (h + 807) (s + h + 57)) = true ∧
    proper (.cx (h + 1583) 1559) = true ∧
    proper (.make (tagsP20.getD 0 0) (a0P20 s - 1) (e0P20 s + 6)) = true ∧
    proper (.cx (e0P20 s + 6) (a0P20 s - 1)) = true ∧
    proper (.cx (e0P20 s + 4) 1559) = true ∧
    proper (.cx top 1559) = true := by
  decide +kernel

theorem beforeRow20_allW {P : Wire → Prop} (j : Fin 10) (h : AllW P (leaveBefore20 (start20 j))) :
    AllW P (beforeRow20 (start20 j)) := by
  let s := start20 j; let b := sbP20 s
  have hsp : leaveBefore20 s = firstRows20 s b ++ (cell21_20 s b ++ (headEnd20 s b ++
      ([.ccx (s + 35) (b + 807) (s + b + 57)] ++ (headA1_20 s ++
        ([.make (b + 1582) (b + 1583) 1559] ++ (headC0_20 s ++
          ([.cx (a0P20 s - 1 + 0) (e0P20 s + 6), .ccx (tagsP20.getD 0 0) (e0P20 s + 6) (a0P20 s - 1 + 0),
            .cx (a0P20 s - 1 + 0) (e0P20 s + 6)] ++ headC1_20 s))))))) := leaveBefore20_split4 s
  have h1 := h
  rw [hsp] at h1
  simp only [allW_append_iff] at h1
  have hz : P (b + 1584) := h1.1 (.cx (s + b + 57) (b + 1584)) (by simp [firstRows20, fix0P20]) _ (by simp [Gate.wires])
  have hc := h1.2.1 (.ccx (s + 35) (b + 806) (s + b + 56)) (by simp [cell21_20])
  have hs35 : P (s + 35) := hc (s + 35) (by simp [Gate.wires])
  have hb806 : P (b + 806) := hc (b + 806) (by simp [Gate.wires])
  have ha56 : P (s + b + 56) := hc (s + b + 56) (by simp [Gate.wires])
  have hshort : AllW P (shortCell20 s b) := by
    intro g hg q hq; simp only [shortCell20, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq <;>
      rcases hq with rfl | rfl | rfl <;> assumption
  have hpop : AllW P [.pop (s + 35) (b + 807) (s + b + 57)] := by
    intro g hg q hq; simp only [List.mem_singleton] at hg; subst hg
    exact h1.2.2.2.1 (.ccx (s + 35) (b + 807) (s + b + 57)) List.mem_cons_self q hq
  have hflag : AllW P [.cx (b + 1583) 1559] := by
    intro g hg q hq; simp only [List.mem_singleton] at hg; subst hg
    exact h1.2.2.2.2.2.1 (.make (b + 1582) (b + 1583) 1559) List.mem_cons_self q (by simp [Gate.wires] at hq ⊢; tauto)
  have hrow0 : AllW P [.make (tagsP20.getD 0 0) (a0P20 s - 1) (e0P20 s + 6), .cx (e0P20 s + 6) (a0P20 s - 1)] := by
    have hr := h1.2.2.2.2.2.2.2.1 (.ccx (tagsP20.getD 0 0) (e0P20 s + 6) (a0P20 s - 1 + 0)) (by simp)
    intro g hg q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq <;>
      rcases hq with rfl | rfl | rfl <;> exact hr _ (by simp [Gate.wires])
  change AllW P (firstRows20 s b ++ shortCell20 s b ++ headEnd20 s b ++
    [.pop (s + 35) (b + 807) (s + b + 57)] ++ headA1_20 s ++ [.cx (b + 1583) 1559] ++ headC0_20 s ++
    [.make (tagsP20.getD 0 0) (a0P20 s - 1) (e0P20 s + 6), .cx (e0P20 s + 6) (a0P20 s - 1)] ++ headC1_20 s)
  simp only [allW_append_iff]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨h1.1, hshort⟩, h1.2.2.1⟩, hpop⟩, h1.2.2.2.2.1⟩, hflag⟩, h1.2.2.2.2.2.2.1⟩, hrow0⟩, h1.2.2.2.2.2.2.2.2⟩

theorem afterRow20_allW {P : Wire → Prop} (j : Fin 10) (h : AllW P (leaveAfter20 (start20 j))) :
    AllW P (afterRow20 (start20 j)) := by
  have hL : lowsP20 (start20 j) ≤ 21 := by
    have : ∀ k : Fin 10, lowsP20 (start20 k) ≤ 21 := by decide
    exact this j
  let s := start20 j; let top := a0P20 s + lowsP20 s - 2
  have h1 := h
  rw [leaveAfter20_split4_red s hL] at h1
  simp only [allW_append_iff] at h1
  have hfl : AllW P [.cx (e0P20 s + 4) 1559] := by
    intro g hg q hq; simp only [List.mem_singleton] at hg; subst hg
    exact h1.2.2.2.1 (.pop (e0P20 s + 3) (e0P20 s + 4) 1559) List.mem_cons_self q (by simp [Gate.wires] at hq ⊢; tauto)
  have htop : AllW P [.cx top 1559] := by
    intro g hg q hq; simp only [List.mem_singleton] at hg; subst hg
    exact h1.2.2.2.2.2.1 (.make 1558 top 1559) List.mem_cons_self q (by simp [Gate.wires] at hq ⊢; tauto)
  change AllW P (tailD0_20 s ++ tailD1_20 s ++ [.cx (e0P20 s + 4) 1559] ++ tailE0_20 s ++
    [.cx top 1559] ++ chainMid20 s ++ [.cx top 1559] ++ tailE1_20 s)
  simp only [allW_append_iff]
  exact ⟨⟨⟨⟨⟨⟨⟨h1.1, h1.2.2.1⟩, hfl⟩, h1.2.2.2.2.1⟩, htop⟩, h1.2.2.2.2.2.2.1⟩, htop⟩, h1.2.2.2.2.2.2.2.2⟩

theorem leave20Red_ok (j : Fin 10) :
    Proper (beforeRow20 (start20 j)) ∧ AllW (fun q => WindowCovered.domainW q = true) (beforeRow20 (start20 j)) ∧
    Proper (afterRow20 (start20 j)) ∧ AllW (fun q => WindowCovered.domainW q = true) (afterRow20 (start20 j)) := by
  have hb := leaveBefore20_ok j
  have ha := leaveAfter20_ok j
  obtain ⟨hps, hp1, hp2, hp3, hp4, hp5, hp6⟩ := red20_patches_proper j
  have hL : lowsP20 (start20 j) ≤ 21 := by
    have : ∀ k : Fin 10, lowsP20 (start20 k) ≤ 21 := by decide
    exact this j
  have hbp : Proper (beforeRow20 (start20 j)) := by
    have h0 := hb.1; rw [leaveBefore20_split4 (start20 j)] at h0
    have h0' := List.all_eq_true.mpr h0
    simp only [List.all_append, Bool.and_eq_true] at h0'
    apply List.all_eq_true.mp
    simp only [beforeRow20, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h0'.1, hps⟩, h0'.2.2.1⟩, hp1⟩, h0'.2.2.2.2.1⟩, hp2⟩,
      h0'.2.2.2.2.2.2.1⟩, ⟨hp3, hp4⟩⟩, h0'.2.2.2.2.2.2.2.2⟩
  have hap : Proper (afterRow20 (start20 j)) := by
    have h0 := ha.1; rw [leaveAfter20_split4_red (start20 j) hL] at h0
    have h0' := List.all_eq_true.mpr h0
    simp only [List.all_append, Bool.and_eq_true] at h0'
    apply List.all_eq_true.mp
    simp only [afterRow20, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨h0'.1, h0'.2.2.1⟩, hp5⟩, h0'.2.2.2.2.1⟩, hp6⟩, h0'.2.2.2.2.2.2.1⟩, hp6⟩,
      h0'.2.2.2.2.2.2.2.2⟩
  exact ⟨hbp, beforeRow20_allW j hb.2, hap, afterRow20_allW j ha.2⟩

theorem leave20Red_phys (j : Fin 10) :
    GatePhysical (leaveP20Red j) ∧ GatePhysical (leaveInvP20Red j) := by
  have ok := leave20Red_ok j
  obtain ⟨bef, aft⟩ := WideSelectorNormalized.properNormalizedRows j (TrimHigh.beforeProper j ok.1) ok.2.2.1
  have pb := physical_of_proper _ bef
  have pa := physical_of_proper _ aft
  exact ⟨WindowPhysicalW.appP (WindowPhysicalW.appP pb.1 (barrel20_phys j false)) pa.1,
    WindowPhysicalW.appP (WindowPhysicalW.appP pa.2 (barrel20_phys j true)) pb.2⟩

theorem leave20Red_cov (j : Fin 10) :
    WindowCovered.CoveredW (leaveP20Red j) ∧ WindowCovered.CoveredW (leaveInvP20Red j) := by
  have ok := leave20Red_ok j
  obtain ⟨bf, bi⟩ := allW_programs (WideSelectorNormalized.allWNormalizedBefore _ (TrimHigh.before_allW j ok.2.1))
  obtain ⟨af, ai⟩ := allW_programs (WideSelectorNormalized.allWNormalizedAfter j ok.2.2.2)
  exact ⟨WindowCovered.appW (WindowCovered.appW bf (barrel20_cov j false)) af,
    WindowCovered.appW (WindowCovered.appW ai (barrel20_cov j true)) bi⟩


/-! ### Section 3: 20-tick block 10-tick archive (`archiveLoadP20` / `archiveRestoreP20`) -/

def archScratch20 (s k : Nat) : Wire :=
  let ne0 := nextE0_20 s
  if 1556 + k < ne0 then 1556 + k else 1566 + k

def loadPorts20 (s : Nat) : List Wire :=
  cellsLoadP (s + 20) ++ [nextE0_20 s + 6, nextE0_20 s + 7, nextE0_20 s + 8] ++
    (List.range 132).map (archScratch20 s)

def restorePorts20 (s : Nat) : List Wire :=
  cellsRestoreP (s + 20) ++ (List.range 134).map (archScratch20 s)

def archiveLoadP20 (j : Fin 10) (d : Bool) : Program :=
  renameProgram (fun q => (loadPorts20 (start20 j)).getD q 0)
    (if d then ReducedWindowArchives.load0 else ReducedWindowArchives.load1) ++ moveLoadP (start20 j + 20)

def archiveRestoreP20 (j : Fin 10) (d : Bool) : Program :=
  renameProgram (fun q => (restorePorts20 (start20 j)).getD q 0)
    (if d then ReducedWindowArchives.restore0 else ReducedWindowArchives.restore1) ++
    moveRestoreP (start20 j + 20) (nextE0_20 (start20 j) + 6)

theorem archive20_counts (j : Fin 10) (d : Bool) :
    toffoliCount (archiveLoadP20 j d) = toffoliCount (archiveLoad240 d) ∧
    measurementCount (archiveLoadP20 j d) = measurementCount (archiveLoad240 d) ∧
    gateSlots (archiveLoadP20 j d) = gateSlots (archiveLoad240 d) ∧
    toffoliCount (archiveRestoreP20 j d) = toffoliCount (archiveRestore240 d) ∧
    measurementCount (archiveRestoreP20 j d) = measurementCount (archiveRestore240 d) ∧
    gateSlots (archiveRestoreP20 j d) = gateSlots (archiveRestore240 d) := by
  have r1 : ∀ (f : Wire → Wire) (p : Program), toffoliCount (renameProgram f p) = toffoliCount p :=
    fun f p => (renameProgram_counts f p).1
  have r2 : ∀ (f : Wire → Wire) (p : Program), measurementCount (renameProgram f p) = measurementCount p :=
    fun f p => (renameProgram_counts f p).2
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := moves_counts (start20 j + 20) (nextE0_20 (start20 j) + 6)
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := moves240_counts
  simp only [archiveLoadP20, archiveRestoreP20, archiveLoad240, archiveRestore240,
    toffoliCount_append, measurementCount_append, gateSlots_append, r1, r2, rename_gateSlots,
    l1, l2, l3, l4, l5, l6, m1, m2, m3, m4, m5, m6, and_self]

private theorem archHeads20_ok : ∀ j : Fin 10,
    let s := start20 j
    let headL := cellsLoadP (s + 20) ++ [nextE0_20 s + 6, nextE0_20 s + 7, nextE0_20 s + 8]
    let headR := cellsRestoreP (s + 20)
    headL.length = 23 ∧ headL.Nodup ∧ headL.all WindowCovered.domainW = true ∧
    headL.all (fun q => decide (q < 1556 ∨ 1700 ≤ q ∨ (nextE0_20 s ≤ q ∧ q < nextE0_20 s + 10))) = true ∧
    headR.length = 16 ∧ headR.Nodup ∧ headR.all WindowCovered.domainW = true ∧
    headR.all (fun q => decide (q < 1556 ∨ 1700 ≤ q ∨ (nextE0_20 s ≤ q ∧ q < nextE0_20 s + 10))) = true ∧
    (swapsG (moveLoadPairs (s + 20))).all (fun g => proper g && g.wires.all WindowCovered.domainW) = true ∧
    (swapsG (moveRestorePairs (s + 20) (nextE0_20 s + 6))).all
      (fun g => proper g && g.wires.all WindowCovered.domainW) = true := by
  decide +kernel

private theorem archScratch20_bounds (j : Fin 10) {k : Nat} (hk : k < 134) :
    let s := start20 j
    1556 ≤ archScratch20 s k ∧ archScratch20 s k < 1700 ∧
    (archScratch20 s k < nextE0_20 s ∨ nextE0_20 s + 10 ≤ archScratch20 s k) := by
  have hn := next_geom20 j
  unfold archScratch20; dsimp only
  split_ifs <;> (unfold Wire; omega)

private theorem archScratch20_inj (j : Fin 10) {a b : Nat} (e : archScratch20 (start20 j) a = archScratch20 (start20 j) b) : a = b := by
  unfold archScratch20 at e; dsimp only at e
  split_ifs at e <;> (unfold Wire at *; omega)

theorem archPorts20_ok (j : Fin 10) :
    let s := start20 j
    (loadPorts20 s).length = 155 ∧ (loadPorts20 s).Nodup ∧
    (∀ q ∈ loadPorts20 s, WindowCovered.domainW q = true) ∧
    (restorePorts20 s).length = 150 ∧ (restorePorts20 s).Nodup ∧
    (∀ q ∈ restorePorts20 s, WindowCovered.domainW q = true) := by
  have hh := archHeads20_ok j
  have hscr_nd : ∀ n, ((List.range n).map (archScratch20 (start20 j))).Nodup := fun n =>
    List.Nodup.map_on (fun a _ b _ e => archScratch20_inj j e) List.nodup_range
  have hscr_dom : ∀ n, ∀ q ∈ (List.range n).map (archScratch20 (start20 j)), n ≤ 134 → WindowCovered.domainW q = true := by
    intro n q hq hn
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hk
    have sb := archScratch20_bounds j (k := k) (by omega)
    exact domC (by unfold Wire at *; omega) (by unfold Wire at *; omega)
  have hdisj : ∀ (hd : List Wire) (n : Nat), n ≤ 134 →
      hd.all (fun q => decide (q < 1556 ∨ 1700 ≤ q ∨ (nextE0_20 (start20 j) ≤ q ∧ q < nextE0_20 (start20 j) + 10))) = true →
      ∀ a ∈ hd, ∀ b ∈ (List.range n).map (archScratch20 (start20 j)), a ≠ b := by
    intro hd n hn hall a ha b hb eq
    subst eq
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb; rw [List.mem_range] at hk
    have ha' := of_decide_eq_true (List.all_eq_true.mp hall _ ha)
    have sb := archScratch20_bounds j (k := k) (by omega)
    unfold Wire at *; omega
  refine ⟨by rw [loadPorts20, List.length_append, hh.1]; simp, ?_, ?_,
    by rw [restorePorts20, List.length_append, hh.2.2.2.2.1]; simp, ?_, ?_⟩
  · rw [loadPorts20, List.nodup_append]
    exact ⟨hh.2.1, hscr_nd 132, hdisj _ 132 (by decide) hh.2.2.2.1⟩
  · intro q hq; rw [loadPorts20, List.mem_append] at hq
    rcases hq with hq | hq
    · exact List.all_eq_true.mp hh.2.2.1 q hq
    · exact hscr_dom 132 q hq (by decide)
  · rw [restorePorts20, List.nodup_append]
    exact ⟨hh.2.2.2.2.2.1, hscr_nd 134, hdisj _ 134 (by decide) hh.2.2.2.2.2.2.2.1⟩
  · intro q hq; rw [restorePorts20, List.mem_append] at hq
    rcases hq with hq | hq
    · exact List.all_eq_true.mp hh.2.2.2.2.2.2.1 q hq
    · exact hscr_dom 134 q hq (by decide)

attribute [local irreducible] ReducedWindowArchives.load0 ReducedWindowArchives.load1
  ReducedWindowArchives.restore0 ReducedWindowArchives.restore1 in
theorem archive20_phys (j : Fin 10) (d : Bool) :
    GatePhysical (archiveLoadP20 j d) ∧ GatePhysical (archiveRestoreP20 j d) := by
  have h := archPorts20_ok j
  have hh := archHeads20_ok j
  constructor
  · rw [archiveLoadP20]
    exact WindowPhysicalW.appP (WindowPhysicalW.load_codec_phys _ h.2.1 h.1.ge d)
      (physical_of_proper _ (fun g hg => (Bool.and_eq_true_iff.mp
        (List.all_eq_true.mp hh.2.2.2.2.2.2.2.2.1 g hg)).1)).1
  · rw [archiveRestoreP20]
    exact WindowPhysicalW.appP (WindowPhysicalW.restore_codec_phys _ h.2.2.2.2.1 h.2.2.2.1.ge d)
      (physical_of_proper _ (fun g hg => (Bool.and_eq_true_iff.mp
        (List.all_eq_true.mp hh.2.2.2.2.2.2.2.2.2 g hg)).1)).1

attribute [local irreducible] ReducedWindowArchives.load0 ReducedWindowArchives.load1
  ReducedWindowArchives.restore0 ReducedWindowArchives.restore1 in
theorem archive20_cov (j : Fin 10) (d : Bool) :
    WindowCovered.CoveredW (archiveLoadP20 j d) ∧ WindowCovered.CoveredW (archiveRestoreP20 j d) := by
  have h := archPorts20_ok j
  have hh := archHeads20_ok j
  have hmvL : AllW (fun q => WindowCovered.domainW q = true) (swapsG (moveLoadPairs (start20 j + 20))) :=
    fun g hg q hq => List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hh.2.2.2.2.2.2.2.2.1 g hg)).2 q hq
  have hmvR : AllW (fun q => WindowCovered.domainW q = true)
      (swapsG (moveRestorePairs (start20 j + 20) (nextE0_20 (start20 j) + 6))) :=
    fun g hg q hq => List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hh.2.2.2.2.2.2.2.2.2 g hg)).2 q hq
  constructor
  · rw [archiveLoadP20]
    refine WindowCovered.appW (fun q hq => ?_) (allW_programs hmvL).1
    rw [renameProgram_support] at hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hplt : p < 155 := by cases d; exact Partial.load1_ports p hp; exact Partial.load0_ports p hp
    rw [List.getD_eq_getElem _ _ (by rw [h.1]; exact hplt)]
    exact h.2.2.1 _ (List.getElem_mem _)
  · rw [archiveRestoreP20]
    refine WindowCovered.appW (fun q hq => ?_) (allW_programs hmvR).1
    rw [renameProgram_support] at hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hplt : p < 150 := by cases d; exact Partial.restore1_ports p hp; exact Partial.restore0_ports p hp
    rw [List.getD_eq_getElem _ _ (by rw [h.2.2.2.1]; exact hplt)]
    exact h.2.2.2.2.2 _ (List.getElem_mem _)

/-! ### Section 4: 23-mode symbolic selector certificates (`LeaveSelector20`) & `deadKept10` -/

namespace Selector20
open LeaveSelector

/-- 23 modes: `0` inactive (near), `1` left rail (`2^b ≤ z.u`), `2 + w` right rail at wait `w ∈ 0..20`. -/
abbrev Mode20 := Fin 23
def right20 (k : Mode20) : Bool := decide (2 ≤ k.val)
def left20 (k : Mode20) : Bool := decide (k.val = 1)
def key20 (k : Mode20) : Nat := k.val - 2
def enabled20 (k : Mode20) : Bool := decide (k.val ≠ 0)
def hot20 (k : Mode20) (i : Nat) : Bool := right20 k && decide (key20 k = i)

def crossing20 (p : Ports) (k : Mode20) : Expr :=
  if enabled20 k then .wire (p.u + key20 k) else .bit false

def nearby20 (k : Mode20) : Bool := enabled20 k && decide (key20 k < 10)

def suffixExpr20 (p : Ports) (i : Nat) : Expr :=
  ((List.range 20).drop i).foldl (fun rest j => conj rest (.wire (p.g + j))) (.bit true)

def signExpr20 (p : Ports) (k : Mode20) : Expr :=
  if right20 k && decide (0 < key20 k) then suffixExpr20 p (key20 k + key20 k) else .bit false

/-- Canonical abstract ports disjoint from scratch `1559..1602`: `g = 100..119`, `u = 200..220`, `crossing = 300`, `near = 301`. -/
def canonPorts : Ports := ⟨100, 200, 300, 301⟩

def start20Sel (p : Ports) (k : Mode20) (q : Wire) : Expr :=
  if q = 1559 then .bit (left20 k)
  else if q = 1560 then .bit (hot20 k 20)
  else if 1561 ≤ q ∧ q ≤ 1580 then .bit (hot20 k (q - 1561))
  else if 1581 ≤ q ∧ q ≤ 1602 then .bit false
  else if q = p.crossing then .bit false
  else if q = p.near then .bit false
  else .wire q

def prepOps20 (p : Ports) : List Op :=
  [.xor 1559 p.near] ++
  ((List.range 10).map fun i => .xor (1561 + i) p.near) ++
  [.xor 1559 1581, .xor 1561 1581,
   .save 1562 (p.g + 2) 1582, .save 1582 (p.g + 3) 1583, .xor 1563 1583,
   .save 1583 (p.g + 4) 1584, .save 1584 (p.g + 5) 1585, .xor 1564 1585,
   .save 1585 (p.g + 6) 1586, .save 1586 (p.g + 7) 1587, .xor 1565 1587,
   .save 1587 (p.g + 8) 1588, .save 1588 (p.g + 9) 1589, .xor 1566 1589,
   .save 1589 (p.g + 10) 1590, .save 1590 (p.g + 11) 1591, .xor 1567 1591,
   .save 1591 (p.g + 12) 1592, .save 1592 (p.g + 13) 1593, .xor 1568 1593,
   .save 1593 (p.g + 14) 1594, .save 1594 (p.g + 15) 1595, .xor 1569 1595,
   .save 1595 (p.g + 16) 1596, .save 1596 (p.g + 17) 1597, .xor 1570 1597,
   .save 1597 (p.g + 18) 1598, .save 1598 (p.g + 19) 1599] ++
  ((List.range 21).map fun i => .mix (tagsP20.getD i 0) (p.u + i) p.crossing) ++
  [.xor 1599 1601] ++
  ((List.range 10).map fun i => .xor (1571 + i) 1601) ++
  [.xor 1560 1601, .save p.crossing 1601 1602]

def retireOps20 (p : Ports) : List Op :=
  (([.xor 1559 1581, .xor 1561 1581,
    .save 1562 (p.g + 2) 1582, .save 1582 (p.g + 3) 1583, .xor 1563 1583,
    .save 1583 (p.g + 4) 1584, .save 1584 (p.g + 5) 1585, .xor 1564 1585,
    .save 1585 (p.g + 6) 1586, .save 1586 (p.g + 7) 1587, .xor 1565 1587,
    .save 1587 (p.g + 8) 1588, .save 1588 (p.g + 9) 1589, .xor 1566 1589,
    .save 1589 (p.g + 10) 1590, .save 1590 (p.g + 11) 1591, .xor 1567 1591,
    .save 1591 (p.g + 12) 1592, .save 1592 (p.g + 13) 1593, .xor 1568 1593,
    .save 1593 (p.g + 14) 1594, .save 1594 (p.g + 15) 1595, .xor 1569 1595,
    .save 1595 (p.g + 16) 1596, .save 1596 (p.g + 17) 1597, .xor 1570 1597,
    .save 1597 (p.g + 18) 1598, .save 1598 (p.g + 19) 1599,
    .xor 1599 1601] : List Op) ++
   ((List.range 10).map fun i => Op.xor (1571 + i) 1601) ++
   [Op.xor 1560 1601, Op.save p.crossing 1601 1602]).reverse

def post20 (p : Ports) (k : Mode20) : Sym := fun q =>
  if q = p.crossing ∨ q = p.near then .wire q
  else if q = 1602 then conj (.wire p.crossing) (signExpr20 p k)
  else sim (prepOps20 p) (start20Sel p k) q

def restored20Sel (p : Ports) (k : Mode20) : Sym := fun q =>
  if q = p.crossing ∨ q = p.near then .wire q
  else start20Sel p k q

private theorem selector20_untouchedTags :
    ∀ i : Fin 21, i.val ≠ 0 →
      tagsP20.getD i.val 0 ∉ (prepOps20 canonPorts).map Op.dst := by
  decide +kernel

private theorem selector20_inputTags :
    ∀ k : Mode20, ∀ i : Fin 21, i.val ≠ 0 →
      start20Sel canonPorts k (tagsP20.getD i.val 0) =
        .bit (enabled20 k && decide (i.val = key20 k)) := by
  decide +kernel

private theorem selector20_firstTag :
    ∀ k : Mode20, sim (prepOps20 canonPorts) (start20Sel canonPorts k) (tagsP20.getD 0 0) =
      .bit (enabled20 k && decide ((0 : Nat) = key20 k)) := by
  decide +kernel

private theorem selector20_otherChecks : ∀ k : Mode20,
    let st := sim (prepOps20 canonPorts) (start20Sel canonPorts k)
    st canonPorts.near = .bit (nearby20 k) ∧
    st canonPorts.crossing = crossing20 canonPorts k ∧
    st 1601 = signExpr20 canonPorts k ∧
    st 1602 = conj (crossing20 canonPorts k) (signExpr20 canonPorts k) ∧
    validExit (retireOps20 canonPorts) (post20 canonPorts k) = true ∧
    (List.range' 1581 22).all (fun q =>
      decide (erased (retireOps20 canonPorts) (post20 canonPorts k) q = restored20Sel canonPorts k q)) = true := by
  decide +kernel

/-- All 21 one-hot tags, all 4 controls (`near`, `crossing`, `signExpr`, `crossing ∧ signExpr`),
and clean retirement of `1581..1602` verified across all 23 modes! -/
theorem selector20_certs : ∀ k : Mode20,
    let st := sim (prepOps20 canonPorts) (start20Sel canonPorts k)
    (∀ i : Fin 21, st (tagsP20.getD i.val 0) = .bit (enabled20 k && decide (i.val = key20 k))) ∧
    st canonPorts.near = .bit (nearby20 k) ∧
    st canonPorts.crossing = crossing20 canonPorts k ∧
    st 1601 = signExpr20 canonPorts k ∧
    st 1602 = conj (crossing20 canonPorts k) (signExpr20 canonPorts k) ∧
    validExit (retireOps20 canonPorts) (post20 canonPorts k) = true ∧
    (List.range' 1581 22).all (fun q =>
      decide (erased (retireOps20 canonPorts) (post20 canonPorts k) q = restored20Sel canonPorts k q)) = true := by
  intro k
  refine ⟨?_, selector20_otherChecks k⟩
  intro i
  by_cases h : i.val = 0
  · simpa only [h] using selector20_firstTag k
  · change sim (prepOps20 canonPorts) (start20Sel canonPorts k) (tagsP20.getD i.val 0) = _
    rw [simOutside _ _ _ (selector20_untouchedTags i h)]
    exact selector20_inputTags k i h

/-- `kept10` soundness: for every mode with `key20 k ≥ 10` (`2 * key ≥ 20`), `signExpr20 = true`,
so wire `1623 = ((far ^^ d0) ^^ signExpr) ^^ (d0 && signExpr) = false` identically! -/
theorem deadKept10 (k : Mode20) (hk : 10 ≤ key20 k) (d0 : Bool) :
    signExpr20 canonPorts k = .bit true ∧
    ((((enabled20 k ^^ d0) ^^ true) ^^ (d0 && true)) = false) := by
  have hk' : 12 ≤ k.val := by unfold key20 at hk; omega
  have h1 : right20 k = true := by simp only [right20, decide_eq_true_eq]; omega
  have h2 : 0 < key20 k := by omega
  have h3 : enabled20 k = true := by simp only [enabled20, decide_eq_true_eq]; omega
  refine ⟨?_, ?_⟩
  · unfold signExpr20 suffixExpr20
    rw [h1, decide_eq_true h2, Bool.and_true, if_pos rfl, List.drop_eq_nil_of_le (by rw [List.length_range]; omega)]
    rfl
  · rw [h3]; cases d0 <;> rfl

end Selector20

end ECDSAAdd.Entrant.StairPacket.Shadow20
end

section

/-!
# Mixed 15/20-Tick Shadow Window & 22-Bank Field Bridge

Connects the 9 twenty-tick shadow blocks (`s = 165, 185, ..., 325`) to the surrounding
fifteen-tick shadow blocks (`s = 45..150` and `s = 345..405`, exit at tick `420`):

1. **Transition block `s = 150 -> 165`**: fifteen-tick CRT barrel leave at `s = 150`
   targeting the 20-tick frame at `s = 165` (`lowsP = 7`, `nextE0 = 1742`, `nextWp = 74`),
   plus its archive codec at tick `165` (`flags = 1748..1750`).
2. **`MixedWindow`**: full forward & reverse window assembly over ticks `[45, 420]` with
   exact proven Toffoli & measurement counts (`128262 F / 128601 R` Toffolis, saving
   `224 F + 227 R = 451 T` per kernel vs uniform 15-tick `CRTWindow`'s `128486 F / 128828 R`),
   `GatePhysical`, and `WindowCovered.CoveredW`.
3. **`MixedFieldBanks`**: safety & packet-avoidance proofs for all 22 field archive banks
   (proving the 6 new banks `{35, 39, 47, 51, 59, 63}` plus `{10, 13}`), the 22-bank
   field group fold saving `3 * 112 = 336 T` per kernel (`672 T` across both kernels),
   and the combined `1574 T` net savings theorem across both kernels.
-/

namespace ECDSAAdd.Entrant.StairPacket.Shadow20

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Baselines
open ECDSAAdd.Challenge
open ECDSAAdd.RecordedQuantum
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.WindowFold

set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ### Section 1: Transition block `s = 150 -> 165` -/

def lows150 : Nat := 12

def columnsP150 : List HighBankJoin.Column :=
  (List.range 17).map fun i =>
    ⟨decide (i < lows150), if i < 16 then some (tagsP.getD i 0) else none,
      Shadow7.a0P 150 - 1 + i, Shadow7.bankW 150 i⟩

def leaveJoinMove150 : List Gate :=
  KeptParity.placed 150 ++ wordGM 1614 columnsP150

def leaveLowStore150 : List Gate :=
  let L := lows150 - 1
  let bs := (List.range L).map (Shadow7.b0P 150 + ·)
  [.cx (Shadow7.e0P 150 + 3) 1560, .cx 1559 1560,
   .pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++
  [.cx (Shadow7.a0P 150 - 1) 1557, .x 1557, .make (Shadow7.b0P 150 - 1) 1557 1558] ++
  ((List.range L).map fun i => .make 1556 (Shadow7.a0P 150 + i) (Shadow7.b0P 150 + i)) ++ xsG bs ++
  addG bs ((List.range (L - 1)).map (1559 + ·)) 1558 ++ xsG bs ++
  [.pop (Shadow7.b0P 150 - 1) 1557 1558, .cx (Shadow7.a0P 150 - 1) 1557, .x 1557]

def leaveStoreMapped150 : List Gate :=
  let L := lows150
  let top := Shadow7.a0P 150 + L - 2
  let H := Shadow7.liveW 150 - L
  let hi := (List.range H).map fun i => Shadow7.bankW 150 (L + i)
  let seq := fun i => if i = 0 then top else Shadow7.bankW 150 (L + i - 1)
  let seq2 := (List.range (L - 1)).map (Shadow7.b0P 150 - 1 + ·)
  [.x 1558, .x top] ++ xsG hi ++
  chainG (Shadow7.storeW 150) seq [.cx (Shadow7.storeW 150 (H + 1)) 1557, .x 1557] 0 (H + 1) ++
  xsG hi.reverse ++ [.x top, .x 1558, .make 1556 1557 1558, .x 1558] ++
  xsG seq2 ++ chainG (1558 + ·) (Shadow7.b0P 150 - 1 + ·) [.cx (1558 + (L - 1)) 1556, .x 1556] 0 (L - 1) ++
  xsG seq2.reverse ++ [.x 1558]

def leaveLowClose150 : List Gate :=
  let L := lows150
  xsG ((List.range 15).map (150 + 16 + ·)) ++
  ((List.range L).map fun i => .cx (Shadow7.e0P 150 + 5) (Shadow7.b0P 150 - 1 + i)) ++
  ((List.range L).flatMap fun i => cswapG (150 + 30) (Shadow7.b0P 150 - 1 + i) (Shadow7.a0P 150 - 1 + i))

def movesP150To20 : List (Wire × Wire) :=
  ((List.range (wpP20 165 - 2)).map fun i => (Shadow7.bankW 150 (lows150 + i), bTopP 165 + 3 + i - wpP20 165)) ++
  [(1557, e0P20 165 + 3), (1558, e0P20 165 + 4), (Shadow7.e0P 150 + 5, e0P20 165 + 5),
   (Shadow7.e0P 150 + 3, e0P20 165 + 6), (Shadow7.e0P 150 + 7, e0P20 165 + 7),
   (Shadow7.e0P 150 + 6, e0P20 165 + 8)]

def leaveClose150To20 : List Gate :=
  Shadow7.closeFlag 150 ++ swapsG movesP150To20

def leaveAfter150To20 : List Gate :=
  Shadow7.fix8P 150 (Shadow7.sbP 150) ++ Shadow7.glueG3 150 ++ leaveJoinMove150 ++ Shadow7.fix10P 150 (Shadow7.sbP 150) ++
  leaveFix11 150 (Shadow7.sbP 150) ++ leaveFix12 150 (Shadow7.sbP 150) ++ leaveLowStore150 ++
  leaveStoreMapped150 ++ leaveLowClose150 ++ leaveClose150To20

def leave150To20 : Program :=
  GateMirror.forward (CRTBarrel.before 150) ++ CRTBarrel.barrel 150 false ++
    GateMirror.forward leaveAfter150To20

def leaveInv150To20 : Program :=
  inverse leaveAfter150To20 ++ CRTBarrel.barrel 150 true ++ inverse (CRTBarrel.before 150)

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.leave150_sum_counts
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.before150_proper_cov
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.leaveAfter150_ok
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.leave150To20_counts
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.leave150To20_phys
attribute [local irreducible] CRTBarrel.barrel in
private theorem barrel150_cov (mir : Bool) : WindowCovered.CoveredW (CRTBarrel.barrel 150 mir) := by
  intro q hq
  have bw := CRTBarrel.barrel_wires ⟨7, by decide⟩ (by decide) (by decide) mir q hq
  rw [show start ⟨7, by decide⟩ = 150 from rfl] at bw
  rcases bw with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩ | ht
  · have bc := Shadow7.bank_cases (s := 150) (by decide) (by decide) hi
    have r := Shadow7.rail_win (s := 150) (by decide) (by decide)
    rw [WindowCovered.dom_iff]; unfold Wire at *; omega
  · have pc := Shadow7.pool_cases (s := 150) (i := 17 + k) (by decide) (by decide)
    rw [WindowCovered.dom_iff]; unfold Wire at *; omega
  · have t : ∀ w ∈ tagsP, WindowCovered.domainW w = true := by decide
    exact t q ht

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.leave150To20_cov
/-! ### Stage 6B3: `afterRow150` / `leave150To20Red` (`LeaveReductions` parity on `s = 150 -> 165`) -/

def colsC150 : List HighBankJoin.Column :=
  (List.range 16).map fun i =>
    ⟨decide (i < lows150), some (tagsP.getD i 0), Shadow7.a0P 150 - 1 + i, Shadow7.bankW 150 i⟩

def tailD0_150 : List Gate :=
  Shadow7.fix8P 150 (Shadow7.sbP 150) ++ Shadow7.glueG3 150 ++ KeptParity.placed 150 ++ CRTBarrel.wordPre 1614 colsC150

def tailD1_150 : List Gate :=
  CRTBarrel.wordPost 1614 colsC150 ++ Shadow7.fix10P 150 (Shadow7.sbP 150) ++
  leaveFix11 150 (Shadow7.sbP 150) ++ leaveFix12 150 (Shadow7.sbP 150) ++
  [.cx (Shadow7.e0P 150 + 3) 1560, .cx 1559 1560]

def lowRest150_pub : List Gate :=
  let L := lows150 - 1
  let bs := (List.range L).map (Shadow7.b0P 150 + ·)
  [.cx (Shadow7.a0P 150 - 1) 1557, .x 1557, .make (Shadow7.b0P 150 - 1) 1557 1558] ++
  ((List.range L).map fun i => .make 1556 (Shadow7.a0P 150 + i) (Shadow7.b0P 150 + i)) ++ xsG bs ++
  addG bs ((List.range (L - 1)).map (1559 + ·)) 1558 ++ xsG bs ++
  [.pop (Shadow7.b0P 150 - 1) 1557 1558, .cx (Shadow7.a0P 150 - 1) 1557, .x 1557]

def storeHead150 : List Gate :=
  let L := lows150
  let top := Shadow7.a0P 150 + L - 2
  let H := Shadow7.liveW 150 - L
  [.x 1558, .x top] ++ xsG ((List.range H).map fun i => Shadow7.bankW 150 (L + i))

def tailE0_150 : List Gate := lowRest150_pub ++ storeHead150

def chainMid150 : List Gate :=
  let L := lows150
  let top := Shadow7.a0P 150 + L - 2
  let H := Shadow7.liveW 150 - L
  chainG (Shadow7.storeW 150) (fun i => if i = 0 then top else Shadow7.bankW 150 (L + i - 1))
    [.cx (Shadow7.storeW 150 (H + 1)) 1557, .x 1557] 1 H

def tailE1_150 : List Gate :=
  let L := lows150
  let top := Shadow7.a0P 150 + L - 2
  let H := Shadow7.liveW 150 - L
  let hi := (List.range H).map fun i => Shadow7.bankW 150 (L + i)
  let seq2 := (List.range (L - 1)).map (Shadow7.b0P 150 - 1 + ·)
  xsG hi.reverse ++ [.x top, .x 1558, .make 1556 1557 1558, .x 1558] ++ xsG seq2 ++
  chainG (1558 + ·) (Shadow7.b0P 150 - 1 + ·) [.cx (1558 + (L - 1)) 1556, .x 1556] 0 (L - 1) ++
  xsG seq2.reverse ++ [.x 1558] ++ leaveLowClose150 ++ leaveClose150To20

/-- Low chain top on the 150 -> 20 leave: `1556` is clean right after the innermost low link, so the link
`make; cx; x; pop` becomes `x; pop` straight on `1556` (one fewer make). -/
def lowHead150 : List Gate := DeadJoin.chainPre7 (1558 + ·) (Shadow7.b0P 150 - 1 + ·) 0 (lows150 - 2)

def lowTail150 : List Gate := DeadJoin.chainPost7 (1558 + ·) (Shadow7.b0P 150 - 1 + ·) 0 (lows150 - 2)

def lowOld150 : List Gate :=
  [.make (1558 + (lows150 - 2)) (Shadow7.b0P 150 - 1 + (lows150 - 2)) (1558 + (lows150 - 1)),
   .cx (1558 + (lows150 - 1)) 1556, .x 1556,
   .pop (1558 + (lows150 - 2)) (Shadow7.b0P 150 - 1 + (lows150 - 2)) (1558 + (lows150 - 1))]

def lowNew150 : List Gate :=
  [.x 1556, .pop (1558 + (lows150 - 2)) (Shadow7.b0P 150 - 1 + (lows150 - 2)) 1556]

def lowPre150 : List Gate :=
  let L := lows150
  let top := Shadow7.a0P 150 + L - 2
  let H := Shadow7.liveW 150 - L
  let hi := (List.range H).map fun i => Shadow7.bankW 150 (L + i)
  let seq2 := (List.range (L - 1)).map (Shadow7.b0P 150 - 1 + ·)
  xsG hi.reverse ++ [.x top, .x 1558, .make 1556 1557 1558, .x 1558] ++ xsG seq2 ++ lowHead150

def lowPost150 : List Gate :=
  let seq2 := (List.range (lows150 - 1)).map (Shadow7.b0P 150 - 1 + ·)
  lowTail150 ++ (xsG seq2.reverse ++ [.x 1558])

def tailE1_150S : List Gate := lowPre150 ++ (lowNew150 ++ (lowPost150 ++ (leaveLowClose150 ++ leaveClose150To20)))

theorem tailE1_150_low_split :
    tailE1_150 = lowPre150 ++ (lowOld150 ++ (lowPost150 ++ (leaveLowClose150 ++ leaveClose150To20))) := by
  decide +kernel

theorem lowPost150_keeps : lowPost150.all (fun g => decide (GateMirror.target g ≠ 1556)) = true := by
  decide +kernel

/-- Chain top on the 150 -> 20 leave: the innermost store-chain link computes straight into the clean `1557`. -/
def chainH150 : Nat := Shadow7.liveW 150 - lows150

def chainSeq150 (i : Nat) : Wire :=
  if i = 0 then Shadow7.a0P 150 + lows150 - 2 else Shadow7.bankW 150 (lows150 + i - 1)

def chainHead150 : List Gate := DeadJoin.chainPre7 (Shadow7.storeW 150) chainSeq150 1 (chainH150 - 1)

def chainTail150 : List Gate := DeadJoin.chainPost7 (Shadow7.storeW 150) chainSeq150 1 (chainH150 - 1)

def linkOld150 : List Gate :=
  [.make (Shadow7.storeW 150 chainH150) (chainSeq150 chainH150) (Shadow7.storeW 150 (chainH150 + 1)),
   .cx (Shadow7.storeW 150 (chainH150 + 1)) 1557, .x 1557,
   .pop (Shadow7.storeW 150 chainH150) (chainSeq150 chainH150) (Shadow7.storeW 150 (chainH150 + 1))]

def linkNew150 : List Gate :=
  [.make (Shadow7.storeW 150 chainH150) (chainSeq150 chainH150) 1557, .x 1557]

def chainMid150S : List Gate := chainHead150 ++ (linkNew150 ++ chainTail150)

theorem chain150_split : chainMid150 = chainHead150 ++ (linkOld150 ++ chainTail150) := by
  decide +kernel

/-- Selector receiver on the 150 -> 20 leave (as on the 15-tick leaves, spariev 59c20890): the pop of `1565`
(index 21 of `leaveFix12`) becomes `1565 ^= 1559 ⊕ 1561..1564 ⊕ e0P+7`. -/
def selPop150 : Gate := .pop 1560 (OB5.sig (150 + 14) (150 + 1048)) 1565

def selSources150 : List Wire := [1559, 1561, 1562, 1563, 1564, Shadow7.e0P 150 + 7]

def leaveFix12S150 : List Gate :=
  (leaveFix12 150 (Shadow7.sbP 150)).take 21 ++
    (DI7Affine.clear false selSources150 1565 ++ (leaveFix12 150 (Shadow7.sbP 150)).drop 22)

theorem selPop150_at : (leaveFix12 150 (Shadow7.sbP 150))[21]? = some selPop150 := by decide +kernel

def tailD1S150 : List Gate :=
  CRTBarrel.wordPost 1614 colsC150 ++ Shadow7.fix10P 150 (Shadow7.sbP 150) ++
  leaveFix11 150 (Shadow7.sbP 150) ++ leaveFix12S150 ++
  [.cx (Shadow7.e0P 150 + 3) 1560, .cx 1559 1560]

def selHead150 : List Gate :=
  CRTBarrel.wordPost 1614 colsC150 ++ Shadow7.fix10P 150 (Shadow7.sbP 150) ++
  leaveFix11 150 (Shadow7.sbP 150) ++ (leaveFix12 150 (Shadow7.sbP 150)).take 21

def selTail150 : List Gate :=
  (leaveFix12 150 (Shadow7.sbP 150)).drop 22 ++ [.cx (Shadow7.e0P 150 + 3) 1560, .cx 1559 1560]

theorem tailD1_150_split : tailD1_150 = selHead150 ++ (selPop150 :: selTail150) := by
  have split12 : leaveFix12 150 (Shadow7.sbP 150) =
      (leaveFix12 150 (Shadow7.sbP 150)).take 21 ++ selPop150 :: (leaveFix12 150 (Shadow7.sbP 150)).drop 22 :=
    WideSelectorNormalized.list_split_at selPop150_at
  unfold tailD1_150
  conv_lhs => rw [split12]
  simp only [selHead150, selTail150, List.append_assoc, List.cons_append]

theorem tailD1S150_split : tailD1S150 = selHead150 ++ (DI7Affine.clear false selSources150 1565 ++ selTail150) := by
  simp only [tailD1S150, leaveFix12S150, selHead150, selTail150, List.append_assoc]

def afterRow150 : List Gate :=
  let top := Shadow7.a0P 150 + lows150 - 2
  tailD0_150 ++ tailD1S150 ++ [.cx (Shadow7.e0P 150 + 4) 1559] ++ tailE0_150 ++
  [.cx top 1559] ++ chainMid150S ++ [.cx top 1559] ++ tailE1_150S

def leave150To20Red : Program :=
  GateMirror.forward (CRTBarrel.before 150) ++ CRTBarrel.barrel 150 false ++
    GateMirror.forward afterRow150

def leaveInv150To20Red : Program :=
  inverse afterRow150 ++ CRTBarrel.barrel 150 true ++ inverse (CRTBarrel.before 150)

private theorem leave150Red_sum_counts :
    (CRTBarrel.before 150).countP isCCX + afterRow150.countP isCCX = 50 ∧
    (CRTBarrel.before 150).countP isMake + afterRow150.countP isMake = 233 ∧
    (CRTBarrel.before 150).countP isPop + afterRow150.countP isPop = 251 ∧
    (CRTBarrel.before 150).length + afterRow150.length = 1569 := by
  decide +kernel

private theorem leave150Red_gates_ok :
    (CRTBarrel.before 150).all (fun g => proper g && g.wires.all WindowCovered.domainW) = true ∧
    afterRow150.all (fun g => proper g && g.wires.all WindowCovered.domainW) = true := by
  decide +kernel

attribute [local irreducible] CRTBarrel.barrel GateMirror.forward inverse toffoliCount measurementCount gateSlots in
theorem leave150To20Red_counts :
    toffoliCount leave150To20Red = 445 ∧
    toffoliCount leaveInv150To20Red = 448 ∧
    measurementCount leave150To20Red = 276 ∧
    measurementCount leaveInv150To20Red = 273 ∧
    gateSlots leave150To20Red = 10868 ∧
    gateSlots leaveInv150To20Red = 10861 := by
  have hs := leave150Red_sum_counts
  have cb : Counts (CRTBarrel.before 150) ((CRTBarrel.before 150).countP isCCX)
      ((CRTBarrel.before 150).countP isMake) ((CRTBarrel.before 150).countP isPop)
      (CRTBarrel.before 150).length := ⟨rfl, rfl, rfl, rfl⟩
  have ca : Counts afterRow150 (afterRow150.countP isCCX)
      (afterRow150.countP isMake) (afterRow150.countP isPop)
      afterRow150.length := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨bt1, bm1, bs1, bt2, bm2, bs2⟩ := cb.programs
  obtain ⟨at1, am1, as1, at2, am2, as2⟩ := ca.programs
  obtain ⟨f1, f2, f3⟩ := CRTBarrel.barrel_metrics ⟨7, by decide⟩ (by decide) (by decide) false
  obtain ⟨g1, g2, g3⟩ := CRTBarrel.barrel_metrics ⟨7, by decide⟩ (by decide) (by decide) true
  have hs7 : start ⟨7, by decide⟩ = 150 := rfl
  have hbt0 : CRTBarrel.barrelT 150 false = 162 := by decide
  have hbt1 : CRTBarrel.barrelT 150 true = 147 := by decide
  have hbm0 : CRTBarrel.barrelM 150 false = 25 := by decide
  have hbm1 : CRTBarrel.barrelM 150 true = 40 := by decide
  have hbs0 : CRTBarrel.barrelSlots 150 false = 9048 := by decide
  have hbs1 : CRTBarrel.barrelSlots 150 true = 9059 := by decide
  rw [hs7, hbt0] at f1; rw [hs7, hbm0] at f2; rw [hs7, hbs0] at f3
  rw [hs7, hbt1] at g1; rw [hs7, hbm1] at g2; rw [hs7, hbs1] at g3
  simp only [leave150To20Red, leaveInv150To20Red, toffoliCount_append, measurementCount_append, gateSlots_append]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

attribute [local irreducible] CRTBarrel.barrel GateMirror.forward inverse in
theorem leave150To20Red_phys :
    GatePhysical leave150To20Red ∧ GatePhysical leaveInv150To20Red := by
  have ok := leave150Red_gates_ok
  have pb := physical_of_proper _ (fun g hg => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.1 g hg)).1)
  have pa := physical_of_proper _ (fun g hg => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.2 g hg)).1)
  have bf := CRTBarrel.barrel_phys ⟨7, by decide⟩ (by decide) (by decide) false
  have br := CRTBarrel.barrel_phys ⟨7, by decide⟩ (by decide) (by decide) true
  rw [show start ⟨7, by decide⟩ = 150 from rfl] at bf br
  exact ⟨WindowPhysicalW.appP (WindowPhysicalW.appP pb.1 bf) pa.1,
    WindowPhysicalW.appP (WindowPhysicalW.appP pa.2 br) pb.2⟩

attribute [local irreducible] CRTBarrel.barrel GateMirror.forward inverse in
theorem leave150To20Red_cov :
    WindowCovered.CoveredW leave150To20Red ∧ WindowCovered.CoveredW leaveInv150To20Red := by
  have ok := leave150Red_gates_ok
  obtain ⟨bf, bi⟩ := allW_programs (fun g hg q hq => List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.1 g hg)).2 q hq)
  obtain ⟨af, ai⟩ := allW_programs (fun g hg q hq => List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.2 g hg)).2 q hq)
  exact ⟨WindowCovered.appW (WindowCovered.appW bf (barrel150_cov false)) af,
    WindowCovered.appW (WindowCovered.appW ai (barrel150_cov true)) bi⟩


/-! Transition archive at tick `165` (`e0P20 165 = 1742`, flags `1748..1750`). -/

def archScratch150 (k : Nat) : Wire :=
  if 1556 + k < e0P20 165 then 1556 + k else 1566 + k

def loadPorts150 : List Wire :=
  cellsLoadP 165 ++ [e0P20 165 + 6, e0P20 165 + 7, e0P20 165 + 8] ++
    (List.range 132).map archScratch150

def restorePorts150 : List Wire :=
  cellsRestoreP 165 ++ (List.range 134).map archScratch150

def archiveLoad150To20 (d : Bool) : Program :=
  renameProgram (fun q => loadPorts150.getD q 0)
    (if d then ReducedWindowArchives.load0 else ReducedWindowArchives.load1) ++ moveLoadP 165

def archiveRestore150To20 (d : Bool) : Program :=
  renameProgram (fun q => restorePorts150.getD q 0)
    (if d then ReducedWindowArchives.restore0 else ReducedWindowArchives.restore1) ++
    moveRestoreP 165 (e0P20 165 + 6)

private theorem arch150_heads_ok :
    let headL := cellsLoadP 165 ++ [e0P20 165 + 6, e0P20 165 + 7, e0P20 165 + 8]
    let headR := cellsRestoreP 165
    headL.length = 23 ∧ headL.Nodup ∧ headL.all WindowCovered.domainW = true ∧
    headL.all (fun q => decide (q < 1556 ∨ 1700 ≤ q)) = true ∧
    headR.length = 16 ∧ headR.Nodup ∧ headR.all WindowCovered.domainW = true ∧
    headR.all (fun q => decide (q < 1556 ∨ 1700 ≤ q)) = true ∧
    (swapsG (moveLoadPairs 165)).all (fun g => proper g && g.wires.all WindowCovered.domainW) = true ∧
    (swapsG (moveRestorePairs 165 (e0P20 165 + 6))).all
      (fun g => proper g && g.wires.all WindowCovered.domainW) = true := by
  decide +kernel

private theorem arch150_ok :
    loadPorts150.length = 155 ∧ loadPorts150.Nodup ∧ (∀ q ∈ loadPorts150, WindowCovered.domainW q = true) ∧
    restorePorts150.length = 150 ∧ restorePorts150.Nodup ∧ (∀ q ∈ restorePorts150, WindowCovered.domainW q = true) := by
  have hh := arch150_heads_ok
  have hscr_b : ∀ k < 134, 1556 ≤ archScratch150 k ∧ archScratch150 k < 1700 := fun k hk => by
    unfold archScratch150 e0P20 sbP20; split_ifs <;> (unfold Wire; omega)
  have hscr_inj : ∀ a b, archScratch150 a = archScratch150 b → a = b := fun a b e => by
    unfold archScratch150 e0P20 sbP20 at e; split_ifs at e <;> (unfold Wire at *; omega)
  have hscr_nd : ∀ n, ((List.range n).map archScratch150).Nodup := fun n =>
    List.Nodup.map_on (fun a _ b _ e => hscr_inj a b e) List.nodup_range
  have hscr_dom : ∀ n, n ≤ 134 → ∀ q ∈ (List.range n).map archScratch150, WindowCovered.domainW q = true := by
    intro n hn q hq
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hk
    have b := hscr_b k (by omega)
    rw [WindowCovered.dom_iff]; unfold Wire at *; omega
  have hdisj : ∀ (hd : List Wire) (n : Nat), n ≤ 134 →
      hd.all (fun q => decide (q < 1556 ∨ 1700 ≤ q)) = true →
      ∀ a ∈ hd, ∀ b ∈ (List.range n).map archScratch150, a ≠ b := by
    intro hd n hn hall a ha b hb eq; subst eq
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb; rw [List.mem_range] at hk
    have ha' := of_decide_eq_true (List.all_eq_true.mp hall _ ha)
    have sb := hscr_b k (by omega)
    unfold Wire at *; omega
  refine ⟨by rw [loadPorts150, List.length_append, hh.1]; simp,
    by rw [loadPorts150, List.nodup_append]; exact ⟨hh.2.1, hscr_nd 132, hdisj _ 132 (by decide) hh.2.2.2.1⟩,
    fun q hq => by
      rw [loadPorts150, List.mem_append] at hq
      rcases hq with hq | hq
      · exact List.all_eq_true.mp hh.2.2.1 q hq
      · exact hscr_dom 132 (by decide) q hq,
    by rw [restorePorts150, List.length_append, hh.2.2.2.2.1]; simp,
    by rw [restorePorts150, List.nodup_append]; exact ⟨hh.2.2.2.2.2.1, hscr_nd 134, hdisj _ 134 (by decide) hh.2.2.2.2.2.2.2.1⟩,
    fun q hq => by
      rw [restorePorts150, List.mem_append] at hq
      rcases hq with hq | hq
      · exact List.all_eq_true.mp hh.2.2.2.2.2.2.1 q hq
      · exact hscr_dom 134 (by decide) q hq⟩

theorem archive150To20_counts (d : Bool) :
    toffoliCount (archiveLoad150To20 d) = (if d then 39 else 40) ∧
    measurementCount (archiveLoad150To20 d) = (if d then 46 else 47) ∧
    toffoliCount (archiveRestore150To20 d) = (if d then 49 else 46) ∧
    measurementCount (archiveRestore150To20 d) = (if d then 42 else 39) := by
  have r1 : ∀ (f : Wire → Wire) (p : Program), toffoliCount (renameProgram f p) = toffoliCount p :=
    fun f p => (renameProgram_counts f p).1
  have r2 : ∀ (f : Wire → Wire) (p : Program), measurementCount (renameProgram f p) = measurementCount p :=
    fun f p => (renameProgram_counts f p).2
  obtain ⟨l1, l2, _, l4, l5, _⟩ := moves_counts 165 (e0P20 165 + 6)
  obtain ⟨m1, m2, _, m4, m5, _⟩ := moves240_counts
  have hL : toffoliCount (archiveLoad150To20 d) = toffoliCount (archiveLoad240 d) ∧
      measurementCount (archiveLoad150To20 d) = measurementCount (archiveLoad240 d) := by
    simp only [archiveLoad150To20, archiveLoad240, toffoliCount_append, measurementCount_append, r1, r2, l1, l2, m1, m2, and_self]
  have hR : toffoliCount (archiveRestore150To20 d) = toffoliCount (archiveRestore240 d) ∧
      measurementCount (archiveRestore150To20 d) = measurementCount (archiveRestore240 d) := by
    simp only [archiveRestore150To20, archiveRestore240, toffoliCount_append, measurementCount_append, r1, r2, l4, l5, m4, m5, and_self]
  cases d
  · exact ⟨hL.1.trans PartialCosts.part9.1, hL.2.trans PartialCosts.part9.2,
      hR.1.trans PartialCosts.part43.1, hR.2.trans PartialCosts.part43.2⟩
  · exact ⟨hL.1.trans PartialCosts.part25.1, hL.2.trans PartialCosts.part25.2,
      hR.1.trans PartialCosts.part57.1, hR.2.trans PartialCosts.part57.2⟩

attribute [local irreducible] ReducedWindowArchives.load0 ReducedWindowArchives.load1
  ReducedWindowArchives.restore0 ReducedWindowArchives.restore1 in
theorem archive150To20_phys (d : Bool) :
    GatePhysical (archiveLoad150To20 d) ∧ GatePhysical (archiveRestore150To20 d) := by
  have h := arch150_ok
  have hh := arch150_heads_ok
  exact ⟨WindowPhysicalW.appP (WindowPhysicalW.load_codec_phys _ h.2.1 h.1.ge d)
      (physical_of_proper _ (fun g hg => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hh.2.2.2.2.2.2.2.2.1 g hg)).1)).1,
    WindowPhysicalW.appP (WindowPhysicalW.restore_codec_phys _ h.2.2.2.2.1 h.2.2.2.1.ge d)
      (physical_of_proper _ (fun g hg => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hh.2.2.2.2.2.2.2.2.2 g hg)).1)).1⟩

attribute [local irreducible] ReducedWindowArchives.load0 ReducedWindowArchives.load1
  ReducedWindowArchives.restore0 ReducedWindowArchives.restore1 in
theorem archive150To20_cov (d : Bool) :
    WindowCovered.CoveredW (archiveLoad150To20 d) ∧ WindowCovered.CoveredW (archiveRestore150To20 d) := by
  have h := arch150_ok
  have hh := arch150_heads_ok
  have hmvL : AllW (fun q => WindowCovered.domainW q = true) (swapsG (moveLoadPairs 165)) :=
    fun g hg q hq => List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hh.2.2.2.2.2.2.2.2.1 g hg)).2 q hq
  have hmvR : AllW (fun q => WindowCovered.domainW q = true) (swapsG (moveRestorePairs 165 (e0P20 165 + 6))) :=
    fun g hg q hq => List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hh.2.2.2.2.2.2.2.2.2 g hg)).2 q hq
  constructor
  · rw [archiveLoad150To20]
    refine WindowCovered.appW (fun q hq => ?_) (allW_programs hmvL).1
    rw [renameProgram_support] at hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hplt : p < 155 := by cases d; exact Partial.load1_ports p hp; exact Partial.load0_ports p hp
    rw [List.getD_eq_getElem _ _ (by rw [h.1]; exact hplt)]
    exact h.2.2.1 _ (List.getElem_mem _)
  · rw [archiveRestore150To20]
    refine WindowCovered.appW (fun q hq => ?_) (allW_programs hmvR).1
    rw [renameProgram_support] at hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hplt : p < 150 := by cases d; exact Partial.restore1_ports p hp; exact Partial.restore0_ports p hp
    rw [List.getD_eq_getElem _ _ (by rw [h.2.2.2.1]; exact hplt)]
    exact h.2.2.2.2.2 _ (List.getElem_mem _)

/-! ### Section 2: Full Mixed 15/20-Tick Window Fold (`MixedWindow`) -/

namespace MixedWindow

def packW (d : Bool) (s t : Nat) : Program :=
  renameProgram (OB5.sig s) (Rolling1588.packAtTick d t)

def unpackW (d : Bool) (s t : Nat) : Program :=
  renameProgram (OB5.sig s) (Rolling1588.unpackAtTick d t)

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow.tickW
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow.recvW
/-- Standard 15-tick prefix blocks `j = 1..6` (`s = 60..135`) and suffix blocks `j = 21..24` (`s = 360..405`). -/
def block15F (d : Bool) (i j : Fin 26) : List Program :=
  [Shadow7.enterP j, Shadow7.routed j 0 1, packW d (start j) (start j - 10),
   Shadow7.archiveLoadP i d, Shadow7.routed j 1 14, CRTBarrel.leave j]

def block15R (d : Bool) (i j : Fin 26) : List Program :=
  [CRTBarrel.unleave j, TickCut.Tail.selected j 1 14, Shadow7.archiveRestoreP i d,
   unpackW d (start j) (start j - 10), Shadow7.unrouted j 0 1, Shadow7.enterInvP j]

/-- 20-tick block `j : Fin 10` (`s = 165 + 20*j`): `j = 0` closes `s = 150` (1 pack + transition archive);
`j = 1..8` close `j - 1` (2 five-tick packs + 10-tick archive). -/
def block20F (d : Bool) (j : Fin 10) : List Program :=
  let s := start20 j
  if h : j.val = 0 then
    [enterP20 j, routed20 j 0 1, packW d 165 155, archiveLoad150To20 d, routed20 j 1 19, leaveP20Red j]
  else
    [enterP20 j, routed20 j 0 1, packW d s (s - 15), packW d s (s - 10),
     archiveLoadP20 ⟨j.val - 1, by omega⟩ d, routed20 j 1 19, leaveP20Red j]

def block20R (d : Bool) (j : Fin 10) : List Program :=
  let s := start20 j
  if h : j.val = 0 then
    [leaveInvP20Red j, unrouted20 j 1 19, archiveRestore150To20 d, unpackW d 165 155, unrouted20 j 0 1, enterInvP20 j]
  else
    [leaveInvP20Red j, unrouted20 j 1 19, archiveRestoreP20 ⟨j.val - 1, by omega⟩ d,
     unpackW d s (s - 10), unpackW d s (s - 15), unrouted20 j 0 1, enterInvP20 j]

def prefixPairs : List (Fin 26 × Fin 26) :=
  [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩),
   (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨3, by decide⟩, ⟨4, by decide⟩),
   (⟨4, by decide⟩, ⟨5, by decide⟩), (⟨5, by decide⟩, ⟨6, by decide⟩)]

def j0 : Fin 26 := ⟨0, by decide⟩
def j6 : Fin 26 := ⟨6, by decide⟩
def j7 : Fin 26 := ⟨7, by decide⟩

/-! Exact counts of 15-tick `CRTBarrel.leave`/`unleave` (standalone, using `Shadow7.leaveMove_counts`). -/

theorem leave15_counts (j : Fin 26) (hj : j.val ≤ 24) :
    toffoliCount (CRTBarrel.leave j) =
      CRTBarrel.adjustWidth (start j) + Shadow7.liveW (start j) + 3 * Shadow7.lowsP (start j) + 94 +
        CRTBarrel.barrelT (start j) false ∧
    toffoliCount (CRTBarrel.unleave j) =
      CRTBarrel.adjustWidth (start j) + Shadow7.liveW (start j) + 2 * Shadow7.lowsP (start j) + 124 +
        CRTBarrel.barrelT (start j) true ∧
    measurementCount (CRTBarrel.leave j) =
      CRTBarrel.adjustWidth (start j) + Shadow7.liveW (start j) + Shadow7.lowsP (start j) + 86 +
        CRTBarrel.barrelM (start j) false ∧
    measurementCount (CRTBarrel.unleave j) =
      CRTBarrel.adjustWidth (start j) + Shadow7.liveW (start j) + 2 * Shadow7.lowsP (start j) + 56 +
        CRTBarrel.barrelM (start j) true := by
  obtain ⟨h1, h2, h3, h4, _, _⟩ := CRTWindow.leave_metrics j (Nat.zero_le _) hj
  exact ⟨h1, h2, h3, h4⟩

theorem archive15_counts (j : Fin 26) (d : Bool) :
    toffoliCount (Shadow7.archiveLoadP j d) = (if d then 39 else 40) ∧
    measurementCount (Shadow7.archiveLoadP j d) = (if d then 46 else 47) ∧
    toffoliCount (Shadow7.archiveRestoreP j d) = (if d then 49 else 46) ∧
    measurementCount (Shadow7.archiveRestoreP j d) = (if d then 42 else 39) := by
  have h := Shadow7.archive_counts j 0 d
  cases d
  · exact ⟨h.1.trans PartialCosts.part9.1, h.2.1.trans PartialCosts.part9.2,
      h.2.2.2.1.trans PartialCosts.part43.1, h.2.2.2.2.1.trans PartialCosts.part43.2⟩
  · exact ⟨h.1.trans PartialCosts.part25.1, h.2.1.trans PartialCosts.part25.2,
      h.2.2.2.1.trans PartialCosts.part57.1, h.2.2.2.2.1.trans PartialCosts.part57.2⟩

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow.exitArch_counts
theorem archive20_tm (j : Fin 10) (d : Bool) :
    toffoliCount (archiveLoadP20 j d) = (if d then 39 else 40) ∧
    measurementCount (archiveLoadP20 j d) = (if d then 46 else 47) ∧
    toffoliCount (archiveRestoreP20 j d) = (if d then 49 else 46) ∧
    measurementCount (archiveRestoreP20 j d) = (if d then 42 else 39) := by
  have h := archive20_counts j d
  cases d
  · exact ⟨h.1.trans PartialCosts.part9.1, h.2.1.trans PartialCosts.part9.2,
      h.2.2.2.1.trans PartialCosts.part43.1, h.2.2.2.2.1.trans PartialCosts.part43.2⟩
  · exact ⟨h.1.trans PartialCosts.part25.1, h.2.1.trans PartialCosts.part25.2,
      h.2.2.2.1.trans PartialCosts.part57.1, h.2.2.2.2.1.trans PartialCosts.part57.2⟩

theorem packW_counts (d : Bool) (s t : Nat) (h5 : t ≠ 5) (hd : History5.packDue t = true) :
    toffoliCount (packW d s t) = 9 ∧ measurementCount (packW d s t) = 4 ∧
    toffoliCount (unpackW d s t) = 11 ∧ measurementCount (unpackW d s t) = 2 :=
  WindowFold.pack_counts d s t h5 hd

theorem block15F_counts (d : Bool) (i j : Fin 26) (hj : j.val ≤ 24)
    (h5 : start j - 10 ≠ 5) (hd : History5.packDue (start j - 10) = true) :
    ((block15F d i j).map toffoliCount).sum =
      (if d then 54 else 55) + 30 * (Shadow7.smallBits j + 16) +
      (CRTBarrel.adjustWidth (start j) + Shadow7.liveW (start j) + 3 * Shadow7.lowsP (start j) + 94 +
        CRTBarrel.barrelT (start j) false) ∧
    ((block15F d i j).map measurementCount).sum =
      (if d then 52 else 53) + 15 * (Shadow7.smallBits j + 16) +
      (CRTBarrel.adjustWidth (start j) + Shadow7.liveW (start j) + Shadow7.lowsP (start j) + 86 +
        CRTBarrel.barrelM (start j) false) := by
  have e := Shadow7.enter_counts j
  have r0 := WindowFold7.routed_counts j 0 1 (by decide)
  have r1 := WindowFold7.routed_counts j 1 14 (by decide)
  have pk := packW_counts d (start j) (start j - 10) h5 hd
  have ar := archive15_counts i d
  have lv := leave15_counts j hj
  simp only [block15F, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    e.1, e.2.2.1, r0.1, r0.2.1, r1.1, r1.2.1, pk.1, pk.2.1, ar.1, ar.2.1, lv.1, lv.2.2.1]
  cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact ⟨by omega, by omega⟩

theorem block15R_counts (d : Bool) (i j : Fin 26) (hj : j.val ≤ 24)
    (h5 : start j - 10 ≠ 5) (hd : History5.packDue (start j - 10) = true) :
    ((block15R d i j).map toffoliCount).sum + 14 =
      (if d then 66 else 63) + 15 * (2 * (Shadow7.smallBits j + 16) - 1) +
      (CRTBarrel.adjustWidth (start j) + Shadow7.liveW (start j) + 2 * Shadow7.lowsP (start j) + 124 +
        CRTBarrel.barrelT (start j) true) ∧
    ((block15R d i j).map measurementCount).sum =
      (if d then 47 else 44) + 15 * (Shadow7.smallBits j + 16) +
      (CRTBarrel.adjustWidth (start j) + Shadow7.liveW (start j) + 2 * Shadow7.lowsP (start j) + 56 +
        CRTBarrel.barrelM (start j) true) + 14 := by
  have e := Shadow7.enter_counts j
  have r0 := WindowFold7.routed_counts j 0 1 (by decide)
  have r1 := WindowFold7.routed_counts j 1 14 (by decide)
  have sl := sel14_counts j
  have pk := packW_counts d (start j) (start j - 10) h5 hd
  have ar := archive15_counts i d
  have lv := leave15_counts j hj
  simp only [block15R, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sl.1, sl.2,
    e.2.1, e.2.2.2.1, r0.2.2.1, r0.2.2.2, r1.2.2.1, r1.2.2.2, pk.2.2.1, pk.2.2.2, ar.2.2.1, ar.2.2.2,
    lv.2.1, lv.2.2.2]
  cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact ⟨by omega, by omega⟩

def b20TF (d : Bool) (j : Fin 10) : Nat :=
  let s := start20 j
  (if j.val = 0 then (if d then 54 else 55) else (if d then 63 else 64)) + 40 * (sbP20 s + 21) +
  (TrimHigh.adjustWidth s + liveW20 s + 3 * lowsP20 s + 125 + barrel20T s false)

def b20TR (d : Bool) (j : Fin 10) : Nat :=
  let s := start20 j
  (if j.val = 0 then (if d then 66 else 63) else (if d then 77 else 74)) + 20 * (2 * (sbP20 s + 21) - 1) +
  (TrimHigh.adjustWidth s + liveW20 s + 2 * lowsP20 s + 165 + barrel20T s true)

def b20MF (d : Bool) (j : Fin 10) : Nat :=
  let s := start20 j
  (if j.val = 0 then (if d then 52 else 53) else (if d then 56 else 57)) + 20 * (sbP20 s + 21) +
  (TrimHigh.adjustWidth s + liveW20 s + lowsP20 s + 116 + barrel20M s false)

def b20MR (d : Bool) (j : Fin 10) : Nat :=
  let s := start20 j
  (if j.val = 0 then (if d then 47 else 44) else (if d then 49 else 46)) + 20 * (sbP20 s + 21) +
  (TrimHigh.adjustWidth s + liveW20 s + 2 * lowsP20 s + 76 + barrel20M s true)

theorem block20F_counts (d : Bool) (j : Fin 10) :
    ((block20F d j).map toffoliCount).sum = b20TF d j ∧
    ((block20F d j).map measurementCount).sum = b20MF d j := by
  have e := enter20_counts j
  have r0 := routed20_counts j 0 1 (by decide)
  have r1 := routed20_counts j 1 19 (by decide)
  have lv := leave20Red_counts j
  by_cases h0 : j.val = 0
  · have pk := packW_counts d 165 155 (by decide) (by decide)
    have ar := archive150To20_counts d
    simp only [block20F, h0, ↓reduceDIte, ↓reduceIte, b20TF, b20MF, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, e.1, e.2.2.1, r0.1, r0.2.1, r1.1, r1.2.1, pk.1, pk.2.1,
      ar.1, ar.2.1, lv.1, lv.2.2.1, smallBits20]
    cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact ⟨by omega, by omega⟩
  · have hs1 : start20 j - 15 ≠ 5 := by unfold start20; omega
    have hs2 : start20 j - 10 ≠ 5 := by unfold start20; omega
    have hd1 : History5.packDue (start20 j - 15) = true := by
      simp only [History5.packDue, start20, decide_eq_true_eq]; omega
    have hd2 : History5.packDue (start20 j - 10) = true := by
      simp only [History5.packDue, start20, decide_eq_true_eq]; omega
    have pk1 := packW_counts d (start20 j) (start20 j - 15) hs1 hd1
    have pk2 := packW_counts d (start20 j) (start20 j - 10) hs2 hd2
    have ar := archive20_tm ⟨j.val - 1, by omega⟩ d
    simp only [block20F, h0, ↓reduceDIte, ↓reduceIte, b20TF, b20MF, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, e.1, e.2.2.1, r0.1, r0.2.1, r1.1, r1.2.1,
      pk1.1, pk1.2.1, pk2.1, pk2.2.1, ar.1, ar.2.1, lv.1, lv.2.2.1, smallBits20]
    cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact ⟨by omega, by omega⟩

theorem block20R_counts (d : Bool) (j : Fin 10) :
    ((block20R d j).map toffoliCount).sum = b20TR d j ∧
    ((block20R d j).map measurementCount).sum = b20MR d j := by
  have e := enter20_counts j
  have r0 := routed20_counts j 0 1 (by decide)
  have r1 := routed20_counts j 1 19 (by decide)
  have lv := leave20Red_counts j
  by_cases h0 : j.val = 0
  · have pk := packW_counts d 165 155 (by decide) (by decide)
    have ar := archive150To20_counts d
    simp only [block20R, h0, ↓reduceDIte, ↓reduceIte, b20TR, b20MR, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, e.2.1, e.2.2.2.1, r0.2.2.1, r0.2.2.2, r1.2.2.1, r1.2.2.2,
      pk.2.2.1, pk.2.2.2, ar.2.2.1, ar.2.2.2, lv.2.1, lv.2.2.2.1, smallBits20]
    cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact ⟨by omega, by omega⟩
  · have hs1 : start20 j - 15 ≠ 5 := by unfold start20; omega
    have hs2 : start20 j - 10 ≠ 5 := by unfold start20; omega
    have hd1 : History5.packDue (start20 j - 15) = true := by
      simp only [History5.packDue, start20, decide_eq_true_eq]; omega
    have hd2 : History5.packDue (start20 j - 10) = true := by
      simp only [History5.packDue, start20, decide_eq_true_eq]; omega
    have pk1 := packW_counts d (start20 j) (start20 j - 15) hs1 hd1
    have pk2 := packW_counts d (start20 j) (start20 j - 10) hs2 hd2
    have ar := archive20_tm ⟨j.val - 1, by omega⟩ d
    simp only [block20R, h0, ↓reduceDIte, ↓reduceIte, b20TR, b20MR, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, e.2.1, e.2.2.2.1, r0.2.2.1, r0.2.2.2, r1.2.2.1, r1.2.2.2,
      pk1.2.2.1, pk1.2.2.2, pk2.2.2.1, pk2.2.2.2, ar.2.2.1, ar.2.2.2, lv.2.1, lv.2.2.2.1, smallBits20]
    cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact ⟨by omega, by omega⟩

def b15TF (d : Bool) (j : Fin 26) : Nat :=
  (if d then 54 else 55) + 30 * (Shadow7.smallBits j + 16) +
  (CRTBarrel.adjustWidth (start j) + Shadow7.liveW (start j) + 3 * Shadow7.lowsP (start j) + 94 +
    CRTBarrel.barrelT (start j) false)

def b15TR (d : Bool) (j : Fin 26) : Nat :=
  (if d then 66 else 63) + 15 * (2 * (Shadow7.smallBits j + 16) - 1) +
  (CRTBarrel.adjustWidth (start j) + Shadow7.liveW (start j) + 2 * Shadow7.lowsP (start j) + 124 +
    CRTBarrel.barrelT (start j) true)

def b15MF (d : Bool) (j : Fin 26) : Nat :=
  (if d then 52 else 53) + 15 * (Shadow7.smallBits j + 16) +
  (CRTBarrel.adjustWidth (start j) + Shadow7.liveW (start j) + Shadow7.lowsP (start j) + 86 +
    CRTBarrel.barrelM (start j) false)

def b15MR (d : Bool) (j : Fin 26) : Nat :=
  (if d then 47 else 44) + 15 * (Shadow7.smallBits j + 16) +
  (CRTBarrel.adjustWidth (start j) + Shadow7.liveW (start j) + 2 * Shadow7.lowsP (start j) + 56 +
    CRTBarrel.barrelM (start j) true)

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow.sum_flatMap_eq
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow.routed15_phys
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow.leave15_phys
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow.leave15_cov
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow.archive15_phys
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow.archive15_cov
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow.routed15_cov
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow.all_of_list
end MixedWindow

/-! ### Section 3: 22-Bank Field Schedule (`MixedFieldBanks`) -/

namespace MixedFieldBanks
open ECDSAAdd.Entrant.StairArchiveInactive

def mixedBankList : List Nat :=
  [10, 13, 16, 19, 22, 25, 28, 31, 35, 39, 43, 47, 51, 55, 59, 63, 67, 71, 74, 77, 80, 83]

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.MixedFieldBanks.mixedBankIds
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.MixedFieldBanks.mixedBankIds_card
private theorem bank39_safe : (safe 39 false && safe 39 true) = true := by decide +kernel
private theorem bank47_safe : (safe 47 false && safe 47 true) = true := by decide +kernel
private theorem oldMixedBanks_in_starts :
    ∀ b ∈ [16, 19, 22, 25, 28, 31, 43, 55, 67], b ∈ starts := by
  decide

attribute [local irreducible] packet wires preimage cover savedSites in
private theorem avoids_of_safe {j : Nat} (hj : j < 100) (hs : (safe j false && safe j true) = true)
    (d second : Bool) (q : Wire) (save : q ∈ savedSites j second) :
    q ∉ wires (packet d (if second then j + 1 else j)) := by
  intro used
  simp only [Bool.and_eq_true] at hs
  have pass : safe j second = true := by cases second; exact hs.1; exact hs.2
  let k := if second then j + 1 else j
  have hk : k < 102 := by dsimp only [k]; split <;> omega
  change (savedSites j second).all (fun z => decide (preimage k z ∉ cover k)) = true at pass
  have exc : preimage k q ∉ cover k := of_decide_eq_true (List.all_eq_true.mp pass q save)
  exact exc (original d k hk used)

attribute [local irreducible] packet wires preimage cover savedSites in
theorem packet_avoids_mixed (j : Nat) (hj : j ∈ mixedBankList) (d second : Bool)
    (q : Wire) (save : q ∈ savedSites j second) :
    q ∉ wires (packet d (if second then j + 1 else j)) := by
  simp only [mixedBankList, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact avoids_of_safe (by decide) bank10_safe d second q save
  · exact avoids_of_safe (by decide) bank13_safe d second q save
  · exact packet_avoids 16 (oldMixedBanks_in_starts 16 (by decide)) d second q save
  · exact packet_avoids 19 (oldMixedBanks_in_starts 19 (by decide)) d second q save
  · exact packet_avoids 22 (oldMixedBanks_in_starts 22 (by decide)) d second q save
  · exact packet_avoids 25 (oldMixedBanks_in_starts 25 (by decide)) d second q save
  · exact packet_avoids 28 (oldMixedBanks_in_starts 28 (by decide)) d second q save
  · exact packet_avoids 31 (oldMixedBanks_in_starts 31 (by decide)) d second q save
  · exact avoids_of_safe (by decide) bank35_safe d second q save
  · exact avoids_of_safe (by decide) bank39_safe d second q save
  · exact packet_avoids 43 (oldMixedBanks_in_starts 43 (by decide)) d second q save
  · exact avoids_of_safe (by decide) bank47_safe d second q save
  · exact avoids_of_safe (by decide) bank51_safe d second q save
  · exact packet_avoids 55 (oldMixedBanks_in_starts 55 (by decide)) d second q save
  · exact avoids_of_safe (by decide) bank59_safe d second q save
  · exact avoids_of_safe (by decide) bank63_safe d second q save
  · exact packet_avoids 67 (oldMixedBanks_in_starts 67 (by decide)) d second q save
  · exact avoids_of_safe (by decide) bank71_safe d second q save
  · exact avoids_of_safe (by decide) bank74_safe d second q save
  · exact avoids_of_safe (by decide) bank77_safe d second q save
  · exact avoids_of_safe (by decide) bank80_safe d second q save
  · exact avoids_of_safe (by decide) bank83_safe d second q save

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.MixedFieldBanks.orderedM
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.MixedFieldBanks.mixedGroup84
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.MixedFieldBanks.mixedGroup84_measure
end MixedFieldBanks

end ECDSAAdd.Entrant.StairPacket.Shadow20
end

section

/-!
# 20-Tick Entry & Archive Semantics (`EnterJ20`, `ArchiveJ20`, `Archive150`)

1. **`EnterJ20`**: Instantiates `EnterProof17` with `k = 20` and `b = sbP20 (start20 j)` across
   all 9 twenty-tick blocks (`j : Fin 10`, `s = 165, 185, ..., 325`):
   - `from_full`, `ready_from_cut_at`, `ready_pending_at`, `high_from_cut`, `return_packed`,
     and `return_pending` for `enterP20 j` / `enterInvP20 j`.
2. **`ArchiveJ20`**: Instantiates `ArchivePortAction.packet` for all 9 twenty-tick archives
   `archiveLoadP20 j d` / `archiveRestoreP20 j d` (`start20 j + 20`, flags `nextE0_20 + 6..8`):
   - `load_run`, `restore_run`, `roundtrip`, `head_port_eq`, and `kept_stock`.
3. **`Archive150`**: Instantiates `ArchivePortAction.packet` for the `s = 150 -> 165` transition
   archive `archiveLoad150To20 d` / `archiveRestore150To20 d` (tick `165`, flags `e0P20 165 + 6..8`):
   - `load_run`, `restore_run`, `roundtrip`, `head_port_eq`, and `kept_stock`.
-/

namespace ECDSAAdd.Entrant.StairPacket.Shadow20

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.EnterProof17
open ECDSAAdd.Entrant.StairPacket.ArchivePortAction

/-! ### Section 1: 20-Tick Entry (`EnterJ20`) -/

namespace EnterJ20

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- Shifted enter coordinate `sbP20 (start20 j) + 5` matching `enterFix17`. -/
def h20 (j : Fin 10) : Nat := sbP20 (start20 j) + 5

def railA (j : Fin 10) : List Wire :=
  [start20 j + h20 j + 31, start20 j + h20 j + 32]

def railB (j : Fin 10) : List Wire :=
  [h20 j + 801, h20 j + 802]

def gate (j : Fin 10) : Wire := start20 j + 15
def flagN (j : Fin 10) : Wire := h20 j + 1579
def flagF (j : Fin 10) : Wire := h20 j + 1577
def flagU (j : Fin 10) : Wire := h20 j + 1578
def parked (j : Fin 10) : Wire := h20 j + 803

def clear (j : Fin 10) : List Wire :=
  [h20 j + 1574, h20 j + 1575, h20 j + 1576, 1556]

def ports (j : Fin 10) : List Wire :=
  [start20 j + h20 j + 31, start20 j + h20 j + 32,
   h20 j + 801, h20 j + 802, start20 j + 15,
   h20 j + 1579, h20 j + 1577, h20 j + 1578, h20 j + 803,
   h20 j + 1574, h20 j + 1575, h20 j + 1576, 1556]

def map (j : Fin 10) (q : Wire) : Wire := (ports j).getD q 0

def lowerPairs (j : Fin 10) : List (Wire × Wire) :=
  [(start20 j + h20 j + 31, h20 j + 801), (start20 j + h20 j + 32, h20 j + 802)]

def upperPairs (j : Fin 10) : List (Wire × Wire) :=
  (List.range (wpP20 (start20 j) - 2)).map fun i =>
    (start20 j + h20 j + 33 + i, h20 j + 803 + i)

def upperTail (j : Fin 10) : List (Wire × Wire) :=
  (List.range (wpP20 (start20 j) - 3)).map fun i =>
    (start20 j + h20 j + 34 + i, h20 j + 804 + i)

def saved (j : Fin 10) : List Wire :=
  [h20 j + 1574, h20 j + 1575, h20 j + 1576] ++ (upperTail j).map Prod.snd

def pending (j : Fin 10) : List Wire :=
  [h20 j + 1580, h20 j + 1581, h20 j + 1582]

def lowA (j : Fin 10) : List Wire := List.range' (start20 j + 16) (sbP20 (start20 j) + 20)
def lowB (j : Fin 10) : List Wire := List.range' 786 (sbP20 (start20 j) + 20)

def safe (j : Fin 10) (q : Wire) : Prop :=
  (q < start20 j + 16 ∨ start20 j + h20 j + 31 ≤ q) ∧ (q < 786 ∨ h20 j + 801 ≤ q)

def lay (j : Fin 10) : SkywalkIntegerLayout := W.compactSkywalkTickLayout base (start20 j)
def pull (j : Fin 10) : Wire → Wire := OB5.sig (start20 j - 1)
def carryPorts (j : Fin 10) : List Wire :=
  ((IntegerPacket.ports (shape20 j) 0).carry).map (windowNet20 j)
def rest (j : Fin 10) : List Wire := (carryPorts j).drop 1
def guarded (j : Fin 10) : List Wire :=
  ports j ++ [flagN j, flagF j, flagU j] ++ RailPair.sites (upperPairs j)

theorem ports_length (j : Fin 10) : (ports j).length = EnterProof17.width := rfl

theorem inc_all : ∀ j : Fin 10, ∀ a b : Fin EnterProof17.width, map j a = map j b → a = b := by
  decide +kernel

theorem inc (j : Fin 10) : ∀ a b : Fin EnterProof17.width, map j a = map j b → a = b := inc_all j

theorem emitted (j : Fin 10) : enterP20 j = renameProgram (map j) EnterProof17.forward := rfl
theorem emittedInv (j : Fin 10) : enterInvP20 j = renameProgram (map j) EnterProof17.backward := rfl

theorem frame (j : Fin 10) :
    start20 j = 165 + 20 * j.val ∧ j.val < 10 ∧
    2 * sbP20 (start20 j) + start20 j ≤ 492 ∧
    491 ≤ 2 * sbP20 (start20 j) + start20 j ∧
    70 < wpP20 (start20 j) ∧ wpP20 (start20 j) + h20 j ≤ 243 := by
  have arith : ∀ k : Fin 10,
      2 * sbP20 (start20 k) + start20 k ≤ 492 ∧
      491 ≤ 2 * sbP20 (start20 k) + start20 k ∧
      70 < wpP20 (start20 k) ∧ wpP20 (start20 k) + h20 k ≤ 243 := by
    decide +kernel
  exact ⟨rfl, j.isLt, arith j⟩

theorem upperSites (j : Fin 10) {q : Wire} (h : q ∈ RailPair.sites (upperPairs j)) :
    (start20 j + h20 j + 33 ≤ q ∧ q + 2 < start20 j + h20 j + 33 + wpP20 (start20 j)) ∨
    (h20 j + 803 ≤ q ∧ q + 2 < h20 j + 803 + wpP20 (start20 j)) := by
  simp only [RailPair.sites, upperPairs, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨p, ⟨i, hi, rfl⟩, hp⟩ := h
  simp only [Wire] at *
  rcases hp with rfl | rfl <;> omega

theorem portsRegion (j : Fin 10) {q : Wire} (h : q ∈ ports j) :
    (start20 j + h20 j + 31 ≤ q ∧ q ≤ start20 j + h20 j + 32) ∨
    (h20 j + 801 ≤ q ∧ q ≤ h20 j + 803) ∨
    q = start20 j + 15 ∨
    (h20 j + 1574 ≤ q ∧ q ≤ h20 j + 1579) ∨
    q = 1556 := by
  simp only [ports, List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [Wire] at *
  omega

private theorem aperture_all : ∀ j : Fin 10,
    pull j (gate j) = (lay j).previous ∧
    (railA j).map (pull j) = ((lay j).a.drop (sbP20 (start20 j) + 20)).take 2 ∧
    (railB j).map (pull j) = ((lay j).b.drop (sbP20 (start20 j) + 20)).take 2 ∧
    sbP20 (start20 j) + 20 + 3 ≤ (lay j).a.length ∧
    sbP20 (start20 j) + 20 + 3 ≤ (lay j).b.length ∧
    pull j (start20 j + h20 j + 33) = (lay j).a.getD (sbP20 (start20 j) + 20 + 2) 0 ∧
    pull j (h20 j + 803) = (lay j).b.getD (sbP20 (start20 j) + 20 + 2) 0 ∧
    (∀ q ∈ clear j, pull j q ∈ (lay j).carry) := by
  decide +kernel

theorem park_mem (j : Fin 10) : (start20 j + h20 j + 33, h20 j + 803) ∈ upperPairs j := by
  have f := frame j
  unfold upperPairs
  exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩

theorem protected0 (j : Fin 10) : ∀ q ∈ gate j :: (railA j ++ railB j ++ clear j),
    q ≠ flagN j ∧ q ≠ flagF j ∧ q ≠ flagU j ∧ q ∉ RailPair.sites (upperPairs j) := by
  have f := frame j
  intro q hq
  simp only [gate, railA, railB, clear, flagN, flagF, flagU, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at hq ⊢
  refine ⟨by simp only [Wire] at *; omega, by simp only [Wire] at *; omega,
    by simp only [Wire] at *; omega, fun hs => ?_⟩
  have u := upperSites j hs
  simp only [Wire] at *
  omega

def layout (j : Fin 10) :
    EnterProof17.Aperture (lowerPairs j) (upperPairs j) (gate j) (flagN j) (flagF j) (flagU j)
      (ports j) (lay j) (pull j) (sbP20 (start20 j) + 20) where
  a := railA j
  b := railB j
  park := (start20 j + h20 j + 33, h20 j + 803)
  spec := ⟨rfl, rfl, clear j, rfl⟩
  g0 := (aperture_all j).1
  xa := (aperture_all j).2.1
  xb := (aperture_all j).2.2.1
  na := (aperture_all j).2.2.2.1
  nb := (aperture_all j).2.2.2.2.1
  parked := park_mem j
  pa := (aperture_all j).2.2.2.2.2.1
  pb := (aperture_all j).2.2.2.2.2.2.1
  protected0 := protected0 j
  temps := (aperture_all j).2.2.2.2.2.2.2

theorem from_full (j : Fin 10) (raw v : State) (z : SkywalkNat.State) (G S : Bool) (m : List Bool)
    (small : Shadow7.SmallIfFar (sbP20 (start20 j)) 20 z)
    (p : PackedCut (lowerPairs j) (upperPairs j) (gate j) (flagN j) (flagF j) (flagU j)
      (PortalValues.negative S z.u) (decide (Shadow.far (sbP20 (start20 j)) 20 z))
      (decide (Shadow.far (sbP20 (start20 j)) 20 z ∧ 2 ^ sbP20 (start20 j) ≤ z.u))
      (pullState (pull j) raw) v)
    (input : SkywalkIntegerInput (lay j) (SkywalkRails.encode G S z.u z.v).a
      (SkywalkRails.encode G S z.u z.v).b G raw.basis) :
    let next := run (enterP20 j) m v
    next.phase = v.phase ∧
    (∀ q ∈ wires EnterProof17.forward,
      next.basis (map j q) = (EnterProof17.shadowRow (sbP20 (start20 j)) 20 z G S).testBit q) ∧
    ∀ q ∉ wires (enterP20 j), next.basis q = v.basis q := by
  have src := EnterProof17.read_packed (layout j) raw v z G S p input
  apply EnterProof17.actual_shadow (map j) (enterP20 j) false (sbP20 (start20 j)) 20 z G S small
    (inc j) (emitted j) v m
  intro q h
  have lim : wires EnterProof17.forward ⊆ Finset.range 13 := by
    apply ArchiveFieldScratch.bounded; decide +kernel
  have hv := EnterProof.bitAt (ports j) v.basis q
    ((show (ports j).length = 13 from rfl) ▸ Finset.mem_range.mp (lim h))
  rw [src] at hv
  exact hv

theorem programCover (j : Fin 10) : wires (enterP20 j) ⊆ (ports j).toFinset := by
  rw [emitted j, renameProgram_support, EnterProof17.forward_all]
  intro q hq
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
  have lt : w < (ports j).length := Finset.mem_range.mp hw
  rw [List.mem_toFinset, map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some]
  exact List.getElem_mem lt

theorem notWire (j : Fin 10) {q : Wire} (h : q ∉ ports j) : q ∉ wires (enterP20 j) :=
  fun m => h (List.mem_toFinset.mp (programCover j m))

theorem noLow (j : Fin 10) : ∀ q ∈ guarded j, safe j q := by
  have f := frame j
  intro q hq
  simp only [guarded, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  unfold safe
  rcases hq with (hp | hn) | hs
  · have r := portsRegion j hp; simp only [Wire] at *; omega
  · simp only [flagN, flagF, flagU, Wire] at *; omega
  · have u := upperSites j hs; simp only [Wire] at *; omega

theorem lowUnsafe (j : Fin 10) : ∀ w ∈ lowA j ++ lowB j, ¬ safe j w := by
  intro w h
  simp only [lowA, lowB, safe, h20, List.mem_append, List.mem_range'_1, Wire] at *
  omega

private theorem lowX_all : ∀ j : Fin 10,
    (lowA j).map (pull j) = (lay j).a.take (sbP20 (start20 j) + 20) ∧
    (lowB j).map (pull j) = (lay j).b.take (sbP20 (start20 j) + 20) := by
  decide +kernel

theorem protects (j : Fin 10) (q : Wire) (h : q ∈ lowA j ++ lowB j) :
    q ∉ wires (enterP20 j) ∧ q ≠ flagN j ∧ q ≠ flagF j ∧ q ≠ flagU j ∧
      q ∉ RailPair.sites (upperPairs j) := by
  have bad := lowUnsafe j q h
  have gone : q ∉ guarded j := fun mem => bad (noLow j q mem)
  simp only [guarded, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at gone
  exact ⟨notWire j gone.1.1, gone.1.2.1, gone.1.2.2.1, gone.1.2.2.2, gone.2⟩

def placement (j : Fin 10) :
    EnterProof17.WordPlacement (b := sbP20 (start20 j)) (k := 20) (layout j) (enterP20 j) where
  lowA := lowA j
  lowB := lowB j
  al := List.length_range'
  bl := List.length_range'
  xa := (lowX_all j).1
  xb := (lowX_all j).2
  aTop := rfl
  bTop := rfl
  protected0 := protects j
  portsCount := rfl

/-- 20-tick version of `EnterProof17.FramePorts`. -/
structure FramePorts20 {lo hi g n f u rs L net b P} {A : Aperture lo hi g n f u rs L net (b + 20)}
    (place : WordPlacement (b := b) (k := 20) A P) (j : Fin 10) : Prop where
  a : (IntegerPacket.ports (shape20 j) 0).a.map (windowNet20 j) = place.lowA ++ A.a
  bSites : (IntegerPacket.ports (shape20 j) 0).b.map (windowNet20 j) = place.lowB ++ A.b
  prev : windowNet20 j (IntegerPacket.ports (shape20 j) 0).previous = rs.getD 4 0
  carry : ∀ q ∈ (IntegerPacket.ports (shape20 j) 0).carry, let v := windowNet20 j q
    v ∈ rs.drop 12 ∨ (v ∉ wires P ∧ net v ∈ L.carry ∧ v ≠ n ∧ v ≠ f ∧ v ≠ u ∧ v ∉ RailPair.sites hi)
  ext : ∀ r : Fin 20, let q := windowNet20 j (IntegerPacket.ports (shape20 j) r).ext
    q ∉ wires P ∧ (q ∈ hi.map Prod.fst ∨ (net q = L.ext ∧ q ≠ n ∧ q ≠ f ∧ q ≠ u ∧ q ∉ RailPair.sites hi))
  hist : ∀ r : Fin 20, let q := windowNet20 j (IntegerPacket.ports (shape20 j) r).history
    q ∉ wires P ∧ q ≠ n ∧ q ≠ f ∧ q ≠ u ∧ q ∉ RailPair.sites hi

theorem complete20 {lo hi g n f u rs L net b P} {A : Aperture lo hi g n f u rs L net (b + 20)}
    {place : WordPlacement (b := b) (k := 20) A P} {j : Fin 10} (frame : FramePorts20 place j)
    (z : SkywalkNat.State) (G S : Bool) (small : Shadow7.SmallIfFar b 20 z)
    (raw pre post : State)
    (cut : PackedCut lo hi g n f u (PortalValues.negative S z.u) (decide (Shadow.far b 20 z))
      (decide (Shadow.far b 20 z ∧ 2 ^ b ≤ z.u)) (pullState net raw) pre)
    (input : SkywalkIntegerInput L (SkywalkRails.encode G S z.u z.v).a
      (SkywalkRails.encode G S z.u z.v).b G raw.basis)
    (data : ∀ q ∈ wires EnterProof17.forward, post.basis (rs.getD q 0) = (shadowRow b 20 z G S).testBit q)
    (save : ∀ q ∉ wires P, post.basis q = pre.basis q)
    (history : ∀ r : Fin 20, raw.basis (net (windowNet20 j (IntegerPacket.ports (shape20 j) r).history)) = false) :
    let T := Shadow.reduced b 20 z
    onRails20 j 0 (SkywalkRails.encode G S T.u T.v) post.basis := by
  let T := Shadow.reduced b 20 z
  let Z := SkywalkRails.encode G S T.u T.v
  have values := EnterProof17.short_rails P place z G S small raw pre post cut input data save
  have move (qs : List Wire) :
      signedRegValue qs (mappedBasis20 j post.basis) = signedRegValue (qs.map (windowNet20 j)) post.basis := by
    simp only [signedRegValue, List.length_map, PortalValues.unroute]; rfl
  have gval := EnterProof17.actual_tags rs post.basis b 20 z G S data
  have sc := EnterProof17.output_values rs post.basis b 20 z G S place.portsCount data
  have clean := (regValue_zero _ _).mp sc.2.2
  have retain (q : Wire) (no : q ∉ wires P) (n0 : q ≠ n) (f0 : q ≠ f) (u0 : q ≠ u)
      (hi0 : q ∉ RailPair.sites hi) : post.basis q = raw.basis (net q) :=
    (save _ no).trans (cut.unchanged _ n0 f0 u0 hi0)
  refine ⟨(move _).trans (frame.a ▸ values.1), (move _).trans (frame.bSites ▸ values.2), ?_, ?_, ?_⟩
  · change post.basis (windowNet20 j (IntegerPacket.ports (shape20 j) 0).previous) = Z.g
    rw [frame.prev, gval.1]; cases G <;> rfl
  · apply (regValue_zero _ _).mpr
    intro q hq
    rcases frame.carry q hq with hs | ⟨no, qc, n0, f0, u0, hi0⟩
    · exact clean _ hs
    · exact (retain _ no n0 f0 u0 hi0).trans ((regValue_zero _ _).mp input.2.2.2.2.2 _ qc)
  · intro r _ lt
    have bound : r < 20 := lt
    let i : Fin 20 := ⟨r, bound⟩
    obtain ⟨no, mem⟩ := frame.ext i
    obtain ⟨nh, h0, h1, h2, hr⟩ := frame.hist i
    refine ⟨?_, (retain _ nh h0 h1 h2 hr).trans (history i)⟩
    rcases mem with mem | ⟨eqe, e0, e1, e2, eh⟩
    · obtain ⟨p, hp, eq⟩ := List.mem_map.mp mem
      exact (save _ no).trans (eq ▸ (cut.upper _ hp).1)
    · exact (retain _ no e0 e1 e2 eh).trans (by rw [eqe]; exact input.2.2.2.1)

theorem carryPorts_eq (j : Fin 10) : carryPorts j = List.range' 1556 (sbP20 (start20 j) + 21) := by
  have hj := j.isLt
  have hc : (IntegerPacket.ports (shape20 j) 0).carry = List.range' 1556 (sbP20 (start20 j) + 21) := rfl
  unfold carryPorts
  rw [hc]
  conv => rhs; rw [← List.map_id (List.range' 1556 _)]
  apply List.map_congr_left
  intro q hq
  rw [List.mem_range'_1] at hq
  simp only [windowNet20, OB5.sig, start20, sbP20, id, Wire] at hq ⊢
  split <;> omega

theorem rest_eq (j : Fin 10) : rest j = List.range' 1557 (sbP20 (start20 j) + 20) := by
  rw [rest, carryPorts_eq, List.drop_range']
  congr 1

theorem parts (j : Fin 10) : carryPorts j = ((ports j).drop 12) ++ rest j := by
  rw [rest_eq, carryPorts_eq]
  have e : sbP20 (start20 j) + 21 = 1 + (sbP20 (start20 j) + 20) := by omega
  rw [e, ← List.range'_append_1]
  rfl

private theorem frame_checks_all : ∀ j : Fin 10,
    (lay j).carry = List.range' 1556 (W.compactSkywalkTickPreWidth (start20 j) - 1) ∧
    sbP20 (start20 j) + 23 ≤ W.compactSkywalkTickPreWidth (start20 j) ∧
    (∀ q ∈ guarded j, q < 1557 ∨ h20 j + 1574 ≤ q) ∧
    (IntegerPacket.ports (shape20 j) 0).a.map (windowNet20 j) = lowA j ++ railA j ∧
    (IntegerPacket.ports (shape20 j) 0).b.map (windowNet20 j) = lowB j ++ railB j ∧
    windowNet20 j (IntegerPacket.ports (shape20 j) 0).previous = (ports j).getD 4 0 ∧
    (∀ r : Fin 20, let q := windowNet20 j (IntegerPacket.ports (shape20 j) r).ext
      q ∉ ports j ∧ (q ∈ (upperPairs j).map Prod.fst ∨
        (pull j q = (lay j).ext ∧ q ≠ flagN j ∧ q ≠ flagF j ∧ q ≠ flagU j ∧ q ∉ RailPair.sites (upperPairs j)))) := by
  decide +kernel

theorem clearCover (j : Fin 10) : ∀ q ∈ guarded j, q ∉ rest j := by
  intro q hq mem
  rw [rest_eq, List.mem_range'_1] at mem
  have := (frame_checks_all j).2.2.1 q hq
  simp only [h20, Wire] at *
  omega

theorem sourceCover (j : Fin 10) : ∀ q ∈ rest j, pull j q ∈ (lay j).carry := by
  intro q hq
  rw [rest_eq, List.mem_range'_1] at hq
  have w := (frame_checks_all j).2.1
  have hj := j.isLt
  rw [(frame_checks_all j).1, List.mem_range'_1]
  have fix : pull j q = q := by
    have hq' := hq
    simp only [pull, OB5.sig, start20, sbP20, Wire] at hq' ⊢
    split <;> omega
  rw [fix]
  simp only [Wire] at *
  omega

theorem histPort (j : Fin 10) (r : Fin 20) :
    let q := windowNet20 j (IntegerPacket.ports (shape20 j) r).history
    (q = start20 j + r.val + 1044 ∧ start20 j + r.val + 1044 < 1301) ∨
    (q = 2069 - start20 j - r.val ∧ 1301 ≤ start20 j + r.val + 1044) := by
  have hr := r.isLt
  have f := frame j
  simp only [windowNet20, OB5.sig, IntegerPacket.ports, shape20, Wire] at *
  split <;> omega

theorem frameHist (j : Fin 10) : ∀ r : Fin 20,
    let q := windowNet20 j (IntegerPacket.ports (shape20 j) r).history
    q ∉ ports j ∧ q ≠ flagN j ∧ q ≠ flagF j ∧ q ≠ flagU j ∧ q ∉ RailPair.sites (upperPairs j) := by
  intro r
  have f := frame j
  have hr := r.isLt
  have hp := histPort j r
  dsimp only at hp ⊢
  refine ⟨fun m => ?_, ?_, ?_, ?_, fun m => ?_⟩
  · have x := portsRegion j m; simp only [h20, Wire] at *; omega
  · simp only [flagN, h20, Wire] at *; omega
  · simp only [flagF, h20, Wire] at *; omega
  · simp only [flagU, h20, Wire] at *; omega
  · have x := upperSites j m; simp only [h20, Wire] at *; omega

theorem live (j : Fin 10) : FramePorts20 (placement j) j where
  a := (frame_checks_all j).2.2.2.1
  bSites := (frame_checks_all j).2.2.2.2.1
  prev := (frame_checks_all j).2.2.2.2.2.1
  carry := by
    intro q hq
    let v := windowNet20 j q
    have h : v ∈ carryPorts j := List.mem_map.mpr ⟨q, hq, rfl⟩
    rw [parts j, List.mem_append] at h
    rcases h with h | h
    · exact Or.inl h
    · have absent : v ∉ guarded j := fun inc => clearCover j v inc h
      simp only [guarded, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at absent
      exact Or.inr ⟨notWire j absent.1.1, sourceCover j _ h, absent.1.2.1, absent.1.2.2.1,
        absent.1.2.2.2, absent.2⟩
  ext := fun r => ⟨notWire j ((frame_checks_all j).2.2.2.2.2.2 r).1, ((frame_checks_all j).2.2.2.2.2.2 r).2⟩
  hist := fun r => let h := frameHist j r; ⟨notWire j h.1, h.2⟩

theorem ready_from_cut_at (j : Fin 10) (raw v : State) (z : SkywalkNat.State) (G S : Bool) (m : List Bool)
    (small : Shadow7.SmallIfFar (sbP20 (start20 j)) 20 z)
    (p : PackedCut (lowerPairs j) (upperPairs j) (gate j) (flagN j) (flagF j) (flagU j)
      (PortalValues.negative S z.u) (decide (Shadow.far (sbP20 (start20 j)) 20 z))
      (decide (Shadow.far (sbP20 (start20 j)) 20 z ∧ 2 ^ sbP20 (start20 j) ≤ z.u))
      (pullState (pull j) raw) v)
    (input : SkywalkIntegerInput (lay j) (SkywalkRails.encode G S z.u z.v).a
      (SkywalkRails.encode G S z.u z.v).b G raw.basis)
    (hist : ∀ r : Fin 20, raw.basis (pull j (windowNet20 j (IntegerPacket.ports (shape20 j) r).history)) = false) :
    let t := run (enterP20 j) m v
    let T := Shadow.reduced (sbP20 (start20 j)) 20 z
    t.phase = v.phase ∧ onRails20 j 0 (SkywalkRails.encode G S T.u T.v) t.basis := by
  obtain ⟨ph, body, outer⟩ := from_full j raw v z G S m small p input
  exact ⟨ph, complete20 (live j) z G S small raw v _ p input body outer hist⟩

def zeroSites20 (j : Fin 10) : List Wire :=
  let p := shape20 j
  let L := IntegerPacket.ports p 0
  (L.a ++ L.b ++ [L.previous] ++ L.carry ++
    ((List.range' 0 20).flatMap fun r => [(IntegerPacket.ports p r).ext, (IntegerPacket.ports p r).history]) ++
    [(IntegerPacket.ports p 0).a0, (IntegerPacket.ports p 0).history]).map (windowNet20 j)

theorem zero_congr20 (j : Fin 10) (s t : State) (agree : ∀ q ∈ zeroSites20 j, t.basis q = s.basis q)
    (z : SkywalkRails.State) (active : onRails20 j 0 z s.basis) :
    onRails20 j 0 z t.basis ∧
    cell (shape20 j) 0 (mappedBasis20 j t.basis) = cell (shape20 j) 0 (mappedBasis20 j s.basis) := by
  let p := shape20 j
  let L := IntegerPacket.ports p 0
  let S := mappedBasis20 j s.basis
  let T := mappedBasis20 j t.basis
  have locality (q : Wire)
      (mem : q ∈ L.a ++ L.b ++ [L.previous] ++ L.carry ++
        ((List.range' 0 20).flatMap fun r => [(IntegerPacket.ports p r).ext, (IntegerPacket.ports p r).history]) ++
        [(IntegerPacket.ports p 0).a0, (IntegerPacket.ports p 0).history]) :
      T q = S q := agree _ (List.mem_map.mpr ⟨q, mem, rfl⟩)
  have add (xs : List Wire) (incl : ∀ q ∈ xs, T q = S q) : signedRegValue xs T = signedRegValue xs S := by
    unfold signedRegValue; rw [regValue_congr _ _ _ incl]
  obtain ⟨a, b, prev, carry, free⟩ := active
  refine ⟨⟨(add _ (fun q h => locality _ (by simp [L, p, h]))).trans a,
    (add _ (fun q h => locality _ (by simp [L, p, h]))).trans b,
    (locality _ (by simp [L, p])).trans prev,
    (regValue_congr _ _ _ (fun q h => locality _ (by simp [L, p, h]))).trans carry, ?_⟩, ?_⟩
  · intro r hr last
    have inRange : r ∈ List.range' 0 20 := by rw [List.mem_range'_1]; exact ⟨hr, last⟩
    obtain ⟨e, h⟩ := free r hr last
    exact ⟨(locality _ (by simp only [List.mem_append]; left; right; apply List.mem_flatMap.mpr; exact ⟨r, inRange, by simp [p]⟩)).trans e,
      (locality _ (by simp only [List.mem_append]; left; right; apply List.mem_flatMap.mpr; exact ⟨r, inRange, by simp [p]⟩)).trans h⟩
  · exact Prod.ext (locality _ (by simp [L, p])) (locality _ (by simp [L, p]))

theorem avoid_enter (j : Fin 10) : ∀ q ∈ pending j, q ∉ wires (enterP20 j) := by
  have f := frame j
  intro q hq
  apply notWire j
  intro hp
  have r := portsRegion j hp
  simp only [pending, List.mem_cons, List.not_mem_nil, or_false] at hq
  simp only [Wire] at *
  omega

private theorem zeroBand_all : ∀ j : Fin 10,
    (zeroSites20 j).all (fun q => decide (q < h20 j + 1580 ∨ h20 j + 1583 ≤ q)) = true := by
  decide +kernel

theorem avoid_live (j : Fin 10) : ∀ q ∈ pending j, q ∉ zeroSites20 j := by
  intro q hq hz
  have b := of_decide_eq_true (List.all_eq_true.mp (zeroBand_all j) q hz)
  simp only [pending, List.mem_cons, List.not_mem_nil, or_false] at hq
  simp only [Wire] at *
  omega

theorem ready_pending_at (j : Fin 10) (raw pre : State) (z : SkywalkNat.State) (G S : Bool) (m : List Bool)
    (small : Shadow7.SmallIfFar (sbP20 (start20 j)) 20 z)
    (cut : PackedCut (lowerPairs j) (upperPairs j) (gate j) (flagN j) (flagF j) (flagU j)
      (PortalValues.negative S z.u) (decide (Shadow.far (sbP20 (start20 j)) 20 z))
      (decide (Shadow.far (sbP20 (start20 j)) 20 z ∧ 2 ^ sbP20 (start20 j) ≤ z.u))
      (pullState (pull j) raw) (eraseSites (pending j) pre))
    (input : SkywalkIntegerInput (lay j) (SkywalkRails.encode G S z.u z.v).a
      (SkywalkRails.encode G S z.u z.v).b G raw.basis)
    (hist : ∀ r : Fin 20, raw.basis (pull j (windowNet20 j (IntegerPacket.ports (shape20 j) r).history)) = false) :
    let t := run (enterP20 j) m pre
    let T := Shadow.reduced (sbP20 (start20 j)) 20 z
    t.phase = pre.phase ∧ onRails20 j 0 (SkywalkRails.encode G S T.u T.v) t.basis ∧
      ∀ q ∈ pending j, t.basis q = pre.basis q := by
  have eq := erase_run (pending j) (enterP20 j) (avoid_enter j) m pre
  have real := ready_from_cut_at j raw (eraseSites (pending j) pre) z G S m small cut input hist
  rw [eq] at real
  refine ⟨real.1, (zero_congr20 j _ _ ?_ _ real.2).1,
    fun q mem => run_preserves_outside _ m pre _ (avoid_enter j _ mem)⟩
  intro q used
  have absent : q ∉ pending j := fun h => avoid_live j _ h used
  simp [eraseSites, absent]

private theorem high_all : ∀ j : Fin 10,
    ((upperTail j).map Prod.fst).map (pull j) = (lay j).a.drop (sbP20 (start20 j) + 23) ∧
    ((upperTail j).map Prod.snd).map (pull j) = (lay j).b.drop (sbP20 (start20 j) + 23) ∧
    sbP20 (start20 j) + 23 ≤ (lay j).a.length ∧
    sbP20 (start20 j) + 23 ≤ (lay j).b.length := by
  decide +kernel

theorem tail_sub (j : Fin 10) : ∀ p ∈ upperTail j, p ∈ upperPairs j := by
  intro p hp
  unfold upperTail at hp; unfold upperPairs
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  rw [List.mem_range] at hi
  refine List.mem_map.mpr ⟨i + 1, List.mem_range.mpr (by omega), ?_⟩
  exact congrArg₂ Prod.mk (by (try simp only [Wire] at *); omega) (by (try simp only [Wire] at *); omega)

theorem savedLive (j : Fin 10) : ∀ q ∈ (upperTail j).map Prod.snd, q ∉ ports j := by
  have f := frame j
  intro q hq hp
  simp only [upperTail, List.map_map, List.mem_map, List.mem_range, Function.comp] at hq
  obtain ⟨i, hi, rfl⟩ := hq
  have r := portsRegion j hp
  simp only [Wire] at *
  omega

attribute [local irreducible] run in
theorem high_from_cut (j : Fin 10) (raw cut : State) (z : SkywalkNat.State) (G S : Bool) (m : List Bool)
    (small : Shadow7.SmallIfFar (sbP20 (start20 j)) 20 z)
    (packed : PackedCut (lowerPairs j) (upperPairs j) (gate j) (flagN j) (flagF j) (flagU j)
      (PortalValues.negative S z.u) (decide (Shadow.far (sbP20 (start20 j)) 20 z))
      (decide (Shadow.far (sbP20 (start20 j)) 20 z ∧ 2 ^ sbP20 (start20 j) ≤ z.u))
      (pullState (pull j) raw) cut)
    (input : SkywalkIntegerInput (lay j) (SkywalkRails.encode G S z.u z.v).a
      (SkywalkRails.encode G S z.u z.v).b G raw.basis) :
    regValue (saved j) (run (enterP20 j) m cut).basis =
      if Shadow.far (sbP20 (start20 j)) 20 z then Shadow.high (sbP20 (start20 j)) 20 z else 0 := by
  have high := EnterProof17.stored_sub (upperTail j) (tail_sub j) (sbP20 (start20 j) + 23)
    raw cut z G S packed input (layout j).g0
    (high_all j).1 (high_all j).2.1 (high_all j).2.2.1 (high_all j).2.2.2
  obtain ⟨_, bits, outer⟩ := from_full j raw cut z G S m small packed input
  have bulk := regValue_congr ((upperTail j).map Prod.snd) (run (enterP20 j) m cut).basis cut.basis
    (fun q hit => outer q (notWire j (savedLive j q hit)))
  apply EnterProof17.assemble (sbP20 (start20 j)) 20 z G S _ (h20 j + 1574) (h20 j + 1575) (h20 j + 1576) _
  · exact bits 9 (by rw [EnterProof17.forward_all]; decide)
  · exact bits 10 (by rw [EnterProof17.forward_all]; decide)
  · exact bits 11 (by rw [EnterProof17.forward_all]; decide)
  · exact bulk.trans high

attribute [local irreducible] run in
theorem return_packed (j : Fin 10) (raw cut : State) (z : SkywalkNat.State) (G S : Bool)
    (small : Shadow7.SmallIfFar (sbP20 (start20 j)) 20 z)
    (packed : PackedCut (lowerPairs j) (upperPairs j) (gate j) (flagN j) (flagF j) (flagU j)
      (PortalValues.negative S z.u) (decide (Shadow.far (sbP20 (start20 j)) 20 z))
      (decide (Shadow.far (sbP20 (start20 j)) 20 z ∧ 2 ^ sbP20 (start20 j) ≤ z.u))
      (pullState (pull j) raw) cut)
    (input : SkywalkIntegerInput (lay j) (SkywalkRails.encode G S z.u z.v).a
      (SkywalkRails.encode G S z.u z.v).b G raw.basis)
    (m t : List Bool) :
    run (enterInvP20 j) t (run (enterP20 j) m cut) = cut :=
  EnterProof17.return_packed (layout j) (map j) (enterP20 j) (enterInvP20 j)
    (inc j) (fun _ => rfl) (ports_length j) (emitted j) (emittedInv j)
    raw cut z G S small packed input m t

theorem avoid_enterInv (j : Fin 10) : ∀ q ∈ pending j, q ∉ wires (enterInvP20 j) := by
  have sup : wires EnterProof17.forward = wires EnterProof17.backward := by decide +kernel
  have wsame : wires (enterInvP20 j) = wires (enterP20 j) := by
    rw [emittedInv j, emitted j, renameProgram_support, renameProgram_support, sup]
  rw [wsame]
  exact avoid_enter j

attribute [local irreducible] run in
theorem return_pending (j : Fin 10) (raw pre : State) (z : SkywalkNat.State) (G S : Bool)
    (small : Shadow7.SmallIfFar (sbP20 (start20 j)) 20 z)
    (packed : PackedCut (lowerPairs j) (upperPairs j) (gate j) (flagN j) (flagF j) (flagU j)
      (PortalValues.negative S z.u) (decide (Shadow.far (sbP20 (start20 j)) 20 z))
      (decide (Shadow.far (sbP20 (start20 j)) 20 z ∧ 2 ^ sbP20 (start20 j) ≤ z.u))
      (pullState (pull j) raw) (eraseSites (pending j) pre))
    (input : SkywalkIntegerInput (lay j) (SkywalkRails.encode G S z.u z.v).a
      (SkywalkRails.encode G S z.u z.v).b G raw.basis)
    (m t : List Bool) :
    run (enterInvP20 j) t (run (enterP20 j) m pre) = pre := by
  have hret := return_packed j raw (eraseSites (pending j) pre) z G S small packed input m t
  rw [erase_run (pending j) (enterP20 j) (avoid_enter j) m pre,
    erase_run (pending j) (enterInvP20 j) (avoid_enterInv j) t _] at hret
  apply State.extensionality _ _ (by simpa [eraseSites] using congrArg State.phase hret)
  funext q
  by_cases hp : q ∈ pending j
  · rw [run_preserves_outside _ t _ q (avoid_enterInv j q hp),
      run_preserves_outside _ m _ q (avoid_enter j q hp)]
  · have hq := congrArg (fun st : State => st.basis q) hret
    simpa only [eraseSites, if_neg hp] using hq

end EnterJ20

/-! ### Section 2: 20-Tick Archive Codec (`ArchiveJ20`) -/

namespace ArchiveJ20

open ECDSAAdd.Entrant.StairArchiveIntegerHook
open ECDSAAdd.Entrant.CodecBitSliceVerify
open ECDSAAdd.Entrant.StairPacket.ArchiveJ

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

def endTick (j : Fin 10) : Nat := start20 j + 20
def flagBase (j : Fin 10) : Nat := nextE0_20 (start20 j) + 6

def rawHead (j : Fin 10) : List Wire :=
  cellsLoadP (endTick j) ++ [flagBase j, flagBase j + 1, flagBase j + 2]

def scratch (j : Fin 10) : List Wire :=
  (List.range 134).map (archScratch20 (start20 j))

def rawPortsList (j : Fin 10) : List Wire :=
  loadPorts20 (start20 j) ++ [archScratch20 (start20 j) 132, archScratch20 (start20 j) 133]

def rawPorts (j : Fin 10) (q : Fin 157) : Wire := (rawPortsList j).getD q 0

def codeTail (j : Fin 10) : List Wire :=
  [OB5.sig (endTick j) (endTick j + 1036), OB5.sig (endTick j) (endTick j + 1038),
   OB5.sig (endTick j) (endTick j + 1041), OB5.sig (endTick j) (endTick j + 1043),
   flagBase j, flagBase j + 1, flagBase j + 2]

def codePortsList (j : Fin 10) : List Wire :=
  restorePorts20 (start20 j) ++ codeTail j

def codePorts (j : Fin 10) (q : Fin 157) : Wire := (codePortsList j).getD q 0

def loadMap (j : Fin 10) (q : Wire) : Wire := (loadPorts20 (start20 j)).getD q 0
def restoreMap (j : Fin 10) (q : Wire) : Wire := (restorePorts20 (start20 j)).getD q 0

def loadMoves (j : Fin 10) : List (Wire × Wire) := (moveLoadPairs (endTick j)).map Prod.swap
def restoreMoves (j : Fin 10) : List (Wire × Wire) := (moveRestorePairs (endTick j) (flagBase j)).map Prod.swap

def Band (j : Fin 10) (q : Nat) : Prop :=
  q < 1556 ∨ 1700 ≤ q ∨ (nextE0_20 (start20 j) ≤ q ∧ q < nextE0_20 (start20 j) + 10)

instance (j : Fin 10) (q : Nat) : Decidable (Band j q) := by unfold Band; infer_instance

private theorem scratch_inj (j : Fin 10) {a b : Nat}
    (e : archScratch20 (start20 j) a = archScratch20 (start20 j) b) : a = b := by
  unfold archScratch20 at e; dsimp only at e; split_ifs at e <;> (unfold Wire at *; omega)

theorem band_off (j : Fin 10) {q k : Nat} (hk : k < 134) (h : Band j q) :
    archScratch20 (start20 j) k ≠ q := by
  unfold archScratch20; dsimp only
  rcases h with h | h | ⟨h1, h2⟩ <;> split_ifs <;> (unfold Wire at *; omega)

theorem rawLength (j : Fin 10) : (rawPortsList j).length = 157 := by
  simp [rawPortsList, loadPorts20, cellsLoadP]

theorem codeLength (j : Fin 10) : (codePortsList j).length = 157 := by
  simp [codePortsList, restorePorts20, cellsRestoreP, codeTail]

theorem raw_split (j : Fin 10) : rawPortsList j = rawHead j ++ scratch j := by
  simp only [rawPortsList, rawHead, scratch, loadPorts20, endTick, flagBase, List.append_assoc]
  rw [range_two]

theorem code_split (j : Fin 10) : codePortsList j = cellsRestoreP (endTick j) ++ scratch j ++ codeTail j := by
  simp only [codePortsList, restorePorts20, scratch, endTick]

theorem raw_scratch (j : Fin 10) {k : Nat} (hk : k < 134) :
    (rawPortsList j).getD (23 + k) 0 = archScratch20 (start20 j) k := by
  rw [raw_split, List.getD_append_right _ _ _ _ (by simp [rawHead, cellsLoadP]), scratch]
  have e : 23 + k - (rawHead j).length = k := by simp [rawHead, cellsLoadP]
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl

theorem code_scratch (j : Fin 10) {k : Nat} (hk : k < 134) :
    (codePortsList j).getD (16 + k) 0 = archScratch20 (start20 j) k := by
  rw [code_split, List.append_assoc, List.getD_append_right _ _ _ _ (by simp [cellsRestoreP])]
  have e : 16 + k - (cellsRestoreP (endTick j)).length = k := by simp [cellsRestoreP]
  rw [e, List.getD_append _ _ _ _ (by simp [scratch]; exact hk), scratch,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl

theorem rawIndex (j : Fin 10) {q : Wire} (h : q ∈ rawPortsList j) : ∃ k : Fin 157, rawPorts j k = q := by
  obtain ⟨n, hn, eq⟩ := List.getElem_of_mem h
  refine ⟨⟨n, (rawLength j) ▸ hn⟩, ?_⟩
  rw [rawPorts, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]; exact eq

theorem codeIndex (j : Fin 10) {q : Wire} (h : q ∈ codePortsList j) : ∃ k : Fin 157, codePorts j k = q := by
  obtain ⟨n, hn, eq⟩ := List.getElem_of_mem h
  refine ⟨⟨n, (codeLength j) ▸ hn⟩, ?_⟩
  rw [codePorts, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]; exact eq

theorem scratch_nodup (j : Fin 10) : (scratch j).Nodup :=
  List.Nodup.map_on (fun _ _ _ _ h => scratch_inj j h) List.nodup_range

private theorem heads_all : ∀ j : Fin 10,
    (rawHead j).Nodup ∧ (∀ q ∈ rawHead j, Band j q) ∧
    (cellsRestoreP (endTick j) ++ codeTail j).Nodup ∧
    (∀ q ∈ cellsRestoreP (endTick j) ++ codeTail j, Band j q) ∧
    (∀ q ∈ cellsRestoreP (endTick j) ++ codeTail j, q ∈ rawHead j) ∧
    (∀ p ∈ loadMoves j, p.1 ∈ rawHead j ∧ p.2 ∈ rawHead j ∧ p.1 ≠ p.2) ∧
    (∀ p ∈ restoreMoves j, p.1 ≠ p.2 ∧
      (p.1 ∈ cellsRestoreP (endTick j) ++ codeTail j ∨ ∃ c < 7, p.1 = archScratch20 (start20 j) c) ∧
      (p.2 ∈ cellsRestoreP (endTick j) ++ codeTail j ∨ ∃ c < 7, p.2 = archScratch20 (start20 j) c)) := by
  decide +kernel

private theorem routes_head_all : ∀ j : Fin 10, ∀ k : Fin 157,
    ((k.val < 16 ∨ 150 ≤ k.val) → backMap (loadMoves j) (codePorts j k) = rawPorts j (loadRoute k)) ∧
    (k.val < 30 → backMap (restoreMoves j) (rawPorts j k) = codePorts j (restoreRoute k)) := by
  decide +kernel

theorem rawNodup (j : Fin 10) : (rawPortsList j).Nodup := by
  obtain ⟨hn, hb, -⟩ := heads_all j
  rw [raw_split, List.nodup_append]
  refine ⟨hn, scratch_nodup j, fun a ha b hb' eq => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb'
  exact band_off j (List.mem_range.mp hk) (hb a ha) eq.symm

theorem codeNodup (j : Fin 10) : (codePortsList j).Nodup := by
  obtain ⟨-, -, hn, hb, -⟩ := heads_all j
  rw [code_split, List.nodup_append, List.nodup_append]
  rw [List.nodup_append] at hn
  refine ⟨⟨hn.1, scratch_nodup j, fun a ha b hb' eq => ?_⟩, hn.2.1, fun a ha b hb' eq => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb'
    exact band_off j (List.mem_range.mp hk) (hb a (List.mem_append_left _ ha)) eq.symm
  · rcases List.mem_append.mp ha with ha | ha
    · exact hn.2.2 a ha b hb' eq
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
      exact band_off j (List.mem_range.mp hk) (hb b (List.mem_append_right _ hb')) eq

theorem load_unique (j : Fin 10) : Function.Injective (rawPorts j) :=
  injective_list (rawPortsList j) (rawLength j) (rawNodup j)

theorem restore_unique (j : Fin 10) : Function.Injective (codePorts j) :=
  injective_list (codePortsList j) (codeLength j) (codeNodup j)

theorem load_map (j : Fin 10) : ∀ q : Fin 155, loadMap j q = rawPorts j ⟨q, by omega⟩ := by
  intro q; simp only [loadMap, rawPorts, rawPortsList]
  rw [List.getD_append _ _ _ _ (by simp [loadPorts20, cellsLoadP])]

theorem restore_map (j : Fin 10) : ∀ q : Fin 150, restoreMap j q = codePorts j ⟨q, by omega⟩ := by
  intro q; simp only [restoreMap, codePorts, codePortsList]
  rw [List.getD_append _ _ _ _ (by simp [restorePorts20, cellsRestoreP])]

theorem load_route (j : Fin 10) : ∀ k, backMap (loadMoves j) (codePorts j k) = rawPorts j (loadRoute k) := by
  intro k
  by_cases h : k.val < 16 ∨ 150 ≤ k.val
  · exact (routes_head_all j k).1 h
  · have m := (routes_mid k).1 (by omega) (by omega)
    have hc : codePorts j k = archScratch20 (start20 j) (k.val - 16) := by
      have e := code_scratch j (k := k.val - 16) (by omega); rw [show 16 + (k.val - 16) = k.val by omega] at e; exact e
    have hr : rawPorts j (loadRoute k) = archScratch20 (start20 j) (k.val - 16) := by
      have e := raw_scratch j (k := k.val - 16) (by omega); rw [show 23 + (k.val - 16) = k.val + 7 by omega, ← m] at e; exact e
    rw [hc, hr]
    apply backMap_outside
    intro p hp
    obtain ⟨h1, h2, -⟩ := (heads_all j).2.2.2.2.2.1 p hp
    have b := (heads_all j).2.1
    exact ⟨band_off j (by omega) (b _ h1), band_off j (by omega) (b _ h2)⟩

theorem restore_route (j : Fin 10) : ∀ k, backMap (restoreMoves j) (rawPorts j k) = codePorts j (restoreRoute k) := by
  intro k
  by_cases h : k.val < 30
  · exact (routes_head_all j k).2 h
  · have m := (routes_mid k).2 (by omega)
    have hr : rawPorts j k = archScratch20 (start20 j) (k.val - 23) := by
      have e := raw_scratch j (k := k.val - 23) (by omega); rw [show 23 + (k.val - 23) = k.val by omega] at e; exact e
    have hc : codePorts j (restoreRoute k) = archScratch20 (start20 j) (k.val - 23) := by
      have e := code_scratch j (k := k.val - 23) (by omega); rw [show 16 + (k.val - 23) = (restoreRoute k).val by omega] at e; exact e
    rw [hr, hc]
    apply backMap_outside
    intro p hp
    obtain ⟨-, h1, h2⟩ := (heads_all j).2.2.2.2.2.2 p hp
    have b := (heads_all j).2.2.2.1
    have off (q : Wire) (hq : q ∈ cellsRestoreP (endTick j) ++ codeTail j ∨ ∃ c < 7, q = archScratch20 (start20 j) c) :
        archScratch20 (start20 j) (k.val - 23) ≠ q := by
      rcases hq with hq | ⟨c, hc, rfl⟩
      · exact band_off j (by omega) (b _ hq)
      · intro eq; have := scratch_inj j eq; omega
    exact ⟨off _ h1, off _ h2⟩

theorem load_scope (j : Fin 10) : ∀ p ∈ loadMoves j, (∃ k, rawPorts j k = p.1) ∧ (∃ k, rawPorts j k = p.2) := by
  intro p hp
  obtain ⟨h1, h2, -⟩ := (heads_all j).2.2.2.2.2.1 p hp
  exact ⟨rawIndex j (raw_split j ▸ List.mem_append_left _ h1), rawIndex j (raw_split j ▸ List.mem_append_left _ h2)⟩

theorem restore_scope (j : Fin 10) : ∀ p ∈ restoreMoves j, (∃ k, codePorts j k = p.1) ∧ (∃ k, codePorts j k = p.2) := by
  intro p hp
  obtain ⟨-, h1, h2⟩ := (heads_all j).2.2.2.2.2.2 p hp
  have mem (q : Wire) (hq : q ∈ cellsRestoreP (endTick j) ++ codeTail j ∨ ∃ c < 7, q = archScratch20 (start20 j) c) :
      q ∈ codePortsList j := by
    rw [code_split]
    rcases hq with hq | ⟨c, hc, rfl⟩
    · rcases List.mem_append.mp hq with hq | hq
      · exact List.mem_append_left _ (List.mem_append_left _ hq)
      · exact List.mem_append_right _ hq
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr (by omega), rfl⟩))
  exact ⟨codeIndex j (mem _ h1), codeIndex j (mem _ h2)⟩

theorem load_program (j : Fin 10) (d : Bool) :
    archiveLoadP20 j d = placed (loadMap j) (op true d) ++ moves (loadMoves j) := by
  cases d <;> rfl

theorem restore_program (j : Fin 10) (d : Bool) :
    archiveRestoreP20 j d = placed (restoreMap j) (op false d) ++ moves (restoreMoves j) := by
  cases d <;> rfl

theorem load_run (j : Fin 10) (d : Bool) (row : Nat) (hr : row < 63145) (s : State) (m : List Bool)
    (ready : Frame (rawPorts j) (startCols true d) row s) :
    let t := run (archiveLoadP20 j d) m s
    t.phase = s.phase ∧ Frame (codePorts j) (endCols true d) row t ∧
      ∀ q, (∀ k, rawPorts j k ≠ q) → t.basis q = s.basis q := by
  rw [load_program]
  apply packet true d (rawPorts j) (codePorts j) (loadMap j) (loadMoves j) loadRoute
    (load_unique j) _ (fun p hp => ((heads_all j).2.2.2.2.2.1 p hp).2.2)
    (load_route j) load_sort (load_scope j) row hr s m ready
  intro q h
  have lim : q < 155 := by cases d <;> exact h
  exact ⟨⟨q, by omega⟩, rfl, load_map j ⟨q, lim⟩⟩

theorem restore_run (j : Fin 10) (d : Bool) (row : Nat) (hr : row < 63145) (s : State) (m : List Bool)
    (ready : Frame (codePorts j) (startCols false d) row s) :
    let t := run (archiveRestoreP20 j d) m s
    t.phase = s.phase ∧ Frame (rawPorts j) (endCols false d) row t ∧
      ∀ q, (∀ k, codePorts j k ≠ q) → t.basis q = s.basis q := by
  rw [restore_program]
  apply packet false d (codePorts j) (rawPorts j) (restoreMap j) (restoreMoves j) restoreRoute
    (restore_unique j) _ (fun p hp => ((heads_all j).2.2.2.2.2.2 p hp).1)
    (restore_route j) restore_sort (restore_scope j) row hr s m ready
  intro q h
  have lim : q < 150 := by cases d <;> exact h
  exact ⟨⟨q, by omega⟩, rfl, restore_map j ⟨q, lim⟩⟩

theorem code_from_raw (j : Fin 10) : ∀ k, ∃ m, rawPorts j m = codePorts j k := by
  intro k
  have sub := (heads_all j).2.2.2.2.1
  have mem : codePorts j k ∈ codePortsList j := by
    rw [codePorts, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem ((codeLength j).symm ▸ k.isLt), Option.getD_some]
    exact List.getElem_mem _
  apply rawIndex j; rw [raw_split]; rw [code_split] at mem
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · exact List.mem_append_left _ (sub _ (List.mem_append_left _ mem))
    · exact List.mem_append_right _ mem
  · exact List.mem_append_left _ (sub _ (List.mem_append_right _ mem))

theorem roundtrip (j : Fin 10) (d : Bool) (row : Nat) (hr : row < 63145) (s : State) (m n : List Bool)
    (ready : Frame (rawPorts j) raw row s) :
    run (archiveRestoreP20 j d) n (run (archiveLoadP20 j d) m s) = s := by
  have f := load_run j d row hr s m ready
  have b := restore_run j d row hr _ n f.2.1
  apply state_eq
  · exact b.1.trans f.1
  · intro q
    by_cases h : ∃ k, rawPorts j k = q
    · obtain ⟨k, rfl⟩ := h
      exact (b.2.1 k).trans (ready k).symm
    · have no : ∀ k, rawPorts j k ≠ q := fun k eq => h ⟨k, eq⟩
      have noc : ∀ k, codePorts j k ≠ q := fun k => by obtain ⟨m, eq⟩ := code_from_raw j k; exact eq ▸ no m
      exact (b.2.2 q noc).trans (f.2.2 q no)

theorem head_port_eq (j : Fin 10) (i : Fin 16) :
    codePorts j ⟨i.val, by omega⟩ = (cellsRestoreP (endTick j)).getD i.val 0 := by
  rw [codePorts, code_split, List.append_assoc,
    List.getD_append _ _ _ _ (by simp [cellsRestoreP])]

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.ArchiveJ20.kept_of_frame
end ArchiveJ20

/-! ### Section 3: Transition Archive `s = 150 -> 165` (`Archive150`) -/

namespace Archive150

open ECDSAAdd.Entrant.StairArchiveIntegerHook
open ECDSAAdd.Entrant.CodecBitSliceVerify
open ECDSAAdd.Entrant.StairPacket.ArchiveJ

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

def flagBase : Nat := e0P20 165 + 6

def rawHead : List Wire := cellsLoadP 165 ++ [flagBase, flagBase + 1, flagBase + 2]
def scratch : List Wire := (List.range 134).map archScratch150
def rawPortsList : List Wire := loadPorts150 ++ [archScratch150 132, archScratch150 133]
def rawPorts (q : Fin 157) : Wire := rawPortsList.getD q 0

def codeTail : List Wire :=
  [OB5.sig 165 (165 + 1036), OB5.sig 165 (165 + 1038),
   OB5.sig 165 (165 + 1041), OB5.sig 165 (165 + 1043),
   flagBase, flagBase + 1, flagBase + 2]

def codePortsList : List Wire := restorePorts150 ++ codeTail
def codePorts (q : Fin 157) : Wire := codePortsList.getD q 0

def loadMap (q : Wire) : Wire := loadPorts150.getD q 0
def restoreMap (q : Wire) : Wire := restorePorts150.getD q 0
def loadMoves : List (Wire × Wire) := (moveLoadPairs 165).map Prod.swap
def restoreMoves : List (Wire × Wire) := (moveRestorePairs 165 flagBase).map Prod.swap

private theorem arch150_band (k : Nat) (hk : k < 134) : archScratch150 k = 1556 + k := by
  unfold archScratch150 e0P20 sbP20; rw [if_pos (by omega)]

theorem rawLength : rawPortsList.length = 157 := by simp [rawPortsList, loadPorts150, cellsLoadP]
theorem codeLength : codePortsList.length = 157 := by simp [codePortsList, restorePorts150, cellsRestoreP, codeTail]

theorem raw_split : rawPortsList = rawHead ++ scratch := by
  simp only [rawPortsList, rawHead, scratch, loadPorts150, flagBase, List.append_assoc]; rw [range_two]

theorem code_split : codePortsList = cellsRestoreP 165 ++ scratch ++ codeTail := by
  simp only [codePortsList, restorePorts150, scratch]

theorem raw_scratch {k : Nat} (hk : k < 134) : rawPortsList.getD (23 + k) 0 = archScratch150 k := by
  rw [raw_split, List.getD_append_right _ _ _ _ (by simp [rawHead, cellsLoadP]), scratch]
  have e : 23 + k - rawHead.length = k := by simp [rawHead, cellsLoadP]
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl

theorem code_scratch {k : Nat} (hk : k < 134) : codePortsList.getD (16 + k) 0 = archScratch150 k := by
  rw [code_split, List.append_assoc, List.getD_append_right _ _ _ _ (by simp [cellsRestoreP])]
  have e : 16 + k - (cellsRestoreP 165).length = k := by simp [cellsRestoreP]
  rw [e, List.getD_append _ _ _ _ (by simp [scratch]; exact hk), scratch,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]; rfl

private theorem heads_ok :
    rawHead.Nodup ∧ (∀ q ∈ rawHead, q < 1556 ∨ 1700 ≤ q) ∧
    (cellsRestoreP 165 ++ codeTail).Nodup ∧
    (∀ q ∈ cellsRestoreP 165 ++ codeTail, q < 1556 ∨ 1700 ≤ q) ∧
    (∀ q ∈ cellsRestoreP 165 ++ codeTail, q ∈ rawHead) ∧
    (∀ p ∈ loadMoves, p.1 ∈ rawHead ∧ p.2 ∈ rawHead ∧ p.1 ≠ p.2) ∧
    (∀ p ∈ restoreMoves, p.1 ≠ p.2 ∧
      (p.1 ∈ cellsRestoreP 165 ++ codeTail ∨ ∃ c < 7, p.1 = archScratch150 c) ∧
      (p.2 ∈ cellsRestoreP 165 ++ codeTail ∨ ∃ c < 7, p.2 = archScratch150 c)) := by
  decide +kernel

private theorem routes_head_ok : ∀ k : Fin 157,
    ((k.val < 16 ∨ 150 ≤ k.val) → backMap loadMoves (codePorts k) = rawPorts (loadRoute k)) ∧
    (k.val < 30 → backMap restoreMoves (rawPorts k) = codePorts (restoreRoute k)) := by
  decide +kernel

theorem rawNodup : rawPortsList.Nodup := by
  obtain ⟨hn, hb, -⟩ := heads_ok
  rw [raw_split, List.nodup_append]
  refine ⟨hn, List.Nodup.map_on (fun a ha b hb' e => by
      rw [arch150_band a (List.mem_range.mp ha), arch150_band b (List.mem_range.mp hb')] at e
      unfold Wire at *; omega) List.nodup_range,
    fun a ha b hb' eq => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb'
  have hlt := List.mem_range.mp hk
  have eb := arch150_band k hlt
  have ha' := hb a ha
  rw [eb] at eq; unfold Wire at *; omega

theorem codeNodup : codePortsList.Nodup := by
  obtain ⟨-, -, hn, hb, -⟩ := heads_ok
  rw [code_split, List.nodup_append, List.nodup_append]
  rw [List.nodup_append] at hn
  have snd : scratch.Nodup := List.Nodup.map_on (fun a ha b hb' e => by
      rw [arch150_band a (List.mem_range.mp ha), arch150_band b (List.mem_range.mp hb')] at e
      unfold Wire at *; omega) List.nodup_range
  refine ⟨⟨hn.1, snd, fun a ha b hb' eq => ?_⟩, hn.2.1, fun a ha b hb' eq => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb'
    have hlt := List.mem_range.mp hk
    have eb := arch150_band k hlt
    have ha' := hb a (List.mem_append_left _ ha)
    rw [eb] at eq; unfold Wire at *; omega
  · rcases List.mem_append.mp ha with ha | ha
    · exact hn.2.2 a ha b hb' eq
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
      have hlt := List.mem_range.mp hk
      have eb := arch150_band k hlt
      have hb' := hb b (List.mem_append_right _ hb')
      rw [eb] at eq; unfold Wire at *; omega

theorem load_unique : Function.Injective rawPorts := injective_list rawPortsList rawLength rawNodup
theorem restore_unique : Function.Injective codePorts := injective_list codePortsList codeLength codeNodup

theorem rawIndex {q : Wire} (h : q ∈ rawPortsList) : ∃ k : Fin 157, rawPorts k = q := by
  obtain ⟨n, hn, eq⟩ := List.getElem_of_mem h
  refine ⟨⟨n, rawLength ▸ hn⟩, ?_⟩
  rw [rawPorts, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]; exact eq

theorem codeIndex {q : Wire} (h : q ∈ codePortsList) : ∃ k : Fin 157, codePorts k = q := by
  obtain ⟨n, hn, eq⟩ := List.getElem_of_mem h
  refine ⟨⟨n, codeLength ▸ hn⟩, ?_⟩
  rw [codePorts, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]; exact eq

theorem load_route : ∀ k, backMap loadMoves (codePorts k) = rawPorts (loadRoute k) := by
  intro k
  by_cases h : k.val < 16 ∨ 150 ≤ k.val
  · exact (routes_head_ok k).1 h
  · have m := (routes_mid k).1 (by omega) (by omega)
    have hc : codePorts k = archScratch150 (k.val - 16) := by
      have e := code_scratch (k := k.val - 16) (by omega); rw [show 16 + (k.val - 16) = k.val by omega] at e; exact e
    have hr : rawPorts (loadRoute k) = archScratch150 (k.val - 16) := by
      have e := raw_scratch (k := k.val - 16) (by omega); rw [show 23 + (k.val - 16) = k.val + 7 by omega, ← m] at e; exact e
    rw [hc, hr, arch150_band _ (by omega)]
    apply backMap_outside
    intro p hp
    obtain ⟨h1, h2, -⟩ := heads_ok.2.2.2.2.2.1 p hp
    have b1 := heads_ok.2.1 _ h1; have b2 := heads_ok.2.1 _ h2
    exact ⟨by unfold Wire at *; omega, by unfold Wire at *; omega⟩

theorem restore_route : ∀ k, backMap restoreMoves (rawPorts k) = codePorts (restoreRoute k) := by
  intro k
  by_cases h : k.val < 30
  · exact (routes_head_ok k).2 h
  · have m := (routes_mid k).2 (by omega)
    have hr : rawPorts k = archScratch150 (k.val - 23) := by
      have e := raw_scratch (k := k.val - 23) (by omega); rw [show 23 + (k.val - 23) = k.val by omega] at e; exact e
    have hc : codePorts (restoreRoute k) = archScratch150 (k.val - 23) := by
      have e := code_scratch (k := k.val - 23) (by omega); rw [show 16 + (k.val - 23) = (restoreRoute k).val by omega] at e; exact e
    rw [hr, hc, arch150_band _ (by omega)]
    apply backMap_outside
    intro p hp
    obtain ⟨-, h1, h2⟩ := heads_ok.2.2.2.2.2.2 p hp
    have off (q : Wire) (hq : q ∈ cellsRestoreP 165 ++ codeTail ∨ ∃ c < 7, q = archScratch150 c) :
        (1556 + (k.val - 23) : Wire) ≠ q := by
      rcases hq with hq | ⟨c, hc, rfl⟩
      · have b := heads_ok.2.2.2.1 _ hq; unfold Wire at *; omega
      · rw [arch150_band c (by omega)]; unfold Wire at *; omega
    exact ⟨off _ h1, off _ h2⟩

theorem load_run (d : Bool) (row : Nat) (hr : row < 63145) (s : State) (m : List Bool)
    (ready : Frame rawPorts (startCols true d) row s) :
    let t := run (archiveLoad150To20 d) m s
    t.phase = s.phase ∧ Frame codePorts (endCols true d) row t ∧
      ∀ q, (∀ k, rawPorts k ≠ q) → t.basis q = s.basis q := by
  have hprog : archiveLoad150To20 d = placed loadMap (op true d) ++ moves loadMoves := by cases d <;> rfl
  rw [hprog]
  apply packet true d rawPorts codePorts loadMap loadMoves loadRoute load_unique _
    (fun p hp => (heads_ok.2.2.2.2.2.1 p hp).2.2) load_route load_sort
    (fun p hp => by
      obtain ⟨h1, h2, -⟩ := heads_ok.2.2.2.2.2.1 p hp
      exact ⟨rawIndex (raw_split ▸ List.mem_append_left _ h1), rawIndex (raw_split ▸ List.mem_append_left _ h2)⟩)
    row hr s m ready
  intro q h
  have lim : q < 155 := by cases d <;> exact h
  refine ⟨⟨q, by omega⟩, rfl, ?_⟩
  simp only [loadMap, rawPorts, rawPortsList]
  rw [List.getD_append _ _ _ _ (by simp [loadPorts150, cellsLoadP]; exact lim)]

theorem restore_run (d : Bool) (row : Nat) (hr : row < 63145) (s : State) (m : List Bool)
    (ready : Frame codePorts (startCols false d) row s) :
    let t := run (archiveRestore150To20 d) m s
    t.phase = s.phase ∧ Frame rawPorts (endCols false d) row t ∧
      ∀ q, (∀ k, codePorts k ≠ q) → t.basis q = s.basis q := by
  have hprog : archiveRestore150To20 d = placed restoreMap (op false d) ++ moves restoreMoves := by cases d <;> rfl
  rw [hprog]
  apply packet false d codePorts rawPorts restoreMap restoreMoves restoreRoute restore_unique _
    (fun p hp => (heads_ok.2.2.2.2.2.2 p hp).1) restore_route restore_sort
    (fun p hp => by
      obtain ⟨-, h1, h2⟩ := heads_ok.2.2.2.2.2.2 p hp
      have mem (q : Wire) (hq : q ∈ cellsRestoreP 165 ++ codeTail ∨ ∃ c < 7, q = archScratch150 c) :
          q ∈ codePortsList := by
        rw [code_split]
        rcases hq with hq | ⟨c, hc, rfl⟩
        · rcases List.mem_append.mp hq with hq | hq
          · exact List.mem_append_left _ (List.mem_append_left _ hq)
          · exact List.mem_append_right _ hq
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr (by omega), rfl⟩))
      exact ⟨codeIndex (mem _ h1), codeIndex (mem _ h2)⟩)
    row hr s m ready
  intro q h
  have lim : q < 150 := by cases d <;> exact h
  refine ⟨⟨q, by omega⟩, rfl, ?_⟩
  simp only [restoreMap, codePorts, codePortsList]
  rw [List.getD_append _ _ _ _ (by simp [restorePorts150, cellsRestoreP]; exact lim)]

theorem code_from_raw : ∀ k, ∃ m, rawPorts m = codePorts k := by
  intro k
  have sub := heads_ok.2.2.2.2.1
  have mem : codePorts k ∈ codePortsList := by
    rw [codePorts, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (codeLength.symm ▸ k.isLt), Option.getD_some]
    exact List.getElem_mem _
  apply rawIndex; rw [raw_split]; rw [code_split] at mem
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · exact List.mem_append_left _ (sub _ (List.mem_append_left _ mem))
    · exact List.mem_append_right _ mem
  · exact List.mem_append_left _ (sub _ (List.mem_append_right _ mem))

theorem roundtrip (d : Bool) (row : Nat) (hr : row < 63145) (s : State) (m n : List Bool)
    (ready : Frame rawPorts raw row s) :
    run (archiveRestore150To20 d) n (run (archiveLoad150To20 d) m s) = s := by
  have f := load_run d row hr s m ready
  have b := restore_run d row hr _ n f.2.1
  apply state_eq
  · exact b.1.trans f.1
  · intro q
    by_cases h : ∃ k, rawPorts k = q
    · obtain ⟨k, rfl⟩ := h
      exact (b.2.1 k).trans (ready k).symm
    · have no : ∀ k, rawPorts k ≠ q := fun k eq => h ⟨k, eq⟩
      have noc : ∀ k, codePorts k ≠ q := fun k => by obtain ⟨m, eq⟩ := code_from_raw k; exact eq ▸ no m
      exact (b.2.2 q noc).trans (f.2.2 q no)

theorem head_port_eq (i : Fin 16) : codePorts ⟨i.val, by omega⟩ = (cellsRestoreP 165).getD i.val 0 := by
  rw [codePorts, code_split, List.append_assoc,
    List.getD_append _ _ _ _ (by simp [cellsRestoreP])]

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.Archive150.kept_of_frame
end Archive150

end ECDSAAdd.Entrant.StairPacket.Shadow20
end

section

/-!
# 20-Tick Shadow Window Body, Reference Overlay, and Native Block Heads

1. **`WideReference20`**: generalized `origin20` / `endRaw20` / `Box20` / `advance20` / `stepInput20`
   supporting both 20-tick blocks (`curLen = 20`, `prevLen ∈ {15, 20}`) and the 15-tick re-entry block
   at tick `345` (`curLen = 15`, `prevLen = 20`).
2. **20-Tick Window Body**: `body20`, `unbody20`, `watch20`, `MayTouch20`, `firstUnchanged20`,
   `PastFacts20`, `RowTruth20`, and `row_truth20_chronology`.
3. **`NativeJ20`**: window head semantics for all 9 twenty-tick blocks (`j : Fin 10`, `s = 165..325`),
   including `next_window20`, `saved_with_pending20`, `real_receipt20`, `cleared_holes20`,
   `tail_clean20`, `top_clean20`, `parked_clean20`, `upper_clear20`, `scratch_raw_clean20`, and
   `agree_origin20`.
4. **`Reentry345`**: window head semantics for the `s = 345` re-entry block (`j20`), bridging from
   20-tick block `8` (`s = 325`) back into standard 15-tick `CRTBarrel.leave j20`.
-/

namespace ECDSAAdd.Entrant.StairPacket.Shadow20

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.ArchivePortAction
open ECDSAAdd.Entrant.StairArchiveRaw
open ECDSAAdd.Entrant.StairArchiveTrace
open ECDSAAdd.Entrant.StairArchiveIntegerHook
open SkywalkRails
open ECDSAAdd.Entrant.StairPacket.EnterProof
open ECDSAAdd.Entrant.StairPacket.WideReference

/-! ### Section 1: Generalized Reference Overlay (`WideReference20`) -/

namespace WideReference20

set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] run SkywalkNat.step

def oldSites (s prevLen : Nat) : List Wire :=
  (List.range' (s - prevLen) prevLen).flatMap fun r => [base r, base (1028 + r)]

def sites (s prevLen curLen : Nat) : List Wire :=
  (oldSites s prevLen).map (OB5.sig (s + curLen - 1))

def overlay (s prevLen curLen : Nat) (wide history : State) : State :=
  ⟨wide.phase, fun q => if q ∈ sites s prevLen curLen then history.basis q else wide.basis q⟩

def origin (s prevLen curLen : Nat) (raw history : State) : State :=
  overlay s prevLen curLen (pullState (OB5.sig (s + curLen - 1)) (run (span s curLen) [] raw)) history

def endRaw (s prevLen curLen : Nat) (raw history : State) : State :=
  pullState (OB5.sig (s + curLen - 1)) (origin s prevLen curLen raw history)

theorem endpoint (s prevLen curLen : Nat) (lim : s + curLen - 1 ≤ 511) (raw history : State) :
    pullState (OB5.sig (s + curLen - 1)) (endRaw s prevLen curLen raw history) =
      origin s prevLen curLen raw history :=
  OB5.pull_invol _ lim _

theorem outside (s prevLen curLen : Nat) (raw history : State) (q : Wire)
    (h : q ∉ sites s prevLen curLen) :
    (origin s prevLen curLen raw history).basis q =
      (run (span s curLen) [] raw).basis (OB5.sig (s + curLen - 1) q) := by
  simp [origin, overlay, h, pullState]

theorem inside (s prevLen curLen : Nat) (raw history : State) (q : Wire)
    (h : q ∈ sites s prevLen curLen) :
    (origin s prevLen curLen raw history).basis q = history.basis q := by
  simp [origin, overlay, h]

theorem mem_sites {s prevLen curLen : Nat} (bound : s + curLen - 1 ≤ 511) (q : Wire) :
    q ∈ sites s prevLen curLen ↔ OB5.sig (s + curLen - 1) q ∈ oldSites s prevLen := by
  unfold sites
  constructor
  · intro h
    obtain ⟨c, hc, e⟩ := List.mem_map.mp h
    rw [← e, OB5.sig_invol _ bound]
    exact hc
  · intro h
    exact List.mem_map.mpr ⟨_, h, OB5.sig_invol _ bound q⟩

theorem old_cell {s prevLen q : Nat} (member : q ∈ oldSites s prevLen) :
    ∃ r, s - prevLen ≤ r ∧ r < s - prevLen + prevLen ∧ (q = r + 16 ∨ q = r + 1044) := by
  obtain ⟨r, hr, he⟩ := List.mem_flatMap.mp member
  have lim := List.mem_range'_1.mp hr
  refine ⟨r, lim.1, lim.2, ?_⟩
  rcases List.mem_cons.mp he with h | h
  · exact Or.inl h
  · right
    have h' := List.mem_singleton.mp h
    change q = 1028 + r + 16 at h'
    omega

theorem endRaw_inside {s prevLen curLen : Nat} (bound : s + curLen - 1 ≤ 511)
    (raw history : State) (q : Wire) (member : q ∈ oldSites s prevLen) :
    (endRaw s prevLen curLen raw history).basis q = history.basis (OB5.sig (s + curLen - 1) q) := by
  change (origin s prevLen curLen raw history).basis (OB5.sig (s + curLen - 1) q) = _
  apply inside
  rw [mem_sites bound, OB5.sig_invol _ bound]
  exact member

theorem endRaw_outside {s prevLen curLen : Nat} (bound : s + curLen - 1 ≤ 511)
    (raw history : State) (q : Wire) (off : q ∉ oldSites s prevLen) :
    (endRaw s prevLen curLen raw history).basis q = (run (span s curLen) [] raw).basis q := by
  have invol := OB5.sig_invol (s + curLen - 1) bound q
  have out : OB5.sig (s + curLen - 1) q ∉ sites s prevLen curLen := by
    rw [mem_sites bound, invol]; exact off
  change (origin s prevLen curLen raw history).basis (OB5.sig (s + curLen - 1) q) = _
  rw [outside s prevLen curLen raw history _ out, invol]

theorem past_slot {s prevLen curLen q : Nat} (hprev : prevLen ≤ s) (hcur : 2 ≤ curLen)
    (hit : q ∈ oldSites s prevLen) : Earlier (s + curLen) q := by
  obtain ⟨r, _, lt, h | h⟩ := old_cell hit
  · exact ⟨r, by omega, Or.inl h⟩
  · exact ⟨r, by omega, Or.inr (by change q = 1028 + r + 16; omega)⟩

theorem after_coherent (s prevLen curLen : Nat) (hprev : prevLen ≤ s) (hcur : 2 ≤ curLen)
    (hi : s + curLen ≤ 512) (raw history ref : State) (same : Coherent s raw ref) :
    Coherent (s + curLen) (endRaw s prevLen curLen raw history) (run (span s curLen) [] ref) := by
  have c := coherent_span s curLen hi raw ref same []
  refine ⟨c.1, ?_⟩
  intro q off
  have invol := OB5.sig_invol (s + curLen - 1) (by omega) q
  have out : OB5.sig (s + curLen - 1) q ∉ sites s prevLen curLen := by
    rw [mem_sites (by omega), invol]
    exact fun hit => off (past_slot hprev hcur hit)
  change (origin s prevLen curLen raw history).basis (OB5.sig (s + curLen - 1) q) = _
  rw [outside s prevLen curLen raw history _ out, invol, c.2 q off]

theorem advance (s prevLen curLen x p : Nat) (hprev : prevLen ≤ s) (hcur : 2 ≤ curLen)
    (hi : s + curLen ≤ 512) (good : Bounds x p) (raw history : State) (dom : Domain s x p raw) :
    Domain (s + curLen) x p (endRaw s prevLen curLen raw history) := by
  obtain ⟨ref, same, valid⟩ := dom
  exact ⟨_, after_coherent s prevLen curLen hprev hcur hi raw history ref same,
    full_span s curLen x p hi good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime ref [] valid⟩

theorem same_shadow20 (b : Nat) (z : SkywalkNat.State) (small : Shadow7.SmallIfFar b 20 z)
    (odd : z.v % 2 = 1) (G S : Bool) :
    let t := Shadow.reduced b 20 z
    let pair := SharedSigned.flags G S (SkywalkTrace.trace 20 (encode G S z.u z.v))
    SkywalkTrace.next^[20] (encode G S t.u t.v) =
      encode pair.1 pair.2 (SkywalkNat.step^[20] t).u (SkywalkNat.step^[20] t).v ∧
    SkywalkTrace.next^[20] (encode G S z.u z.v) =
      encode pair.1 pair.2 (SkywalkNat.step^[20] z).u (SkywalkNat.step^[20] z).v := by
  have shadow := SharedSigned.lift 20 G S (Shadow.reduced b 20 z) (shadow_odd20 b z small odd)
  rw [true_records20 b z small odd G S] at shadow
  exact ⟨shadow, SharedSigned.lift 20 G S z odd⟩

theorem stepInput20 (s prevLen b x p : Nat) (hprev : prevLen ≤ s) (hi : s + 20 < 512)
    (good : Bounds x p) (raw history : State) (g sg : Bool) (dom : Domain s x p raw)
    (input : InputAt s (StockWindowTicket.signedAt s x p g sg) raw)
    (small : Shadow7.SmallIfFar b 20 (unsigned s x p)) :
    let next := SharedSigned.flags g sg (SkywalkTrace.trace 20 (StockWindowTicket.signedAt s x p g sg))
    Domain (s + 20) x p (endRaw s prevLen 20 raw history) ∧
    InputAt (s + 20) (StockWindowTicket.signedAt (s + 20) x p next.1 next.2) (endRaw s prevLen 20 raw history) := by
  let z := unsigned s x p
  have odd : z.v % 2 = 1 := (SkywalkNat.iter_valid s (SkywalkNat.init x p) good.positive good.odd).2.1
  obtain ⟨_, b'⟩ := same_shadow20 b z small odd g sg
  have eq := unique_input input (fixed_input s x p (by omega) good raw dom)
  have stepRel : WideReference.canonical (s + 20) x p = SkywalkTrace.next^[20] (WideReference.canonical s x p) := by
    rw [Nat.add_comm]; exact Function.iterate_add_apply _ _ _ _
  have numRel : unsigned (s + 20) x p = SkywalkNat.step^[20] z := by
    rw [Nat.add_comm]; exact Function.iterate_add_apply _ _ _ _
  have nextDom := advance s prevLen 20 x p hprev (by decide) (by omega) good raw history dom
  have active := fixed_input (s + 20) x p hi good (endRaw s prevLen 20 raw history) nextDom
  dsimp only
  refine ⟨nextDom, ?_⟩
  rw [stepRel, ← eq] at active
  unfold StockWindowTicket.signedAt at active
  rw [b'] at active
  simpa only [StockWindowTicket.signedAt, numRel] using active

theorem stepInput15 (s prevLen b x p : Nat) (hprev : prevLen ≤ s) (hi : s + 15 < 512)
    (good : Bounds x p) (raw history : State) (g sg : Bool) (dom : Domain s x p raw)
    (input : InputAt s (StockWindowTicket.signedAt s x p g sg) raw)
    (small : Shadow7.SmallIfFar b 15 (unsigned s x p)) :
    let next := SharedSigned.flags g sg (SkywalkTrace.trace 15 (StockWindowTicket.signedAt s x p g sg))
    Domain (s + 15) x p (endRaw s prevLen 15 raw history) ∧
    InputAt (s + 15) (StockWindowTicket.signedAt (s + 15) x p next.1 next.2) (endRaw s prevLen 15 raw history) := by
  let z := unsigned s x p
  have odd : z.v % 2 = 1 := (SkywalkNat.iter_valid s (SkywalkNat.init x p) good.positive good.odd).2.1
  obtain ⟨_, b'⟩ := SharedSigned.same_shadow7 b z small odd g sg
  have eq := unique_input input (fixed_input s x p (by omega) good raw dom)
  have stepRel : WideReference.canonical (s + 15) x p = SkywalkTrace.next^[15] (WideReference.canonical s x p) := by
    rw [Nat.add_comm]; exact Function.iterate_add_apply _ _ _ _
  have numRel : unsigned (s + 15) x p = SkywalkNat.step^[15] z := by
    rw [Nat.add_comm]; exact Function.iterate_add_apply _ _ _ _
  have nextDom := advance s prevLen 15 x p hprev (by decide) (by omega) good raw history dom
  have active := fixed_input (s + 15) x p hi good (endRaw s prevLen 15 raw history) nextDom
  dsimp only
  refine ⟨nextDom, ?_⟩
  rw [stepRel, ← eq] at active
  unfold StockWindowTicket.signedAt at active
  rw [b'] at active
  simpa only [StockWindowTicket.signedAt, numRel] using active

def Box20 (s curLen q : Nat) : Prop :=
  (s + 15 ≤ q ∧ q ≤ s + curLen + 15 + W.narrowSkywalkRouteWidth (s + curLen - 1) ∧ q ≤ 529) ∨
  (786 ≤ q ∧ q ≤ 785 + W.narrowSkywalkRouteWidth s) ∨
  (1556 ≤ q ∧ q ≤ 1812 ∧ q + s ≤ 2069) ∨
  (1044 + s ≤ q ∧ q < 1044 + s + curLen)

instance (s curLen q : Nat) : Decidable (Box20 s curLen q) := by unfold Box20; infer_instance

theorem box20_away {s curLen : Nat} (lo : 0 < s) (hc : 1 ≤ curLen) (hi : s + curLen ≤ 511)
    {q : Wire} (out : ¬ Box20 s curLen q) : ∀ a < curLen, ¬ RawRead (s + a) q := by
  intro a ha hit
  apply out
  have pos : s + a ≠ 0 := by omega
  have w := route_width (s + a) (by omega)
  have w' := route_width (s + curLen - 1) (by omega)
  have w0 := route_width s (by omega)
  unfold RawRead at hit
  simp only [W.compactSkywalkTickPreWidth, skywalkPoolPreviousId, if_neg pos, base, Wire] at hit
  unfold Box20
  omega

theorem box_origin20 {s prevLen curLen : Nat} (lo : 1 ≤ s) (hc : 1 ≤ curLen) (hi : s + curLen ≤ 440)
    {q : Wire} (out : ¬ Box20 s curLen q) (raw history : State)
    (same : q ∉ sites s prevLen curLen → history.basis q = (pullState (OB5.sig (s - 1)) raw).basis q) :
    history.basis q = (origin s prevLen curLen raw history).basis q := by
  by_cases h : q ∈ sites s prevLen curLen
  · exact (inside s prevLen curLen raw history q h).symm
  rw [same h, outside s prevLen curLen raw history q h]
  change raw.basis (OB5.sig (s - 1) q) = _
  have box := out
  unfold Box20 at box
  have w0 := route_width s (by omega)
  have agree : OB5.sig (s - 1) q = OB5.sig (s + curLen - 1) q := by
    rw [OB5.sig_nat, OB5.sig_nat]; unfold OB5.sigNat
    split_ifs <;> first | rfl | omega
  have away : ¬ Box20 s curLen (OB5.sig (s + curLen - 1) q) := by
    rw [OB5.sig_nat]; unfold Box20 OB5.sigNat
    split_ifs <;> omega
  rw [agree, span_unchanged s curLen _ (by omega) (box20_away (by omega) hc (by omega) away)]

theorem carry_origin20 {s prevLen curLen upper x p : Nat} (hprev : prevLen ≤ s) (hc : 1 ≤ curLen)
    (limit : s + curLen ≤ 512) (upper_ok : upper ≤ 1812) (good : Bounds x p) (raw history : State)
    (domain : Domain s x p raw)
    (fixed : ∀ q : Nat, 1556 ≤ q → q ≤ upper → OB5.sig (s + curLen - 1) q = q)
    (q : Nat) (low : 1556 ≤ q) (high : q ≤ upper) :
    (origin s prevLen curLen raw history).basis q = false := by
  have clear : q ∉ sites s prevLen curLen := by
    intro hit
    have old := (mem_sites (by omega) q).mp hit
    rw [fixed _ low high] at old
    obtain ⟨r, _, lt, h | h⟩ := old_cell old <;> omega
  rw [outside s prevLen curLen raw history q clear, fixed _ low high]
  exact full_carry s curLen x p limit good raw domain [] q low (Nat.le_trans high upper_ok)

theorem pulled_history20 (j : Fin 10) {x p : Nat} {raw : State} (dom : Domain (start20 j) x p raw) :
    ∀ r : Fin 20, raw.basis (EnterJ20.pull j (windowNet20 j (IntegerPacket.ports (shape20 j) r).history)) = false := by
  intro r
  have hj := j.isLt
  have hr := r.isLt
  have st : start20 j = 165 + 20 * j.val := rfl
  have w : EnterJ20.pull j (windowNet20 j (IntegerPacket.ports (shape20 j) r).history) =
      (if start20 j + r.val < 257 then 1044 + (start20 j + r.val) else 2069 - (start20 j + r.val) : Nat) := by
    change OB5.sigNat (start20 j - 1) (OB5.sigNat (start20 j + 19) (start20 j + r.val + 16 + 1028)) = _
    unfold OB5.sigNat
    split_ifs <;> omega
  rw [w]
  split_ifs
  · have old := future_history (j := start20 j + r.val) (Nat.le_add_right _ _) (by omega) dom
    change raw.basis (1028 + (start20 j + r.val) + 16) = false at old
    rwa [show 1028 + (start20 j + r.val) + 16 = 1044 + (start20 j + r.val) by omega] at old
  · exact domain_carry (by omega) dom _ (by omega) (by omega)

end WideReference20

/-! ### Section 2: 20-Tick Window Body, Watch Frame, and Archive Facts -/

section Body20

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] run unrouted20

def body20 (j : Fin 10) (admin : Program) : Program :=
  routed20 j 0 1 ++ (admin ++ routed20 j 1 19)

def unbody20 (j : Fin 10) (reverse : Program) : Program :=
  unrouted20 j 1 19 ++ (reverse ++ unrouted20 j 0 1)

def watch20 (j : Fin 10) : List Wire :=
  let p := shape20 j
  let L := IntegerPacket.ports p 1
  (L.a ++ L.b ++ [L.previous] ++ L.carry ++
    ((List.range' 1 19).flatMap fun r => [(IntegerPacket.ports p r).ext, (IntegerPacket.ports p r).history]) ++
    [(IntegerPacket.ports p 0).a0, (IntegerPacket.ports p 0).history]).map (windowNet20 j)

theorem split_run20 (j : Fin 10) (z : SkywalkRails.State) (odd : (z.a + z.b) % 2 = 1) (s : State) (m n : List Bool)
    (ready : onRails20 j 0 z s.basis) (v : State)
    (active : onRails20 j 1 (SkywalkTrace.next z) v.basis)
    (first : cell (shape20 j) 0 (mappedBasis20 j v.basis) =
      cell (shape20 j) 0 (mappedBasis20 j (run (routed20 j 0 1) m s).basis)) :
    let out := run (routed20 j 1 19) n v
    onRails20 j 20 (SkywalkTrace.next^[20] z) out.basis ∧
    readCells (shape20 j) 0 20 (mappedBasis20 j out.basis) = SkywalkTrace.trace 20 z := by
  have post := route20_frame j 1 19 (by decide) (SkywalkTrace.next z) (nextOdd z odd) v n active
  have back := route20_records j 1 19 (by decide) (SkywalkTrace.next z) (nextOdd z odd) v n active
  have front := (route20_records j 0 1 (by decide) z odd s m ready).1
  have firstValue := congrArg List.head? front
  simp only [readCells, SkywalkTrace.trace, List.head?_cons, Option.some.injEq] at firstValue
  exact ⟨post.2, congr (congrArg List.cons ((back.2 0 (by decide)).trans (first.trans firstValue))) back.1⟩

theorem watch20_congr (j : Fin 10) (s t : State) (agree : ∀ q ∈ watch20 j, t.basis q = s.basis q)
    (z : SkywalkRails.State) (active : onRails20 j 1 z s.basis) :
    onRails20 j 1 z t.basis ∧
      cell (shape20 j) 0 (mappedBasis20 j t.basis) = cell (shape20 j) 0 (mappedBasis20 j s.basis) := by
  let p := shape20 j
  let L := IntegerPacket.ports p 1
  let S := mappedBasis20 j s.basis
  let T := mappedBasis20 j t.basis
  have locality (q : Wire) (mem : q ∈ L.a ++ L.b ++ [L.previous] ++ L.carry ++
      ((List.range' 1 19).flatMap fun r => [(IntegerPacket.ports p r).ext, (IntegerPacket.ports p r).history]) ++
      [(IntegerPacket.ports p 0).a0, (IntegerPacket.ports p 0).history]) :
      T q = S q := agree _ (List.mem_map.mpr ⟨q, mem, rfl⟩)
  have add (xs : List Wire) (incl : ∀ q ∈ xs, T q = S q) : signedRegValue xs T = signedRegValue xs S := by
    unfold signedRegValue; rw [regValue_congr _ _ _ incl]
  obtain ⟨a, b, prev, carry, free⟩ := active
  refine ⟨⟨(add _ (fun q h => locality _ (by simp [L, p, h]))).trans a,
    (add _ (fun q h => locality _ (by simp [L, p, h]))).trans b,
    (locality _ (by simp [L, p])).trans prev,
    (regValue_congr _ _ _ (fun q h => locality _ (by simp [L, p, h]))).trans carry, ?_⟩, ?_⟩
  · intro r hr last
    have inRange : r ∈ List.range' 1 19 := by rw [List.mem_range'_1]; exact ⟨hr, last⟩
    obtain ⟨e, h⟩ := free r hr last
    exact ⟨(locality _ (by simp only [List.mem_append]; left; right; apply List.mem_flatMap.mpr; exact ⟨r, inRange, by simp [p]⟩)).trans e,
      (locality _ (by simp only [List.mem_append]; left; right; apply List.mem_flatMap.mpr; exact ⟨r, inRange, by simp [p]⟩)).trans h⟩
  · exact Prod.ext (locality _ (by simp [L, p])) (locality _ (by simp [L, p]))

structure AdminResult20 (j : Fin 10) (reverse : Program) (src out : State) : Prop where
  phase : out.phase = src.phase
  unchanged : ∀ q ∈ watch20 j, out.basis q = src.basis q
  undo : ∀ m, run reverse m out = src

theorem body20_run (j : Fin 10) (admin reverse : Program) (s : State) (m : List Bool)
    (z : SkywalkRails.State) (odd : (z.a + z.b) % 2 = 1) (active : onRails20 j 0 z s.basis)
    (mid : let src := run (routed20 j 0 1) m s
      AdminResult20 j reverse src (run admin (m.drop (measurementCount (routed20 j 0 1))) src)) :
    let out := run (body20 j admin) m s
    out.phase = s.phase ∧ onRails20 j 20 (SkywalkTrace.next^[20] z) out.basis ∧
      readCells (shape20 j) 0 20 (mappedBasis20 j out.basis) = SkywalkTrace.trace 20 z ∧
      ∀ n, run (unbody20 j reverse) n out = s := by
  let src := run (routed20 j 0 1) m s
  let t := m.drop (measurementCount (routed20 j 0 1))
  let pre := run admin t src
  let n := t.drop (measurementCount admin)
  have head := route20_frame j 0 1 (by decide) z odd s m active
  have valid : onRails20 j 1 (SkywalkTrace.next z) src.basis := head.2
  have pass := watch20_congr j src pre mid.unchanged _ valid
  have span := split_run20 j z odd s m n active pre pass.1 pass.2
  have last := route20_frame j 1 19 (by decide) (SkywalkTrace.next z) (nextOdd z odd) pre n pass.1
  dsimp only [body20, unbody20]
  simp only [run_append, run_take]
  refine ⟨last.1.trans (mid.phase.trans head.1), span.1, span.2, ?_⟩
  intro r
  have endBack := route20_undo j 1 19 (by decide) (SkywalkTrace.next z) (nextOdd z odd) pre n r pass.1
  change run (unrouted20 j 0 1) _ (run reverse _ (run (unrouted20 j 1 19) r (run (routed20 j 1 19) n pre))) = s
  rw [endBack, mid.undo]
  exact route20_undo j 0 1 (by decide) z odd s m _ active

theorem ready_after_head20 (j : Fin 10) (P : Program) (s : State) (a b : List Bool) (z : SkywalkRails.State)
    (odd : (z.a + z.b) % 2 = 1) (active : onRails20 j 0 z s.basis)
    (preserve : ∀ t : State, ∀ q ∈ watch20 j, (run P b t).basis q = t.basis q) :
    onRails20 j 1 (SkywalkTrace.next z) (run P b (run (routed20 j 0 1) a s)).basis :=
  (watch20_congr j _ _ (preserve _) _ (route20_frame j 0 1 (by decide) z odd s a active).2).1

def tickSites20 (j : Fin 10) (a : Nat) : List Wire :=
  (IntegerPacket.ports (shape20 j) a).wires.map (windowNet20 j)

def spanSites20 (j : Fin 10) (a n : Nat) : List Wire :=
  (List.range' a n).flatMap (tickSites20 j)

theorem route20_sites (j : Fin 10) (a n : Nat) (lim : a + n ≤ 20) (q : Wire)
    (inP : q ∈ wires (routed20 j a n)) : q ∈ spanSites20 j a n := by
  induction n generalizing a with
  | zero => simp [routed20, wires] at inP
  | succ n ih =>
    rw [routed20, wires_append, Finset.mem_union] at inP
    rw [spanSites20, List.range'_succ, List.flatMap_cons, List.mem_append]
    rcases inP with h | h
    · rw [renameProgram_support, Finset.mem_image] at h
      obtain ⟨t, used, eq⟩ := h
      have ht : a < 20 := by omega
      have inside := List.mem_toFinset.mp ((skywalkIntegerTick_wires_subset _ (IntegerPacket.ok (shape20 j) ⟨a, ht⟩)).1 used)
      exact Or.inl (List.mem_map.mpr ⟨t, inside, (stable20 ht inside).symm.trans eq⟩)
    · exact Or.inr (ih (a + 1) (by omega) h)

theorem route20_outside (j : Fin 10) (a n : Nat) (lim : a + n ≤ 20) (q : Wire)
    (free : q ∉ spanSites20 j a n) (s : State) (m : List Bool) :
    (run (routed20 j a n) m s).basis q = s.basis q :=
  run_preserves_outside _ _ _ _ (fun used => free (route20_sites j a n lim q used))

theorem old_clear20 {j : Fin 10} {a n q : Nat} (lim : a + n ≤ 20)
    (old : oldRange (start20 j + a) (windowNet20 j q)) : q ∉ spanSites20 j a n := by
  intro mem
  obtain ⟨r, hr, inside⟩ := List.mem_flatMap.mp mem
  rw [List.mem_range'_1] at hr
  obtain ⟨w, hw, eq⟩ := List.mem_map.mp inside
  rw [← eq, net20_invol j w] at old
  have hj := j.isLt
  simp only [IntegerPacket.ports, shape20, smallBits20, sbP20, start20, SkywalkIntegerLayout.wires,
    SkywalkIntegerLayout.ah, SkywalkIntegerLayout.bh, List.mem_cons, List.mem_append,
    List.mem_range'_1, List.not_mem_nil, or_false] at hw
  simp only [oldRange, start20] at old
  repeat' first | cases_type Or | cases_type And
  all_goals try simp only [Wire] at *
  all_goals omega

def MayTouch20 (j : Fin 10) (w : Wire) : Prop :=
  (start20 j + 15 ≤ w ∧ w ≤ start20 j + 19 + 16 + (shape20 j).mid + 2) ∨
  (786 ≤ w ∧ w ≤ 787 + (shape20 j).mid) ∨
  (1556 ≤ w ∧ w ≤ 1556 + (shape20 j).mid) ∨
  (1044 + start20 j ≤ w ∧ w < 1044 + start20 j + 20)

instance (j : Fin 10) (w : Wire) : Decidable (MayTouch20 j w) := by unfold MayTouch20; infer_instance

theorem named_range20 (j : Fin 10) (a n q : Nat) (lim : a + n ≤ 20)
    (outside : ¬ MayTouch20 j (windowNet20 j q)) : q ∉ spanSites20 j a n := by
  intro mem
  obtain ⟨r, hr, inside⟩ := List.mem_flatMap.mp mem
  rw [List.mem_range'_1] at hr
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp inside
  rw [net20_invol j w] at outside
  apply outside
  simp only [IntegerPacket.ports, SkywalkIntegerLayout.wires, SkywalkIntegerLayout.ah, SkywalkIntegerLayout.bh,
    List.mem_cons, List.mem_append, List.mem_range'_1, List.not_mem_nil, or_false,
    shape20, smallBits20, start20] at hw
  simp only [MayTouch20, shape20, smallBits20, start20]
  repeat' first | cases_type Or | cases_type And
  all_goals try simp only [Wire] at *
  all_goals omega

theorem through_body20 (j : Fin 10) (P : Program) (s : State) (m : List Bool) (q : Nat)
    (free : ¬ MayTouch20 j (windowNet20 j q))
    (admin : let a := run (routed20 j 0 1) m s
      (run P (m.drop (measurementCount (routed20 j 0 1))) a).basis q = a.basis q) :
    (run (body20 j P) m s).basis q = s.basis q := by
  simp only [body20, run_append, run_take]
  exact (route20_outside j 1 19 (by decide) q (named_range20 j 1 19 q (by decide) free) _ _).trans
    (admin.trans (route20_outside j 0 1 (by decide) q (named_range20 j 0 1 q (by decide) free) s m))

theorem body20_cover (j : Fin 10) (P : Program) (controls effects : List Wire)
    (clean : ∀ q ∈ controls, ¬ MayTouch20 j (windowNet20 j q))
    (apart : ∀ q ∈ controls, q ∉ effects) (cover : wires P ⊆ effects.toFinset)
    (s : State) (m : List Bool) (q : Wire) (hit : q ∈ controls) :
    (run (body20 j P) m s).basis q = s.basis q :=
  through_body20 j P s m q (clean q hit) (run_preserves_outside P _ _ q
    (fun used => apart q hit (List.mem_toFinset.mp (cover used))))

theorem ext_head20 (P : Program) (j : Fin 10) (Q : Program) (effects : List Wire)
    (s : State) (m n : List Bool) (q : Wire) (native : ¬ MayTouch20 j (windowNet20 j q))
    (enter : q ∉ wires P) (admin : q ∉ effects) (cover : wires Q ⊆ effects.toFinset) :
    (run (body20 j Q) n (run P m s)).basis q = s.basis q :=
  (through_body20 j Q _ n q native (run_preserves_outside Q _ _ q
    (fun used => admin (List.mem_toFinset.mp (cover used))))).trans (run_preserves_outside P _ _ q enter)

def firstUnchanged20 (j : Fin 10) (q : Wire) : Prop :=
  let r := windowNet20 j q
  r = (IntegerPacket.ports (shape20 j) 0).previous ∨ r ∉ (IntegerPacket.ports (shape20 j) 0).wires

theorem first_preserves20 (j : Fin 10) (z : SkywalkRails.State) (odd : (z.a + z.b) % 2 = 1)
    (s : State) (m : List Bool) (ready : onRails20 j 0 z s.basis)
    (q : Wire) (free : firstUnchanged20 j q) : (run (routed20 j 0 1) m s).basis q = s.basis q := by
  let p := shape20 j
  let L := IntegerPacket.ports p 0
  let virt := pullState (windowNet20 j) s
  let v := windowNet20 j q
  have first : 0 < p.length := by change 0 < 20; decide
  have inv : windowNet20 j v = q := net20_invol j q
  have step := pull_routed20 j 0 1 (by decide) m s
  simp only [IntegerPacket.seq, List.append_nil] at step
  have at_q := congrArg (fun x : State => x.basis v) step
  change (run (routed20 j 0 1) m s).basis (windowNet20 j v) =
    (run (skywalkIntegerTick L) m virt).basis v at at_q
  rw [inv] at at_q
  refine at_q.trans (Eq.trans ?_ (show virt.basis v = s.basis q from congrArg s.basis inv))
  rcases free with e | e
  · change v = L.previous at e
    rw [e]
    obtain ⟨ha, hb, hg, hc, hnew⟩ := ready
    obtain ⟨he, hh⟩ := hnew 0 (by decide) first
    obtain ⟨_, _, _, _, _, prev, _⟩ :=
      IntegerPacket.executed p ⟨0, first⟩ _ _ _ odd virt m ⟨ha, hb, hg, he, hh, hc⟩
    exact prev.trans hg.symm
  · apply run_preserves_outside
    exact fun used => e (List.mem_toFinset.mp ((skywalkIntegerTick_wires_subset _ (IntegerPacket.ok p ⟨0, first⟩)).1 used))

def FirstFree20 (j : Fin 10) (r : Wire) : Prop :=
  r = start20 j + 15 ∨
  ¬ (r = start20 j + 1044 ∨ (start20 j + 16 ≤ r ∧ r ≤ start20 j + sbP20 (start20 j) + 39) ∨
     (786 ≤ r ∧ r ≤ sbP20 (start20 j) + 808) ∨ (1556 ≤ r ∧ r ≤ sbP20 (start20 j) + 1576))

instance (j : Fin 10) (r : Wire) : Decidable (FirstFree20 j r) := by unfold FirstFree20; infer_instance

theorem firstFree20 (j : Fin 10) {q : Wire} (h : FirstFree20 j (windowNet20 j q)) : firstUnchanged20 j q := by
  unfold firstUnchanged20
  by_cases hp : (windowNet20 j q : Nat) = start20 j + 15
  · left
    rw [hp]
    show start20 j + 15 = start20 j + 0 + 16 - 1
    omega
  · right
    intro mem
    rcases h with h | h
    · exact hp h
    · apply h
      simp only [IntegerPacket.ports, shape20, smallBits20, sbP20, SkywalkIntegerLayout.wires,
        SkywalkIntegerLayout.ah, SkywalkIntegerLayout.bh, List.mem_cons, List.mem_append,
        List.mem_range'_1, List.not_mem_nil, or_false] at mem
      simp only [sbP20, Wire] at *
      omega

theorem body20_keeps (j : Fin 10) (P : Program) (ps : Ports) (d : Bool) (row : Nat)
    (s : State) (m : List Bool) (off : ∀ i : Fin 16, ps ⟨i.val, by omega⟩ ∉ spanSites20 j 1 19)
    (hold : Frame ps (code d) row (run P (m.drop (measurementCount (routed20 j 0 1)))
      (run (routed20 j 0 1) m s))) : Kept ps d row (run (body20 j P) m s) := by
  intro i
  simp only [body20, run_append, run_take]
  exact (route20_outside j 1 19 (by decide) _ (off i) _ _).trans (hold ⟨i.val, by omega⟩)

theorem after_encoded20 (j : Fin 10) (P : Program) (outPorts : Ports) (d : Bool) (row : Nat)
    (src : State) (m : List Bool)
    (final : Frame outPorts (code d) row (run P (m.drop (measurementCount (routed20 j 0 1)))
      (run (routed20 j 0 1) m src)))
    (i : Fin 157) (hi : 16 ≤ i.val) (q : Wire) (slot : outPorts i = q)
    (free : ¬ MayTouch20 j (windowNet20 j q)) : (run (body20 j P) m src).basis q = false := by
  simp only [body20, run_append, run_take]
  apply (route20_outside j 1 19 (by decide) q (named_range20 j 1 19 q (by decide) free) _ _).trans
  rw [← slot, final, archive_blank _ _ hi, Nat.zero_testBit]

/-- Native raw archive port `q ∈ 0..19` of 20-tick block `j`: reads suffix ticks `10..19`. -/
def nativeRawPort20 (j : Fin 10) (q : Nat) : Wire :=
  let r := 10 + q / 2
  windowNet20 j (if q % 2 = 0 then (IntegerPacket.ports (shape20 j) r).a0 else (IntegerPacket.ports (shape20 j) r).history)

private theorem readCells_drop (p : Shape) (i n k : Nat) (b : BasisState) (hk : k ≤ n) :
    (readCells p i n b).drop k = readCells p (i + k) (n - k) b := by
  induction k generalizing i n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [readCells, List.drop_succ_cons]
      rw [ih (i + 1) n (by omega), show i + 1 + k = i + (k + 1) by omega, Nat.succ_sub_succ_eq_sub]

private theorem readCells_getD (p : Shape) (i n k : Nat) (b : BasisState) (hk : k < n) :
    (readCells p i n b).getD k (false, false) = cell p (i + k) b := by
  induction k generalizing i n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp [readCells]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [readCells, List.getD_cons_succ]
      rw [ih (i + 1) n (by omega), show i + 1 + k = i + (k + 1) by omega]

theorem native_raw_read20 (j : Fin 10) (s : State) (q : Nat) (h : q < 20) :
    s.basis (nativeRawPort20 j q) =
      letterBit (StairArchiveRaw.read ((physicalCells20 j s).drop 10) (q / 2)) q := by
  unfold physicalCells20
  rw [readCells_drop _ 0 20 10 _ (by decide)]
  unfold StairArchiveRaw.read
  rw [← List.getD_eq_getElem?_getD, readCells_getD _ (0 + 10) (20 - 10) (q / 2) _ (by omega)]
  simp only [Nat.zero_add, nativeRawPort20, letterBit, cell, mappedBasis20]
  split_ifs <;> rfl

/-- Archive hand-off facts for a completed 20-tick block `j : Fin 10`. -/
structure PastFacts20 (j : Fin 10) (rawPorts : Ports) (z : SkywalkNat.State)
    (g sign cross : Bool) (s : State) : Prop where
  records : physicalCells20 j s = SkywalkTrace.trace 20 (encode g sign z.u z.v)
  far : s.basis (rawPorts 20) = decide (Shadow.far (sbP20 (start20 j)) 20 z)
  suffix : s.basis (rawPorts 21) =
    (decide (Shadow.far (sbP20 (start20 j)) 20 z) && afterFlags (decide (z.v < z.u)) ((physicalCells20 j s).take 10))
  crossed : s.basis (rawPorts 22) = (decide (Shadow.far (sbP20 (start20 j)) 20 z) && cross)

/-- Archive row truth for the 10-tick suffix `[s+10, s+20)` of a 20-tick block. -/
def RowTruth20 (past : SkywalkNat.State) (g sg : Bool) (row : Nat) : Prop :=
  ∀ q : Fin 20, (rawCol q).testBit row =
    letterBit (StairArchiveRaw.read ((SkywalkTrace.trace 20 (encode g sg past.u past.v)).drop 10) (q.val / 2)) q

theorem row_truth20 (j : Fin 10) (ps : Ports) (chron : ∀ i : Fin 20, ps ⟨i, by omega⟩ = nativeRawPort20 j i)
    (row : Nat) (past : SkywalkNat.State) (g sg : Bool) (before out : State)
    (rec : physicalCells20 j before = SkywalkTrace.trace 20 (encode g sg past.u past.v))
    (bk : ∀ i : Fin 23, out.basis (ps ⟨i, by omega⟩) = before.basis (ps ⟨i, by omega⟩))
    (frame : Frame ps raw row out) : RowTruth20 past g sg row := by
  intro q
  let i : Fin 157 := ⟨q, by omega⟩
  have eq : (rawCol q).testBit row = out.basis (ps i) :=
    (congrArg (fun n : Nat => n.testBit row) (io true true i).1).trans (frame i).symm
  have h := native_raw_read20 j before q q.isLt
  rw [rec] at h
  exact eq.trans ((bk ⟨q, by omega⟩).trans ((congrArg before.basis (chron q)).trans h))

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.trace_drop_gen
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.row_truth20_chronology
end Body20

/-! ### Section 3: Native Heads for All 9 Twenty-Tick Blocks (`NativeJ20`) -/

namespace NativeJ20

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] run unrouted20 onRails20 measurementCount

def prev20 (j : Fin 10) : Fin 10 := ⟨j.val - 1, by omega⟩

def packProg20 (j : Fin 10) (d : Bool) : Program :=
  if j.val = 0 then MixedWindow.packW d 165 155
  else MixedWindow.packW d (start20 j) (start20 j - 15) ++ MixedWindow.packW d (start20 j) (start20 j - 10)

def packRev20 (j : Fin 10) (d : Bool) : Program :=
  if j.val = 0 then MixedWindow.unpackW d 165 155
  else MixedWindow.unpackW d (start20 j) (start20 j - 10) ++ MixedWindow.unpackW d (start20 j) (start20 j - 15)

def support20 (j : Fin 10) : List Wire :=
  let r0 := if j.val = 0 then 150 else start20 j - 20
  let cnt := if j.val = 0 then 5 else 10
  (List.range' r0 cnt).flatMap fun v => [OB5.sig (start20 j) (base v), OB5.sig (start20 j) (base (1028 + v))]

def hist20 (s t : Nat) (q : Fin 10) : Wire :=
  OB5.sig s (History5.historyMap base t q)

def archLoad20 (j : Fin 10) (d : Bool) : Program :=
  if j.val = 0 then archiveLoad150To20 d else archiveLoadP20 (prev20 j) d

def archRestore20 (j : Fin 10) (d : Bool) : Program :=
  if j.val = 0 then archiveRestore150To20 d else archiveRestoreP20 (prev20 j) d

def prevRawHead20 (j : Fin 10) : List Wire :=
  if j.val = 0 then Archive150.rawHead else ArchiveJ20.rawHead (prev20 j)

def prevScratch20 (j : Fin 10) : List Wire :=
  if j.val = 0 then Archive150.scratch else ArchiveJ20.scratch (prev20 j)

def prevRawPortsList20 (j : Fin 10) : List Wire :=
  if j.val = 0 then Archive150.rawPortsList else ArchiveJ20.rawPortsList (prev20 j)

def prevRawPorts20 (j : Fin 10) : Ports :=
  if j.val = 0 then Archive150.rawPorts else ArchiveJ20.rawPorts (prev20 j)

def prevCodeTail20 (j : Fin 10) : List Wire :=
  if j.val = 0 then Archive150.codeTail else ArchiveJ20.codeTail (prev20 j)

def prevCodePorts20 (j : Fin 10) : Ports :=
  if j.val = 0 then Archive150.codePorts else ArchiveJ20.codePorts (prev20 j)

def withArchive20 (j : Fin 10) (d : Bool) : Program := packProg20 j d ++ archLoad20 j d
def fromArchive20 (j : Fin 10) (d : Bool) : Program := archRestore20 j d ++ packRev20 j d
def window20 (j : Fin 10) (d : Bool) : Program := body20 j (withArchive20 j d)
def unwind20 (j : Fin 10) (d : Bool) : Program := unbody20 j (fromArchive20 j d)
def nextWindow20 (j : Fin 10) (d : Bool) : Program := enterP20 j ++ window20 j d
def nextUnwind20 (j : Fin 10) (d : Bool) : Program := unwind20 j d ++ enterInvP20 j

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.NativeJ20.block20F_eq
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.NativeJ20.block20R_eq
private theorem packW_eq (s t : Nat) (hs : s ≤ 511) (ht1 : t ≠ 5) (ht2 : History5.packDue t = true) (d : Bool) :
    MixedWindow.packW d s t = Rolling1588.codeEncodeAt d (hist20 s (t - 5)) ∧
    MixedWindow.unpackW d s t = Rolling1588.codeDecodeAt d (hist20 s (t - 5)) := by
  have lab : ∀ q ∈ Finset.range 10,
      (OB5.sig s ∘ MeasuredCodec5.label (History5.historyMap base (t - 5))) q =
        MeasuredCodec5.label (hist20 s (t - 5)) q := by
    intro q hq
    have lt := Finset.mem_range.mp hq
    simp only [Function.comp, MeasuredCodec5.label, hist20, dif_pos lt]
  constructor
  · unfold MixedWindow.packW Rolling1588.packAtTick Rolling1588.codeEncodeAt
    rw [if_neg ht1, if_pos ht2, renameProgram_comp]
    exact renameProgram_congr_support _ _ _ (fun q hq => lab q ((Rolling1588.code_support d).1 ▸ hq))
  · unfold MixedWindow.unpackW Rolling1588.unpackAtTick Rolling1588.codeDecodeAt
    rw [if_neg ht1, if_pos ht2, renameProgram_comp]
    exact renameProgram_congr_support _ _ _ (fun q hq => lab q ((Rolling1588.code_support d).2 ▸ hq))

private theorem hist20_inj (s t : Nat) (hs : s ≤ 511) (ht : t + 5 ≤ 1028) :
    Function.Injective (hist20 s t) := by
  intro a b eq
  have inv := OB5.sig_invol s hs
  have e := congrArg (OB5.sig s) eq
  simp only [hist20, inv, History5.historyMap, History5.historyId, base] at e
  have ha := a.isLt; have hb := b.isLt
  apply Fin.ext
  split at e <;> split at e <;> simp only [Wire] at * <;> omega

private theorem packW_support (s t : Nat) (hs : s ≤ 511) (ht1 : t ≠ 5) (ht2 : History5.packDue t = true) (d : Bool)
    (sup : List Wire) (hmem : ∀ q : Fin 10, hist20 s (t - 5) q ∈ sup) :
    wires (MixedWindow.packW d s t) ⊆ sup.toFinset ∧ wires (MixedWindow.unpackW d s t) ⊆ sup.toFinset := by
  rw [(packW_eq s t hs ht1 ht2 d).1, (packW_eq s t hs ht1 ht2 d).2,
    Rolling1588.codeEncodeAt, Rolling1588.codeDecodeAt, renameProgram_support, renameProgram_support,
    (Rolling1588.code_support d).1, (Rolling1588.code_support d).2]
  have img : Finset.image (MeasuredCodec5.label (hist20 s (t - 5))) (Finset.range 10) ⊆ sup.toFinset := by
    intro q hq
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
    have lt := Finset.mem_range.mp hw
    simp only [MeasuredCodec5.label, dif_pos lt, List.mem_toFinset]
    exact hmem ⟨w, lt⟩
  exact ⟨img, img⟩

private theorem hist20_in_support (j : Fin 10) {t : Nat} (ht1 : (if j.val = 0 then 150 else start20 j - 20) ≤ t)
    (ht2 : t + 5 ≤ (if j.val = 0 then 150 else start20 j - 20) + (if j.val = 0 then 5 else 10)) (q : Fin 10) :
    hist20 (start20 j) t q ∈ support20 j := by
  have hq := q.isLt
  simp only [hist20, support20, History5.historyMap, History5.historyId, List.mem_flatMap,
    List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨t + q.val / 2, ⟨by omega, by omega⟩, ?_⟩
  split
  · exact Or.inl rfl
  · right; congr 2; omega

theorem pack_codes20 (j : Fin 10) (d : Bool) :
    wires (packProg20 j d) ⊆ (support20 j).toFinset ∧ wires (packRev20 j d) ⊆ (support20 j).toFinset := by
  have hj := j.isLt
  unfold packProg20 packRev20
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceIte]
    have hs : start20 j = 165 := by simp [start20, h0]
    rw [← hs]
    exact packW_support (start20 j) 155 (by omega) (by decide) (by decide) d (support20 j)
      (fun q => hist20_in_support j (by simp [h0]) (by simp [h0]) q)
  · simp only [h0, ↓reduceIte, wires_append, Finset.union_subset_iff]
    have hdue1 : History5.packDue (start20 j - 15) = true := by
      simp only [History5.packDue, start20, decide_eq_true_eq]; omega
    have hdue2 : History5.packDue (start20 j - 10) = true := by
      simp only [History5.packDue, start20, decide_eq_true_eq]; omega
    have p1 := packW_support (start20 j) (start20 j - 15) (by simp [start20]; omega)
      (by simp [start20]; omega) hdue1 d (support20 j)
      (fun q => hist20_in_support j (by simp [h0]; omega) (by simp [h0]; omega) q)
    have p2 := packW_support (start20 j) (start20 j - 10) (by simp [start20]; omega)
      (by simp [start20]; omega) hdue2 d (support20 j)
      (fun q => hist20_in_support j (by simp [h0]; omega) (by simp [h0]; omega) q)
    exact ⟨⟨p1.1, p2.1⟩, ⟨p2.2, p1.2⟩⟩

private theorem watch20_masks : ∀ j : Fin 10,
    StairLoan.maskOf (watch20 j) &&& StairLoan.maskOf (support20 j) = 0 ∧
    StairLoan.maskOf (watch20 j) &&& StairLoan.maskOf (prevRawHead20 j) = 0 := by
  decide +kernel

private theorem watch20_disj_all : ∀ j : Fin 10,
    (∀ q ∈ watch20 j, q ∉ support20 j) ∧
    (∀ q ∈ watch20 j, q ∉ prevRawHead20 j) := by
  intro j
  exact ⟨StairBoundaryLoan.disjoint_of_maskAnd_k4a _ _ (watch20_masks j).1,
    StairBoundaryLoan.disjoint_of_maskAnd_k4a _ _ (watch20_masks j).2⟩

theorem pack_retains20 (j : Fin 10) (d back : Bool) (s : State) (m : List Bool) :
    ∀ q ∈ watch20 j, (run (if back then packRev20 j d else packProg20 j d) m s).basis q = s.basis q := by
  intro q hq
  apply run_preserves_outside
  intro used
  have seen : q ∈ (support20 j).toFinset := by
    cases back
    · exact (pack_codes20 j d).1 used
    · exact (pack_codes20 j d).2 used
  exact (watch20_disj_all j).1 q hq (List.mem_toFinset.mp seen)

def PackLegal20 (j : Fin 10) (b : BasisState) : Prop :=
  if j.val = 0 then MeasuredCodec5.legalAt (hist20 165 150) b
  else MeasuredCodec5.legalAt (hist20 (start20 j) (start20 j - 20)) b ∧
       MeasuredCodec5.legalAt (hist20 (start20 j) (start20 j - 15)) b

theorem pack_source_law20 (j : Fin 10) (d : Bool) (s : State) (m : List Bool) (ok : PackLegal20 j s.basis) :
    (run (packProg20 j d) m s).phase = s.phase ∧
    ∀ t, run (packRev20 j d) t (run (packProg20 j d) m s) = s := by
  have hj := j.isLt
  simp only [packProg20, packRev20, PackLegal20] at ok ⊢
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceIte] at ok ⊢
    obtain ⟨e1, e2⟩ := packW_eq 165 155 (by decide) (by decide) (by decide) d
    rw [e1, e2]
    exact ⟨(Rolling1588.codeEncodeAt_correct d _ (hist20_inj 165 150 (by decide) (by decide)) s m ok).1,
      fun t => Rolling1588.codeRoundtripAt d _ (hist20_inj 165 150 (by decide) (by decide)) s m t ok⟩
  · simp only [h0, ↓reduceIte] at ok ⊢
    have hs : start20 j ≤ 511 := by simp [start20]; omega
    have hdue1 : History5.packDue (start20 j - 15) = true := by
      simp only [History5.packDue, start20, decide_eq_true_eq]; omega
    have hdue2 : History5.packDue (start20 j - 10) = true := by
      simp only [History5.packDue, start20, decide_eq_true_eq]; omega
    obtain ⟨e1f, e1r⟩ := packW_eq (start20 j) (start20 j - 15) hs (by simp [start20]; omega) hdue1 d
    obtain ⟨e2f, e2r⟩ := packW_eq (start20 j) (start20 j - 10) hs (by simp [start20]; omega) hdue2 d
    have hsub1 : start20 j - 15 - 5 = start20 j - 20 := by omega
    have hsub2 : start20 j - 10 - 5 = start20 j - 15 := by omega
    rw [hsub1] at e1f e1r; rw [hsub2] at e2f e2r
    have inj1 := hist20_inj (start20 j) (start20 j - 20) hs (by simp [start20]; omega)
    have inj2 := hist20_inj (start20 j) (start20 j - 15) hs (by simp [start20]; omega)
    have hdisj : ∀ a b : Fin 10, hist20 (start20 j) (start20 j - 20) a ≠ hist20 (start20 j) (start20 j - 15) b := by
      intro a b eq
      have inv := OB5.sig_invol (start20 j) hs
      have e := congrArg (OB5.sig (start20 j)) eq
      simp only [hist20, inv, History5.historyMap, History5.historyId, base] at e
      have ha := a.isLt; have hb := b.isLt
      split at e <;> split at e <;> simp only [start20, Wire] at * <;> omega
    let mid := run (MixedWindow.packW d (start20 j) (start20 j - 15)) m s
    have hkeep2 : ∀ q : Fin 10, mid.basis (hist20 (start20 j) (start20 j - 15) q) =
        s.basis (hist20 (start20 j) (start20 j - 15) q) := by
      intro q
      apply run_preserves_outside
      rw [e1f, Rolling1588.codeEncodeAt, renameProgram_support, (Rolling1588.code_support d).1]
      intro hmem
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hmem
      have lt := Finset.mem_range.mp hw
      simp only [MeasuredCodec5.label, dif_pos lt] at heq
      exact hdisj ⟨w, lt⟩ q heq
    have ok2 : MeasuredCodec5.legalAt (hist20 (start20 j) (start20 j - 15)) mid.basis :=
      legal_congr hkeep2 ok.2
    have p1 := Rolling1588.codeEncodeAt_correct d _ inj1 s m ok.1
    have p2 := Rolling1588.codeEncodeAt_correct d _ inj2 mid
      (m.drop (measurementCount (MixedWindow.packW d (start20 j) (start20 j - 15)))) ok2
    rw [run_append, run_take]
    refine ⟨?_, fun t => ?_⟩
    · rw [e2f]; exact p2.1.trans (by simpa [mid, e1f] using p1.1)
    · rw [run_append, run_take]
      have r2 := Rolling1588.codeRoundtripAt d _ inj2 mid
        (m.drop (measurementCount (MixedWindow.packW d (start20 j) (start20 j - 15)))) t ok2
      rw [← e2f, ← e2r] at r2
      have r1 := Rolling1588.codeRoundtripAt d _ inj1 s m
        (t.drop (measurementCount (MixedWindow.unpackW d (start20 j) (start20 j - 10)))) ok.1
      rw [← e1f, ← e1r] at r1
      change run (MixedWindow.unpackW d (start20 j) (start20 j - 15)) _
        (run (MixedWindow.unpackW d (start20 j) (start20 j - 10)) t
          (run (MixedWindow.packW d (start20 j) (start20 j - 10)) _ mid)) = s
      rw [r2, r1]

private theorem moves_wires20 (ps : List (Wire × Wire)) :
    ∀ q ∈ wires (moves ps), ∃ p ∈ ps, q = p.1 ∨ q = p.2 := by
  induction ps with
  | nil => intro q h; simp [moves, wires] at h
  | cons p ps ih =>
    intro q h
    obtain ⟨a, b⟩ := p
    simp only [moves, List.flatMap_cons, wires_append, Finset.mem_union] at h
    rcases h with h | h
    · refine ⟨(a, b), List.mem_cons_self, ?_⟩
      simp [swapBits, wires, Instr.wires] at h ⊢; tauto
    · obtain ⟨p', hp', e⟩ := ih q (by simpa [moves] using h)
      exact ⟨p', List.mem_cons_of_mem _ hp', e⟩

theorem prevArch_load_cover (j : Fin 10) (d : Bool) :
    wires (archLoad20 j d) ⊆ (prevRawPortsList20 j).toFinset := by
  unfold archLoad20 prevRawPortsList20
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceIte]
    have hprog : archiveLoad150To20 d =
        placed Archive150.loadMap (ArchivePortAction.op true d) ++
        moves Archive150.loadMoves := by cases d <;> rfl
    rw [hprog, wires_append, Finset.union_subset_iff]
    constructor
    · rw [StairArchiveIntegerHook.placed, renameProgram_support]
      intro q hq
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
      have small : w < 155 := by cases d; exact Partial.load1_ports w hw; exact Partial.load0_ports w hw
      rw [List.mem_toFinset]
      have eq : Archive150.loadMap w = Archive150.rawPortsList.getD w 0 := by
        simp only [Archive150.loadMap, Archive150.rawPortsList]
        rw [List.getD_append _ _ _ _ (by simp [loadPorts150, cellsLoadP]; exact small)]
      rw [eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [Archive150.rawLength]; unfold Wire at *; omega), Option.getD_some]
      exact List.getElem_mem _
    · intro q hq
      obtain ⟨p, hp, e⟩ := moves_wires20 _ q hq
      have hm : ∀ r ∈ Archive150.loadMoves, r.1 ∈ Archive150.rawHead ∧ r.2 ∈ Archive150.rawHead := by decide +kernel
      obtain ⟨h1, h2⟩ := hm p hp
      rw [List.mem_toFinset, Archive150.raw_split]
      rcases e with rfl | rfl
      · exact List.mem_append_left _ h1
      · exact List.mem_append_left _ h2
  · simp only [h0, ↓reduceIte]
    rw [ArchiveJ20.load_program, wires_append, Finset.union_subset_iff]
    constructor
    · rw [StairArchiveIntegerHook.placed, renameProgram_support]
      intro q hq
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
      have small : w < 155 := by cases d; exact Partial.load1_ports w hw; exact Partial.load0_ports w hw
      rw [ArchiveJ20.load_map (prev20 j) ⟨w, small⟩, List.mem_toFinset, ArchiveJ20.rawPorts,
        List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [ArchiveJ20.rawLength]; omega), Option.getD_some]
      exact List.getElem_mem _
    · intro q hq
      obtain ⟨p, hp, e⟩ := moves_wires20 _ q hq
      have hm : ∀ k : Fin 10, ∀ r ∈ ArchiveJ20.loadMoves k,
          r.1 ∈ ArchiveJ20.rawHead k ∧ r.2 ∈ ArchiveJ20.rawHead k := by decide +kernel
      obtain ⟨h1, h2⟩ := hm (prev20 j) p hp
      rw [List.mem_toFinset, ArchiveJ20.raw_split]
      rcases e with rfl | rfl
      · exact List.mem_append_left _ h1
      · exact List.mem_append_left _ h2

theorem prevRaw_split (j : Fin 10) : prevRawPortsList20 j = prevRawHead20 j ++ prevScratch20 j := by
  unfold prevRawPortsList20 prevRawHead20 prevScratch20
  split_ifs
  · exact Archive150.raw_split
  · exact ArchiveJ20.raw_split (prev20 j)

theorem prevRawHead_mem (j : Fin 10) (k : Fin 157) (hk : k.val < 23) :
    prevRawPorts20 j k ∈ prevRawHead20 j := by
  unfold prevRawPorts20 prevRawHead20
  split_ifs
  · have e : Archive150.rawPorts k = Archive150.rawHead.getD k 0 := by
      rw [Archive150.rawPorts, Archive150.raw_split, List.getD_append _ _ _ _ (by simp [Archive150.rawHead, cellsLoadP]; omega)]
    rw [e, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [Archive150.rawHead, cellsLoadP]; omega), Option.getD_some]
    exact List.getElem_mem _
  · have e : ArchiveJ20.rawPorts (prev20 j) k = (ArchiveJ20.rawHead (prev20 j)).getD k 0 := by
      rw [ArchiveJ20.rawPorts, ArchiveJ20.raw_split,
        List.getD_append _ _ _ _ (by simp [ArchiveJ20.rawHead, cellsLoadP]; omega)]
    rw [e, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [ArchiveJ20.rawHead, cellsLoadP]; omega), Option.getD_some]
    exact List.getElem_mem _

theorem prevScratch_code (j : Fin 10) (k : Fin 157) (hk : 23 ≤ k.val) :
    prevRawPorts20 j k = prevCodePorts20 j ⟨k.val - 7, by omega⟩ := by
  unfold prevRawPorts20 prevCodePorts20
  split_ifs
  · have a := Archive150.raw_scratch (k := k.val - 23) (by omega)
    have b := Archive150.code_scratch (k := k.val - 23) (by omega)
    rw [show 23 + (k.val - 23) = k.val by omega] at a
    rw [show 16 + (k.val - 23) = k.val - 7 by omega] at b
    exact a.trans b.symm
  · have a := ArchiveJ20.raw_scratch (prev20 j) (k := k.val - 23) (by omega)
    have b := ArchiveJ20.code_scratch (prev20 j) (k := k.val - 23) (by omega)
    rw [show 23 + (k.val - 23) = k.val by omega] at a
    rw [show 16 + (k.val - 23) = k.val - 7 by omega] at b
    exact a.trans b.symm

theorem prevArch_load_run (j : Fin 10) (d : Bool) (row : Nat) (hr : row < 63145) (s : State) (m : List Bool)
    (ready : Frame (prevRawPorts20 j) raw row s) :
    let t := run (archLoad20 j d) m s
    t.phase = s.phase ∧ Frame (prevCodePorts20 j) (code d) row t ∧
      ∀ q, (∀ k, prevRawPorts20 j k ≠ q) → t.basis q = s.basis q := by
  simp only [archLoad20, prevRawPorts20, prevCodePorts20] at ready ⊢
  split_ifs at ready ⊢
  · exact Archive150.load_run d row hr s m ready
  · exact ArchiveJ20.load_run (prev20 j) d row hr s m ready

theorem prevArch_roundtrip (j : Fin 10) (d : Bool) (row : Nat) (hr : row < 63145) (s : State) (m n : List Bool)
    (ready : Frame (prevRawPorts20 j) raw row s) :
    run (archRestore20 j d) n (run (archLoad20 j d) m s) = s := by
  simp only [archLoad20, archRestore20, prevRawPorts20] at ready ⊢
  split_ifs at ready ⊢
  · exact Archive150.roundtrip d row hr s m n ready
  · exact ArchiveJ20.roundtrip (prev20 j) d row hr s m n ready

theorem retain_watch20 (j : Fin 10) (d : Bool) (row : Nat) (s t : State)
    (clean : ∀ k : Fin 157, 23 ≤ k.val → prevRawPorts20 j k ∈ watch20 j → s.basis (prevRawPorts20 j k) = false)
    (frame : Frame (prevCodePorts20 j) (code d) row t)
    (outside : ∀ q, (∀ k, prevRawPorts20 j k ≠ q) → t.basis q = s.basis q) :
    ∀ q ∈ watch20 j, t.basis q = s.basis q := by
  intro q h
  by_cases mem : ∃ k, prevRawPorts20 j k = q
  · obtain ⟨k, rfl⟩ := mem
    have hk : 23 ≤ k.val := by
      by_contra! bad
      exact (watch20_disj_all j).2 _ h (prevRawHead_mem j k bad)
    rw [clean k hk h, prevScratch_code j k hk, frame, archive_blank _ _ (by dsimp; omega), Nat.zero_testBit]
  · exact outside _ (fun k eq => mem ⟨k, eq⟩)

theorem admin20 (j : Fin 10) (d : Bool) (s : State) (m : List Bool) (z : SkywalkRails.State)
    (active : onRails20 j 1 z s.basis) (ok : PackLegal20 j s.basis)
    (row : Nat) (limit : row < 63145)
    (raw0 : Frame (prevRawPorts20 j) raw row (run (packProg20 j d) m s))
    (clean : ∀ k : Fin 157, 23 ≤ k.val → prevRawPorts20 j k ∈ watch20 j →
      (run (packProg20 j d) m s).basis (prevRawPorts20 j k) = false) :
    let out := run (withArchive20 j d) m s
    AdminResult20 j (fromArchive20 j d) s out ∧ Frame (prevCodePorts20 j) (code d) row out := by
  let p := run (packProg20 j d) m s
  let tape := m.drop (measurementCount (packProg20 j d))
  let a := run (archLoad20 j d) tape p
  have old := pack_source_law20 j d s m ok
  have stay := pack_retains20 j d false s m
  have arr := prevArch_load_run j d row limit p tape raw0
  have untouched := retain_watch20 j d row p a clean arr.2.1 arr.2.2
  dsimp only [withArchive20, fromArchive20]
  simp only [run_append, run_take]
  refine ⟨⟨arr.1.trans old.1, fun q h => (untouched _ h).trans (stay _ h), ?_⟩, arr.2.1⟩
  intro n
  rw [run_append, run_take]
  change run (packRev20 j d) _ (run (archRestore20 j d) _ a) = s
  rw [prevArch_roundtrip j d row limit p tape _ raw0]
  exact old.2 _

theorem window20_run (j : Fin 10) (d : Bool) (s : State) (m : List Bool) (z : SkywalkRails.State)
    (odd : (z.a + z.b) % 2 = 1) (start0 : onRails20 j 0 z s.basis)
    (legal : PackLegal20 j (run (routed20 j 0 1) m s).basis)
    (row : Nat) (limit : row < 63145)
    (frame : Frame (prevRawPorts20 j) raw row
      (run (packProg20 j d) (m.drop (measurementCount (routed20 j 0 1))) (run (routed20 j 0 1) m s)))
    (clean : ∀ k : Fin 157, 23 ≤ k.val → prevRawPorts20 j k ∈ watch20 j →
      (run (packProg20 j d) (m.drop (measurementCount (routed20 j 0 1))) (run (routed20 j 0 1) m s)).basis
        (prevRawPorts20 j k) = false) :
    let out := run (window20 j d) m s
    out.phase = s.phase ∧ onRails20 j 20 (SkywalkTrace.next^[20] z) out.basis ∧
      readCells (shape20 j) 0 20 (mappedBasis20 j out.basis) = SkywalkTrace.trace 20 z ∧
      ∀ n, run (unwind20 j d) n out = s := by
  apply body20_run _ _ _ _ _ z odd start0
  exact (admin20 j d _ _ (SkywalkTrace.next z) (route20_frame j 0 1 (by decide) z odd s m start0).2
    legal row limit frame clean).1

private theorem forwardTargets20 : ∀ g ∈ EnterProof17.forward,
    CodecBitSliceVerify.target g ≠ 4 ∧ CodecBitSliceVerify.target g < EnterProof17.width := by
  decide +kernel

theorem enterTargets20 (j : Fin 10) : ∀ g ∈ enterP20 j,
    CodecBitSliceVerify.target g ≠ EnterJ20.gate j ∧ CodecBitSliceVerify.target g ∈ EnterJ20.ports j := by
  intro g hg
  rw [EnterJ20.emitted j, renameProgram, List.mem_map] at hg
  obtain ⟨g0, h0, rfl⟩ := hg
  have t : CodecBitSliceVerify.target (renameInstr (EnterJ20.map j) g0) =
      EnterJ20.map j (CodecBitSliceVerify.target g0) := by cases g0 <;> rfl
  obtain ⟨n4, lt⟩ := forwardTargets20 g0 h0
  rw [t]
  refine ⟨fun e => n4 ?_, ?_⟩
  · have same := EnterJ20.inc j ⟨_, lt⟩ ⟨4, by decide⟩ (e.trans (rfl : EnterJ20.gate j = EnterJ20.map j 4))
    exact congrArg Fin.val same
  · rw [EnterJ20.map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [EnterJ20.ports_length]; exact lt), Option.getD_some]
    exact List.getElem_mem _

theorem enter20_readonly (j : Fin 10) {q : Wire} (h : q ∉ EnterJ20.ports j ∨ q = EnterJ20.gate j) :
    ∀ g ∈ enterP20 j, CodecBitSliceVerify.target g ≠ q := by
  intro g hg eq
  obtain ⟨ng, mp⟩ := enterTargets20 j g hg
  rcases h with h | h
  · exact h (eq ▸ mp)
  · exact ng (eq.trans h)

private theorem heads20_all : ∀ j : Fin 10,
    (∀ q ∈ prevRawHead20 j, FirstFree20 j (windowNet20 j q) ∧
      (q ∉ EnterJ20.ports j ∨ q = EnterJ20.gate j) ∧ q ∉ support20 j) ∧
    (j.val = 0 →
      (∀ r : Fin 5, hist20 165 150 ⟨2 * r.val, by omega⟩ =
          windowNet MixedWindow.j7 (IntegerPacket.ports (Shadow7.shape MixedWindow.j7) r).a0 ∧
        hist20 165 150 ⟨2 * r.val + 1, by omega⟩ =
          windowNet MixedWindow.j7 (IntegerPacket.ports (Shadow7.shape MixedWindow.j7) r).history) ∧
      (∀ i : Fin 10, FirstFree20 j (windowNet20 j (hist20 165 150 i)) ∧ hist20 165 150 i ∉ EnterJ20.ports j) ∧
      (∀ k : Fin 20, Archive150.rawPorts ⟨k, by omega⟩ = nativeRawPort MixedWindow.j7 k)) ∧
    (0 < j.val →
      (∀ r : Fin 5, hist20 (start20 j) (start20 j - 20) ⟨2 * r.val, by omega⟩ =
          windowNet20 (prev20 j) (IntegerPacket.ports (shape20 (prev20 j)) r).a0 ∧
        hist20 (start20 j) (start20 j - 20) ⟨2 * r.val + 1, by omega⟩ =
          windowNet20 (prev20 j) (IntegerPacket.ports (shape20 (prev20 j)) r).history) ∧
      (∀ r : Fin 5, hist20 (start20 j) (start20 j - 15) ⟨2 * r.val, by omega⟩ =
          windowNet20 (prev20 j) (IntegerPacket.ports (shape20 (prev20 j)) (r.val + 5)).a0 ∧
        hist20 (start20 j) (start20 j - 15) ⟨2 * r.val + 1, by omega⟩ =
          windowNet20 (prev20 j) (IntegerPacket.ports (shape20 (prev20 j)) (r.val + 5)).history) ∧
      (∀ i : Fin 10, FirstFree20 j (windowNet20 j (hist20 (start20 j) (start20 j - 20) i)) ∧
        hist20 (start20 j) (start20 j - 20) i ∉ EnterJ20.ports j) ∧
      (∀ i : Fin 10, FirstFree20 j (windowNet20 j (hist20 (start20 j) (start20 j - 15) i)) ∧
        hist20 (start20 j) (start20 j - 15) i ∉ EnterJ20.ports j) ∧
      (∀ k : Fin 20, ArchiveJ20.rawPorts (prev20 j) ⟨k, by omega⟩ = nativeRawPort20 (prev20 j) k)) := by
  decide +kernel

theorem bank_kept20 (j : Fin 10) (d : Bool) (s : State) (e t p : List Bool)
    (z : SkywalkRails.State) (odd : (z.a + z.b) % 2 = 1)
    (active : onRails20 j 0 z (run (enterP20 j) e s).basis) :
    let now := run (packProg20 j d) p (run (routed20 j 0 1) t (run (enterP20 j) e s))
    ∀ i : Fin 23, now.basis (prevRawPorts20 j ⟨i, by omega⟩) = s.basis (prevRawPorts20 j ⟨i, by omega⟩) := by
  dsimp only
  intro i
  obtain ⟨f, no, sup⟩ := (heads20_all j).1 _ (prevRawHead_mem j ⟨i, by omega⟩ i.isLt)
  exact (run_preserves_outside _ _ _ _ (fun h => sup (List.mem_toFinset.mp ((pack_codes20 j d).1 h)))).trans
    ((first_preserves20 j _ odd _ t active _ (firstFree20 j f)).trans
      (preserve_readonly _ _ (enter20_readonly j no) s e))

/-- Unified previous-block archive facts (15-tick `j7` for `j = 0`, 20-tick `prev20 j` for `j > 0`). -/
def PrevPast20 (j : Fin 10) (past : SkywalkNat.State) (pg ps cross : Bool) (s : State) : Prop :=
  if j.val = 0 then
    PastFacts MixedWindow.j7 Archive150.rawPorts (Shadow7.sbP 150) past pg ps cross s
  else
    PastFacts20 (prev20 j) (ArchiveJ20.rawPorts (prev20 j)) past pg ps cross s

def PrevSmall20 (j : Fin 10) (past : SkywalkNat.State) : Prop :=
  if j.val = 0 then Shadow7.SmallIfFar (Shadow7.sbP 150) 15 past
  else Shadow7.SmallIfFar (sbP20 (start20 (prev20 j))) 20 past

def PrevRowTruth20 (j : Fin 10) (past : SkywalkNat.State) (pg ps : Bool) (row : Nat) : Prop :=
  if j.val = 0 then RowTruth past pg ps row
  else RowTruth20 past pg ps row

theorem admits20 (j : Fin 10) (d : Bool) (before : State) (et first pack : List Bool)
    (nowZ : SkywalkRails.State) (parity : (nowZ.a + nowZ.b) % 2 = 1)
    (ready : onRails20 j 0 nowZ (run (enterP20 j) et before).basis)
    (scratch : ∀ k : Fin 157, 23 ≤ k.val →
      (run (packProg20 j d) pack (run (routed20 j 0 1) first (run (enterP20 j) et before))).basis
        (prevRawPorts20 j k) = false)
    (past : SkywalkNat.State) (pg ps cross : Bool) (odd : past.v % 2 = 1)
    (small : PrevSmall20 j past) (prior : PrevPast20 j past pg ps cross before) :
    let src := run (routed20 j 0 1) first (run (enterP20 j) et before)
    let out := run (packProg20 j d) pack src
    PackLegal20 j src.basis ∧
    ∃ row < 63145, PrevRowTruth20 j past pg ps row ∧ Frame (prevRawPorts20 j) raw row out := by
  dsimp only
  have bk := bank_kept20 j d before et first pack nowZ parity ready
  simp only [PackLegal20, PrevSmall20, PrevPast20, PrevRowTruth20, prevRawPorts20] at small prior bk scratch ⊢
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceIte] at small prior bk scratch ⊢
    obtain ⟨hcells, hfree, hchron⟩ := (heads20_all j).2.1 h0
    have hleg : MeasuredCodec5.legalAt (hist20 165 150) (run (routed20 j 0 1) first (run (enterP20 j) et before)).basis := by
      apply (MeasuredCodec5.legalAt_iff _ _).mpr
      intro i
      obtain ⟨f1, no1⟩ := hfree ⟨2 * i.val, by omega⟩
      obtain ⟨f2, no2⟩ := hfree ⟨2 * i.val + 1, by omega⟩
      have k1 := (first_preserves20 j _ parity _ first ready _ (firstFree20 j f1)).trans
        (run_preserves_outside _ _ _ _ (EnterJ20.notWire j no1))
      have k2 := (first_preserves20 j _ parity _ first ready _ (firstFree20 j f2)).trans
        (run_preserves_outside _ _ _ _ (EnterJ20.notWire j no2))
      rw [k1, k2, (hcells i).1, (hcells i).2]
      have legal15 : StairArchiveRaw.legal (readCells (Shadow7.shape MixedWindow.j7) 0 15
          (mappedBasis MixedWindow.j7 before.basis)) := by
        rw [Shadow7.readCells_eq, show readCells (StairPacket.shape MixedWindow.j7) 0 15 _ =
            StairPacket.physicalCells MixedWindow.j7 before from rfl, prior.records]
        exact legal_signed 15 past pg ps (by omega) odd
      have good := legal15 _ (member_cell (Shadow7.shape MixedWindow.j7) 15 0 i _ (by have := i.isLt; omega))
      apply not_both; simpa only [Nat.zero_add, cell, mappedBasis] using good
    let cells := Shadow7.physicalCells MixedWindow.j7 before
    let f := decide (Shadow.far (Shadow7.sbP 150) 15 past)
    let u := f && afterFlags (decide (past.v < past.u)) (cells.take 5)
    let c := f && cross
    let data := rawBit (read (cells.drop 5)) f u c
    obtain ⟨row, lim, matchRow⟩ := interrupted_row_shadow7 (Shadow7.sbP 150) past small odd pg ps cross _
      ((Shadow7.physicalCells_eq MixedWindow.j7 before).trans (prior.records.trans (true_records_shadow7 _ _ small odd _ _).symm))
    have hrec : ∀ i : Fin 157, i.val < 23 →
        (run (packProg20 j d) pack (run (routed20 j 0 1) first (run (enterP20 j) et before))).basis
          (Archive150.rawPorts i) = data i := by
      intro k hk
      by_cases y : k.val < 20
      · refine (bk ⟨k, hk⟩).trans ?_
        rw [hchron ⟨k, y⟩]
        exact (Shadow7.native_raw_read MixedWindow.j7 before k y).trans (by simp [data, cells, Shadow7.physicalCells, rawBit, y])
      · have eq : k = 20 ∨ k = 21 ∨ k = 22 := by omega
        rcases eq with rfl | rfl | rfl
        · exact (bk 20).trans prior.far
        · exact (bk 21).trans (by simpa [u, cells, Shadow7.physicalCells_eq] using prior.suffix)
        · exact (bk 22).trans prior.crossed
    have fr := starting_frame Archive150.rawPorts _ row data matchRow hrec scratch
    have rt := row_truth MixedWindow.j7 Archive150.rawPorts hchron row past pg ps before _ prior.records bk fr
    exact ⟨hleg, row, lim, rt, fr⟩
  · simp only [h0, ↓reduceIte] at small prior bk scratch ⊢
    obtain ⟨hc1, hc2, hf1, hf2, hchron⟩ := (heads20_all j).2.2 (by omega)
    have legal20 : StairArchiveRaw.legal (physicalCells20 (prev20 j) before) := by
      rw [prior.records]; exact legal_signed 20 past pg ps (by omega) odd
    have mkLeg : ∀ (t off : Nat) (hoff : off + 5 ≤ 20)
        (hc : ∀ r : Fin 5, hist20 (start20 j) t ⟨2 * r.val, by omega⟩ =
            windowNet20 (prev20 j) (IntegerPacket.ports (shape20 (prev20 j)) (r.val + off)).a0 ∧
          hist20 (start20 j) t ⟨2 * r.val + 1, by omega⟩ =
            windowNet20 (prev20 j) (IntegerPacket.ports (shape20 (prev20 j)) (r.val + off)).history)
        (hf : ∀ i : Fin 10, FirstFree20 j (windowNet20 j (hist20 (start20 j) t i)) ∧
          hist20 (start20 j) t i ∉ EnterJ20.ports j),
        MeasuredCodec5.legalAt (hist20 (start20 j) t)
          (run (routed20 j 0 1) first (run (enterP20 j) et before)).basis := by
      intro t off hoff hc hf
      apply (MeasuredCodec5.legalAt_iff _ _).mpr
      intro i
      obtain ⟨f1, no1⟩ := hf ⟨2 * i.val, by omega⟩
      obtain ⟨f2, no2⟩ := hf ⟨2 * i.val + 1, by omega⟩
      have k1 := (first_preserves20 j _ parity _ first ready _ (firstFree20 j f1)).trans
        (run_preserves_outside _ _ _ _ (EnterJ20.notWire j no1))
      have k2 := (first_preserves20 j _ parity _ first ready _ (firstFree20 j f2)).trans
        (run_preserves_outside _ _ _ _ (EnterJ20.notWire j no2))
      rw [k1, k2, (hc i).1, (hc i).2]
      have good := legal20 _ (member_cell (shape20 (prev20 j)) 20 0 (i.val + off) _ (by have := i.isLt; omega))
      apply not_both; simpa only [Nat.zero_add, cell, mappedBasis20] using good
    have hleg1 := mkLeg (start20 j - 20) 0 (by decide) (by simpa using hc1) hf1
    have hleg2 := mkLeg (start20 j - 15) 5 (by decide) hc2 hf2
    let cells := physicalCells20 (prev20 j) before
    let f := decide (Shadow.far (sbP20 (start20 (prev20 j))) 20 past)
    let u := f && afterFlags (decide (past.v < past.u)) (cells.take 10)
    let c := f && cross
    let data := rawBit (read (cells.drop 10)) f u c
    obtain ⟨row, lim, matchRow⟩ := interrupted_row20 (sbP20 (start20 (prev20 j))) past small odd pg ps cross _
      (prior.records.trans (true_records20 _ _ small odd _ _).symm)
    have hrec : ∀ i : Fin 157, i.val < 23 →
        (run (packProg20 j d) pack (run (routed20 j 0 1) first (run (enterP20 j) et before))).basis
          (ArchiveJ20.rawPorts (prev20 j) i) = data i := by
      intro k hk
      by_cases y : k.val < 20
      · refine (bk ⟨k, hk⟩).trans ?_
        rw [hchron ⟨k, y⟩]
        exact (native_raw_read20 (prev20 j) before k y).trans (by simp [data, cells, rawBit, y])
      · have eq : k = 20 ∨ k = 21 ∨ k = 22 := by omega
        rcases eq with rfl | rfl | rfl
        · exact (bk 20).trans prior.far
        · exact (bk 21).trans prior.suffix
        · exact (bk 22).trans prior.crossed
    have fr := starting_frame (ArchiveJ20.rawPorts (prev20 j)) _ row data matchRow hrec scratch
    have rt := row_truth20 (prev20 j) (ArchiveJ20.rawPorts (prev20 j)) hchron row past pg ps before _ prior.records bk fr
    exact ⟨⟨hleg1, hleg2⟩, row, lim, rt, fr⟩

theorem next_window20 (j : Fin 10) (d : Bool) (raw s : State) (m : List Bool)
    (z : SkywalkNat.State) (G S : Bool) (odd : z.v % 2 = 1)
    (small : Shadow7.SmallIfFar (sbP20 (start20 j)) 20 z)
    (cut : PackedCut (EnterJ20.lowerPairs j) (EnterJ20.upperPairs j) (EnterJ20.gate j) (EnterJ20.flagN j)
      (EnterJ20.flagF j) (EnterJ20.flagU j) (PortalValues.negative S z.u)
      (decide (Shadow.far (sbP20 (start20 j)) 20 z))
      (decide (Shadow.far (sbP20 (start20 j)) 20 z ∧ 2 ^ sbP20 (start20 j) ≤ z.u))
      (pullState (EnterJ20.pull j) raw) (eraseSites (EnterJ20.pending j) s))
    (input : SkywalkIntegerInput (EnterJ20.lay j) (encode G S z.u z.v).a (encode G S z.u z.v).b G raw.basis)
    (hist : ∀ r : Fin 20, raw.basis (EnterJ20.pull j (windowNet20 j (IntegerPacket.ports (shape20 j) r).history)) = false)
    (scratch : ∀ k : Fin 157, 23 ≤ k.val →
      let pre := run (enterP20 j) m s
      let tape := m.drop (measurementCount (enterP20 j))
      (run (packProg20 j d) (tape.drop (measurementCount (routed20 j 0 1))) (run (routed20 j 0 1) tape pre)).basis
        (prevRawPorts20 j k) = false)
    (past : SkywalkNat.State) (pg ps cross : Bool) (po : past.v % 2 = 1)
    (pm : PrevSmall20 j past) (prior : PrevPast20 j past pg ps cross s) :
    let out := run (nextWindow20 j d) m s
    let T := Shadow.reduced (sbP20 (start20 j)) 20 z
    out.phase = s.phase ∧ onRails20 j 20 (SkywalkTrace.next^[20] (encode G S T.u T.v)) out.basis ∧
      readCells (shape20 j) 0 20 (mappedBasis20 j out.basis) = SkywalkTrace.trace 20 (encode G S z.u z.v) ∧
      ∀ t, run (nextUnwind20 j d) t out = s := by
  let pre := run (enterP20 j) m s
  let tape := m.drop (measurementCount (enterP20 j))
  let T := Shadow.reduced (sbP20 (start20 j)) 20 z
  let Z := encode G S T.u T.v
  have to' : T.v % 2 = 1 := shadow_odd20 (sbP20 (start20 j)) z small odd
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum G S _ _ (by omega)
  have ready := EnterJ20.ready_pending_at j raw s z G S m small cut input hist
  obtain ⟨legal, row, limit, _, frame⟩ := admits20 j d s m tape (tape.drop (measurementCount (routed20 j 0 1)))
    Z parity ready.2.1 scratch past pg ps cross po pm prior
  have all := window20_run j d pre tape Z parity ready.2.1 legal row limit frame (fun k hk _ => scratch k hk)
  dsimp only [nextWindow20, nextUnwind20]
  simp only [run_append, run_take]
  refine ⟨all.1.trans ready.1, all.2.1, all.2.2.1.trans (true_records20 (sbP20 (start20 j)) z small odd G S), ?_⟩
  intro n
  rw [all.2.2.2 n]
  exact EnterJ20.return_pending j raw s z G S small cut input m _

/-! Protected sites, receipt, cleared holes, tail, top, parked, upper, scratch, and origin agreement. -/

def protectedSites20 (j : Fin 10) : List Wire :=
  [EnterJ20.flagN j, EnterJ20.flagF j, EnterJ20.flagU j] ++ EnterJ20.saved j

theorem admin_cover20 (j : Fin 10) (d : Bool) :
    wires (withArchive20 j d) ⊆ (support20 j ++ prevRawPortsList20 j).toFinset := by
  rw [withArchive20, wires_append, List.toFinset_append]
  exact Finset.union_subset_union (pack_codes20 j d).1 (prevArch_load_cover j d)

private theorem protected_band20 (j : Fin 10) : ∀ q ∈ protectedSites20 j,
    (EnterJ20.h20 j + 1574 ≤ q ∧ q ≤ EnterJ20.h20 j + 1579) ∨
    (EnterJ20.h20 j + 804 ≤ q ∧ q + 3 < EnterJ20.h20 j + 804 + wpP20 (start20 j)) := by
  intro q hq
  rw [protectedSites20, List.mem_append] at hq
  rcases hq with hq | hq
  · simp only [EnterJ20.flagN, EnterJ20.flagF, EnterJ20.flagU, List.mem_cons, List.not_mem_nil, or_false] at hq
    simp only [Wire] at *; omega
  · rw [EnterJ20.saved, List.mem_append] at hq
    rcases hq with hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; simp only [Wire] at *; omega
    · simp only [EnterJ20.upperTail, List.map_map, List.mem_map, List.mem_range, Function.comp] at hq
      obtain ⟨i, hi, rfl⟩ := hq; simp only [Wire] at *; omega

private theorem free_native20 (j : Fin 10) : ∀ q ∈ protectedSites20 j, ¬ MayTouch20 j (windowNet20 j q) := by
  intro q hq
  have b := protected_band20 j q hq
  have f := EnterJ20.frame j
  have fix : windowNet20 j q = q := by
    simp only [windowNet20, OB5.sig, EnterJ20.h20] at *
    split <;> (simp only [Wire] at *; try omega)
  rw [fix]; unfold MayTouch20
  simp only [shape20, smallBits20, EnterJ20.h20] at *
  simp only [Wire] at *; omega

private theorem adminBand20_all : ∀ j : Fin 10, ∀ q ∈ prevRawHead20 j ++ support20 j,
    q < EnterJ20.h20 j + 804 ∨
    (EnterJ20.h20 j + 801 + wpP20 (start20 j) ≤ q ∧ q < EnterJ20.h20 j + 1574) ∨
    EnterJ20.h20 j + 1579 < q := by
  decide +kernel

private theorem prevScratch20_bounds (j : Fin 10) {q : Wire} (hq : q ∈ prevScratch20 j) :
    1556 ≤ q ∧ q < 1700 ∧ (q < e0P20 (start20 j) ∨ e0P20 (start20 j) + 10 ≤ q) := by
  unfold prevScratch20 at hq
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceIte, Archive150.scratch, List.mem_map, List.mem_range] at hq
    obtain ⟨k, hk, rfl⟩ := hq
    have he : start20 j = 165 := by simp [start20, h0]
    rw [he]
    unfold archScratch150 e0P20 sbP20; split_ifs <;> (unfold Wire; omega)
  · simp only [h0, ↓reduceIte, ArchiveJ20.scratch, List.mem_map, List.mem_range] at hq
    obtain ⟨k, hk, rfl⟩ := hq
    have heq : nextE0_20 (start20 (prev20 j)) = e0P20 (start20 j) := by
      have hj := j.isLt
      have hpv : (prev20 j).val = j.val - 1 := rfl
      unfold nextE0_20 start20; rw [hpv, if_pos (by omega)]; congr 1; omega
    have hg := geom20_facts j
    unfold archScratch20; dsimp only; rw [heq]; split_ifs <;> (unfold Wire; omega)

private theorem free_admin20 (j : Fin 10) : ∀ q ∈ protectedSites20 j, q ∉ support20 j ++ prevRawPortsList20 j := by
  intro q hq hm
  have b := protected_band20 j q hq
  have f := EnterJ20.frame j
  have he0 : e0P20 (start20 j) = EnterJ20.h20 j + 1574 := by unfold e0P20 EnterJ20.h20; omega
  rw [prevRaw_split, List.mem_append, List.mem_append] at hm
  rcases hm with hm | hm | hm
  · have := adminBand20_all j q (List.mem_append_right _ hm); simp only [Wire] at *; omega
  · have := adminBand20_all j q (List.mem_append_left _ hm); simp only [Wire] at *; omega
  · have sb := prevScratch20_bounds j hm; rw [he0] at sb; simp only [Wire] at *; omega

theorem keeps_stored20 (j : Fin 10) (d : Bool) (s : State) (m : List Bool) (q : Wire)
    (hq : q ∈ protectedSites20 j) : (run (body20 j (withArchive20 j d)) m s).basis q = s.basis q :=
  body20_cover j (withArchive20 j d) (protectedSites20 j) (support20 j ++ prevRawPortsList20 j)
    (free_native20 j) (free_admin20 j) (admin_cover20 j d) s m q hq

theorem saved_with_pending20 (j : Fin 10) (d : Bool) (raw cut : State)
    (z : SkywalkNat.State) (G S : Bool) (head ticks : List Bool)
    (small : Shadow7.SmallIfFar (sbP20 (start20 j)) 20 z)
    (packed : PackedCut (EnterJ20.lowerPairs j) (EnterJ20.upperPairs j) (EnterJ20.gate j) (EnterJ20.flagN j)
      (EnterJ20.flagF j) (EnterJ20.flagU j) (PortalValues.negative S z.u)
      (decide (Shadow.far (sbP20 (start20 j)) 20 z))
      (decide (Shadow.far (sbP20 (start20 j)) 20 z ∧ 2 ^ sbP20 (start20 j) ≤ z.u))
      (pullState (EnterJ20.pull j) raw) (eraseSites (EnterJ20.pending j) cut))
    (input : SkywalkIntegerInput (EnterJ20.lay j) (encode G S z.u z.v).a (encode G S z.u z.v).b G raw.basis) :
    let out := run (body20 j (withArchive20 j d)) ticks (run (enterP20 j) head cut)
    regValue (EnterJ20.saved j) out.basis =
      (if Shadow.far (sbP20 (start20 j)) 20 z then Shadow.high (sbP20 (start20 j)) 20 z else 0) ∧
      out.basis (EnterJ20.flagN j) = false ∧
      out.basis (EnterJ20.flagF j) = decide (Shadow.far (sbP20 (start20 j)) 20 z) ∧
      out.basis (EnterJ20.flagU j) = decide (Shadow.far (sbP20 (start20 j)) 20 z ∧ 2 ^ sbP20 (start20 j) ≤ z.u) := by
  have f := EnterJ20.frame j
  have hpend : ∀ q ∈ protectedSites20 j, q ∉ EnterJ20.pending j := by
    intro q hq hp
    have b := protected_band20 j q hq
    simp only [EnterJ20.pending, List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [Wire] at *; omega
  have high := EnterJ20.high_from_cut j raw (eraseSites (EnterJ20.pending j) cut) z G S head small packed input
  have body0 := EnterJ20.from_full j raw (eraseSites (EnterJ20.pending j) cut) z G S head small packed input
  have tags := (EnterProof17.actual_tags (EnterJ20.ports j) _ (sbP20 (start20 j)) 20 z G S body0.2.1).2
  have obs := keep_values (EnterJ20.flagN j) (EnterJ20.flagF j) (EnterJ20.flagU j) (EnterJ20.saved j)
    _ (run (body20 j (withArchive20 j d)) ticks (run (enterP20 j) head (eraseSites (EnterJ20.pending j) cut)))
    _ _ _ (keeps_stored20 j d _ ticks) high tags.1 tags.2.1 tags.2.2
  have eq := masked_body (enterP20 j) (body20 j (withArchive20 j d)) (protectedSites20 j) (EnterJ20.pending j)
    cut head ticks (EnterJ20.avoid_enter j) hpend (fun s => keeps_stored20 j d s ticks)
  exact keep_values (EnterJ20.flagN j) (EnterJ20.flagF j) (EnterJ20.flagU j) (EnterJ20.saved j) _ _ _ _ _ eq
    obs.1 obs.2.1 obs.2.2.1 obs.2.2.2

private theorem codesOld20_all : ∀ j : Fin 10,
    (∀ i : Fin 16, oldRange (start20 j + 1) (windowNet20 j (prevCodePorts20 j ⟨i.val, by omega⟩))) ∧
    (∀ k : Fin 3, prevCodePorts20 j ⟨154 + k.val, by omega⟩ = e0P20 (start20 j) + 6 + k.val ∧
      ¬ MayTouch20 j (windowNet20 j (e0P20 (start20 j) + 6 + k.val))) := by
  decide +kernel

theorem archive_result20 (j : Fin 10) (d : Bool) (row : Nat) (lim : row < 63145) (s : State) (m : List Bool)
    (raw0 : Frame (prevRawPorts20 j) raw row (run (packProg20 j d) m s)) :
    Frame (prevCodePorts20 j) (code d) row (run (withArchive20 j d) m s) :=
  from_append (prop := Frame (prevCodePorts20 j) (code d) row)
    (prevArch_load_run j d row lim _ (m.drop (measurementCount (packProg20 j d))) raw0).2.1

theorem real_receipt20 (j : Fin 10) (d : Bool) (raw s : State) (m : List Bool)
    (z : SkywalkNat.State) (G S : Bool) (odd : z.v % 2 = 1)
    (small : Shadow7.SmallIfFar (sbP20 (start20 j)) 20 z)
    (cut : PackedCut (EnterJ20.lowerPairs j) (EnterJ20.upperPairs j) (EnterJ20.gate j) (EnterJ20.flagN j)
      (EnterJ20.flagF j) (EnterJ20.flagU j) (PortalValues.negative S z.u)
      (decide (Shadow.far (sbP20 (start20 j)) 20 z))
      (decide (Shadow.far (sbP20 (start20 j)) 20 z ∧ 2 ^ sbP20 (start20 j) ≤ z.u))
      (pullState (EnterJ20.pull j) raw) (eraseSites (EnterJ20.pending j) s))
    (input : SkywalkIntegerInput (EnterJ20.lay j) (encode G S z.u z.v).a (encode G S z.u z.v).b G raw.basis)
    (hist : ∀ r : Fin 20, raw.basis (EnterJ20.pull j (windowNet20 j (IntegerPacket.ports (shape20 j) r).history)) = false)
    (scratch : ∀ k : Fin 157, 23 ≤ k.val →
      let pre := run (enterP20 j) m s
      let tape := m.drop (measurementCount (enterP20 j))
      (run (packProg20 j d) (tape.drop (measurementCount (routed20 j 0 1))) (run (routed20 j 0 1) tape pre)).basis
        (prevRawPorts20 j k) = false)
    (past : SkywalkNat.State) (pg ps cross : Bool) (po : past.v % 2 = 1)
    (pm : PrevSmall20 j past) (prior : PrevPast20 j past pg ps cross s) :
    let out := run (nextWindow20 j d) m s
    ∃ row < 63145, PrevRowTruth20 j past pg ps row ∧ Kept (prevCodePorts20 j) d row out ∧
      ∀ k : Fin 3, out.basis (e0P20 (start20 j) + 6 + k.val) = false := by
  let pre := run (enterP20 j) m s
  let tape := m.drop (measurementCount (enterP20 j))
  let T := Shadow.reduced (sbP20 (start20 j)) 20 z
  let Z := encode G S T.u T.v
  have to' : T.v % 2 = 1 := shadow_odd20 (sbP20 (start20 j)) z small odd
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum G S _ _ (by omega)
  have ready := EnterJ20.ready_pending_at j raw s z G S m small cut input hist
  obtain ⟨_, row, limit, truth, frame⟩ := admits20 j d s m tape (tape.drop (measurementCount (routed20 j 0 1)))
    Z parity ready.2.1 scratch past pg ps cross po pm prior
  have final := archive_result20 j d row limit _ _ frame
  dsimp only [nextWindow20, window20]
  simp only [run_append, run_take]
  refine ⟨row, limit, truth, body20_keeps j (withArchive20 j d) (prevCodePorts20 j) d row pre tape
    (fun i => old_clear20 (by decide) ((codesOld20_all j).1 i)) final, fun k => ?_⟩
  have phys := (codesOld20_all j).2 k
  exact after_encoded20 j (withArchive20 j d) (prevCodePorts20 j) d row pre tape final
    ⟨154 + k.val, by omega⟩ (by dsimp; omega) _ phys.1 phys.2

def fourHoles20 (j : Fin 10) : List Wire := (prevCodeTail20 j).take 4

private theorem fourHoles20_ok : ∀ j : Fin 10,
    (fourHoles20 j).all (fun w => decide (¬ MayTouch20 j (windowNet20 j w))) = true ∧
    ∀ c : Fin 4, prevCodePorts20 j ⟨150 + c.val, by omega⟩ = (fourHoles20 j).getD c.val 0 := by
  decide +kernel

theorem cleared_holes20 (j : Fin 10) (d : Bool) (raw s : State) (m : List Bool)
    (z : SkywalkNat.State) (G S : Bool) (odd : z.v % 2 = 1)
    (small : Shadow7.SmallIfFar (sbP20 (start20 j)) 20 z)
    (cut : PackedCut (EnterJ20.lowerPairs j) (EnterJ20.upperPairs j) (EnterJ20.gate j) (EnterJ20.flagN j)
      (EnterJ20.flagF j) (EnterJ20.flagU j) (PortalValues.negative S z.u)
      (decide (Shadow.far (sbP20 (start20 j)) 20 z))
      (decide (Shadow.far (sbP20 (start20 j)) 20 z ∧ 2 ^ sbP20 (start20 j) ≤ z.u))
      (pullState (EnterJ20.pull j) raw) (eraseSites (EnterJ20.pending j) s))
    (input : SkywalkIntegerInput (EnterJ20.lay j) (encode G S z.u z.v).a (encode G S z.u z.v).b G raw.basis)
    (hist : ∀ r : Fin 20, raw.basis (EnterJ20.pull j (windowNet20 j (IntegerPacket.ports (shape20 j) r).history)) = false)
    (scratch : ∀ k : Fin 157, 23 ≤ k.val →
      let pre := run (enterP20 j) m s
      let tape := m.drop (measurementCount (enterP20 j))
      (run (packProg20 j d) (tape.drop (measurementCount (routed20 j 0 1))) (run (routed20 j 0 1) tape pre)).basis
        (prevRawPorts20 j k) = false)
    (past : SkywalkNat.State) (pg ps cross : Bool) (po : past.v % 2 = 1)
    (pm : PrevSmall20 j past) (prior : PrevPast20 j past pg ps cross s) :
    ∀ q ∈ fourHoles20 j, (run (nextWindow20 j d) m s).basis q = false := by
  let pre := run (enterP20 j) m s
  let tape := m.drop (measurementCount (enterP20 j))
  let T := Shadow.reduced (sbP20 (start20 j)) 20 z
  let Z := encode G S T.u T.v
  have to' : T.v % 2 = 1 := shadow_odd20 (sbP20 (start20 j)) z small odd
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum G S _ _ (by omega)
  have ready := EnterJ20.ready_pending_at j raw s z G S m small cut input hist
  obtain ⟨_, row, limit, _, frame⟩ := admits20 j d s m tape (tape.drop (measurementCount (routed20 j 0 1)))
    Z parity ready.2.1 scratch past pg ps cross po pm prior
  have final := archive_result20 j d row limit _ _ frame
  intro q hq
  have hlen : (fourHoles20 j).length = 4 := by
    unfold fourHoles20 prevCodeTail20; split_ifs <;> rfl
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hq
  have hc4 : c < 4 := hlen ▸ hc
  have hslot : prevCodePorts20 j ⟨150 + c, by omega⟩ = (fourHoles20 j)[c] := by
    have h2 := (fourHoles20_ok j).2 ⟨c, hc4⟩
    rw [List.getD_eq_getElem _ _ hc] at h2
    exact h2
  have hfree := of_decide_eq_true (List.all_eq_true.mp (fourHoles20_ok j).1 _ (List.getElem_mem hc))
  rw [nextWindow20, run_append, run_take]
  exact after_encoded20 j (withArchive20 j d) (prevCodePorts20 j) d row pre tape final
    ⟨150 + c, by omega⟩ (by dsimp; omega) _ hslot hfree

def tailTemps20 (j : Fin 10) : List Wire :=
  List.range' (e0P20 (start20 j) + 9) (min 1813 (2050 - start20 j) - (e0P20 (start20 j) + 9))

private theorem tailHead20_all : ∀ j : Fin 10, ∀ q ∈ prevRawHead20 j ++ support20 j,
    (q < e0P20 (start20 j) + 9 ∨ 2050 ≤ q + start20 j) ∧
    q ≠ e0P20 (start20 j) - 1 ∧ q ≠ EnterJ20.parked j ∧
    (q < a0P20 (start20 j) + 21 ∨ 1043 < q) := by
  decide +kernel

private theorem tailHead20_two : ∀ j : Fin 10, ∀ q ∈ prevRawHead20 j ++ support20 j,
    q ≠ e0P20 (start20 j) - 2 := by
  decide +kernel

private theorem prevScratch20_code (j : Fin 10) {q : Wire} (hq : q ∈ prevScratch20 j) :
    ∃ k : Fin 134, prevCodePorts20 j ⟨16 + k.val, by omega⟩ = q := by
  simp only [prevScratch20, prevCodePorts20] at hq ⊢
  split_ifs at hq ⊢
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hk' := List.mem_range.mp hk
    exact ⟨⟨k, hk'⟩, Archive150.code_scratch hk'⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hk' := List.mem_range.mp hk
    exact ⟨⟨k, hk'⟩, ArchiveJ20.code_scratch (prev20 j) hk'⟩

theorem tail_clean20 (j : Fin 10) (d : Bool) (x p : Nat) (raw s : State)
    (domain : Domain (start20 j) x p raw) (a b : List Bool) (neg far long : Bool)
    (cut : PackedCut (EnterJ20.lowerPairs j) (EnterJ20.upperPairs j) (EnterJ20.gate j) (EnterJ20.flagN j)
      (EnterJ20.flagF j) (EnterJ20.flagU j) neg far long
      (pullState (EnterJ20.pull j) raw) (eraseSites (EnterJ20.pending j) s))
    (row : Nat)
    (frame : Frame (prevCodePorts20 j) (code d) row
      (run (withArchive20 j d) (b.drop (measurementCount (routed20 j 0 1)))
        (run (routed20 j 0 1) b (run (enterP20 j) a s)))) :
    ∀ q ∈ tailTemps20 j, (run (body20 j (withArchive20 j d)) b (run (enterP20 j) a s)).basis q = false := by
  intro q hq
  have t : e0P20 (start20 j) + 9 ≤ q ∧ q ≤ 1812 ∧ q + start20 j ≤ 2049 := by
    simp only [tailTemps20, List.mem_range'_1] at hq; simp only [Wire] at *; omega
  have f := EnterJ20.frame j
  have wn : windowNet20 j q = q := sig_tail20 j q (by omega) t.2.2 (start20 j + 19) le_rfl
  have same : EnterJ20.pull j q = q := sig_tail20 j q (by omega) t.2.2 (start20 j - 1) (by omega)
  have touch : ¬ MayTouch20 j q := by
    unfold MayTouch20; simp only [shape20, smallBits20, e0P20, Wire] at *; omega
  by_cases sc : q ∈ prevScratch20 j
  · obtain ⟨k, hcode⟩ := prevScratch20_code j sc
    exact after_encoded20 j (withArchive20 j d) (prevCodePorts20 j) d row (run (enterP20 j) a s) b frame
      ⟨16 + k.val, by omega⟩ (by dsimp; omega) q hcode (by rw [wn]; exact touch)
  · have notAdmin : q ∉ support20 j ++ prevRawPortsList20 j := by
      rw [prevRaw_split, List.mem_append, List.mem_append]
      rintro (h | h | h)
      · have := (tailHead20_all j q (List.mem_append_right _ h)).1; simp only [Wire] at *; omega
      · have := (tailHead20_all j q (List.mem_append_left _ h)).1; simp only [Wire] at *; omega
      · exact sc h
    have port : q ∉ EnterJ20.ports j := fun m => by
      have := EnterJ20.portsRegion j m; simp only [e0P20, EnterJ20.h20, Wire] at *; omega
    have pend : q ∉ EnterJ20.pending j := by
      simp only [EnterJ20.pending, List.mem_cons, List.not_mem_nil, or_false, e0P20, EnterJ20.h20, Wire] at *; omega
    have hn : q ≠ EnterJ20.flagN j := by simp only [EnterJ20.flagN, e0P20, EnterJ20.h20, Wire] at *; omega
    have hf : q ≠ EnterJ20.flagF j := by simp only [EnterJ20.flagF, e0P20, EnterJ20.h20, Wire] at *; omega
    have hu : q ≠ EnterJ20.flagU j := by simp only [EnterJ20.flagU, e0P20, EnterJ20.h20, Wire] at *; omega
    have hi : q ∉ RailPair.sites (EnterJ20.upperPairs j) := fun m => by
      have := EnterJ20.upperSites j m; simp only [e0P20, EnterJ20.h20, Wire] at *; omega
    have stay := ext_head20 (enterP20 j) j (withArchive20 j d) (support20 j ++ prevRawPortsList20 j) s a b q
      (by rw [wn]; exact touch) (EnterJ20.notWire j port) notAdmin (admin_cover20 j d)
    have read := cut.unchanged q hn hf hu hi
    have canon : s.basis q = raw.basis q := by simpa only [pullState, same, eraseSites, if_neg pend] using read
    have zero : raw.basis q = false := domain_carry (by omega) domain q (by unfold e0P20 at t; unfold Wire at *; omega) t.2.1
    exact stay.trans (canon.trans zero)

private theorem top_geometry20 (j : Fin 10) {q : Wire}
    (hq : (q : Nat) + 2 = e0P20 (start20 j) ∨ (q : Nat) + 1 = e0P20 (start20 j)) :
    windowNet20 j q = q ∧ EnterJ20.pull j q = q ∧ ¬ MayTouch20 j q ∧ q ∉ EnterJ20.ports j ∧
    q ∉ EnterJ20.pending j ∧ q ≠ EnterJ20.flagN j ∧ q ≠ EnterJ20.flagF j ∧ q ≠ EnterJ20.flagU j ∧
    q ∉ RailPair.sites (EnterJ20.upperPairs j) ∧ firstUnchanged20 j q := by
  have f := EnterJ20.frame j
  have hg := geom20_facts j
  have wn : windowNet20 j q = q := by
    show OB5.sig (start20 j + 19) q = q
    refine sig_fixed ?_ ?_ <;> (intro h; simp only [e0P20, Wire] at *; omega)
  have pl : EnterJ20.pull j q = q := by
    show OB5.sig (start20 j - 1) q = q
    refine sig_fixed ?_ ?_ <;> (intro h; simp only [e0P20, Wire] at *; omega)
  refine ⟨wn, pl, ?_, fun m => ?_, fun m => ?_, ?_, ?_, ?_, fun m => ?_, ?_⟩
  · unfold MayTouch20; simp only [shape20, smallBits20, e0P20, Wire] at *; omega
  · have := EnterJ20.portsRegion j m; simp only [e0P20, EnterJ20.h20, Wire] at *; omega
  · simp only [EnterJ20.pending, List.mem_cons, List.not_mem_nil, or_false, e0P20, EnterJ20.h20, Wire] at *; omega
  · simp only [EnterJ20.flagN, e0P20, EnterJ20.h20, Wire] at *; omega
  · simp only [EnterJ20.flagF, e0P20, EnterJ20.h20, Wire] at *; omega
  · simp only [EnterJ20.flagU, e0P20, EnterJ20.h20, Wire] at *; omega
  · have := EnterJ20.upperSites j m; simp only [e0P20, EnterJ20.h20, Wire] at *; omega
  · apply firstFree20 j; rw [wn]; right; simp only [e0P20, Wire] at *; omega

theorem top_clean20 (j : Fin 10) (d : Bool) (x p : Nat) (raw s : State)
    (domain : Domain (start20 j) x p raw) (a b : List Bool) (neg far long : Bool)
    (cut : PackedCut (EnterJ20.lowerPairs j) (EnterJ20.upperPairs j) (EnterJ20.gate j) (EnterJ20.flagN j)
      (EnterJ20.flagF j) (EnterJ20.flagU j) neg far long
      (pullState (EnterJ20.pull j) raw) (eraseSites (EnterJ20.pending j) s))
    (row : Nat)
    (frame : Frame (prevCodePorts20 j) (code d) row
      (run (withArchive20 j d) (b.drop (measurementCount (routed20 j 0 1)))
        (run (routed20 j 0 1) b (run (enterP20 j) a s)))) :
    ∀ q : Wire, ((q : Nat) + 2 = e0P20 (start20 j) ∨ (q : Nat) + 1 = e0P20 (start20 j)) →
      (run (body20 j (withArchive20 j d)) b (run (enterP20 j) a s)).basis q = false := by
  intro q hq
  obtain ⟨wn, same, touch, port, pend, hn, hf, hu, hi, _⟩ := top_geometry20 j hq
  by_cases sc : q ∈ prevScratch20 j
  · obtain ⟨k, hcode⟩ := prevScratch20_code j sc
    exact after_encoded20 j (withArchive20 j d) (prevCodePorts20 j) d row (run (enterP20 j) a s) b frame
      ⟨16 + k.val, by omega⟩ (by dsimp; omega) q hcode (by rw [wn]; exact touch)
  · have notAdmin : q ∉ support20 j ++ prevRawPortsList20 j := by
      rw [prevRaw_split, List.mem_append, List.mem_append]
      rintro (h | h | h)
      · have a1 := (tailHead20_all j q (List.mem_append_right _ h)).2.1
        have a2 := tailHead20_two j q (List.mem_append_right _ h)
        unfold Wire at *; omega
      · have a1 := (tailHead20_all j q (List.mem_append_left _ h)).2.1
        have a2 := tailHead20_two j q (List.mem_append_left _ h)
        unfold Wire at *; omega
      · exact sc h
    have stay := ext_head20 (enterP20 j) j (withArchive20 j d) (support20 j ++ prevRawPortsList20 j) s a b q
      (by rw [wn]; exact touch) (EnterJ20.notWire j port) notAdmin (admin_cover20 j d)
    have read := cut.unchanged q hn hf hu hi
    have canon : s.basis q = raw.basis q := by simpa only [pullState, same, eraseSites, if_neg pend] using read
    have hg := geom20_facts j
    have zero : raw.basis q = false := domain_carry (by omega) domain q (by unfold Wire at *; omega) (by unfold Wire at *; omega)
    exact stay.trans (canon.trans zero)

theorem parked_clean20 (j : Fin 10) (d : Bool) (raw cut : State)
    (z : SkywalkNat.State) (G S : Bool) (head ticks : List Bool)
    (small : Shadow7.SmallIfFar (sbP20 (start20 j)) 20 z)
    (packed : PackedCut (EnterJ20.lowerPairs j) (EnterJ20.upperPairs j) (EnterJ20.gate j) (EnterJ20.flagN j)
      (EnterJ20.flagF j) (EnterJ20.flagU j) (PortalValues.negative S z.u)
      (decide (Shadow.far (sbP20 (start20 j)) 20 z))
      (decide (Shadow.far (sbP20 (start20 j)) 20 z ∧ 2 ^ sbP20 (start20 j) ≤ z.u))
      (pullState (EnterJ20.pull j) raw) (eraseSites (EnterJ20.pending j) cut))
    (input : SkywalkIntegerInput (EnterJ20.lay j) (encode G S z.u z.v).a (encode G S z.u z.v).b G raw.basis) :
    (run (body20 j (withArchive20 j d)) ticks (run (enterP20 j) head cut)).basis (EnterJ20.parked j) = false := by
  have f := EnterJ20.frame j
  have native : ∀ q ∈ [EnterJ20.parked j], ¬ MayTouch20 j (windowNet20 j q) := by
    intro q hq
    have b : (q : Nat) = EnterJ20.h20 j + 803 := by simpa only [EnterJ20.parked, List.mem_singleton] using hq
    have fix : windowNet20 j q = q := by
      simp only [windowNet20, OB5.sig, EnterJ20.h20] at *; split <;> (simp only [Wire] at *; try omega)
    rw [fix]; unfold MayTouch20; simp only [shape20, smallBits20, EnterJ20.h20, Wire] at *; omega
  have admin : ∀ q ∈ [EnterJ20.parked j], q ∉ support20 j ++ prevRawPortsList20 j := by
    intro q hq hm
    have b : q = EnterJ20.parked j := List.mem_singleton.mp hq
    rw [prevRaw_split, List.mem_append, List.mem_append] at hm
    rcases hm with hm | hm | hm
    · exact (tailHead20_all j q (List.mem_append_right _ hm)).2.2.1 b
    · exact (tailHead20_all j q (List.mem_append_left _ hm)).2.2.1 b
    · have sb := prevScratch20_bounds j hm
      rw [b] at sb; simp only [EnterJ20.parked, EnterJ20.h20, Wire] at *; omega
  have pend : ∀ q ∈ [EnterJ20.parked j], q ∉ EnterJ20.pending j := by
    intro q hq hp
    have b : (q : Nat) = EnterJ20.h20 j + 803 := by simpa only [EnterJ20.parked, List.mem_singleton] using hq
    simp only [EnterJ20.pending, List.mem_cons, List.not_mem_nil, or_false, Wire] at hp b; omega
  have keep (s : State) : ∀ q ∈ [EnterJ20.parked j], (run (body20 j (withArchive20 j d)) ticks s).basis q = s.basis q :=
    fun q hq => body20_cover j (withArchive20 j d) [EnterJ20.parked j] (support20 j ++ prevRawPortsList20 j)
      native admin (admin_cover20 j d) s ticks q hq
  have eq := masked_body (enterP20 j) (body20 j (withArchive20 j d)) [EnterJ20.parked j] (EnterJ20.pending j)
    cut head ticks (EnterJ20.avoid_enter j) pend keep (EnterJ20.parked j) (List.mem_singleton.mpr rfl)
  rw [eq, keep _ (EnterJ20.parked j) (List.mem_singleton.mpr rfl)]
  have body0 := EnterJ20.from_full j raw (eraseSites (EnterJ20.pending j) cut) z G S head small packed input
  exact EnterProof17.actual_parked (EnterJ20.ports j) _ (sbP20 (start20 j)) 20 z G S body0.2.1

private theorem upperFree20_all : ∀ j : Fin 10, ∀ k : Fin 25,
    start20 j + EnterJ20.h20 j + 31 + wpP20 (start20 j) + k.val ≤ min (start20 j + 35 + railP (start20 j + 19)) 529 →
    start20 j + EnterJ20.h20 j + 31 + wpP20 (start20 j) + k.val ∈ (W.compactSkywalkSignPoolA base (start20 j)).released ∨
    (start20 j + 274 ≤ start20 j + EnterJ20.h20 j + 31 + wpP20 (start20 j) + k.val ∧
     start20 j + EnterJ20.h20 j + 31 + wpP20 (start20 j) + k.val < 786) := by
  decide +kernel

theorem upper_clear20 (j : Fin 10) (d : Bool) (raw s : State) (x p : Nat)
    (domain : Domain (start20 j) x p raw) (a b : List Bool) (neg far long : Bool)
    (cut : PackedCut (EnterJ20.lowerPairs j) (EnterJ20.upperPairs j) (EnterJ20.gate j) (EnterJ20.flagN j)
      (EnterJ20.flagF j) (EnterJ20.flagU j) neg far long
      (pullState (EnterJ20.pull j) raw) (eraseSites (EnterJ20.pending j) s))
    (q : Nat) (low : a0P20 (start20 j) + 21 ≤ q) (high : q ≤ min (start20 j + 35 + railP (start20 j + 19)) 529) :
    (run (body20 j (withArchive20 j d)) b (run (enterP20 j) a s)).basis q = false := by
  have f := EnterJ20.frame j
  have wn : windowNet20 j q = q := WideReference20.sig_rail20 j q (le_trans high (min_le_right _ _)) (start20 j + 19) le_rfl
  have same : EnterJ20.pull j q = q := WideReference20.sig_rail20 j q (le_trans high (min_le_right _ _)) (start20 j - 1) (by omega)
  have touch : ¬ MayTouch20 j (windowNet20 j q) := by
    rw [wn]; unfold MayTouch20; simp only [shape20, smallBits20, a0P20, Wire] at *; omega
  have port : q ∉ EnterJ20.ports j := fun m => by
    have := EnterJ20.portsRegion j m; simp only [a0P20, EnterJ20.h20, Wire] at *; omega
  have pend : q ∉ EnterJ20.pending j := by
    simp only [EnterJ20.pending, List.mem_cons, List.not_mem_nil, or_false, a0P20, EnterJ20.h20, Wire] at *; omega
  have notAdmin : q ∉ support20 j ++ prevRawPortsList20 j := by
    rw [prevRaw_split, List.mem_append, List.mem_append]
    rintro (h | h | h)
    · have := (tailHead20_all j q (List.mem_append_right _ h)).2.2.2; simp only [Wire] at *; omega
    · have := (tailHead20_all j q (List.mem_append_left _ h)).2.2.2; simp only [Wire] at *; omega
    · have sb := prevScratch20_bounds j h; simp only [Wire] at *; omega
  have normal := ext_head20 (enterP20 j) j (withArchive20 j d) (support20 j ++ prevRawPortsList20 j) s a b q
    touch (EnterJ20.notWire j port) notAdmin (admin_cover20 j d)
  apply normal.trans
  have clean : (eraseSites (EnterJ20.pending j) s).basis q = false := by
    by_cases inPair : q ∈ (EnterJ20.upperPairs j).map Prod.fst
    · obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp inPair
      exact (cut.upper _ hp).1
    · have notHi : q ∉ RailPair.sites (EnterJ20.upperPairs j) := by
        intro m
        rcases EnterJ20.upperSites j m with ⟨u1, u2⟩ | ⟨u1, u2⟩
        · apply inPair
          simp only [EnterJ20.upperPairs, List.map_map, List.mem_map, List.mem_range, Function.comp, Wire] at *
          exact ⟨q - (start20 j + EnterJ20.h20 j + 33), by omega, by omega⟩
        · simp only [Wire] at *; omega
      have above : start20 j + EnterJ20.h20 j + 31 + wpP20 (start20 j) ≤ q := by
        by_contra lo
        apply inPair
        simp only [EnterJ20.upperPairs, List.map_map, List.mem_map, List.mem_range, Function.comp, a0P20, EnterJ20.h20, Wire] at *
        exact ⟨q - (start20 j + (sbP20 (start20 j) + 5) + 33), by omega, by omega⟩
      have rl : start20 j + EnterJ20.h20 j + 31 + wpP20 (start20 j) = start20 j + railP (start20 j) + 16 ∧
          railP (start20 j + 19) ≤ railP (start20 j) := by
        simp only [wpP20, railP, EnterJ20.h20, sbP20, start20]; split_ifs <;> omega
      have k0 : q - (start20 j + EnterJ20.h20 j + 31 + wpP20 (start20 j)) < 25 := by omega
      have free := upperFree20_all j ⟨_, k0⟩ (by simp only; omega)
      simp only [show start20 j + EnterJ20.h20 j + 31 + wpP20 (start20 j) +
          (q - (start20 j + EnterJ20.h20 j + 31 + wpP20 (start20 j))) = q by omega] at free
      have hn : q ≠ EnterJ20.flagN j := by simp only [EnterJ20.flagN, EnterJ20.h20, Wire]; omega
      have hf : q ≠ EnterJ20.flagF j := by simp only [EnterJ20.flagF, EnterJ20.h20, Wire]; omega
      have hu : q ≠ EnterJ20.flagU j := by simp only [EnterJ20.flagU, EnterJ20.h20, Wire]; omega
      have src := incoming_free_A (start20 j) x p (by omega) raw domain q (by omega) (by omega) free
      exact (cut.unchanged q hn hf hu notHi).trans (by simpa only [pullState, same] using src)
  simpa [eraseSites, pend] using clean

private theorem scratch20_support (j : Fin 10) {w : Nat} (lo : e0P20 (start20 j) + 10 ≤ w) (hi : w ≤ 1699) :
    w ∉ support20 j := by
  have hj := j.isLt
  simp only [e0P20, sbP20, start20] at lo
  intro mem
  simp only [support20, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false] at mem
  obtain ⟨v, ⟨v1, v2⟩, e⟩ := mem
  simp only [OB5.sig_nat, OB5.sigNat, base, start20] at e v1 v2
  rcases e with e | e <;> split_ifs at e with hc <;> (try rcases hc with hc | hc) <;>
    (try split_ifs at v1 v2) <;> omega

theorem scratch_raw_clean20 (j : Fin 10) (d : Bool) (raw s : State) (m : List Bool)
    (x p : Nat) (good : Bounds x p) (domain : Domain (start20 j) x p raw)
    (neg far long : Bool) (Z : SkywalkRails.State) (parity : (Z.a + Z.b) % 2 = 1)
    (active : onRails20 j 0 Z (run (enterP20 j) m s).basis)
    (cut : PackedCut (EnterJ20.lowerPairs j) (EnterJ20.upperPairs j) (EnterJ20.gate j) (EnterJ20.flagN j)
      (EnterJ20.flagF j) (EnterJ20.flagU j) neg far long
      (pullState (EnterJ20.pull j) raw) (eraseSites (EnterJ20.pending j) s)) :
    ∀ k : Fin 157, 23 ≤ k.val →
      let pre := run (enterP20 j) m s
      let tape := m.drop (measurementCount (enterP20 j))
      (run (packProg20 j d) (tape.drop (measurementCount (routed20 j 0 1))) (run (routed20 j 0 1) tape pre)).basis
        (prevRawPorts20 j k) = false := by
  intro k hk
  dsimp only
  have f := EnterJ20.frame j
  have hg := geom20_facts j
  let kk := k.val - 23
  have hkk : kk < 134 := by omega
  have hport : prevRawPorts20 j k = if 1556 + kk < e0P20 (start20 j) then 1556 + kk else 1566 + kk := by
    unfold prevRawPorts20
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceIte]
      have a := Archive150.raw_scratch (k := kk) hkk
      rw [show 23 + kk = k.val by omega] at a
      have hs : start20 j = 165 := by simp [start20, h0]
      rw [Archive150.rawPorts, a, hs]; rfl
    · simp only [h0, ↓reduceIte]
      have a := ArchiveJ20.raw_scratch (prev20 j) (k := kk) hkk
      rw [show 23 + kk = k.val by omega] at a
      have heq : nextE0_20 (start20 (prev20 j)) = e0P20 (start20 j) := by
        have hj := j.isLt; have hpv : (prev20 j).val = j.val - 1 := rfl
        unfold nextE0_20 start20; rw [hpv, if_pos (by omega)]; congr 1; omega
      rw [ArchiveJ20.rawPorts, a]; unfold archScratch20; dsimp only; rw [heq]
  rw [hport]
  have carryTop (r : Nat) (r1 : 1556 ≤ r) (r2 : r ≤ 1812) : raw.basis r = false := by
    have h := full_carry (start20 j) 0 x p (by omega) good raw domain [] r r1 r2
    simpa only [span, run] using h
  have viaCut (q : Wire) (ns : q ∉ support20 j) (nf : firstUnchanged20 j q) (ne : q ∉ EnterJ20.ports j)
      (nN : q ≠ EnterJ20.flagN j) (nF : q ≠ EnterJ20.flagF j) (nU : q ≠ EnterJ20.flagU j)
      (nP : q ∉ EnterJ20.pending j) (nLo : q ∉ RailPair.sites (EnterJ20.lowerPairs j))
      (nHi : q ∉ RailPair.sites (EnterJ20.upperPairs j)) (clean : raw.basis (EnterJ20.pull j q) = false) :
      (run (packProg20 j d) ((m.drop (measurementCount (enterP20 j))).drop (measurementCount (routed20 j 0 1)))
        (run (routed20 j 0 1) (m.drop (measurementCount (enterP20 j))) (run (enterP20 j) m s))).basis q = false := by
    rw [run_preserves_outside _ _ _ _ (fun used => ns (List.mem_toFinset.mp ((pack_codes20 j d).1 used))),
      first_preserves20 j Z parity _ _ active _ nf,
      run_preserves_outside _ _ _ _ (EnterJ20.notWire j ne)]
    have cf := cut.frame _ nN nF nU nLo nHi
    simp only [eraseSites, nP, ↓reduceIte, pullState] at cf
    rw [cf]; exact clean
  by_cases low : 1556 + kk < e0P20 (start20 j)
  · rw [if_pos low]
    by_cases topw : 1556 + kk + 2 = e0P20 (start20 j) ∨ 1556 + kk + 1 = e0P20 (start20 j)
    · obtain ⟨_, same, _, port, pend, hn, hf, hu, hi, nf⟩ := top_geometry20 j (q := 1556 + kk) topw
      have ns : (1556 + kk : Wire) ∉ support20 j := fun h => by
        have a1 := (tailHead20_all j _ (List.mem_append_right _ h)).2.1
        have a2 := tailHead20_two j _ (List.mem_append_right _ h)
        unfold Wire at *; omega
      have nLo : (1556 + kk : Wire) ∉ RailPair.sites (EnterJ20.lowerPairs j) := by
        simp only [RailPair.sites, EnterJ20.lowerPairs, List.flatMap_cons, List.flatMap_nil,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.append_nil, Wire]
        omega
      apply viaCut _ ns nf port hn hf hu pend nLo hi
      rw [same]; exact carryTop _ (by omega) (by omega)
    · have on := ready_after_head20 j (packProg20 j d) (run (enterP20 j) m s)
        (m.drop (measurementCount (enterP20 j)))
        ((m.drop (measurementCount (enterP20 j))).drop (measurementCount (routed20 j 0 1)))
        Z parity active (fun t => pack_retains20 j d false t _)
      have hmem : (1556 + kk : Wire) ∈ (IntegerPacket.ports (shape20 j) 1).carry.map (windowNet20 j) := by
        apply List.mem_map.mpr
        refine ⟨1556 + kk, ?_, ?_⟩
        · simp only [IntegerPacket.ports, shape20, smallBits20, e0P20, List.mem_range'_1, Wire] at *; omega
        · show OB5.sig (start20 j + 19) (1556 + kk) = 1556 + kk
          refine sig_fixed ?_ ?_ <;> (intro h; simp only [Wire] at *; omega)
      obtain ⟨c, hc, eq⟩ := List.mem_map.mp hmem
      unfold onRails20 at on
      rw [← eq]; exact (regValue_zero _ _).mp on.2.2.2.1 _ hc
  · rw [if_neg low]
    have lo : e0P20 (start20 j) + 10 ≤ 1566 + kk := by omega
    have hi : 1566 + kk ≤ 1699 := by omega
    have pl : EnterJ20.pull j (1566 + kk) = 1566 + kk :=
      sig_fixed (by intro h; simp only [Wire] at *; omega) (by intro h; simp only [Wire] at *; omega)
    have wn : windowNet20 j (1566 + kk) = 1566 + kk :=
      sig_fixed (by intro h; simp only [Wire] at *; omega) (by intro h; simp only [Wire] at *; omega)
    have nf : firstUnchanged20 j (1566 + kk) := by
      apply firstFree20 j; rw [wn]; right; simp only [e0P20, Wire] at *; omega
    have ne : (1566 + kk : Wire) ∉ EnterJ20.ports j := fun m => by
      have := EnterJ20.portsRegion j m; simp only [e0P20, EnterJ20.h20, Wire] at *; omega
    have nN : (1566 + kk : Wire) ≠ EnterJ20.flagN j := by simp only [EnterJ20.flagN, e0P20, EnterJ20.h20, Wire] at *; omega
    have nF : (1566 + kk : Wire) ≠ EnterJ20.flagF j := by simp only [EnterJ20.flagF, e0P20, EnterJ20.h20, Wire] at *; omega
    have nU : (1566 + kk : Wire) ≠ EnterJ20.flagU j := by simp only [EnterJ20.flagU, e0P20, EnterJ20.h20, Wire] at *; omega
    have nP : (1566 + kk : Wire) ∉ EnterJ20.pending j := by
      simp only [EnterJ20.pending, List.mem_cons, List.not_mem_nil, or_false, e0P20, EnterJ20.h20, Wire] at *; omega
    have nLo : (1566 + kk : Wire) ∉ RailPair.sites (EnterJ20.lowerPairs j) := by
      simp only [RailPair.sites, EnterJ20.lowerPairs, List.flatMap_cons, List.flatMap_nil,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.append_nil, Wire]
      omega
    have nHi : (1566 + kk : Wire) ∉ RailPair.sites (EnterJ20.upperPairs j) := fun m => by
      have := EnterJ20.upperSites j m; simp only [e0P20, EnterJ20.h20, Wire] at *; omega
    apply viaCut _ (scratch20_support j lo hi) nf ne nN nF nU nP nLo nHi
    rw [pl]; exact carryTop _ (by omega) (by omega)

def prevLen20 (j : Fin 10) : Nat := if j.val = 0 then 15 else 20

private theorem admin_outside20 (j : Fin 10) (q : Wire) (hq : q ∈ prevRawHead20 j ++ support20 j) :
    WideReference20.Box20 (start20 j) 20 q ∨ q ∈ WideReference20.sites (start20 j) (prevLen20 j) 20 := by
  have f := EnterJ20.frame j
  have hg := geom20_facts j
  have inSites (r : Nat) (hr1 : start20 j - prevLen20 j ≤ r) (hr2 : r < start20 j) :
      base r ∈ WideReference20.sites (start20 j) (prevLen20 j) 20 ∧
      OB5.sig (start20 j) (base (1028 + r)) ∈ WideReference20.sites (start20 j) (prevLen20 j) 20 ∧
      OB5.sig (start20 j) (base r) = base r := by
    have idA : OB5.sig (start20 j + 19) (base r) = base r :=
      sig_fixed (by intro h; simp only [base, Wire] at *; omega) (by intro h; simp only [base, Wire] at *; omega)
    have idAs : OB5.sig (start20 j) (base r) = base r :=
      sig_fixed (by intro h; simp only [base, Wire] at *; omega) (by intro h; simp only [base, Wire] at *; omega)
    have eqB : OB5.sig (start20 j) (base (1028 + r)) = OB5.sig (start20 j + 19) (base (1028 + r)) := by
      rw [OB5.sig_base (start20 j) (1028 + r) (by omega),
        OB5.sig_base (start20 j + 19) (1028 + r) (by omega)]
      simp only [base, Wire] at *; split_ifs <;> omega
    refine ⟨?_, ?_, idAs⟩
    · rw [← idA]; unfold WideReference20.sites
      refine List.mem_map.mpr ⟨base r, ?_, rfl⟩
      unfold WideReference20.oldSites
      simp only [List.mem_flatMap, List.mem_cons]
      exact ⟨r, List.mem_range'.mpr ⟨r - (start20 j - prevLen20 j), by unfold prevLen20; split_ifs <;> omega, by omega⟩, Or.inl rfl⟩
    · unfold WideReference20.sites
      refine List.mem_map.mpr ⟨base (1028 + r), ?_, eqB.symm⟩
      unfold WideReference20.oldSites
      simp only [List.mem_flatMap, List.mem_cons]
      exact ⟨r, List.mem_range'.mpr ⟨r - (start20 j - prevLen20 j), by unfold prevLen20; split_ifs <;> omega, by omega⟩, Or.inr (Or.inl rfl)⟩
  have flagBox (n : Nat) (hn : n = 6 ∨ n = 7 ∨ n = 8) :
      WideReference20.Box20 (start20 j) 20 (e0P20 (start20 j) + n) := by
    have he0 : e0P20 (start20 j) = 1579 + sbP20 (start20 j) := rfl
    unfold WideReference20.Box20; right; right; left
    simp only [Wire] at *; rcases hn with rfl | rfl | rfl <;> omega
  simp only [List.mem_append] at hq
  rcases hq with hq | hq
  · have hhead : prevRawHead20 j = cellsLoadP (start20 j) ++ [e0P20 (start20 j) + 6, e0P20 (start20 j) + 7, e0P20 (start20 j) + 8] := by
      unfold prevRawHead20
      by_cases h0 : j.val = 0
      · simp only [h0, ↓reduceIte, Archive150.rawHead, Archive150.flagBase]
        rw [show start20 j = 165 by simp [start20, h0]]
      · simp only [h0, ↓reduceIte, ArchiveJ20.rawHead, ArchiveJ20.endTick, ArchiveJ20.flagBase]
        have hpv : (prev20 j).val = j.val - 1 := rfl
        have he : start20 (prev20 j) + 20 = start20 j := by unfold start20; rw [hpv]; omega
        have hn : nextE0_20 (start20 (prev20 j)) = e0P20 (start20 j) := by
          unfold nextE0_20; rw [he, if_pos (by omega)]
        rw [he, hn]
    rw [hhead, cellsLoadP] at hq
    simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with ⟨k, hk, hq⟩ | hq
    · rcases hq with rfl | rfl
      · right
        have cell := inSites (start20 j - 10 + k) (by unfold prevLen20; split_ifs <;> omega) (by omega)
        have addr : base (start20 j - 10 + k) = start20 j + 6 + k := by simp only [base, Wire]; omega
        rw [← addr]; exact cell.1
      · right
        have cell := inSites (start20 j - 10 + k) (by unfold prevLen20; split_ifs <;> omega) (by omega)
        have addr : base (1028 + (start20 j - 10 + k)) = start20 j + 1034 + k := by simp only [base, Wire]; omega
        rw [← addr]; exact cell.2.1
    · left
      rcases hq with rfl | rfl | rfl
      · exact flagBox 6 (Or.inl rfl)
      · exact flagBox 7 (Or.inr (Or.inl rfl))
      · exact flagBox 8 (Or.inr (Or.inr rfl))
  · simp only [support20, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false] at hq
    obtain ⟨v, ⟨v1, v2⟩, hq⟩ := hq
    have hv1 : start20 j - prevLen20 j ≤ v := by unfold prevLen20; split_ifs at v1 ⊢ <;> omega
    have hv2 : v < start20 j := by split_ifs at v2 <;> omega
    right
    rcases hq with rfl | rfl
    · have cell := inSites v hv1 hv2; rw [cell.2.2]; exact cell.1
    · exact (inSites v hv1 hv2).2.1

theorem agree_origin20 (j : Fin 10) (d : Bool) (raw s : State) (m t : List Bool) (neg far long : Bool)
    (packed : PackedCut (EnterJ20.lowerPairs j) (EnterJ20.upperPairs j) (EnterJ20.gate j) (EnterJ20.flagN j)
      (EnterJ20.flagF j) (EnterJ20.flagU j) neg far long
      (pullState (EnterJ20.pull j) raw) (eraseSites (EnterJ20.pending j) s))
    (q : Wire) (ext : ¬ WideReference20.Box20 (start20 j) 20 q)
    (still : ¬ (1301 ≤ (q : Nat) ∧ (q : Nat) ≤ 1044 + (start20 j + 19)))
    (mirror : ¬ (2069 ≤ (q : Nat) + (start20 j + 19) ∧ (q : Nat) ≤ 1812)) :
    let history := run (body20 j (withArchive20 j d)) t (run (enterP20 j) m s)
    history.basis q = (WideReference20.origin (start20 j) (prevLen20 j) 20 raw history).basis q := by
  intro history
  have f := EnterJ20.frame j
  have hg := geom20_facts j
  have hw := route_width (start20 j + 19) (by omega)
  have h0 := route_width (start20 j) (by omega)
  have hwp : wpP20 (start20 j) = W.narrowSkywalkRouteWidth (start20 j) - sbP20 (start20 j) - 20 := by
    rw [wpP20, route_eq _ (by omega)]; rfl
  have wn : windowNet20 j q = q := sig_fixed still mirror
  have pullId : OB5.sig (start20 j - 1) q = q :=
    sig_fixed (fun h => still ⟨h.1, by simp only [Wire] at *; omega⟩)
      (fun h => mirror ⟨by simp only [Wire] at *; omega, h.2⟩)
  have notMay : ¬ MayTouch20 j q := by
    intro mt; apply ext
    unfold MayTouch20 at mt
    have mid : (shape20 j).mid = sbP20 (start20 j) + 20 := rfl
    rw [mid] at mt; unfold WideReference20.Box20
    rw [show start20 j + 20 - 1 = start20 j + 19 by omega]
    simp only [Wire] at *; omega
  have port : q ∉ EnterJ20.ports j := fun mem => by
    apply ext; have r := EnterJ20.portsRegion j mem
    unfold WideReference20.Box20
    rw [show start20 j + 20 - 1 = start20 j + 19 by omega]
    simp only [EnterJ20.h20, Wire] at *; omega
  apply WideReference20.box_origin20 (by omega) (by decide) (by omega) ext raw history
  intro notSite
  have notAdmin : q ∉ support20 j ++ prevRawPortsList20 j := by
    intro mem
    rw [prevRaw_split, List.mem_append, List.mem_append] at mem
    rcases mem with mem | mem | mem
    · rcases admin_outside20 j q (List.mem_append_right _ mem) with b | b
      · exact ext b
      · exact notSite b
    · rcases admin_outside20 j q (List.mem_append_left _ mem) with b | b
      · exact ext b
      · exact notSite b
    · have sb := prevScratch20_bounds j mem
      apply ext; unfold WideReference20.Box20; simp only [Wire] at *; omega
  have stay := ext_head20 (enterP20 j) j (withArchive20 j d) (support20 j ++ prevRawPortsList20 j) s m t q
    (by rwa [wn]) (EnterJ20.notWire j port) notAdmin (admin_cover20 j d)
  have hn : q ≠ EnterJ20.flagN j := fun eq => ext (by rw [eq]; unfold WideReference20.Box20 EnterJ20.flagN EnterJ20.h20; simp only [Wire] at *; omega)
  have hf : q ≠ EnterJ20.flagF j := fun eq => ext (by rw [eq]; unfold WideReference20.Box20 EnterJ20.flagF EnterJ20.h20; simp only [Wire] at *; omega)
  have hu : q ≠ EnterJ20.flagU j := fun eq => ext (by rw [eq]; unfold WideReference20.Box20 EnterJ20.flagU EnterJ20.h20; simp only [Wire] at *; omega)
  have hi : q ∉ RailPair.sites (EnterJ20.upperPairs j) := fun m => by
    apply ext; have u := EnterJ20.upperSites j m
    unfold WideReference20.Box20
    rw [show start20 j + 20 - 1 = start20 j + 19 by omega]
    simp only [EnterJ20.h20, Wire] at *; omega
  have pend : q ∉ EnterJ20.pending j := fun mem => by
    apply ext; simp only [EnterJ20.pending, List.mem_cons, List.not_mem_nil, or_false] at mem
    unfold WideReference20.Box20; simp only [EnterJ20.h20, Wire] at *
    rcases mem with rfl | rfl | rfl <;> omega
  have old := packed.unchanged q hn hf hu hi
  rw [stay]
  simpa only [eraseSites, if_neg pend, EnterJ20.pull, pullId] using old

end NativeJ20

end ECDSAAdd.Entrant.StairPacket.Shadow20
end

-- ==== begin TickCut20 (spariev 29a54269 TickCutMixed, wide-block H3 re-pointed to K16 TickCut) ====
section
namespace ECDSAAdd.Entrant.StairPacket.TickCut.Wide
open ECDSAAdd Arithmetic IntegerPacket TickCut.Receiver TickCut.Core
open TickCut.Hosted TickCut.Static ECDSAAdd.Entrant.StairPacket.Shadow20
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false

def onRailsPlus (j : Fin 10) (i : Nat) (z : SkywalkRails.State) (b : BasisState) :=
  readyPlus (shape20 j) i z (mappedBasis20 j b)

def unroutedHigh (j : Fin 10) (i n : Nat) : Program :=
  renameProgram (windowNet20 j) (backHigh (shape20 j) i n)

theorem routeFramePlus (j : Fin 10) (i n : Nat) (bound : i+n≤20)
    (z : SkywalkRails.State) (odd : (z.a+z.b)%2=1) :
    Triple (onRailsPlus j i z) (routed20 j i n)
      (onRailsPlus j (i+n) (SkywalkTrace.next^[n] z)) := by
  intro s m ready
  have h := semanticPlus (shape20 j) i n bound z odd (pullState (windowNet20 j) s) m ready
  rw [←pull_routed20 j i n bound m s] at h
  exact h

theorem routeUndoHigh (j : Fin 10) (i n : Nat) (bound : i+n≤20)
    (z : SkywalkRails.State) (odd : (z.a+z.b)%2=1) :
    Restores (onRailsPlus j i z) (routed20 j i n) (unroutedHigh j i n) := by
  intro s m t ready
  have forward := pull_routed20 j i n bound m s
  let actual := run (routed20 j i n) m s
  have bk : pullState (windowNet20 j) (run (unroutedHigh j i n) t actual)=
      run (backHigh (shape20 j) i n) t (pullState (windowNet20 j) actual) := by
    rw [unroutedHigh,run_rename _ (net20_injective j)]
  have hm : 1≤(shape20 j).mid := by simp [shape20]
  have fin := roundtripHigh (shape20 j) i n bound hm z odd
    (pullState (windowNet20 j) s) m t ready
  change pullState (windowNet20 j) actual=_ at forward
  rw [forward,fin] at bk
  apply congrArg₂ State.mk (congrArg State.phase bk)
  funext q
  have h := congrArg (fun x : State => x.basis (windowNet20 j q)) bk
  change (run (unroutedHigh j i n) t actual).basis (windowNet20 j (windowNet20 j q))=
    s.basis (windowNet20 j (windowNet20 j q)) at h
  have inv : windowNet20 j (windowNet20 j q)=q := by
    apply OB5.sig_invol
    have hj := j.isLt
    simp [start20]; omega
  rwa [inv] at h

theorem watch_a (j : Fin 10) (q : Wire)
    (hq : q∈(IntegerPacket.ports (shape20 j) 1).a) :
    windowNet20 j q∈watch20 j := by
  unfold watch20
  dsimp only
  apply List.mem_map.mpr
  refine ⟨q,?_,rfl⟩
  simp only [List.mem_append]
  tauto

/-- Archive administration preserves the stronger first successor invariant
because the wide watch contains its entire A rail. -/
theorem watch_congrPlus (j : Fin 10) (s t : State)
    (agree : ∀q∈watch20 j,t.basis q=s.basis q)
    (z : SkywalkRails.State) (active : onRailsPlus j 1 z s.basis) :
    onRailsPlus j 1 z t.basis := by
  have old := (watch20_congr j s t agree z active.1).1
  refine ⟨old,?_⟩
  intro positive
  have hm : 1≤(shape20 j).mid := by simp [shape20]
  have hp : highP (shape20 j) 1∈(IntegerPacket.ports (shape20 j) 1).a := by
    simp only [SkywalkIntegerLayout.a,ah_shape _ _ hm,List.mem_cons,List.mem_append]
    simp
  have hq : highQ (shape20 j) 1∈(IntegerPacket.ports (shape20 j) 1).a := by
    simp only [SkywalkIntegerLayout.a,ah_shape _ _ hm,List.mem_cons,List.mem_append]
    simp
  change t.basis (windowNet20 j (highP (shape20 j) 1))=
    t.basis (windowNet20 j (highQ (shape20 j) 1))
  rw [agree _ (watch_a j _ hp),agree _ (watch_a j _ hq)]
  exact active.2 positive

def unbodyHigh (j : Fin 10) (reverse : Program) : Program :=
  unroutedHigh j 1 19 ++ (reverse ++ unroutedHigh j 0 1)

/-- The selected new reverse body restores the untouched old forward body.
Both invariant propagation and archive administration use retained old semantics. -/
theorem body_runHigh (j : Fin 10) (admin reverse : Program) (s : State) (m : List Bool)
    (z : SkywalkRails.State) (odd : (z.a+z.b)%2=1) (active : onRails20 j 0 z s.basis)
    (mid : let src:=run (routed20 j 0 1) m s
      AdminResult20 j reverse src (run admin (m.drop (measurementCount (routed20 j 0 1))) src)) :
    let out:=run (body20 j admin) m s
    out.phase=s.phase ∧ onRails20 j 20 (SkywalkTrace.next^[20] z) out.basis ∧
      readCells (shape20 j) 0 20 (mappedBasis20 j out.basis)=SkywalkTrace.trace 20 z ∧
      ∀n,run (unbodyHigh j reverse) n out=s := by
  let src := run (routed20 j 0 1) m s
  let t := m.drop (measurementCount (routed20 j 0 1))
  let pre := run admin t src
  let n := t.drop (measurementCount admin)
  have strong0 : onRailsPlus j 0 z s.basis := ⟨active,by intro bad; omega⟩
  have head := routeFramePlus j 0 1 (by decide) z odd s m strong0
  have valid : onRailsPlus j 1 (SkywalkTrace.next z) src.basis := head.2
  have pass := watch_congrPlus j src pre mid.unchanged _ valid
  have oldPass := watch20_congr j src pre mid.unchanged _ valid.1
  have span := split_run20 j z odd s m n active pre oldPass.1 oldPass.2
  have last := routeFramePlus j 1 19 (by decide) (SkywalkTrace.next z)
    (IntegerPacket.nextOdd z odd) pre n pass
  dsimp only [body20,unbodyHigh]
  simp only [run_append,run_take]
  refine ⟨last.1.trans (mid.phase.trans head.1),span.1,span.2,?_⟩
  intro r
  have endBack := routeUndoHigh j 1 19 (by decide) (SkywalkTrace.next z)
    (IntegerPacket.nextOdd z odd) pre n r pass
  change run (unroutedHigh j 0 1) _ (run reverse _
    (run (unroutedHigh j 1 19) r (run (routed20 j 1 19) n pre)))=s
  rw [endBack,mid.undo]
  exact routeUndoHigh j 0 1 (by decide) z odd s m _ strong0

end ECDSAAdd.Entrant.StairPacket.TickCut.Wide
end


-- (TickCut.Mixed 15-tick NativeJ7 / NativeFirstJ7 H3 call sites skipped: K16 has its own)

section
namespace ECDSAAdd.Entrant.StairPacket.TickCut.Wide
open ECDSAAdd Arithmetic IntegerPacket TickCut.Receiver TickCut.Static
open ECDSAAdd.Entrant.StairPacket.Shadow20
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false

theorem head_eq (j : Fin 10) : unroutedHigh j 0 1 = Shadow20.unrouted20 j 0 1 := by
  rw [(fixed_route20 j 0 1 (by decide)).2]
  simp [unroutedHigh,backHigh,receiverSelected,IntegerPacket.backR]

/-- Tick zero is deliberately the inherited receiver. -/
def unbodySelected (j : Fin 10) (reverse : Program) : Program :=
  unroutedHigh j 1 19 ++ (reverse ++ Shadow20.unrouted20 j 0 1)

theorem unbody_eq (j : Fin 10) (reverse : Program) :
    unbodySelected j reverse = unbodyHigh j reverse := by
  simp only [unbodySelected,unbodyHigh,head_eq]

theorem body_runSelected (j : Fin 10) (admin reverse : Program) (s : State) (m : List Bool)
    (z : SkywalkRails.State) (odd : (z.a+z.b)%2=1) (active : onRails20 j 0 z s.basis)
    (mid : let src := run (routed20 j 0 1) m s
      AdminResult20 j reverse src (run admin (m.drop (measurementCount (routed20 j 0 1))) src)) :
    let out := run (body20 j admin) m s
    out.phase=s.phase ∧ onRails20 j 20 (SkywalkTrace.next^[20] z) out.basis ∧
      readCells (shape20 j) 0 20 (mappedBasis20 j out.basis)=SkywalkTrace.trace 20 z ∧
      ∀ n, run (unbodySelected j reverse) n out=s := by
  simpa only [unbody_eq] using body_runHigh j admin reverse s m z odd active mid

theorem tail_counts (j : Fin 10) :
    toffoliCount (unroutedHigh j 1 19)+19=toffoliCount (Shadow20.unrouted20 j 1 19) ∧
    measurementCount (unroutedHigh j 1 19)=measurementCount (Shadow20.unrouted20 j 1 19)+19 ∧
    Challenge.gateSlots (unroutedHigh j 1 19)=Challenge.gateSlots (Shadow20.unrouted20 j 1 19)+133 := by
  have hm : 1≤(shape20 j).mid := by simp [shape20]
  have c := backHigh_counts (shape20 j) 1 19 hm (by decide)
  rw [(fixed_route20 j 1 19 (by decide)).2]
  simpa only [unroutedHigh,(renameProgram_counts _ _).1,(renameProgram_counts _ _).2,
    Baselines.rename_gateSlots] using c

theorem tail_physical (j : Fin 10) : GatePhysical (unroutedHigh j 1 19) := by
  have hm : 1≤(shape20 j).mid := by simp [shape20]
  exact gatePhysical_rename _ (net20_injective j) _
    (TickCut.Tail.back_physical (shape20 j) 1 19 (by simp [shape20]) hm)

theorem tail_covered (j : Fin 10) : WindowCovered.CoveredW (unroutedHigh j 1 19) := by
  have hm : 1≤(shape20 j).mid := by simp [shape20]
  have all (a n : Nat) (bound : a+n≤20) :
      WindowCovered.CoveredW (renameProgram (windowNet20 j) (backHigh (shape20 j) a n)) := by
    induction n generalizing a with
    | zero => intro q hq; simp [backHigh,renameProgram,wires] at hq
    | succ n ih =>
      have ha : a<20 := by omega
      have hv := IntegerPacket.ok (shape20 j) ⟨a,ha⟩
      have hn : 0<(IntegerPacket.ports (shape20 j) a).half.length := by simp [SkywalkIntegerLayout.half]
      have sub : wires (receiverSelected (shape20 j) a) ⊆
          (IntegerPacket.ports (shape20 j) a).wires.toFinset := by
        unfold receiverSelected
        split
        · exact ECDSAAdd.Entrant.W.ReverseCarry.receiverUntick_support _ _ hv hn le_rfl
        · exact receiverHigh_support (shape20 j) a ha hm
      have point : WindowCovered.CoveredW (renameProgram (windowNet20 j)
          (receiverSelected (shape20 j) a)) := by
        intro q hq
        rw [renameProgram_support] at hq
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
        have mem := List.mem_toFinset.mp (sub hw)
        have dom := ports20_dom ha mem
        rwa [stable20 ha mem] at dom
      have tail := ih (a+1) (by omega)
      simpa only [backHigh,renameProgram,List.map_append] using WindowCovered.appW tail point
  exact all 1 19 (by decide)

end ECDSAAdd.Entrant.StairPacket.TickCut.Wide
end
section
namespace ECDSAAdd.Entrant.StairPacket.TickCut.Wide
open ECDSAAdd Arithmetic MappedCompressed IntegerPacket ArchivePortAction StairArchiveRaw StairArchiveTrace
open SkywalkRails Partial WideReference EnterProof
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow20.NativeJ20
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

abbrev window20 := Shadow20.NativeJ20.window20
abbrev nextWindow20 := Shadow20.NativeJ20.nextWindow20

def unwind20 (j : Fin 10) (d : Bool) : Program := unbodySelected j (fromArchive20 j d)
def nextUnwind20 (j : Fin 10) (d : Bool) : Program := unwind20 j d ++ enterInvP20 j

theorem window20_run (j : Fin 10) (d : Bool) (s : State) (m : List Bool) (z : SkywalkRails.State)
    (odd : (z.a + z.b) % 2 = 1) (start0 : onRails20 j 0 z s.basis)
    (legal : PackLegal20 j (run (routed20 j 0 1) m s).basis)
    (row : Nat) (limit : row < 63145)
    (frame : Frame (prevRawPorts20 j) raw row
      (run (packProg20 j d) (m.drop (measurementCount (routed20 j 0 1))) (run (routed20 j 0 1) m s)))
    (clean : ∀ k : Fin 157, 23 ≤ k.val → prevRawPorts20 j k ∈ watch20 j →
      (run (packProg20 j d) (m.drop (measurementCount (routed20 j 0 1))) (run (routed20 j 0 1) m s)).basis
        (prevRawPorts20 j k) = false) :
    let out := run (window20 j d) m s
    out.phase = s.phase ∧ onRails20 j 20 (SkywalkTrace.next^[20] z) out.basis ∧
      readCells (shape20 j) 0 20 (mappedBasis20 j out.basis) = SkywalkTrace.trace 20 z ∧
      ∀ n, run (unwind20 j d) n out = s := by
  apply body_runSelected _ _ _ _ _ z odd start0
  exact (admin20 j d _ _ (SkywalkTrace.next z) (route20_frame j 0 1 (by decide) z odd s m start0).2
    legal row limit frame clean).1

theorem next_window20 (j : Fin 10) (d : Bool) (raw s : State) (m : List Bool)
    (z : SkywalkNat.State) (G S : Bool) (odd : z.v % 2 = 1)
    (small : Shadow7.SmallIfFar (sbP20 (start20 j)) 20 z)
    (cut : PackedCut (EnterJ20.lowerPairs j) (EnterJ20.upperPairs j) (EnterJ20.gate j) (EnterJ20.flagN j)
      (EnterJ20.flagF j) (EnterJ20.flagU j) (PortalValues.negative S z.u)
      (decide (Shadow.far (sbP20 (start20 j)) 20 z))
      (decide (Shadow.far (sbP20 (start20 j)) 20 z ∧ 2 ^ sbP20 (start20 j) ≤ z.u))
      (pullState (EnterJ20.pull j) raw) (eraseSites (EnterJ20.pending j) s))
    (input : SkywalkIntegerInput (EnterJ20.lay j) (encode G S z.u z.v).a (encode G S z.u z.v).b G raw.basis)
    (hist : ∀ r : Fin 20, raw.basis (EnterJ20.pull j (windowNet20 j (IntegerPacket.ports (shape20 j) r).history)) = false)
    (scratch : ∀ k : Fin 157, 23 ≤ k.val →
      let pre := run (enterP20 j) m s
      let tape := m.drop (measurementCount (enterP20 j))
      (run (packProg20 j d) (tape.drop (measurementCount (routed20 j 0 1))) (run (routed20 j 0 1) tape pre)).basis
        (prevRawPorts20 j k) = false)
    (past : SkywalkNat.State) (pg ps cross : Bool) (po : past.v % 2 = 1)
    (pm : PrevSmall20 j past) (prior : PrevPast20 j past pg ps cross s) :
    let out := run (nextWindow20 j d) m s
    let T := Shadow.reduced (sbP20 (start20 j)) 20 z
    out.phase = s.phase ∧ onRails20 j 20 (SkywalkTrace.next^[20] (encode G S T.u T.v)) out.basis ∧
      readCells (shape20 j) 0 20 (mappedBasis20 j out.basis) = SkywalkTrace.trace 20 (encode G S z.u z.v) ∧
      ∀ t, run (nextUnwind20 j d) t out = s := by
  let pre := run (enterP20 j) m s
  let tape := m.drop (measurementCount (enterP20 j))
  let T := Shadow.reduced (sbP20 (start20 j)) 20 z
  let Z := encode G S T.u T.v
  have to' : T.v % 2 = 1 := shadow_odd20 (sbP20 (start20 j)) z small odd
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum G S _ _ (by omega)
  have ready := EnterJ20.ready_pending_at j raw s z G S m small cut input hist
  obtain ⟨legal, row, limit, _, frame⟩ := admits20 j d s m tape (tape.drop (measurementCount (routed20 j 0 1)))
    Z parity ready.2.1 scratch past pg ps cross po pm prior
  have all := window20_run j d pre tape Z parity ready.2.1 legal row limit frame (fun k hk _ => scratch k hk)
  dsimp only [nextWindow20, Shadow20.NativeJ20.nextWindow20, nextUnwind20]
  simp only [run_append, run_take]
  refine ⟨all.1.trans ready.1, all.2.1, all.2.2.1.trans (true_records20 (sbP20 (start20 j)) z small odd G S), ?_⟩
  intro n
  rw [all.2.2.2 n]
  exact EnterJ20.return_pending j raw s z G S small cut input m _

end ECDSAAdd.Entrant.StairPacket.TickCut.Wide
end

-- ==== end TickCut20 ====

-- ==== begin Mixed20D content (V3-fold-1: Mixed20 + Mixed20D in one module) ====
section

/-!
# 20-Tick Shadow Leave Semantics, Part A1 (`Entry20` & `Selector20` Lift)

Direct forward semantics of 20-tick leave entry (`fix0P20 ++ leaveFix1_20 ++ fix2P20`) and
selector prefix (`leaveFix3_20 ++ leaveFix4_20 ++ leaveFix5Move20`), plus physical lifting
of `Selector20` enter/exit operations across all 9 twenty-tick blocks.
-/

namespace ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.PortalAnd
open ECDSAAdd.Entrant.StairPacket.RailPair
open ECDSAAdd.Entrant.StairPacket.PortalValues
open ECDSAAdd.Entrant.StairPacket.LeaveReadoutFrame
open ECDSAAdd.Entrant.StairPacket.LeaveCompanion
open ECDSAAdd.Entrant.StairPacket.LeaveSelector
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.HighBankJoin
open ECDSAAdd.Entrant.StairPacket.HighBankReassemble
open SkywalkNat IntegerHigh Shadow HighBankSum

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ### Section 1: 20-Tick Leave Entry (`fix0P20 ++ leaveFix1_20 ++ fix2P20`) -/

def scanPairs20 (j : Fin 10) : List (Wire × Wire) :=
  (List.range 22).map fun i => (a0P20 (start20 j) - 1 + i, b0P20 (start20 j) - 1 + i)

def history20 (j : Fin 10) : List Wire := (List.range 20).map (start20 j + 16 + ·)
def longPairs20 (j : Fin 10) : List (Wire × Wire) := (List.range 21).map fun i => (b0P20 (start20 j) + i, 1557 + i)
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20.longPairs21
def fullA20 (j : Fin 10) : List Wire := (List.range 21).map (a0P20 (start20 j) + ·)
def fullM20 (j : Fin 10) : List Wire := (List.range 21).map (b0P20 (start20 j) + ·)
def fullA21 (j : Fin 10) : List Wire := (List.range 20).map (a0P20 (start20 j) + ·)
def fullM21 (j : Fin 10) : List Wire := (List.range 20).map (b0P20 (start20 j) + ·)
def fullC20 : List Wire := (List.range 19).map (1559 + ·)
def longPairs20s (j : Fin 10) : List (Wire × Wire) := (List.range 19).map fun i => (b0P20 (start20 j) + i, 1557 + i)
def fullA20s (j : Fin 10) : List Wire := (List.range 19).map (a0P20 (start20 j) + ·)
def fullM20s (j : Fin 10) : List Wire := (List.range 19).map (b0P20 (start20 j) + ·)
def fullC19 : List Wire := (List.range 18).map (1559 + ·)
def maskP20 (j : Fin 10) : Program :=
  [.X 1557, .CX (a0P20 (start20 j) - 1) 1557, .CCX (b0P20 (start20 j) - 1) 1557 1558]

def entryLeave20 (s : Nat) : List Gate :=
  fix0P20 s (sbP20 s) ++ leaveFix1_20 s ++ fix2P20 s (sbP20 s)

def ports20 (j : Fin 10) : LeaveSelector.Ports :=
  ⟨start20 j + 16, a0P20 (start20 j) - 1, e0P20 (start20 j) + 6, e0P20 (start20 j) + 7⟩

def swaps20 (j : Fin 10) (i : Nat) : Wire :=
  OB5.sig (start20 j + 19) (start20 j + 1044 + i)

def watched20 (j : Fin 10) : List Wire :=
  [e0P20 (start20 j) + 6, e0P20 (start20 j) + 7] ++ List.range' 1559 44

def ys20 (j : Fin 10) : List Wire := (List.range (wpP20 (start20 j))).map (bankW20 (start20 j))
def carries20 (j : Fin 10) : List Wire := (List.range (wpP20 (start20 j) - 1)).map (poolW20 (start20 j))
def live20 (j : Fin 10) (i : Nat) : Wire :=
  if i < lowsP20 (start20 j) then a0P20 (start20 j) - 1 + i else bankW20 (start20 j) i

def lowSign20 (s : Nat) : List Gate :=
  [.cx (e0P20 s + 3) 1560, .cx 1559 1560, .pop (e0P20 s + 3) (e0P20 s + 4) 1559]

def oddRead20 (j : Fin 10) (v : BasisState) : List Bool :=
  (List.range 20).map fun i => !v ((ports20 j).g + i)

def parityBits20 (p : LeaveSelector.Ports) (v : BasisState) : List Bool :=
  (List.range 20).map fun i => v (p.g + i)

private theorem scan20_emitted : ∀ j : Fin 10,
    GateMirror.forward (fix0P20 (start20 j) (sbP20 (start20 j))) =
      RailPair.scan (a0P20 (start20 j) + 20) (b0P20 (start20 j) + 20) (start20 j + 35)
        (e0P20 (start20 j) + 5) (scanPairs20 j) := by
  decide +kernel

private theorem scan20_layout : ∀ j : Fin 10,
    ScanGeometry (a0P20 (start20 j) + 20) (b0P20 (start20 j) + 20) (start20 j + 35)
      (e0P20 (start20 j) + 5) (scanPairs20 j) := by
  intro j; constructor <;> revert j <;> decide +kernel

private theorem scan20_ports : ∀ j : Fin 10,
    (scanPairs20 j).map Prod.fst = ((IntegerPacket.ports (shape20 j) 20).a.drop (sbP20 (start20 j))).map (windowNet20 j) ∧
    (scanPairs20 j).map Prod.snd = ((IntegerPacket.ports (shape20 j) 20).b.drop (sbP20 (start20 j))).map (windowNet20 j) ∧
    a0P20 (start20 j) + 20 = windowNet20 j (IntegerPacket.ports (shape20 j) 20).aSign ∧
    b0P20 (start20 j) + 20 = windowNet20 j (IntegerPacket.ports (shape20 j) 20).bSign ∧
    start20 j + 35 = windowNet20 j (IntegerPacket.ports (shape20 j) 20).previous ∧
    sbP20 (start20 j) ≤ (IntegerPacket.ports (shape20 j) 20).a.length ∧
    sbP20 (start20 j) ≤ (IntegerPacket.ports (shape20 j) 20).b.length := by
  decide +kernel

/-- Mask release (moved up from the restore section: `fix2P20` now ends with it). -/
def releaseMaskP20 (j : Fin 10) : Program :=
  GateMirror.forward [.pop (b0P20 (start20 j) - 1) 1557 1558, .cx (a0P20 (start20 j) - 1) 1557, .x 1557]

/-- Margin-21 glue G2 inside the long latch of `fix2P20`: `latch ^= allzero ∧ (side ⊕ (far ∧ rec₀))`. -/
def latchG2_20 (j : Fin 10) : Program :=
  PortalAnd.latchMid true 1556 (b0P20 (start20 j) - 1) (longPairs20s j)
    (fun top => PortalAnd.orFlag (e0P20 (start20 j) + 4) (e0P20 (start20 j) + 3)
      (OB5.sig (start20 j + 19) (start20 j + 1044)) 1576 top 1556)

/-- The G2 wires sit off the latch chain (and off its temp 1576). -/
theorem glue_layout20 : ∀ j : Fin 10,
    (1556 :: (b0P20 (start20 j) - 1) :: PortalAnd.sites (longPairs20s j)).Nodup ∧
    e0P20 (start20 j) + 4 ∉ 1556 :: (b0P20 (start20 j) - 1) :: PortalAnd.sites (longPairs20s j) ∧
    e0P20 (start20 j) + 3 ∉ 1556 :: (b0P20 (start20 j) - 1) :: PortalAnd.sites (longPairs20s j) ∧
    OB5.sig (start20 j + 19) (start20 j + 1044) ∉ 1556 :: (b0P20 (start20 j) - 1) :: PortalAnd.sites (longPairs20s j) ∧
    (1576 : Wire) ∉ 1556 :: (b0P20 (start20 j) - 1) :: PortalAnd.sites (longPairs20s j) ∧
    e0P20 (start20 j) + 4 ≠ 1576 ∧ e0P20 (start20 j) + 3 ≠ 1576 ∧ OB5.sig (start20 j + 19) (start20 j + 1044) ≠ 1576 := by
  decide +kernel

theorem latchG2_20_run (j : Fin 10) (s : State) (m : List Bool)
    (clean : ∀ p ∈ longPairs20s j, s.basis p.2 = false) (c76 : s.basis 1576 = false) :
    run (latchG2_20 j) m s = ⟨s.phase, writeBit s.basis 1556 (s.basis 1556 ^^
      (PortalAnd.digits (b0P20 (start20 j) - 1) (longPairs20s j)).any s.basis ^^
      (!(PortalAnd.digits (b0P20 (start20 j) - 1) (longPairs20s j)).any s.basis &&
        (s.basis (e0P20 (start20 j) + 4) ^^ (s.basis (e0P20 (start20 j) + 3) &&
          s.basis (OB5.sig (start20 j + 19) (start20 j + 1044))))))⟩ := by
  obtain ⟨gn, gs, gf, gr, gt, gsT, gfT, grT⟩ := glue_layout20 j
  exact PortalAnd.run_latchMid true 1556 (b0P20 (start20 j) - 1) _ _ _ 1576 (longPairs20s j)
    gn gs gf gr gt gsT gfT grT s m clean c76

/-- `fix2P20` with the glue: long latch with G2 inside ++ mask ++ companion erase ++ mask release. -/
private theorem fix2_20_parts : ∀ j : Fin 10,
    GateMirror.forward (fix2P20 (start20 j) (sbP20 (start20 j))) =
      latchG2_20 j ++ (maskP20 j ++ (Companion.eraseM (fullA20s j) (fullM20s j) fullC19 1556 1558 ++ releaseMaskP20 j)) := by
  decide +kernel

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20.long20s_layout
private theorem full20s_geometry : ∀ j : Fin 10,
    Companion.Geometry (fullA20s j) (fullM20s j) fullC19 1556 1558 := by
  intro j; constructor <;> revert j <;> decide +kernel

theorem entry20_dest : ∀ j : Fin 10, (entryLeave20 (start20 j)).all (fun g =>
    (decide (a0P20 (start20 j) - 1 ≤ GateMirror.target g) && decide (GateMirror.target g ≤ a0P20 (start20 j) + 20)) ||
    (decide (b0P20 (start20 j) - 1 ≤ GateMirror.target g) && decide (GateMirror.target g ≤ b0P20 (start20 j) + 20)) ||
    (decide (start20 j + 16 ≤ GateMirror.target g) && decide (GateMirror.target g ≤ start20 j + 35)) ||
    (decide (1556 ≤ GateMirror.target g) && decide (GateMirror.target g ≤ 1578)) ||
    decide (GateMirror.target g = e0P20 (start20 j) + 5)) = true := by
  decide +kernel

theorem forward_map_dest (gs : List Gate) :
    (GateMirror.forward gs).map destination = gs.map GateMirror.target := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [GateMirror.forward, List.map_cons] at ih ⊢
    rw [ih]; cases g <;> rfl

theorem entry20_keep (j : Fin 10) (q : Nat)
    (hq : ¬ ((a0P20 (start20 j) - 1 ≤ q ∧ q ≤ a0P20 (start20 j) + 20) ∨
      (b0P20 (start20 j) - 1 ≤ q ∧ q ≤ b0P20 (start20 j) + 20) ∨
      (start20 j + 16 ≤ q ∧ q ≤ start20 j + 35) ∨
      (1556 ≤ q ∧ q ≤ 1578) ∨ q = e0P20 (start20 j) + 5)) (s : State) (m : List Bool) :
    (run (GateMirror.forward (entryLeave20 (start20 j))) m s).basis q = s.basis q := by
  apply LeaveReadoutFrame.preserved
  intro hm
  rw [forward_map_dest] at hm
  obtain ⟨g, hg, e⟩ := List.mem_map.mp hm
  have h := List.all_eq_true.mp (entry20_dest j) g hg
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [e] at h; exact hq (by unfold Wire at *; omega)

theorem fix1_20_forward (j : Fin 10) :
    GateMirror.forward (leaveFix1_20 (start20 j)) = notRegister (history20 j) := rfl

private theorem history20_nodup (j : Fin 10) : (history20 j).Nodup :=
  List.Nodup.map (fun _ _ e => Nat.add_left_cancel e) List.nodup_range

private theorem flip20_dest (j : Fin 10) (q : Wire) (hq : q < start20 j + 16 ∨ start20 j + 35 < q) :
    q ∉ (GateMirror.forward (leaveFix1_20 (start20 j))).map destination := by
  rw [fix1_20_forward]
  simp only [history20, notRegister, List.map_map, List.mem_map, List.mem_range, not_exists, not_and]
  intro i hi e; simp only [Function.comp, destination] at e; unfold Wire at *; omega

theorem inputScan20_result (j : Fin 10) (s : State) (tape : List Bool) (u v : Nat)
    (G sg : Bool) (ready : onRails20 j 20 (SkywalkRails.encode G sg u v) s.basis)
    (fresh : s.basis (e0P20 (start20 j) + 5) = false) :
    let t := run (GateMirror.forward (fix0P20 (start20 j) (sbP20 (start20 j)))) tape s
    let e := PortalValues.negative sg u
    t.phase = s.phase ∧ t.basis (e0P20 (start20 j) + 5) = e ∧
      (∀ i < 22, t.basis (a0P20 (start20 j) - 1 + i) = ((u + v) / 2 ^ sbP20 (start20 j)).testBit i ∧
        t.basis (b0P20 (start20 j) - 1 + i) = ((u - e.toNat) / 2 ^ sbP20 (start20 j)).testBit i) ∧
      ∀ q, q ≠ e0P20 (start20 j) + 5 → q ∉ RailPair.sites (scanPairs20 j) → t.basis q = s.basis q := by
  obtain ⟨pl, pr, pa, pb, pg, la, lb⟩ := scan20_ports j
  rw [scan20_emitted j]
  let L := IntegerPacket.ports (shape20 j) 20
  let e := PortalValues.negative sg u
  have gh : mappedBasis20 j s.basis L.previous = G := by
    have eq := ready.2.2.1; cases G <;> exact eq
  have math := signedWords L G sg u v (mappedBasis20 j s.basis) ready.1 ready.2.1 gh
  have gg : s.basis (start20 j + 35) = G := pg ▸ gh
  have ss : (s.basis (a0P20 (start20 j) + 20) ^^ s.basis (b0P20 (start20 j) + 20)) = e := by
    rw [pa, pb]; exact math.2.1
  have act := RailPair.scan_run _ _ _ _ _ (scan20_layout j) s tape fresh
  have vals := scan_values _ _ _ _ _ (scan20_layout j) s tape fresh
  dsimp only at vals act ⊢
  set st := run (RailPair.scan (a0P20 (start20 j) + 20) (b0P20 (start20 j) + 20) (start20 j + 35)
    (e0P20 (start20 j) + 5) (scanPairs20 j)) tape s
  have hout : st.basis (e0P20 (start20 j) + 5) = e ∧
      regValue ((scanPairs20 j).map Prod.fst) st.basis = (u + v) / 2 ^ sbP20 (start20 j) ∧
      regValue ((scanPairs20 j).map Prod.snd) st.basis = (u - e.toNat) / 2 ^ sbP20 (start20 j) := by
    refine ⟨act.2.1.trans ss, ?_⟩
    rw [gg, ss] at vals
    rw [pl, pr] at vals ⊢
    simp only [unroute, shiftedValue, la, lb] at vals ⊢
    obtain ⟨pos, mag⟩ := math.2.2
    cases G <;> simp only [wordPos, wordSigned, ite_true, Bool.false_eq_true, ite_false] at pos mag vals
    all_goals exact ⟨vals.1.trans (congrArg (· / 2 ^ sbP20 (start20 j)) pos),
      vals.2.trans (congrArg (· / 2 ^ sbP20 (start20 j)) mag)⟩
  refine ⟨act.1, hout.1, ?_, act.2.2.1⟩
  intro i hi
  have g1 : ((scanPairs20 j).map Prod.fst).getD i 0 = a0P20 (start20 j) - 1 + i := by
    simp [scanPairs20, List.getD_eq_getElem?_getD, hi]
  have g2 : ((scanPairs20 j).map Prod.snd).getD i 0 = b0P20 (start20 j) - 1 + i := by
    simp [scanPairs20, List.getD_eq_getElem?_getD, hi]
  have len1 : ((scanPairs20 j).map Prod.fst).length = 22 := by simp [scanPairs20]
  have len2 : ((scanPairs20 j).map Prod.snd).length = 22 := by simp [scanPairs20]
  have hb1 := HighBankAdjust.bit_read ((scanPairs20 j).map Prod.fst) i st.basis (by rw [len1]; exact hi)
  have hb2 := HighBankAdjust.bit_read ((scanPairs20 j).map Prod.snd) i st.basis (by rw [len2]; exact hi)
  rw [g1, hout.2.1] at hb1; rw [g2, hout.2.2] at hb2
  exact ⟨hb1, hb2⟩

attribute [local irreducible] run SkywalkNat.step fix0P20 leaveFix1_20 fix2P20 latch Companion.eraseM in
/-- The G2 flag wires are outside the entry's scan / history / sign frame. -/
theorem glue_entry_frame20 : ∀ j : Fin 10,
    ((e0P20 (start20 j) + 3 < start20 j + 16 ∨ start20 j + 35 < e0P20 (start20 j) + 3) ∧
      e0P20 (start20 j) + 3 ≠ e0P20 (start20 j) + 5 ∧ e0P20 (start20 j) + 3 ∉ RailPair.sites (scanPairs20 j)) ∧
    ((e0P20 (start20 j) + 4 < start20 j + 16 ∨ start20 j + 35 < e0P20 (start20 j) + 4) ∧
      e0P20 (start20 j) + 4 ≠ e0P20 (start20 j) + 5 ∧ e0P20 (start20 j) + 4 ∉ RailPair.sites (scanPairs20 j)) ∧
    ((OB5.sig (start20 j + 19) (start20 j + 1044) < start20 j + 16 ∨
        start20 j + 35 < OB5.sig (start20 j + 19) (start20 j + 1044)) ∧
      OB5.sig (start20 j + 19) (start20 j + 1044) ≠ e0P20 (start20 j) + 5 ∧
      OB5.sig (start20 j + 19) (start20 j + 1044) ∉ RailPair.sites (scanPairs20 j)) := by
  decide +kernel

/-- Margin 21: the entry run (scan, history flip, G2 latch, mask, companion erase, mask release). The latch carries
the far-and-farKey-0 corner `K` (G2); the borrow pair is released and recomputed later by `borrowG4_20` (G4). -/
theorem entry20_core (j : Fin 10) (s : State) (m : List Bool) (z : SkywalkNat.State)
    (G sg : Bool) (small : Small20 (sbP20 (start20 j)) z)
    (ready : onRails20 j 20 (SkywalkRails.encode G sg
      (SkywalkNat.step^[20] (Shadow.reduced (sbP20 (start20 j)) 20 z)).u
      (SkywalkNat.step^[20] (Shadow.reduced (sbP20 (start20 j)) 20 z)).v) s.basis)
    (fresh : s.basis (e0P20 (start20 j) + 5) = false)
    (scratch : ∀ q ∈ 1556 :: 1557 :: 1558 :: fullC20, s.basis q = false)
    (temp : ∀ p ∈ longPairs20 j, s.basis p.2 = false)
    (K : Prop) [Decidable K]
    (hK : K → ¬ 2 ^ sbP20 (start20 j) ≤ (SkywalkNat.step^[20] (Shadow.reduced (sbP20 (start20 j)) 20 z)).u -
        (PortalValues.negative sg (SkywalkNat.step^[20] (Shadow.reduced (sbP20 (start20 j)) 20 z)).u).toNat →
      (SkywalkNat.step^[20] (Shadow.reduced (sbP20 (start20 j)) 20 z)).u +
        (SkywalkNat.step^[20] (Shadow.reduced (sbP20 (start20 j)) 20 z)).v < 2 * 2 ^ sbP20 (start20 j))
    (flag : (s.basis (e0P20 (start20 j) + 4) ^^ (s.basis (e0P20 (start20 j) + 3) &&
      s.basis (OB5.sig (start20 j + 19) (start20 j + 1044)))) = decide K) :
    let a := SkywalkNat.step^[20] (Shadow.reduced (sbP20 (start20 j)) 20 z)
    let e := PortalValues.negative sg a.u
    let out := run (GateMirror.forward (entryLeave20 (start20 j))) m s
    out.phase = s.phase ∧ regValue (fullM20 j) out.basis = 0 ∧ out.basis (e0P20 (start20 j) + 5) = e ∧
      out.basis 1556 = decide (2 ^ sbP20 (start20 j) ≤ a.u - e.toNat ∨ K) ∧
      (out.basis 1557 = false ∧ out.basis 1558 = false) ∧
      (∀ i < 22, out.basis (a0P20 (start20 j) - 1 + i) = ((a.u + a.v) / 2 ^ sbP20 (start20 j)).testBit i) ∧
      ∀ q, q ∉ 1556 :: 1557 :: 1558 :: fullM20 j → (q < start20 j + 16 ∨ start20 j + 35 < q) →
        q ≠ e0P20 (start20 j) + 5 → q ∉ RailPair.sites (scanPairs20 j) → out.basis q = s.basis q := by
  have hg := geom20_facts j; dsimp only at hg
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have he0 : e0P20 (start20 j) = 1579 + sbP20 (start20 j) := rfl
  intro a e out
  have scanActual := inputScan20_result j s m a.u a.v G sg ready fresh
  generalize hu : run (GateMirror.forward (fix0P20 (start20 j) (sbP20 (start20 j)))) m s = u at scanActual
  generalize ht : m.drop (measurementCount (GateMirror.forward (fix0P20 (start20 j) (sbP20 (start20 j))))) = t
  generalize hv : run (GateMirror.forward (leaveFix1_20 (start20 j))) t u = v
  have hist (q : Wire) (hq : q < start20 j + 16 ∨ start20 j + 35 < q) : v.basis q = u.basis q := by
    rw [← hv]; exact preserved _ _ _ _ (flip20_dest j q hq)
  have vphase : v.phase = u.phase := by
    rw [← hv, fix1_20_forward, notRegister_correct _ (history20_nodup j)]
  have outputBits (i : Nat) (hi : i < 22) :
      v.basis (a0P20 (start20 j) - 1 + i) = ((a.u + a.v) / 2 ^ sbP20 (start20 j)).testBit i ∧
      v.basis (b0P20 (start20 j) - 1 + i) = ((a.u - e.toNat) / 2 ^ sbP20 (start20 j)).testBit i := by
    rw [hist _ (Or.inr (by unfold Wire; omega)), hist _ (Or.inr (by unfold Wire; omega))]
    exact scanActual.2.2.1 i hi
  have same (q : Wire) (h1q : q < start20 j + 16 ∨ start20 j + 35 < q) (h2q : q ≠ e0P20 (start20 j) + 5)
      (h3q : q ∉ RailPair.sites (scanPairs20 j)) : v.basis q = s.basis q :=
    (hist _ h1q).trans (scanActual.2.2.2 _ h2q h3q)
  have scanLt : ∀ q ∈ RailPair.sites (scanPairs20 j), (q : Nat) < 1556 := by
    intro q hq
    obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl <;> unfold Wire <;> omega
  have away (q : Nat) (hq : 1556 ≤ q ∧ q ≤ 1602) :
      (q < start20 j + 16 ∨ start20 j + 35 < q) ∧ q ≠ e0P20 (start20 j) + 5 ∧
        q ∉ RailPair.sites (scanPairs20 j) :=
    ⟨Or.inr (by omega), by omega, fun hm => by have hlt := scanLt q hm; unfold Wire at *; omega⟩
  have clean : ∀ q ∈ 1556 :: 1557 :: 1558 :: fullC20, v.basis q = false := by
    intro q h
    have hr : 1556 ≤ q ∧ q ≤ 1602 := by
      simp only [List.mem_cons, fullC20, List.mem_map, List.mem_range] at h
      rcases h with rfl | rfl | rfl | ⟨i, hi, rfl⟩ <;> (unfold Wire at *; omega)
    obtain ⟨a1, a2, a3⟩ := away q hr
    rw [same q a1 a2 a3]; exact scratch _ h
  have temps : ∀ p ∈ longPairs20s j, v.basis p.2 = false := by
    intro p h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h; rw [List.mem_range] at hi
    have hr : 1556 ≤ (1557 + i : Nat) ∧ (1557 + i : Nat) ≤ 1602 := by omega
    obtain ⟨a1, a2, a3⟩ := away _ hr
    rw [same _ a1 a2 a3]
    exact temp _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
  have c76 : v.basis 1576 = false := clean _ (by
    simp only [List.mem_cons, fullC20, List.mem_map, List.mem_range]; right; right; right; exact ⟨17, by omega, rfl⟩)
  have tight : (a.u + a.v) / 2 ^ sbP20 (start20 j) < 2 ^ 21 := inputTight21 (sbP20 (start20 j)) z small.1
  have magFit : (a.u - e.toNat) / 2 ^ sbP20 (start20 j) < 2 ^ 22 :=
    lt_of_le_of_lt (Nat.div_le_div_right (Nat.le_trans (Nat.sub_le a.u e.toNat) (Nat.le_add_right a.u a.v)))
      (lt_trans tight (by decide))
  have se : e.toNat ≤ 1 := by cases e <;> decide
  have su : e.toNat ≤ a.u := by
    by_cases h : 0 < a.u
    · cases e; exact Nat.zero_le _; exact Nat.succ_le_of_lt h
    · simp [e, PortalValues.negative, h]
  have smallA : min a.u a.v < 2 ^ sbP20 (start20 j) := by
    have hsm : min (step^[20] z).u (step^[20] z).v < 2 ^ sbP20 (start20 j) := small.2
    obtain ⟨ga, gc, hgu, hgv⟩ := limbGaps21_shadow7 (sbP20 (start20 j)) z small.1
    change min a.u a.v < 2 ^ sbP20 (start20 j)
    have : a.u ≤ (step^[20] z).u ∧ a.v ≤ (step^[20] z).v := by dsimp only [a]; omega
    omega
  have topA : v.basis (a0P20 (start20 j) + 20) = false := by
    have h := (outputBits 21 (by decide)).1
    rw [show a0P20 (start20 j) - 1 + 21 = a0P20 (start20 j) + 20 by omega] at h
    rw [h]; exact Nat.testBit_eq_false_of_lt tight
  have topM : v.basis (b0P20 (start20 j) + 20) = false := by
    have h := (outputBits 21 (by decide)).2
    rw [show b0P20 (start20 j) - 1 + 21 = b0P20 (start20 j) + 20 by omega] at h
    rw [h]; exact Nat.testBit_eq_false_of_lt (lt_of_le_of_lt (Nat.div_le_div_right (by omega)) tight)
  have dlen : (PortalAnd.digits (b0P20 (start20 j) - 1) (longPairs20 j)).length = 22 := by
    simp [PortalAnd.digits, longPairs20]
  have magV := EnterProof.value_of_bits (PortalAnd.digits (b0P20 (start20 j) - 1) (longPairs20 j)) v.basis
    ((a.u - e.toNat) / 2 ^ sbP20 (start20 j)) (by
      intro i hi; rw [dlen] at hi
      have gm : (PortalAnd.digits (b0P20 (start20 j) - 1) (longPairs20 j)).getD i 0 = b0P20 (start20 j) - 1 + i := by
        rcases i with _ | i
        · simp [PortalAnd.digits]
        · have : i < 21 := by omega
          simp [PortalAnd.digits, longPairs20, List.getD_eq_getElem?_getD, this]; unfold Wire; omega
      rw [gm]; exact (outputBits i hi).2)
  rw [dlen, Nat.mod_eq_of_lt magFit] at magV
  have pos : 0 < 2 ^ sbP20 (start20 j) := Nat.two_pow_pos _
  have hrow := inputRow19 (sbP20 (start20 j)) z small.1
  have topM19 : v.basis (b0P20 (start20 j) + 19) = false := by
    have h := (outputBits 20 (by decide)).2
    rw [show b0P20 (start20 j) - 1 + 20 = b0P20 (start20 j) + 19 by omega] at h
    rw [h]; exact Nat.testBit_eq_false_of_lt ((Nat.div_lt_iff_lt_mul pos).mpr (lt_of_le_of_lt (Nat.sub_le _ _) hrow.1))
  have dLong : (PortalAnd.digits (b0P20 (start20 j) - 1) (longPairs20s j)).any v.basis =
      decide (2 ^ sbP20 (start20 j) ≤ a.u - e.toNat) := by
    have d0 : (PortalAnd.digits (b0P20 (start20 j) - 1) (longPairs20 j)).any v.basis =
        decide (2 ^ sbP20 (start20 j) ≤ a.u - e.toNat) := by
      rw [any_positive, magV]; simp only [Nat.div_pos_iff, pos, true_and]
    rw [← d0]
    have hsp : longPairs20 j = longPairs20s j ++ [(b0P20 (start20 j) + 19, 1557 + 19), (b0P20 (start20 j) + 20, 1557 + 20)] := by
      simp only [longPairs20, longPairs20s, show (21 : Nat) = 19 + 1 + 1 from rfl, List.range_succ,
        List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
    simp only [hsp, PortalAnd.digits, List.map_append, List.map_cons, List.map_nil, List.any_cons, List.any_append,
      List.any_nil, topM19, topM, Bool.or_false]
  have dBor : (v.basis (b0P20 (start20 j) - 1) && !v.basis (a0P20 (start20 j) - 1)).toNat =
      upperBorrow (2 ^ sbP20 (start20 j)) a.u a.v e.toNat := by
    have bs := outputBits 0 (by decide); simp only [Nat.add_zero] at bs
    rw [bs.1, bs.2]; exact borrowBit (2 ^ sbP20 (start20 j)) a.u a.v e.toNat pos
  have half2 : ∀ x : Nat, x / 2 ^ (sbP20 (start20 j) + 1) = (x / 2 ^ sbP20 (start20 j)) / 2 ^ 1 := fun x => by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have dA : regValue (fullA20 j) v.basis = ((a.u + a.v) / 2 ^ (sbP20 (start20 j) + 1)) % 2 ^ 21 := by
    apply EnterProof.value_of_bits (fullA20 j); intro i hi
    have hl : (fullA20 j).length = 21 := by simp [fullA20]
    rw [hl] at hi
    have gm : (fullA20 j).getD i 0 = a0P20 (start20 j) - 1 + (i + 1) := by
      simp [fullA20, List.getD_eq_getElem?_getD, hi]; unfold Wire; omega
    rw [gm, half2, Nat.testBit_div_two_pow, Nat.add_comm i 1]; exact (outputBits (1 + i) (by omega)).1
  have dM : regValue (fullM20 j) v.basis = ((a.u - e.toNat) / 2 ^ (sbP20 (start20 j) + 1)) % 2 ^ 21 := by
    apply EnterProof.value_of_bits (fullM20 j); intro i hi
    have hl : (fullM20 j).length = 21 := by simp [fullM20]
    rw [hl] at hi
    have gm : (fullM20 j).getD i 0 = b0P20 (start20 j) - 1 + (i + 1) := by
      simp [fullM20, List.getD_eq_getElem?_getD, hi]; unfold Wire; omega
    rw [gm, half2, Nat.testBit_div_two_pow, Nat.add_comm i 1]; exact (outputBits (1 + i) (by omega)).2
  -- the G2 flag is read untouched by the scan and the history flip
  obtain ⟨g3, g4, gr⟩ := glue_entry_frame20 j
  have flagV : (v.basis (e0P20 (start20 j) + 4) ^^ (v.basis (e0P20 (start20 j) + 3) &&
      v.basis (OB5.sig (start20 j + 19) (start20 j + 1044)))) = decide K := by
    rw [same _ g4.1 g4.2.1 g4.2.2, same _ g3.1 g3.2.1 g3.2.2, same _ gr.1 gr.2.1 gr.2.2]; exact flag
  -- Execute fix2P20 = latchG2_20 ++ maskP20 ++ eraseM ++ releaseMaskP20
  let tape2 := t.drop (measurementCount (GateMirror.forward (leaveFix1_20 (start20 j))))
  have hout : out = run (GateMirror.forward (fix2P20 (start20 j) (sbP20 (start20 j)))) tape2 v := by
    show run (GateMirror.forward ((fix0P20 (start20 j) (sbP20 (start20 j)) ++ leaveFix1_20 (start20 j)) ++
      fix2P20 (start20 j) (sbP20 (start20 j)))) m s = _
    rw [forward_app, run_append, run_take, forward_app, run_append, run_take, hu, ht, hv,
      measurementCount_append, ← List.drop_drop, ht]
  rw [hout, fix2_20_parts j, run_append, run_take, run_append, run_take, run_append, run_take]
  have orK : ∀ P : Prop, ∀ [Decidable P], (false ^^ decide P ^^ (!decide P && decide K)) = decide (P ∨ K) := by
    intro P _; by_cases hP : P <;> by_cases hK' : K <;> simp [hP, hK']
  let l : State := ⟨v.phase, writeBit v.basis 1556 (decide (2 ^ sbP20 (start20 j) ≤ a.u - e.toNat ∨ K))⟩
  have lrun : run (latchG2_20 j) tape2 v = l := by
    rw [latchG2_20_run j v tape2 temps c76, dLong, clean _ (by simp), flagV, orK]
  rw [lrun]
  generalize htp1 : tape2.drop (measurementCount (latchG2_20 j)) = tp1
  have baseL (q : Wire) (hq : q ≠ 1556) : l.basis q = v.basis q := by simp [l, writeBit, hq]
  have ndM : [a0P20 (start20 j) - 1, b0P20 (start20 j) - 1, (1557 : Wire), 1558].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
      not_or, not_false_eq_true]; unfold Wire; omega
  let w : State := ⟨l.phase, writeBit (writeBit l.basis 1557 (!l.basis (a0P20 (start20 j) - 1))) 1558
    (l.basis (b0P20 (start20 j) - 1) && !l.basis (a0P20 (start20 j) - 1))⟩
  have mo : run (maskP20 j) tp1 l = w :=
    mask_open (a0P20 (start20 j) - 1) (b0P20 (start20 j) - 1) 1557 1558 l tp1 ndM
      ((baseL _ (by decide)).trans (clean _ (by simp))) ((baseL _ (by decide)).trans (clean _ (by simp)))
  rw [mo]
  have keptW (q : Wire) (hq : q ∉ [1556, 1557, 1558]) : w.basis q = v.basis q := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp only [w, writeBit, Function.update, hq.2.1, hq.2.2, dif_neg, not_false_eq_true]; exact baseL q hq.1
  have isLong : w.basis 1556 = decide (2 ^ sbP20 (start20 j) ≤ a.u - e.toNat ∨ K) := by simp [w, l, writeBit]
  have borrow : (w.basis 1558).toNat = upperBorrow (2 ^ sbP20 (start20 j)) a.u a.v e.toNat := by
    simp only [w, writeBit, Function.update_self]
    rw [baseL _ (by unfold Wire; omega), baseL _ (by unfold Wire; omega)]; exact dBor
  have sameW (rs : List Wire) (ok : ∀ q ∈ rs, q ∉ [1556, 1557, 1558]) : regValue rs w.basis = regValue rs v.basis :=
    (regValue_eq_iff _ _ _).mpr (fun q h => keptW q (ok q h))
  have aOut : ∀ q ∈ fullA20 j, q ∉ [1556, 1557, 1558] := by
    intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; unfold Wire; omega
  have mOut : ∀ q ∈ fullM20 j, q ∉ [1556, 1557, 1558] := by
    intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; unfold Wire; omega
  have mlen : (fullM20 j).length = 21 := by simp [fullM20]
  have hK' : K → ¬ 2 ^ sbP20 (start20 j) ≤ a.u - e.toNat → a.u + a.v < 2 * 2 ^ sbP20 (start20 j) := hK
  have cond21 : (regValue (fullM20 j) w.basis + (w.basis 1558).toNat) % 2 ^ (fullM20 j).length =
      copyValue (some 1556) w.basis (regValue (fullA20 j) w.basis) := by
    rw [sameW (fullM20 j) mOut, sameW (fullA20 j) aOut, dA, dM, borrow, mlen]
    have twice : 2 * 2 ^ sbP20 (start20 j) = 2 ^ (sbP20 (start20 j) + 1) := by rw [Nat.pow_succ]; omega
    have calcV := LeaveShadowRails.upper_clear_or (2 ^ sbP20 (start20 j)) a.u a.v e.toNat (2 ^ 21) pos se su smallA K hK'
    rw [twice] at calcV
    simpa only [copyValue, isLong, decide_eq_true_eq] using calcV
  have fAsp : fullA20 j = fullA21 j ++ [a0P20 (start20 j) + 20] := by
    simp only [fullA20, fullA21, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  have fMsp : fullM20 j = fullM21 j ++ [b0P20 (start20 j) + 20] := by
    simp only [fullM20, fullM21, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  have wA : w.basis (a0P20 (start20 j) + 20) = false :=
    (keptW _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; unfold Wire; omega)).trans topA
  have wM : w.basis (b0P20 (start20 j) + 20) = false :=
    (keptW _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; unfold Wire; omega)).trans topM
  have rA : regValue (fullA20 j) w.basis = regValue (fullA21 j) w.basis := by
    rw [fAsp, regValue_append]; simp [regValue, wA]
  have rM : regValue (fullM20 j) w.basis = regValue (fullM21 j) w.basis := by
    rw [fMsp, regValue_append]; simp [regValue, wM]
  have alen21 : (fullA21 j).length = 20 := by simp [fullA21]
  have mlen21 : (fullM21 j).length = 20 := by simp [fullM21]
  have bA := regValue_lt (fullA21 j) w.basis; rw [alen21] at bA
  have bM := regValue_lt (fullM21 j) w.basis; rw [mlen21] at bM
  have b1 : (w.basis 1558).toNat ≤ 1 := by cases w.basis 1558 <;> decide
  have cond20 : (regValue (fullM21 j) w.basis + (w.basis 1558).toNat) % 2 ^ (fullM21 j).length =
      copyValue (some 1556) w.basis (regValue (fullA21 j) w.basis) := by
    rw [rM, rA, mlen] at cond21; rw [mlen21]
    simp only [copyValue] at cond21 ⊢; split_ifs at cond21 ⊢ <;> omega
  have fAsp20 : fullA21 j = fullA20s j ++ [a0P20 (start20 j) + 19] := by
    simp only [fullA21, fullA20s, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  have fMsp20 : fullM21 j = fullM20s j ++ [b0P20 (start20 j) + 19] := by
    simp only [fullM21, fullM20s, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  have wM19 : w.basis (b0P20 (start20 j) + 19) = false :=
    (keptW _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; unfold Wire; omega)).trans topM19
  have rM20 : regValue (fullM21 j) w.basis = regValue (fullM20s j) w.basis := by
    rw [fMsp20, regValue_append]; simp [regValue, wM19]
  have alen20s : (fullA20s j).length = 19 := by simp [fullA20s]
  have mlen20s : (fullM20s j).length = 19 := by simp [fullM20s]
  have bA20 := regValue_lt (fullA20s j) w.basis; rw [alen20s] at bA20
  have bM20 := regValue_lt (fullM20s j) w.basis; rw [mlen20s] at bM20
  have tightE : (2 ^ sbP20 (start20 j) ≤ a.u - e.toNat ∨ K) → (a.u + a.v) / 2 ^ sbP20 (start20 j) < 2 ^ 20 := by
    intro hl
    by_cases hlong : 2 ^ sbP20 (start20 j) ≤ a.u - e.toNat
    · exact (Nat.div_lt_iff_lt_mul pos).mpr (hrow.2 smallA (Nat.le_trans hlong (Nat.sub_le _ _)))
    · have lt := hK' (hl.resolve_left hlong) hlong
      have two : (a.u + a.v) / 2 ^ sbP20 (start20 j) < 2 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
      omega
  have cond19 : (regValue (fullM20s j) w.basis + (w.basis 1558).toNat) % 2 ^ (fullM20s j).length =
      copyValue (some 1556) w.basis (regValue (fullA20s j) w.basis) := by
    rw [rM20, mlen21] at cond20; rw [mlen20s]
    simp only [copyValue, isLong, decide_eq_true_eq] at cond20 ⊢
    split_ifs at cond20 ⊢ with hL
    · have wA19 : w.basis (a0P20 (start20 j) + 19) = false := by
        rw [keptW _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; unfold Wire; omega)]
        have hbit := (outputBits 20 (by decide)).1
        rw [show a0P20 (start20 j) - 1 + 20 = a0P20 (start20 j) + 19 by omega] at hbit
        rw [hbit]; exact Nat.testBit_eq_false_of_lt (tightE hL)
      have rA20 : regValue (fullA21 j) w.basis = regValue (fullA20s j) w.basis := by
        rw [fAsp20, regValue_append]; simp [regValue, wA19]
      rw [rA20] at cond20; omega
    · omega
  have cs19 : ∀ q ∈ fullC19, w.basis q = false := fun q h => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h; rw [List.mem_range] at hi
    have : (1559 + i : Wire) ∉ [1556, 1557, 1558] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; unfold Wire; omega
    exact (keptW _ this).trans (clean _ (by simp only [List.mem_cons, fullC20, List.mem_map, List.mem_range]; right; right; right; exact ⟨i, by omega, rfl⟩))
  have er := Companion.clearM (fullA20s j) (fullM20s j) fullC19 1556 1558 (full20s_geometry j) w
    (tp1.drop (measurementCount (maskP20 j))) cs19 cond19
  have m20sSub : ∀ q ∈ fullM20s j, q ∈ fullM20 j := fun q h => by rw [fMsp, fMsp20]; exact List.mem_append_left _ (List.mem_append_left _ h)
  have notInM20s : ∀ q : Wire, q ∉ fullM20 j → q ∉ fullM20s j := fun q h hm => h (m20sSub q hm)
  have topOut19 : b0P20 (start20 j) + 19 ∉ fullM20s j := by
    intro h; obtain ⟨i, hi, hx⟩ := List.mem_map.mp h; rw [List.mem_range] at hi; unfold Wire at hx; omega
  have topOut20 : b0P20 (start20 j) + 20 ∉ fullM20s j := by
    intro h; obtain ⟨i, hi, hx⟩ := List.mem_map.mp h; rw [List.mem_range] at hi; unfold Wire at hx; omega
  -- G1: release the mask pair 1557 / 1558 (untouched by the erase)
  generalize hE : run (Companion.eraseM (fullA20s j) (fullM20s j) fullC19 1556 1558)
    (tp1.drop (measurementCount (maskP20 j))) w = E at er
  have zero21 : regValue (fullM20 j) E.basis = 0 := by
    rw [fMsp, fMsp20, regValue_append, regValue_append, er.2.2]
    simp [regValue, (er.2.1 _ topOut19).trans wM19, (er.2.1 _ topOut20).trans wM]
  have mOut' : ∀ q, q ∈ [1556, 1557, 1558] → q ∉ fullM20s j := fun q hq hm => mOut q (m20sSub q hm) hq
  have E57 : E.basis 1557 = w.basis 1557 := er.2.1 1557 (mOut' 1557 (by simp))
  have E58 : E.basis 1558 = w.basis 1558 := er.2.1 1558 (mOut' 1558 (by simp))
  have nA : a0P20 (start20 j) - 1 ∉ fullM20s j := by
    intro h; obtain ⟨i, hi, hx⟩ := List.mem_map.mp h; rw [List.mem_range] at hi; unfold Wire at *; omega
  have nB : b0P20 (start20 j) - 1 ∉ fullM20s j := by
    intro h; obtain ⟨i, hi, hx⟩ := List.mem_map.mp h; rw [List.mem_range] at hi; unfold Wire at *; omega
  have EA : E.basis (a0P20 (start20 j) - 1) = w.basis (a0P20 (start20 j) - 1) := er.2.1 _ nA
  have EB : E.basis (b0P20 (start20 j) - 1) = w.basis (b0P20 (start20 j) - 1) := er.2.1 _ nB
  have hA57 : (a0P20 (start20 j) - 1 : Wire) ≠ 1557 := by unfold Wire; omega
  have hA58 : (a0P20 (start20 j) - 1 : Wire) ≠ 1558 := by unfold Wire; omega
  have hB57 : (b0P20 (start20 j) - 1 : Wire) ≠ 1557 := by unfold Wire; omega
  have hB58 : (b0P20 (start20 j) - 1 : Wire) ≠ 1558 := by unfold Wire; omega
  have wA1 : w.basis (a0P20 (start20 j) - 1) = l.basis (a0P20 (start20 j) - 1) := by
    simp only [w, writeBit, Function.update_of_ne hA58, Function.update_of_ne hA57]
  have wB1 : w.basis (b0P20 (start20 j) - 1) = l.basis (b0P20 (start20 j) - 1) := by
    simp only [w, writeBit, Function.update_of_ne hB58, Function.update_of_ne hB57]
  have w57 : w.basis 1557 = !l.basis (a0P20 (start20 j) - 1) := by
    simp only [w, writeBit, Function.update_of_ne (show (1557:Wire) ≠ 1558 by decide), Function.update_self]
  have w58 : w.basis 1558 = (l.basis (b0P20 (start20 j) - 1) && !l.basis (a0P20 (start20 j) - 1)) := by
    simp only [w, writeBit, Function.update_self]
  have rel := mask_close (a0P20 (start20 j) - 1) (b0P20 (start20 j) - 1) 1557 1558 E
    ((tp1.drop (measurementCount (maskP20 j))).drop
      (measurementCount (Companion.eraseM (fullA20s j) (fullM20s j) fullC19 1556 1558)))
    ndM (by rw [E57, EA, w57, wA1]) (by rw [E58, EB, E57, w57, w58, wB1])
  rw [show releaseMaskP20 j = [.measureX 1558 [] [.CZ (b0P20 (start20 j) - 1) 1557],
    .CX (a0P20 (start20 j) - 1) 1557, .X 1557] from rfl, rel]
  have relQ (q : Wire) (n7 : q ≠ 1557) (n8 : q ≠ 1558) :
      (writeBit (writeBit E.basis 1557 false) 1558 false) q = E.basis q := by
    simp [writeBit, Function.update, n7, n8]
  refine ⟨er.1.trans (vphase.trans scanActual.1), ?_, ?_, ?_, ⟨by simp [writeBit], by simp [writeBit]⟩, ?_, ?_⟩
  · dsimp only
    rw [show regValue (fullM20 j) (writeBit (writeBit E.basis 1557 false) 1558 false) = regValue (fullM20 j) E.basis from
      (regValue_eq_iff _ _ _).mpr (fun q h => relQ q (fun e => mOut q h (by simp [e])) (fun e => mOut q h (by simp [e])))]
    exact zero21
  · dsimp only
    rw [relQ (e0P20 (start20 j) + 5) (by unfold Wire; omega) (by unfold Wire; omega)]
    exact (er.2.1 _ (notInM20s _ (fun h => by
      obtain ⟨i, hi, e'⟩ := List.mem_map.mp h; rw [List.mem_range] at hi; unfold Wire at e'; omega))).trans
      ((keptW _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; unfold Wire; omega)).trans
        ((hist _ (Or.inr (by unfold Wire; omega))).trans scanActual.2.1))
  · dsimp only
    rw [relQ 1556 (by decide) (by decide)]
    exact (er.2.1 _ (notInM20s _ (fun h => mOut _ h (by simp)))).trans isLong
  · intro i hi
    have nM : a0P20 (start20 j) - 1 + i ∉ fullM20s j := by
      intro h; obtain ⟨k, hk, e'⟩ := List.mem_map.mp h; rw [List.mem_range] at hk; unfold Wire at *; omega
    dsimp only
    rw [relQ (a0P20 (start20 j) - 1 + i) (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
    exact (er.2.1 _ nM).trans ((keptW _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; unfold Wire at *; omega)).trans (outputBits i hi).1)
  · intro q hq h1q h2q h3q
    simp only [List.mem_cons, not_or] at hq
    dsimp only
    rw [relQ q hq.2.1 hq.2.2.1]
    exact (er.2.1 _ (notInM20s _ hq.2.2.2)).trans
      ((keptW _ (by simp [hq.1, hq.2.1, hq.2.2.1])).trans (same q h1q h2q h3q))

/-- Margin-21 glue: `entry20_core`'s `hK` for `K := far ∧ farKey20 = 0` (`key0EraseBound20`). -/
theorem glueBound20 (j : Fin 10) (z : SkywalkNat.State) (sg : Bool) (small : Small20 (sbP20 (start20 j)) z) :
    (far (sbP20 (start20 j)) 20 z ∧ farKey20 (sbP20 (start20 j)) z = 0) →
      ¬ 2 ^ sbP20 (start20 j) ≤ (step^[20] (reduced (sbP20 (start20 j)) 20 z)).u -
        (PortalValues.negative sg (step^[20] (reduced (sbP20 (start20 j)) 20 z)).u).toNat →
      (step^[20] (reduced (sbP20 (start20 j)) 20 z)).u + (step^[20] (reduced (sbP20 (start20 j)) 20 z)).v <
        2 * 2 ^ sbP20 (start20 j) := by
  intro K low
  exact key0EraseBound20 _ z (small.1 K.1) K.1 K.2 _
    (by cases PortalValues.negative sg (step^[20] (reduced (sbP20 (start20 j)) 20 z)).u <;> decide) low

theorem entry20_parity (j : Fin 10) (s : State) (m : List Bool) :
    parityBits20 (ports20 j) (run (GateMirror.forward (entryLeave20 (start20 j))) m s).basis = oddRead20 j s.basis := by
  have hg := geom20_facts j; dsimp only at hg
  have h1 : ∀ q ∈ history20 j, q ∉ (GateMirror.forward (fix0P20 (start20 j) (sbP20 (start20 j)))).map destination ∧
      q ∉ (GateMirror.forward (fix2P20 (start20 j) (sbP20 (start20 j)))).map destination := by
    have hall : ∀ k : Fin 10, (fix0P20 (start20 k) (sbP20 (start20 k)) ++ fix2P20 (start20 k) (sbP20 (start20 k))).all
        (fun g => decide (GateMirror.target g < start20 k + 16 ∨ start20 k + 35 < GateMirror.target g)) = true := by
      decide +kernel
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    constructor <;> (intro hm; rw [forward_map_dest] at hm; obtain ⟨g, hg', e⟩ := List.mem_map.mp hm)
    · have := of_decide_eq_true (List.all_eq_true.mp (hall j) g (List.mem_append_left _ hg'))
      rw [e] at this; unfold Wire at *; omega
    · have := of_decide_eq_true (List.all_eq_true.mp (hall j) g (List.mem_append_right _ hg'))
      rw [e] at this; unfold Wire at *; omega
  unfold parityBits20 oddRead20
  apply List.map_congr_left
  intro i hi; rw [List.mem_range] at hi
  have hq : (ports20 j).g + i ∈ history20 j := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  unfold entryLeave20
  rw [forward_app, run_append, run_take, preserved _ _ _ _ (h1 _ hq).2,
    forward_app, run_append, run_take, fix1_20_forward, notRegister_correct _ (history20_nodup j)]
  simp only [if_pos hq]
  rw [preserved _ _ _ _ (h1 _ hq).1]

private theorem erase21_away : ∀ j : Fin 10,
    ∀ q ∈ [a0P20 (start20 j) - 1, b0P20 (start20 j) - 1, (1557 : Wire), 1558],
      q ∉ (Companion.eraseM (fullA20s j) (fullM20s j) fullC19 1556 1558).map destination := by
  decide +kernel

/-! ### Section 2: 20-Tick Selector Physical Lifting & `MoveChain.moved` -/

open Selector20

def actualMode20 (b : Nat) (z : SkywalkNat.State) : Mode20 :=
  if far b 20 z then
    if 2 ^ b ≤ z.u then 1 else ⟨2 + wait 20 z.u, by have := wait_le 20 z.u; omega⟩
  else 0

def farMode20 (f u : Bool) (small : Nat) : Mode20 :=
  if f then if u then 1 else ⟨2 + wait 20 small, by have := wait_le 20 small; omega⟩ else 0

theorem mode20_flags (f u : Bool) (small : Nat) :
    left20 (farMode20 f u small) = (f && u) ∧
    right20 (farMode20 f u small) = (f && !u) ∧
    enabled20 (farMode20 f u small) = f ∧
    (f && !u = true → key20 (farMode20 f u small) = wait 20 small) := by
  cases f <;> cases u <;> simp [left20, right20, enabled20, key20, farMode20]
  omega

/-- Wire renaming from `canonPorts` (`g=100..119`, `u=200..220`, `crossing=300`, `near=301`) to `ports20 j`. -/
def σ20 (j : Fin 10) (q : Wire) : Wire :=
  if 100 ≤ q ∧ q < 120 then start20 j + 16 + (q - 100)
  else if 200 ≤ q ∧ q < 221 then a0P20 (start20 j) - 1 + (q - 200)
  else if q = 300 then e0P20 (start20 j) + 6
  else if q = 301 then e0P20 (start20 j) + 7
  else q

abbrev inDom20 (q : Wire) : Prop :=
  (100 ≤ q ∧ q < 120) ∨ (200 ≤ q ∧ q < 221) ∨ q = 300 ∨ q = 301 ∨ (1559 ≤ q ∧ q ≤ 1602)

theorem σ20_inj (j : Fin 10) {a b : Wire} (ha : inDom20 a) (hb : inDom20 b) (e : σ20 j a = σ20 j b) : a = b := by
  have hg := geom20_facts j; dsimp only at hg
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  unfold inDom20 at ha hb
  unfold σ20 at e
  unfold Wire at *
  split_ifs at e <;> omega

def mapOp (f : Wire → Wire) : Op → Op
  | .xor a t => .xor (f a) (f t)
  | .mix a b t => .mix (f a) (f b) (f t)
  | .save a b t => .save (f a) (f b) (f t)

theorem op_in_dom :
    (prepOps20 canonPorts ++ retireOps20 canonPorts).all (fun o =>
      decide (inDom20 o.dst) && o.args.all (fun a => decide (inDom20 a))) = true := by
  decide +kernel

theorem prep_map_eq (j : Fin 10) :
    (prepOps20 canonPorts).map (mapOp (σ20 j)) = prepOps20 (ports20 j) ∧
    (retireOps20 canonPorts).map (mapOp (σ20 j)) = retireOps20 (ports20 j) := by
  revert j; decide +kernel

theorem trace_congr {P : Wire → Prop} (l : List Op) (b1 b2 : BasisState)
    (hdom : ∀ o ∈ l, P o.dst ∧ ∀ a ∈ o.args, P a)
    (heq : ∀ x, P x → b1 x = b2 x) :
    ∀ x, P x → trace l b1 x = trace l b2 x := by
  induction l generalizing b1 b2 with
  | nil => intro x hx; exact heq x hx
  | cons hd tl iht =>
    intro x hx
    apply iht _ _ (fun o' h => hdom o' (List.mem_cons_of_mem _ h)) (fun y hy => ?_) x hx
    have hh := hdom hd List.mem_cons_self
    cases hd with
    | xor a t =>
      simp only [Op.step, Op.dst, Op.val, writeBit, Function.update]
      by_cases e : y = t
      · subst e; simp [heq y hy, heq a (hh.2 a (by simp [Op.args]))]
      · simp [e, heq y hy]
    | mix a b t =>
      simp only [Op.step, Op.dst, Op.val, writeBit, Function.update]
      by_cases e : y = t
      · subst e; simp [heq y hy, heq a (hh.2 a (by simp [Op.args])), heq b (hh.2 b (by simp [Op.args]))]
      · simp [e, heq y hy]
    | save a b t =>
      simp only [Op.step, Op.dst, Op.val, writeBit, Function.update]
      by_cases e : y = t
      · subst e; simp [heq y hy, heq a (hh.2 a (by simp [Op.args])), heq b (hh.2 b (by simp [Op.args]))]
      · simp [e, heq y hy]

theorem enter_mapOp (f : Wire → Wire) (P : Wire → Prop) (inj : ∀ x y, P x → P y → f x = f y → x = y)
    (ops : List Op) (hdom : ∀ o ∈ ops, P o.dst ∧ ∀ a ∈ o.args, P a)
    (v : BasisState) (q : Wire) (hq : P q) :
    trace (ops.map (mapOp f)) v (f q) = trace ops (fun w => v (f w)) q := by
  induction ops generalizing v with
  | nil => rfl
  | cons o os ih =>
    have ho := hdom o List.mem_cons_self
    have hrest : ∀ o' ∈ os, P o'.dst ∧ ∀ a ∈ o'.args, P a := fun o' h => hdom o' (List.mem_cons_of_mem _ h)
    change trace (os.map (mapOp f)) ((mapOp f o).step v) (f q) = trace os (o.step (fun w => v (f w))) q
    rw [ih hrest]
    refine trace_congr os _ _ hrest (fun x hx => ?_) q hq
    cases o with
    | xor a t =>
      simp only [mapOp, Op.step, Op.dst, Op.val, writeBit, Function.update]
      by_cases e : x = t
      · subst e; simp
      · have ne : f x ≠ f t := fun h => e (inj x t hx ho.1 h)
        simp [e, ne]
    | mix a b t =>
      simp only [mapOp, Op.step, Op.dst, Op.val, writeBit, Function.update]
      by_cases e : x = t
      · subst e; simp
      · have ne : f x ≠ f t := fun h => e (inj x t hx ho.1 h)
        simp [e, ne]
    | save a b t =>
      simp only [mapOp, Op.step, Op.dst, Op.val, writeBit, Function.update]
      by_cases e : x = t
      · subst e; simp
      · have ne : f x ≠ f t := fun h => e (inj x t hx ho.1 h)
        simp [e, ne]

theorem exit_mapOp (f : Wire → Wire) (P : Wire → Prop) (inj : ∀ x y, P x → P y → f x = f y → x = y)
    (ops : List Op) (hdom : ∀ o ∈ ops, P o.dst ∧ ∀ a ∈ o.args, P a)
    (v : BasisState) (g : Sym) (hv : validExit ops g = true) (s : State) (m : List Bool)
    (matchDom : ∀ q, P q → s.basis (f q) = (g q).read (fun w => v (f w))) :
    let out := run ((ops.map (mapOp f)).map Op.exit) m s
    out.phase = s.phase ∧
    (∀ q, P q → out.basis (f q) = (erased ops g q).read (fun w => v (f w))) ∧
    (∀ q, (∀ o ∈ ops, q ≠ f o.dst) → out.basis q = s.basis q) := by
  induction ops generalizing g s m with
  | nil => exact ⟨rfl, matchDom, fun _ _ => rfl⟩
  | cons o os ih =>
    obtain ⟨hc, ht⟩ := Bool.and_eq_true_iff.mp hv
    have ho := hdom o List.mem_cons_self
    have hrest : ∀ o' ∈ os, P o'.dst ∧ ∀ a ∈ o'.args, P a := fun o' h => hdom o' (List.mem_cons_of_mem _ h)
    have hstep :
        let st1 := run [(mapOp f o).exit] m s
        st1.phase = s.phase ∧
        (∀ q, P q → st1.basis (f q) = (LeaveSelector.erase o g q).read (fun w => v (f w))) ∧
        (∀ q, q ≠ f o.dst → st1.basis q = s.basis q) := by
      cases o with
      | save a b t =>
        obtain ⟨ta, tb, heq⟩ : t ≠ a ∧ t ≠ b ∧ g t = conj (g a) (g b) := by simpa [checkExit] using hc
        have fta : f t ≠ f a := fun e => ta (inj t a ho.1 (ho.2 a (by simp [Op.args])) e)
        have ftb : f t ≠ f b := fun e => tb (inj t b ho.1 (ho.2 b (by simp [Op.args])) e)
        have ha : s.basis (f a) = (g a).read (fun w => v (f w)) := matchDom a (ho.2 a (by simp [Op.args]))
        have hb : s.basis (f b) = (g b).read (fun w => v (f w)) := matchDom b (ho.2 b (by simp [Op.args]))
        have ht0 : s.basis (f t) = (s.basis (f a) && s.basis (f b)) := by
          rw [matchDom t ho.1, heq, read_conj, ha, hb]
        cases hm : m.headD false
        · simp only [mapOp, Op.exit, run, measureAndCorrect, hm, Bool.false_eq_true, ↓reduceIte, correct,
            Bool.false_and, Bool.xor_false, Op.dst, writeBit]
          refine ⟨trivial, fun q hq => ?_, fun q hne => by simp [Function.update, hne]⟩
          by_cases e : q = t
          · subst e; simp [LeaveSelector.erase, Expr.read]
          · have ne : f q ≠ f t := fun h => e (inj q t hq ho.1 h)
            simp [LeaveSelector.erase, e, ne, matchDom q hq]
        · simp only [mapOp, Op.exit, run, measureAndCorrect, hm, ↓reduceIte, correct,
            Bool.true_and, Op.dst, writeBit, ht0, Function.update_of_ne fta.symm, Function.update_of_ne ftb.symm]
          refine ⟨by cases s.phase <;> cases s.basis (f a) <;> cases s.basis (f b) <;> rfl,
            fun q hq => ?_, fun q hne => by simp [Function.update, hne]⟩
          by_cases e : q = t
          · subst e; simp [LeaveSelector.erase, Expr.read]
          · have ne : f q ≠ f t := fun h => e (inj q t hq ho.1 h)
            simp [LeaveSelector.erase, e, ne, matchDom q hq]
      | xor a t =>
        refine ⟨rfl, fun q hq => ?_, fun q hne => by
          dsimp only [Op.dst] at hne
          simp [mapOp, Op.exit, Op.enter, run, writeBit, Function.update, hne]⟩
        simp only [mapOp, Op.exit, Op.enter, run, writeBit, Function.update]
        by_cases e : q = t
        · subst e; simp [LeaveSelector.erase, symbolic, Op.dst, read_xor,
            matchDom q hq, matchDom a (ho.2 a (by simp [Op.args]))]
        · have ne : f q ≠ f t := fun h => e (inj q t hq ho.1 h)
          simp [LeaveSelector.erase, symbolic, Op.dst, e, ne, matchDom q hq]
      | mix a b t =>
        refine ⟨rfl, fun q hq => ?_, fun q hne => by
          dsimp only [Op.dst] at hne
          simp [mapOp, Op.exit, Op.enter, run, writeBit, Function.update, hne]⟩
        simp only [mapOp, Op.exit, Op.enter, run, writeBit, Function.update]
        by_cases e : q = t
        · subst e; simp [LeaveSelector.erase, symbolic, Op.dst, read_xor, read_conj,
            matchDom q hq, matchDom a (ho.2 a (by simp [Op.args])), matchDom b (ho.2 b (by simp [Op.args]))]
        · have ne : f q ≠ f t := fun h => e (inj q t hq ho.1 h)
          simp [LeaveSelector.erase, symbolic, Op.dst, e, ne, matchDom q hq]
    dsimp only at hstep ⊢
    have hrun : run (((o :: os).map (mapOp f)).map Op.exit) m s =
        run ((os.map (mapOp f)).map Op.exit) (m.drop (measurementCount [(mapOp f o).exit]))
          (run [(mapOp f o).exit] m s) := by
      rw [List.map_cons, List.map_cons, ← List.singleton_append, run_append, run_take]
    rw [hrun]
    have htail := ih hrest (LeaveSelector.erase o g) ht (run [(mapOp f o).exit] m s)
      (m.drop (measurementCount [(mapOp f o).exit])) hstep.2.1
    exact ⟨htail.1.trans hstep.1, htail.2.1, fun q hq =>
      (htail.2.2 q (fun o' ho' => hq o' (List.mem_cons_of_mem _ ho'))).trans
        (hstep.2.2 q (hq o List.mem_cons_self))⟩

theorem swaps20_bounds : ∀ j : Fin 10, ∀ i : Fin 20,
    ((swaps20 j i.val : Nat) = start20 j + 1044 + i.val ∧ start20 j + 1044 + i.val ≤ 1300) ∨
    (e0P20 (start20 j) + 10 ≤ (swaps20 j i.val : Nat) ∧ (swaps20 j i.val : Nat) ≤ 1812) := by
  decide +kernel

private theorem hit20_nodup : ∀ j : Fin 10, ∀ i : Fin 20,
    ([1560, swaps20 j i.val, LeaveSelector.tags i.val] : List Wire).Nodup := by
  decide +kernel

private theorem hit20_disj : ∀ j : Fin 10, ∀ i i' : Fin 20,
    LeaveSelector.tags i.val ≠ swaps20 j i'.val := by
  decide +kernel

theorem hit20_layout (j : Fin 10) :
    HighBankFirstHit.Layout 1560 (swaps20 j) LeaveSelector.tags 0 20 := by
  refine ⟨fun i _ hi => hit20_nodup j ⟨i, by omega⟩, fun i _ hi i' _ hi' =>
    ⟨by simp [LeaveSelector.tags]; omega, (hit20_disj j ⟨i, by omega⟩ ⟨i', by omega⟩).symm⟩⟩

theorem swaps20_disj_tags (j : Fin 10) (i k : Fin 20) :
    swaps20 j i.val ≠ LeaveSelector.tags k.val := by
  have hg := geom20_facts j; dsimp only at hg
  have hb := swaps20_bounds j i
  simp only [LeaveSelector.tags]; unfold Wire at *; omega

theorem fix34_eq (j : Fin 10) :
    GateMirror.forward (leaveFix3_20 (sbP20 (start20 j))) =
      (flagOps (e0P20 (start20 j) + 3) (e0P20 (start20 j) + 4) false).map Op.enter ∧
    GateMirror.forward (leaveFix4_20 (start20 j)) =
      HighBankFirstHit.putAll 1560 (swaps20 j) LeaveSelector.tags 0 20 ∧
    GateMirror.forward (leaveFix11_20 (start20 j)) = (retireOps20 (ports20 j)).map Op.exit ∧
    GateMirror.forward (leaveFix12_20 (start20 j)) =
      HighBankFirstHit.dropAll 1560 (swaps20 j) LeaveSelector.tags 0 20 ∧
    GateMirror.forward (lowSign20 (start20 j)) =
      (flagOps (e0P20 (start20 j) + 3) (e0P20 (start20 j) + 4) true).reverse.map Op.exit := by
  revert j; decide +kernel

theorem fix5_move_eq (j : Fin 10) :
    GateMirror.forward (leaveFix5Pre20 (start20 j)) ++
      MoveChain.mux (e0P20 (start20 j) + 6) (moveRows20 (start20 j)) ++
      GateMirror.forward (leaveFix5Post20 (start20 j)) =
    (prepOps20 (ports20 j)).map Op.enter := by
  revert j; decide +kernel

theorem move20_geom : ∀ j : Fin 10,
    MoveChain.apart (e0P20 (start20 j) + 6) (moveRows20 (start20 j)) = true ∧
    MoveChain.lone (moveRows20 (start20 j)) = true ∧
    (moveRows20 (start20 j)).all (fun r =>
      (GateMirror.forward (leaveFix5Post20 (start20 j))).all (MoveChain.quiet (e0P20 (start20 j) + 6) r)) = true := by
  decide +kernel

private theorem fix5pre_dest : ∀ j : Fin 10,
    (leaveFix5Pre20 (start20 j)).all (fun g =>
      decide ((1581 ≤ GateMirror.target g ∧ GateMirror.target g ≤ 1599) ∨
        GateMirror.target g = e0P20 (start20 j) + 7)) = true := by
  decide +kernel

private theorem fix5post_dest : ∀ j : Fin 10,
    (leaveFix5Post20 (start20 j)).all (fun g =>
      decide (GateMirror.target g = 1601 ∨ GateMirror.target g = 1602)) = true := by
  decide +kernel

def selPrefix20 (s : Nat) : List Gate :=
  leaveFix3_20 (sbP20 s) ++ leaveFix4_20 s ++ leaveFix5Move20 s

/-- Symbolic state after `prepOps20` on canonical ports, evaluated at `v ∘ σ20 j`. -/
def sym20 (j : Fin 10) (k : Mode20) (v : BasisState) (q : Wire) : Bool :=
  (sim (prepOps20 canonPorts) (start20Sel canonPorts k) q).read (fun w => v (σ20 j w))

private theorem mc5pre_zero : ∀ j : Fin 10,
    measurementCount (GateMirror.forward (leaveFix5Pre20 (start20 j))) = 0 := by
  decide +kernel

private theorem mc5post_zero : ∀ j : Fin 10,
    measurementCount (GateMirror.forward (leaveFix5Post20 (start20 j))) = 0 := by
  decide +kernel

attribute [local irreducible] run in
theorem selPrefix20_run (j : Fin 10) (s : State) (m : List Bool) (small : Nat) (k : Mode20)
    (mode : k = farMode20 (s.basis (e0P20 (start20 j) + 3)) (s.basis (e0P20 (start20 j) + 4)) small)
    (zero : ∀ q ∈ watched20 j, s.basis q = false)
    (events : right20 k = true → ∀ i < 20, i ≤ key20 k → s.basis (swaps20 j i) = decide (i = key20 k)) :
    let out := run (GateMirror.forward (selPrefix20 (start20 j))) m s
    let ref := ⟨s.phase, fun q => if q ∈ List.range' 1559 44 ∨ q = e0P20 (start20 j) + 6 ∨ q = e0P20 (start20 j) + 7
      then (if q = e0P20 (start20 j) + 6 then sym20 j k s.basis 300
            else if q = e0P20 (start20 j) + 7 then sym20 j k s.basis 301
            else sym20 j k s.basis q)
      else s.basis q⟩
    out = MoveChain.clrAll (e0P20 (start20 j) + 6) (moveRows20 (start20 j)) ref := by
  have hg := geom20_facts j; dsimp only at hg
  have hmf := mode20_flags (s.basis (e0P20 (start20 j) + 3)) (s.basis (e0P20 (start20 j) + 4)) small
  rw [← mode] at hmf
  have z59 : s.basis 1559 = false := zero _ (by simp [watched20, List.mem_range'_1])
  have z60 : s.basis 1560 = false := zero _ (by simp [watched20, List.mem_range'_1])
  have zW : ∀ q : Nat, 1559 ≤ q → q ≤ 1602 → s.basis q = false := fun q h1 h2 =>
    zero q (by simp only [watched20, List.mem_append, List.mem_range'_1]; right; omega)
  have zc : s.basis (e0P20 (start20 j) + 6) = false := zero _ (by simp [watched20])
  have zn : s.basis (e0P20 (start20 j) + 7) = false := zero _ (by simp [watched20])
  have hf3 := flag_prepare (e0P20 (start20 j) + 3) (e0P20 (start20 j) + 4) false s m
    (by unfold Wire; omega) (by unfold Wire; omega) z59 z60
  let st1 : State := ⟨s.phase, flagUpdate (e0P20 (start20 j) + 3) (e0P20 (start20 j) + 4) s.basis⟩
  have hclean4 : ∀ i : Nat, 0 ≤ i → i < 0 + 20 → st1.basis (LeaveSelector.tags i) = false := fun i _ hi => by
    simp only [st1, flagUpdate, LeaveSelector.tags]
    rw [if_neg (by unfold Wire; omega), if_neg (by unfold Wire; omega)]; exact zW _ (by omega) (by omega)
  have hf4_frame := HighBankFirstHit.put_frame (hit20_layout j) st1
    (m.drop (measurementCount (GateMirror.forward (leaveFix3_20 (sbP20 (start20 j)))))) hclean4
  let st2 := run (HighBankFirstHit.putAll 1560 (swaps20 j) LeaveSelector.tags 0 20)
    (m.drop (measurementCount (GateMirror.forward (leaveFix3_20 (sbP20 (start20 j)))))) st1
  have st2_phase : st2.phase = s.phase := hf4_frame.1
  have st2_dom : ∀ q, inDom20 q → st2.basis (σ20 j q) = (start20Sel canonPorts k q).read (fun w => s.basis (σ20 j w)) := by
    intro q hq
    by_cases hr : right20 k = true
    · have hw : st1.basis 1560 = decide (0 ≤ key20 k) := by
        simp [st1, flagUpdate, hmf.2.1.symm, hr]
      have hraw : ∀ i : Nat, 0 ≤ i → i < 0 + 20 → i ≤ key20 k → st1.basis (swaps20 j i) = decide (i = key20 k) := by
        intro i _ hi hle
        have hb := swaps20_bounds j ⟨i, by omega⟩; dsimp only at hb
        have hne : swaps20 j i ≠ 1559 ∧ swaps20 j i ≠ 1560 := by unfold Wire at *; omega
        simp only [st1, flagUpdate, if_neg hne.1, if_neg hne.2]; exact events hr i (by omega) hle
      obtain ⟨hwait, htags⟩ := HighBankFirstHit.one_hot (hit20_layout j) st1 _ (key20 k) hw hclean4 hraw
      have hkey_le : key20 k ≤ 20 := by have := k.isLt; unfold key20; omega
      by_cases q59 : q = 1559
      · subst q59; have hσ : σ20 j 1559 = 1559 := rfl
        rw [hσ, hf4_frame.2 1559 (by decide) (fun i _ _ e => by unfold LeaveSelector.tags Wire at e; omega)]
        simp [st1, flagUpdate, start20Sel, Expr.read, hmf.1]
      · by_cases q60 : q = 1560
        · subst q60; have hσ : σ20 j 1560 = 1560 := rfl
          rw [hσ, hwait]
          simp only [start20Sel, if_neg (by decide : (1560 : Wire) ≠ 1559), ite_true, Expr.read, hot20, hr, Bool.true_and]
          by_cases h20 : key20 k = 20
          · rw [h20]; rfl
          · rw [decide_eq_false (by omega), decide_eq_false (by omega)]
        · by_cases qhit : 1561 ≤ q ∧ q ≤ 1580
          · have hσ : σ20 j q = q := by unfold σ20; split_ifs <;> (unfold Wire at *; omega)
            rw [hσ]
            have ht' := htags (q - 1561) (by omega) (by unfold Wire at *; omega)
            change st2.basis (1561 + (q - 1561)) = decide (q - 1561 = key20 k) at ht'
            rw [show (1561 + (q - 1561) : Wire) = q by unfold Wire at *; omega] at ht'
            rw [ht']; simp only [start20Sel, if_neg q59, if_neg q60, if_pos qhit, Expr.read, hot20, hr, Bool.true_and]
            exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact eq_comm)
          · have hneq60 : σ20 j q ≠ 1560 := fun e =>
              q60 (σ20_inj j hq (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))) e)
            have hneqH : ∀ i : Nat, 0 ≤ i → i < 0 + 20 → σ20 j q ≠ LeaveSelector.tags i := fun i _ hi e => by
              have hσt : σ20 j (LeaveSelector.tags i) = LeaveSelector.tags i := by
                unfold σ20 LeaveSelector.tags; split_ifs <;> (unfold Wire at *; omega)
              have hd : inDom20 (LeaveSelector.tags i) :=
                Or.inr (Or.inr (Or.inr (Or.inr (by simp only [LeaveSelector.tags]; unfold Wire at *; omega))))
              have := σ20_inj j hq hd (e.trans hσt.symm)
              simp only [LeaveSelector.tags] at this; unfold Wire at *; omega
            rw [hf4_frame.2 _ hneq60 hneqH]
            have hneq59 : σ20 j q ≠ 1559 := fun e =>
              q59 (σ20_inj j hq (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))) e)
            simp only [st1, flagUpdate, if_neg hneq59, if_neg hneq60]
            by_cases q81 : 1581 ≤ q ∧ q ≤ 1602
            · have hσ : σ20 j q = q := by unfold σ20; split_ifs <;> (unfold Wire at *; omega)
              rw [hσ]; simp [start20Sel, q59, q60, qhit, q81, Expr.read,
                zW q (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
            · by_cases q300 : q = 300
              · subst q300; simp [σ20, start20Sel, canonPorts, Expr.read, zc]
              · by_cases q301 : q = 301
                · subst q301; simp [σ20, start20Sel, canonPorts, Expr.read, zn]
                · simp [start20Sel, canonPorts, q59, q60, qhit, q81, q300, q301, Expr.read]
    · have hrf : right20 k = false := Bool.eq_false_iff.mpr hr
      have hw : st1.basis 1560 = false := by simp [st1, flagUpdate, hmf.2.1.symm, hrf]
      have hinact : st2 = st1 := HighBankFirstHit.inactive (hit20_layout j) st1 _ hw hclean4
      rw [hinact]
      by_cases q59 : q = 1559
      · subst q59; simp [st1, flagUpdate, σ20, start20Sel, Expr.read, hmf.1]
      · by_cases q60 : q = 1560
        · subst q60; simp [st1, flagUpdate, σ20, start20Sel, hot20, hrf, Expr.read, hmf.2.1.symm]
        · have hneq59 : σ20 j q ≠ 1559 := fun e =>
            q59 (σ20_inj j hq (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))) e)
          have hneq60 : σ20 j q ≠ 1560 := fun e =>
            q60 (σ20_inj j hq (Or.inr (Or.inr (Or.inr (Or.inr (by decide))))) e)
          simp only [st1, flagUpdate, if_neg hneq59, if_neg hneq60]
          by_cases qhit : 1561 ≤ q ∧ q ≤ 1580
          · have hσ : σ20 j q = q := by unfold σ20; split_ifs <;> (unfold Wire at *; omega)
            rw [hσ]; simp [start20Sel, q59, q60, qhit, hot20, hrf, Expr.read,
              zW q (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
          · by_cases q81 : 1581 ≤ q ∧ q ≤ 1602
            · have hσ : σ20 j q = q := by unfold σ20; split_ifs <;> (unfold Wire at *; omega)
              rw [hσ]; simp [start20Sel, q59, q60, qhit, q81, Expr.read,
                zW q (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
            · by_cases q300 : q = 300
              · subst q300; simp [σ20, start20Sel, canonPorts, Expr.read, zc]
              · by_cases q301 : q = 301
                · subst q301; simp [σ20, start20Sel, canonPorts, Expr.read, zn]
                · simp [start20Sel, canonPorts, q59, q60, qhit, q81, q300, q301, Expr.read]
  have st2_out : ∀ q, q ∉ List.range' 1559 44 → q ≠ e0P20 (start20 j) + 6 → q ≠ e0P20 (start20 j) + 7 →
      st2.basis q = s.basis q := by
    intro q hq _ _
    simp only [List.mem_range'_1] at hq
    rw [hf4_frame.2 q (by unfold Wire at *; omega) (fun i _ hi e => by simp [LeaveSelector.tags] at e; unfold Wire at *; omega)]
    simp only [st1, flagUpdate, if_neg (show q ≠ 1559 by unfold Wire at *; omega),
      if_neg (show q ≠ 1560 by unfold Wire at *; omega)]
  have hprepDom : ∀ o ∈ prepOps20 canonPorts, inDom20 o.dst ∧ ∀ a ∈ o.args, inDom20 a := by
    intro o ho
    have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp op_in_dom o (List.mem_append_left _ ho))
    exact ⟨of_decide_eq_true h.1, fun a ha => of_decide_eq_true (List.all_eq_true.mp h.2 a ha)⟩
  let uPrep := run ((prepOps20 (ports20 j)).map Op.enter) [] st2
  have huPrep_eq : uPrep = ⟨s.phase, fun q => if q ∈ List.range' 1559 44 ∨ q = e0P20 (start20 j) + 6 ∨ q = e0P20 (start20 j) + 7
      then (if q = e0P20 (start20 j) + 6 then sym20 j k s.basis 300
            else if q = e0P20 (start20 j) + 7 then sym20 j k s.basis 301
            else sym20 j k s.basis q)
      else s.basis q⟩ := by
    rw [show uPrep = ⟨st2.phase, trace (prepOps20 (ports20 j)) st2.basis⟩ from enter_run _ [] st2]
    apply congrArg₂ State.mk st2_phase
    funext q
    rw [← (prep_map_eq j).1]
    have hdst_all : ∀ o ∈ prepOps20 canonPorts,
        (1581 ≤ o.dst ∧ o.dst ≤ 1602) ∨ o.dst = 300 ∨ o.dst = 301 := by decide +kernel
    by_cases hmem : q ∈ List.range' 1559 44 ∨ q = e0P20 (start20 j) + 6 ∨ q = e0P20 (start20 j) + 7
    · rw [if_pos hmem]
      have hint := interpreted (fun w => s.basis (σ20 j w)) (prepOps20 canonPorts) (start20Sel canonPorts k)
      rcases hmem with h44 | rfl | rfl
      · simp only [List.mem_range'_1] at h44
        have hσ : σ20 j q = q := by unfold σ20; split_ifs <;> (unfold Wire at *; omega)
        have hqdom : inDom20 q := Or.inr (Or.inr (Or.inr (Or.inr (by unfold Wire at *; omega))))
        rw [if_neg (by unfold Wire at *; omega), if_neg (by unfold Wire at *; omega)]
        conv_lhs => rw [← hσ]
        rw [enter_mapOp (σ20 j) inDom20 (fun x y hx hy => σ20_inj j hx hy) (prepOps20 canonPorts) hprepDom st2.basis q hqdom,
          trace_congr (prepOps20 canonPorts) _ _ hprepDom st2_dom q hqdom, ← congrFun hint q]; rfl
      · rw [if_pos rfl]
        have hσ : σ20 j 300 = e0P20 (start20 j) + 6 := rfl
        have hqdom : inDom20 300 := Or.inr (Or.inr (Or.inl rfl))
        rw [← hσ, enter_mapOp (σ20 j) inDom20 (fun x y hx hy => σ20_inj j hx hy) (prepOps20 canonPorts) hprepDom st2.basis 300 hqdom,
          trace_congr (prepOps20 canonPorts) _ _ hprepDom st2_dom 300 hqdom, ← congrFun hint 300]; rfl
      · rw [if_neg (by unfold Wire; omega), if_pos rfl]
        have hσ : σ20 j 301 = e0P20 (start20 j) + 7 := rfl
        have hqdom : inDom20 301 := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        rw [← hσ, enter_mapOp (σ20 j) inDom20 (fun x y hx hy => σ20_inj j hx hy) (prepOps20 canonPorts) hprepDom st2.basis 301 hqdom,
          trace_congr (prepOps20 canonPorts) _ _ hprepDom st2_dom 301 hqdom, ← congrFun hint 301]; rfl
    · rw [if_neg hmem]
      push_neg at hmem
      have hnotDst : ∀ o ∈ (prepOps20 canonPorts).map (mapOp (σ20 j)), q ≠ o.dst := by
        intro o ho
        obtain ⟨o0, ho0, rfl⟩ := List.mem_map.mp ho
        have hdst := hdst_all o0 ho0
        have eqd : (mapOp (σ20 j) o0).dst = σ20 j o0.dst := by cases o0 <;> rfl
        rw [eqd]
        rcases hdst with ⟨h1, h2⟩ | h3 | h4
        · have : σ20 j o0.dst = o0.dst := by unfold σ20; split_ifs <;> (unfold Wire at *; omega)
          rw [this]; intro e; exact hmem.1 (by rw [e]; simp only [List.mem_range'_1]; unfold Wire at *; omega)
        · rw [h3]; exact hmem.2.1
        · rw [h4]; exact hmem.2.2
      have hstay : ∀ (l : List Op) (b : BasisState), (∀ o ∈ l, q ≠ o.dst) → trace l b q = b q := by
        intro l; induction l with
        | nil => intro b _; rfl
        | cons hd tl iht =>
          intro b hne
          change trace tl (hd.step b) q = b q
          rw [iht _ (fun o ho => hne o (List.mem_cons_of_mem _ ho))]
          simp [Op.step, writeBit, hne hd List.mem_cons_self]
      rw [hstay _ _ hnotDst]
      exact st2_out q hmem.1 hmem.2.1 hmem.2.2
  have hmc5pre : measurementCount (GateMirror.forward (leaveFix5Pre20 (start20 j))) = 0 := mc5pre_zero j
  have hmc5post : measurementCount (GateMirror.forward (leaveFix5Post20 (start20 j))) = 0 := mc5post_zero j
  have hpre_state : ∀ m0,
      (run (GateMirror.forward (leaveFix5Pre20 (start20 j))) m0 st2).basis (e0P20 (start20 j) + 6) = false ∧
      ∀ r ∈ moveRows20 (start20 j),
        (run (GateMirror.forward (leaveFix5Pre20 (start20 j))) m0 st2).basis r.1 = true →
          r.2 = a0P20 (start20 j) - 1 + key20 k := by
    intro m0
    have hpre_keep : (run (GateMirror.forward (leaveFix5Pre20 (start20 j))) m0 st2).basis (e0P20 (start20 j) + 6) =
        st2.basis (e0P20 (start20 j) + 6) := by
      apply preserved; rw [forward_map_dest]; intro hm
      obtain ⟨g, hg', e⟩ := List.mem_map.mp hm
      have h := of_decide_eq_true (List.all_eq_true.mp (fix5pre_dest j) g hg')
      rw [e] at h; unfold Wire at *; omega
    refine ⟨hpre_keep.trans (by
      have := st2_dom 300 (Or.inr (Or.inr (Or.inl rfl)))
      simpa [σ20, start20Sel, canonPorts, Expr.read] using this), ?_⟩
    intro r hr hon
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at hi
    have htag_unch : uPrep.basis (tagsP20.getD i 0) =
        (run (GateMirror.forward (leaveFix5Pre20 (start20 j))) m0 st2).basis (tagsP20.getD i 0) := by
      have hm_eq : run (GateMirror.forward (leaveFix5Pre20 (start20 j))) [] st2 =
          run (GateMirror.forward (leaveFix5Pre20 (start20 j))) m0 st2 := by
        rw [← run_take _ m0 st2, hmc5pre, List.take_zero]
      rw [show uPrep = run (GateMirror.forward (leaveFix5Post20 (start20 j))) []
          (run (MoveChain.mux (e0P20 (start20 j) + 6) (moveRows20 (start20 j))) []
            (run (GateMirror.forward (leaveFix5Pre20 (start20 j))) [] st2)) by
          simp only [uPrep, ← fix5_move_eq j, run_append, run_take, hmc5pre, MoveChain.mux_count,
            List.drop_nil, List.take_nil]]
      have tr := tagsP20_getD_range hi
      let stM := run (MoveChain.mux (e0P20 (start20 j) + 6) (moveRows20 (start20 j))) []
        (run (GateMirror.forward (leaveFix5Pre20 (start20 j))) [] st2)
      have hp1 : (run (GateMirror.forward (leaveFix5Post20 (start20 j))) [] stM).basis (tagsP20.getD i 0) =
          stM.basis (tagsP20.getD i 0) := by
        apply preserved; rw [forward_map_dest]; intro hm
        obtain ⟨g, hg', e⟩ := List.mem_map.mp hm
        have h := of_decide_eq_true (List.all_eq_true.mp (fix5post_dest j) g hg')
        rw [e] at h; unfold Wire at *; omega
      rw [hp1]
      exact (MoveChain.mux_frame _ _ _ _ _ (by unfold Wire at *; omega)).trans (by rw [hm_eq])
    rw [huPrep_eq] at htag_unch
    have tr := tagsP20_getD_range hi
    have hmem : tagsP20.getD i 0 ∈ List.range' 1559 44 ∨ tagsP20.getD i 0 = e0P20 (start20 j) + 6 ∨
        tagsP20.getD i 0 = e0P20 (start20 j) + 7 := Or.inl (by simp only [List.mem_range'_1]; unfold Wire at *; omega)
    simp only [if_pos hmem, if_neg (show tagsP20.getD i 0 ≠ e0P20 (start20 j) + 6 by unfold Wire at *; omega),
      if_neg (show tagsP20.getD i 0 ≠ e0P20 (start20 j) + 7 by unfold Wire at *; omega)] at htag_unch
    have hcert := (selector20_certs k).1 ⟨i, hi⟩
    have hval : sym20 j k s.basis (tagsP20.getD i 0) = (enabled20 k && decide (i = key20 k)) := by
      unfold sym20; rw [hcert]; rfl
    rw [hval, hon] at htag_unch
    have heq : i = key20 k := of_decide_eq_true (Bool.and_eq_true_iff.mp htag_unch).2
    dsimp only; rw [heq]
  dsimp only
  rw [← huPrep_eq]
  unfold selPrefix20 leaveFix5Move20
  simp only [forward_app, run_append, run_take, (fix34_eq j).1, (fix34_eq j).2.1, hf3, rowGates_forward]
  change run (GateMirror.forward (leaveFix5Post20 (start20 j))) _
    (run (MoveChain.rows (e0P20 (start20 j) + 6) (moveRows20 (start20 j))) _
      (run (GateMirror.forward (leaveFix5Pre20 (start20 j))) _ st2)) = _
  obtain ⟨hclean6, hsel⟩ := hpre_state _
  rw [MoveChain.moved _ _ _ _ (a0P20 (start20 j) - 1 + key20 k) (move20_geom j).1 (move20_geom j).2.1 hclean6 hsel,
    MoveChain.commAll _ _ _ (move20_geom j).2.2]
  congr 1
  simp only [uPrep, ← fix5_move_eq j, run_append, run_take, hmc5pre, MoveChain.mux_count, hmc5post,
    List.take_zero, List.drop_nil, List.take_nil]
  rw [← run_take _ _ st2, hmc5pre, List.take_zero]
  have hmux_indep : ∀ t1 t2 st, run (MoveChain.mux (e0P20 (start20 j) + 6) (moveRows20 (start20 j))) t1 st =
      run (MoveChain.mux (e0P20 (start20 j) + 6) (moveRows20 (start20 j))) t2 st := fun t1 t2 st => by
    rw [← run_take _ t1, MoveChain.mux_count, List.take_zero, ← run_take _ t2, MoveChain.mux_count, List.take_zero]
  rw [hmux_indep _ []]
  rw [← run_take (GateMirror.forward (leaveFix5Post20 (start20 j))), hmc5post, List.take_zero]

end ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
end

section

/-!
# 20-Tick Shadow Leave Semantics, Part A2 (`Middle20` & `core20_result`)

Direct forward semantics from `leaveAdjust20` through `barrel20 false`, `fix8P20`, `kept10` + `wordGM`,
`fix10P20`, `leaveFix11_20`, `leaveFix12_20`, and `lowSign20`.
-/

namespace ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.PortalAnd
open ECDSAAdd.Entrant.StairPacket.RailPair
open ECDSAAdd.Entrant.StairPacket.PortalValues
open ECDSAAdd.Entrant.StairPacket.LeaveReadoutFrame
open ECDSAAdd.Entrant.StairPacket.LeaveCompanion
open ECDSAAdd.Entrant.StairPacket.LeaveSelector
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.HighBankJoin
open ECDSAAdd.Entrant.StairPacket.HighBankReassemble
open SkywalkNat IntegerHigh Shadow HighBankSum Selector20

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

private theorem run_sign8_20 (a b c d t : Wire) (m : List Bool) (s : State)
    (at' : a ≠ t) (bt : b ≠ t) (ct : c ≠ t) (dt : d ≠ t) (ba : b ≠ a) :
    let u := run [.CX a t, .CX c t, .CX d t, .CX b a] m s
    u.phase = s.phase ∧
    u.basis t = (((s.basis t ^^ s.basis a) ^^ s.basis c) ^^ s.basis d) ∧
    u.basis a = (s.basis a ^^ s.basis b) ∧
    ∀ q, q ≠ t → q ≠ a → u.basis q = s.basis q := by
  have hat : t ≠ a := at'.symm
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp [run, writeBit, Function.update, at', ct, dt, hat]
  · simp [run, writeBit, Function.update, at', bt, ct, dt, hat, ba]
  · intro q hqt hqa; simp [run, writeBit, Function.update, hqt, hqa]

private theorem run_sign10_20 (a b c d t : Wire) (m : List Bool) (s : State)
    (at' : a ≠ t) (bt : b ≠ t) (ct : c ≠ t) (dt : d ≠ t) :
    let u := run [.CX a t, .CX b t, .CX c t, .CX d t] m s
    u.phase = s.phase ∧
    u.basis t = ((((s.basis t ^^ s.basis a) ^^ s.basis b) ^^ s.basis c) ^^ s.basis d) ∧
    ∀ q, q ≠ t → u.basis q = s.basis q := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [run, writeBit, Function.update, at', bt, ct, dt]
  · intro q hqt; simp [run, writeBit, Function.update, hqt]

attribute [local irreducible] SkywalkNat.step barrel20 LeaveSelector.sim

private theorem prepOps20_refs_ok : ∀ (m : Selector20.Mode20), (List.range' 1559 43).all (fun q =>
    (LeaveSelector.refs (sim (Selector20.prepOps20 Selector20.canonPorts) (Selector20.start20Sel Selector20.canonPorts m) q)).all
      (fun w => decide (100 ≤ w ∧ w < 120))) = true := by
  have tags : ∀ i : Fin 22, i.val ≠ 1 →
      ∃ j : Fin 21, tagsP20.getD j.val 0 = 1560 + i.val := by
    decide +kernel
  have other : ∀ (m : Selector20.Mode20), ([1559, 1561] ++ List.range' 1582 20).all (fun q =>
      (LeaveSelector.refs (sim (Selector20.prepOps20 Selector20.canonPorts)
        (Selector20.start20Sel Selector20.canonPorts m) q)).all
        (fun w => decide (100 ≤ w ∧ w < 120))) = true := by
    decide +kernel
  intro m
  apply List.all_eq_true.mpr
  intro q hq
  rw [List.mem_range'_1] at hq
  by_cases tag : 1560 ≤ q ∧ q < 1582 ∧ q ≠ 1561
  · let i : Fin 22 := ⟨q - 1560, by omega⟩
    have hi : i.val ≠ 1 := by dsimp [i]; omega
    obtain ⟨j, hj⟩ := tags i hi
    have hqj : tagsP20.getD j.val 0 = q := hj.trans (Nat.add_sub_of_le (a := 1560) (b := q) tag.1)
    rw [← hqj, (Selector20.selector20_certs m).1 j]
    rfl
  · exact List.all_eq_true.mp (other m) q (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1]
      omega)

private theorem signExpr20_refs_ok : ∀ (m : Selector20.Mode20),
    (LeaveSelector.refs (Selector20.signExpr20 Selector20.canonPorts m)).all
      (fun w => decide (100 ≤ w ∧ w < 120)) = true := by decide +kernel

private theorem prepOps20_dst_range : ∀ o ∈ Selector20.prepOps20 Selector20.canonPorts,
    (1581 ≤ o.dst ∧ o.dst ≤ 1602) ∨ o.dst = 300 ∨ o.dst = 301 := by decide +kernel

private theorem retireOps20_dst_range : ∀ o ∈ Selector20.retireOps20 Selector20.canonPorts,
    1581 ≤ o.dst ∧ o.dst ≤ 1602 := by decide +kernel

namespace TrueMiddle20
abbrev r (j : Fin 10) (z : SkywalkNat.State) := Shadow.reduced (sbP20 (start20 j)) 20 z
def key (j : Fin 10) (z : SkywalkNat.State) : Fin 21 :=
  ⟨if 2 ^ sbP20 (start20 j) ≤ z.u then 0 else wait 20 z.u, by have := wait_le 20 z.u; split <;> omega⟩
def X (j : Fin 10) (z : SkywalkNat.State) : Nat := total (step^[20] (r j z)) / 2 ^ sbP20 (start20 j)
def F (j : Fin 10) (z : SkywalkNat.State) : Nat := total (step^[20] z) / 2 ^ sbP20 (start20 j)
def d (j : Fin 10) (z : SkywalkNat.State) : Nat := X j z / 2 ^ (key j z).val
def neg (j : Fin 10) (z : SkywalkNat.State) : Bool :=
  cross17 (d j z) && (!(decide (2 ^ sbP20 (start20 j) ≤ z.u)) && IntegerHigh.negative (oddBits (letters 20 (r j z))))
end TrueMiddle20

private theorem fold_suffix20_aux (xs : List Nat) (p : LeaveSelector.Ports) (v : BasisState) (acc : Expr) :
    (xs.foldl (fun rest i => conj rest (.wire (p.g + i))) acc).read v =
      (acc.read v && xs.all (fun i => v (p.g + i))) := by
  induction xs generalizing acc with
  | nil => simp
  | cons i is ih => simp [List.foldl_cons, ih, read_conj, Expr.read, Bool.and_assoc]

private theorem actualMode20_props (sb : Nat) (z : SkywalkNat.State) :
    let k := actualMode20 sb z
    Selector20.enabled20 k = decide (far sb 20 z) ∧
    (far sb 20 z → Selector20.key20 k = if 2 ^ sb ≤ z.u then 0 else wait 20 z.u) ∧
    (far sb 20 z → Selector20.right20 k = !decide (2 ^ sb ≤ z.u)) ∧
    (¬ far sb 20 z → Selector20.right20 k = false) := by
  by_cases hf : far sb 20 z
  · by_cases hu : 2 ^ sb ≤ z.u
    · refine ⟨?_, fun _ => ?_, fun _ => ?_, fun h => absurd hf h⟩
      · simp only [actualMode20, hf, hu, if_true, decide_true, Selector20.enabled20]; rfl
      · simp only [actualMode20, hf, hu, if_true, Selector20.key20]; rfl
      · simp only [actualMode20, hf, hu, if_true, decide_true, Bool.not_true, Selector20.right20]; rfl
    · refine ⟨?_, fun _ => ?_, fun _ => ?_, fun h => absurd hf h⟩
      · simp only [actualMode20, hf, hu, if_true, if_false, decide_true, Selector20.enabled20]
        exact decide_eq_true (by omega)
      · simp only [actualMode20, hf, hu, if_true, if_false, Selector20.key20]; omega
      · simp only [actualMode20, hf, hu, if_true, if_false, decide_false, Bool.not_false, Selector20.right20]
        exact decide_eq_true (by omega)
  · refine ⟨?_, fun h => absurd h hf, fun h => absurd h hf, fun _ => ?_⟩
    · simp only [actualMode20, hf, if_false, decide_false, Selector20.enabled20]; rfl
    · simp only [actualMode20, hf, if_false, Selector20.right20]; rfl

private theorem odd_eq_not_cross (d : Nat) (b : Bool) (h : d + 1 = (cross17 d).toNat + 2 * b.toNat) :
    decide (d % 2 = 1) = !cross17 d := by
  cases hc : cross17 d <;> cases b <;> rw [hc] at h <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true,
      decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢ <;> omega

private theorem bit1_eq_xor (d : Nat) (sg : Bool)
    (h : d + 1 = (cross17 d).toNat + 2 * (!(cross17 d && sg)).toNat) :
    ((((true ^^ !cross17 d) ^^ sg) ^^ (!cross17 d && sg)) = (d / 2 % 2 == 1)) := by
  cases hc : cross17 d <;> cases sg <;> rw [hc] at h <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true,
      Bool.true_and, Bool.false_and, Bool.true_xor, Bool.false_xor] at h ⊢
  · have hd : d = 1 := by omega
    rw [hd]; rfl
  · have hd : d = 1 := by omega
    rw [hd]; rfl
  · have hd : d = 2 := by omega
    rw [hd]; rfl
  · have hd : d = 0 := by omega
    rw [hd]; rfl

theorem trueControls20 (j : Fin 10) (z : SkywalkNat.State) (small : Small20 (sbP20 (start20 j)) z)
    (odd : z.v % 2 = 1) (room : high (sbP20 (start20 j)) 20 z + 1 < 2 ^ wpP20 (start20 j))
    (v : BasisState)
    (bits : ∀ i < 21, v (a0P20 (start20 j) - 1 + i) = (TrueMiddle20.X j z).testBit i)
    (par : parityBits20 (ports20 j) v = oddBits (letters 20 (TrueMiddle20.r j z))) :
    let k := actualMode20 (sbP20 (start20 j)) z
    sym20 j k v 300 = (if far (sbP20 (start20 j)) 20 z then !cross17 (TrueMiddle20.d j z) else false) ∧
    sym20 j k v 1602 = (sym20 j k v 300 && sym20 j k v 1601) ∧
    (far (sbP20 (start20 j)) 20 z → sym20 j k v 1601 =
      (!(decide (2 ^ sbP20 (start20 j) ≤ z.u)) && IntegerHigh.negative (oddBits (letters 20 (TrueMiddle20.r j z))))) ∧
    sym20 j k v 301 = Selector20.nearby20 k := by
  let k := actualMode20 (sbP20 (start20 j)) z
  have hmp := actualMode20_props (sbP20 (start20 j)) z
  have h300 : sym20 j k v 300 = (Selector20.crossing20 Selector20.canonPorts k).read (fun w => v (σ20 j w)) := by
    change (sim (Selector20.prepOps20 Selector20.canonPorts) (Selector20.start20Sel Selector20.canonPorts k)
      Selector20.canonPorts.crossing).read (fun w => v (σ20 j w)) = _
    rw [(Selector20.selector20_certs k).2.2.1]
  have h1601 : sym20 j k v 1601 = (Selector20.signExpr20 Selector20.canonPorts k).read (fun w => v (σ20 j w)) := by
    unfold sym20; rw [(Selector20.selector20_certs k).2.2.2.1]
  have h1602 : sym20 j k v 1602 = (sym20 j k v 300 && sym20 j k v 1601) := by
    rw [h300, h1601]; unfold sym20
    rw [(Selector20.selector20_certs k).2.2.2.2.1, read_conj]
  have h301 : sym20 j k v 301 = Selector20.nearby20 k := by
    change (sim (Selector20.prepOps20 Selector20.canonPorts) (Selector20.start20Sel Selector20.canonPorts k)
      Selector20.canonPorts.near).read (fun w => v (σ20 j w)) = _
    rw [(Selector20.selector20_certs k).2.1]; rfl
  refine ⟨?_, h1602, ?_, h301⟩
  · rw [h300]
    by_cases hf : far (sbP20 (start20 j)) 20 z
    · have hk_en : Selector20.enabled20 k = true := hmp.1.trans (decide_eq_true hf)
      have hk_key : Selector20.key20 k = (TrueMiddle20.key j z).val := hmp.2.1 hf
      have hk_lt : Selector20.key20 k < 21 := by rw [hk_key]; exact (TrueMiddle20.key j z).isLt
      have hσu : σ20 j (200 + Selector20.key20 k) = a0P20 (start20 j) - 1 + Selector20.key20 k := by
        unfold σ20; simp only [Wire] at *
        rw [if_neg (by omega), if_pos (by omega)]
        congr 1; omega
      rw [Selector20.crossing20, hk_en, if_pos rfl, Expr.read, Selector20.canonPorts, hσu, bits _ hk_lt, if_pos hf, hk_key]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      change decide (TrueMiddle20.d j z % 2 = 1) = !cross17 (TrueMiddle20.d j z)
      exact odd_eq_not_cross (TrueMiddle20.d j z) (!TrueMiddle20.neg j z)
        (far_result20 (sbP20 (start20 j)) (wpP20 (start20 j)) z small hf odd room).1
    · have hk_en : Selector20.enabled20 k = false := hmp.1.trans (decide_eq_false hf)
      rw [Selector20.crossing20, hk_en, if_neg (by decide), if_neg hf]; rfl
  · intro hf
    rw [h1601]
    have hk_key : Selector20.key20 k = (TrueMiddle20.key j z).val := hmp.2.1 hf
    by_cases hu : 2 ^ sbP20 (start20 j) ≤ z.u
    · have hrt : Selector20.right20 k = false := (hmp.2.2.1 hf).trans (by rw [decide_eq_true hu]; rfl)
      rw [Selector20.signExpr20, hrt, Bool.false_and, if_neg (by decide), decide_eq_true hu]; rfl
    · have hrt : Selector20.right20 k = true := (hmp.2.2.1 hf).trans (by rw [decide_eq_false hu]; rfl)
      have hrails := (rail20 (sbP20 (start20 j)) z (small.1 hf) hf).2 (Nat.lt_of_not_ge hu)
      have heq : TrueMiddle20.r j z = ⟨z.u, (TrueMiddle20.r j z).v⟩ := SkywalkNat.State.ext hrails.1 rfl
      have hlead : IntegerHigh.lead (oddBits (letters 20 (TrueMiddle20.r j z))) = Selector20.key20 k := by
        have hg' := hrails.2.2; rw [hrails.1] at hg'
        rw [heq, lead_wait 20 _ _ hg', hk_key]
        simp only [TrueMiddle20.key, if_neg hu]
      rw [decide_eq_false hu, Bool.not_false, Bool.true_and, Selector20.signExpr20, hrt, Bool.true_and,
        IntegerHigh.negative, hlead]
      by_cases hz : 0 < Selector20.key20 k
      · simp only [hz, decide_true, if_true, Bool.true_and, Selector20.suffixExpr20]
        rw [fold_suffix20_aux, Expr.read, Bool.true_and, ← par, parityBits20, ← List.map_drop, List.all_map]
        rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        refine forall_congr' fun i => imp_congr_right fun hi => ?_
        have hi20 : i < 20 := List.mem_range.mp (List.mem_of_mem_drop hi)
        have hσg : σ20 j (100 + i) = start20 j + 16 + i := by
          unfold σ20; simp only [Wire]; rw [if_pos (by omega)]; congr 1; omega
        simp only [Selector20.canonPorts, ports20, Function.comp, id_eq, hσg]
      · simp only [hz, decide_false, if_false, Bool.false_and]; rfl

theorem middle20_adjust_nodup (j : Fin 10) :
    ((e0P20 (start20 j) + 3) :: (ys20 j ++ carries20 j)).Nodup := by
  obtain ⟨hs1, hs2, hsb1, hsb2, he1, he2, hwp1, hwp2, hlo1, hlo2, huw, hlw1, hlw2, htop⟩ := geom20_facts j
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  have hy : (ys20 j).Nodup := List.Nodup.map_on (fun a ha b hb e =>
    bank20_inj j (by rw [List.mem_range] at ha; omega) (by rw [List.mem_range] at hb; omega) e) List.nodup_range
  have hc : (carries20 j).Nodup := List.Nodup.map_on (fun a _ b _ e => by
    rcases pool20_cases j a with ⟨_, ea⟩ | ⟨_, ea⟩ <;> rcases pool20_cases j b with ⟨_, eb⟩ | ⟨_, eb⟩ <;>
      (rw [ea, eb] at e; (try unfold Wire at *); omega)) List.nodup_range
  rw [List.nodup_cons, List.nodup_append]
  refine ⟨?_, hy, hc, fun a ha b hb e => ?_⟩
  · intro hm
    rcases List.mem_append.mp hm with ha | ha
    · obtain ⟨ia, hia, he⟩ := List.mem_map.mp ha; rw [List.mem_range] at hia
      rcases bank20_cases j (i := ia) (by omega) with ⟨_, ea⟩ | ⟨_, _, ea, _, _⟩ | ⟨_, ea, _, _⟩ <;>
        (rw [ea] at he; have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl; (try unfold Wire at *); omega)
    · obtain ⟨ib, hib, he⟩ := List.mem_map.mp ha; rw [List.mem_range] at hib
      rcases pool20_cases j ib with ⟨_, eb⟩ | ⟨_, eb⟩ <;> (rw [eb] at he; (try unfold Wire at *); omega)
  · obtain ⟨ia, hia, rfl⟩ := List.mem_map.mp ha; rw [List.mem_range] at hia
    obtain ⟨ib, hib, rfl⟩ := List.mem_map.mp hb; rw [List.mem_range] at hib
    rcases bank20_cases j (i := ia) (by omega) with ⟨_, ea⟩ | ⟨_, _, ea, _, _⟩ | ⟨_, ea, _, _⟩ <;>
      rcases pool20_cases j ib with ⟨_, eb⟩ | ⟨_, eb⟩ <;>
      (rw [ea, eb] at e; have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl; (try unfold Wire at *); omega)

theorem cols20_wellPlaced (j : Fin 10) :
    WellPlaced 1624 (columnsP20 (start20 j)) ∧ (columnsP20 (start20 j)).Pairwise Apart := by
  obtain ⟨hs1, hs2, hsb1, hsb2, he1, he2, hwp1, hwp2, hlo1, hlo2, huw, hlw1, hlw2, htop⟩ := geom20_facts j
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  have hnodup22 : ∀ k : Fin 10, ∀ i : Fin 22,
      (1624 : Wire) ≠ a0P20 (start20 k) - 1 + i.val ∧
      (1624 : Wire) ≠ bankW20 (start20 k) i.val ∧
      (a0P20 (start20 k) - 1 + i.val : Wire) ≠ bankW20 (start20 k) i.val := by decide +kernel
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  constructor
  · refine ⟨fun r hr => ?_, fun r hr w hw => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at hi
      have h := hnodup22 j ⟨i, hi⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or]
      exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2, not_false⟩⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at hi
      dsimp only at hw; split at hw
      · cases hw
        have tr := tagsP20_getD_range (k := i) (by omega)
        refine ⟨by (try unfold Wire at *); omega, fun z hz => ?_⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hz; rw [List.mem_range] at hk
        rcases bank20_cases j (i := k) (by omega) with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;>
          (dsimp only; rw [e]; (try unfold Wire at *); omega)
      · cases hw
  · rw [columnsP20, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) List.pairwise_lt_range
    rw [List.mem_range] at ha hb
    have hne : a ≠ b := Nat.ne_of_lt hab
    have hbi := fun e => hne (bank20_inj j (by omega) (by omega) e)
    rcases bank20_cases j (i := a) (by omega) with ⟨_, ea⟩ | ⟨_, _, ea, _, _⟩ | ⟨_, ea, _, _⟩ <;>
      rcases bank20_cases j (i := b) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
      refine ⟨by dsimp only; (try unfold Wire at *); omega, by dsimp only; rw [eb]; (try unfold Wire at *); omega,
              by dsimp only; rw [ea]; (try unfold Wire at *); omega, hbi⟩

private theorem kept10_run (j : Fin 10) (s : State) (m : List Bool) (X : Nat) (k : Mode20)
    (h1623 : s.basis 1623 = if Selector20.enabled20 k then ((X / 2 ^ Selector20.key20 k) / 2 % 2 == 1) else false)
    (htags : ∀ i : Nat, i < 10 → s.basis (tagsP20.getD i 0) = (Selector20.enabled20 k && decide (i = Selector20.key20 k)))
    (hX : ∀ i : Nat, i < 22 → s.basis (a0P20 (start20 j) - 1 + i) =
      if Selector20.enabled20 k && decide (i = Selector20.key20 k) then false else X.testBit i)
    (hbound : Selector20.enabled20 k = true → X / 2 ^ Selector20.key20 k ≤ 2)
    (hdead : Selector20.enabled20 k = true → 10 ≤ Selector20.key20 k → (X / 2 ^ Selector20.key20 k) / 2 % 2 = 0) :
    let out := run (GateMirror.forward (keptG (tagsP20.getD · 0) (fun i => a0P20 (start20 j) - 1 + i) 1623 0 10)) m s
    out.phase = s.phase ∧
    (∀ i : Nat, i < 22 → out.basis (a0P20 (start20 j) - 1 + i) =
      if Selector20.enabled20 k then (X % 2 ^ Selector20.key20 k).testBit i else X.testBit i) ∧
    (∀ q : Wire, (∀ i : Nat, i < 10 → q ≠ a0P20 (start20 j) - 1 + (i + 1)) → out.basis q = s.basis q) := by
  obtain ⟨hs1, hs2, hsb1, hsb2, he1, he2, hwp1, hwp2, hlo1, hlo2, huw, hlw1, hlw2, htop⟩ := geom20_facts j
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hstep : ∀ (p n : Nat) (st : State) (tp : List Bool), p + n ≤ 10 →
      (∀ i, p ≤ i → i < p + n → st.basis (tagsP20.getD i 0) = s.basis (tagsP20.getD i 0)) →
      st.basis 1623 = s.basis 1623 →
      (run (GateMirror.forward (keptG (tagsP20.getD · 0) (fun i => a0P20 (start20 j) - 1 + i) 1623 p n)) tp st).phase = st.phase ∧
      (∀ i, p ≤ i → i < p + n →
        (run (GateMirror.forward (keptG (tagsP20.getD · 0) (fun i => a0P20 (start20 j) - 1 + i) 1623 p n)) tp st).basis
          (a0P20 (start20 j) - 1 + (i + 1)) =
        (st.basis (a0P20 (start20 j) - 1 + (i + 1)) ^^ (s.basis (tagsP20.getD i 0) && s.basis 1623))) ∧
      (∀ q, (∀ i, p ≤ i → i < p + n → q ≠ a0P20 (start20 j) - 1 + (i + 1)) →
        (run (GateMirror.forward (keptG (tagsP20.getD · 0) (fun i => a0P20 (start20 j) - 1 + i) 1623 p n)) tp st).basis q = st.basis q) := by
    intro p n; induction n generalizing p with
    | zero => intro st tp _ _ _; exact ⟨rfl, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
    | succ n ih =>
      intro st tp hpn htg h23
      have hsplit : GateMirror.forward (keptG (tagsP20.getD · 0) (fun i => a0P20 (start20 j) - 1 + i) 1623 p (n + 1)) =
          [Instr.CCX (tagsP20.getD p 0) 1623 (a0P20 (start20 j) - 1 + (p + 1))] ++
            GateMirror.forward (keptG (tagsP20.getD · 0) (fun i => a0P20 (start20 j) - 1 + i) 1623 (p + 1) n) := rfl
      rw [hsplit, run_append, run_take]
      have hdrop : tp.drop (measurementCount [Instr.CCX (tagsP20.getD p 0) 1623 (a0P20 (start20 j) - 1 + (p + 1))]) = tp := rfl
      rw [hdrop]
      let st1 := run [Instr.CCX (tagsP20.getD p 0) 1623 (a0P20 (start20 j) - 1 + (p + 1))] tp st
      have hst1 : st1 = ⟨st.phase, writeBit st.basis (a0P20 (start20 j) - 1 + (p + 1))
          (st.basis (a0P20 (start20 j) - 1 + (p + 1)) ^^ (st.basis (tagsP20.getD p 0) && st.basis 1623))⟩ := rfl
      have hneT : ∀ i < 10, tagsP20.getD i 0 ≠ a0P20 (start20 j) - 1 + (p + 1) := fun i hi => by
        have tr := tagsP20_getD_range (k := i) (by omega); (try unfold Wire at *); omega
      have hrec := ih (p + 1) st1 tp (by omega)
        (fun i h1 h2 => by rw [hst1]; simp only [writeBit, Function.update_of_ne (hneT i (by omega)), htg i (by omega) (by omega)])
        (by rw [hst1]; simp only [writeBit, Function.update_of_ne (show (1623 : Wire) ≠ a0P20 (start20 j) - 1 + (p + 1) by (try unfold Wire at *); omega), h23])
      refine ⟨hrec.1.trans (by rw [hst1]), fun i h1 h2 => ?_, fun q hq => ?_⟩
      · by_cases eq : i = p
        · subst eq
          rw [hrec.2.2 _ (fun i' h1' h2' => by omega), hst1]
          simp only [writeBit, Function.update_self, htg i (by omega) (by omega), h23]
        · rw [hrec.2.1 i (by omega) (by omega), hst1]
          simp only [writeBit, Function.update_of_ne (show a0P20 (start20 j) - 1 + (i + 1) ≠ a0P20 (start20 j) - 1 + (p + 1) by omega)]
      · rw [hrec.2.2 q (fun i h1 h2 => hq i (by omega) (by omega)), hst1]
        simp only [writeBit, Function.update_of_ne (hq p (by omega) (by omega))]
  have hrun := hstep 0 10 s m (by decide) (fun _ _ _ => rfl) rfl
  refine ⟨hrun.1, ?_, fun q hq => hrun.2.2 q (fun i _ hi => hq i hi)⟩
  intro i hi
  cases hen : Selector20.enabled20 k
  · have hno : ∀ r < 10, s.basis (tagsP20.getD r 0) = false := fun r hr => by rw [htags r hr, hen]; rfl
    by_cases h1 : 1 ≤ i ∧ i ≤ 10
    · rw [show a0P20 (start20 j) - 1 + i = a0P20 (start20 j) - 1 + ((i - 1) + 1) by (try unfold Wire at *); omega,
        hrun.2.1 (i - 1) (by omega) (by omega), hno (i - 1) (by omega)]
      simp only [Bool.false_and, Bool.xor_false, show a0P20 (start20 j) - 1 + (i - 1 + 1) = a0P20 (start20 j) - 1 + i by (try unfold Wire at *); omega,
        hX i hi, hen, Bool.false_and, Bool.false_eq_true, if_false]
    · rw [hrun.2.2 _ (fun r _ hr => by (try unfold Wire at *); omega), hX i hi, hen]; rfl
  · simp only [if_true]
    have hb := hbound hen
    by_cases hlt : i < Selector20.key20 k
    · rw [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and]
      by_cases h1 : 1 ≤ i ∧ i ≤ 10
      · rw [show a0P20 (start20 j) - 1 + i = a0P20 (start20 j) - 1 + ((i - 1) + 1) by (try unfold Wire at *); omega,
          hrun.2.1 (i - 1) (by omega) (by omega)]
        have hf : s.basis (tagsP20.getD (i - 1) 0) = false := by
          rw [htags (i - 1) (by omega), hen, Bool.true_and, decide_eq_false (by omega)]
        rw [hf, Bool.false_and, Bool.xor_false,
          show a0P20 (start20 j) - 1 + (i - 1 + 1) = a0P20 (start20 j) - 1 + i by (try unfold Wire at *); omega, hX i hi, hen, Bool.true_and,
          decide_eq_false (by omega)]; rfl
      · rw [hrun.2.2 _ (fun r _ hr => by (try unfold Wire at *); omega), hX i hi, hen, Bool.true_and,
          decide_eq_false (by omega)]; rfl
    · rw [Nat.testBit_mod_two_pow, decide_eq_false hlt, Bool.false_and]
      by_cases heq : i = Selector20.key20 k
      · subst heq
        by_cases h1 : 1 ≤ Selector20.key20 k ∧ Selector20.key20 k ≤ 10
        · rw [show a0P20 (start20 j) - 1 + Selector20.key20 k = a0P20 (start20 j) - 1 + ((Selector20.key20 k - 1) + 1) by (try unfold Wire at *); omega,
            hrun.2.1 (Selector20.key20 k - 1) (by omega) (by omega)]
          have hf : s.basis (tagsP20.getD (Selector20.key20 k - 1) 0) = false := by
            rw [htags _ (by omega), hen, Bool.true_and, decide_eq_false (by omega)]
          rw [hf, Bool.false_and, Bool.xor_false,
            show a0P20 (start20 j) - 1 + (Selector20.key20 k - 1 + 1) = a0P20 (start20 j) - 1 + Selector20.key20 k by (try unfold Wire at *); omega]
          simp only [hX _ hi, hen, Bool.true_and, decide_true, if_true]
        · rw [hrun.2.2 _ (fun r _ hr => by (try unfold Wire at *); omega)]
          simp only [hX _ hi, hen, Bool.true_and, decide_true, if_true]
      · by_cases heq1 : i = Selector20.key20 k + 1
        · subst heq1
          by_cases hk10 : Selector20.key20 k < 10
          · rw [hrun.2.1 (Selector20.key20 k) (by omega) hk10, htags _ hk10, hen, Bool.true_and, decide_eq_true rfl,
              Bool.true_and, h1623, if_pos hen]
            simp only [hX _ hi, hen, Bool.true_and, decide_eq_false (show Selector20.key20 k + 1 ≠ Selector20.key20 k by omega),
              Bool.false_eq_true, if_false]
            have hbit : X.testBit (Selector20.key20 k + 1) = ((X / 2 ^ Selector20.key20 k) / 2 % 2 == 1) := by
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ, ← Nat.div_div_eq_div_mul]; rfl
            rw [hbit]; exact Bool.xor_self _
          · rw [hrun.2.2 _ (fun r _ hr => by omega)]
            simp only [hX _ hi, hen, Bool.true_and, decide_eq_false (show Selector20.key20 k + 1 ≠ Selector20.key20 k by omega),
              Bool.false_eq_true, if_false]
            have hbit : X.testBit (Selector20.key20 k + 1) = ((X / 2 ^ Selector20.key20 k) / 2 % 2 == 1) := by
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ, ← Nat.div_div_eq_div_mul]; rfl
            rw [hbit, hdead hen (by omega)]; rfl
        · have hhi : X.testBit i = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have hlt4 : X < 2 ^ i := by
              have : X < 4 * 2 ^ Selector20.key20 k := by
                have h1 := Nat.mul_le_mul_left (2 ^ Selector20.key20 k) hb
                have h2 := Nat.div_add_mod X (2 ^ Selector20.key20 k)
                have h3 := Nat.mod_lt X (Nat.two_pow_pos (Selector20.key20 k))
                omega
              calc X < 2 ^ 2 * 2 ^ Selector20.key20 k := this
                _ = 2 ^ (2 + Selector20.key20 k) := (Nat.pow_add 2 2 _).symm
                _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
            rw [Nat.div_eq_of_lt hlt4]; rfl
          by_cases h1 : 1 ≤ i ∧ i ≤ 10
          · rw [show a0P20 (start20 j) - 1 + i = a0P20 (start20 j) - 1 + ((i - 1) + 1) by (try unfold Wire at *); omega,
              hrun.2.1 (i - 1) (by omega) (by omega)]
            have hf : s.basis (tagsP20.getD (i - 1) 0) = false := by
              rw [htags _ (by omega), hen, Bool.true_and, decide_eq_false (by omega)]
            rw [hf, Bool.false_and, Bool.xor_false,
              show a0P20 (start20 j) - 1 + (i - 1 + 1) = a0P20 (start20 j) - 1 + i by (try unfold Wire at *); omega]
            simp only [hX i hi, hen, Bool.true_and, decide_eq_false heq, Bool.false_eq_true, if_false, hhi]
          · rw [hrun.2.2 _ (fun r _ hr => by (try unfold Wire at *); omega)]
            simp only [hX i hi, hen, Bool.true_and, decide_eq_false heq, Bool.false_eq_true, if_false, hhi]

/-- Program from `leaveAdjust20` through `lowSign20` (with direct `CRTBarrel20`). -/
def work20Prog (j : Fin 10) : Program :=
  GateMirror.forward (leaveAdjust20 (start20 j)) ++ barrel20 (start20 j) false ++
  GateMirror.forward (fix8P20 (start20 j) ++ glueG3_20 (start20 j) ++ leaveJoinMove20 (start20 j) ++ fix10P20 (start20 j) ++
    leaveFix11_20 (start20 j) ++ leaveFix12_20 (start20 j) ++ lowSign20 (start20 j))

def core20Prog (j : Fin 10) : Program :=
  GateMirror.forward (entryLeave20 (start20 j) ++ selPrefix20 (start20 j)) ++ work20Prog j

def cleared20 (b : BasisState) : BasisState := fun q =>
  if 1559 ≤ q ∧ q ≤ 1602 then false else b q

private theorem live20_row (j : Fin 10) (i : Fin 22) :
    live20 j i.val = (columnsP20 (start20 j))[i.val].keep := by
  simp only [live20, columnsP20, List.getElem_map, List.getElem_range, Column.keep]
  by_cases h : i.val < lowsP20 (start20 j) <;> simp [h]

private theorem schedule20_ok (j : Fin 10) (ref : BasisState) (k : Mode20)
    (htags : ∀ i < 21, ref (tagsP20.getD i 0) = (Selector20.enabled20 k && decide (i = Selector20.key20 k))) :
    schedule ref (if Selector20.enabled20 k then Selector20.key20 k else 22) false 0 (columnsP20 (start20 j)) = true := by
  have haux : ∀ (t : Nat) (ht : t ≤ 22) (a : Bool),
      a = decide ((if Selector20.enabled20 k then Selector20.key20 k else 22) < t) →
      schedule ref (if Selector20.enabled20 k then Selector20.key20 k else 22) a t
        ((List.range' t (22 - t)).map fun i =>
          ⟨decide (i < lowsP20 (start20 j)), if i < 21 then some (tagsP20.getD i 0) else none,
           a0P20 (start20 j) + i, bankW20 (start20 j) i⟩) = true := by
    intro t ht; induction hlen : 22 - t generalizing t with
    | zero => intro a _; simp [schedule]
    | succ d ih =>
      intro a ha
      rw [show List.range' t (d + 1) = t :: List.range' (t + 1) d from rfl, List.map_cons, schedule]
      have ht22 : t < 22 := by omega
      have hnext : (a ^^ HighBankJoin.control ref (if t < 21 then some (tagsP20.getD t 0) else none)) =
          decide ((if Selector20.enabled20 k then Selector20.key20 k else 22) ≤ t) := by
        rw [ha]
        cases hen : Selector20.enabled20 k
        · simp only [Bool.false_eq_true, if_false, decide_eq_false (show ¬ 22 < t by omega),
            decide_eq_false (show ¬ 22 ≤ t by omega), Bool.false_xor]
          split_ifs with h21
          · simp only [HighBankJoin.control, Option.map_some, Option.getD_some, htags t h21, hen, Bool.false_and]
          · rfl
        · simp only [if_true]
          have hkle : Selector20.key20 k ≤ 20 := by have := k.isLt; unfold Selector20.key20; omega
          split_ifs with h21
          · simp only [HighBankJoin.control, Option.map_some, Option.getD_some, htags t h21, hen, Bool.true_and]
            by_cases hlt : Selector20.key20 k < t
            · rw [decide_eq_true hlt, decide_eq_false (show t ≠ Selector20.key20 k by omega),
                decide_eq_true (show Selector20.key20 k ≤ t by omega)]; rfl
            · by_cases heq : t = Selector20.key20 k
              · subst heq; rw [decide_eq_false (by omega), decide_eq_true rfl, decide_eq_true (le_refl _)]; rfl
              · rw [decide_eq_false hlt, decide_eq_false heq, decide_eq_false (show ¬ Selector20.key20 k ≤ t by omega)]; rfl
          · simp only [HighBankJoin.control, Option.map_none, Option.getD_none,
              decide_eq_true (show Selector20.key20 k < t by omega),
              decide_eq_true (show Selector20.key20 k ≤ t by omega), Bool.xor_false]
      rw [hnext, beq_self_eq_true, Bool.true_and]
      exact ih (t + 1) (by omega) (by omega) _ (Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega))
  simpa [columnsP20, List.range_eq_range'] using haux 0 (by decide) false (by cases Selector20.enabled20 k <;> simp)

private theorem clrAll_basis_at (ctrl : Wire) (q : Wire) :
    ∀ (rs : List MoveChain.Row) (st : State),
      (∀ r ∈ rs, r.1 ≠ ctrl ∧ r.2 ≠ ctrl ∧ ∀ r' ∈ rs, r.1 ≠ r'.2) →
      (rs.map Prod.snd).Nodup →
      (MoveChain.clrAll ctrl rs st).basis q =
        match rs.find? (fun r => decide (r.2 = q)) with
        | none => st.basis q
        | some r => st.basis q ^^ (st.basis r.1 && st.basis ctrl) := by
  intro rs; induction rs with
  | nil => intro st _ _; rfl
  | cons r rs ih =>
    intro st hsep hnd
    have hnd' := List.nodup_cons.mp hnd
    have hsep_t : ∀ x ∈ rs, x.1 ≠ ctrl ∧ x.2 ≠ ctrl ∧ ∀ x' ∈ rs, x.1 ≠ x'.2 :=
      fun x hx => ⟨(hsep x (List.mem_cons_of_mem _ hx)).1, (hsep x (List.mem_cons_of_mem _ hx)).2.1,
        fun x' hx' => (hsep x (List.mem_cons_of_mem _ hx)).2.2 x' (List.mem_cons_of_mem _ hx')⟩
    show (MoveChain.clrAll _ rs (MoveChain.clr _ r st)).basis _ = _
    rw [ih _ hsep_t hnd'.2]
    by_cases e : r.2 = q
    · have hnone : rs.find? (fun x => decide (x.2 = q)) = none := by
        rw [List.find?_eq_none]; intro x hx; simp only [decide_eq_true_eq]
        intro ex; exact hnd'.1 (List.mem_map.mpr ⟨x, hx, ex.trans e.symm⟩)
      rw [hnone]; simp only [List.find?_cons, e, decide_true, MoveChain.clr, MoveChain.wb_same]
    · simp only [List.find?_cons, decide_eq_false e]
      cases hf : rs.find? (fun x => decide (x.2 = q)) with
      | none => exact MoveChain.wb_other _ _ _ _ (Ne.symm e)
      | some r' =>
        have hr' := List.mem_of_find?_eq_some hf
        have hne1 : q ≠ r.2 := Ne.symm e
        have hne2 : r'.1 ≠ r.2 := (hsep r' (List.mem_cons_of_mem _ hr')).2.2 r List.mem_cons_self
        have hne3 : ctrl ≠ r.2 := Ne.symm (hsep r List.mem_cons_self).2.1
        simp only [MoveChain.clr, MoveChain.wb_other _ _ _ _ hne1, MoveChain.wb_other _ _ _ _ hne2,
          MoveChain.wb_other _ _ _ _ hne3]

attribute [local irreducible] run in
private theorem core20_retire_result (j : Fin 10) (z : SkywalkNat.State) (k : Mode20)
    (en u10 : State) (n8 : List Bool)
    (hmode : k = farMode20 (en.basis (e0P20 (start20 j) + 3)) (en.basis (e0P20 (start20 j) + 4)) z.u)
    (hhist : ∀ i < 20, u10.basis (start20 j + 16 + i) = en.basis (start20 j + 16 + i))
    (h1602 : u10.basis 1602 = (u10.basis (e0P20 (start20 j) + 6) && u10.basis 1601))
    (h59_601 : ∀ q : Wire, 1559 ≤ q → q ≤ 1601 → u10.basis q = sym20 j k en.basis q)
    (hswaps : right20 k = true → ∀ i < 20, i ≤ key20 k → u10.basis (swaps20 j i) = decide (i = key20 k))
    (h3 : u10.basis (e0P20 (start20 j) + 3) = en.basis (e0P20 (start20 j) + 3))
    (h4 : u10.basis (e0P20 (start20 j) + 4) = en.basis (e0P20 (start20 j) + 4)) :
    run (GateMirror.forward (leaveFix11_20 (start20 j) ++ leaveFix12_20 (start20 j) ++ lowSign20 (start20 j))) n8 u10 =
      ⟨u10.phase, cleared20 u10.basis⟩ := by
  obtain ⟨hs1, hs2, hsb1, hsb2, he1, he2, _, _, _, _, _, _, _, _⟩ := geom20_facts j
  have hretDom : ∀ o ∈ Selector20.retireOps20 Selector20.canonPorts, inDom20 o.dst ∧ ∀ a ∈ o.args, inDom20 a := by
    intro o ho
    have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp op_in_dom o (List.mem_append_right _ ho))
    exact ⟨of_decide_eq_true h.1, fun a ha => of_decide_eq_true (List.all_eq_true.mp h.2 a ha)⟩
  have hrefs_sel : ∀ (q : Nat), 1559 ≤ q → q ≤ 1601 →
      ∀ w ∈ LeaveSelector.refs (sim (Selector20.prepOps20 Selector20.canonPorts) (Selector20.start20Sel Selector20.canonPorts k) q),
        100 ≤ w ∧ w < 120 := by
    intro q h1 h2 w hw
    have hq := List.all_eq_true.mp (prepOps20_refs_ok k) q (by simp only [List.mem_range'_1]; omega)
    exact of_decide_eq_true (List.all_eq_true.mp hq w hw)
  have hrefs_sign : ∀ w ∈ LeaveSelector.refs (Selector20.signExpr20 Selector20.canonPorts k), 100 ≤ w ∧ w < 120 := by
    intro w hw; exact of_decide_eq_true (List.all_eq_true.mp (signExpr20_refs_ok k) w hw)
  have hread_agree : ∀ (e : Expr), (∀ w ∈ LeaveSelector.refs e, 100 ≤ w ∧ w < 120) →
      e.read (fun w => en.basis (σ20 j w)) = e.read (fun w => u10.basis (σ20 j w)) := by
    intro e he; apply LeaveSelector.readAgree
    intro w hw; obtain ⟨h1, h2⟩ := he w hw
    have hσ : σ20 j w = start20 j + 16 + (w - 100) := by unfold σ20; rw [if_pos ⟨h1, h2⟩]
    rw [hσ, hhist (w - 100) (by unfold Wire at *; omega)]
  have hret_match : ∀ q, inDom20 q →
      u10.basis (σ20 j q) = (Selector20.post20 Selector20.canonPorts k q).read (fun w => u10.basis (σ20 j w)) := by
    intro q hq
    unfold Selector20.post20
    have hcp300 : Selector20.canonPorts.crossing = 300 := rfl
    have hcp301 : Selector20.canonPorts.near = 301 := rfl
    rw [hcp300, hcp301]
    by_cases h300 : q = 300 ∨ q = 301
    · simp only [h300, if_true, Expr.read]
    · simp only [h300, if_false]
      by_cases h1602 : q = 1602
      · subst h1602; simp only [if_true, read_conj, Expr.read]
        have hσ2 : σ20 j 1602 = 1602 := rfl
        have hσ300 : σ20 j 300 = e0P20 (start20 j) + 6 := rfl
        rw [hσ2, hσ300, h1602, h59_601 1601 (by decide) (by decide), sym20,
          (Selector20.selector20_certs k).2.2.2.1, hread_agree _ hrefs_sign]
      · simp only [if_neg h1602]
        by_cases h59 : 1559 ≤ q ∧ q ≤ 1601
        · have hσ : σ20 j q = q := by unfold σ20; split_ifs <;> ((try unfold Wire at *); omega)
          rw [hσ, h59_601 q h59.1 h59.2, sym20]
          exact hread_agree _ (hrefs_sel q h59.1 h59.2)
        · have hnotDst : ∀ o ∈ Selector20.prepOps20 Selector20.canonPorts, q ≠ o.dst := by
            intro o ho; have := prepOps20_dst_range o ho; unfold Wire at *; omega
          rw [LeaveSelector.sim_outside _ _ _ hnotDst]
          unfold Selector20.start20Sel Selector20.canonPorts
          have : q ≠ 1559 ∧ q ≠ 1560 ∧ ¬(1561 ≤ q ∧ q ≤ 1580) ∧ ¬(1581 ≤ q ∧ q ≤ 1602) ∧ q ≠ 300 ∧ q ≠ 301 := by unfold Wire at *; omega
          simp [this, Expr.read]
  have hRet11 := exit_mapOp (σ20 j) inDom20 (fun x y hx hy => σ20_inj j hx hy)
    (Selector20.retireOps20 Selector20.canonPorts) hretDom u10.basis
    (Selector20.post20 Selector20.canonPorts k) (Selector20.selector20_certs k).2.2.2.2.2.1 u10 n8 hret_match
  rw [(prep_map_eq j).2, ← (fix34_eq j).2.2.1] at hRet11
  generalize hu11 : run (GateMirror.forward (leaveFix11_20 (start20 j))) n8 u10 = u11 at hRet11
  let n9 := n8.drop (measurementCount (GateMirror.forward (leaveFix11_20 (start20 j))))
  have hret_dst_out : ∀ q : Nat, ¬ (1581 ≤ q ∧ q ≤ 1602) →
      ∀ o ∈ Selector20.retireOps20 Selector20.canonPorts, q ≠ σ20 j o.dst := by
    intro q hq o ho
    have hd := retireOps20_dst_range o ho
    have hσ : σ20 j o.dst = o.dst := by unfold σ20; split_ifs <;> ((try unfold Wire at *); omega)
    rw [hσ]; intro e; exact hq (e ▸ hd)
  have hu11_keep : ∀ q : Nat, ¬ (1581 ≤ q ∧ q ≤ 1602) → u11.basis q = u10.basis q := fun q hq =>
    hRet11.2.2 q (hret_dst_out q hq)
  have hu11_zero : ∀ q : Nat, 1581 ≤ q → q ≤ 1602 → u11.basis q = false := by
    intro q h1 h2
    have hσ : σ20 j q = q := by unfold σ20; split_ifs <;> ((try unfold Wire at *); omega)
    rw [← hσ, hRet11.2.1 q (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold Wire at *; omega, h2⟩))))]
    have hc := of_decide_eq_true (List.all_eq_true.mp (Selector20.selector20_certs k).2.2.2.2.2.2 q
      (by simp only [List.mem_range'_1]; omega))
    rw [hc]; simp [Selector20.restored20Sel, Selector20.start20Sel, Selector20.canonPorts,
      show q ≠ 300 by omega, show q ≠ 301 by omega, show q ≠ 1559 by omega, show q ≠ 1560 by omega,
      show ¬(1561 ≤ q ∧ q ≤ 1580) by omega, h1, h2, Expr.read]
  have hu11_59 : u11.basis 1559 = left20 k := by
    rw [hu11_keep 1559 (by omega), h59_601 1559 (by decide) (by decide), sym20]
    have h59 : sim (Selector20.prepOps20 Selector20.canonPorts) (Selector20.start20Sel Selector20.canonPorts k) 1559 =
        .bit (left20 k) := by
      rw [LeaveSelector.sim_outside _ _ _ (fun o ho => by have := prepOps20_dst_range o ho; unfold Wire at *; omega)]; rfl
    rw [h59]; rfl
  have hu11_60 : u11.basis 1560 = hot20 k 20 := by
    rw [hu11_keep 1560 (by omega), h59_601 1560 (by decide) (by decide), sym20]
    have h60 : sim (Selector20.prepOps20 Selector20.canonPorts) (Selector20.start20Sel Selector20.canonPorts k) 1560 =
        .bit (hot20 k 20) := by
      rw [LeaveSelector.sim_outside _ _ _ (fun o ho => by have := prepOps20_dst_range o ho; unfold Wire at *; omega)]; rfl
    rw [h60]; rfl
  have hu11_hits : ∀ i < 20, u11.basis (LeaveSelector.tags i) = hot20 k i := by
    intro i hi
    rw [hu11_keep _ (by simp [LeaveSelector.tags]; unfold Wire at *; omega),
      h59_601 _ (by simp [LeaveSelector.tags]; unfold Wire at *; omega) (by simp [LeaveSelector.tags]; unfold Wire at *; omega), sym20]
    have hti : sim (Selector20.prepOps20 Selector20.canonPorts) (Selector20.start20Sel Selector20.canonPorts k) (1561 + i) =
        .bit (hot20 k i) := by
      rw [LeaveSelector.sim_outside _ _ _ (fun o ho => by have := prepOps20_dst_range o ho; unfold Wire at *; omega)]
      simp [Selector20.start20Sel, show 1561 + i ≠ 1559 by omega, show 1561 + i ≠ 1560 by omega,
        show 1561 ≤ 1561 + i ∧ 1561 + i ≤ 1580 by omega]
    exact congrArg (Expr.read _) hti
  have hu11_swaps : right20 k = true → ∀ i < 20, i ≤ key20 k → u11.basis (swaps20 j i) = decide (i = key20 k) := by
    intro hr i hi hle
    have sw := swaps20_bounds j ⟨i, hi⟩
    rw [hu11_keep _ (by dsimp only at sw; (try unfold Wire at *); omega)]
    exact hswaps hr i hi hle
  have hu12_eq : run (GateMirror.forward (leaveFix12_20 (start20 j))) n9 u11 =
      ⟨u11.phase, fun q => if q = 1560 then right20 k else if 1561 ≤ q ∧ q ≤ 1580 then false else u11.basis q⟩ := by
    rw [(fix34_eq j).2.2.2.1]
    by_cases hr : right20 k = true
    · have hkey_le : key20 k ≤ 20 := by have := k.isLt; unfold key20; omega
      have hrt := HighBankFirstHit.retire_selected (hit20_layout j) u11 n9
        (fun i hi r hr' => swaps20_disj_tags j ⟨i, hi⟩ ⟨r, hr'⟩) (key20 k)
        (by simpa [hot20, hr, show (key20 k = 20) = (20 ≤ key20 k) by apply propext; omega] using hu11_60)
        (fun i hi => by simpa [hot20, hr, eq_comm] using hu11_hits i hi) (hu11_swaps hr)
      rw [hrt]; apply congrArg₂ State.mk rfl; funext q
      unfold HighBankFirstHit.retireBasis
      by_cases q60 : q = 1560
      · subst q60; simp [hr]
      · simp only [if_neg q60]
        by_cases qh : 1561 ≤ q ∧ q ≤ 1580
        · rw [if_pos ⟨q - 1561, by unfold Wire at *; omega, by simp [LeaveSelector.tags]; unfold Wire at *; omega⟩, if_pos qh]
        · rw [if_neg (fun ⟨i, hi, e⟩ => qh (by simp [LeaveSelector.tags] at e; unfold Wire at *; omega)), if_neg qh]
    · have hrf : right20 k = false := Bool.eq_false_iff.mpr hr
      have hrt := HighBankFirstHit.retire_inactive (hit20_layout j) u11 n9
        (by simpa [hot20, hrf] using hu11_60) (fun i hi => by simpa [hot20, hrf] using hu11_hits i hi)
      rw [hrt]; apply congrArg₂ State.mk rfl; funext q
      by_cases q60 : q = 1560
      · subst q60; simpa [hot20, hrf] using hu11_60
      · by_cases qh : 1561 ≤ q ∧ q ≤ 1580
        · simp only [if_neg q60, if_pos qh]
          have := hu11_hits (q - 1561) (by unfold Wire at *; omega)
          simp only [LeaveSelector.tags, show 1561 + (q - 1561) = q by unfold Wire at *; omega, hot20, hrf, Bool.false_and] at this
          exact this
        · simp [q60, qh]
  generalize hu12 : run (GateMirror.forward (leaveFix12_20 (start20 j))) n9 u11 = u12 at hu12_eq
  let n10 := n9.drop (measurementCount (GateMirror.forward (leaveFix12_20 (start20 j))))
  have hmf := mode20_flags (en.basis (e0P20 (start20 j) + 3)) (en.basis (e0P20 (start20 j) + 4)) z.u
  rw [← hmode] at hmf
  have huFin_eq : run (GateMirror.forward (lowSign20 (start20 j))) n10 u12 = ⟨u12.phase, cleared20 u10.basis⟩ := by
    rw [(fix34_eq j).2.2.2.2]
    refine flag_retire (e0P20 (start20 j) + 3) (e0P20 (start20 j) + 4) true u12 (cleared20 u10.basis) n10
      (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega)
      (by simp [cleared20]) (by simp [cleared20]) ?_
    funext q
    rw [hu12_eq]; unfold flagUpdate cleared20
    by_cases q59 : q = 1559
    · subst q59; simp only [if_pos rfl, if_neg (by decide : (1559 : Wire) ≠ 1560), if_neg (by omega : ¬(1561 ≤ 1559 ∧ 1559 ≤ 1580)),
        if_neg (show ¬(1559 ≤ e0P20 (start20 j) + 3 ∧ e0P20 (start20 j) + 3 ≤ 1602) by (try unfold Wire at *); omega),
        if_neg (show ¬(1559 ≤ e0P20 (start20 j) + 4 ∧ e0P20 (start20 j) + 4 ≤ 1602) by (try unfold Wire at *); omega),
        hu11_59, h3, h4]
      exact hmf.1
    · by_cases q60 : q = 1560
      · subst q60; simp only [if_neg q59, if_pos rfl,
          if_neg (show ¬(1559 ≤ e0P20 (start20 j) + 3 ∧ e0P20 (start20 j) + 3 ≤ 1602) by (try unfold Wire at *); omega),
          if_neg (show ¬(1559 ≤ e0P20 (start20 j) + 4 ∧ e0P20 (start20 j) + 4 ≤ 1602) by (try unfold Wire at *); omega),
          h3, h4]
        exact hmf.2.1
      · simp only [if_neg q59, if_neg q60]
        by_cases qh : 1561 ≤ q ∧ q ≤ 1580
        · simp [qh, show 1559 ≤ q ∧ q ≤ 1602 by unfold Wire at *; omega]
        · by_cases qr : 1581 ≤ q ∧ q ≤ 1602
          · simp [qh, show 1559 ≤ q ∧ q ≤ 1602 by unfold Wire at *; omega, hu11_zero q qr.1 qr.2]
          · simp [qh, show ¬(1559 ≤ q ∧ q ≤ 1602) by (try unfold Wire at *); omega, hu11_keep q qr]
  have hph : u12.phase = u10.phase := by rw [hu12_eq]; exact hRet11.1
  rw [List.append_assoc, forward_app, forward_app, run_append, run_append, run_take, run_take, hu11, hu12, huFin_eq, hph]

attribute [local irreducible] run in
/-- A program that never touches wire `t` commutes with a write to `t` (VAST3, margin 21 G3). -/
private theorem run_writeBit_off20 (P : Program) (t : Wire) (ht : t ∉ wires P) (s : State) (m : List Bool) (b : Bool) :
    run P m ⟨s.phase, writeBit s.basis t b⟩ = ⟨(run P m s).phase, writeBit (run P m s).basis t b⟩ := by
  have agree : ∀ q ∈ wires P, (⟨s.phase, writeBit s.basis t b⟩ : State).basis q = s.basis q := by
    intro q hq
    have hne : q ≠ t := fun e => ht (e ▸ hq)
    simp [writeBit, Function.update_of_ne hne]
  obtain ⟨hph, hw⟩ := ECDSAAdd.Arithmetic.run_local_increment P _ s m agree
  have hphase : (run P m ⟨s.phase, writeBit s.basis t b⟩).phase = (run P m s).phase := by
    revert hph
    cases (run P m ⟨s.phase, writeBit s.basis t b⟩).phase <;> cases (run P m s).phase <;> cases s.phase <;> simp
  apply congrArg₂ State.mk hphase
  funext q
  by_cases hq : q = t
  · subst hq
    rw [run_preserves_outside _ _ _ _ ht]
    simp [writeBit]
  · by_cases hqP : q ∈ wires P
    · rw [hw q hqP]; simp [writeBit, Function.update_of_ne hq]
    · have h1 := run_preserves_outside P m ⟨s.phase, writeBit s.basis t b⟩ q hqP
      have h2 := run_preserves_outside P m s q hqP
      rw [h1]
      simp only [writeBit, Function.update_of_ne hq]
      exact h2.symm

private theorem g3_forward20 (s : Nat) : GateMirror.forward (glueG3_20 s) =
    [.CX (e0P20 s + 6) (bankW20 s 0), .CCX (tagsP20.getD 0 0) (bankW20 s 0) (b0P20 s - 1),
     .CX (e0P20 s + 6) (bankW20 s 0)] := rfl

private theorem g3_mc20 (s : Nat) : measurementCount (GateMirror.forward (glueG3_20 s)) = 0 := by
  rw [g3_forward20]; rfl

private theorem g3_ne20 : ∀ j : Fin 10,
    e0P20 (start20 j) + 6 ≠ bankW20 (start20 j) 0 ∧ tagsP20.getD 0 0 ≠ bankW20 (start20 j) 0 ∧
    b0P20 (start20 j) - 1 ≠ e0P20 (start20 j) + 6 ∧ b0P20 (start20 j) - 1 ≠ bankW20 (start20 j) 0 ∧
    b0P20 (start20 j) - 1 ≠ tagsP20.getD 0 0 := by decide +kernel

theorem g3_off_join_all : ∀ j : Fin 10,
    (GateMirror.forward (leaveJoinMove20 (start20 j))).all
      (fun i => decide ((b0P20 (start20 j) - 1 : Wire) ∉ i.wires)) = true := by
  decide +kernel

private theorem g3_off_join (j : Fin 10) :
    (b0P20 (start20 j) - 1 : Wire) ∉ wires (GateMirror.forward (leaveJoinMove20 (start20 j))) :=
  CompareDecoder.BoundaryLoan.not_mem_wires_of_all _ _ (g3_off_join_all j)

private theorem g3_off_fix10 : ∀ j : Fin 10,
    (b0P20 (start20 j) - 1 : Wire) ∉ wires (GateMirror.forward (fix10P20 (start20 j))) := by decide +kernel

private theorem g3_off_rest_all : ∀ j : Fin 10,
    (GateMirror.forward (leaveFix11_20 (start20 j) ++ leaveFix12_20 (start20 j) ++
      lowSign20 (start20 j))).all
      (fun i => decide ((b0P20 (start20 j) - 1 : Wire) ∉ i.wires)) = true := by
  decide +kernel

private theorem g3_off_rest (j : Fin 10) :
    (b0P20 (start20 j) - 1 : Wire) ∉ wires (GateMirror.forward
      (leaveFix11_20 (start20 j) ++ leaveFix12_20 (start20 j) ++ lowSign20 (start20 j))) :=
  CompareDecoder.BoundaryLoan.not_mem_wires_of_all _ _ (g3_off_rest_all j)

private theorem live20_ne_b0 : ∀ j : Fin 10, ∀ i < wpP20 (start20 j) + 20,
    live20 j i ≠ b0P20 (start20 j) - 1 := by decide +kernel

private theorem free20_ne_b0 : ∀ j : Fin 10, ∀ i : Fin 22,
    (columnsP20 (start20 j))[i.val].free ≠ b0P20 (start20 j) - 1 := by decide +kernel

/-- The carry adjustment preserves a spare high bit on positive far inputs. -/
private theorem adjusted_lt_short (x w : Nat) (cin neg : Bool)
    (pos : 2 ≤ x) (room : x + 1 < 2 ^ (w - 1)) :
    HighBankAdjust.adjusted x w cin neg < 2 ^ (w - 1) := by
  have upper : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have bit : cin.toNat ≤ 1 := by cases cin <;> decide
  cases neg
  · change (x + cin.toNat) % 2 ^ w < _
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · change (x + 2 ^ w - cin.toNat) % 2 ^ w < _
    rw [show x + 2 ^ w - cin.toNat = (x - cin.toNat) + 2 ^ w by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

set_option maxHeartbeats 16000000 in
theorem core20_result (j : Fin 10) (s : State) (m : List Bool) (z : SkywalkNat.State)
    (G sg : Bool) (small : Small20 (sbP20 (start20 j)) z) (odd : z.v % 2 = 1)
    (room : high (sbP20 (start20 j)) 20 z + 1 < 2 ^ wpP20 (start20 j))
    (shortRoom : start20 j < 225 → high (sbP20 (start20 j)) 20 z + 1 < 2 ^ (wpP20 (start20 j) - 1))
    (fit : TrueMiddle20.F j z < 2 ^ liveW20 (start20 j))
    (ready : onRails20 j 20 (SkywalkRails.encode G sg
      (step^[20] (TrueMiddle20.r j z)).u (step^[20] (TrueMiddle20.r j z)).v) s.basis)
    (fresh : s.basis (e0P20 (start20 j) + 5) = false)
    (scratch : ∀ q ∈ 1556 :: 1557 :: 1558 :: fullC20, s.basis q = false)
    (temp : ∀ p ∈ longPairs20 j, s.basis p.2 = false)
    (clean : ∀ q ∈ carries20 j, s.basis q = false)
    (c1623 : s.basis 1623 = false) (c1624 : s.basis 1624 = false)
    (crtScratch : ∀ k < 10, s.basis (poolW20 (start20 j) (22 + k)) = false)
    (padding : ∀ i, wpP20 (start20 j) ≤ i → i < wpP20 (start20 j) + 20 → s.basis (bankW20 (start20 j) i) = false)
    (bank : regValue (ys20 j) s.basis = if far (sbP20 (start20 j)) 20 z then high (sbP20 (start20 j)) 20 z else 0)
    (zero : ∀ q ∈ watched20 j, s.basis q = false)
    (par : oddRead20 j s.basis = oddBits (letters 20 (TrueMiddle20.r j z)))
    (farBit : s.basis (e0P20 (start20 j) + 3) = decide (far (sbP20 (start20 j)) 20 z))
    (sideBit : s.basis (e0P20 (start20 j) + 4) =
      (decide (far (sbP20 (start20 j)) 20 z) && decide (2 ^ sbP20 (start20 j) ≤ z.u)))
    (events : right20 (actualMode20 (sbP20 (start20 j)) z) = true →
      ∀ i < 20, i ≤ key20 (actualMode20 (sbP20 (start20 j)) z) →
        s.basis (swaps20 j i) = decide (i = key20 (actualMode20 (sbP20 (start20 j)) z)))
    (flag : (s.basis (e0P20 (start20 j) + 4) ^^ (s.basis (e0P20 (start20 j) + 3) &&
      s.basis (OB5.sig (start20 j + 19) (start20 j + 1044)))) =
      decide (far (sbP20 (start20 j)) 20 z ∧ farKey20 (sbP20 (start20 j)) z = 0)) :
    let en := run (GateMirror.forward (entryLeave20 (start20 j))) m s
    let out := run (core20Prog j) m s
    let k := actualMode20 (sbP20 (start20 j)) z
    out.phase = s.phase ∧
    (∀ i < wpP20 (start20 j) + 20, out.basis (live20 j i) = (TrueMiddle20.F j z).testBit i) ∧
    (∀ i : Fin 22, out.basis (columnsP20 (start20 j))[i.val].free = false) ∧
    (∀ q, 1559 ≤ q → q ≤ 1602 → out.basis q = false) ∧
    out.basis (e0P20 (start20 j) + 3) = decide (far (sbP20 (start20 j)) 20 z) ∧
    out.basis (e0P20 (start20 j) + 4) =
      (decide (far (sbP20 (start20 j)) 20 z) && decide (2 ^ sbP20 (start20 j) ≤ z.u)) ∧
    out.basis (e0P20 (start20 j) + 5) = en.basis (e0P20 (start20 j) + 5) ∧
    out.basis (e0P20 (start20 j) + 6) = (decide (far (sbP20 (start20 j)) 20 z) && HighBankSum.crossBit (TrueMiddle20.d j z)) ∧
    out.basis (e0P20 (start20 j) + 7) = Selector20.nearby20 k ∧
    out.basis 1556 = en.basis 1556 ∧ out.basis 1557 = en.basis 1557 ∧ out.basis 1558 = en.basis 1558 ∧
    out.basis (a0P20 (start20 j) - 1) = (TrueMiddle20.F j z).testBit 0 ∧
    out.basis (b0P20 (start20 j) - 1) = (en.basis (b0P20 (start20 j) - 1) ^^
      (decide (far (sbP20 (start20 j)) 20 z ∧ farKey20 (sbP20 (start20 j)) z = 0) &&
        ((HighBankAdjust.adjusted (high (sbP20 (start20 j)) 20 z) (wpP20 (start20 j))
          (cross17 (TrueMiddle20.d j z)) (TrueMiddle20.neg j z)).testBit 0 ^^ !cross17 (TrueMiddle20.d j z)))) ∧
    regValue (fullM20 j) out.basis = 0 ∧
    (∀ q, ¬ (1559 ≤ q ∧ q ≤ 1602) → q ≠ e0P20 (start20 j) + 6 → q ≠ e0P20 (start20 j) + 7 →
      HighBankBarrel.outside (bankW20 (start20 j)) (wpP20 (start20 j) + 20) q →
      (∀ r ∈ columnsP20 (start20 j), q ≠ r.shadow ∧ q ≠ r.tube) →
      q ≠ b0P20 (start20 j) - 1 →
      out.basis q = en.basis q) := by
  replace odd : id (z.v % 2 = 1) := odd
  replace room : id (high (sbP20 (start20 j)) 20 z + 1 < 2 ^ wpP20 (start20 j)) := room
  replace fit : id (TrueMiddle20.F j z < 2 ^ liveW20 (start20 j)) := fit
  replace bank : id (regValue (ys20 j) s.basis =
    if far (sbP20 (start20 j)) 20 z then high (sbP20 (start20 j)) 20 z else 0) := bank
  obtain ⟨hs1, hs2, hsb1, hsb2, he1, he2, hwp1, hwp2, hlo1, hlo2, huw, hlw1, hlw2, htop⟩ := geom20_facts j
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have he0 : e0P20 (start20 j) = 1579 + sbP20 (start20 j) := rfl
  let k := actualMode20 (sbP20 (start20 j)) z
  have front := entry20_core j s m z G sg small ready fresh scratch temp
    (far (sbP20 (start20 j)) 20 z ∧ farKey20 (sbP20 (start20 j)) z = 0) (glueBound20 j z sg small) flag
  have parE := entry20_parity j s m
  dsimp only at front
  generalize hen : run (GateMirror.forward (entryLeave20 (start20 j))) m s = en at front parE
  let n1 := m.drop (measurementCount (GateMirror.forward (entryLeave20 (start20 j))))
  have keptE (q : Nat) (ok : ¬ ((a0P20 (start20 j) - 1 ≤ q ∧ q ≤ a0P20 (start20 j) + 20) ∨
      (b0P20 (start20 j) - 1 ≤ q ∧ q ≤ b0P20 (start20 j) + 20) ∨
      (start20 j + 16 ≤ q ∧ q ≤ start20 j + 35) ∨
      (1556 ≤ q ∧ q ≤ 1578) ∨ q = e0P20 (start20 j) + 5)) : en.basis q = s.basis q := by
    rw [← hen]; exact entry20_keep j q ok s m
  have zeroE : ∀ q ∈ watched20 j, en.basis q = false := by
    intro q hq
    simp only [watched20, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1] at hq
    rcases hq with (rfl | rfl) | ⟨lo, hi⟩
    · exact (keptE _ (by omega)).trans (zero _ (by simp [watched20]))
    · exact (keptE _ (by omega)).trans (zero _ (by simp [watched20]))
    · by_cases h78 : q ≤ 1578
      · exact (front.2.2.2.2.2.2 q (by
          simp only [List.mem_cons, fullM20, List.mem_map, List.mem_range, not_or, not_exists, not_and]
          exact ⟨by (try unfold Wire at *); omega, by (try unfold Wire at *); omega, by (try unfold Wire at *); omega,
            fun i hi e => by (try unfold Wire at *); omega⟩)
          (Or.inr (by (try unfold Wire at *); omega)) (by (try unfold Wire at *); omega) (fun hm => by
            obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hm
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range] at hi
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
            rcases hq' with rfl | rfl <;> ((try unfold Wire at *); omega))).trans (zero q (by simp only [watched20, List.mem_append, List.mem_range'_1]; right; (try unfold Wire at *); omega))
      · exact (keptE q (by (try unfold Wire at *); omega)).trans (zero q (by simp only [watched20, List.mem_append, List.mem_range'_1]; right; (try unfold Wire at *); omega))
  have modeE : k = farMode20 (en.basis (e0P20 (start20 j) + 3)) (en.basis (e0P20 (start20 j) + 4)) z.u := by
    rw [keptE _ (by (try unfold Wire at *); omega), keptE _ (by (try unfold Wire at *); omega), farBit, sideBit]
    by_cases hf : far (sbP20 (start20 j)) 20 z <;> by_cases hu : 2 ^ sbP20 (start20 j) ≤ z.u <;>
      simp [k, actualMode20, farMode20, hf, hu]
  have eventsE : right20 k = true → ∀ i < 20, i ≤ key20 k → en.basis (swaps20 j i) = decide (i = key20 k) := by
    intro on i hi hle
    have sw := swaps20_bounds j ⟨i, hi⟩
    exact (keptE _ (by dsimp only at sw; (try unfold Wire at *); omega)).trans (events on i hi hle)
  have hsel := selPrefix20_run j en n1 z.u k modeE zeroE eventsE
  dsimp only at hsel
  let ref : State := ⟨en.phase, fun q =>
    if q ∈ List.range' 1559 44 ∨ q = e0P20 (start20 j) + 6 ∨ q = e0P20 (start20 j) + 7
    then (if q = e0P20 (start20 j) + 6 then sym20 j k en.basis 300
          else if q = e0P20 (start20 j) + 7 then sym20 j k en.basis 301
          else sym20 j k en.basis q)
    else en.basis q⟩
  have href_out (q : Nat) (h1 : ¬(1559 ≤ q ∧ q ≤ 1602)) (h6 : q ≠ e0P20 (start20 j) + 6) (h7 : q ≠ e0P20 (start20 j) + 7) :
      ref.basis q = en.basis q := by
    dsimp only [ref]; rw [if_neg (by simp only [List.mem_range'_1]; unfold Wire at *; omega)]
  have href_in (q : Nat) (h1 : 1559 ≤ q) (h2 : q ≤ 1602) :
      ref.basis q = sym20 j k en.basis q := by
    dsimp only [ref]
    rw [if_pos (Or.inl (by simp only [List.mem_range'_1]; unfold Wire at *; omega)),
      if_neg (by unfold Wire at *; omega), if_neg (by unfold Wire at *; omega)]
  have href_6_sym : ref.basis (e0P20 (start20 j) + 6) = sym20 j k en.basis 300 := by
    dsimp only [ref]; rw [if_pos (Or.inr (Or.inl rfl)), if_pos rfl]
  have href_7_sym : ref.basis (e0P20 (start20 j) + 7) = sym20 j k en.basis 301 := by
    dsimp only [ref]; rw [if_pos (Or.inr (Or.inr rfl)), if_neg (by unfold Wire at *; omega), if_pos rfl]
  generalize huSel_def : run (GateMirror.forward (selPrefix20 (start20 j))) n1 en = uSel at hsel
  have huSel : uSel = MoveChain.clrAll (e0P20 (start20 j) + 6) (moveRows20 (start20 j)) ref := hsel
  have hX_en : ∀ i : Nat, i < 22 → en.basis (a0P20 (start20 j) - 1 + i) = (TrueMiddle20.X j z).testBit i := by
    intro i hi
    rw [front.2.2.2.2.2.1 i hi]; rfl
  have htc := trueControls20 j z small odd room en.basis (fun i hi => hX_en i (by unfold Wire at *; omega)) (parE.trans par)
  have hclr_out : ∀ q : Nat, (∀ i : Nat, i < 21 → q ≠ a0P20 (start20 j) - 1 + i) → uSel.basis q = ref.basis q := by
    intro q hq
    rw [huSel]
    have aux : ∀ (rs : List MoveChain.Row) (st : State), (∀ r ∈ rs, q ≠ r.2) →
        (MoveChain.clrAll (e0P20 (start20 j) + 6) rs st).basis q = st.basis q := by
      intro rs; induction rs with
      | nil => intro st _; rfl
      | cons r rs ih =>
        intro st h; exact (ih _ (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))).trans
          (MoveChain.wb_other _ _ _ _ (h r List.mem_cons_self))
    apply aux; intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at hi; exact hq i hi
  have hclr_a : ∀ i : Nat, i < 22 → uSel.basis (a0P20 (start20 j) - 1 + i) =
      if Selector20.enabled20 k && decide (i = Selector20.key20 k) then false else (TrueMiddle20.X j z).testBit i := by
    intro i hi
    have href_a : ref.basis (a0P20 (start20 j) - 1 + i) = (TrueMiddle20.X j z).testBit i := by
      rw [href_out _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega)]; exact hX_en i hi
    have href_t : ∀ r : Nat, r < 21 → ref.basis (tagsP20.getD r 0) = (Selector20.enabled20 k && decide (r = Selector20.key20 k)) := by
      intro r hr; have tr := tagsP20_getD_range hr
      rw [href_in _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
      unfold sym20; rw [(Selector20.selector20_certs k).1 ⟨r, hr⟩]; rfl
    have href_6 : ref.basis (e0P20 (start20 j) + 6) =
        if Selector20.enabled20 k then (TrueMiddle20.X j z).testBit (Selector20.key20 k) else false := by
      rw [href_6_sym]
      change (sim (Selector20.prepOps20 Selector20.canonPorts) (Selector20.start20Sel Selector20.canonPorts k)
        Selector20.canonPorts.crossing).read (fun w => en.basis (σ20 j w)) = _
      rw [(Selector20.selector20_certs k).2.2.1, Selector20.crossing20]
      cases hen : Selector20.enabled20 k
      · rfl
      · simp only [if_true, Expr.read, Selector20.canonPorts]
        have hklt : Selector20.key20 k < 21 := by have := k.isLt; unfold Selector20.key20; omega
        have hσ : σ20 j (200 + Selector20.key20 k) = a0P20 (start20 j) - 1 + Selector20.key20 k := by
          unfold σ20; simp only [Wire]; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
        rw [hσ, hX_en _ (by omega)]
    rw [huSel]
    have hsep : ∀ r ∈ moveRows20 (start20 j), r.1 ≠ e0P20 (start20 j) + 6 ∧ r.2 ≠ e0P20 (start20 j) + 6 ∧
        ∀ r' ∈ moveRows20 (start20 j), r.1 ≠ r'.2 := fun r hr =>
      ⟨(MoveChain.apart_sep _ _ (move20_geom j).1 r hr).1, (MoveChain.apart_sep _ _ (move20_geom j).1 r hr).2.1,
       fun r' hr' => MoveChain.apart_cross _ _ (move20_geom j).1 r' hr' r hr⟩
    have hnd : ((moveRows20 (start20 j)).map Prod.snd).Nodup := by
      simp only [moveRows20, List.map_map, Function.comp]
      exact List.Nodup.map_on (fun a _ b _ e => by simp only [Function.comp_apply] at e; unfold Wire at *; omega) List.nodup_range
    rw [clrAll_basis_at (e0P20 (start20 j) + 6) (a0P20 (start20 j) - 1 + i) _ _ hsep hnd]
    by_cases hi21 : i < 21
    · have hfind : (moveRows20 (start20 j)).find? (fun r => decide (r.2 = a0P20 (start20 j) - 1 + i)) =
          some (tagsP20.getD i 0, a0P20 (start20 j) - 1 + i) := by
        have hmem : (tagsP20.getD i 0, a0P20 (start20 j) - 1 + i) ∈ moveRows20 (start20 j) :=
          List.mem_map.mpr ⟨i, List.mem_range.mpr hi21, rfl⟩
        cases h : (moveRows20 (start20 j)).find? (fun r => decide (r.2 = a0P20 (start20 j) - 1 + i)) with
        | none => have := (List.find?_eq_none.mp h) _ hmem; simp at this
        | some r' =>
          have hr' := List.mem_of_find?_eq_some h
          have heq' : r'.2 = a0P20 (start20 j) - 1 + i :=
            of_decide_eq_true (List.find?_some (p := fun r : MoveChain.Row => decide (r.2 = a0P20 (start20 j) - 1 + i)) h)
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr'; rw [List.mem_range] at ht
          have : t = i := by dsimp only at heq'; unfold Wire at *; omega
          subst this; rfl
      rw [hfind]; dsimp only
      rw [href_a, href_t i hi21, href_6]
      cases hen : Selector20.enabled20 k <;> by_cases hik : i = Selector20.key20 k <;> simp [hik]
    · have hnone : (moveRows20 (start20 j)).find? (fun r => decide (r.2 = a0P20 (start20 j) - 1 + i)) = none := by
        rw [List.find?_eq_none]; intro r hr
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at ht
        simp only [decide_eq_true_eq]; omega
      rw [hnone]; dsimp only; rw [href_a]
      have hne : i ≠ Selector20.key20 k := by have := k.isLt; unfold Selector20.key20; omega
      simp [hne]
  have uSel_phase : uSel.phase = s.phase := by
    rw [huSel]
    have aux : ∀ (rs : List MoveChain.Row) (st : State), (MoveChain.clrAll (e0P20 (start20 j) + 6) rs st).phase = st.phase := by
      intro rs; induction rs with | nil => intro _; rfl | cons r rs ih => intro st; exact ih _
    exact (aux _ _).trans front.1
  let n2 := n1.drop (measurementCount (GateMirror.forward (selPrefix20 (start20 j))))
  -- Step A: `leaveAdjust20`
  have hAdjPre_q (q : Nat) (hq : q ≠ e0P20 (start20 j) + 3) :
      (⟨uSel.phase, writeBit uSel.basis (e0P20 (start20 j) + 3)
        (uSel.basis (e0P20 (start20 j) + 3) ^^ uSel.basis (e0P20 (start20 j) + 6))⟩ : State).basis q = uSel.basis q := by
    simp [writeBit, hq]
  let uPre : State := ⟨uSel.phase, writeBit uSel.basis (e0P20 (start20 j) + 3)
    (uSel.basis (e0P20 (start20 j) + 3) ^^ uSel.basis (e0P20 (start20 j) + 6))⟩
  have hbank_uSel : regValue (ys20 j) uSel.basis = regValue (ys20 j) s.basis := by
    rw [regValue_eq_iff]; intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rcases bank20_cases j (i := i) (by omega) with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩
    · rw [e, hclr_out _ (fun r _ => by unfold Wire at *; omega),
        href_out _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
      exact keptE _ (by unfold Wire at *; omega)
    · rw [hclr_out _ (fun r _ => by (try unfold Wire at *); omega),
        href_out _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
      exact keptE _ (by (try unfold Wire at *); omega)
    · omega
  have hclean_uPre : ∀ q ∈ carries20 j, uPre.basis q = false := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rcases pool20_cases j i with ⟨_, e⟩ | ⟨_, e⟩ <;>
    · rw [e, hAdjPre_q _ (by unfold Wire at *; omega), hclr_out _ (fun r _ => by unfold Wire at *; omega),
        href_out _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
      exact (keptE _ (by unfold Wire at *; omega)).trans (clean _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, e⟩))
  have habsent_1601 : (1601 : Wire) ∉ ys20 j := by
    intro h; obtain ⟨i, hi, e⟩ := List.mem_map.mp h; rw [List.mem_range] at hi
    rcases bank20_cases j (i := i) (by omega) with ⟨_, ea⟩ | ⟨_, _, ea, _, _⟩ | ⟨_, ea, _, _⟩ <;>
      (rw [ea] at e; (try unfold Wire at *); omega)
  have hys_len : (ys20 j).length = wpP20 (start20 j) := by simp [ys20]
  have hcar_len : (carries20 j).length + 1 = (ys20 j).length := by simp [carries20, ys20]; omega
  have hAdj := HighBankAdjust.correct (ys20 j) (carries20 j) (e0P20 (start20 j) + 3) 1601
    (middle20_adjust_nodup j) habsent_1601 hcar_len uPre n2 hclean_uPre
  clear hcar_len
  have huAdj_eq : run (GateMirror.forward (leaveAdjust20 (start20 j))) n2 uSel =
      run (HighBankAdjust.adjust (ys20 j) (carries20 j) (e0P20 (start20 j) + 3) 1601) n2 uPre := by
    have hsplit : GateMirror.forward (leaveAdjust20 (start20 j)) =
        [.CX (e0P20 (start20 j) + 6) (e0P20 (start20 j) + 3)] ++
          HighBankAdjust.adjust (ys20 j) (carries20 j) (e0P20 (start20 j) + 3) 1601 := by
      simp only [leaveAdjust20, leaveAdjustCore20, forward_app]
      congr 1; exact forward_adjustG _ _ _ _
    have hcx : run [.CX (e0P20 (start20 j) + 6) (e0P20 (start20 j) + 3)] n2 uSel = uPre := by
      unfold run; unfold run; rfl
    have hdrop : n2.drop (measurementCount [.CX (e0P20 (start20 j) + 6) (e0P20 (start20 j) + 3)]) = n2 :=
      List.drop_zero
    rw [hsplit, run_append, run_take, hcx, hdrop]
  generalize huAdj_def : run (GateMirror.forward (leaveAdjust20 (start20 j))) n2 uSel = uAdj at huAdj_eq
  rw [← huAdj_eq] at hAdj
  have hys_uPre : regValue (ys20 j) uPre.basis = regValue (ys20 j) s.basis := by
    rw [← hbank_uSel, regValue_eq_iff]; intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rcases bank20_cases j (i := i) (by omega) with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;>
      (rw [e]; exact hAdjPre_q _ (by (try unfold Wire at *); omega))
  clear hbank_uSel
  let H := HighBankAdjust.adjusted (regValue (ys20 j) s.basis) (wpP20 (start20 j))
    (uSel.basis (e0P20 (start20 j) + 3) ^^ uSel.basis (e0P20 (start20 j) + 6)) (uSel.basis 1601)
  have hH_val : regValue (ys20 j) uAdj.basis = H := by
    have h := hAdj.2.2; rw [hys_len, hys_uPre] at h
    have h3 : uPre.basis (e0P20 (start20 j) + 3) = (uSel.basis (e0P20 (start20 j) + 3) ^^ uSel.basis (e0P20 (start20 j) + 6)) := by
      simp [uPre, writeBit]
    have h1601 : uPre.basis 1601 = uSel.basis 1601 := hAdjPre_q 1601 (by (try unfold Wire at *); omega)
    rw [h3, h1601] at h; exact h
  clear hys_uPre
  replace hAdj := And.intro hAdj.1 (And.intro hAdj.2.1 trivial)
  have hAdj_frame (q : Nat) (hq : q ∉ ys20 j) (hq3 : q ≠ e0P20 (start20 j) + 3) :
      uAdj.basis q = uSel.basis q := (hAdj.2.1 q hq).trans (hAdjPre_q q hq3)
  have hnotYs : ∀ q : Nat, (q ≤ 785 ∨ (1556 ≤ q ∧ q ≤ 1635) ∨ e0P20 (start20 j) + 3 ≤ q) → q ∉ ys20 j := by
    intro q hq hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
    rcases bank20_cases j (i := i) (by omega) with ⟨_, ea⟩ | ⟨_, _, ea, _, _⟩ | ⟨_, ea, _, _⟩ <;>
      (rw [ea] at e; (try unfold Wire at *); omega)
  have hnotYs_pad : ∀ i, wpP20 (start20 j) ≤ i → i < wpP20 (start20 j) + 20 → bankW20 (start20 j) i ∉ ys20 j := by
    intro i lo hi hm; obtain ⟨r, hr, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hr
    have := bank20_inj j (by omega) (by omega) e; omega
  have hu3 : uSel.basis (e0P20 (start20 j) + 3) = decide (far (sbP20 (start20 j)) 20 z) := by
    rw [hclr_out _ (fun r _ => by (try unfold Wire at *); omega),
      href_out _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
    exact (keptE _ (by unfold Wire at *; omega)).trans farBit
  have hu6 : uSel.basis (e0P20 (start20 j) + 6) =
      if far (sbP20 (start20 j)) 20 z then !cross17 (TrueMiddle20.d j z) else false := by
    rw [hclr_out _ (fun r _ => by (try unfold Wire at *); omega), href_6_sym]; exact htc.1
  have hu1601 : uSel.basis 1601 = sym20 j k en.basis 1601 := by
    rw [hclr_out _ (fun r _ => by (try unfold Wire at *); omega), href_in 1601 (by omega) (by omega)]
  have hu1602 : uSel.basis 1602 = (uSel.basis (e0P20 (start20 j) + 6) && uSel.basis 1601) := by
    rw [hclr_out _ (fun r _ => by (try unfold Wire at *); omega), href_in 1602 (by omega) (by omega), hu1601]
    rw [htc.2.1, hu6, htc.1]
  have hH_exact : (far (sbP20 (start20 j)) 20 z →
        H = HighBankAdjust.adjusted (high (sbP20 (start20 j)) 20 z) (wpP20 (start20 j))
          (cross17 (TrueMiddle20.d j z)) (TrueMiddle20.neg j z)) ∧
      (¬ far (sbP20 (start20 j)) 20 z → H = 0) := by
    constructor
    · intro hf
      simp only [H, (show regValue (ys20 j) s.basis = (if far (sbP20 (start20 j)) 20 z then high (sbP20 (start20 j)) 20 z else 0) from bank), if_pos hf, hu3, decide_eq_true hf, hu6, Bool.true_xor, Bool.not_not, hu1601]
      rw [show sym20 j k en.basis 1601 = (!decide (2 ^ sbP20 (start20 j) ≤ z.u) && IntegerHigh.negative (oddBits (letters 20 (TrueMiddle20.r j z)))) from htc.2.2.1 hf]
      unfold TrueMiddle20.neg
      exact (HighBankSum.adjusted_gate (high (sbP20 (start20 j)) 20 z) (wpP20 (start20 j))
        (cross17 (TrueMiddle20.d j z)) _
        (by have r : high (sbP20 (start20 j)) 20 z + 1 < 2 ^ wpP20 (start20 j) := room; omega)).symm
    · intro hnf
      simp only [H, (show regValue (ys20 j) s.basis = (if far (sbP20 (start20 j)) 20 z then high (sbP20 (start20 j)) 20 z else 0) from bank), if_neg hnf, hu3, decide_eq_false hnf, hu6, Bool.false_xor]
      unfold HighBankAdjust.adjusted; cases uSel.basis 1601 <;> simp
  -- Step B: `barrel20 (start20 j) false`
  let slot : Fin 22 := if far (sbP20 (start20 j)) 20 z then ⟨(TrueMiddle20.key j z).val + 1, by omega⟩ else 0
  have hslot_key : (far (sbP20 (start20 j)) 20 z → slot.val - 1 = (TrueMiddle20.key j z).val) ∧
      (¬ far (sbP20 (start20 j)) 20 z → slot.val = 0) := by
    constructor <;> intro h <;> simp [slot, h]
  have hH_narrow : H < 2 ^ (liveW20 (start20 j) - (slot.val - 1)) := by
    by_cases hf : far (sbP20 (start20 j)) 20 z
    · rw [hslot_key.1 hf]
      have hlaw := (far_result20 (sbP20 (start20 j)) (wpP20 (start20 j)) z small hf odd room).2
      change TrueMiddle20.F j z = 2 ^ (TrueMiddle20.key j z).val *
        HighBankAdjust.adjusted (high (sbP20 (start20 j)) 20 z) (wpP20 (start20 j))
          (cross17 (TrueMiddle20.d j z)) (TrueMiddle20.neg j z) + TrueMiddle20.X j z % 2 ^ (TrueMiddle20.key j z).val at hlaw
      rw [← hH_exact.1 hf] at hlaw
      have hmul : 2 ^ (TrueMiddle20.key j z).val * H < 2 ^ (TrueMiddle20.key j z).val * 2 ^ (liveW20 (start20 j) - (TrueMiddle20.key j z).val) := by
        have hkl : (TrueMiddle20.key j z).val ≤ liveW20 (start20 j) := by
          have := (TrueMiddle20.key j z).isLt; unfold CRTBarrel20.UsedWidth20 at huw; omega
        rw [← Nat.pow_add, Nat.add_sub_cancel' hkl]
        exact lt_of_le_of_lt (by rw [hlaw]; exact Nat.le_add_right _ _) fit
      exact Nat.lt_of_mul_lt_mul_left hmul
    · rw [hH_exact.2 hf]; exact Nat.two_pow_pos _
  have hH_lt_wp : H < 2 ^ wpP20 (start20 j) := by
    rw [← hH_val, ← hys_len]; exact regValue_lt _ _
  have hBar_in : HighBankBarrel.holds (bankW20 (start20 j)) (liveW20 (start20 j))
      (H <<< CRTBarrel20.entryShift false slot.val) uAdj := by
    intro i hi
    simp only [CRTBarrel20.entryShift, Bool.false_eq_true, if_false, Nat.shiftLeft_zero]
    by_cases hlt : i < wpP20 (start20 j)
    · have hget : (ys20 j).getD i 0 = bankW20 (start20 j) i := by simp [ys20, List.getD_eq_getElem?_getD, hlt]
      rw [← hget, ← hH_val]; exact HighBankAdjust.bit_read (ys20 j) i uAdj.basis (by rw [hys_len]; exact hlt)
    · rw [Nat.testBit_lt_two_pow (hH_lt_wp.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
      have hne3 : bankW20 (start20 j) i ≠ e0P20 (start20 j) + 3 := by
        rcases bank20_cases j (i := i) (by omega) with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;>
          (rw [e]; (try unfold Wire at *); omega)
      rw [hAdj_frame _ (hnotYs_pad i (by omega) (by omega)) hne3, hclr_out _ (fun r _ => by
        rcases bank20_cases j (i := i) (by omega) with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;>
          (rw [e]; (try unfold Wire at *); omega))]
      rcases bank20_cases j (i := i) (by omega) with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩
      · omega
      · omega
      · rw [href_out _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
        exact (keptE _ (by (try unfold Wire at *); omega)).trans (padding i (by omega) (by omega))
  have hBar_tags : ∀ r < 21, uAdj.basis (tagsP20.getD r 0) = decide (slot.val = r + 1) := by
    intro r hr
    have tr := tagsP20_getD_range hr
    rw [hAdj_frame _ (hnotYs _ (Or.inr (Or.inl (by (try unfold Wire at *); omega)))) (by (try unfold Wire at *); omega),
      hclr_out _ (fun x _ => by (try unfold Wire at *); omega),
      href_in _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
    unfold sym20; rw [(Selector20.selector20_certs k).1 ⟨r, hr⟩]; simp only [Expr.read]
    by_cases hf : far (sbP20 (start20 j)) 20 z
    · have hmp := actualMode20_props (sbP20 (start20 j)) z
      have hen : Selector20.enabled20 k = true := hmp.1.trans (decide_eq_true hf)
      have hkk : Selector20.key20 k = (TrueMiddle20.key j z).val := hmp.2.1 hf
      simp only [hen, Bool.true_and, slot, if_pos hf, hkk]
      exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)
    · have hmp := actualMode20_props (sbP20 (start20 j)) z
      have hen : Selector20.enabled20 k = false := hmp.1.trans (decide_eq_false hf)
      simp only [hen, Bool.false_and, slot, if_neg hf]; rfl
  have hBar_scr : ∀ r < 10, uAdj.basis (poolW20 (start20 j) (22 + r)) = false := by
    intro r hr
    have hp : poolW20 (start20 j) (22 + r) = 1625 + r := by unfold poolW20; rw [if_pos (by omega)]; (try unfold Wire at *); omega
    rw [hp, hAdj_frame _ (hnotYs _ (Or.inr (Or.inl (by (try unfold Wire at *); omega)))) (by (try unfold Wire at *); omega),
      hclr_out _ (fun x _ => by (try unfold Wire at *); omega),
      href_out _ (by omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
    exact (keptE _ (by omega)).trans (hp ▸ crtScratch r hr)
  let n3 := n2.drop (measurementCount (GateMirror.forward (leaveAdjust20 (start20 j))))
  have short (active : start20 j < 225) : H < 2 ^ (wpP20 (start20 j) - 1) := by
    by_cases hf : far (sbP20 (start20 j)) 20 z
    · rw [hH_exact.1 hf]
      exact adjusted_lt_short _ _ _ _ hf (shortRoom active)
    · rw [hH_exact.2 hf]
      exact Nat.two_pow_pos _
  have hBar := barrel20_result j false slot H uAdj n3 hH_lt_wp short hH_narrow hBar_in hBar_tags hBar_scr
  generalize huBar_def : run (barrel20 (start20 j) false) n3 uAdj = uBar at hBar
  have hBar_out_pad : ∀ i, liveW20 (start20 j) ≤ i → i < wpP20 (start20 j) + 20 →
      uBar.basis (bankW20 (start20 j) i) = ((H <<< (slot.val - 1)).testBit i) := by
    intro i hlo hhi
    have hout : HighBankBarrel.outside (bankW20 (start20 j)) (liveW20 (start20 j)) (bankW20 (start20 j) i) := fun r hr e => by
      have := bank20_inj j (by omega) (by omega) e; omega
    have hlt_shift : H <<< (slot.val - 1) < 2 ^ liveW20 (start20 j) := by
      rw [Nat.shiftLeft_eq]
      have hsl : slot.val - 1 ≤ liveW20 (start20 j) := by
        have := slot.isLt; unfold CRTBarrel20.UsedWidth20 at huw; omega
      calc H * 2 ^ (slot.val - 1) < 2 ^ (liveW20 (start20 j) - (slot.val - 1)) * 2 ^ (slot.val - 1) :=
            Nat.mul_lt_mul_of_pos_right hH_narrow (Nat.two_pow_pos _)
        _ = 2 ^ liveW20 (start20 j) := by rw [← Nat.pow_add, Nat.sub_add_cancel hsl]
    rw [Nat.testBit_lt_two_pow (hlt_shift.trans_le (Nat.pow_le_pow_right (by decide) hlo)), hBar.frame _ hout]
    by_cases hlt : i < wpP20 (start20 j)
    · have hget : (ys20 j).getD i 0 = bankW20 (start20 j) i := by simp [ys20, List.getD_eq_getElem?_getD, hlt]
      rw [← hget, HighBankAdjust.bit_read (ys20 j) i uAdj.basis (by rw [hys_len]; exact hlt), hH_val]
      have hH_lt_lw : H < 2 ^ liveW20 (start20 j) :=
        hH_narrow.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
      exact Nat.testBit_lt_two_pow (hH_lt_lw.trans_le (Nat.pow_le_pow_right (by decide) hlo))
    · have hne3 : bankW20 (start20 j) i ≠ e0P20 (start20 j) + 3 := by
        rcases bank20_cases j (i := i) (by omega) with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;>
          (rw [e]; (try unfold Wire at *); omega)
      rw [hAdj_frame _ (hnotYs_pad i (by omega) hhi) hne3, hclr_out _ (fun r _ => by
        rcases bank20_cases j (i := i) (by omega) with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;>
          (rw [e]; (try unfold Wire at *); omega))]
      rcases bank20_cases j (i := i) hhi with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩
      · omega
      · omega
      · rw [href_out _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
        exact (keptE _ (by (try unfold Wire at *); omega)).trans (padding i (by omega) hhi)
  clear hH_val hys_len hH_narrow hH_lt_wp
  have hBar_bits : ∀ i < wpP20 (start20 j) + 20,
      uBar.basis (bankW20 (start20 j) i) = (2 ^ (slot.val - 1) * H).testBit i := by
    intro i hi
    rw [Nat.mul_comm (2 ^ (slot.val - 1)) H, ← Nat.shiftLeft_eq]
    by_cases hlt : i < liveW20 (start20 j)
    · simpa only [CRTBarrel20.exitShift, Bool.false_eq_true, if_false] using hBar.bits i hlt
    · exact hBar_out_pad i (by omega) hi
  have hBar_out : ∀ q : Nat, (q ≤ 785 ∨ (1556 ≤ q ∧ q ≤ 1602) ∨ (1623 ≤ q ∧ q ≤ 1635) ∨ e0P20 (start20 j) + 3 ≤ q) →
      HighBankBarrel.outside (bankW20 (start20 j)) (liveW20 (start20 j)) q := by
    intro q hq i hi e
    rcases bank20_cases j (i := i) (by omega) with ⟨_, ea⟩ | ⟨_, _, ea, _, _⟩ | ⟨_, ea, _, _⟩ <;>
      (rw [ea] at e; (try unfold Wire at *); omega)
  have hBar_keep (q : Nat) (hq : q ≤ 785 ∨ (1556 ≤ q ∧ q ≤ 1602) ∨ (1623 ≤ q ∧ q ≤ 1635) ∨ e0P20 (start20 j) + 4 ≤ q) :
      uBar.basis q = uSel.basis q :=
    (hBar.frame q (hBar_out q (by unfold Wire at *; omega))).trans
      (hAdj_frame q (hnotYs q (by unfold Wire at *; omega)) (by (try unfold Wire at *); omega))
  -- Step C: `fix8P20`
  let n4 := n3.drop (measurementCount (barrel20 (start20 j) false))
  have hfix8_eq : GateMirror.forward (fix8P20 (start20 j)) =
      [.CX (e0P20 (start20 j) + 3) 1623, .CX 1601 1623, .CX 1602 1623, .CX (e0P20 (start20 j) + 6) (e0P20 (start20 j) + 3)] := rfl
  have hsg8 := run_sign8_20 (e0P20 (start20 j) + 3) (e0P20 (start20 j) + 6) 1601 1602 1623 n4 uBar
    (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega) (by decide) (by decide) (by (try unfold Wire at *); omega)
  rw [← hfix8_eq] at hsg8
  generalize hu8_def : run (GateMirror.forward (fix8P20 (start20 j))) n4 uBar = u8 at hsg8
  have huBar3 : uBar.basis (e0P20 (start20 j) + 3) =
      (uSel.basis (e0P20 (start20 j) + 3) ^^ uSel.basis (e0P20 (start20 j) + 6)) := by
    rw [hBar.frame _ (hBar_out _ (Or.inr (Or.inr (Or.inr (by unfold Wire at *; omega))))),
      hAdj.2.1 _ (hnotYs _ (Or.inr (Or.inr (by unfold Wire at *; omega))))]
    simp [uPre, writeBit]
  have huBar23 : uBar.basis 1623 = false := by
    rw [hBar_keep 1623 (Or.inr (Or.inr (Or.inl (by omega)))), hclr_out _ (fun r _ => by (try unfold Wire at *); omega),
      href_out 1623 (by omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
    exact (keptE 1623 (by omega)).trans c1623
  have hu8_23 : u8.basis 1623 =
      (((uSel.basis (e0P20 (start20 j) + 3) ^^ uSel.basis (e0P20 (start20 j) + 6)) ^^ uSel.basis 1601) ^^ uSel.basis 1602) := by
    have h := hsg8.2.1
    rw [huBar23, huBar3, hBar_keep 1601 (Or.inr (Or.inl (by omega))),
      hBar_keep 1602 (Or.inr (Or.inl (by omega))), Bool.false_xor] at h
    exact h
  have hu8_3 : u8.basis (e0P20 (start20 j) + 3) = uSel.basis (e0P20 (start20 j) + 3) := by
    have h := hsg8.2.2.1
    rw [huBar3, hBar_keep _ (Or.inr (Or.inr (Or.inr (by unfold Wire at *; omega))))] at h
    rw [h]; cases uSel.basis (e0P20 (start20 j) + 3) <;> cases uSel.basis (e0P20 (start20 j) + 6) <;> rfl
  -- Step D: `kept10` + `wordGM 1624 (columnsP20)`
  have hu8_keep (q : Nat) (h23 : q ≠ 1623) (h3 : q ≠ e0P20 (start20 j) + 3) : u8.basis q = uBar.basis q :=
    hsg8.2.2.2 q h23 h3
  have hmp := actualMode20_props (sbP20 (start20 j)) z
  have h1623_val : u8.basis 1623 =
      if Selector20.enabled20 k then (((TrueMiddle20.X j z) / 2 ^ Selector20.key20 k) / 2 % 2 == 1) else false := by
    rw [hu8_23, hu1602]
    by_cases hf : far (sbP20 (start20 j)) 20 z
    · have hen : Selector20.enabled20 k = true := hmp.1.trans (decide_eq_true hf)
      have hkk : Selector20.key20 k = (TrueMiddle20.key j z).val := hmp.2.1 hf
      rw [if_pos hen, hu3, decide_eq_true hf, hu6, if_pos hf, hu1601, htc.2.2.1 hf, hkk]
      exact bit1_eq_xor (TrueMiddle20.d j z)
        (!(decide (2 ^ sbP20 (start20 j) ≤ z.u)) && IntegerHigh.negative (oddBits (letters 20 (TrueMiddle20.r j z))))
        (far_result20 (sbP20 (start20 j)) (wpP20 (start20 j)) z small hf odd room).1
    · have hen : Selector20.enabled20 k = false := hmp.1.trans (decide_eq_false hf)
      have hrt : Selector20.right20 k = false := hmp.2.2.2 hf
      have h1601_0 : uSel.basis 1601 = false := by
        rw [hu1601, sym20, (Selector20.selector20_certs k).2.2.2.1, Selector20.signExpr20, hrt, Bool.false_and,
          if_neg (by decide)]; rfl
      rw [if_neg (by simp [hen]), hu3, decide_eq_false hf, hu6, if_neg hf, h1601_0]; rfl
  have hX_bound : Selector20.enabled20 k = true → TrueMiddle20.X j z / 2 ^ Selector20.key20 k ≤ 2 := by
    intro hen
    have hf : far (sbP20 (start20 j)) 20 z := of_decide_eq_true (hmp.1.symm.trans hen)
    have hkk : Selector20.key20 k = (TrueMiddle20.key j z).val := hmp.2.1 hf
    have hlaw := (far_result20 (sbP20 (start20 j)) (wpP20 (start20 j)) z small hf odd room).1
    rw [hkk]
    change TrueMiddle20.d j z + 1 = (cross17 (TrueMiddle20.d j z)).toNat + 2 * (!TrueMiddle20.neg j z).toNat at hlaw
    change TrueMiddle20.d j z ≤ 2
    cases hc : cross17 (TrueMiddle20.d j z) <;> cases hn : TrueMiddle20.neg j z <;> simp [hc, hn] at hlaw <;> omega
  have hX_dead : Selector20.enabled20 k = true → 10 ≤ Selector20.key20 k →
      (TrueMiddle20.X j z / 2 ^ Selector20.key20 k) / 2 % 2 = 0 := by
    intro hen hk10
    have hf : far (sbP20 (start20 j)) 20 z := of_decide_eq_true (hmp.1.symm.trans hen)
    have h1601_1 : uSel.basis 1601 = true := by
      rw [hu1601, sym20, (Selector20.selector20_certs k).2.2.2.1, (Selector20.deadKept10 k hk10 false).1]; rfl
    have hval := h1623_val
    rw [if_pos hen, hu8_23, hu1602, hu3, decide_eq_true hf, h1601_1] at hval
    have hfalse : (((true ^^ uSel.basis (e0P20 (start20 j) + 6)) ^^ true) ^^ (uSel.basis (e0P20 (start20 j) + 6) && true)) = false := by
      cases uSel.basis (e0P20 (start20 j) + 6) <;> rfl
    rw [hfalse] at hval
    have hne1 : ((TrueMiddle20.X j z / 2 ^ Selector20.key20 k) / 2 % 2) ≠ 1 := by
      intro eq1; rw [eq1] at hval; simp at hval
    omega
  have hu8_tags : ∀ r < 21, u8.basis (tagsP20.getD r 0) = (Selector20.enabled20 k && decide (r = Selector20.key20 k)) := by
    intro r hr
    have tr := tagsP20_getD_range hr
    rw [hu8_keep _ (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega),
      hBar_keep _ (Or.inr (Or.inl (by (try unfold Wire at *); omega))), hclr_out _ (fun x _ => by (try unfold Wire at *); omega),
      href_in _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
    unfold sym20; rw [(Selector20.selector20_certs k).1 ⟨r, hr⟩]; rfl
  have hu8_a : ∀ i < 22, u8.basis (a0P20 (start20 j) - 1 + i) =
      if Selector20.enabled20 k && decide (i = Selector20.key20 k) then false else (TrueMiddle20.X j z).testBit i := by
    intro i hi
    rw [hu8_keep _ (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega),
      hBar_keep _ (Or.inl (by (try unfold Wire at *); omega)), hclr_a i hi]
  let n5 := n4.drop (measurementCount (GateMirror.forward (fix8P20 (start20 j))))
  have hKept := kept10_run j u8 n5 (TrueMiddle20.X j z) k h1623_val (fun r hr => hu8_tags r (by omega)) hu8_a hX_bound hX_dead
  generalize huKept_def : run (GateMirror.forward (keptG (tagsP20.getD · 0) (fun i => a0P20 (start20 j) - 1 + i) 1623 0 10)) n5 u8 = uKept at hKept
  let n6 := n5.drop (measurementCount (GateMirror.forward (keptG (tagsP20.getD · 0) (fun i => a0P20 (start20 j) - 1 + i) 1623 0 10)))
  have hKept_tags : ∀ r ∈ columnsP20 (start20 j), ∀ w ∈ r.hot, uKept.basis w = u8.basis w := by
    intro r hr w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at hi
    dsimp only at hw; split at hw
    · cases hw; have tr := tagsP20_getD_range (k := i) (by omega)
      exact hKept.2.2 _ (fun t _ => by (try unfold Wire at *); omega)
    · cases hw
  have hKept_1624 : uKept.basis 1624 = false := by
    rw [hKept.2.2 1624 (fun t _ => by (try unfold Wire at *); omega), hu8_keep 1624 (by decide) (by (try unfold Wire at *); omega),
      hBar_keep 1624 (Or.inr (Or.inr (Or.inl (by omega)))), hclr_out _ (fun r _ => by (try unfold Wire at *); omega),
      href_out 1624 (by omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
    exact (keptE 1624 (by omega)).trans c1624
  let tKey := if Selector20.enabled20 k then Selector20.key20 k else 22
  have hColsRead : columnsRead (columnsP20 (start20 j)) uKept.basis (TrueMiddle20.X j z) H tKey 0 := by
    intro i hi
    have hi22 : i < 22 := by simpa [columnsP20] using hi
    simp only [columnsP20, List.getElem_map, List.getElem_range, Nat.zero_add]
    constructor
    · rw [hKept.2.1 i hi22]
      cases hen : Selector20.enabled20 k
      · simp only [tKey, hen, Bool.false_eq_true, if_false, Nat.testBit_mod_two_pow, decide_eq_true hi22, Bool.true_and]
      · simp only [tKey, hen, if_true]
    · rw [hKept.2.2 _ (fun r _ => by
        rcases bank20_cases j (i := i) (by omega) with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;>
          (rw [e]; (try unfold Wire at *); omega)),
        hu8_keep _ (by
        rcases bank20_cases j (i := i) (by omega) with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;>
          (rw [e]; (try unfold Wire at *); omega)) (by
        rcases bank20_cases j (i := i) (by omega) with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;>
          (rw [e]; (try unfold Wire at *); omega)),
        hBar_bits i (by omega)]
      by_cases hf : far (sbP20 (start20 j)) 20 z
      · have hen : Selector20.enabled20 k = true := hmp.1.trans (decide_eq_true hf)
        have hkk : Selector20.key20 k = (TrueMiddle20.key j z).val := hmp.2.1 hf
        rw [hslot_key.1 hf]; simp only [tKey, hen, if_true, hkk]
      · rw [hH_exact.2 hf]; simp
  have hWord := HighBankReassemble.reassembleM 1624 (columnsP20 (start20 j)) u8.basis uKept n6
    (TrueMiddle20.X j z) H tKey (cols20_wellPlaced j).1 (cols20_wellPlaced j).2
    hKept_tags hKept_1624 (schedule20_ok j u8.basis k hu8_tags) hColsRead
  have hrel20 : KeptParity20.relation20 (fun q => u8.basis (KeptParity20.port20 (start20 j) q)) := by
    refine KeptParity20.relation20_of_key _ (Selector20.enabled20 k) (Selector20.key20 k) ?_ ?_
    · intro h23
      simp only [KeptParity20.port20] at h23
      have hen : Selector20.enabled20 k = true := by
        by_contra hne; simp [hne] at h1623_val; rw [h1623_val] at h23; cases h23
      refine ⟨hen, ?_⟩
      by_contra hge
      have h0 := hX_dead hen (by omega)
      rw [if_pos hen, h0] at h1623_val; simp [h1623_val] at h23
    · intro i hi; simp only [KeptParity20.port20, hi, ↓reduceIte]; exact hu8_tags i (Nat.lt_trans hi (by decide))
  have huJoin_eq : run (GateMirror.forward (leaveJoinMove20 (start20 j))) n5 u8 =
      run (wordM 1624 (columnsP20 (start20 j))) n6 uKept := by
    have hmc0 : measurementCount (GateMirror.forward (KeptParity20.placed20 (start20 j))) = 0 := rfl
    have hmc1 : measurementCount (GateMirror.forward (keptG (tagsP20.getD · 0) (fun i => a0P20 (start20 j) - 1 + i) 1623 0 10)) = 0 := rfl
    rw [leaveJoinMove20, forward_app, run_append, run_take, forward_wordGM,
      hmc0, List.drop_zero, KeptParity20.placed20_run_eq j u8 _ hrel20, huKept_def]
    simp only [n6, hmc1, List.drop_zero]
  generalize huJoin_def : run (GateMirror.forward (leaveJoinMove20 (start20 j))) n5 u8 = uJoin at huJoin_eq
  rw [← huJoin_eq] at hWord
  have hJoin_out (q : Nat) (hq : ∀ r ∈ columnsP20 (start20 j), q ≠ r.shadow ∧ q ≠ r.tube) :
      uJoin.basis q = u8.basis q := by
    rw [hWord.2.2 q hq]
    apply hKept.2.2 q; intro i hi
    exact (hq _ (List.mem_map.mpr ⟨i + 1, List.mem_range.mpr (by omega), rfl⟩)).1
  have hJoin_live : ∀ i < wpP20 (start20 j) + 20, uJoin.basis (live20 j i) = (TrueMiddle20.F j z).testBit i := by
    intro i hi
    by_cases hf : far (sbP20 (start20 j)) 20 z
    · have hen : Selector20.enabled20 k = true := hmp.1.trans (decide_eq_true hf)
      have hkk : Selector20.key20 k = (TrueMiddle20.key j z).val := hmp.2.1 hf
      have htK : tKey = (TrueMiddle20.key j z).val := by simp only [tKey, hen, if_true, hkk]
      have hlaw := (far_result20 (sbP20 (start20 j)) (wpP20 (start20 j)) z small hf odd room).2
      change TrueMiddle20.F j z = 2 ^ (TrueMiddle20.key j z).val *
        HighBankAdjust.adjusted (high (sbP20 (start20 j)) 20 z) (wpP20 (start20 j))
          (cross17 (TrueMiddle20.d j z)) (TrueMiddle20.neg j z) + TrueMiddle20.X j z % 2 ^ (TrueMiddle20.key j z).val at hlaw
      rw [← hH_exact.1 hf] at hlaw
      by_cases hi22 : i < 22
      · rw [live20_row j ⟨i, hi22⟩, (hWord.2.1 i (by simp [columnsP20]; exact hi22)).1, htK, hlaw]
      · rw [live20, if_neg (by omega), hJoin_out _ (fun r hr => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at ht
          rcases bank20_cases j (i := i) hi with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;>
            exact ⟨by dsimp only; rw [e]; (try unfold Wire at *); omega, fun eq => by have := bank20_inj j hi (by omega) eq; omega⟩),
          hu8_keep _ (by rcases bank20_cases j (i := i) hi with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;> (rw [e]; (try unfold Wire at *); omega))
            (by rcases bank20_cases j (i := i) hi with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;> (rw [e]; (try unfold Wire at *); omega)),
          hBar_bits i hi, hslot_key.1 hf, hlaw]
        have zm := HighBankJoin.merged_bits (TrueMiddle20.X j z) H (TrueMiddle20.key j z).val i
        have hle : (TrueMiddle20.key j z).val ≤ i := by have := (TrueMiddle20.key j z).isLt; omega
        have ha : (TrueMiddle20.X j z % 2 ^ (TrueMiddle20.key j z).val).testBit i = false := by
          simp [zm.1, hle]
        simpa [ha] using zm.2
    · have hen : Selector20.enabled20 k = false := hmp.1.trans (decide_eq_false hf)
      have htK : tKey = 22 := by simp only [tKey, hen, Bool.false_eq_true, if_false]
      have hnear := near_result20 (sbP20 (start20 j)) z hf
      have hXF : TrueMiddle20.X j z = TrueMiddle20.F j z := by
        unfold TrueMiddle20.X TrueMiddle20.F TrueMiddle20.r; rw [hnear.1]
      have hXlt : TrueMiddle20.X j z < 2 ^ 22 := by
        rw [hXF]; exact lt_of_lt_of_le hnear.2 (Nat.pow_le_pow_right (by decide) (by decide))
      by_cases hi22 : i < 22
      · rw [live20_row j ⟨i, hi22⟩, (hWord.2.1 i (by simp [columnsP20]; exact hi22)).1,
          htK, hH_exact.2 hf, Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt hXlt, hXF]
      · rw [live20, if_neg (by omega), hJoin_out _ (fun r hr => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at ht
          rcases bank20_cases j (i := i) hi with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;>
            exact ⟨by dsimp only; rw [e]; (try unfold Wire at *); omega, fun eq => by have := bank20_inj j hi (by omega) eq; omega⟩),
          hu8_keep _ (by rcases bank20_cases j (i := i) hi with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;> (rw [e]; (try unfold Wire at *); omega))
            (by rcases bank20_cases j (i := i) hi with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;> (rw [e]; (try unfold Wire at *); omega)),
          hBar_bits i hi, hH_exact.2 hf, Nat.mul_zero, Nat.zero_testBit,
          Nat.testBit_lt_two_pow (show TrueMiddle20.F j z < 2 ^ i from (hXF ▸ hXlt).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  -- Step E: `fix10P20`
  let n7 := n5.drop (measurementCount (GateMirror.forward (leaveJoinMove20 (start20 j))))
  have hfix10_eq : GateMirror.forward (fix10P20 (start20 j)) =
      [.CX (e0P20 (start20 j) + 3) 1623, .CX (e0P20 (start20 j) + 6) 1623, .CX 1601 1623, .CX 1602 1623] := rfl
  have hsg10 := run_sign10_20 (e0P20 (start20 j) + 3) (e0P20 (start20 j) + 6) 1601 1602 1623 n7 uJoin
    (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega) (by decide) (by decide)
  rw [← hfix10_eq] at hsg10
  generalize hu10_def : run (GateMirror.forward (fix10P20 (start20 j))) n7 uJoin = u10 at hsg10
  have haway_col : ∀ q : Nat, ((1559 ≤ q ∧ q ≤ 1602) ∨ q = 1623 ∨ e0P20 (start20 j) + 3 ≤ q) →
      ∀ r ∈ columnsP20 (start20 j), q ≠ r.shadow ∧ q ≠ r.tube := by
    intro q hq r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at ht
    rcases bank20_cases j (i := t) (by omega) with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;>
      (dsimp only; rw [e]; (try unfold Wire at *); omega)
  have hu10_eq : u10 = ⟨uJoin.phase, writeBit uJoin.basis 1623 false⟩ := by
    apply congrArg₂ State.mk hsg10.1
    funext q
    by_cases eq : q = 1623
    · subst eq
      rw [hsg10.2.1, hJoin_out 1623 (haway_col 1623 (Or.inr (Or.inl rfl))),
        hJoin_out _ (haway_col _ (Or.inr (Or.inr (by unfold Wire at *; omega)))),
        hJoin_out _ (haway_col _ (Or.inr (Or.inr (by unfold Wire at *; omega)))),
        hJoin_out 1601 (haway_col 1601 (Or.inl (by omega))),
        hJoin_out 1602 (haway_col 1602 (Or.inl (by omega))),
        hu8_23, hu8_3, hu8_keep _ (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega),
        hu8_keep 1601 (by decide) (by (try unfold Wire at *); omega), hu8_keep 1602 (by decide) (by (try unfold Wire at *); omega),
        hBar_keep _ (Or.inr (Or.inr (Or.inr (by unfold Wire at *; omega)))), hBar_keep 1601 (Or.inr (Or.inl (by omega))),
        hBar_keep 1602 (Or.inr (Or.inl (by omega))), writeBit, Function.update_self]
      cases uSel.basis (e0P20 (start20 j) + 3) <;> cases uSel.basis (e0P20 (start20 j) + 6) <;>
        cases uSel.basis 1601 <;> cases uSel.basis 1602 <;> rfl
    · rw [hsg10.2.2 q eq]; simp [writeBit, eq]
  -- Step F+G+H: Retire `leaveFix11_20 ++ leaveFix12_20 ++ lowSign20`
  let n8 := n7.drop (measurementCount (GateMirror.forward (fix10P20 (start20 j))))
  have hsel_u10 : ∀ w : Nat, (1559 ≤ w ∧ w ≤ 1602) ∨ w = e0P20 (start20 j) + 6 ∨ w = e0P20 (start20 j) + 7 →
      u10.basis w = uSel.basis w := fun w hw => by
    rw [hu10_eq]; simp only [writeBit, Function.update_of_ne (show (w : Wire) ≠ 1623 by (try unfold Wire at *); omega)]
    rw [hJoin_out w (haway_col w (by (try unfold Wire at *); omega)),
      hu8_keep w (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega),
      hBar_keep w (by (try unfold Wire at *); omega)]
  have hhist_u10 : ∀ i < 20, u10.basis (start20 j + 16 + i) = en.basis (start20 j + 16 + i) := by
    intro i hi
    rw [hu10_eq]; simp only [writeBit, Function.update_of_ne (show (start20 j + 16 + i : Wire) ≠ 1623 by (try unfold Wire at *); omega)]
    rw [hJoin_out _ (fun r hr => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at ht
      rcases bank20_cases j (i := t) (by omega) with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;>
        (dsimp only; rw [e]; (try unfold Wire at *); omega)),
      hu8_keep _ (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega),
      hBar_keep _ (Or.inl (by (try unfold Wire at *); omega)), hclr_out _ (fun r _ => by (try unfold Wire at *); omega),
      href_out _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
  have h1602_u10 : u10.basis 1602 = (u10.basis (e0P20 (start20 j) + 6) && u10.basis 1601) := by
    rw [hsel_u10 1602 (Or.inl (by omega)), hsel_u10 _ (Or.inr (Or.inl rfl)),
      hsel_u10 1601 (Or.inl (by omega)), hu1602]
  have h59_601_u10 : ∀ q : Wire, 1559 ≤ q → q ≤ 1601 → u10.basis q = sym20 j k en.basis q := by
    intro q h1 h2
    rw [hsel_u10 q (Or.inl ⟨h1, by unfold Wire at *; omega⟩), hclr_out _ (fun r _ => by (try unfold Wire at *); omega),
      href_in _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
  have hswaps_u10 : right20 k = true → ∀ i < 20, i ≤ key20 k → u10.basis (swaps20 j i) = decide (i = key20 k) := by
    intro hr i hi hle
    have sw := swaps20_bounds j ⟨i, hi⟩
    rw [hu10_eq]; simp only [writeBit, Function.update_of_ne (show swaps20 j i ≠ 1623 by dsimp only at sw; (try unfold Wire at *); omega)]
    rw [hJoin_out _ (fun r hr' => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr'; rw [List.mem_range] at ht
      rcases bank20_cases j (i := t) (by omega) with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;>
        (dsimp only; rw [e]; dsimp only at sw; (try unfold Wire at *); omega)),
      hu8_keep _ (by dsimp only at sw; (try unfold Wire at *); omega) (by dsimp only at sw; (try unfold Wire at *); omega),
      hBar.frame _ (fun t ht e => by
        rcases bank20_cases j (i := t) (by omega) with ⟨_, ea⟩ | ⟨_, _, ea, _, _⟩ | ⟨_, ea, _, _⟩ <;>
          (rw [ea] at e; dsimp only at sw; (try unfold Wire at *); omega)),
      hAdj_frame _ (fun hm => by
        obtain ⟨t, ht, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at ht
        rcases bank20_cases j (i := t) (by omega) with ⟨_, ea⟩ | ⟨_, _, ea, _, _⟩ | ⟨_, ea, _, _⟩ <;>
          (rw [ea] at e; dsimp only at sw; (try unfold Wire at *); omega)) (by dsimp only at sw; (try unfold Wire at *); omega),
      hclr_out _ (fun r _ => by dsimp only at sw; (try unfold Wire at *); omega),
      href_out _ (by dsimp only at sw; unfold Wire at *; omega) (by dsimp only at sw; unfold Wire at *; omega)
        (by dsimp only at sw; unfold Wire at *; omega)]
    exact eventsE hr i hi hle
  have h3_u10 : u10.basis (e0P20 (start20 j) + 3) = en.basis (e0P20 (start20 j) + 3) := by
    rw [hu10_eq]; simp only [writeBit, Function.update_of_ne (show (e0P20 (start20 j) + 3 : Wire) ≠ 1623 by (try unfold Wire at *); omega)]
    rw [hJoin_out _ (haway_col _ (Or.inr (Or.inr (by unfold Wire at *; omega)))), hu8_3,
      hclr_out _ (fun r _ => by (try unfold Wire at *); omega),
      href_out _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
  have h4_u10 : u10.basis (e0P20 (start20 j) + 4) = en.basis (e0P20 (start20 j) + 4) := by
    rw [hu10_eq]; simp only [writeBit, Function.update_of_ne (show (e0P20 (start20 j) + 4 : Wire) ≠ 1623 by (try unfold Wire at *); omega)]
    rw [hJoin_out _ (haway_col _ (Or.inr (Or.inr (by unfold Wire at *; omega)))),
      hu8_keep _ (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega),
      hBar_keep _ (Or.inr (Or.inr (Or.inr (by unfold Wire at *; omega)))),
      hclr_out _ (fun r _ => by (try unfold Wire at *); omega),
      href_out _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
  have huFin_eq :=
    core20_retire_result j z k en u10 n8 modeE hhist_u10 h1602_u10 h59_601_u10 hswaps_u10 h3_u10 h4_u10
  generalize huFin_def : run (GateMirror.forward (leaveFix11_20 (start20 j) ++ leaveFix12_20 (start20 j) ++ lowSign20 (start20 j))) n8 u10 = uFin at huFin_eq
  let g3v : Bool := u8.basis (b0P20 (start20 j) - 1) ^^ (u8.basis (tagsP20.getD 0 0) &&
    (u8.basis (bankW20 (start20 j) 0) ^^ u8.basis (e0P20 (start20 j) + 6)))
  have hcore_eq : run (core20Prog j) m s = ⟨uFin.phase, writeBit uFin.basis (b0P20 (start20 j) - 1) g3v⟩ := by
    have hsplit : core20Prog j =
        GateMirror.forward (entryLeave20 (start20 j)) ++
        (GateMirror.forward (selPrefix20 (start20 j)) ++
        (GateMirror.forward (leaveAdjust20 (start20 j)) ++
        (barrel20 (start20 j) false ++
        (GateMirror.forward (fix8P20 (start20 j)) ++
        (GateMirror.forward (glueG3_20 (start20 j)) ++
        (GateMirror.forward (leaveJoinMove20 (start20 j)) ++
        (GateMirror.forward (fix10P20 (start20 j)) ++
        GateMirror.forward (leaveFix11_20 (start20 j) ++ leaveFix12_20 (start20 j) ++ lowSign20 (start20 j))))))))) := by
      simp only [core20Prog, work20Prog, forward_app, List.append_assoc]
    rw [hsplit]
    simp only [run_append, run_take, hen]
    rw [g3_mc20, List.drop_zero]
    change run _ n8 (run _ n7 (run _ n5 (run (GateMirror.forward (glueG3_20 (start20 j))) n5
      (run _ n4 (run _ n3 (run _ n2 (run _ n1 en))))))) = _
    have g3n := g3_ne20 j
    rw [huSel_def, huAdj_def, huBar_def, hu8_def, g3_forward20,
      LeaveJ7.run_g3 _ _ _ _ g3n.1 g3n.2.1 g3n.2.2.1 g3n.2.2.2.1 g3n.2.2.2.2,
      run_writeBit_off20 _ _ (g3_off_join j), huJoin_def, run_writeBit_off20 _ _ (g3_off_fix10 j), hu10_def,
      run_writeBit_off20 _ _ (g3_off_rest j), huFin_def]
  have hph_fin : uFin.phase = s.phase := by
    rw [huFin_eq, show u10.phase = uJoin.phase by rw [hu10_eq],
      hWord.1, hKept.1, hsg8.1, hBar.phase, hAdj.1, uSel_phase]
  have hout_frame : ∀ q : Nat, ¬ (1559 ≤ q ∧ q ≤ 1602) → q ≠ e0P20 (start20 j) + 6 → q ≠ e0P20 (start20 j) + 7 →
      HighBankBarrel.outside (bankW20 (start20 j)) (wpP20 (start20 j) + 20) q →
      (∀ r ∈ columnsP20 (start20 j), q ≠ r.shadow ∧ q ≠ r.tube) →
      uFin.basis q = en.basis q := by
    intro q hq h6 h7 hbank hcol
    rw [huFin_eq]; simp only [cleared20, if_neg hq]
    by_cases h23 : q = 1623
    · subst h23; rw [hu10_eq]; simp only [writeBit, Function.update_self]
      exact ((keptE 1623 (by omega)).trans c1623).symm
    · rw [hu10_eq]; simp only [writeBit, Function.update_of_ne (show (q : Wire) ≠ 1623 from h23)]
      rw [hJoin_out q hcol]
      by_cases h3 : q = e0P20 (start20 j) + 3
      · subst h3; rw [hu8_3, hclr_out _ (fun r _ => by (try unfold Wire at *); omega),
          href_out _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
      · rw [hu8_keep q h23 h3,
          hBar.frame q (fun i hi e => hbank i (by omega) e),
          hAdj_frame q (fun hm => by
            obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
            exact hbank i (by omega) e.symm) h3,
          hclr_out q (fun i hi => (hcol _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)).1),
          href_out q hq h6 h7]
  have hbank_out_easy : ∀ q : Nat, ((1556 ≤ q ∧ q ≤ 1558) ∨ q = e0P20 (start20 j) + 5 ∨
      (b0P20 (start20 j) - 1 ≤ q ∧ q ≤ b0P20 (start20 j) + 21) ∨
      (e0P20 (start20 j) + 3 ≤ q ∧ q ≤ e0P20 (start20 j) + 7)) →
      HighBankBarrel.outside (bankW20 (start20 j)) (wpP20 (start20 j) + 20) q ∧
      (∀ r ∈ columnsP20 (start20 j), q ≠ r.shadow ∧ q ≠ r.tube) := by
    intro q hq
    refine ⟨fun i hi e => ?_, fun r hr => ?_⟩
    · rcases bank20_cases j (i := i) hi with ⟨_, ea⟩ | ⟨_, _, ea, _, _⟩ | ⟨_, ea, _, _⟩ <;>
        (rw [ea] at e; (try unfold Wire at *); omega)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at ht
      rcases bank20_cases j (i := t) (by omega) with ⟨_, ea⟩ | ⟨_, _, ea, _, _⟩ | ⟨_, ea, _, _⟩ <;>
        (dsimp only; rw [ea]; (try unfold Wire at *); omega)
  have hlive_old : ∀ i < wpP20 (start20 j) + 20, uFin.basis (live20 j i) = (TrueMiddle20.F j z).testBit i := by
    intro i hi
    have hlive_ne : ¬ (1559 ≤ (live20 j i : Nat) ∧ (live20 j i : Nat) ≤ 1602) ∧ (live20 j i : Wire) ≠ 1623 := by
      unfold live20; split
      · (try unfold Wire at *); omega
      · rcases bank20_cases j (i := i) hi with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;>
          (rw [e]; (try unfold Wire at *); omega)
    rw [huFin_eq]; simp only [cleared20, if_neg hlive_ne.1, hu10_eq, writeBit, Function.update_of_ne hlive_ne.2]
    exact hJoin_live i hi
  dsimp only
  suffices old :
    uFin.phase = s.phase ∧
    (∀ i < wpP20 (start20 j) + 20, uFin.basis (live20 j i) = (TrueMiddle20.F j z).testBit i) ∧
    (∀ i : Fin 22, uFin.basis (columnsP20 (start20 j))[i.val].free = false) ∧
    (∀ q, 1559 ≤ q → q ≤ 1602 → uFin.basis q = false) ∧
    uFin.basis (e0P20 (start20 j) + 3) = decide (far (sbP20 (start20 j)) 20 z) ∧
    uFin.basis (e0P20 (start20 j) + 4) =
      (decide (far (sbP20 (start20 j)) 20 z) && decide (2 ^ sbP20 (start20 j) ≤ z.u)) ∧
    uFin.basis (e0P20 (start20 j) + 5) = en.basis (e0P20 (start20 j) + 5) ∧
    uFin.basis (e0P20 (start20 j) + 6) = (decide (far (sbP20 (start20 j)) 20 z) && HighBankSum.crossBit (TrueMiddle20.d j z)) ∧
    uFin.basis (e0P20 (start20 j) + 7) = Selector20.nearby20 k ∧
    uFin.basis 1556 = en.basis 1556 ∧ uFin.basis 1557 = en.basis 1557 ∧ uFin.basis 1558 = en.basis 1558 ∧
    uFin.basis (a0P20 (start20 j) - 1) = (TrueMiddle20.F j z).testBit 0 ∧
    uFin.basis (b0P20 (start20 j) - 1) = en.basis (b0P20 (start20 j) - 1) ∧
    regValue (fullM20 j) uFin.basis = 0 ∧
    (∀ q, ¬ (1559 ≤ q ∧ q ≤ 1602) → q ≠ e0P20 (start20 j) + 6 → q ≠ e0P20 (start20 j) + 7 →
      HighBankBarrel.outside (bankW20 (start20 j)) (wpP20 (start20 j) + 20) q →
      (∀ r ∈ columnsP20 (start20 j), q ≠ r.shadow ∧ q ≠ r.tube) →
      uFin.basis q = en.basis q) by
    rw [hcore_eq]
    obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16⟩ := old
    have wne : ∀ q : Nat, q ≠ b0P20 (start20 j) - 1 →
        writeBit uFin.basis (b0P20 (start20 j) - 1) g3v q = uFin.basis q :=
      fun q hq => by simp only [writeBit, Function.update_of_ne hq]
    refine ⟨o1, fun i hi => (wne _ (live20_ne_b0 j i hi)).trans (o2 i hi),
      fun i => (wne _ (free20_ne_b0 j i)).trans (o3 i),
      fun q h1 h2 => (wne _ (by unfold Wire at *; omega)).trans (o4 q h1 h2),
      (wne _ (by unfold Wire at *; omega)).trans o5, (wne _ (by unfold Wire at *; omega)).trans o6,
      (wne _ (by unfold Wire at *; omega)).trans o7, (wne _ (by unfold Wire at *; omega)).trans o8,
      (wne _ (by unfold Wire at *; omega)).trans o9, (wne _ (by unfold Wire at *; omega)).trans o10,
      (wne _ (by unfold Wire at *; omega)).trans o11, (wne _ (by unfold Wire at *; omega)).trans o12,
      (wne _ (by unfold Wire at *; omega)).trans o13, ?_,
      ((regValue_eq_iff _ _ _).mpr (fun q hq => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
        exact wne _ (by unfold Wire at *; omega))).trans o15,
      fun q h1 h6 h7 hb hc ht => (wne q ht).trans (o16 q h1 h6 h7 hb hc)⟩
    show writeBit uFin.basis (b0P20 (start20 j) - 1) g3v (b0P20 (start20 j) - 1) = _
    simp only [writeBit, Function.update_self]
    have ht8 : u8.basis (b0P20 (start20 j) - 1) = en.basis (b0P20 (start20 j) - 1) := by
      rw [← o14, ← huFin_def, run_preserves_outside _ _ _ _ (g3_off_rest j), ← hu10_def,
        run_preserves_outside _ _ _ _ (g3_off_fix10 j), ← huJoin_def, run_preserves_outside _ _ _ _ (g3_off_join j)]
    have htag : u8.basis (tagsP20.getD 0 0) = (Selector20.enabled20 k && decide (0 = Selector20.key20 k)) :=
      hu8_tags 0 (by omega)
    have hbk : u8.basis (bankW20 (start20 j) 0) = (2 ^ (slot.val - 1) * H).testBit 0 := by
      rw [hu8_keep _ (by
          rcases bank20_cases j (i := 0) (by omega) with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;>
            (rw [e]; (try unfold Wire at *); omega))
        (by
          rcases bank20_cases j (i := 0) (by omega) with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;>
            (rw [e]; (try unfold Wire at *); omega))]
      exact hBar_bits 0 (by omega)
    have he6 : u8.basis (e0P20 (start20 j) + 6) =
        if far (sbP20 (start20 j)) 20 z then !cross17 (TrueMiddle20.d j z) else false := by
      rw [hu8_keep _ (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega),
        hBar_keep _ (Or.inr (Or.inr (Or.inr (by unfold Wire at *; omega)))), hu6]
    show (u8.basis (b0P20 (start20 j) - 1) ^^ (u8.basis (tagsP20.getD 0 0) &&
      (u8.basis (bankW20 (start20 j) 0) ^^ u8.basis (e0P20 (start20 j) + 6)))) = _
    rw [ht8, htag, hbk, he6]
    have hkf : (TrueMiddle20.key j z).val = farKey20 (sbP20 (start20 j)) z := rfl
    by_cases hf : far (sbP20 (start20 j)) 20 z
    · have hen : Selector20.enabled20 k = true := hmp.1.trans (decide_eq_true hf)
      have hkk : Selector20.key20 k = (TrueMiddle20.key j z).val := hmp.2.1 hf
      rw [hen, hkk, hkf, if_pos hf]
      by_cases h0 : farKey20 (sbP20 (start20 j)) z = 0
      · have hs1 : slot.val - 1 = 0 := by rw [hslot_key.1 hf, hkf, h0]
        rw [hs1, h0, hH_exact.1 hf]
        simp [hf]
      · simp [hf, h0, Ne.symm h0]
    · have hen : Selector20.enabled20 k = false := hmp.1.trans (decide_eq_false hf)
      rw [hen, if_neg hf]
      simp [hf]
  refine ⟨hph_fin, hlive_old, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hout_frame⟩
  · intro i
    have hfree_ne : ¬ (1559 ≤ ((columnsP20 (start20 j))[i.val].free : Nat) ∧
        ((columnsP20 (start20 j))[i.val].free : Nat) ≤ 1602) ∧
        (columnsP20 (start20 j))[i.val].free ≠ 1623 := by
      have hi := i.isLt
      simp only [columnsP20, List.getElem_map, List.getElem_range, Column.free]
      rcases bank20_cases j (i := i.val) (by omega) with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩ <;>
        split <;> (try rw [e]) <;> ((try unfold Wire at *); omega)
    rw [huFin_eq]; simp only [cleared20, if_neg hfree_ne.1, hu10_eq, writeBit, Function.update_of_ne hfree_ne.2]
    exact (hWord.2.1 i.val (by simp [columnsP20])).2
  · intro q h1 h2; rw [huFin_eq]; simp [cleared20, h1, h2]
  · have h := hbank_out_easy (e0P20 (start20 j) + 3) (Or.inr (Or.inr (Or.inr (by unfold Wire at *; omega))))
    exact (hout_frame _ (by unfold Wire at *; omega) (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega) h.1 h.2).trans
      ((keptE _ (by unfold Wire at *; omega)).trans farBit)
  · have h := hbank_out_easy (e0P20 (start20 j) + 4) (Or.inr (Or.inr (Or.inr (by unfold Wire at *; omega))))
    exact (hout_frame _ (by unfold Wire at *; omega) (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega) h.1 h.2).trans
      ((keptE _ (by unfold Wire at *; omega)).trans sideBit)
  · have h := hbank_out_easy (e0P20 (start20 j) + 5) (Or.inr (Or.inr (Or.inr (by unfold Wire at *; omega))))
    exact hout_frame _ (by unfold Wire at *; omega) (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega) h.1 h.2
  · rw [huFin_eq]; simp only [cleared20, if_neg (show ¬(1559 ≤ e0P20 (start20 j) + 6 ∧ e0P20 (start20 j) + 6 ≤ 1602) by unfold Wire at *; omega)]
    rw [hu10_eq]; simp only [writeBit, Function.update_of_ne (show (e0P20 (start20 j) + 6 : Wire) ≠ 1623 by (try unfold Wire at *); omega)]
    rw [hJoin_out _ (haway_col _ (Or.inr (Or.inr (by unfold Wire at *; omega)))),
      hu8_keep _ (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega),
      hBar_keep _ (Or.inr (Or.inr (Or.inr (by unfold Wire at *; omega)))), hu6]
    by_cases hf : far (sbP20 (start20 j)) 20 z <;> simp [hf, HighBankSum.crossBit]
  · rw [huFin_eq]; simp only [cleared20, if_neg (show ¬(1559 ≤ e0P20 (start20 j) + 7 ∧ e0P20 (start20 j) + 7 ≤ 1602) by unfold Wire at *; omega)]
    rw [hu10_eq]; simp only [writeBit, Function.update_of_ne (show (e0P20 (start20 j) + 7 : Wire) ≠ 1623 by (try unfold Wire at *); omega)]
    rw [hJoin_out _ (haway_col _ (Or.inr (Or.inr (by unfold Wire at *; omega)))),
      hu8_keep _ (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega),
      hBar_keep _ (Or.inr (Or.inr (Or.inr (by unfold Wire at *; omega)))),
      hclr_out _ (fun r _ => by (try unfold Wire at *); omega), href_7_sym]
    exact htc.2.2.2
  · have h := hbank_out_easy 1556 (Or.inl (by omega))
    exact hout_frame 1556 (by omega) (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega) h.1 h.2
  · have h := hbank_out_easy 1557 (Or.inl (by omega))
    exact hout_frame 1557 (by omega) (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega) h.1 h.2
  · have h := hbank_out_easy 1558 (Or.inl (by omega))
    exact hout_frame 1558 (by omega) (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega) h.1 h.2
  · have hl : live20 j 0 = a0P20 (start20 j) - 1 := by
      unfold live20; rw [if_pos (by omega)]; rfl
    rw [← hl]; exact hlive_old 0 (by omega)
  · have h := hbank_out_easy (b0P20 (start20 j) - 1) (Or.inr (Or.inr (Or.inl (by unfold Wire at *; omega))))
    exact hout_frame _ (by unfold Wire at *; omega) (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega) h.1 h.2
  · rw [← front.2.1, regValue_eq_iff]; intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    have h := hbank_out_easy (b0P20 (start20 j) + i) (Or.inr (Or.inr (Or.inl (by unfold Wire at *; omega))))
    exact hout_frame _ (by unfold Wire at *; omega) (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega) h.1 h.2

end ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
end

section

/-!
# 20-Tick Shadow Leave Semantics, Part B1 (Store, Close, Relocation & Whole Leave)

Forward semantics of the tail of `leaveP20 j` (from `core20Prog j` through `leaveClose20`) across
all 9 twenty-tick blocks (`j : Fin 10`, `s = 165, 185, ..., 325`):
- Companion magnitude restore (`smallA20`, `smallM20`, `smallC20`) + mask release (`1557`, `1558`),
- Mapped next-block far/side flag store (`leaveStoreMapped20`, handling both `j < 8` into 20-tick
  blocks and `j = 8` into 15-tick block `s = 345`),
- History restore & low rail store (`leaveLowClose20`),
- 10-prefix-swap side-flag clear & relocation (`leaveClose20`),
- Master forward theorem `whole20_result` and frame preservation `leave20_keeps`.
-/

namespace ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.PortalAnd
open ECDSAAdd.Entrant.StairPacket.RailPair
open ECDSAAdd.Entrant.StairPacket.PortalValues
open ECDSAAdd.Entrant.StairPacket.LeaveReadoutFrame
open ECDSAAdd.Entrant.StairPacket.LeaveCompanion
open ECDSAAdd.Entrant.StairPacket.LeaveSelector
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow20.Selector20
open ECDSAAdd.Entrant.HighBankJoin
open ECDSAAdd.Entrant.StairPacket.HighBankReassemble
open SkywalkNat IntegerHigh Shadow HighBankSum

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ### Section 1: Tail Definitions & Structural Decomposition -/

def smallA20 (j : Fin 10) : List Wire :=
  (List.range (lowsP20 (start20 j) - 1)).map (a0P20 (start20 j) + ·)

def smallM20 (j : Fin 10) : List Wire :=
  (List.range (lowsP20 (start20 j) - 1)).map (b0P20 (start20 j) + ·)

def smallC20 (j : Fin 10) : List Wire :=
  (List.range (lowsP20 (start20 j) - 1 - 1)).map (1559 + ·)

def pendingPairs20 (j : Fin 10) : List (Wire × Wire) :=
  let s := start20 j
  let L := lowsP20 s
  let H := liveW20 s - L
  (List.range (H + 1)).map fun k =>
    (if k = 0 then a0P20 s + L - 2 else bankW20 s (L + k - 1), storeWire20 s (k + 1))

def clearFlagPairs20 (j : Fin 10) : List (Wire × Wire) :=
  (List.range (lowsP20 (start20 j))).map fun k => (b0P20 (start20 j) - 1 + k, 1559 + k)

private def shortPairs20 (j : Fin 10) : List (Wire × Wire) :=
  (clearFlagPairs20 j).take (smallM20 j).length

private theorem shortPairs20_eq (j : Fin 10) :
    shortPairs20 j = (List.range (lowsP20 (start20 j)-1)).map
      (fun k => (b0P20 (start20 j)-1+k,1559+k)) := by
  simp only [shortPairs20,clearFlagPairs20,smallM20,List.length_map,List.length_range,
    ← List.map_take,List.take_range,Nat.min_eq_left (Nat.sub_le _ _)]

def low20 (j : Fin 10) : List (Wire × Wire) :=
  (List.range (lowsP20 (start20 j))).map fun i => (a0P20 (start20 j) - 1 + i, b0P20 (start20 j) - 1 + i)

def events20 (j : Fin 10) : List (Wire × Wire) :=
  ([(0, 1556), (1, 1559), (2, 1560), (3, 1561), (4, 1562),
    (5, 1563), (6, 1564), (7, 1565), (8, 1566), (9, 1567)]).map fun p => (swaps20 j p.1, p.2)

def nextLen20 (j : Fin 10) : Nat := if j.val < 9 then 20 else 15

/-- G4 (margin 21): the borrow pair recomputed from the true bits before the companion restore. -/
def borrowG4_20 (j : Fin 10) : Program :=
  [.CX (a0P20 (start20 j) - 1) 1557, .X 1557, .CCX (b0P20 (start20 j) - 1) 1557 1558]

def fullProg20 (j : Fin 10) : Program :=
  core20Prog j ++ (borrowG4_20 j ++ Companion.restore (smallA20 j) (smallM20 j) (smallC20 j) 1556 1558)

def beforeStore20 (j : Fin 10) : Program :=
  fullProg20 j ++ (releaseMaskP20 j ++ GateMirror.forward (leaveStoreMapped20 (start20 j)))

def storeMapped20 (j : Fin 10) : Program :=
  beforeStore20 j ++ GateMirror.forward (leaveLowClose20 (start20 j))

private theorem forward_chainG20 (c seq : Nat → Wire) (out : Wire) : ∀ (i n : Nat),
    GateMirror.forward (chainG c seq [.cx (c (i + n)) out, .x out] i n) =
      PortalAnd.chain true none out (c i) ((List.range n).map fun k => (seq (i + k), c (i + k + 1)))
  | i, 0 => by simp [chainG, PortalAnd.chain, PortalAnd.target, GateMirror.forward, front]
  | i, n + 1 => by
    have ih := forward_chainG20 c seq out (i + 1) n
    rw [show i + 1 + n = i + (n + 1) by omega] at ih
    have el : (List.range (n + 1)).map (fun k => (seq (i + k), c (i + k + 1))) =
        (seq i, c (i + 1)) :: (List.range n).map (fun k => (seq (i + 1 + k), c (i + 1 + k + 1))) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ List.cons rfl (List.map_congr_left fun k _ => ?_)
      show (seq (i + (k + 1)), c (i + (k + 1) + 1)) = (seq (i + 1 + k), c (i + 1 + k + 1))
      rw [show i + (k + 1) = i + 1 + k by omega]
    show GateMirror.forward (.make (c i) (seq i) (c (i + 1)) ::
      (chainG c seq [.cx (c (i + (n + 1))) out, .x out] (i + 1) n ++ [.pop (c i) (seq i) (c (i + 1))])) = _
    rw [show GateMirror.forward (.make (c i) (seq i) (c (i + 1)) :: _) =
      front (.make (c i) (seq i) (c (i + 1))) :: GateMirror.forward _ from rfl,
      forward_app, ih, el]
    rfl

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20.forward_eventsG20
private theorem forward_swapsG20 : ∀ ps : List (Wire × Wire),
    GateMirror.forward (swapsG ps) = LeaveRelocation.program ps
  | [] => rfl
  | (a, b) :: ps => by
    show GateMirror.forward ([.cx a b, .cx b a, .cx a b] ++ swapsG ps) =
      [.CX a b, .CX b a, .CX a b] ++ LeaveRelocation.program ps
    rw [forward_app, forward_swapsG20 ps]; rfl

private theorem storeWire20_zero (s : Nat) : storeWire20 s 0 = 1558 := by
  unfold storeWire20 e0P20; dsimp only
  split_ifs <;> ((try unfold Wire at *); omega)

private theorem pending20_fst (j : Fin 10) :
    (pendingPairs20 j).map Prod.fst =
      (a0P20 (start20 j) + lowsP20 (start20 j) - 2) ::
        (List.range (liveW20 (start20 j) - lowsP20 (start20 j))).map (fun i => bankW20 (start20 j) (lowsP20 (start20 j) + i)) := by
  simp only [pendingPairs20, List.map_map, Function.comp]
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Function.comp, if_pos, Nat.succ_ne_zero, if_false]
  congr 1

private theorem clearFlag20_fst (j : Fin 10) :
    (shortPairs20 j).map Prod.fst = (List.range (lowsP20 (start20 j)-1)).map (b0P20 (start20 j) - 1 + ·) := by
  simp only [shortPairs20_eq, List.map_map]; rfl

theorem lowStore20_parts (j : Fin 10) :
    GateMirror.forward (leaveLowStore20 (start20 j)) =
      GateMirror.forward (lowSign20 (start20 j)) ++
      (borrowG4_20 j ++ (Companion.restore (smallA20 j) (smallM20 j) (smallC20 j) 1556 1558 ++ releaseMaskP20 j)) := by
  have hc : GateMirror.forward ((List.range (lowsP20 (start20 j) - 1)).map
      fun i => Gate.make 1556 (a0P20 (start20 j) + i) (b0P20 (start20 j) + i)) =
      copyRegister (some 1556) (smallA20 j) (smallM20 j) := by
    rw [smallA20, smallM20, LeaveJ7.copy_map]; simp only [GateMirror.forward, List.map_map]; rfl
  simp only [leaveLowStore20, forward_app, forward_addG, LeaveJ7.forward_xsG', hc,
    Companion.restore, HighBankUnit.sub, mappedSub, smallM20, smallC20, List.append_assoc]
  rfl

theorem storeMapped20_parts (j : Fin 10) :
    GateMirror.forward (leaveStoreMapped20 (start20 j)) =
      latch true none 1557 1558 (pendingPairs20 j) ++
        ([.CCX 1556 1557 1558] ++ latch true none 1556 1558 (shortPairs20 j)) := by
  have ch1 : GateMirror.forward (chainG (storeWire20 (start20 j))
      (fun i => if i = 0 then a0P20 (start20 j) + lowsP20 (start20 j) - 2 else bankW20 (start20 j) (lowsP20 (start20 j) + i - 1))
      [.cx (storeWire20 (start20 j) (liveW20 (start20 j) - lowsP20 (start20 j) + 1)) 1557, .x 1557]
      0 (liveW20 (start20 j) - lowsP20 (start20 j) + 1)) =
      PortalAnd.chain true none 1557 1558 (pendingPairs20 j) := by
    have h := forward_chainG20 (storeWire20 (start20 j))
      (fun i => if i = 0 then a0P20 (start20 j) + lowsP20 (start20 j) - 2 else bankW20 (start20 j) (lowsP20 (start20 j) + i - 1))
      1557 0 (liveW20 (start20 j) - lowsP20 (start20 j) + 1)
    simp only [Nat.zero_add, storeWire20_zero] at h
    exact h
  have ch2 : GateMirror.forward (chainG (fun i => (1558 + i : Wire)) (fun i => b0P20 (start20 j) - 1 + i)
      [.cx (1558 + (lowsP20 (start20 j)-1)) 1556, .x 1556] 0 (lowsP20 (start20 j)-1)) =
      PortalAnd.chain true none 1556 1558 (shortPairs20 j) := by
    have h := forward_chainG20 (fun i => (1558 + i : Wire)) (fun i => b0P20 (start20 j) - 1 + i)
      1556 0 (lowsP20 (start20 j)-1)
    simp only [Nat.zero_add] at h
    have e : (List.range (lowsP20 (start20 j)-1)).map (fun k => (b0P20 (start20 j) - 1 + k, (1558 + (k + 1) : Wire))) =
        shortPairs20 j := by
      simp only [shortPairs20_eq]; apply List.map_congr_left; intro k _
      simp only [Prod.mk.injEq, true_and]; unfold Wire; omega
    rw [← e]; exact h
  have fc (g : Gate) (gs : List Gate) : GateMirror.forward (g :: gs) = front g :: GateMirror.forward gs := rfl
  have fn : GateMirror.forward [] = [] := rfl
  simp only [leaveStoreMapped20, forward_app, LeaveJ7.forward_xsG', ch1, ch2, PortalAnd.latch, PortalAnd.digits,
    pending20_fst, clearFlag20_fst, fc, fn, front, GateMirror.erase, notRegister, List.map_cons, List.map_nil,
    List.map_append, List.reverse_cons, List.append_assoc, List.cons_append, List.singleton_append, List.nil_append,
    if_true, ↓reduceIte]

theorem lowClose20_parts (j : Fin 10) :
    GateMirror.forward (leaveLowClose20 (start20 j)) =
      notRegister (history20 j) ++ RailPair.store (start20 j + 35) (e0P20 (start20 j) + 5) (low20 j) [] := by
  have e1 : GateMirror.forward ((List.range (lowsP20 (start20 j))).map
      fun i => Gate.cx (e0P20 (start20 j) + 5) (b0P20 (start20 j) - 1 + i)) =
      signComplement (e0P20 (start20 j) + 5) ((low20 j).map Prod.snd) := by
    simp only [GateMirror.forward, signComplement, low20, List.map_map]; rfl
  have e2 : GateMirror.forward ((List.range (lowsP20 (start20 j))).flatMap
      fun i => cswapG (start20 j + 35) (b0P20 (start20 j) - 1 + i) (a0P20 (start20 j) - 1 + i)) =
      exchange (start20 j + 35) (low20 j) := by
    simp only [GateMirror.forward, exchange, low20, List.map_flatMap, List.flatMap_map]; rfl
  simp only [leaveLowClose20, forward_app, LeaveJ7.forward_xsG', e1, e2, RailPair.store, RailPair.transfer,
    List.flatMap_nil, List.nil_append, List.append_assoc]
  rfl

theorem close20_parts (j : Fin 10) :
    GateMirror.forward (leaveClose20 (start20 j)) =
      GateMirror.forward (closeFlag20 (start20 j)) ++
        LeaveRelocation.program (movesP20 (start20 j)) := by
  unfold leaveClose20
  rw [forward_app, forward_swapsG20]

theorem leaveP20_split (j : Fin 10) :
    leaveP20 j = storeMapped20 j ++ GateMirror.forward (leaveClose20 (start20 j)) := by
  have h1 := lowStore20_parts j
  unfold leaveP20 leaveBefore20 leaveAfter20 storeMapped20 beforeStore20 fullProg20 core20Prog work20Prog
    entryLeave20 selPrefix20
  simp only [forward_app, List.append_assoc]
  rw [h1]
  simp only [List.append_assoc]

/-! ### Section 2: Layout & Geometry Facts -/

private theorem sites_perm20 : ∀ ps : List (Wire × Wire), (PortalAnd.sites ps).Perm (ps.map Prod.fst ++ ps.map Prod.snd)
  | [] => by simp [PortalAnd.sites]
  | p :: ps => by
    have ih := sites_perm20 ps
    change (p.1 :: p.2 :: PortalAnd.sites ps).Perm (p.1 :: (ps.map Prod.fst ++ p.2 :: ps.map Prod.snd))
    exact List.Perm.cons _ ((List.Perm.cons _ ih).trans List.perm_middle.symm)

theorem small20_geometry : ∀ j : Fin 10,
    Companion.Geometry (smallA20 j) (smallM20 j) (smallC20 j) 1556 1558 := by
  intro j; constructor <;> revert j <;> decide +kernel

theorem pending20_layout (j : Fin 10) :
    (1557 :: (1558 : Wire) :: PortalAnd.sites (pendingPairs20 j)).Nodup := by
  have hg := geom20_facts j; dsimp only at hg
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  have hperm : (1557 :: (1558 : Wire) :: PortalAnd.sites (pendingPairs20 j)).Perm
      (1557 :: (1558 : Wire) :: ((pendingPairs20 j).map Prod.fst ++ (pendingPairs20 j).map Prod.snd)) :=
    List.Perm.cons _ (List.Perm.cons _ (sites_perm20 _))
  rw [hperm.nodup_iff]
  have hfst_nd : ((pendingPairs20 j).map Prod.fst).Nodup := by
    rw [pending20_fst, List.nodup_cons]
    refine ⟨?_, List.Nodup.map_on (fun a ha b hb e => ?_) List.nodup_range⟩
    · intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
      rcases bank20_cases j (i := lowsP20 (start20 j) + i) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
        (rw [eb] at e; unfold Wire at *; omega)
    · rw [List.mem_range] at ha hb
      have := bank20_inj j (by omega) (by omega) e; omega
  have hsnd_nd : ((pendingPairs20 j).map Prod.snd).Nodup := by
    simp only [pendingPairs20, List.map_map, Function.comp]
    refine List.Nodup.map_on (fun a ha b hb e => ?_) List.nodup_range
    simp only [Function.comp_apply] at e
    dsimp only [storeWire20] at e
    split_ifs at e <;> ((try unfold Wire at *); omega)
  have hfst_range : ∀ q ∈ (pendingPairs20 j).map Prod.fst,
      (q : Nat) ≤ 1043 ∨ (1603 ≤ (q : Nat) ∧ (q : Nat) ≤ 1622) := by
    intro q hq; rw [pending20_fst, List.mem_cons] at hq
    rcases hq with rfl | hm
    · left; unfold Wire; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
      rcases bank20_cases j (i := lowsP20 (start20 j) + i) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩
      · omega
      · left; unfold Wire at *; omega
      · right; rw [eb]; unfold Wire at *; omega
  have hsnd_range : ∀ q ∈ (pendingPairs20 j).map Prod.snd,
      (1559 ≤ (q : Nat) ∧ (q : Nat) ≤ 1602) ∨ 1623 ≤ (q : Nat) := by
    intro q hq
    simp only [pendingPairs20, List.map_map, Function.comp, List.mem_map, List.mem_range] at hq
    obtain ⟨k, hk, rfl⟩ := hq
    dsimp only [storeWire20]
    split_ifs <;> ((try unfold Wire at *); omega)
  have hdisj : ∀ a ∈ (pendingPairs20 j).map Prod.fst, ∀ b ∈ (pendingPairs20 j).map Prod.snd, a ≠ b := by
    intro a ha b hb eq; subst eq
    rcases hfst_range a ha with x | x <;> rcases hsnd_range a hb with y | y <;> unfold Wire at * <;> omega
  rw [List.nodup_cons, List.nodup_cons]
  refine ⟨?_, ?_, List.nodup_append.mpr ⟨hfst_nd, hsnd_nd, hdisj⟩⟩
  · intro hm; simp only [List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h
    · exact (by decide : (1557 : Wire) ≠ 1558) h
    · rcases hfst_range 1557 h with a | a <;> unfold Wire at * <;> omega
    · rcases hsnd_range 1557 h with a | a <;> unfold Wire at * <;> omega
  · intro hm; simp only [List.mem_append] at hm
    rcases hm with h | h
    · rcases hfst_range 1558 h with a | a <;> unfold Wire at * <;> omega
    · rcases hsnd_range 1558 h with a | a <;> unfold Wire at * <;> omega

theorem clearFlag20_layout : ∀ j : Fin 10,
    (1556 :: (1558 : Wire) :: PortalAnd.sites (clearFlagPairs20 j)).Nodup := by
  decide +kernel

theorem low20_geometry : ∀ j : Fin 10,
    StoreGeometry (start20 j + 35) (e0P20 (start20 j) + 5) (low20 j) [] := by
  intro j; constructor <;> revert j <;> decide +kernel

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20.events20_layout
theorem moves20_diff : ∀ j : Fin 10, ∀ p ∈ movesP20 (start20 j), p.1 ≠ p.2 := by
  decide +kernel

theorem tail20_geom : ∀ j : Fin 10,
    let s := start20 j
    sbP20 s + lowsP20 s = nextSb20 s + nextLen20 j + 2 ∧
    (sbP20 s = nextSb20 s + 10 ∨ sbP20 s = nextSb20 s + 7) ∧
    lowsP20 s + (nextWp20 s - 2) = railP (s + 20) - sbP20 s ∧
    b0P20 s + lowsP20 s - 1 = bTopP (s + 20) + 3 - nextWp20 s ∧
    railP (s + 20) - (sbP20 s + lowsP20 s) = nextWp20 s - 2 ∧
    lowsP20 s + (nextWp20 s - 2) ≤ wpP20 s + 20 ∧
    1640 ≤ nextE0_20 s ∧ nextE0_20 s ≤ 1732 ∧
    nextSb20 s + nextLen20 j + 1 < sbP20 s + lowsP20 s := by
  decide +kernel

private theorem source_append20 (xs ys : List (Wire × Wire)) (q : Wire) :
    LeaveRelocation.source (xs ++ ys) q = LeaveRelocation.source xs (LeaveRelocation.source ys q) :=
  List.foldr_append ..

private theorem reloc20_bank_bounds (j : Fin 10) (k : Nat) (hk : k < nextWp20 (start20 j) - 2) :
    b0P20 (start20 j) + lowsP20 (start20 j) - 1 + k < (bankW20 (start20 j) (lowsP20 (start20 j) + k) : Nat) ∧
    ((bankW20 (start20 j) (lowsP20 (start20 j) + k) : Nat) ≤ 1043 ∨
      (1603 ≤ (bankW20 (start20 j) (lowsP20 (start20 j) + k) : Nat) ∧
       (bankW20 (start20 j) (lowsP20 (start20 j) + k) : Nat) ≤ 1622)) ∧
    bTopP (start20 j + 20) + 3 + k - nextWp20 (start20 j) = b0P20 (start20 j) + lowsP20 (start20 j) - 1 + k := by
  have hg := geom20_facts j; dsimp only at hg
  have tg := tail20_geom j; dsimp only at tg
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  have hbp : bTopP (start20 j) + 1 - wpP20 (start20 j) = b0P20 (start20 j) + 19 := by
    have : ∀ m : Fin 10, bTopP (start20 m) + 1 - wpP20 (start20 m) = b0P20 (start20 m) + 19 := by decide +kernel
    exact this j
  have hsub : bTopP (start20 j + 20) + 3 + k - nextWp20 (start20 j) =
      b0P20 (start20 j) + lowsP20 (start20 j) - 1 + k := by
    have hge : nextWp20 (start20 j) ≤ bTopP (start20 j + 20) + 3 := by
      have : ∀ m : Fin 10, nextWp20 (start20 m) ≤ bTopP (start20 m + 20) + 3 := by decide +kernel
      exact this j
    omega
  rcases bank20_cases j (i := lowsP20 (start20 j) + k) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩
  · omega
  · refine ⟨by rw [eb]; unfold Wire at *; omega, Or.inl (by unfold Wire at *; omega), hsub⟩
  · refine ⟨by rw [eb]; unfold Wire at *; omega, Or.inr ⟨by rw [eb]; unfold Wire at *; omega, by rw [eb]; unfold Wire at *; omega⟩, hsub⟩

private theorem movesP20_away (j : Fin 10) (q : Nat) (hq : q < b0P20 (start20 j) + lowsP20 (start20 j) - 1) :
    ∀ p ∈ movesP20 (start20 j), (q : Wire) ≠ p.1 ∧ (q : Wire) ≠ p.2 := by
  have hg := geom20_facts j; dsimp only at hg
  have tg := tail20_geom j; dsimp only at tg
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  intro p hp
  simp only [movesP20, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨k, hk, rfl⟩ | hfl
  · have hb := reloc20_bank_bounds j k hk
    exact ⟨by dsimp only; unfold Wire at *; omega, by dsimp only; rw [hb.2.2]; unfold Wire at *; omega⟩
  · rcases hfl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only; exact ⟨by omega, by omega⟩)

private theorem reloc20_flagTail_eval (j : Fin 10) :
    let s := start20 j
    let fl := [(1557, nextE0_20 s + 3), (1558, nextE0_20 s + 4),
        (e0P20 s + 5, nextE0_20 s + 5), (e0P20 s + 3, nextE0_20 s + 6),
        (e0P20 s + 7, nextE0_20 s + 7), (e0P20 s + 6, nextE0_20 s + 8)]
    LeaveRelocation.source fl (nextE0_20 s + 3) = 1557 ∧
    LeaveRelocation.source fl (nextE0_20 s + 4) = 1558 ∧
    LeaveRelocation.source fl (nextE0_20 s + 5) = e0P20 s + 5 ∧
    LeaveRelocation.source fl (nextE0_20 s + 6) = e0P20 s + 3 ∧
    LeaveRelocation.source fl (nextE0_20 s + 7) = e0P20 s + 7 ∧
    LeaveRelocation.source fl (nextE0_20 s + 8) = e0P20 s + 6 := by
  revert j; decide +kernel

theorem reloc20_flags (j : Fin 10) :
    let s := start20 j
    LeaveRelocation.source (movesP20 s) (nextE0_20 s + 3) = 1557 ∧
    LeaveRelocation.source (movesP20 s) (nextE0_20 s + 4) = 1558 ∧
    LeaveRelocation.source (movesP20 s) (nextE0_20 s + 5) = e0P20 s + 5 ∧
    LeaveRelocation.source (movesP20 s) (nextE0_20 s + 6) = e0P20 s + 3 ∧
    LeaveRelocation.source (movesP20 s) (nextE0_20 s + 7) = e0P20 s + 7 ∧
    LeaveRelocation.source (movesP20 s) (nextE0_20 s + 8) = e0P20 s + 6 := by
  have hg := geom20_facts j; dsimp only at hg
  have tg := tail20_geom j; dsimp only at tg
  have hbank_out : ∀ q : Nat, (1557 ≤ q ∧ q ≤ 1558) ∨ 1640 ≤ q →
      ∀ p ∈ (List.range (nextWp20 (start20 j) - 2)).map (fun i => (bankW20 (start20 j) (lowsP20 (start20 j) + i),
        bTopP (start20 j + 20) + 3 + i - nextWp20 (start20 j))), (q : Wire) ≠ p.1 ∧ (q : Wire) ≠ p.2 := by
    intro q hq p hp; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range] at hk
    have hb := reloc20_bank_bounds j k hk
    have hbt2 : bTopP (start20 j + 20) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
    exact ⟨by dsimp only; unfold Wire at *; omega, by dsimp only; rw [hb.2.2]; unfold Wire at *; omega⟩
  have hfl := reloc20_flagTail_eval j; dsimp only at hfl
  have htail (q : Wire) : LeaveRelocation.source (movesP20 (start20 j)) q =
      LeaveRelocation.source ((List.range (nextWp20 (start20 j) - 2)).map fun i =>
        (bankW20 (start20 j) (lowsP20 (start20 j) + i), bTopP (start20 j + 20) + 3 + i - nextWp20 (start20 j)))
      (LeaveRelocation.source [(1557, nextE0_20 (start20 j) + 3), (1558, nextE0_20 (start20 j) + 4),
        (e0P20 (start20 j) + 5, nextE0_20 (start20 j) + 5), (e0P20 (start20 j) + 3, nextE0_20 (start20 j) + 6),
        (e0P20 (start20 j) + 7, nextE0_20 (start20 j) + 7), (e0P20 (start20 j) + 6, nextE0_20 (start20 j) + 8)] q) :=
    source_append20 _ _ q
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htail, hfl.1]; exact LeaveRelocation.outside _ 1557 (hbank_out 1557 (Or.inl (by omega)))
  · rw [htail, hfl.2.1]; exact LeaveRelocation.outside _ 1558 (hbank_out 1558 (Or.inl (by omega)))
  · rw [htail, hfl.2.2.1]; exact LeaveRelocation.outside _ (e0P20 (start20 j) + 5) (hbank_out (e0P20 (start20 j) + 5) (Or.inr (by omega)))
  · rw [htail, hfl.2.2.2.1]; exact LeaveRelocation.outside _ (e0P20 (start20 j) + 3) (hbank_out (e0P20 (start20 j) + 3) (Or.inr (by omega)))
  · rw [htail, hfl.2.2.2.2.1]; exact LeaveRelocation.outside _ (e0P20 (start20 j) + 7) (hbank_out (e0P20 (start20 j) + 7) (Or.inr (by omega)))
  · rw [htail, hfl.2.2.2.2.2]; exact LeaveRelocation.outside _ (e0P20 (start20 j) + 6) (hbank_out (e0P20 (start20 j) + 6) (Or.inr (by omega)))

theorem reloc20_upper (j : Fin 10) (i : Fin (nextWp20 (start20 j) - 2)) :
    LeaveRelocation.source (movesP20 (start20 j)) (b0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val) =
      bankW20 (start20 j) (lowsP20 (start20 j) + i.val) ∧
    LeaveRelocation.source (movesP20 (start20 j)) (a0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val) =
      a0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val := by
  have hg := geom20_facts j; dsimp only at hg
  have tg := tail20_geom j; dsimp only at tg
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  have hbi := reloc20_bank_bounds j i.val i.isLt
  constructor
  · let f := fun k => (bankW20 (start20 j) (lowsP20 (start20 j) + k), bTopP (start20 j + 20) + 3 + k - nextWp20 (start20 j))
    have hfl_out : LeaveRelocation.source
        [(1557, nextE0_20 (start20 j) + 3), (1558, nextE0_20 (start20 j) + 4),
         (e0P20 (start20 j) + 5, nextE0_20 (start20 j) + 5), (e0P20 (start20 j) + 3, nextE0_20 (start20 j) + 6),
         (e0P20 (start20 j) + 7, nextE0_20 (start20 j) + 7), (e0P20 (start20 j) + 6, nextE0_20 (start20 j) + 8)]
        (b0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val) = b0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val := by
      apply LeaveRelocation.outside; intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      have hhi : b0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val ≤ 1043 := by
        have := i.isLt; unfold bTopP railP at *; split_ifs at * <;> omega
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by unfold Wire; omega, by unfold Wire; omega⟩
    rw [movesP20, source_append20, hfl_out]
    have hsplit : List.range (nextWp20 (start20 j) - 2) =
        List.range i.val ++ i.val :: List.range' (i.val + 1) (nextWp20 (start20 j) - 2 - (i.val + 1)) := by
      have hi := i.isLt
      rw [List.range_eq_range', List.range_eq_range']
      conv_lhs => rw [show nextWp20 (start20 j) - 2 = i.val + ((nextWp20 (start20 j) - 2 - (i.val + 1)) + 1) by omega]
      rw [← List.range'_append_1, Nat.zero_add]; rfl
    rw [hsplit, List.map_append, List.map_cons, source_append20]
    have hdrop : LeaveRelocation.source
        ((List.range' (i.val + 1) (nextWp20 (start20 j) - 2 - (i.val + 1))).map f)
        (b0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val) = b0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val := by
      apply LeaveRelocation.outside; intro p hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range'_1] at hk
      have hbk := reloc20_bank_bounds j k (by omega)
      exact ⟨by dsimp only [f]; unfold Wire at *; omega, by dsimp only [f]; rw [hbk.2.2]; unfold Wire at *; omega⟩
    change LeaveRelocation.source ((List.range i.val).map f)
      (LeaveRelocation.flip (f i.val).1 (f i.val).2
        (LeaveRelocation.source ((List.range' (i.val + 1) _).map f) (b0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val))) = _
    rw [hdrop]; dsimp only [f, LeaveRelocation.flip]
    rw [hbi.2.2, if_neg (by unfold Wire at *; omega), if_pos rfl]
    apply LeaveRelocation.outside; intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range] at hk
    have hbk := reloc20_bank_bounds j k (by have := i.isLt; omega)
    refine ⟨fun eq => ?_, by dsimp only [f]; rw [hbk.2.2]; unfold Wire at *; omega⟩
    have := bank20_inj j (by have := i.isLt; omega) (by have := i.isLt; omega) eq; omega
  · exact LeaveRelocation.outside _ _ (movesP20_away j _ (by
      have := i.isLt; have : start20 j + sbP20 (start20 j) + 37 + lowsP20 (start20 j) + (nextWp20 (start20 j) - 2) ≤ 787 + sbP20 (start20 j) + lowsP20 (start20 j) := by
        have : ∀ m : Fin 10, nextWp20 (start20 m) ≤ 120 := by decide +kernel
        have := this j; omega
      omega))

theorem reloc20_low_untouched (j : Fin 10) :
    (∀ i : Fin 20, LeaveRelocation.source (movesP20 (start20 j)) (start20 j + 16 + i.val) = start20 j + 16 + i.val) ∧
    (∀ i : Fin (lowsP20 (start20 j)),
      LeaveRelocation.source (movesP20 (start20 j)) (a0P20 (start20 j) - 1 + i.val) = a0P20 (start20 j) - 1 + i.val ∧
      LeaveRelocation.source (movesP20 (start20 j)) (b0P20 (start20 j) - 1 + i.val) = b0P20 (start20 j) - 1 + i.val) := by
  have hg := geom20_facts j; dsimp only at hg
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  refine ⟨fun i => LeaveRelocation.outside _ _ (movesP20_away j _ (by have := i.isLt; omega)),
    fun i => ⟨LeaveRelocation.outside _ _ (movesP20_away j _ (by have := i.isLt; omega)),
              LeaveRelocation.outside _ _ (movesP20_away j _ (by have := i.isLt; omega))⟩⟩

theorem pending20_targets_clean_range : ∀ j : Fin 10,
    (∀ p ∈ pendingPairs20 j, (1559 ≤ (p.2 : Nat) ∧ (p.2 : Nat) ≤ 1602) ∨
      (1623 ≤ (p.2 : Nat) ∧ (p.2 : Nat) < e0P20 (start20 j))) ∧
    (∀ p ∈ clearFlagPairs20 j, 1559 ≤ (p.2 : Nat) ∧ (p.2 : Nat) ≤ 1602) := by
  decide +kernel

/-! ### Section 3: Next-Block Flag Arithmetic & Companion Restore -/

private theorem nextFlag20_orientation (j : Fin 10) (a : SkywalkNat.State) (sign : Nat) (bit : sign ≤ 1)
    (small : Shadow7.SmallIfFar (nextSb20 (start20 j)) (nextLen20 j) a)
    (hfar : far (nextSb20 (start20 j)) (nextLen20 j) a) :
    (2 ^ sbP20 (start20 j) ≤ a.u - sign) ↔ (2 ^ nextSb20 (start20 j) ≤ a.u) := by
  have hsm := small hfar
  have tg := tail20_geom j; dsimp only at tg
  have lower := (Nat.le_div_iff_mul_le (by unfold limb; positivity : 0 < limb (nextSb20 (start20 j)) (nextLen20 j))).mp hfar
  unfold limb at lower
  have hpow : 2 ^ (nextSb20 (start20 j) + nextLen20 j) = 2 ^ nextLen20 j * 2 ^ nextSb20 (start20 j) := by
    rw [Nat.pow_add, Nat.mul_comm]
  rw [hpow] at lower
  have hL : 2 ^ 15 ≤ 2 ^ nextLen20 j := by
    apply Nat.pow_le_pow_right (by decide); unfold nextLen20; split <;> omega
  rcases tg.2.1 with h10 | h7
  · have p1 : 2 ^ sbP20 (start20 j) = 1024 * 2 ^ nextSb20 (start20 j) := by
      rw [h10, Nat.pow_add, Nat.mul_comm]
    rw [p1]
    have hbig : 2 ^ 15 * 2 ^ nextSb20 (start20 j) ≤ 2 ^ nextLen20 j * 2 ^ nextSb20 (start20 j) :=
      Nat.mul_le_mul_right _ hL
    generalize 2 ^ nextLen20 j * 2 ^ nextSb20 (start20 j) = Q at *
    generalize 2 ^ nextSb20 (start20 j) = P at *
    constructor <;> intro h <;> omega
  · have p1 : 2 ^ sbP20 (start20 j) = 128 * 2 ^ nextSb20 (start20 j) := by
      rw [h7, Nat.pow_add, Nat.mul_comm]
    rw [p1]
    have hbig : 2 ^ 15 * 2 ^ nextSb20 (start20 j) ≤ 2 ^ nextLen20 j * 2 ^ nextSb20 (start20 j) :=
      Nat.mul_le_mul_right _ hL
    generalize 2 ^ nextLen20 j * 2 ^ nextSb20 (start20 j) = Q at *
    generalize 2 ^ nextSb20 (start20 j) = P at *
    constructor <;> intro h <;> omega

private theorem nextFlag20_boundNear (j : Fin 10) (a : SkywalkNat.State) (sign : Nat)
    (near : ¬ far (nextSb20 (start20 j)) (nextLen20 j) a) :
    a.u - sign < (2 * 2 ^ sbP20 (start20 j)) * 2 ^ ((smallM20 j).length-1) := by
  have hg := geom20_facts j; dsimp only at hg
  have tg := tail20_geom j; dsimp only at tg
  have lo : (a.u + a.v) / limb (nextSb20 (start20 j)) (nextLen20 j) < 2 := Nat.lt_of_not_ge near
  have lim := (Nat.div_lt_iff_lt_mul (by unfold limb; positivity)).mp lo
  unfold limb at lim
  have hlen : (smallM20 j).length = lowsP20 (start20 j) - 1 := by simp [smallM20]
  have he : 2 * 2 ^ sbP20 (start20 j) * 2 ^ (lowsP20 (start20 j) - 1) =
      2 * (2 * 2 ^ (nextSb20 (start20 j) + nextLen20 j)) := by
    rw [show 2 * 2 ^ sbP20 (start20 j) * 2 ^ (lowsP20 (start20 j) - 1) =
          2 ^ (sbP20 (start20 j) + (lowsP20 (start20 j) - 1) + 1) by rw [Nat.pow_succ, Nat.pow_add]; ring,
        show 2 * (2 * 2 ^ (nextSb20 (start20 j) + nextLen20 j)) = 2 ^ (nextSb20 (start20 j) + nextLen20 j + 2) by
          rw [Nat.pow_succ, Nat.pow_succ]; ring]
    congr 1; omega
  have positive : ∀ k : Fin 10, 1 ≤ (smallM20 k).length := by decide
  apply near_one_bit_less _ (2 ^ (nextSb20 (start20 j) + nextLen20 j)) _ _ (positive j)
  · rw [hlen,he]; omega
  · omega

private theorem clearFlag20_digits (j : Fin 10) :
    PortalAnd.digits 1558 (clearFlagPairs20 j) = 1558 :: (b0P20 (start20 j) - 1) :: smallM20 j := by
  have hg := geom20_facts j; dsimp only at hg
  obtain ⟨L', hL'⟩ : ∃ L', lowsP20 (start20 j) = L' + 1 := ⟨lowsP20 (start20 j) - 1, by omega⟩
  simp only [PortalAnd.digits, clearFlagPairs20, smallM20, List.map_map, Function.comp, hL', Nat.add_sub_cancel]
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Function.comp, Nat.add_zero]
  congr 2
  apply List.map_congr_left; intro i _
  show b0P20 (start20 j) - 1 + (i + 1) = b0P20 (start20 j) + i
  unfold b0P20; omega

private theorem pending20_eval (j : Fin 10) (v : BasisState) (F : Nat) (hF : F < 2 ^ liveW20 (start20 j))
    (hbits : ∀ i < liveW20 (start20 j), v (live20 j i) = F.testBit i)
    (h58 : v 1558 = false) :
    (PortalAnd.digits 1558 (pendingPairs20 j)).any v = decide (1 ≤ F / 2 ^ (lowsP20 (start20 j) - 1)) := by
  have hg := geom20_facts j; dsimp only at hg
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  simp only [PortalAnd.digits, List.any_cons, h58, Bool.false_or]
  have hval := EnterProof.value_of_bits ((pendingPairs20 j).map Prod.fst) v (F / 2 ^ (lowsP20 (start20 j) - 1)) (by
    intro i hi
    have hlen : ((pendingPairs20 j).map Prod.fst).length = liveW20 (start20 j) - lowsP20 (start20 j) + 1 := by
      simp [pendingPairs20]
    rw [hlen] at hi
    have hget : ((pendingPairs20 j).map Prod.fst).getD i 0 = live20 j (lowsP20 (start20 j) - 1 + i) := by
      simp only [pendingPairs20, List.map_map, Function.comp, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hi, Option.map_some, Option.getD_some]
      by_cases iz : i = 0
      · subst iz; simp only [if_true, Nat.add_zero, live20, if_pos (by omega : lowsP20 (start20 j) - 1 < lowsP20 (start20 j))]
        unfold Wire; omega
      · simp only [iz, if_false, live20, if_neg (by omega : ¬ (lowsP20 (start20 j) - 1 + i < lowsP20 (start20 j)))]
        congr 1; omega
    rw [hget, hbits _ (by omega), Nat.testBit_div_two_pow, Nat.add_comm])
  have hlen : ((pendingPairs20 j).map Prod.fst).length = liveW20 (start20 j) - lowsP20 (start20 j) + 1 := by
    simp [pendingPairs20]
  have hlt : F / 2 ^ (lowsP20 (start20 j) - 1) < 2 ^ ((pendingPairs20 j).map Prod.fst).length := by
    rw [hlen]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← Nat.pow_add, show liveW20 (start20 j) - lowsP20 (start20 j) + 1 + (lowsP20 (start20 j) - 1) =
        liveW20 (start20 j) by omega]
    exact hF
  rw [Nat.mod_eq_of_lt hlt] at hval
  rw [LeaveCompanion.any_positive, hval]
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)

private theorem pending20_far (j : Fin 10) (z : SkywalkNat.State) :
    (1 ≤ TrueMiddle20.F j z / 2 ^ (lowsP20 (start20 j) - 1)) ↔
      far (nextSb20 (start20 j)) (nextLen20 j) (step^[20] z) := by
  have hg := geom20_facts j; dsimp only at hg
  have tg := tail20_geom j; dsimp only at tg
  unfold TrueMiddle20.F HighBankSum.total far Shadow.high limb
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have hdiv : (step^[20] z).u + (step^[20] z).v = (step^[20] z).u + (step^[20] z).v := rfl
  have e : 2 ^ (sbP20 (start20 j) + (lowsP20 (start20 j) - 1)) =
      2 * 2 ^ (nextSb20 (start20 j) + nextLen20 j) := by
    rw [show sbP20 (start20 j) + (lowsP20 (start20 j) - 1) = (nextSb20 (start20 j) + nextLen20 j) + 1 by omega,
      Nat.pow_succ, Nat.mul_comm]
  rw [e, Nat.le_div_iff_mul_le (by positivity : 0 < 2 * 2 ^ (nextSb20 (start20 j) + nextLen20 j)),
    Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ (nextSb20 (start20 j) + nextLen20 j))]
  omega

/-! ### Section 4: `beforeStore20` & `storeMapped20` Forward Semantics -/

/-- Margin 21: the mask and its release never target the B row `-1` cell (only the G2 latch flips it, and restores it). -/
private theorem mask_rel_bm1_away : ∀ j : Fin 10,
    (b0P20 (start20 j) - 1 : Wire) ∉ (maskP20 j).map LeaveReadoutFrame.destination ∧
    (b0P20 (start20 j) - 1 : Wire) ∉ (releaseMaskP20 j).map LeaveReadoutFrame.destination := by
  decide +kernel

/-- Margin 21: the entry leaves the scan's bottom magnitude bit (of the reduced walk) in `b0P20 - 1`. -/
theorem entry20_bm1 (j : Fin 10) (s : State) (m : List Bool) (a : SkywalkNat.State) (G sg : Bool)
    (ready : onRails20 j 20 (SkywalkRails.encode G sg a.u a.v) s.basis)
    (fresh : s.basis (e0P20 (start20 j) + 5) = false)
    (scratch : ∀ q ∈ 1556 :: 1557 :: 1558 :: fullC20, s.basis q = false)
    (temp : ∀ p ∈ longPairs20 j, s.basis p.2 = false) :
    (run (GateMirror.forward (entryLeave20 (start20 j))) m s).basis (b0P20 (start20 j) - 1) =
      ((a.u - (PortalValues.negative sg a.u).toNat) / 2 ^ sbP20 (start20 j)).testBit 0 := by
  have hg := geom20_facts j; dsimp only at hg
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have he0 : e0P20 (start20 j) = 1579 + sbP20 (start20 j) := rfl
  have scanActual := inputScan20_result j s m a.u a.v G sg ready fresh
  generalize hu : run (GateMirror.forward (fix0P20 (start20 j) (sbP20 (start20 j)))) m s = u at scanActual
  generalize ht : m.drop (measurementCount (GateMirror.forward (fix0P20 (start20 j) (sbP20 (start20 j))))) = t
  generalize hv : run (GateMirror.forward (leaveFix1_20 (start20 j))) t u = v
  have hist (q : Wire) (hq : q < start20 j + 16 ∨ start20 j + 35 < q) : v.basis q = u.basis q := by
    rw [← hv]; exact preserved _ _ _ _ (flip20_dest j q hq)
  have same (q : Wire) (h1q : q < start20 j + 16 ∨ start20 j + 35 < q) (h2q : q ≠ e0P20 (start20 j) + 5)
      (h3q : q ∉ RailPair.sites (scanPairs20 j)) : v.basis q = s.basis q :=
    (hist _ h1q).trans (scanActual.2.2.2 _ h2q h3q)
  have scanLt : ∀ q ∈ RailPair.sites (scanPairs20 j), (q : Nat) < 1556 := by
    intro q hq
    obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl <;> unfold Wire <;> omega
  have away (q : Nat) (hq : 1556 ≤ q ∧ q ≤ 1602) :
      (q < start20 j + 16 ∨ start20 j + 35 < q) ∧ q ≠ e0P20 (start20 j) + 5 ∧
        q ∉ RailPair.sites (scanPairs20 j) :=
    ⟨Or.inr (by omega), by omega, fun hm => by have hlt := scanLt q hm; unfold Wire at *; omega⟩
  have temps : ∀ p ∈ longPairs20s j, v.basis p.2 = false := by
    intro p h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h; rw [List.mem_range] at hi
    have hr : 1556 ≤ (1557 + i : Nat) ∧ (1557 + i : Nat) ≤ 1602 := by omega
    obtain ⟨a1, a2, a3⟩ := away _ hr
    rw [same _ a1 a2 a3]
    exact temp _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
  have c76 : v.basis 1576 = false := by
    obtain ⟨a1, a2, a3⟩ := away 1576 (by omega)
    rw [same _ a1 a2 a3]
    exact scratch _ (by
      simp only [List.mem_cons, fullC20, List.mem_map, List.mem_range]; right; right; right; exact ⟨17, by omega, rfl⟩)
  have h0 := (scanActual.2.2.1 0 (by decide)).2
  rw [Nat.add_zero] at h0
  have vb0 : v.basis (b0P20 (start20 j) - 1) =
      ((a.u - (PortalValues.negative sg a.u).toNat) / 2 ^ sbP20 (start20 j)).testBit 0 := by
    rw [hist _ (Or.inr (by unfold Wire; omega))]; exact h0
  have hout : run (GateMirror.forward (entryLeave20 (start20 j))) m s =
      run (GateMirror.forward (fix2P20 (start20 j) (sbP20 (start20 j))))
        (t.drop (measurementCount (GateMirror.forward (leaveFix1_20 (start20 j))))) v := by
    show run (GateMirror.forward ((fix0P20 (start20 j) (sbP20 (start20 j)) ++ leaveFix1_20 (start20 j)) ++
      fix2P20 (start20 j) (sbP20 (start20 j)))) m s = _
    rw [forward_app, run_append, run_take, forward_app, run_append, run_take, hu, ht, hv,
      measurementCount_append, ← List.drop_drop, ht]
  have away3 := mask_rel_bm1_away j
  rw [hout, fix2_20_parts j]
  simp only [run_append, run_take]
  rw [preserved _ _ _ _ away3.2, preserved _ _ _ _ (erase21_away j _ (by simp)), preserved _ _ _ _ away3.1,
    latchG2_20_run j v _ temps c76]
  simp only [writeBit, Function.update_of_ne (show (b0P20 (start20 j) - 1 : Wire) ≠ 1556 by unfold Wire; omega)]
  exact vb0

/-- G3 arithmetic (copy of M21Core v4 `g3_math20`): the B row `-1` bit of the reduced walk, corrected by the G3 glue
in the farKey-0 corner, is bit `b` of the TRUE `u - e`. -/
private theorem g3_math20_b1 (b w : Nat) (z : SkywalkNat.State) (sg : Bool) (small : far b 20 z → min z.u z.v < 2 ^ b)
    (hw : 1 ≤ w) (c n : Bool) :
    ((((step^[20] (reduced b 20 z)).u - (PortalValues.negative sg (step^[20] (reduced b 20 z)).u).toNat) / 2 ^ b).testBit 0 ^^
      (decide (far b 20 z ∧ farKey20 b z = 0) &&
        ((HighBankAdjust.adjusted (high b 20 z) w c n).testBit 0 ^^ !c))) =
      (((step^[20] z).u - (PortalValues.negative sg (step^[20] (reduced b 20 z)).u).toNat) / 2 ^ b).testBit 0 := by
  have he : (PortalValues.negative sg (step^[20] (reduced b 20 z)).u).toNat ≤ (step^[20] (reduced b 20 z)).u := by
    by_cases p : 0 < (step^[20] (reduced b 20 z)).u
    · have : (PortalValues.negative sg (step^[20] (reduced b 20 z)).u).toNat ≤ 1 := by
        cases PortalValues.negative sg (step^[20] (reduced b 20 z)).u <;> decide
      omega
    · have n0 : PortalValues.negative sg (step^[20] (reduced b 20 z)).u = false := by
        simp only [PortalValues.negative, decide_eq_false p, Bool.and_false]
      rw [n0]; exact Nat.zero_le _
  have lo22 : ¬(far b 20 z ∧ farKey20 b z = 0) → ∀ f : far b 20 z,
      ((step^[20] z).u - (PortalValues.negative sg (step^[20] (reduced b 20 z)).u).toNat) % 2 ^ (b + 1) =
        ((step^[20] (reduced b 20 z)).u - (PortalValues.negative sg (step^[20] (reduced b 20 z)).u).toNat) % 2 ^ (b + 1) :=
    fun K f => (retainedLow22 b z (small f) sg K).2.2
  generalize (PortalValues.negative sg (step^[20] (reduced b 20 z)).u).toNat = e at he lo22 ⊢
  simp only [Nat.testBit_zero]
  have W0 : 2 ^ w % 2 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
    rw [hk, pow_succ]; omega
  have W2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  have adj : (HighBankAdjust.adjusted (high b 20 z) w c n) % 2 = (high b 20 z + c.toNat) % 2 := by
    unfold HighBankAdjust.adjusted
    have dv : 2 ∣ 2 ^ w := Nat.dvd_of_mod_eq_zero W0
    cases n <;> cases c <;> simp only [Bool.toNat_false, Bool.toNat_true, if_true, if_false, Bool.false_eq_true] <;>
      rw [Nat.mod_mod_of_dvd _ dv] <;> omega
  by_cases K : far b 20 z ∧ farKey20 b z = 0
  · obtain ⟨f, k0⟩ := K
    have bits := (key0Bits20 b z (small f) f k0 e he).1
    have h2 : 2 ≤ high b 20 z := f
    simp only [decide_eq_true (And.intro f k0), Bool.true_and]
    rw [bits, adj]
    generalize ((step^[20] (reduced b 20 z)).u - e) / 2 ^ b = A
    generalize high b 20 z = Q at h2 ⊢
    have e2 : (A + (Q - 1)) % 2 = (A % 2 + Q % 2 + 1) % 2 := by omega
    have e1 : (Q + c.toNat) % 2 = (Q % 2 + c.toNat) % 2 := by omega
    rw [e1, e2]
    have hα : A % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hκ : Q % 2 < 2 := Nat.mod_lt _ (by norm_num)
    generalize A % 2 = α at hα ⊢
    generalize Q % 2 = κ at hκ ⊢
    interval_cases α <;> interval_cases κ <;> cases c <;> decide
  · simp only [decide_eq_false K, Bool.false_and, Bool.xor_false]
    by_cases f : far b 20 z
    · have key2 : ∀ x : Nat, x / 2 ^ b % 2 = x % 2 ^ (b + 1) / 2 ^ b := fun x => by
        rw [pow_succ, Nat.mod_mul_right_div_self]
      rw [key2 ((step^[20] (reduced b 20 z)).u - e), key2 ((step^[20] z).u - e), lo22 K f]
    · have same : reduced b 20 z = z := by unfold reduced; rw [if_neg f]
      rw [same]

attribute [local irreducible] run SkywalkNat.step barrel20 core20Prog fullProg20 beforeStore20 storeMapped20 leaveP20 in
theorem beforeStore20_result (j : Fin 10) (s : State) (m : List Bool) (z : SkywalkNat.State)
    (G sg : Bool) (small : Small20 (sbP20 (start20 j)) z) (odd : z.v % 2 = 1)
    (room : high (sbP20 (start20 j)) 20 z + 1 < 2 ^ wpP20 (start20 j))
    (shortRoom : start20 j < 225 → high (sbP20 (start20 j)) 20 z + 1 < 2 ^ (wpP20 (start20 j) - 1))
    (fit : TrueMiddle20.F j z < 2 ^ liveW20 (start20 j))
    (nextSmall : Shadow7.SmallIfFar (nextSb20 (start20 j)) (nextLen20 j) (step^[20] z))
    (ready : onRails20 j 20 (SkywalkRails.encode G sg
      (step^[20] (TrueMiddle20.r j z)).u (step^[20] (TrueMiddle20.r j z)).v) s.basis)
    (fresh : s.basis (e0P20 (start20 j) + 5) = false)
    (scratch : ∀ q ∈ 1556 :: 1557 :: 1558 :: fullC20, s.basis q = false)
    (temp : ∀ p ∈ longPairs20 j, s.basis p.2 = false)
    (clean : ∀ q ∈ carries20 j, s.basis q = false)
    (cPool : ∀ q : Nat, 1623 ≤ q → q < e0P20 (start20 j) → s.basis q = false)
    (padding : ∀ i, wpP20 (start20 j) ≤ i → i < wpP20 (start20 j) + 20 → s.basis (bankW20 (start20 j) i) = false)
    (bank : regValue (ys20 j) s.basis = if far (sbP20 (start20 j)) 20 z then high (sbP20 (start20 j)) 20 z else 0)
    (zero : ∀ q ∈ watched20 j, s.basis q = false)
    (par : oddRead20 j s.basis = oddBits (letters 20 (TrueMiddle20.r j z)))
    (farBit : s.basis (e0P20 (start20 j) + 3) = decide (far (sbP20 (start20 j)) 20 z))
    (sideBit : s.basis (e0P20 (start20 j) + 4) =
      (decide (far (sbP20 (start20 j)) 20 z) && decide (2 ^ sbP20 (start20 j) ≤ z.u)))
    (events : right20 (actualMode20 (sbP20 (start20 j)) z) = true →
      ∀ i < 20, i ≤ key20 (actualMode20 (sbP20 (start20 j)) z) →
        s.basis (swaps20 j i) = decide (i = key20 (actualMode20 (sbP20 (start20 j)) z)))
    (flag : (s.basis (e0P20 (start20 j) + 4) ^^ (s.basis (e0P20 (start20 j) + 3) &&
      s.basis (OB5.sig (start20 j + 19) (start20 j + 1044)))) =
      decide (far (sbP20 (start20 j)) 20 z ∧ farKey20 (sbP20 (start20 j)) z = 0)) :
    let a := step^[20] z
    let sign := PortalValues.negative sg a.u
    let mag := a.u - sign.toNat
    let nf := decide (far (nextSb20 (start20 j)) (nextLen20 j) a)
    let c := run (core20Prog j) m s
    let f := run (fullProg20 j) m s
    let out := run (beforeStore20 j) m s
    out.phase = s.phase ∧ out.basis 1556 = false ∧ out.basis 1557 = nf ∧
    out.basis 1558 = (nf && decide (2 ^ nextSb20 (start20 j) ≤ a.u)) ∧
    regValue (smallM20 j) out.basis = (mag / 2 ^ (sbP20 (start20 j) + 1)) % 2 ^ (lowsP20 (start20 j) - 1) ∧
    (∀ i < wpP20 (start20 j) + 20, out.basis (live20 j i) = (TrueMiddle20.F j z).testBit i) ∧
    out.basis (e0P20 (start20 j) + 5) = sign ∧
    (∀ q ∈ history20 j, out.basis q = !s.basis q) ∧
    (∀ i : Fin (lowsP20 (start20 j)),
      out.basis (a0P20 (start20 j) - 1 + i.val) = (a.u + a.v).testBit (sbP20 (start20 j) + i.val) ∧
      out.basis (b0P20 (start20 j) - 1 + i.val) = mag.testBit (sbP20 (start20 j) + i.val)) ∧
    (∀ q, q ≠ 1556 → q ≠ 1557 → q ≠ 1558 → out.basis q = f.basis q) ∧
    (∀ q, q ≠ 1557 → q ≠ 1558 → q ∉ smallM20 j → f.basis q = c.basis q) := by
  replace odd : id (z.v % 2 = 1) := odd
  replace room : id (high (sbP20 (start20 j)) 20 z + 1 < 2 ^ wpP20 (start20 j)) := room
  replace fit : id (TrueMiddle20.F j z < 2 ^ liveW20 (start20 j)) := fit
  replace bank : id (regValue (ys20 j) s.basis =
    if far (sbP20 (start20 j)) 20 z then high (sbP20 (start20 j)) 20 z else 0) := bank
  have hg := geom20_facts j; dsimp only at hg
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have he0 : e0P20 (start20 j) = 1579 + sbP20 (start20 j) := rfl
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  have hcrt : ∀ k < 10, s.basis (poolW20 (start20 j) (22 + k)) = false := fun k hk => by
    have hp : poolW20 (start20 j) (22 + k) = 1625 + k := by unfold poolW20; rw [if_pos (by omega)]; unfold Wire; omega
    rw [hp]; exact cPool _ (by omega) (by omega)
  have hc := core20_result j s m z G sg small odd room shortRoom fit ready fresh scratch temp clean
    (cPool 1623 (by decide) (by omega)) (cPool 1624 (by decide) (by omega)) hcrt
    padding bank zero par farBit sideBit events flag
  have hfront := entry20_core j s m z G sg small ready fresh scratch temp
    (far (sbP20 (start20 j)) 20 z ∧ farKey20 (sbP20 (start20 j)) z = 0) (glueBound20 j z sg small) flag
  have hbm1 := entry20_bm1 j s m (step^[20] (reduced (sbP20 (start20 j)) 20 z)) G sg ready fresh scratch temp
  have hpar := entry20_parity j s m
  have htr := truth21_shadow7 (sbP20 (start20 j)) z small.1 sg
  have hg3 := g3_math20_b1 (sbP20 (start20 j)) (wpP20 (start20 j)) z sg small.1 (by omega)
    (cross17 (TrueMiddle20.d j z)) (TrueMiddle20.neg j z)
  have hrest := restored21 (sbP20 (start20 j)) (lowsP20 (start20 j) - 1) z small.2 sg
  dsimp only at hc hfront htr hrest
  replace hc : id _ := hc
  replace hfront : id _ := hfront
  replace hbm1 : id _ := hbm1
  replace hpar : id _ := hpar
  replace htr : id _ := htr
  replace hg3 : id _ := hg3
  replace hrest : id _ := hrest
  let a := step^[20] z
  let sign := PortalValues.negative sg a.u
  let mag := a.u - sign.toNat
  let c := run (core20Prog j) m s
  let m1 := m.drop (measurementCount (core20Prog j))
  -- the core's true bits at the two G4 controls
  have na : (a0P20 (start20 j) - 1 : Wire) ≠ 1557 ∧ (a0P20 (start20 j) - 1 : Wire) ≠ 1558 := by
    constructor <;> (unfold Wire; omega)
  have nb : (b0P20 (start20 j) - 1 : Wire) ≠ 1557 ∧ (b0P20 (start20 j) - 1 : Wire) ≠ 1558 := by
    constructor <;> (unfold Wire; omega)
  have c57 : c.basis 1557 = false := hc.2.2.2.2.2.2.2.2.2.2.1.trans hfront.2.2.2.2.1.1
  have c58 : c.basis 1558 = false := hc.2.2.2.2.2.2.2.2.2.2.2.1.trans hfront.2.2.2.2.1.2
  have cA : c.basis (a0P20 (start20 j) - 1) = ((a.u + a.v) / 2 ^ sbP20 (start20 j)).testBit 0 :=
    hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have cB : c.basis (b0P20 (start20 j) - 1) = (mag / 2 ^ sbP20 (start20 j)).testBit 0 := by
    rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hbm1, hg3, ← htr.1]
  -- G4 borrow from the true bits
  generalize hgdef : run (borrowG4_20 j) (m1.take (measurementCount (borrowG4_20 j))) c = g
  have gph : g.phase = c.phase := by rw [← hgdef]; simp [borrowG4_20, run]
  have gq (q : Wire) (n7 : q ≠ 1557) (n8 : q ≠ 1558) : g.basis q = c.basis q := by
    rw [← hgdef]; simp [borrowG4_20, run, writeBit, Function.update_apply, n7, n8]
  have g57 : g.basis 1557 = !c.basis (a0P20 (start20 j) - 1) := by
    rw [← hgdef]; simp [borrowG4_20, run, writeBit, Function.update_apply, na.1, na.1.symm, c57]
  have g58 : g.basis 1558 = (c.basis (b0P20 (start20 j) - 1) && !c.basis (a0P20 (start20 j) - 1)) := by
    rw [← hgdef]
    simp [borrowG4_20, run, writeBit, Function.update_apply, na.1, na.2, nb.1, nb.2, na.1.symm, na.2.symm,
      nb.1.symm, nb.2.symm, c57, c58]
  have g56 : g.basis 1556 = decide (2 ^ sbP20 (start20 j) ≤ mag) := by
    rw [gq 1556 (by decide) (by decide), hc.2.2.2.2.2.2.2.2.2.1, hfront.2.2.2.1, Bool.decide_or, htr.2.1, ← htr.1]
  have hb58 : (g.basis 1558).toNat = LeaveCompanion.upperBorrow (2 ^ sbP20 (start20 j)) a.u a.v sign.toNat := by
    rw [g58, cB, cA]
    exact LeaveCompanion.borrowBit _ _ _ _ (Nat.two_pow_pos _)
  replace hb58 : id _ := hb58
  -- Companion restore on the small register
  let f := run (fullProg20 j) m s
  have hf_eq : f = run (Companion.restore (smallA20 j) (smallM20 j) (smallC20 j) 1556 1558)
      (m1.drop (measurementCount (borrowG4_20 j))) g := by
    rw [← hgdef]; simp only [f, fullProg20, run_append, run_take, c, m1]
  have hsc : ∀ q ∈ smallC20 j, g.basis q = false := by
    intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rw [gq _ (by unfold Wire; omega) (by unfold Wire; omega)]
    exact hc.2.2.2.1 _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)
  have hsm0 : regValue (smallM20 j) g.basis = 0 := by
    apply (regValue_zero _ _).mpr; intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rw [gq _ (by unfold Wire; omega) (by unfold Wire; omega)]
    exact (regValue_zero _ _).mp hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
  have hcomp := Companion.write (smallA20 j) (smallM20 j) (smallC20 j) 1556 1558
    (small20_geometry j) g (m1.drop (measurementCount (borrowG4_20 j))) hsc hsm0
  rw [← hf_eq] at hcomp
  replace hcomp : id _ := hcomp
  have hsmA : regValue (smallA20 j) g.basis =
      ((a.u + a.v) / 2 ^ (sbP20 (start20 j) + 1)) % 2 ^ (lowsP20 (start20 j) - 1) := by
    have hlen : (smallA20 j).length = lowsP20 (start20 j) - 1 := by simp [smallA20]
    have hv := EnterProof.value_of_bits (smallA20 j) g.basis ((a.u + a.v) / 2 ^ (sbP20 (start20 j) + 1)) (by
      intro i hi
      rw [hlen] at hi
      have hg' : (smallA20 j).getD i 0 = live20 j (i + 1) := by
        simp only [smallA20, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
          Option.map_some, Option.getD_some, live20, if_pos (show i + 1 < lowsP20 (start20 j) by omega)]
        unfold Wire; omega
      have hl := hc.2.1 (i + 1) (by omega)
      have hlv : live20 j (i + 1) ≠ 1557 ∧ live20 j (i + 1) ≠ 1558 := by
        unfold live20; rw [if_pos (by omega)]; constructor <;> (unfold Wire; omega)
      rw [hg', gq _ hlv.1 hlv.2, hl]
      change ((a.u + a.v) / 2 ^ sbP20 (start20 j)).testBit (i + 1) = _
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]; congr 1; omega)
    rw [hv, hlen]
  replace hsmA : id _ := hsmA
  replace hsm0 : id _ := hsm0
  have hsmM_val : regValue (smallM20 j) f.basis = (mag / 2 ^ (sbP20 (start20 j) + 1)) % 2 ^ (lowsP20 (start20 j) - 1) := by
    have hlen : (smallM20 j).length = lowsP20 (start20 j) - 1 := by simp [smallM20]
    rw [hcomp.2.2, hlen, hsmA, hb58]
    simp only [copyValue, g56, decide_eq_true_eq]
    exact hrest
  replace hsmM_val : id _ := hsmM_val
  -- Release mask on f
  have notInSmallM (q : Wire) (hq : q < b0P20 (start20 j) ∨ b0P20 (start20 j) + (lowsP20 (start20 j) - 1) ≤ q) :
      q ∉ smallM20 j := by
    intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi; unfold Wire at *; omega
  have ndM : [a0P20 (start20 j) - 1, b0P20 (start20 j) - 1, (1557 : Wire), 1558].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
      not_or, not_false_eq_true]; unfold Wire; omega
  have fq (q : Wire) (n7 : q ≠ 1557) (n8 : q ≠ 1558) (nm : q ∉ smallM20 j) : f.basis q = c.basis q :=
    (hcomp.2.1 q nm).trans (gq q n7 n8)
  have fA : f.basis (a0P20 (start20 j) - 1) = c.basis (a0P20 (start20 j) - 1) :=
    fq _ na.1 na.2 (notInSmallM _ (by unfold Wire; omega))
  have fB : f.basis (b0P20 (start20 j) - 1) = c.basis (b0P20 (start20 j) - 1) :=
    fq _ nb.1 nb.2 (notInSmallM _ (by unfold Wire; omega))
  let u : State := ⟨f.phase, writeBit (writeBit f.basis 1557 false) 1558 false⟩
  have hu_run (mm : List Bool) : run (releaseMaskP20 j) mm f = u := by
    have f57 : f.basis 1557 = !f.basis (a0P20 (start20 j) - 1) := by
      rw [hcomp.2.1 1557 (notInSmallM _ (by unfold Wire; omega)), g57, fA]
    have f58 : f.basis 1558 = (f.basis (b0P20 (start20 j) - 1) && f.basis 1557) := by
      rw [f57, hcomp.2.1 1558 (notInSmallM _ (by unfold Wire; omega)), g58, fA, fB]
    exact LeaveCompanion.mask_close (a0P20 (start20 j) - 1) (b0P20 (start20 j) - 1) 1557 1558 f mm ndM f57 f58
  have hu_keep (q : Wire) (h7 : q ≠ 1557) (h8 : q ≠ 1558) : u.basis q = f.basis q := by
    simp only [u, writeBit, Function.update_of_ne h8, Function.update_of_ne h7]
  -- Execute leaveStoreMapped20 on u
  let nf := decide (far (nextSb20 (start20 j)) (nextLen20 j) a)
  let nside := nf && decide (2 ^ nextSb20 (start20 j) ≤ a.u)
  have h1556_u : u.basis 1556 = decide (2 ^ sbP20 (start20 j) ≤ mag) := by
    rw [hu_keep 1556 (by decide) (by decide), hcomp.2.1 1556 (notInSmallM _ (by unfold Wire; omega)), g56]
  have hlive_away : ∀ i < wpP20 (start20 j) + 20, live20 j i ∉ smallM20 j ∧ live20 j i ≠ 1557 ∧ live20 j i ≠ 1558 := by
    intro i hi
    unfold live20; split
    · exact ⟨notInSmallM _ (by unfold Wire; omega), by unfold Wire; omega, by unfold Wire; omega⟩
    · rcases bank20_cases j hi with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
        (rw [eb]; exact ⟨notInSmallM _ (by unfold Wire at *; omega), by unfold Wire at *; omega, by unfold Wire at *; omega⟩)
  have hlive_u : ∀ i < wpP20 (start20 j) + 20, u.basis (live20 j i) = (TrueMiddle20.F j z).testBit i := fun i hi => by
    have ha := hlive_away i hi
    rw [hu_keep _ ha.2.1 ha.2.2, fq _ ha.2.1 ha.2.2 ha.1]; exact hc.2.1 i hi
  have hclean_pend : ∀ p ∈ pendingPairs20 j, u.basis p.2 = false := by
    intro p hp
    have hr := (pending20_targets_clean_range j).1 p hp
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hu_keep _ (by unfold Wire at *; omega) (by unfold Wire at *; omega),
        fq _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (notInSmallM _ (by unfold Wire at *; omega))]
      exact hc.2.2.2.1 p.2 h1 h2
    · rw [hu_keep _ (by unfold Wire at *; omega) (by unfold Wire at *; omega),
        fq _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (notInSmallM _ (by unfold Wire at *; omega))]
      have hout : HighBankBarrel.outside (bankW20 (start20 j)) (wpP20 (start20 j) + 20) p.2 ∧
          (∀ r ∈ columnsP20 (start20 j), p.2 ≠ r.shadow ∧ p.2 ≠ r.tube) := by
        refine ⟨fun i hi e => ?_, fun r hr => ?_⟩
        · rcases bank20_cases j hi with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
            (rw [eb] at e; unfold Wire at *; omega)
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at ht
          rcases bank20_cases j (i := t) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
            (dsimp only; rw [eb]; unfold Wire at *; omega)
      rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p.2 (by unfold Wire at *; omega) (by unfold Wire at *; omega)
        (by unfold Wire at *; omega) hout.1 hout.2 (by unfold Wire at *; omega)]
      exact (entry20_keep j p.2 (by unfold Wire at *; omega) s m).trans (cPool p.2 h1 h2)
  have hclean_clr : ∀ p ∈ clearFlagPairs20 j, u.basis p.2 = false := by
    intro p hp
    have hr := (pending20_targets_clean_range j).2 p hp
    rw [hu_keep _ (by unfold Wire at *; omega) (by unfold Wire at *; omega),
      fq _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (notInSmallM _ (by unfold Wire at *; omega))]
    exact hc.2.2.2.1 p.2 hr.1 hr.2
  have hst1 (mm : List Bool) : run (latch true none 1557 1558 (pendingPairs20 j)) mm u =
      ⟨u.phase, writeBit u.basis 1557 nf⟩ := by
    have hr := run_latch true none 1557 1558 (pendingPairs20 j) (pending20_layout j) (by simp) u mm hclean_pend
    simp only [active, Option.elim_none, Bool.true_and] at hr
    have hu57 : u.basis 1557 = false := by simp only [u, writeBit, Function.update_of_ne (by decide : (1557 : Wire) ≠ 1558), Function.update_self]
    have hu58 : u.basis 1558 = false := by simp only [u, writeBit, Function.update_self]
    rw [hr, hu57, Bool.false_xor,
      pending20_eval j u.basis (TrueMiddle20.F j z) fit (fun i hi => hlive_u i (by omega)) hu58]
    congr 2; exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, nf]; exact pending20_far j z)
  let b1 := writeBit u.basis 1557 nf
  let b2 := writeBit b1 1558 nside
  have hside : (u.basis 1556 && nf) = nside := by
    by_cases hf' : far (nextSb20 (start20 j)) (nextLen20 j) a
    · simp only [nf, nside, hf', decide_true, Bool.and_true, Bool.true_and, h1556_u]
      have hse : sign.toNat ≤ 1 := by cases sign <;> decide
      exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact nextFlag20_orientation j a sign.toNat hse nextSmall hf')
    · simp only [nf, nside, hf', decide_false, Bool.and_false, Bool.false_and]
  have hst2 (mm : List Bool) : run ([.CCX 1556 1557 1558] : Program) mm ⟨u.phase, b1⟩ = ⟨u.phase, b2⟩ := by
    have h58 : b1 1558 = false := by
      dsimp only [b1, u, writeBit]
      rw [Function.update_of_ne (by decide : (1558 : Wire) ≠ 1557), Function.update_self]
    have h56 : b1 1556 = u.basis 1556 := by
      dsimp only [b1, writeBit]; rw [Function.update_of_ne (by decide : (1556 : Wire) ≠ 1557)]
    have h57 : b1 1557 = nf := by dsimp only [b1, writeBit]; rw [Function.update_self]
    simp only [run, h58, Bool.false_xor, h56, h57, hside, b2]
  have hst3 (mm : List Bool) : run (latch true none 1556 1558 (shortPairs20 j)) mm ⟨u.phase, b2⟩ =
      ⟨u.phase, writeBit b2 1556 false⟩ := by
    have hb2_keep (q : Wire) (h7 : q ≠ 1557) (h8 : q ≠ 1558) : b2 q = u.basis q := by
      simp only [b2, b1, writeBit, Function.update_of_ne h8, Function.update_of_ne h7]
    have hclean2 : ∀ p ∈ clearFlagPairs20 j, b2 p.2 = false := fun p hp => by
      have hr := (pending20_targets_clean_range j).2 p hp
      exact (hb2_keep _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)).trans (hclean_clr p hp)
    have htwo : 2 * 2 ^ sbP20 (start20 j) = 2 ^ (sbP20 (start20 j) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hlen : (smallM20 j).length = lowsP20 (start20 j) - 1 := by simp [smallM20]
    have hbot : b2 (b0P20 (start20 j) - 1) = decide (2 ^ sbP20 (start20 j) ≤ mag % (2 * 2 ^ sbP20 (start20 j))) := by
      rw [hb2_keep _ nb.1 nb.2, hu_keep _ nb.1 nb.2, fB, cB,
        LeaveCompanion.thresholdBit _ _ (Nat.two_pow_pos _)]
    have hup : regValue (smallM20 j) b2 = (mag / (2 * 2 ^ sbP20 (start20 j))) % 2 ^ (smallM20 j).length := by
      have hreg : regValue (smallM20 j) b2 = regValue (smallM20 j) f.basis :=
        (regValue_eq_iff _ _ _).mpr (fun q hq => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
          exact (hb2_keep _ (by unfold Wire; omega) (by unfold Wire; omega)).trans
            (hu_keep _ (by unfold Wire; omega) (by unfold Wire; omega)))
      rw [hreg, hsmM_val, htwo, hlen]
    have h57b : b2 1557 = nf := by
      simp only [b2, b1, writeBit, Function.update_of_ne (by decide : (1557 : Wire) ≠ 1558), Function.update_self]
    have hnear : b2 1557 = false → mag < (2 * 2 ^ sbP20 (start20 j)) * 2 ^ ((smallM20 j).length-1) := fun hf0 => by
      have : nf = false := h57b ▸ hf0
      exact nextFlag20_boundNear j a sign.toNat (by simpa [nf] using this)
    have h56b : b2 1556 = decide (2 ^ sbP20 (start20 j) ≤ mag) :=
      (hb2_keep 1556 (by decide) (by decide)).trans h1556_u
    have h58b : b2 1558 = (b2 1556 && b2 1557) := by
      have h1 : b2 1558 = nside := by simp only [b2, writeBit, Function.update_self]
      rw [h1, h56b, h57b, ← h1556_u, hside]
    have positive : ∀ k : Fin 10, 1 ≤ (smallM20 k).length := by decide
    exact shorten_flag_latch 1556 1558 1557 (b0P20 (start20 j)-1) (smallM20 j) (clearFlagPairs20 j)
      ⟨u.phase,b2⟩ mm (2^sbP20 (start20 j)) mag (Nat.two_pow_pos _) (positive j)
      (clearFlag20_layout j) (clearFlag20_digits j) hclean2 hnear h56b h58b hbot hup
  have hout_eq : run (beforeStore20 j) m s = ⟨u.phase, writeBit b2 1556 false⟩ := by
    rw [beforeStore20, run_append, run_take, run_append, run_take, hu_run,
      storeMapped20_parts j, run_append, run_take, hst1, run_append, run_take, hst2, hst3]
  have hframe (q : Wire) (h6 : q ≠ 1556) (h7 : q ≠ 1557) (h8 : q ≠ 1558) :
      (run (beforeStore20 j) m s).basis q = f.basis q := by
    rw [hout_eq]; simp only [writeBit, b2, b1, Function.update_of_ne h6, Function.update_of_ne h8,
      Function.update_of_ne h7, hu_keep q h7 h8]
  have hphase : (run (beforeStore20 j) m s).phase = s.phase := by
    rw [hout_eq, show u.phase = f.phase from rfl, hcomp.1, gph, hc.1]
  have hhist_away : ∀ i < 20, HighBankBarrel.outside (bankW20 (start20 j)) (wpP20 (start20 j) + 20) (start20 j + 16 + i) ∧
      (∀ r ∈ columnsP20 (start20 j), (start20 j + 16 + i : Wire) ≠ r.shadow ∧ (start20 j + 16 + i : Wire) ≠ r.tube) := by
    intro i hi; refine ⟨fun t ht e => ?_, fun r hr => ?_⟩
    · rcases bank20_cases j ht with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;> (rw [eb] at e; unfold Wire at *; omega)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at ht
      rcases bank20_cases j (i := t) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
        (dsimp only; rw [eb]; unfold Wire at *; omega)
  have hreg_out : regValue (smallM20 j) (run (beforeStore20 j) m s).basis = regValue (smallM20 j) f.basis :=
    (regValue_eq_iff (smallM20 j) _ f.basis).mpr (fun q hq => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
      exact hframe _ (by unfold Wire; omega) (by unfold Wire; omega) (by unfold Wire; omega))
  dsimp only
  refine ⟨hphase,
    by rw [hout_eq]; dsimp only [writeBit]; rw [Function.update_self],
    by rw [hout_eq]; dsimp only [writeBit, b2, b1]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self],
    by rw [hout_eq]; dsimp only [writeBit, b2]; rw [Function.update_of_ne (by decide), Function.update_self],
    hreg_out.trans hsmM_val, ?_, ?_, ?_, ?_, hframe, fq⟩
  · intro i hi
    have ha := hlive_away i hi
    have hne56 : live20 j i ≠ 1556 := by
      unfold live20; split
      · unfold Wire; omega
      · rcases bank20_cases j hi with ⟨_, eb⟩ | ⟨_, _, _, _, _⟩ | ⟨_, eb, _, _⟩
        · rw [eb]; unfold Wire at *; omega
        · unfold Wire at *; omega
        · rw [eb]; unfold Wire at *; omega
    exact (hframe _ hne56 ha.2.1 ha.2.2).trans ((fq _ ha.2.1 ha.2.2 ha.1).trans (hc.2.1 i hi))
  · rw [hframe _ (by unfold Wire; omega) (by unfold Wire; omega) (by unfold Wire; omega),
      fq _ (by unfold Wire; omega) (by unfold Wire; omega) (notInSmallM _ (by unfold Wire; omega)),
      hc.2.2.2.2.2.2.1, hfront.2.2.1]
    exact htr.1.symm
  · intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rw [hframe _ (by unfold Wire; omega) (by unfold Wire; omega) (by unfold Wire; omega),
      fq _ (by unfold Wire; omega) (by unfold Wire; omega) (notInSmallM _ (by unfold Wire; omega))]
    have ha := hhist_away i hi
    rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (by omega) (by omega) (by omega) ha.1 ha.2 (by omega)]
    unfold parityBits20 oddRead20 at hpar
    exact (List.map_inj_left.mp hpar) i (List.mem_range.mpr hi)
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [Nat.add_zero]
      constructor
      · rw [hframe _ (by unfold Wire; omega) (by unfold Wire; omega) (by unfold Wire; omega), fA, cA,
          Nat.testBit_div_two_pow, Nat.zero_add]
      · rw [hframe _ (by unfold Wire; omega) (by unfold Wire; omega) (by unfold Wire; omega), fB, cB,
          Nat.testBit_div_two_pow, Nat.zero_add]
    | succ k =>
      have hk' : k < lowsP20 (start20 j) - 1 := by omega
      have hix : sbP20 (start20 j) + (k + 1) = k + (sbP20 (start20 j) + 1) := by omega
      rw [hix]
      constructor
      · have hl := hc.2.1 (k + 1) (by omega)
        have hlw : live20 j (k + 1) = a0P20 (start20 j) - 1 + (k + 1) := by
          unfold live20; rw [if_pos (by omega)]
        rw [hlw] at hl
        rw [hframe _ (by unfold Wire; omega) (by unfold Wire; omega) (by unfold Wire; omega),
          fq _ (by unfold Wire; omega) (by unfold Wire; omega) (notInSmallM _ (by unfold Wire; omega)), hl]
        change ((a.u + a.v) / 2 ^ sbP20 (start20 j)).testBit (k + 1) = _
        rw [Nat.testBit_div_two_pow]; congr 1; omega
      · have hbr := HighBankAdjust.bit_read (smallM20 j) k (run (beforeStore20 j) m s).basis
          (by simp [smallM20, hk'])
        have hgm : (smallM20 j).getD k 0 = b0P20 (start20 j) - 1 + (k + 1) := by
          simp [smallM20, List.getD_eq_getElem?_getD, hk']; unfold Wire; omega
        rw [hgm, hreg_out, hsmM_val, Nat.testBit_mod_two_pow, decide_eq_true hk', Bool.true_and,
          Nat.testBit_div_two_pow] at hbr
        exact hbr

/-! ### Section 5: 20-Tick Pending History, `whole20_result` & `leave20_keeps` -/

theorem pending20 (f u : Bool) (xs : List (Bool × Bool)) (w : Fin 21) (len : xs.length = 20)
    (ok : f = true → StairArchiveTrace.chain u xs)
    (read : f = true → u = false → ∀ i (h : i < xs.length), i ≤ w.val → xs[i].2 = decide (i = w.val)) :
    let k : Selector20.Mode20 := if f then (if u then 1 else ⟨2 + w.val, by have := w.isLt; omega⟩) else 0
    Selector20.nearby20 k = (f && StairArchiveTrace.afterFlags u (xs.take 10)) ∧
      ((f && u) ^^ (Selector20.nearby20 k && !(xs.take 10).any Prod.snd)) = false := by
  cases f with
  | false => simp [Selector20.nearby20, Selector20.enabled20]
  | true =>
    have b : w.val ≤ xs.length := by rw [len]; have := w.isLt; omega
    have hword := LeavePendingHistory.firstBits (xs.map Prod.snd) 10 (by simp [len])
    rw [← List.map_take, List.any_map] at hword
    change (xs.take 10).any Prod.snd = decide ((xs.map Prod.snd).idxOf true < 10) at hword
    cases u with
    | true =>
      simp only [LeavePendingHistory.traceFlags true xs 10 (ok rfl),
        LeavePendingHistory.initialTrue xs (ok rfl) 10]
      simp [Selector20.nearby20, Selector20.enabled20, Selector20.key20]
    | false =>
      have hidx := LeavePendingHistory.firstExchangeIndex xs w.val b (read rfl rfl)
      rw [hidx] at hword
      simp only [LeavePendingHistory.traceFlags false xs 10 (ok rfl), hword]
      simp [Selector20.nearby20, Selector20.enabled20, Selector20.key20]

theorem lowClose20_result (j : Fin 10) (s v : State) (m : List Bool) (G sign : Bool)
    (sum mag : Nat) (previous : s.basis (start20 j + 35) = G)
    (hist : ∀ q ∈ history20 j, v.basis q = !s.basis q)
    (signed : v.basis (e0P20 (start20 j) + 5) = sign)
    (words : ∀ i : Fin (lowsP20 (start20 j)),
      v.basis (a0P20 (start20 j) - 1 + i.val) = sum.testBit (sbP20 (start20 j) + i.val) ∧
      v.basis (b0P20 (start20 j) - 1 + i.val) = mag.testBit (sbP20 (start20 j) + i.val)) :
    let out := run (GateMirror.forward (leaveLowClose20 (start20 j))) m v
    out.phase = v.phase ∧ (∀ q ∈ history20 j, out.basis q = s.basis q) ∧
    (∀ i : Fin (lowsP20 (start20 j)),
      let pos := sum.testBit (sbP20 (start20 j) + i.val)
      let neg := mag.testBit (sbP20 (start20 j) + i.val) ^^ sign
      out.basis (a0P20 (start20 j) - 1 + i.val) = (if G then neg else pos) ∧
      out.basis (b0P20 (start20 j) - 1 + i.val) = (if G then pos else neg)) ∧
    ∀ q, q ∉ RailPair.sites (low20 j) → q ∉ history20 j → out.basis q = v.basis q := by
  have hg := geom20_facts j; dsimp only at hg
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have he0 : e0P20 (start20 j) = 1579 + sbP20 (start20 j) := rfl
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  have hnd : (history20 j).Nodup := List.Nodup.map (fun _ _ e => Nat.add_left_cancel e) List.nodup_range
  have act := RailPair.store_run (start20 j + 35) (e0P20 (start20 j) + 5) (low20 j) [] (low20_geometry j)
    ⟨v.phase, fun q => if q ∈ history20 j then !v.basis q else v.basis q⟩
    (m.drop (measurementCount (notRegister (history20 j)))) (by simp)
  have inHist : (start20 j + 35 : Wire) ∈ history20 j :=
    List.mem_map.mpr ⟨19, List.mem_range.mpr (by decide), rfl⟩
  have notHist (q : Nat) (hq : q < start20 j + 16 ∨ start20 j + 35 < q) : (q : Wire) ∉ history20 j := by
    intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi; unfold Wire at *; omega
  have sep : ∀ a ∈ history20 j, a ∉ RailPair.sites (low20 j) := by
    intro a ha hm; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha; rw [List.mem_range] at hi
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hm; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with e | e <;> (unfold Wire at *; omega)
  dsimp only
  rw [lowClose20_parts j, run_append, run_take, notRegister_correct _ hnd]
  refine ⟨act.1, ?_, ?_, fun q lo hn => (act.2.1 q lo (by simp [RailPair.sites])).trans (if_neg hn)⟩
  · intro q hq; rw [act.2.1 q (sep q hq) (by simp [RailPair.sites])]; dsimp only; rw [if_pos hq, hist q hq, Bool.not_not]
  · intro i
    have mem : (a0P20 (start20 j) - 1 + i.val, b0P20 (start20 j) - 1 + i.val) ∈ low20 j :=
      List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
    have l := act.2.2.2 _ mem
    simp only [if_pos inHist, hist _ inHist, Bool.not_not, previous,
      if_neg (notHist (e0P20 (start20 j) + 5) (by omega)), signed,
      if_neg (notHist (a0P20 (start20 j) - 1 + i.val) (by omega)),
      if_neg (notHist (b0P20 (start20 j) - 1 + i.val) (by omega)),
      (words i).1, (words i).2] at l
    exact l

attribute [local irreducible] run SkywalkNat.step barrel20 core20Prog fullProg20 beforeStore20 storeMapped20 leaveP20 in
theorem whole20_result (j : Fin 10) (s : State) (m : List Bool) (z : SkywalkNat.State)
    (G sg : Bool) (small : Small20 (sbP20 (start20 j)) z) (odd : z.v % 2 = 1)
    (room : high (sbP20 (start20 j)) 20 z + 1 < 2 ^ wpP20 (start20 j))
    (shortRoom : start20 j < 225 → high (sbP20 (start20 j)) 20 z + 1 < 2 ^ (wpP20 (start20 j) - 1))
    (fit : TrueMiddle20.F j z < 2 ^ liveW20 (start20 j))
    (nextSmall : Shadow7.SmallIfFar (nextSb20 (start20 j)) (nextLen20 j) (step^[20] z))
    (ready : onRails20 j 20 (SkywalkRails.encode G sg
      (step^[20] (TrueMiddle20.r j z)).u (step^[20] (TrueMiddle20.r j z)).v) s.basis)
    (fresh : s.basis (e0P20 (start20 j) + 5) = false)
    (scratch : ∀ q ∈ 1556 :: 1557 :: 1558 :: fullC20, s.basis q = false)
    (temp : ∀ p ∈ longPairs20 j, s.basis p.2 = false)
    (clean : ∀ q ∈ carries20 j, s.basis q = false)
    (cPool : ∀ q : Nat, 1623 ≤ q → q < e0P20 (start20 j) → s.basis q = false)
    (padding : ∀ i, wpP20 (start20 j) ≤ i → i < wpP20 (start20 j) + 20 → s.basis (bankW20 (start20 j) i) = false)
    (bank : regValue (ys20 j) s.basis = if far (sbP20 (start20 j)) 20 z then high (sbP20 (start20 j)) 20 z else 0)
    (zero : ∀ q ∈ watched20 j, s.basis q = false)
    (par : oddRead20 j s.basis = oddBits (letters 20 (TrueMiddle20.r j z)))
    (farBit : s.basis (e0P20 (start20 j) + 3) = decide (far (sbP20 (start20 j)) 20 z))
    (sideBit : s.basis (e0P20 (start20 j) + 4) =
      (decide (far (sbP20 (start20 j)) 20 z) && decide (2 ^ sbP20 (start20 j) ≤ z.u)))
    (events : right20 (actualMode20 (sbP20 (start20 j)) z) = true →
      ∀ i < 20, i ≤ key20 (actualMode20 (sbP20 (start20 j)) z) →
        s.basis (swaps20 j i) = decide (i = key20 (actualMode20 (sbP20 (start20 j)) z)))
    (xs : List (Bool × Bool)) (len : xs.length = 20)
    (historyOK : far (sbP20 (start20 j)) 20 z → StairArchiveTrace.chain (decide (2 ^ sbP20 (start20 j) ≤ z.u)) xs)
    (first : far (sbP20 (start20 j)) 20 z → decide (2 ^ sbP20 (start20 j) ≤ z.u) = false →
      ∀ i (h : i < xs.length), i ≤ wait 20 z.u → xs[i].2 = decide (i = wait 20 z.u))
    (saved : (events20 j).map (fun p => s.basis p.1) = (xs.take 10).map Prod.snd)
    (flag : (s.basis (e0P20 (start20 j) + 4) ^^ (s.basis (e0P20 (start20 j) + 3) &&
      s.basis (OB5.sig (start20 j + 19) (start20 j + 1044)))) =
      decide (far (sbP20 (start20 j)) 20 z ∧ farKey20 (sbP20 (start20 j)) z = 0)) :
    let a := step^[20] z
    let sign := PortalValues.negative sg a.u
    let mag := a.u - sign.toNat
    let nf := decide (far (nextSb20 (start20 j)) (nextLen20 j) a)
    let active := decide (far (sbP20 (start20 j)) 20 z)
    let u := decide (2 ^ sbP20 (start20 j) ≤ z.u)
    let v := run (storeMapped20 j) m s
    let out := run (leaveP20 j) m s
    out.phase = s.phase ∧
    out.basis (nextE0_20 (start20 j) + 3) = nf ∧
    out.basis (nextE0_20 (start20 j) + 4) = (nf && decide (2 ^ nextSb20 (start20 j) ≤ a.u)) ∧
    out.basis (nextE0_20 (start20 j) + 5) = sign ∧
    out.basis (nextE0_20 (start20 j) + 6) = active ∧
    out.basis (nextE0_20 (start20 j) + 7) = (active && StairArchiveTrace.afterFlags u (xs.take 10)) ∧
    out.basis (nextE0_20 (start20 j) + 8) = (active && HighBankSum.crossBit (TrueMiddle20.d j z)) ∧
    (∀ q ∈ history20 j, out.basis q = s.basis q) ∧
    (∀ i : Fin (lowsP20 (start20 j)),
      let pos := (a.u + a.v).testBit (sbP20 (start20 j) + i.val)
      let neg := mag.testBit (sbP20 (start20 j) + i.val) ^^ sign
      out.basis (a0P20 (start20 j) - 1 + i.val) = (if G then neg else pos) ∧
      out.basis (b0P20 (start20 j) - 1 + i.val) = (if G then pos else neg)) ∧
    (∀ i : Fin (nextWp20 (start20 j) - 2),
      out.basis (b0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val) =
        (a.u + a.v).testBit (sbP20 (start20 j) + lowsP20 (start20 j) + i.val)) ∧
    (∀ q, out.basis q = writeBit v.basis (e0P20 (start20 j) + 4) false
      (LeaveRelocation.source (movesP20 (start20 j)) q)) := by
  replace odd : id (z.v % 2 = 1) := odd
  replace room : id (high (sbP20 (start20 j)) 20 z + 1 < 2 ^ wpP20 (start20 j)) := room
  replace fit : id (TrueMiddle20.F j z < 2 ^ liveW20 (start20 j)) := fit
  replace bank : id (regValue (ys20 j) s.basis =
    if far (sbP20 (start20 j)) 20 z then high (sbP20 (start20 j)) 20 z else 0) := bank
  have hg := geom20_facts j; dsimp only at hg
  have tg := tail20_geom j; dsimp only at tg
  replace tg : id _ := tg
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have he0 : e0P20 (start20 j) = 1579 + sbP20 (start20 j) := rfl
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  have hcrt : ∀ k < 10, s.basis (poolW20 (start20 j) (22 + k)) = false := fun k hk => by
    have hp : poolW20 (start20 j) (22 + k) = 1625 + k := by unfold poolW20; rw [if_pos (by omega)]; unfold Wire; omega
    rw [hp]; exact cPool _ (by omega) (by omega)
  have hc := core20_result j s m z G sg small odd room shortRoom fit ready fresh scratch temp clean
    (cPool 1623 (by decide) (by omega)) (cPool 1624 (by decide) (by omega)) hcrt
    padding bank zero par farBit sideBit events flag
  have hbs := beforeStore20_result j s m z G sg small odd room shortRoom fit nextSmall ready fresh scratch temp clean
    cPool padding bank zero par farBit sideBit events flag
  dsimp only at hc hbs
  replace hc : id _ := hc
  replace hbs : id _ := hbs
  have hprev : s.basis (start20 j + 35) = G := by
    have h := ready.2.2.1
    have hp : start20 j + 35 = windowNet20 j (IntegerPacket.ports (shape20 j) 20).previous := by
      have : ∀ k : Fin 10, start20 k + 35 = windowNet20 k (IntegerPacket.ports (shape20 k) 20).previous := by
        decide +kernel
      exact this j
    rw [hp]; cases G <;> exact h
  have hlc := lowClose20_result j s (run (beforeStore20 j) m s)
    (m.drop (measurementCount (beforeStore20 j))) G (PortalValues.negative sg (step^[20] z).u)
    ((step^[20] z).u + (step^[20] z).v) ((step^[20] z).u - (PortalValues.negative sg (step^[20] z).u).toNat)
    hprev hbs.2.2.2.2.2.2.2.1 hbs.2.2.2.2.2.2.1 hbs.2.2.2.2.2.2.2.2.1
  dsimp only at hlc
  replace hlc : id _ := hlc
  let v := run (storeMapped20 j) m s
  have hv_eq : v = run (GateMirror.forward (leaveLowClose20 (start20 j)))
      (m.drop (measurementCount (beforeStore20 j))) (run (beforeStore20 j) m s) := by
    simp only [v, storeMapped20, run_append, run_take]
  have notLow (q : Wire) (hq : (q < a0P20 (start20 j) - 1 ∨ a0P20 (start20 j) + lowsP20 (start20 j) - 1 ≤ q) ∧
      (q < b0P20 (start20 j) - 1 ∨ b0P20 (start20 j) + lowsP20 (start20 j) - 1 ≤ q)) : q ∉ RailPair.sites (low20 j) := by
    intro hm; obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hm
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl <;> (unfold Wire at *; omega)
  have notHist (q : Wire) (hq : q < start20 j + 16 ∨ start20 j + 35 < q) : q ∉ history20 j := by
    intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi; unfold Wire at *; omega
  have notSM (q : Wire) (hq : q < b0P20 (start20 j) ∨ b0P20 (start20 j) + lowsP20 (start20 j) - 1 ≤ q) : q ∉ smallM20 j := by
    intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi; unfold Wire at *; omega
  have hv_bs (q : Wire) (hl : (q < a0P20 (start20 j) - 1 ∨ a0P20 (start20 j) + lowsP20 (start20 j) - 1 ≤ q) ∧
      (q < b0P20 (start20 j) - 1 ∨ b0P20 (start20 j) + lowsP20 (start20 j) - 1 ≤ q))
      (hh : q < start20 j + 16 ∨ start20 j + 35 < q) : v.basis q = (run (beforeStore20 j) m s).basis q := by
    rw [hv_eq]; exact hlc.2.2.2 q (notLow q hl) (notHist q hh)
  have hv_c (q : Wire) (h6 : q ≠ 1556) (h7 : q ≠ 1557) (h8 : q ≠ 1558)
      (hl : (q < a0P20 (start20 j) - 1 ∨ a0P20 (start20 j) + lowsP20 (start20 j) - 1 ≤ q) ∧
        (q < b0P20 (start20 j) - 1 ∨ b0P20 (start20 j) + lowsP20 (start20 j) - 1 ≤ q))
      (hh : q < start20 j + 16 ∨ start20 j + 35 < q) : v.basis q = (run (core20Prog j) m s).basis q :=
    (hv_bs q hl hh).trans ((hbs.2.2.2.2.2.2.2.2.2.1 q h6 h7 h8).trans
      (hbs.2.2.2.2.2.2.2.2.2.2 q h7 h8 (notSM q (by unfold Wire at hl ⊢; omega))))
  -- Cold targets and swap wires of events20 in v
  have hv_cold : ∀ p ∈ events20 j, v.basis p.2 = false := by
    intro p hp
    have hcases : p.2 = 1556 ∨ (1559 ≤ (p.2 : Nat) ∧ (p.2 : Nat) ≤ 1567) := by
      simp only [events20, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only; first | left; rfl | right; decide)
    rcases hcases with h56 | ⟨h1, h2⟩
    · rw [h56, hv_bs 1556 (by unfold Wire; omega) (by unfold Wire; omega)]; exact hbs.2.1
    · rw [hv_c p.2 (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega)
        (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
      exact hc.2.2.2.1 p.2 h1 (by unfold Wire at *; omega)
  have hv_swap : ∀ i < 10, v.basis (swaps20 j i) = s.basis (swaps20 j i) := fun i hi => by
    have hb := swaps20_bounds j ⟨i, by omega⟩; dsimp only at hb
    have haway : HighBankBarrel.outside (bankW20 (start20 j)) (wpP20 (start20 j) + 20) (swaps20 j i) ∧
        (∀ r ∈ columnsP20 (start20 j), swaps20 j i ≠ r.shadow ∧ swaps20 j i ≠ r.tube) := by
      refine ⟨fun t ht e => ?_, fun r hr => ?_⟩
      · rcases bank20_cases j ht with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
          (rw [eb] at e; rcases hb with ⟨_, _⟩ | ⟨_, _⟩ <;> (unfold Wire at *; omega))
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at ht
        rcases bank20_cases j (i := t) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
          (dsimp only; rw [eb]; rcases hb with ⟨_, _⟩ | ⟨_, _⟩ <;> (unfold Wire at *; omega))
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hv_c _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega)
        (by unfold Wire at *; omega) (by unfold Wire at *; omega),
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)
          (by unfold Wire at *; omega) haway.1 haway.2 (by unfold Wire at *; omega)]
      exact entry20_keep j _ (by unfold Wire at *; omega) s m
    · rw [hv_c _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega)
        (by unfold Wire at *; omega) (by unfold Wire at *; omega),
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)
          (by unfold Wire at *; omega) haway.1 haway.2 (by unfold Wire at *; omega)]
      exact entry20_keep j _ (by unfold Wire at *; omega) s m
  have hv_reads : (events20 j).map (fun p => v.basis p.1) = (xs.take 10).map Prod.snd := by
    rw [← saved]; apply List.map_congr_left; intro p hp
    simp only [events20, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hv_swap 0 (by decide)
    · exact hv_swap 1 (by decide)
    · exact hv_swap 2 (by decide)
    · exact hv_swap 3 (by decide)
    · exact hv_swap 4 (by decide)
    · exact hv_swap 5 (by decide)
    · exact hv_swap 6 (by decide)
    · exact hv_swap 7 (by decide)
    · exact hv_swap 8 (by decide)
    · exact hv_swap 9 (by decide)
  -- Pending20 identity
  have hvp := pending20 (decide (far (sbP20 (start20 j)) 20 z)) (decide (2 ^ sbP20 (start20 j) ≤ z.u))
    xs ⟨wait 20 z.u, by have := wait_le 20 z.u; omega⟩ len
    (fun hf => historyOK (of_decide_eq_true hf)) (fun hf hu => first (of_decide_eq_true hf) hu)
  have hk_eq : actualMode20 (sbP20 (start20 j)) z =
      (if decide (far (sbP20 (start20 j)) 20 z) then
        (if decide (2 ^ sbP20 (start20 j) ≤ z.u) then 1 else ⟨2 + wait 20 z.u, by have := wait_le 20 z.u; omega⟩)
      else 0) := by
    unfold actualMode20; by_cases hf : far (sbP20 (start20 j)) 20 z <;> by_cases hu : 2 ^ sbP20 (start20 j) ≤ z.u <;> simp [hf, hu]
  rw [← hk_eq] at hvp
  have hev_all : (events20 j).all (fun p => !v.basis p.1) = !(xs.take 10).any Prod.snd := by
    have hm : (events20 j).any (fun p => v.basis p.1) = (xs.take 10).any Prod.snd := by
      simpa only [List.any_map, Function.comp_def, id_eq] using congrArg (List.any · id) hv_reads
    rw [← hm]; simp only [List.all_eq_not_any_not, Bool.not_not]
  have hv3 : v.basis (e0P20 (start20 j) + 3) = decide (far (sbP20 (start20 j)) 20 z) :=
    (hv_c _ (by unfold Wire; omega) (by unfold Wire; omega) (by unfold Wire; omega)
      (by unfold Wire; omega) (by unfold Wire; omega)).trans hc.2.2.2.2.1
  have hv4 : v.basis (e0P20 (start20 j) + 4) =
      (decide (far (sbP20 (start20 j)) 20 z) && decide (2 ^ sbP20 (start20 j) ≤ z.u)) :=
    (hv_c _ (by unfold Wire; omega) (by unfold Wire; omega) (by unfold Wire; omega)
      (by unfold Wire; omega) (by unfold Wire; omega)).trans hc.2.2.2.2.2.1
  have hv6 : v.basis (e0P20 (start20 j) + 6) =
      (decide (far (sbP20 (start20 j)) 20 z) && HighBankSum.crossBit (TrueMiddle20.d j z)) :=
    (hv_c _ (by unfold Wire; omega) (by unfold Wire; omega) (by unfold Wire; omega)
      (by unfold Wire; omega) (by unfold Wire; omega)).trans hc.2.2.2.2.2.2.2.1
  have hv7 : v.basis (e0P20 (start20 j) + 7) = Selector20.nearby20 (actualMode20 (sbP20 (start20 j)) z) :=
    (hv_c _ (by unfold Wire; omega) (by unfold Wire; omega) (by unfold Wire; omega)
      (by unfold Wire; omega) (by unfold Wire; omega)).trans hc.2.2.2.2.2.2.2.2.1
  have hclr4 : (v.basis (e0P20 (start20 j) + 4) ^^
      (v.basis (e0P20 (start20 j) + 7) && (events20 j).all (fun p => !v.basis p.1))) = false := by
    rw [hv4, hv7, hev_all]; exact hvp.2
  -- Execute leaveClose20 on v
  have hrecs_map : (closeRecs20 (start20 j)).map v.basis = (xs.take 10).map Prod.snd := by
    have h1 : (closeRecs20 (start20 j)) = (events20 j).map Prod.fst := rfl
    rw [h1, List.map_map]; exact hv_reads
  have hval4 : v.basis (e0P20 (start20 j) + 4) =
      (v.basis (e0P20 (start20 j) + 7) && !HighBankControl.parity v.basis (closeRecs20 (start20 j))) := by
    by_cases hf : far (sbP20 (start20 j)) 20 z
    · have hcp := Shadow7.chain_parity 10 _ xs (historyOK hf)
      have hpar : HighBankControl.parity v.basis (closeRecs20 (start20 j)) = (xs.take 10).any Prod.snd := by
        rw [Shadow7.parity_bits, hrecs_map, hcp]
      rw [hpar, hv4, hv7]
      have hxor : ∀ a b : Bool, (a ^^ b) = false → a = b := by decide
      exact hxor _ _ hvp.2
    · have h70 : v.basis (e0P20 (start20 j) + 7) = false := by
        rw [hv7]; simp [actualMode20, hf, Selector20.nearby20, Selector20.enabled20]
      rw [hv4, decide_eq_false hf, h70]; rfl
  have hpar_geom : ∀ k : Fin 10,
      e0P20 (start20 k) + 7 ≠ 1556 ∧ e0P20 (start20 k) + 7 ≠ e0P20 (start20 k) + 4 ∧
      (1556 : Wire) ≠ e0P20 (start20 k) + 4 ∧ (1556 : Wire) ∉ closeRecs20 (start20 k) ∧
      (e0P20 (start20 k) + 4) ∉ closeRecs20 (start20 k) := by decide +kernel
  have hpg := hpar_geom j
  have hc56 : v.basis 1556 = false := hv_cold (swaps20 j 0, 1556) (by simp [events20])
  have hclose : run (leaveP20 j) m s =
      ⟨v.phase, fun q => writeBit v.basis (e0P20 (start20 j) + 4) false
        (LeaveRelocation.source (movesP20 (start20 j)) q)⟩ := by
    rw [leaveP20_split j, run_append, run_take, close20_parts j, run_append, run_take,
      closeFlag20, Shadow7.parity_run _ _ _ _ v _ hpg.1 hpg.2.1 hpg.2.2.1 hpg.2.2.2.1 hpg.2.2.2.2 hc56 hval4,
      LeaveRelocation.actual _ (moves20_diff j)]
  have hrf := reloc20_flags j; dsimp only at hrf
  replace hrf : id _ := hrf
  have hru := reloc20_upper j
  have hrl := reloc20_low_untouched j
  have wb_ne (q : Wire) (hq : q ≠ e0P20 (start20 j) + 4) :
      writeBit v.basis (e0P20 (start20 j) + 4) false q = v.basis q := by
    simp [writeBit, Function.update, hq]
  dsimp only
  refine ⟨by rw [hclose, hv_eq, hlc.1, hbs.1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q => by rw [hclose]⟩
  · rw [hclose]; dsimp only; rw [hrf.1, wb_ne _ (by unfold Wire; omega),
      hv_bs _ (by unfold Wire; omega) (by unfold Wire; omega)]; exact hbs.2.2.1
  · rw [hclose]; dsimp only; rw [hrf.2.1, wb_ne _ (by unfold Wire; omega),
      hv_bs _ (by unfold Wire; omega) (by unfold Wire; omega)]; exact hbs.2.2.2.1
  · rw [hclose]; dsimp only; rw [hrf.2.2.1, wb_ne _ (by unfold Wire; omega),
      hv_bs _ (by unfold Wire; omega) (by unfold Wire; omega)]; exact hbs.2.2.2.2.2.2.1
  · rw [hclose]; dsimp only; rw [hrf.2.2.2.1, wb_ne _ (by unfold Wire; omega)]; exact hv3
  · rw [hclose]; dsimp only; rw [hrf.2.2.2.2.1, wb_ne _ (by unfold Wire; omega), hv7]; exact hvp.1
  · rw [hclose]; dsimp only; rw [hrf.2.2.2.2.2, wb_ne _ (by unfold Wire; omega)]; exact hv6
  · intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rw [hclose]; dsimp only; rw [hrl.1 ⟨i, hi⟩, wb_ne _ (by unfold Wire; omega), hv_eq]
    exact hlc.2.1 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  · intro i
    rw [hclose]; dsimp only; rw [(hrl.2 i).1, (hrl.2 i).2, wb_ne _ (by unfold Wire; omega),
      wb_ne _ (by unfold Wire; omega), hv_eq]
    exact hlc.2.2.1 i
  · intro i
    rw [hclose]; dsimp only; rw [(hru i).1]
    have hidx : lowsP20 (start20 j) + i.val < wpP20 (start20 j) + 20 := by
      have := i.isLt; have tg' := tg; dsimp only [id] at tg'; omega
    have hbc := bank20_cases j hidx
    have hneq : bankW20 (start20 j) (lowsP20 (start20 j) + i.val) ≠ e0P20 (start20 j) + 4 ∧
        bankW20 (start20 j) (lowsP20 (start20 j) + i.val) ≠ 1556 ∧
        bankW20 (start20 j) (lowsP20 (start20 j) + i.val) ≠ 1557 ∧
        bankW20 (start20 j) (lowsP20 (start20 j) + i.val) ≠ 1558 := by
      rcases hbc with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;> (rw [eb]; unfold Wire at *; omega)
    rw [wb_ne _ hneq.1, hv_bs _ (by
      rcases hbc with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;> (rw [eb]; unfold Wire at *; omega))
      (by rcases hbc with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;> (rw [eb]; unfold Wire at *; omega))]
    have hlv := hbs.2.2.2.2.2.1 (lowsP20 (start20 j) + i.val) hidx
    unfold live20 TrueMiddle20.F HighBankSum.total at hlv
    rw [if_neg (by omega), Nat.testBit_div_two_pow] at hlv
    refine hlv.trans ?_; congr 1; omega

/-! ### Section 6: Exact Footprint & Frame Preservation (`leave20_keeps`) -/

/-- Exact bounding box of `leaveP20 j` (strictly inside `WideReference20.Box20 (start20 j) 20` plus
scratch/flags/history, disjoint from all other blocks' archive code cells and lower short rails). -/
def leaveBox20 (s : Nat) (q : Wire) : Prop :=
  (s + 16 ≤ q ∧ q ≤ s + 35) ∨
  (a0P20 s - 1 ≤ q ∧ q ≤ a0P20 s + 20) ∨
  (b0P20 s - 1 ≤ q ∧ q ≤ bTopP s) ∨
  (1556 ≤ q ∧ q ≤ 1812) ∨
  (s + 1044 ≤ q ∧ q ≤ s + 1063 ∧ q ≤ 1300)

private def inBox20 (j : Fin 10) (gs : List Gate) : Prop :=
  ∀ g ∈ gs, ∀ q ∈ g.wires, leaveBox20 (start20 j) q

private theorem inBox20_app {j : Fin 10} {a b : List Gate} (ha : inBox20 j a) (hb : inBox20 j b) :
    inBox20 j (a ++ b) := fun g hg =>
  (List.mem_append.mp hg).elim (ha g) (hb g)

private theorem inBox20_xsG {j : Fin 10} {xs : List Wire} (hx : ∀ q ∈ xs, leaveBox20 (start20 j) q) :
    inBox20 j (xsG xs) := by
  intro g hg q hq
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
  simp only [Gate.wires, List.mem_singleton] at hq
  exact hq ▸ hx w hw

private theorem inBox20_cxsG {j : Fin 10} {c : Wire} {xs : List Wire}
    (hc : leaveBox20 (start20 j) c) (hx : ∀ q ∈ xs, leaveBox20 (start20 j) q) :
    inBox20 j (cxsG c xs) := by
  intro g hg q hq
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact hc
  · exact hx _ hw

private theorem inBox20_cons {j : Fin 10} {g : Gate} {gs : List Gate}
    (hg : ∀ q ∈ g.wires, leaveBox20 (start20 j) q) (hgs : inBox20 j gs) : inBox20 j (g :: gs) := by
  intro g' hg'
  rcases List.mem_cons.mp hg' with rfl | hmem
  · exact hg
  · exact hgs g' hmem

private theorem inBox20_addG {j : Fin 10} : ∀ (a c : List Wire) (o : Wire),
    (∀ q ∈ a, leaveBox20 (start20 j) q) → (∀ q ∈ c, leaveBox20 (start20 j) q) →
    leaveBox20 (start20 j) o → inBox20 j (addG a c o)
  | y :: y' :: ys, c :: cs, cin, ha, hc, ho => by
      unfold addG
      refine inBox20_cons ?_ (inBox20_app (inBox20_addG (y' :: ys) cs c
        (fun q hq => ha q (List.mem_cons_of_mem _ hq))
        (fun q hq => hc q (List.mem_cons_of_mem _ hq))
        (hc c List.mem_cons_self)) ?_)
      · intro q hq; simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact ha _ List.mem_cons_self
        · exact ho
        · exact hc _ List.mem_cons_self
      · intro g hg q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
        · rcases hq with rfl | rfl | rfl
          · exact ha _ List.mem_cons_self
          · exact ho
          · exact hc _ List.mem_cons_self
        · rcases hq with rfl | rfl
          · exact ho
          · exact ha _ List.mem_cons_self
  | [y], _, cin, ha, _, ho => fun g hg q hq => by
      simp only [addG, List.mem_singleton] at hg; subst hg
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl; exact ho; exact ha _ List.mem_cons_self
  | [], _, _, _, _, _ => fun g hg => by simp [addG] at hg
  | _ :: _ :: _, [], _, _, _, _ => fun g hg => by simp [addG] at hg

private theorem inBox20_chainG {j : Fin 10} (c seq : Nat → Wire) (tail : List Gate)
    (htail : inBox20 j tail) : ∀ (i n : Nat),
    (∀ k, i ≤ k → k ≤ i + n → leaveBox20 (start20 j) (c k)) →
    (∀ k, i ≤ k → k < i + n → leaveBox20 (start20 j) (seq k)) →
    inBox20 j (chainG c seq tail i n)
  | _, 0, _, _ => htail
  | i, n + 1, hc, hseq => by
    unfold chainG
    refine inBox20_cons ?_ (inBox20_app (inBox20_chainG c seq tail htail (i + 1) n
      (fun k h1 h2 => hc k (by omega) (by omega)) (fun k h1 h2 => hseq k (by omega) (by omega))) ?_)
    · intro q hq; simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact hc i (le_refl _) (by omega)
      · exact hseq i (le_refl _) (by omega)
      · exact hc (i + 1) (by omega) (by omega)
    · intro g hg q hq; simp only [List.mem_singleton] at hg; subst hg
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact hc i (le_refl _) (by omega)
      · exact hseq i (le_refl _) (by omega)
      · exact hc (i + 1) (by omega) (by omega)

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20.inBox20_eventsG
private theorem inBox20_swapsG {j : Fin 10} {ps : List (Wire × Wire)}
    (hp : ∀ p ∈ ps, leaveBox20 (start20 j) p.1 ∧ leaveBox20 (start20 j) p.2) :
    inBox20 j (swapsG ps) := by
  intro g hg q hq
  obtain ⟨p, hpm, hgm⟩ := List.mem_flatMap.mp hg
  have hp0 := hp p hpm
  simp only [swapG, List.mem_cons, List.not_mem_nil, or_false] at hgm
  rcases hgm with rfl | rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq <;>
    rcases hq with rfl | rfl
  · exact hp0.1
  · exact hp0.2
  · exact hp0.2
  · exact hp0.1
  · exact hp0.1
  · exact hp0.2

private theorem fixedBefore20_box : ∀ j : Fin 10,
    (entryLeave20 (start20 j) ++ selPrefix20 (start20 j)).all (fun g => g.wires.all fun q =>
      decide ((start20 j + 16 ≤ q ∧ q ≤ start20 j + 35) ∨
        (a0P20 (start20 j) - 1 ≤ q ∧ q ≤ a0P20 (start20 j) + 20) ∨
        (b0P20 (start20 j) - 1 ≤ q ∧ q ≤ bTopP (start20 j)) ∨
        (1556 ≤ q ∧ q ≤ 1812) ∨
        (start20 j + 1044 ≤ q ∧ q ≤ start20 j + 1063 ∧ q ≤ 1300))) = true := by
  decide +kernel

private theorem fixedAfter20_box : ∀ j : Fin 10,
    (fix8P20 (start20 j) ++ glueG3_20 (start20 j) ++ leaveJoinMove20 (start20 j) ++ fix10P20 (start20 j) ++
      leaveFix11_20 (start20 j) ++ leaveFix12_20 (start20 j)).all (fun g => g.wires.all fun q =>
      decide ((start20 j + 16 ≤ q ∧ q ≤ start20 j + 35) ∨
        (a0P20 (start20 j) - 1 ≤ q ∧ q ≤ a0P20 (start20 j) + 20) ∨
        (b0P20 (start20 j) - 1 ≤ q ∧ q ≤ bTopP (start20 j)) ∨
        (1556 ≤ q ∧ q ≤ 1812) ∨
        (start20 j + 1044 ≤ q ∧ q ≤ start20 j + 1063 ∧ q ≤ 1300))) = true := by
  decide +kernel

private theorem bTop20_bounds : ∀ j : Fin 10,
    b0P20 (start20 j) + lowsP20 (start20 j) ≤ bTopP (start20 j) ∧ bTopP (start20 j) ≤ 1043 := by
  decide +kernel

private theorem bankW20_inBox (j : Fin 10) (i : Nat) (hi : i < wpP20 (start20 j) + 20) :
    leaveBox20 (start20 j) (bankW20 (start20 j) i) := by
  have hg := geom20_facts j; dsimp only at hg
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have hbt := (bTop20_bounds j).2
  rcases bank20_cases j hi with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩
  · rw [eb]; unfold leaveBox20; right; right; right; left; unfold Wire at *; omega
  · unfold leaveBox20; right; right; left; unfold Wire at *; omega
  · rw [eb]; unfold leaveBox20; right; right; right; left; unfold Wire at *; omega

theorem leaveBefore20_inBox (j : Fin 10) : inBox20 j (leaveBefore20 (start20 j)) := by
  have hg := geom20_facts j; dsimp only at hg
  have hfix : inBox20 j (entryLeave20 (start20 j) ++ selPrefix20 (start20 j)) := fun g hg' q hq => by
    unfold leaveBox20
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (fixedBefore20_box j) g hg') q hq)
  have hadj : inBox20 j (leaveAdjust20 (start20 j)) := by
    unfold leaveAdjust20 leaveAdjustCore20 adjustG
    have hys : ∀ q ∈ (List.range (wpP20 (start20 j))).map (bankW20 (start20 j)), leaveBox20 (start20 j) q := by
      intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
      exact bankW20_inBox j i (by omega)
    have hcar : ∀ q ∈ (List.range (wpP20 (start20 j) - 1)).map (poolW20 (start20 j)), leaveBox20 (start20 j) q := by
      intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
      rcases pool20_cases j i with ⟨_, ep⟩ | ⟨_, ep⟩ <;>
        (rw [ep]; unfold leaveBox20; right; right; right; left; unfold Wire at *; omega)
    have h3 : leaveBox20 (start20 j) (e0P20 (start20 j) + 3) := by unfold leaveBox20; right; right; right; left; unfold Wire; omega
    have h6 : leaveBox20 (start20 j) (e0P20 (start20 j) + 6) := by unfold leaveBox20; right; right; right; left; unfold Wire; omega
    have h1601 : leaveBox20 (start20 j) 1601 := by unfold leaveBox20; right; right; right; left; decide
    have hcx : inBox20 j [.cx (e0P20 (start20 j) + 6) (e0P20 (start20 j) + 3)] := fun g hg' q hq => by
      simp only [List.mem_singleton] at hg'; subst hg'
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl; exact h6; exact h3
    exact inBox20_app hcx (inBox20_app (inBox20_cxsG h1601 hys) (inBox20_app (inBox20_addG _ _ _ hys hcar h3) (inBox20_cxsG h1601 hys)))
  have hsp : leaveBefore20 (start20 j) = (entryLeave20 (start20 j) ++ selPrefix20 (start20 j)) ++ leaveAdjust20 (start20 j) := by
    simp only [leaveBefore20, entryLeave20, selPrefix20, List.append_assoc]
  rw [hsp]; exact inBox20_app hfix hadj

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20.events20_inBox
theorem leaveAfter20_inBox (j : Fin 10) : inBox20 j (leaveAfter20 (start20 j)) := by
  have hg := geom20_facts j; dsimp only at hg
  have tg := tail20_geom j; dsimp only at tg
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have hbt := bTop20_bounds j
  have hfix : inBox20 j (fix8P20 (start20 j) ++ glueG3_20 (start20 j) ++ leaveJoinMove20 (start20 j) ++ fix10P20 (start20 j) ++
      leaveFix11_20 (start20 j) ++ leaveFix12_20 (start20 j)) := fun g hg' q hq => by
    unfold leaveBox20
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (fixedAfter20_box j) g hg') q hq)
  have h13 : inBox20 j (leaveLowStore20 (start20 j)) := by
    unfold leaveLowStore20
    have hbs : ∀ q ∈ (List.range (lowsP20 (start20 j) - 1)).map (b0P20 (start20 j) + ·), leaveBox20 (start20 j) q := by
      intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
      unfold leaveBox20; right; right; left; unfold Wire; omega
    have hcs : ∀ q ∈ (List.range (lowsP20 (start20 j) - 1 - 1)).map (1559 + ·), leaveBox20 (start20 j) q := by
      intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
      unfold leaveBox20; right; right; right; left; unfold Wire; omega
    have ha : inBox20 j [.cx (e0P20 (start20 j) + 3) 1560, .cx 1559 1560, .pop (e0P20 (start20 j) + 3) (e0P20 (start20 j) + 4) 1559] := by
      intro g hg' q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq <;>
        (rcases hq with rfl | rfl | rfl <;> (unfold leaveBox20; right; right; right; left; unfold Wire; omega))
    have hg4 : inBox20 j [.cx (a0P20 (start20 j) - 1) 1557, .x 1557, .make (b0P20 (start20 j) - 1) 1557 1558] := by
      intro g hg' q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
      · rcases hq with rfl | rfl
        · unfold leaveBox20; right; left; unfold Wire; omega
        · unfold leaveBox20; right; right; right; left; decide
      · subst hq; unfold leaveBox20; right; right; right; left; decide
      · rcases hq with rfl | rfl | rfl
        · unfold leaveBox20; right; right; left; unfold Wire; omega
        · unfold leaveBox20; right; right; right; left; decide
        · unfold leaveBox20; right; right; right; left; decide
    have hb : inBox20 j ((List.range (lowsP20 (start20 j) - 1)).map fun i => .make 1556 (a0P20 (start20 j) + i) (b0P20 (start20 j) + i)) := by
      intro g hg' q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg'; rw [List.mem_range] at hi
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · unfold leaveBox20; right; right; right; left; decide
      · unfold leaveBox20; right; left; unfold Wire; omega
      · unfold leaveBox20; right; right; left; unfold Wire; omega
    have hc : inBox20 j [.pop (b0P20 (start20 j) - 1) 1557 1558, .cx (a0P20 (start20 j) - 1) 1557, .x 1557] := by
      intro g hg' q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
      · rcases hq with rfl | rfl | rfl
        · unfold leaveBox20; right; right; left; unfold Wire; omega
        · unfold leaveBox20; right; right; right; left; decide
        · unfold leaveBox20; right; right; right; left; decide
      · rcases hq with rfl | rfl
        · unfold leaveBox20; right; left; unfold Wire; omega
        · unfold leaveBox20; right; right; right; left; decide
      · subst hq; unfold leaveBox20; right; right; right; left; decide
    exact inBox20_app (inBox20_app (inBox20_app (inBox20_app (inBox20_app (inBox20_app ha hg4) hb) (inBox20_xsG hbs))
      (inBox20_addG _ _ _ hbs hcs (by unfold leaveBox20; right; right; right; left; decide))) (inBox20_xsG hbs)) hc
  have h14 : inBox20 j (leaveStoreMapped20 (start20 j)) := by
    unfold leaveStoreMapped20
    have hst : ∀ k ≤ liveW20 (start20 j) - lowsP20 (start20 j) + 1, leaveBox20 (start20 j) (storeWire20 (start20 j) k) := by
      intro k hk; unfold leaveBox20; right; right; right; left; unfold storeWire20; dsimp only; split_ifs <;> ((try unfold Wire at *); omega)
    have hhi : ∀ q ∈ (List.range (liveW20 (start20 j) - lowsP20 (start20 j))).map (fun i => bankW20 (start20 j) (lowsP20 (start20 j) + i)),
        leaveBox20 (start20 j) q := by
      intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
      exact bankW20_inBox j _ (by omega)
    have htopA : leaveBox20 (start20 j) (a0P20 (start20 j) + lowsP20 (start20 j) - 2) := by
      unfold leaveBox20; right; left; unfold Wire; omega
    have hseq1 : ∀ k, 0 ≤ k → k < 0 + (liveW20 (start20 j) - lowsP20 (start20 j) + 1) →
        leaveBox20 (start20 j) (if k = 0 then a0P20 (start20 j) + lowsP20 (start20 j) - 2 else bankW20 (start20 j) (lowsP20 (start20 j) + k - 1)) := by
      intro k _ hk; split_ifs; exact htopA; exact bankW20_inBox j _ (by omega)
    have hseq2 : ∀ q ∈ (List.range (lowsP20 (start20 j)-1)).map (b0P20 (start20 j) - 1 + ·), leaveBox20 (start20 j) q := by
      intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
      unfold leaveBox20; right; right; left; unfold Wire; omega
    have h56 : leaveBox20 (start20 j) 1556 := by unfold leaveBox20; right; right; right; left; decide
    have h57 : leaveBox20 (start20 j) 1557 := by unfold leaveBox20; right; right; right; left; decide
    have h58 : leaveBox20 (start20 j) 1558 := by unfold leaveBox20; right; right; right; left; decide
    have ht1 : inBox20 j [.cx (storeWire20 (start20 j) (liveW20 (start20 j) - lowsP20 (start20 j) + 1)) 1557, .x 1557] := fun g hg' q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
      · rcases hq with rfl | rfl; exact hst _ (le_refl _); exact h57
      · exact hq ▸ h57
    have ht2 : inBox20 j [.cx (1558 + (lowsP20 (start20 j)-1)) 1556, .x 1556] := fun g hg' q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
      · rcases hq with rfl | rfl
        · unfold leaveBox20; right; right; right; left; unfold Wire; omega
        · exact h56
      · exact hq ▸ h56
    have ha : inBox20 j [.x 1558, .x (a0P20 (start20 j) + lowsP20 (start20 j) - 2)] := fun g hg' q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl <;> simp only [Gate.wires, List.mem_singleton] at hq
      · exact hq ▸ h58
      · exact hq ▸ htopA
    have hm : inBox20 j [.x (a0P20 (start20 j) + lowsP20 (start20 j) - 2), .x 1558, .make 1556 1557 1558, .x 1558] := fun g hg' q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl | rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
      · exact hq ▸ htopA
      · exact hq ▸ h58
      · rcases hq with rfl | rfl | rfl; exact h56; exact h57; exact h58
      · exact hq ▸ h58
    have hend : inBox20 j [.x 1558] := fun g hg' q hq => by
      simp only [List.mem_singleton] at hg'; subst hg'; simp only [Gate.wires, List.mem_singleton] at hq; exact hq ▸ h58
    exact inBox20_app (inBox20_app (inBox20_app (inBox20_app (inBox20_app (inBox20_app (inBox20_app (inBox20_app ha
      (inBox20_xsG hhi))
      (inBox20_chainG _ _ _ ht1 0 _ (fun k _ hk => hst k (by omega)) hseq1))
      (inBox20_xsG (fun q hq => hhi q (List.mem_reverse.mp hq)))) hm)
      (inBox20_xsG hseq2))
      (inBox20_chainG _ _ _ ht2 0 _ (fun k _ hk => by unfold leaveBox20; right; right; right; left; unfold Wire; omega)
        (fun k _ hk => by unfold leaveBox20; right; right; left; unfold Wire; omega)))
      (inBox20_xsG (fun q hq => hseq2 q (List.mem_reverse.mp hq)))) hend
  have h15 : inBox20 j (leaveLowClose20 (start20 j)) := by
    unfold leaveLowClose20
    refine inBox20_app (inBox20_app (inBox20_xsG fun q hq => ?_) ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi; unfold leaveBox20; left; unfold Wire; omega
    · intro g hg' q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg'; rw [List.mem_range] at hi
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · unfold leaveBox20; right; right; right; left; unfold Wire; omega
      · unfold leaveBox20; right; right; left; unfold Wire; omega
    · intro g hg' q hq; obtain ⟨i, hi, hgm⟩ := List.mem_flatMap.mp hg'; rw [List.mem_range] at hi
      simp only [cswapG, List.mem_cons, List.not_mem_nil, or_false] at hgm
      rcases hgm with rfl | rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq <;>
        rcases hq with rfl | rfl | rfl
      · unfold leaveBox20; right; left; unfold Wire; omega
      · unfold leaveBox20; right; right; left; unfold Wire; omega
      · unfold leaveBox20; left; unfold Wire; omega
      · unfold leaveBox20; right; right; left; unfold Wire; omega
      · unfold leaveBox20; right; left; unfold Wire; omega
      · unfold leaveBox20; right; left; unfold Wire; omega
      · unfold leaveBox20; right; right; left; unfold Wire; omega
  have h16 : inBox20 j (leaveClose20 (start20 j)) := by
    unfold leaveClose20 closeFlag20
    have hrecs_box : ∀ k : Fin 10, (closeRecs20 (start20 k)).all (fun q =>
        decide ((start20 k + 16 ≤ q ∧ q ≤ start20 k + 35) ∨
          (a0P20 (start20 k) - 1 ≤ q ∧ q ≤ a0P20 (start20 k) + 20) ∨
          (b0P20 (start20 k) - 1 ≤ q ∧ q ≤ bTopP (start20 k)) ∨
          (1556 ≤ q ∧ q ≤ 1812) ∨
          (start20 k + 1044 ≤ q ∧ q ≤ start20 k + 1063 ∧ q ≤ 1300))) = true := by decide +kernel
    refine inBox20_app (Shadow7.allW_parityG _ _ _ _
      (by unfold leaveBox20; right; right; right; left; unfold Wire; omega)
      (by unfold leaveBox20; right; right; right; left; unfold Wire; omega)
      (by unfold leaveBox20; right; right; right; left; decide)
      (fun q hq => by have h' := of_decide_eq_true (List.all_eq_true.mp (hrecs_box j) q hq); exact h')) (inBox20_swapsG ?_)
    · intro p hp; simp only [movesP20, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨k, hk, rfl⟩ | hfl
      · have hbk := reloc20_bank_bounds j k hk
        refine ⟨bankW20_inBox j _ (by omega), ?_⟩
        dsimp only; rw [hbk.2.2]; unfold leaveBox20; right; right; left
        have hbt2 : bTopP (start20 j + 20) ≤ bTopP (start20 j) := by unfold bTopP railP; split_ifs <;> omega
        unfold Wire at *; omega
      · rcases hfl with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by unfold leaveBox20; right; right; right; left; unfold Wire; omega,
                 by unfold leaveBox20; right; right; right; left; unfold Wire; omega⟩
  have hsp : leaveAfter20 (start20 j) =
      (fix8P20 (start20 j) ++ glueG3_20 (start20 j) ++ leaveJoinMove20 (start20 j) ++ fix10P20 (start20 j) ++
        leaveFix11_20 (start20 j) ++ leaveFix12_20 (start20 j)) ++
      leaveLowStore20 (start20 j) ++ leaveStoreMapped20 (start20 j) ++
      leaveLowClose20 (start20 j) ++ leaveClose20 (start20 j) := by
    simp only [leaveAfter20, List.append_assoc]
  rw [hsp]
  exact inBox20_app (inBox20_app (inBox20_app (inBox20_app hfix h13) h14) h15) h16

attribute [local irreducible] run barrel20 GateMirror.forward leaveBefore20 leaveAfter20 in
theorem leave20_wires_box (j : Fin 10) (q : Wire) (hq : q ∈ wires (leaveP20 j)) :
    leaveBox20 (start20 j) q := by
  have hg := geom20_facts j; dsimp only at hg
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have hbt := (bTop20_bounds j).2
  unfold leaveP20 at hq
  simp only [wires_append, Finset.mem_union] at hq
  rcases hq with (h | h) | h
  · exact (allW_programs (P := leaveBox20 (start20 j)) (leaveBefore20_inBox j)).1 q h
  · rcases barrel20_wires j false q h with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩ | ht
    · exact bankW20_inBox j i (by omega)
    · rcases pool20_cases j (22 + k) with ⟨_, ep⟩ | ⟨_, ep⟩ <;>
        (rw [ep]; unfold leaveBox20; right; right; right; left; unfold Wire at *; omega)
    · have tr := tagsP20_range q ht; unfold leaveBox20; right; right; right; left; unfold Wire at *; omega
  · exact (allW_programs (P := leaveBox20 (start20 j)) (leaveAfter20_inBox j)).1 q h

attribute [local irreducible] run leaveP20 in
theorem leave20_keeps (j : Fin 10) (q : Wire) (hq : ¬ leaveBox20 (start20 j) q) (m : List Bool) (s : State) :
    (run (leaveP20 j) m s).basis q = s.basis q :=
  run_preserves_outside (leaveP20 j) m s q (fun hm => hq (leave20_wires_box j q hm))

end ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
end

section

/-!
# 20-Tick Shadow Leave Admission, Boundary Semantics & Certified Cuts (`Shadow7Wide20CutB2`)

Closes the end-to-end forward semantics for all 9 twenty-tick blocks (`j : Fin 10`, `s = 165..325`):
1. **Envelope & `actualNumbers20`**: proves `Numeric20 j (unsigned (start20 j) x p)` for all `j : Fin 10`,
   including `Small20`, `room`, `nextFarSmall`, `fit` (`< 2 ^ liveW20`), and `narrow` (`< 2 ^ (railP (s+20) - sbP20 s - 1)`),
   without `nlinarith`.
2. **`Inputs20`, `assemble20`, `admitted20`**: bridges `NativeJ20.nextWindow20 j d` outputs directly to
   `Inputs20 j` (plus `recordedParity20`, `recordedEvents20`, `firstSwap20`).
3. **`archiveCut20`, `boundaryRails20`, `boundaryClean20`, `certifiedCut20_next`, `certifiedCut20_reentry`**:
   produces `PackedCut` for `EnterJ20 ⟨j+1, _⟩` (when `j.val < 8`) or `EnterJ7 MixedWindow.j20` (when `j.val = 8`),
   together with `PastFacts20 j (ArchiveJ20.rawPorts j)`.
-/

namespace ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.Shadow
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairPacket.ArchivePortAction
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow20.WideReference20
open ECDSAAdd.Entrant.StairPacket.Shadow20.NativeJ20
open SkywalkNat IntegerHigh

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ### Section 1: Envelope Bounds & `actualNumbers20` -/

section Envelope

set_option exponentiation.threshold 650

private theorem capped_half20 {bound k n d : Nat} (h : 2 ^ k * n < bound) (hd : d ≤ n) :
    2 ^ (k + 1) * (d / 2) < bound := by
  rw [pow_succ, Nat.mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (show 2 * (d / 2) ≤ n by omega)) h

private theorem next_capped20 {bound : Nat} (z : SkywalkNat.State) (a b : Nat)
    (hu : 2 ^ a * z.u < bound) (hv : 2 ^ b * z.v < bound) :
    ∃ c d : Nat, c + d = a + b + 1 ∧ 2 ^ c * (step z).u < bound ∧ 2 ^ d * (step z).v < bound := by
  unfold step
  split_ifs with zero even order
  · exact ⟨a + 1, b, by omega, by have hc : 0 < bound := lt_of_le_of_lt (Nat.zero_le _) hu; simpa [zero] using hc, hv⟩
  · exact ⟨a + 1, b, by omega, capped_half20 hu (le_refl _), hv⟩
  · exact ⟨a + 1, b, by omega, capped_half20 hu (Nat.sub_le _ _), hv⟩
  · exact ⟨b + 1, a, by omega, capped_half20 hv (Nat.sub_le _ _), hu⟩

private theorem capped_scales20 {bound : Nat} (x p t : Nat) (hx : x < bound) (hp : p < bound) :
    let z := step^[t] (init x p)
    ∃ a b : Nat, a + b = t ∧ 2 ^ a * z.u < bound ∧ 2 ^ b * z.v < bound := by
  induction t with
  | zero => exact ⟨0, 0, rfl, by simpa [init] using hx, by simpa [init] using hp⟩
  | succ i ih =>
    obtain ⟨a, b, count, hu, hv⟩ := ih
    obtain ⟨c, d, total, nu, nv⟩ := next_capped20 (step^[i] (init x p)) a b hu hv
    rw [Function.iterate_succ_apply']
    exact ⟨c, d, by omega, nu, nv⟩

private theorem unscale20 {a u : Nat} (pos : 0 < u) (h : 2 ^ a * u < 2 ^ 256) :
    a < 256 ∧ u < 2 ^ (256 - a) := by
  have lt : a < 256 := by
    by_contra! lo
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) lo
    have hm := Nat.mul_le_mul_left (2 ^ a) pos
    rw [Nat.mul_one] at hm
    omega
  refine ⟨lt, Nat.lt_of_mul_lt_mul_left (a := 2 ^ a) ?_⟩
  rw [← pow_add, Nat.add_sub_of_le lt.le]
  exact h

private theorem add_lt_mul_of_lt {u v A B : Nat} (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (hu : u < A) (hv : v < B) :
    u + v < A * B := by
  have h1 : u + v ≤ u * v + 1 := by
    cases hu' : u with
    | zero => omega
    | succ u0 =>
      cases hv' : v with
      | zero => omega
      | succ v0 =>
        have h0 : 0 ≤ u0 * v0 := Nat.zero_le _
        have hm : (u0 + 1) * (v0 + 1) = u0 * v0 + u0 + v0 + 1 := by ring
        omega
  have h2 : u * v + 1 ≤ (A - 1) * (B - 1) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1
  have hA : 1 ≤ A := by omega
  have hB : 1 ≤ B := by omega
  have h3 : (A - 1) * (B - 1) + 1 < A * B := by
    cases hA' : A with
    | zero => omega
    | succ a0 =>
      cases hB' : B with
      | zero => omega
      | succ b0 =>
        simp only [Nat.add_sub_cancel]
        have hm : (a0 + 1) * (b0 + 1) = a0 * b0 + a0 + b0 + 1 := by ring
        have : 1 ≤ a0 + b0 := by omega
        omega
  omega

theorem scaled_sum_strict20 (x p t : Nat) (good : Bounds x p) (ht : t < 512) :
    (step^[t] (init x p)).u + (step^[t] (init x p)).v < 2 ^ (512 - t) := by
  let z := step^[t] (init x p)
  change z.u + z.v < 2 ^ (512 - t)
  have valid := iter_valid t (init x p) good.positive good.odd
  change 0 < z.v ∧ z.v % 2 = 1 ∧ z.u.gcd z.v = x.gcd p at valid
  by_cases empty : z.u = 0
  · have hg := valid.2.2
    rw [empty, Nat.gcd_zero_left] at hg
    have one : z.v = 1 := hg.trans good.coprime
    rw [empty, one, Nat.zero_add]
    exact Nat.one_lt_two_pow (by omega)
  · obtain ⟨a, b, total, hu, hv⟩ := capped_scales20 x p t (lt_trans good.small good.cap) good.cap
    obtain ⟨aa, smallU⟩ := unscale20 (Nat.pos_of_ne_zero empty) (show 2 ^ a * z.u < 2 ^ 256 from hu)
    obtain ⟨bb, smallV⟩ := unscale20 valid.1 (show 2 ^ b * z.v < 2 ^ 256 from hv)
    have hmul := add_lt_mul_of_lt (Nat.pos_of_ne_zero empty) valid.1 smallU smallV
    rw [← pow_add, show 256 - a + (256 - b) = 512 - t by omega] at hmul
    exact hmul

private theorem gap_any_small20 {a v p : Nat} (h : 2 ^ a * v ≤ p) : v ≤ p := by
  have mul := Nat.mul_le_mul_right v (show 1 ≤ 2 ^ a from Nat.two_pow_pos _)
  simpa using mul.trans h

private theorem gap_large_exp20 {a v p : Nat} (ha : 224 ≤ a) (value : 2 ^ a * v ≤ p) (cap : p < 2 ^ 256) :
    v < 2 ^ 32 := by
  apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ 224)
  have power := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  calc 2 ^ 224 * v ≤ 2 ^ a * v := Nat.mul_le_mul_right _ power
       _ ≤ p := value
       _ < 2 ^ 224 * 2 ^ 32 := by norm_num at cap ⊢; exact cap

private theorem early_ceiling20 {a b u v p t : Nat} (h : a + b = t) (hu : 2 ^ a * u ≤ p)
    (hv : 2 ^ b * v ≤ p) (cap : p < 2 ^ 256) (gap : p + 2 ^ 32 ≤ 2 ^ 256) (ht : 224 ≤ t) : u + v < 2 ^ 256 := by
  by_cases az : a = 0
  · have small := gap_large_exp20 (a := b) (by omega) hv cap
    have big := gap_any_small20 hu
    omega
  by_cases bz : b = 0
  · have small := gap_large_exp20 (a := a) (by omega) hu cap
    have big := gap_any_small20 hv
    omega
  have ua := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ a))
  have vb := Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ b))
  simp only [pow_one] at ua vb
  omega

private theorem gap_one_side20 {b v p t : Nat} (hb : b + 255 = t) (hv : 2 ^ b * v ≤ p)
    (gap : p + 2 ^ 32 ≤ 2 ^ 256) (hi : t ≤ 286) : v + 1 < 2 ^ (511 - t) := by
  have low : 2 ^ b < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
  apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ b)
  rw [← pow_add, show b + (511 - t) = 256 by omega, Nat.mul_add, Nat.mul_one]
  omega

private theorem mid_ceiling20 {a b u v p t : Nat} (h : a + b = t) (hu : 2 ^ a * u ≤ p)
    (hv : 2 ^ b * v ≤ p) (pu : 0 < u) (pv : 0 < v) (cap : p < 2 ^ 256)
    (gap : p + 2 ^ 32 ≤ 2 ^ 256) (hi : t ≤ 286) : u + v < 2 ^ (511 - t) := by
  obtain ⟨_, smallU⟩ := unscale20 pu (lt_of_le_of_lt hu cap)
  obtain ⟨_, smallV⟩ := unscale20 pv (lt_of_le_of_lt hv cap)
  by_cases ea : a = 255
  · have vs := gap_one_side20 (b := b) (by omega) hv gap hi
    rw [ea] at smallU; norm_num at smallU; omega
  by_cases eb : b = 255
  · have us := gap_one_side20 (b := a) (by omega) hu gap hi
    rw [eb] at smallV; norm_num at smallV; omega
  have ub := smallU.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 256 - a ≤ 510 - t))
  have vb := smallV.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 256 - b ≤ 510 - t))
  rw [show 511 - t = (510 - t) + 1 by omega, pow_succ]
  omega

theorem prime_gap_sum20 (x p t : Nat) (good : Bounds x p) (lo : 224 ≤ t) (hi : t ≤ 286) :
    (step^[t] (init x p)).u + (step^[t] (init x p)).v < 2 ^ (min 256 (511 - t)) := by
  let z := step^[t] (init x p)
  change z.u + z.v < 2 ^ (min 256 (511 - t))
  obtain ⟨a, b, total, hu, hv⟩ := capped_scales20 x p t (bound := p + 1) (by have := good.small; omega) (by omega)
  have xu : 2 ^ a * z.u ≤ p := Nat.le_of_lt_succ hu
  have xv : 2 ^ b * z.v ≤ p := Nat.le_of_lt_succ hv
  by_cases early : 256 ≤ 511 - t
  · rw [Nat.min_eq_left early]; exact early_ceiling20 total xu xv good.cap good.gap lo
  rw [Nat.min_eq_right (by omega)]
  have valid := iter_valid t (init x p) good.positive good.odd
  change 0 < z.v ∧ z.v % 2 = 1 ∧ z.u.gcd z.v = x.gcd p at valid
  by_cases empty : z.u = 0
  · have hg := valid.2.2
    rw [empty, Nat.gcd_zero_left] at hg
    rw [empty, hg.trans good.coprime, Nat.zero_add]
    exact Nat.one_lt_two_pow (by omega)
  exact mid_ceiling20 total xu xv (Nat.pos_of_ne_zero empty) valid.1 good.cap good.gap hi

private theorem sum_early20 (x p t : Nat) (hx : x < 2 ^ 256) (hp : p < 2 ^ 256) (ht : 1 ≤ t) :
    (step^[t] (init x p)).u + (step^[t] (init x p)).v ≤ 2 ^ 256 + 2 ^ 255 := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have h : (step^[k + 1] (init x p)).u + (step^[k + 1] (init x p)).v ≤ 2 ^ 256 + 2 ^ 256 / 2 :=
    LeaveBankEnvelope.after_first x p (2 ^ 256) hx.le hp.le k
  have e : (2 : Nat) ^ 256 / 2 = 2 ^ 255 := by norm_num
  rw [e] at h
  exact h

theorem terminal_fit_live20 (j : Fin 10) (x p : Nat) (good : Bounds x p) :
    TrueMiddle20.F j (step^[start20 j] (init x p)) < 2 ^ liveW20 (start20 j) := by
  have hg := geom20_facts j; dsimp only at hg
  have hx : x < 2 ^ 256 := lt_trans good.small good.cap
  have it : step^[20] (step^[start20 j] (init x p)) = step^[start20 j + 20] (init x p) := by
    rw [← Function.iterate_add_apply, Nat.add_comm]
  unfold liveW20 TrueMiddle20.F HighBankSum.total
  split_ifs with mid late
  · have fits : sbP20 (start20 j) ≤ min 256 (511 - (start20 j + 20)) := by omega
    rw [it, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel fits]
    exact prime_gap_sum20 x p _ good mid.1 mid.2
  · have fits : sbP20 (start20 j) ≤ 512 - (start20 j + 20) := by
      have h : ∀ k : Fin 10, sbP20 (start20 k) ≤ 512 - (start20 k + 20) := by decide
      exact h j
    rw [it, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel fits]
    exact scaled_sum_strict20 x p _ good (by omega)
  · have hlt : start20 j + 20 < 224 := by omega
    have fits : sbP20 (start20 j) ≤ min 257 (railP (start20 j + 20)) := by
      unfold railP; split_ifs <;> omega
    rw [it, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel fits]
    calc (step^[start20 j + 20] (init x p)).u + (step^[start20 j + 20] (init x p)).v
        ≤ 2 ^ 256 + 2 ^ 255 := sum_early20 x p _ hx good.cap (by omega)
      _ < 2 ^ 257 := by norm_num
      _ ≤ 2 ^ min 257 (railP (start20 j + 20)) :=
          Nat.pow_le_pow_right (by norm_num) (by unfold railP; split_ifs <;> omega)

theorem terminal_fit_rail20 (j : Fin 10) (x p : Nat) (good : Bounds x p) :
    TrueMiddle20.F j (step^[start20 j] (init x p)) < 2 ^ (railP (start20 j + 20) - (sbP20 (start20 j) + 1)) := by
  have hle : liveW20 (start20 j) ≤ railP (start20 j + 20) - (sbP20 (start20 j) + 1) := by
    have : ∀ k : Fin 10, liveW20 (start20 k) ≤ railP (start20 k + 20) - (sbP20 (start20 k) + 1) := by decide +kernel
    exact this j
  exact lt_of_lt_of_le (terminal_fit_live20 j x p good) (Nat.pow_le_pow_right (by decide) hle)

structure Numeric20 (j : Fin 10) (z : SkywalkNat.State) : Prop where
  small : Small20 (sbP20 (start20 j)) z
  odd : z.v % 2 = 1
  room : Shadow.high (sbP20 (start20 j)) 20 z + 1 < 2 ^ wpP20 (start20 j)
  nextFarSmall : Shadow7.SmallIfFar (nextSb20 (start20 j)) (nextLen20 j) (step^[20] z)
  fit : TrueMiddle20.F j z < 2 ^ liveW20 (start20 j)
  narrow : TrueMiddle20.F j z < 2 ^ (railP (start20 j + 20) - (sbP20 (start20 j) + 1))
  shortRoom : TrimHigh.selected (start20 j) = true →
    Shadow.high (sbP20 (start20 j)) 20 z + 1 < 2^(wpP20 (start20 j)-1)

theorem Numeric20.earlyRoom {j : Fin 10} {z : SkywalkNat.State} (h : Numeric20 j z) (active : start20 j < 225) :
    Shadow.high (sbP20 (start20 j)) 20 z + 1 < 2 ^ (wpP20 (start20 j) - 1) :=
  h.shortRoom (by simp [TrimHigh.selected, active])

theorem actualNumbers20 (j : Fin 10) (x p : Nat) (good : Bounds x p) :
    Numeric20 j (unsigned (start20 j) x p) := by
  have hg := geom20_facts j; dsimp only at hg
  have hx : x < 2 ^ 256 := lt_trans good.small good.cap
  have hgeo : wpP20 (start20 j) + (sbP20 (start20 j) + 20) = railP (start20 j) ∧
      (start20 j < 257 → 257 ≤ railP (start20 j)) ∧
      (257 ≤ start20 j → railP (start20 j) = 513 - start20 j) := by
    have : ∀ k : Fin 10, wpP20 (start20 k) + (sbP20 (start20 k) + 20) = railP (start20 k) ∧
        (start20 k < 257 → 257 ≤ railP (start20 k)) ∧
        (257 ≤ start20 k → railP (start20 k) = 513 - start20 k) := by decide +kernel
    exact this j
  have env := env_room20 (S := (step^[start20 j] (init x p)).u + (step^[start20 j] (init x p)).v)
    (e := sbP20 (start20 j) + 20) (W := wpP20 (start20 j)) (by
      by_cases hs : start20 j < 257
      · exact Or.inl ⟨by have := hgeo.2.1 hs; omega, by omega, sum_early20 x p _ hx good.cap (by omega)⟩
      · refine Or.inr ⟨by omega, ?_⟩
        rw [show wpP20 (start20 j) - 1 + (sbP20 (start20 j) + 20) = 512 - start20 j by
          have := hgeo.2.2 (by omega); omega]
        exact le_of_lt (scaled_sum_strict20 x p _ good (by omega)))
  have it : step^[20] (step^[start20 j] (init x p)) = step^[start20 j + 20] (init x p) := by
    rw [← Function.iterate_add_apply, Nat.add_comm]
  have hnext : Shadow7.SmallIfFar (nextSb20 (start20 j)) (nextLen20 j) (step^[20] (unsigned (start20 j) x p)) := by
    show Shadow7.SmallIfFar (nextSb20 (start20 j)) (nextLen20 j) (step^[20] (step^[start20 j] (init x p)))
    rw [it]
    unfold nextSb20 nextLen20
    by_cases hlt : j.val < 9
    · have hst : start20 j + 20 < 365 := by unfold start20; omega
      simp only [hlt, hst, ↓reduceIte]
      exact (inputs20 x p (start20 j + 20) hx good.cap (by omega)).1
    · have hst : ¬ (start20 j + 20 < 365) := by unfold start20; have := j.isLt; omega
      simp only [hlt, hst, ↓reduceIte]
      exact (Shadow7.Envelope.inputs x p (start20 j + 20) hx good.cap (by omega)).1
  exact ⟨inputs20 x p (start20 j) hx good.cap (by omega),
    (iter_valid (start20 j) (init x p) good.positive good.odd).2.1,
    env.1, hnext, terminal_fit_live20 j x p good, terminal_fit_rail20 j x p good,
    fun chosen => TrimHigh.headroom j ((TrimHigh.selected_eligible j).mp chosen) x p good⟩

end Envelope

/-! ### Section 2: `Inputs20`, `recordedParity20`, `recordedEvents20`, `admitted20` -/

def flags20 (z : SkywalkNat.State) (g0 s0 : Bool) : Bool × Bool :=
  SharedSigned.flags g0 s0 (SkywalkTrace.trace 20 (SkywalkRails.encode g0 s0 z.u z.v))

private theorem letters20_len (n : Nat) (z : SkywalkNat.State) : (letters n z).length = n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp [letters, ih]

private theorem raw_before_first20 (xs : List Nat) (i : Nat) (hi : i < xs.length) (early : i ≤ xs.idxOf 2) :
    decide (xs[i] = 2) = decide (i = xs.idxOf 2) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    by_cases hit : x = 2
    · subst x; simp at early; subst i; simp
    · cases i with
      | zero => simp [hit]
      | succ i =>
        simp [hit] at early ⊢
        simpa using ih i (by simpa using hi) early

private theorem raw_exchange20 (B small : Nat) (ready : guard 20 small ≤ B)
    (v : BasisState) (sw : Nat → Wire)
    (records : ∀ i : Fin 20, v (sw i) = decide ((letters 20 ⟨small, B⟩)[i.val]'(by rw [letters20_len]; exact i.isLt) = 2)) :
    ∀ i < 20, i ≤ wait 20 small → v (sw i) = decide (i = wait 20 small) := by
  intro i hi early
  have h := first_exchange 20 B small ready
  rw [← h] at early ⊢
  exact (records ⟨i, hi⟩).trans (raw_before_first20 _ _ (by simpa only [letters20_len] using hi) early)

theorem firstSwap20 (b : Nat) (z : SkywalkNat.State) (g s : Bool)
    (small : Small20 b z) (odd : z.v % 2 = 1) (hfar : Shadow.far b 20 z)
    (side : decide (2 ^ b ≤ z.u) = false) :
    let xs := SkywalkTrace.trace 20 (SkywalkRails.encode g s z.u z.v)
    ∀ i (hi : i < xs.length), i ≤ wait 20 z.u → xs[i].2 = decide (i = wait 20 z.u) := by
  let xs := SkywalkTrace.trace 20 (SkywalkRails.encode g s z.u z.v)
  let r := Shadow.reduced b 20 z
  have h := (rail20 b z (small.1 hfar) hfar).2 (Nat.lt_of_not_ge (of_decide_eq_false side))
  have eq : r = ⟨z.u, r.v⟩ := SkywalkNat.State.ext h.1 rfl
  have guard : guard 20 z.u ≤ r.v := h.1 ▸ h.2.2
  have tape := LeaveTraceHistory.swapLetters (Shadow.represented b 20 z (small.1 hfar) hfar).1 g s odd
  change xs.map Prod.snd = (letters 20 r).map _ at tape
  rw [eq] at tape
  let v : BasisState := fun q => (xs[q]?.getD (false, false)).2
  have raw := raw_exchange20 r.v z.u guard v id (by
    intro i
    have hi : i.val < xs.length := by simpa only [xs, SkywalkTrace.trace_length] using i.isLt
    have bit := congrArg (fun a : List Bool => a[i.val]?) tape
    have len := congrArg List.length tape
    simp only [List.length_map] at len
    have hi2 : i.val < (letters 20 ⟨z.u, r.v⟩).length := len ▸ hi
    simpa [v, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2] using bit)
  dsimp only
  intro i hi early
  have idx : i < 20 := by simpa only [xs, SkywalkTrace.trace_length] using hi
  have hraw := raw i idx early
  dsimp only [v, id_eq] at hraw
  rw [List.getElem?_eq_getElem hi, Option.getD_some] at hraw
  exact hraw

private theorem cells20_eq (j : Fin 10) (b : BasisState) :
    readCells (shape20 j) 0 20 (mappedBasis20 j b) =
      (List.range 20).map (fun k => (b (start20 j + 16 + k), b (swaps20 j k))) := by
  have hgeom : ∀ k : Fin 20,
      windowNet20 j (IntegerPacket.ports (shape20 j) k.val).a0 = start20 j + 16 + k.val ∧
      windowNet20 j (IntegerPacket.ports (shape20 j) k.val).history = swaps20 j k.val := by
    revert j; decide +kernel
  have aux : ∀ i n, i + n ≤ 20 → readCells (shape20 j) i n (mappedBasis20 j b) =
      (List.range' i n).map (fun k => (b (start20 j + 16 + k), b (swaps20 j k))) := by
    intro i n; induction n generalizing i with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      simp only [readCells, List.range'_succ, List.map_cons]
      have h0 := hgeom ⟨i, by omega⟩
      congr 1
      · change (b (windowNet20 j (IntegerPacket.ports (shape20 j) i).a0),
            b (windowNet20 j (IntegerPacket.ports (shape20 j) i).history)) = _
        rw [h0.1, h0.2]
      · exact ih (i + 1) (by omega)
  simpa [List.range_eq_range'] using aux 0 20 (by decide)

theorem recordedParity20 (j : Fin 10) (s : State) (z : SkywalkNat.State) (g sg : Bool)
    (small : Small20 (sbP20 (start20 j)) z) (odd : z.v % 2 = 1)
    (record : readCells (shape20 j) 0 20 (mappedBasis20 j s.basis) =
      SkywalkTrace.trace 20 (SkywalkRails.encode g sg z.u z.v)) :
    oddRead20 j s.basis = oddBits (letters 20 (TrueMiddle20.r j z)) := by
  have ports : oddRead20 j s.basis =
      (readCells (shape20 j) 0 20 (mappedBasis20 j s.basis)).map (fun p => !p.1) := by
    rw [cells20_eq j s.basis, List.map_map]; rfl
  rw [ports, record, ← true_records20 (sbP20 (start20 j)) z small.1 odd g sg]
  exact LeaveTraceLetters.parity _ _ _ _ (shadow_odd20 _ _ small.1 odd)

theorem recordedEvents20 (j : Fin 10) (s : State) (z : SkywalkNat.State) (g sg : Bool)
    (small : Small20 (sbP20 (start20 j)) z) (odd : z.v % 2 = 1)
    (record : readCells (shape20 j) 0 20 (mappedBasis20 j s.basis) =
      SkywalkTrace.trace 20 (SkywalkRails.encode g sg z.u z.v)) :
    let xs := SkywalkTrace.trace 20 (SkywalkRails.encode g sg z.u z.v)
    (events20 j).map (fun p => s.basis p.1) = (xs.take 10).map Prod.snd ∧
    (Selector20.right20 (actualMode20 (sbP20 (start20 j)) z) = true →
      ∀ i < 20, i ≤ Selector20.key20 (actualMode20 (sbP20 (start20 j)) z) →
        s.basis (swaps20 j i) = decide (i = Selector20.key20 (actualMode20 (sbP20 (start20 j)) z))) := by
  intro xs
  have tape : (List.range 20).map (fun i => s.basis (swaps20 j i)) = xs.map Prod.snd := by
    change _ = (SkywalkTrace.trace 20 _).map _
    rw [← record, cells20_eq j s.basis, List.map_map]; rfl
  constructor
  · have ten : (events20 j).map (fun p => s.basis p.1) =
        ((List.range 20).map (fun i => s.basis (swaps20 j i))).take 10 := by
      simp only [events20, List.map_map, Function.comp]
      rw [show List.range 20 = [0,1,2,3,4,5,6,7,8,9] ++ List.range' 10 10 by decide,
        List.map_append, List.take_left' (by simp)]
      rfl
    rw [ten, tape, List.map_take]
  · intro rightSide i hi early
    have hfar : Shadow.far (sbP20 (start20 j)) 20 z := by
      by_contra h
      simp [actualMode20, Selector20.right20, h] at rightSide
    have hside : decide (2 ^ sbP20 (start20 j) ≤ z.u) = false := by
      by_cases hu : 2 ^ sbP20 (start20 j) ≤ z.u
      · simp [actualMode20, Selector20.right20, hfar, hu] at rightSide
      · simp [hu]
    have hkey : Selector20.key20 (actualMode20 (sbP20 (start20 j)) z) = wait 20 z.u := by
      have hu : ¬ (2 ^ sbP20 (start20 j) ≤ z.u) := of_decide_eq_false hside
      simp only [actualMode20, hfar, hu, ↓reduceIte, Selector20.key20]
      omega
    have hlen : i < xs.length := by simpa only [xs, SkywalkTrace.trace_length] using hi
    have phys := congrArg (fun a : List Bool => a[i]?) tape
    have before := firstSwap20 (sbP20 (start20 j)) z g sg small odd hfar hside i hlen (hkey ▸ early)
    rw [hkey]
    exact Eq.trans (by simpa [List.getElem?_eq_getElem hlen, hi] using phys) before

/-- Margin-21 G2 flag: `side ⊕ (far ∧ rec₀)` read from the recorded first tick is exactly `far ∧ farKey20 = 0`. -/
theorem recordedFlag20 (j : Fin 10) (s : State) (z : SkywalkNat.State) (g sg : Bool)
    (small : Small20 (sbP20 (start20 j)) z) (odd : z.v % 2 = 1)
    (record : readCells (shape20 j) 0 20 (mappedBasis20 j s.basis) =
      SkywalkTrace.trace 20 (SkywalkRails.encode g sg z.u z.v))
    (farBit : s.basis (e0P20 (start20 j) + 3) = decide (Shadow.far (sbP20 (start20 j)) 20 z))
    (sideBit : s.basis (e0P20 (start20 j) + 4) =
      (decide (Shadow.far (sbP20 (start20 j)) 20 z) && decide (2 ^ sbP20 (start20 j) ≤ z.u))) :
    (s.basis (e0P20 (start20 j) + 4) ^^ (s.basis (e0P20 (start20 j) + 3) &&
      s.basis (OB5.sig (start20 j + 19) (start20 j + 1044)))) =
      decide (Shadow.far (sbP20 (start20 j)) 20 z ∧ farKey20 (sbP20 (start20 j)) z = 0) := by
  have tape : (List.range 20).map (fun i => s.basis (swaps20 j i)) =
      (SkywalkTrace.trace 20 (SkywalkRails.encode g sg z.u z.v)).map Prod.snd := by
    change _ = (SkywalkTrace.trace 20 _).map _
    rw [← record, cells20_eq j s.basis, List.map_map]; rfl
  have hlen : 0 < (SkywalkTrace.trace 20 (SkywalkRails.encode g sg z.u z.v)).length := by
    rw [SkywalkTrace.trace_length]; decide
  have phys := congrArg (fun a : List Bool => a[0]?) tape
  have b0 : s.basis (swaps20 j 0) = (SkywalkTrace.trace 20 (SkywalkRails.encode g sg z.u z.v))[0].2 := by
    simpa [List.getElem?_eq_getElem hlen] using phys
  have h0 : s.basis (OB5.sig (start20 j + 19) (start20 j + 1044)) =
      ((SkywalkTrace.trace 20 (SkywalkRails.encode g sg z.u z.v))[0]?.getD (false, false)).2 := by
    rw [List.getElem?_eq_getElem hlen, Option.getD_some]; exact b0
  rw [farBit, sideBit, h0]
  by_cases hfar : Shadow.far (sbP20 (start20 j)) 20 z
  · have e1 : decide (Shadow.far (sbP20 (start20 j)) 20 z) = true := decide_eq_true hfar
    have e2 : decide (Shadow.far (sbP20 (start20 j)) 20 z ∧ farKey20 (sbP20 (start20 j)) z = 0) =
        decide (farKey20 (sbP20 (start20 j)) z = 0) := by
      by_cases hk : farKey20 (sbP20 (start20 j)) z = 0 <;> simp [hfar, hk]
    rw [e1, e2, Bool.true_and, Bool.true_and]
    exact key0Flag20 (sbP20 (start20 j)) z g sg (small.1 hfar) odd hfar
  · have e1 : decide (Shadow.far (sbP20 (start20 j)) 20 z) = false := decide_eq_false hfar
    rw [e1]; simp [hfar]

structure Inputs20 (j : Fin 10) (s : State) (z : SkywalkNat.State) (g0 s0 : Bool) : Prop extends Numeric20 j z where
  ready : onRails20 j 20 (SkywalkRails.encode (flags20 z g0 s0).1 (flags20 z g0 s0).2
    (step^[20] (TrueMiddle20.r j z)).u (step^[20] (TrueMiddle20.r j z)).v) s.basis
  fresh : s.basis (e0P20 (start20 j) + 5) = false
  scratch : ∀ q ∈ 1556 :: 1557 :: 1558 :: fullC20, s.basis q = false
  temp : ∀ p ∈ longPairs20 j, s.basis p.2 = false
  clean : ∀ q ∈ carries20 j, s.basis q = false
  cPool : ∀ q : Nat, 1623 ≤ q → q < e0P20 (start20 j) → s.basis q = false
  padding : ∀ i : Nat, wpP20 (start20 j) ≤ i → i < wpP20 (start20 j) + 20 → s.basis (bankW20 (start20 j) i) = false
  bank : regValue (ys20 j) s.basis = if Shadow.far (sbP20 (start20 j)) 20 z then Shadow.high (sbP20 (start20 j)) 20 z else 0
  zero : ∀ q ∈ watched20 j, s.basis q = false
  far : s.basis (e0P20 (start20 j) + 3) = decide (Shadow.far (sbP20 (start20 j)) 20 z)
  side : s.basis (e0P20 (start20 j) + 4) =
    (decide (Shadow.far (sbP20 (start20 j)) 20 z) && decide (2 ^ sbP20 (start20 j) ≤ z.u))
  record : readCells (shape20 j) 0 20 (mappedBasis20 j s.basis) =
    SkywalkTrace.trace 20 (SkywalkRails.encode g0 s0 z.u z.v)
  top : s.basis (e0P20 (start20 j) - 1) = false
  top2 : s.basis (e0P20 (start20 j) - 2) = false
  parked : s.basis (b0P20 (start20 j) + 21) = false

theorem saved20_eq_ys20 : ∀ j : Fin 10, EnterJ20.saved j = ys20 j := by decide +kernel

theorem assemble20 (j : Fin 10) (s : State) (z : SkywalkNat.State) (g0 s0 : Bool)
    (numbers : Numeric20 j z)
    (rails : onRails20 j 20 (SkywalkTrace.next^[20] (SkywalkRails.encode g0 s0
      (TrueMiddle20.r j z).u (TrueMiddle20.r j z).v)) s.basis)
    (record : readCells (shape20 j) 0 20 (mappedBasis20 j s.basis) =
      SkywalkTrace.trace 20 (SkywalkRails.encode g0 s0 z.u z.v))
    (saved : regValue (ys20 j) s.basis =
        (if Shadow.far (sbP20 (start20 j)) 20 z then Shadow.high (sbP20 (start20 j)) 20 z else 0) ∧
      s.basis (e0P20 (start20 j) + 5) = false ∧
      s.basis (e0P20 (start20 j) + 3) = decide (Shadow.far (sbP20 (start20 j)) 20 z) ∧
      s.basis (e0P20 (start20 j) + 4) = decide (Shadow.far (sbP20 (start20 j)) 20 z ∧ 2 ^ sbP20 (start20 j) ≤ z.u))
    (flag6 : s.basis (e0P20 (start20 j) + 6) = false)
    (flag7 : s.basis (e0P20 (start20 j) + 7) = false)
    (tail : ∀ q ∈ tailTemps20 j, s.basis q = false)
    (top : s.basis (e0P20 (start20 j) - 1) = false)
    (top2 : s.basis (e0P20 (start20 j) - 2) = false)
    (parked : s.basis (b0P20 (start20 j) + 21) = false) :
    Inputs20 j s z g0 s0 := by
  have hg := geom20_facts j; dsimp only at hg
  have hready : onRails20 j 20 (SkywalkRails.encode (flags20 z g0 s0).1 (flags20 z g0 s0).2
      (step^[20] (TrueMiddle20.r j z)).u (step^[20] (TrueMiddle20.r j z)).v) s.basis :=
    (WideReference20.same_shadow20 (sbP20 (start20 j)) z numbers.small.1 numbers.odd g0 s0).1 ▸ rails
  have cl := native_carry20 j _ s hready top top2
  have htail : ∀ q : Nat, e0P20 (start20 j) + 10 ≤ q → q < e0P20 (start20 j) + 10 + (wpP20 (start20 j) - 1 - (e0P20 (start20 j) - 1603)) →
      s.basis q = false := fun q h1 h2 => tail q (by simp only [tailTemps20, List.mem_range'_1]; omega)
  refine ⟨numbers, hready, saved.2.1, ?_, ?_, ?_, ?_, ?_, saved.1, ?_, saved.2.2.1, ?_, record, top, top2, parked⟩
  · intro q hq
    simp only [fullC20, List.mem_cons, List.mem_map, List.mem_range] at hq
    rcases hq with rfl | rfl | rfl | ⟨i, hi, rfl⟩ <;> exact cl _ (by unfold Wire; omega) (by unfold Wire; omega)
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range] at hi
    exact cl _ (by dsimp only; unfold Wire; omega) (by dsimp only; unfold Wire; omega)
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rcases pool20_cases j i with ⟨h1, ep⟩ | ⟨h1, ep⟩
    · rw [ep]; exact cl _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)
    · rw [ep]; exact htail _ (by omega) (by omega)
  · intro q h1 h2; exact cl q (by unfold Wire; omega) (by unfold Wire; omega)
  · intro i h1 h2
    have hbc := bank20_cases j h2
    rcases hbc with ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, eb, hhi, _⟩
    · omega
    · omega
    · rw [eb]; exact cl _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)
  · intro q hq
    simp only [watched20, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1] at hq
    rcases hq with (rfl | rfl) | ⟨h1, h2⟩
    · exact flag6
    · exact flag7
    · exact cl q (by unfold Wire; omega) (by unfold Wire; omega)
  · rw [saved.2.2.2]; by_cases hf : Shadow.far (sbP20 (start20 j)) 20 z <;> simp [hf]

attribute [local irreducible] run SkywalkNat.step nextWindow20 nextUnwind20 enterP20 body20 withArchive20 in
theorem admitted20 (j : Fin 10) (d : Bool) (x p : Nat) (good : Bounds x p) (raw s : State) (m : List Bool)
    (domain : Domain (start20 j) x p raw) (G S : Bool)
    (cut : PackedCut (EnterJ20.lowerPairs j) (EnterJ20.upperPairs j) (EnterJ20.gate j) (EnterJ20.flagN j)
      (EnterJ20.flagF j) (EnterJ20.flagU j) (PortalValues.negative S (unsigned (start20 j) x p).u)
      (decide (Shadow.far (sbP20 (start20 j)) 20 (unsigned (start20 j) x p)))
      (decide (Shadow.far (sbP20 (start20 j)) 20 (unsigned (start20 j) x p) ∧
        2 ^ sbP20 (start20 j) ≤ (unsigned (start20 j) x p).u))
      (pullState (EnterJ20.pull j) raw) (eraseSites (EnterJ20.pending j) s))
    (input : SkywalkIntegerInput (EnterJ20.lay j)
      (SkywalkRails.encode G S (unsigned (start20 j) x p).u (unsigned (start20 j) x p).v).a
      (SkywalkRails.encode G S (unsigned (start20 j) x p).u (unsigned (start20 j) x p).v).b G raw.basis)
    (scratch : ∀ k : Fin 157, 23 ≤ k.val →
      let pre := run (enterP20 j) m s
      let tape := m.drop (measurementCount (enterP20 j))
      (run (packProg20 j d) (tape.drop (measurementCount (routed20 j 0 1))) (run (routed20 j 0 1) tape pre)).basis
        (prevRawPorts20 j k) = false)
    (past : SkywalkNat.State) (pg ps cross : Bool) (po : past.v % 2 = 1)
    (pm : PrevSmall20 j past) (prior : PrevPast20 j past pg ps cross s) :
    let out := run (nextWindow20 j d) m s
    Inputs20 j out (unsigned (start20 j) x p) G S ∧
    out.phase = s.phase ∧
    (∃ row < 63145, PrevRowTruth20 j past pg ps row ∧ Kept (prevCodePorts20 j) d row out ∧
      ∀ k : Fin 3, out.basis (e0P20 (start20 j) + 6 + k.val) = false) ∧
    (∀ q ∈ tailTemps20 j, out.basis q = false) ∧
    (∀ t, run (nextUnwind20 j d) t out = s) := by
  have hg := geom20_facts j; dsimp only at hg
  have numbers := actualNumbers20 j x p good
  have hist := WideReference20.pulled_history20 j domain
  have win := next_window20 j d raw s m (unsigned (start20 j) x p) G S numbers.odd numbers.small.1
    cut input hist scratch past pg ps cross po pm prior
  have hrec := real_receipt20 j d raw s m (unsigned (start20 j) x p) G S numbers.odd numbers.small.1
    cut input hist scratch past pg ps cross po pm prior
  let pre := run (enterP20 j) m s
  let tape := m.drop (measurementCount (enterP20 j))
  have runEq : run (nextWindow20 j d) m s = run (body20 j (withArchive20 j d)) tape pre := by
    simp only [nextWindow20, window20, run_append, run_take, pre, tape]
  have sv := saved_with_pending20 j d raw s (unsigned (start20 j) x p) G S m tape numbers.small.1 cut input
  have pk := parked_clean20 j d raw s (unsigned (start20 j) x p) G S m tape numbers.small.1 cut input
  let T := Shadow.reduced (sbP20 (start20 j)) 20 (unsigned (start20 j) x p)
  let Z := SkywalkRails.encode G S T.u T.v
  have to' : T.v % 2 = 1 := shadow_odd20 (sbP20 (start20 j)) _ numbers.small.1 numbers.odd
  have parity : (Z.a + Z.b) % 2 = 1 := SkywalkRails.encode_odd_sum G S _ _ (by omega)
  have ready0 := EnterJ20.ready_pending_at j raw s (unsigned (start20 j) x p) G S m numbers.small.1 cut input hist
  obtain ⟨_, row, limit, _, frame⟩ := admits20 j d s m tape (tape.drop (measurementCount (routed20 j 0 1)))
    Z parity ready0.2.1 scratch past pg ps cross po pm prior
  have final := archive_result20 j d row limit _ _ frame
  have tl := tail_clean20 j d x p raw s domain m tape _ _ _ cut row final
  have tp := top_clean20 j d x p raw s domain m tape _ _ _ cut row final (e0P20 (start20 j) - 1) (by unfold Wire; omega)
  have tp2 := top_clean20 j d x p raw s domain m tape _ _ _ cut row final (e0P20 (start20 j) - 2) (by unfold Wire; omega)
  obtain ⟨row', lim', truth', kept', flags'⟩ := hrec
  dsimp only
  refine ⟨?_, win.1, ⟨row', lim', truth', kept', flags'⟩, fun q hq => runEq ▸ tl q hq, win.2.2.2⟩
  apply assemble20 j _ (unsigned (start20 j) x p) G S numbers win.2.1 win.2.2.1
  · rw [runEq, ← saved20_eq_ys20 j]
    have eN : e0P20 (start20 j) + 5 = EnterJ20.flagN j := by unfold e0P20 EnterJ20.flagN EnterJ20.h20; omega
    have eF : e0P20 (start20 j) + 3 = EnterJ20.flagF j := by unfold e0P20 EnterJ20.flagF EnterJ20.h20; omega
    have eU : e0P20 (start20 j) + 4 = EnterJ20.flagU j := by unfold e0P20 EnterJ20.flagU EnterJ20.h20; omega
    rw [eN, eF, eU]; exact sv
  · simpa using flags' 0
  · simpa using flags' 1
  · intro q hq; rw [runEq]; exact tl q hq
  · rw [runEq]; exact tp
  · rw [runEq]; exact tp2
  · rw [runEq]
    have epk : b0P20 (start20 j) + 21 = EnterJ20.parked j := by unfold b0P20 EnterJ20.parked EnterJ20.h20; omega
    rw [epk]; exact pk

/-! ### Section 3: Archive Cut, Boundary Rails, Boundary Clean & Certified Cuts -/

private theorem reloc20_swaps_untouched (j : Fin 10) (k : Fin 20) :
    LeaveRelocation.source (movesP20 (start20 j)) (swaps20 j k.val) = swaps20 j k.val := by
  have hg := geom20_facts j; dsimp only at hg
  have tg := tail20_geom j; dsimp only at tg
  have hb := swaps20_bounds j k
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  have hbt2 : bTopP (start20 j + 20) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  have hge : nextWp20 (start20 j) ≤ bTopP (start20 j + 20) + 3 := by
    have : ∀ m : Fin 10, nextWp20 (start20 m) ≤ bTopP (start20 m + 20) + 3 := by decide +kernel
    exact this j
  apply LeaveRelocation.outside; intro p hp
  simp only [movesP20, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨i, hi, rfl⟩ | hfl
  · have hbc := bank20_cases j (i := lowsP20 (start20 j) + i) (by omega)
    constructor
    · rcases hbc with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
        (dsimp only; rw [eb]; rcases hb with ⟨_, _⟩ | ⟨_, _⟩ <;> (unfold Wire at *; omega))
    · dsimp only
      have hdst : bTopP (start20 j + 20) + 3 + i - nextWp20 (start20 j) ≤ 1043 := by omega
      rcases hb with ⟨_, _⟩ | ⟨_, _⟩ <;> (unfold Wire at *; omega)
  · have hne : nextE0_20 (start20 j) + 8 < e0P20 (start20 j) + 10 := by
      have : ∀ m : Fin 10, nextE0_20 (start20 m) + 8 < e0P20 (start20 m) + 10 := by decide +kernel
      exact this j
    rcases hfl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rcases hb with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by unfold Wire at *; omega, by unfold Wire at *; omega⟩)

attribute [local irreducible] run SkywalkNat.step barrel20 core20Prog fullProg20 beforeStore20 storeMapped20 leaveP20 in
theorem archiveCut20 (j : Fin 10) (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : Inputs20 j s z g0 s0) :
    PastFacts20 j (ArchiveJ20.rawPorts j) z g0 s0
      (HighBankSum.crossBit (TrueMiddle20.d j z)) (run (leaveP20 j) m s) := by
  have hg := geom20_facts j; dsimp only at hg
  have tg := tail20_geom j; dsimp only at tg
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  replace tg : id _ := tg
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  let u := flags20 z g0 s0
  let xs := SkywalkTrace.trace 20 (SkywalkRails.encode g0 s0 z.u z.v)
  have par := recordedParity20 j s z g0 s0 h.small h.odd h.record
  replace par : id _ := par
  have ev := recordedEvents20 j s z g0 s0 h.small h.odd h.record
  replace ev : id _ := ev
  have w := whole20_result j s m z u.1 u.2 h.small h.odd h.room h.toNumeric20.earlyRoom h.fit h.nextFarSmall h.ready
    h.fresh h.scratch h.temp h.clean h.cPool h.padding h.bank h.zero par h.far h.side ev.2
    xs (SkywalkTrace.trace_length _ _) (certifiedChain20 _ _ _ _ h.small h.odd)
    (firstSwap20 _ _ _ _ h.small h.odd) ev.1 (recordedFlag20 j s z g0 s0 h.small h.odd h.record h.far h.side)
  replace w : id _ := w
  have hcrt : ∀ k < 10, s.basis (poolW20 (start20 j) (22 + k)) = false := fun k hk => by
    have hp : poolW20 (start20 j) (22 + k) = 1625 + k := by unfold poolW20; rw [if_pos (by omega)]; unfold Wire; omega
    rw [hp]; exact h.cPool _ (by omega) (by omega)
  have hc := core20_result j s m z u.1 u.2 h.small h.odd h.room h.toNumeric20.earlyRoom h.fit h.ready
    h.fresh h.scratch h.temp h.clean (h.cPool 1623 (by decide) (by omega)) (h.cPool 1624 (by decide) (by omega)) hcrt
    h.padding h.bank h.zero par h.far h.side ev.2 (recordedFlag20 j s z g0 s0 h.small h.odd h.record h.far h.side)
  replace hc : id _ := hc
  have hbs := beforeStore20_result j s m z u.1 u.2 h.small h.odd h.room h.toNumeric20.earlyRoom h.fit h.nextFarSmall h.ready
    h.fresh h.scratch h.temp h.clean h.cPool h.padding h.bank h.zero par h.far h.side ev.2 (recordedFlag20 j s z g0 s0 h.small h.odd h.record h.far h.side)
  replace hbs : id _ := hbs
  have hprev : s.basis (start20 j + 35) = u.1 := by
    have hr := h.ready.2.2.1
    have hp : start20 j + 35 = windowNet20 j (IntegerPacket.ports (shape20 j) 20).previous := by
      have : ∀ k : Fin 10, start20 k + 35 = windowNet20 k (IntegerPacket.ports (shape20 k) 20).previous := by
        decide +kernel
      exact this j
    rw [hp]
    change mappedBasis20 j s.basis _ = _ at hr
    cases hu : (flags20 z g0 s0).1 <;> simpa only [u, hu, mappedBasis20, SkywalkRails.encode] using hr
  have hlc := lowClose20_result j s (run (beforeStore20 j) m s)
    (m.drop (measurementCount (beforeStore20 j))) u.1 (PortalValues.negative u.2 (step^[20] z).u)
    ((step^[20] z).u + (step^[20] z).v) ((step^[20] z).u - (PortalValues.negative u.2 (step^[20] z).u).toNat)
    hprev hbs.2.2.2.2.2.2.2.1 hbs.2.2.2.2.2.2.1 hbs.2.2.2.2.2.2.2.2.1
  replace hlc : id _ := hlc
  have hkept : physicalCells20 j (run (leaveP20 j) m s) = xs := by
    unfold physicalCells20
    rw [cells20_eq j, show xs = readCells (shape20 j) 0 20 (mappedBasis20 j s.basis) from h.record.symm, cells20_eq j]
    apply List.map_congr_left; intro k hk
    rw [List.mem_range] at hk
    have ha : (run (leaveP20 j) m s).basis (start20 j + 16 + k) = s.basis (start20 j + 16 + k) :=
      w.2.2.2.2.2.2.2.1 _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    have hb : (run (leaveP20 j) m s).basis (swaps20 j k) = s.basis (swaps20 j k) := by
      have hsw := swaps20_bounds j ⟨k, hk⟩; dsimp only at hsw
      have hwb := w.2.2.2.2.2.2.2.2.2.2 (swaps20 j k)
      rw [reloc20_swaps_untouched j ⟨k, hk⟩] at hwb
      have hne4 : swaps20 j k ≠ e0P20 (start20 j) + 4 := by rcases hsw with ⟨_, _⟩ | ⟨_, _⟩ <;> (unfold Wire at *; omega)
      rw [hwb, writeBit, Function.update_of_ne hne4]
      have hsm_eq : run (storeMapped20 j) m s =
          run (GateMirror.forward (leaveLowClose20 (start20 j))) (m.drop (measurementCount (beforeStore20 j)))
            (run (beforeStore20 j) m s) := by
        simp only [storeMapped20, run_append, run_take]
      rw [hsm_eq]
      have hnotLow : swaps20 j k ∉ RailPair.sites (low20 j) := by
        intro hm; obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hm
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range] at hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with e | e <;> rcases hsw with ⟨_, _⟩ | ⟨_, _⟩ <;> (unfold Wire at *; omega)
      have hnotHist : swaps20 j k ∉ history20 j := by
        intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
        rcases hsw with ⟨_, _⟩ | ⟨_, _⟩ <;> (unfold Wire at *; omega)
      have hnotSM : swaps20 j k ∉ smallM20 j := by
        intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
        rcases hsw with ⟨_, _⟩ | ⟨_, _⟩ <;> (unfold Wire at *; omega)
      have haway : HighBankBarrel.outside (bankW20 (start20 j)) (wpP20 (start20 j) + 20) (swaps20 j k) ∧
          (∀ r ∈ columnsP20 (start20 j), swaps20 j k ≠ r.shadow ∧ swaps20 j k ≠ r.tube) := by
        refine ⟨fun t ht e => ?_, fun r hr => ?_⟩
        · rcases bank20_cases j ht with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
            (rw [eb] at e; rcases hsw with ⟨_, _⟩ | ⟨_, _⟩ <;> (unfold Wire at *; omega))
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at ht
          rcases bank20_cases j (i := t) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
            (dsimp only; rw [eb]; rcases hsw with ⟨_, _⟩ | ⟨_, _⟩ <;> (unfold Wire at *; omega))
      rw [hlc.2.2.2 _ hnotLow hnotHist]
      rcases hsw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hbs.2.2.2.2.2.2.2.2.2.1 _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega),
          hbs.2.2.2.2.2.2.2.2.2.2 _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) hnotSM,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)
            (by unfold Wire at *; omega) haway.1 haway.2 (by unfold Wire at *; omega)]
        exact entry20_keep j _ (by unfold Wire at *; omega) s m
      · rw [hbs.2.2.2.2.2.2.2.2.2.1 _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega),
          hbs.2.2.2.2.2.2.2.2.2.2 _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) hnotSM,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)
            (by unfold Wire at *; omega) haway.1 haway.2 (by unfold Wire at *; omega)]
        exact entry20_keep j _ (by unfold Wire at *; omega) s m
    exact Prod.ext ha hb
  have hp20 : ArchiveJ20.rawPorts j 20 = nextE0_20 (start20 j) + 6 := by
    have : ∀ r : Fin 10, ArchiveJ20.rawPorts r 20 = nextE0_20 (start20 r) + 6 := by decide +kernel
    exact this j
  have hp21 : ArchiveJ20.rawPorts j 21 = nextE0_20 (start20 j) + 7 := by
    have : ∀ r : Fin 10, ArchiveJ20.rawPorts r 21 = nextE0_20 (start20 r) + 7 := by decide +kernel
    exact this j
  have hp22 : ArchiveJ20.rawPorts j 22 = nextE0_20 (start20 j) + 8 := by
    have : ∀ r : Fin 10, ArchiveJ20.rawPorts r 22 = nextE0_20 (start20 r) + 8 := by decide +kernel
    exact this j
  refine ⟨hkept, ?_, ?_, ?_⟩
  · rw [hp20]; exact w.2.2.2.2.1
  · rw [hp21, hkept, w.2.2.2.2.2.1]
    by_cases hf : Shadow.far (sbP20 (start20 j)) 20 z
    · rw [orient20 _ _ h.small hf]
    · simp [hf]
  · rw [hp22]; exact w.2.2.2.2.2.2.1

end ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
end

section

/-!
# 20-Tick Shadow Leave Boundary Rails, Boundary Clean, Released Origin & Frame History (`Shadow7Wide20CutB3`)

Proves the boundary semantics for all 9 twenty-tick leave blocks (`j : Fin 10`, `s = 165, 185, ..., 325`):
1. `wide20`, `short20`, `highZero20`, `boundaryRails20`: low and high rails after `leaveP20 j` match
   the stock reference `origin (start20 j) (prevLen20 j) 20 raw history`.
2. `reloc20_chain_geo`, `src20_chain`, `src20_top`, `src20_flags_back`, `src20_out`: closed-form
   relocation inverse for the 20-stride `movesP20 (start20 j)` chain.
3. `zeros20`, `boundaryClean20`: every retired scratch/B-top wire in `zeros20 j` is `false` after `leaveP20 j`.
4. `releasedSite20`, `leftovers20`, `releasedOrigin20`, `releasedActual20`, `frameHistory20`:
   all released and leftover sites agree with `origin (start20 j) (prevLen20 j) 20 raw history`.
-/

namespace ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.Shadow
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairPacket.ArchivePortAction
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow20.WideReference20
open ECDSAAdd.Entrant.StairPacket.Shadow20.NativeJ20
open SkywalkNat IntegerHigh

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ### Section 1: Wide/Short Words, `highZero20`, and `boundaryRails20` -/

def L20 (j : Fin 10) : SkywalkIntegerLayout :=
  W.compactSkywalkTickLayout base (start20 j + 20)

def shortL20 (j : Fin 10) : SkywalkIntegerLayout :=
  IntegerPacket.ports (shape20 j) 20

theorem wideMapping20 (j : Fin 10) (i : Nat) (hi : i < railP (start20 j + 20)) :
    (L20 j).a.getD i 0 = OB5.sig (start20 j + 19) (start20 j + 36 + i) ∧
    (L20 j).b.getD i 0 = OB5.sig (start20 j + 19) (786 + i) := by
  have hg := geom20_facts j; dsimp only at hg
  have hw := width20 j
  have r : railP (start20 j + 20) ≤ 258 := by unfold railP; split_ifs <;> omega
  have hi' : i < W.compactSkywalkTickPreWidth (start20 j + 20) := by omega
  rw [L20, W.compactSkywalkTick_a base (start20 j + 20) (by omega),
    W.compactSkywalkTick_b base (start20 j + 20) (by omega),
    W.wireBlock_getD base (start20 j + 20) _ i hi', W.wireBlock_getD base 770 _ i hi']
  unfold OB5.sig base
  constructor
  · rw [if_neg (by unfold Wire; omega)]; unfold Wire; omega
  · rw [if_neg (by unfold Wire; omega)]; unfold Wire; omega

theorem shortMapping20 (j : Fin 10) (i : Nat) (hi : i < sbP20 (start20 j)) :
    windowNet20 j ((shortL20 j).a.getD i 0) = start20 j + 36 + i ∧
    windowNet20 j ((shortL20 j).b.getD i 0) = 786 + i := by
  have hg := geom20_facts j; dsimp only at hg
  have hm : i < smallBits20 j + 20 + 1 := by unfold smallBits20; omega
  have ga : (shortL20 j).a.getD i 0 = start20 j + 36 + i := by
    show ((start20 j + 20 + 16) :: (List.range' (start20 j + 20 + 16 + 1) (smallBits20 j + 20) ++
      [start20 j + 20 + 16 + (smallBits20 j + 20 + 1)])).getD i 0 = _
    rcases i with _ | i
    · simp only [List.getD_cons_zero]
    · have hlen : i < (List.range' (start20 j + 20 + 16 + 1) (smallBits20 j + 20)).length := by
        rw [List.length_range']; unfold smallBits20; omega
      rw [List.getD_cons_succ, List.getD_append _ _ _ _ hlen, List.getD_eq_getElem?_getD,
        List.getElem?_range' (by unfold smallBits20; omega), Option.getD_some]
      omega
  have gb : (shortL20 j).b.getD i 0 = 786 + i := by
    show (786 :: (List.range' 787 (smallBits20 j + 20) ++ [786 + (smallBits20 j + 20 + 1)])).getD i 0 = _
    rcases i with _ | i
    · simp only [List.getD_cons_zero]
    · have hlen : i < (List.range' 787 (smallBits20 j + 20)).length := by
        rw [List.length_range']; unfold smallBits20; omega
      rw [List.getD_cons_succ, List.getD_append _ _ _ _ hlen, List.getD_eq_getElem?_getD,
        List.getElem?_range' (by unfold smallBits20; omega), Option.getD_some]
      omega
  rw [ga, gb]
  unfold windowNet20 OB5.sig
  constructor
  · rw [if_neg (by unfold Wire; omega)]
  · rw [if_neg (by unfold Wire; omega)]

theorem wide20 (j : Fin 10) (a : SkywalkNat.State) (G sg : Bool) (raw : State)
    (input : SkywalkIntegerInput (L20 j) (SkywalkRails.encode G sg a.u a.v).a (SkywalkRails.encode G sg a.u a.v).b G raw.basis)
    (i : Fin (railP (start20 j + 20))) :
    let o := pullState (OB5.sig (start20 j + 19)) raw
    let e := PortalValues.negative sg a.u
    let pos := (a.u + a.v).testBit i.val
    let neg := (a.u - e.toNat).testBit i.val ^^ e
    o.basis (start20 j + 36 + i.val) = (if G then neg else pos) ∧ o.basis (786 + i.val) = (if G then pos else neg) := by
  have hg := geom20_facts j; dsimp only at hg
  have hw := width20 j
  have maxA : railP (start20 j + 20) ≤ (L20 j).a.length := by
    rw [L20, W.compactSkywalkTick_a base (start20 j + 20) (by omega), wireBlock_length]; omega
  have maxB : railP (start20 j + 20) ≤ (L20 j).b.length := by
    rw [L20, W.compactSkywalkTick_b base (start20 j + 20) (by omega), wireBlock_length]; omega
  have h := LeaveSignedCoordinates.pair (L20 j) G sg a.u a.v i.val raw.basis input.1 input.2.1 input.2.2.1
    (Nat.lt_of_lt_of_le i.isLt maxA) (Nat.lt_of_lt_of_le i.isLt maxB)
  rw [(wideMapping20 j i.val i.isLt).1, (wideMapping20 j i.val i.isLt).2] at h
  exact h

theorem short20 (j : Fin 10) (a : SkywalkNat.State) (G sg : Bool) (s : State)
    (ready : onRails20 j 20 (SkywalkRails.encode G sg a.u a.v) s.basis) (i : Fin (sbP20 (start20 j))) :
    let e := PortalValues.negative sg a.u
    let pos := (a.u + a.v).testBit i.val
    let neg := (a.u - e.toNat).testBit i.val ^^ e
    s.basis (start20 j + 36 + i.val) = (if G then neg else pos) ∧ s.basis (786 + i.val) = (if G then pos else neg) := by
  have hg := geom20_facts j; dsimp only at hg
  have maxA : sbP20 (start20 j) ≤ (shortL20 j).a.length := by
    show sbP20 (start20 j) ≤ ((start20 j + 20 + 16) :: (List.range' (start20 j + 20 + 16 + 1) (smallBits20 j + 20) ++
      [start20 j + 20 + 16 + (smallBits20 j + 20 + 1)])).length
    simp only [List.length_cons, List.length_append, List.length_range', List.length_singleton]
    unfold smallBits20; omega
  have maxB : sbP20 (start20 j) ≤ (shortL20 j).b.length := by
    show sbP20 (start20 j) ≤ (786 :: (List.range' 787 (smallBits20 j + 20) ++ [786 + (smallBits20 j + 20 + 1)])).length
    simp only [List.length_cons, List.length_append, List.length_range', List.length_singleton]
    unfold smallBits20; omega
  have prev : mappedBasis20 j s.basis (shortL20 j).previous = G := by cases G <;> exact ready.2.2.1
  have h := LeaveSignedCoordinates.pair (shortL20 j) G sg a.u a.v i.val (mappedBasis20 j s.basis) ready.1 ready.2.1 prev
    (Nat.lt_of_lt_of_le i.isLt maxA) (Nat.lt_of_lt_of_le i.isLt maxB)
  unfold mappedBasis20 at h; dsimp only at h
  rw [(shortMapping20 j i.val i.isLt).1, (shortMapping20 j i.val i.isLt).2] at h
  exact h

/-- `LeaveSignedCoordinates.sharedDigit` for a congruence mod `2^b` (margin 21: `retainedLow21_shadow7`). -/
private theorem sharedDigitLow20 (x y b i : Nat) (modEq : x % 2 ^ b = y % 2 ^ b) (hi : i < b) :
    x.testBit i = y.testBit i := by
  have h := congrArg (Nat.testBit · i) modEq
  simpa only [Nat.testBit_mod_two_pow, decide_eq_true_eq.mpr hi, Bool.true_and] using h

attribute [local irreducible] run SkywalkNat.step barrel20 core20Prog fullProg20 beforeStore20 storeMapped20 leaveP20 in
theorem highZero20 (j : Fin 10) (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : Inputs20 j s z g0 s0)
    (top : ∀ q : Nat, a0P20 (start20 j) + 21 ≤ q → q ≤ start20 j + 35 + railP (start20 j + 20) → s.basis q = false) :
    ∀ i : Fin (nextWp20 (start20 j) - 2),
      (run (leaveP20 j) m s).basis (a0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val) = false := by
  have hg := geom20_facts j; dsimp only at hg
  have tg := tail20_geom j; dsimp only at tg
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  replace tg : id _ := tg
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  let u := flags20 z g0 s0
  let xs := SkywalkTrace.trace 20 (SkywalkRails.encode g0 s0 z.u z.v)
  have par := recordedParity20 j s z g0 s0 h.small h.odd h.record
  replace par : id _ := par
  have ev := recordedEvents20 j s z g0 s0 h.small h.odd h.record
  replace ev : id _ := ev
  have w := whole20_result j s m z u.1 u.2 h.small h.odd h.room h.toNumeric20.earlyRoom h.fit h.nextFarSmall h.ready
    h.fresh h.scratch h.temp h.clean h.cPool h.padding h.bank h.zero par h.far h.side ev.2
    xs (SkywalkTrace.trace_length _ _) (certifiedChain20 _ _ _ _ h.small h.odd)
    (firstSwap20 _ _ _ _ h.small h.odd) ev.1 (recordedFlag20 j s z g0 s0 h.small h.odd h.record h.far h.side)
  replace w : id _ := w
  have hcrt : ∀ k < 10, s.basis (poolW20 (start20 j) (22 + k)) = false := fun k hk => by
    have hp : poolW20 (start20 j) (22 + k) = 1625 + k := by unfold poolW20; rw [if_pos (by omega)]; unfold Wire; omega
    rw [hp]; exact h.cPool _ (by omega) (by omega)
  have hc := core20_result j s m z u.1 u.2 h.small h.odd h.room h.toNumeric20.earlyRoom h.fit h.ready
    h.fresh h.scratch h.temp h.clean (h.cPool 1623 (by decide) (by omega)) (h.cPool 1624 (by decide) (by omega)) hcrt
    h.padding h.bank h.zero par h.far h.side ev.2 (recordedFlag20 j s z g0 s0 h.small h.odd h.record h.far h.side)
  replace hc : id _ := hc
  have hbs := beforeStore20_result j s m z u.1 u.2 h.small h.odd h.room h.toNumeric20.earlyRoom h.fit h.nextFarSmall h.ready
    h.fresh h.scratch h.temp h.clean h.cPool h.padding h.bank h.zero par h.far h.side ev.2 (recordedFlag20 j s z g0 s0 h.small h.odd h.record h.far h.side)
  replace hbs : id _ := hbs
  have hprev : s.basis (start20 j + 35) = u.1 := by
    have hr := h.ready.2.2.1
    have hp : start20 j + 35 = windowNet20 j (IntegerPacket.ports (shape20 j) 20).previous := by
      have : ∀ k : Fin 10, start20 k + 35 = windowNet20 k (IntegerPacket.ports (shape20 k) 20).previous := by
        decide +kernel
      exact this j
    rw [hp]; change mappedBasis20 j s.basis _ = _ at hr
    cases hu : (flags20 z g0 s0).1 <;> simpa only [u, hu, mappedBasis20, SkywalkRails.encode] using hr
  have hlc := lowClose20_result j s (run (beforeStore20 j) m s)
    (m.drop (measurementCount (beforeStore20 j))) u.1 (PortalValues.negative u.2 (step^[20] z).u)
    ((step^[20] z).u + (step^[20] z).v) ((step^[20] z).u - (PortalValues.negative u.2 (step^[20] z).u).toNat)
    hprev hbs.2.2.2.2.2.2.2.1 hbs.2.2.2.2.2.2.1 hbs.2.2.2.2.2.2.2.2.1
  replace hlc : id _ := hlc
  intro i
  have hi := i.isLt
  by_cases h22 : lowsP20 (start20 j) + i.val < 22
  · have hwb := w.2.2.2.2.2.2.2.2.2.2 (a0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val)
    rw [(reloc20_upper j i).2, writeBit, Function.update_of_ne (by unfold Wire; omega)] at hwb
    rw [hwb, show run (storeMapped20 j) m s =
        run (GateMirror.forward (leaveLowClose20 (start20 j))) (m.drop (measurementCount (beforeStore20 j)))
          (run (beforeStore20 j) m s) by simp only [storeMapped20, run_append, run_take]]
    have hnotLow : (a0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val : Wire) ∉ RailPair.sites (low20 j) := by
      intro hm; obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hm
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range] at hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with e | e <;> (unfold Wire at *; omega)
    have hnotHist : (a0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val : Wire) ∉ history20 j := by
      intro hm; obtain ⟨k, hk, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hk; unfold Wire at *; omega
    have hnotSM : (a0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val : Wire) ∉ smallM20 j := by
      intro hm; obtain ⟨k, hk, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hk; unfold Wire at *; omega
    rw [hlc.2.2.2 _ hnotLow hnotHist,
      hbs.2.2.2.2.2.2.2.2.2.1 _ (by unfold Wire; omega) (by unfold Wire; omega) (by unfold Wire; omega),
      hbs.2.2.2.2.2.2.2.2.2.2 _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) hnotSM]
    have hfr : ((columnsP20 (start20 j))[lowsP20 (start20 j) + i.val]'(by simp [columnsP20]; exact h22)).free =
        a0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val := by
      simp only [columnsP20, List.getElem_map, List.getElem_range, HighBankJoin.Column.free, decide_eq_true_eq]
      rw [if_neg (by omega)]; unfold Wire; omega
    have hcf := hc.2.2.1 ⟨lowsP20 (start20 j) + i.val, h22⟩
    dsimp only at hcf
    rw [hfr] at hcf; exact hcf
  · have hout : ¬ leaveBox20 (start20 j) (a0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val) := by
      unfold leaveBox20; unfold Wire; (have tg' := tg; dsimp only [id] at tg'; omega)
    rw [leave20_keeps j _ hout m s]
    exact top _ (by omega) (by (have tg' := tg; dsimp only [id] at tg'; omega))

attribute [local irreducible] run SkywalkNat.step leaveP20 in
theorem boundaryRails20 (j : Fin 10) (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : Inputs20 j s z g0 s0)
    (top : ∀ q : Nat, a0P20 (start20 j) + 21 ≤ q → q ≤ start20 j + 35 + railP (start20 j + 20) → s.basis q = false)
    (raw : State)
    (input : let a := step^[20] z; let u := flags20 z g0 s0
      SkywalkIntegerInput (L20 j) (SkywalkRails.encode u.1 u.2 a.u a.v).a
        (SkywalkRails.encode u.1 u.2 a.u a.v).b u.1 raw.basis) :
    let o := pullState (OB5.sig (start20 j + 19)) raw
    let out := run (leaveP20 j) m s
    (∀ i : Fin (sbP20 (start20 j) + lowsP20 (start20 j)),
      out.basis (start20 j + 36 + i.val) = o.basis (start20 j + 36 + i.val) ∧
      out.basis (786 + i.val) = o.basis (786 + i.val)) ∧
    ∀ i : Fin (nextWp20 (start20 j) - 2),
      out.basis (a0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val) = false ∧
      out.basis (b0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val) =
        (if o.basis (start20 j + 35) then o.basis (b0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val)
         else o.basis (a0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val)) := by
  have hg := geom20_facts j; dsimp only at hg
  have tg := tail20_geom j; dsimp only at tg
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  replace tg : id _ := tg
  let a := step^[20] z
  let r20 := step^[20] (TrueMiddle20.r j z)
  let u := flags20 z g0 s0
  let xs := SkywalkTrace.trace 20 (SkywalkRails.encode g0 s0 z.u z.v)
  let o := pullState (OB5.sig (start20 j + 19)) raw
  have par := recordedParity20 j s z g0 s0 h.small h.odd h.record
  replace par : id _ := par
  have ev := recordedEvents20 j s z g0 s0 h.small h.odd h.record
  replace ev : id _ := ev
  have w := whole20_result j s m z u.1 u.2 h.small h.odd h.room h.toNumeric20.earlyRoom h.fit h.nextFarSmall h.ready
    h.fresh h.scratch h.temp h.clean h.cPool h.padding h.bank h.zero par h.far h.side ev.2
    xs (SkywalkTrace.trace_length _ _) (certifiedChain20 _ _ _ _ h.small h.odd)
    (firstSwap20 _ _ _ _ h.small h.odd) ev.1 (recordedFlag20 j s z g0 s0 h.small h.odd h.record h.far h.side)
  replace w : id _ := w
  have hz := highZero20 j s m z g0 s0 h top
  have orient : o.basis (start20 j + 35) = u.1 := by
    have geo : (L20 j).previous = OB5.sig (start20 j + 19) (start20 j + 35) := by
      show base (skywalkPoolPreviousId (start20 j + 20)) = _
      unfold skywalkPoolPreviousId base OB5.sig
      rw [if_neg (by omega), if_neg (by unfold Wire; omega)]; unfold Wire; omega
    change raw.basis (OB5.sig (start20 j + 19) (start20 j + 35)) = u.1
    rw [← geo]; exact input.2.2.1
  have law := retainedLow21_shadow7 (sbP20 (start20 j)) z h.small.1 u.2
  dsimp only
  constructor
  · intro i
    have fit : i.val < railP (start20 j + 20) := by have := i.isLt; (have tg' := tg; dsimp only [id] at tg'; omega)
    have ref := wide20 j a u.1 u.2 raw input ⟨i.val, fit⟩
    by_cases low : i.val < sbP20 (start20 j)
    · have hw := short20 j r20 u.1 u.2 s h.ready ⟨i.val, low⟩
      have u1 : (run (leaveP20 j) m s).basis (start20 j + 36 + i.val) = s.basis (start20 j + 36 + i.val) :=
        leave20_keeps j _ (by unfold leaveBox20; unfold Wire; omega) m s
      have u2 : (run (leaveP20 j) m s).basis (786 + i.val) = s.basis (786 + i.val) :=
        leave20_keeps j _ (by unfold leaveBox20; unfold Wire; omega) m s
      have spos := sharedDigitLow20 _ _ (sbP20 (start20 j)) i.val law.2.1 low
      have smag := sharedDigitLow20 _ _ (sbP20 (start20 j)) i.val law.2.2 low
      dsimp only at ref hw
      rw [law.1, spos, smag] at ref
      exact ⟨u1.trans (hw.1.trans ref.1.symm), u2.trans (hw.2.trans ref.2.symm)⟩
    · have hk : i.val - sbP20 (start20 j) < lowsP20 (start20 j) := by have := i.isLt; omega
      have vals := w.2.2.2.2.2.2.2.2.1 ⟨i.val - sbP20 (start20 j), hk⟩
      dsimp only at ref vals
      rw [show sbP20 (start20 j) + (i.val - sbP20 (start20 j)) = i.val by omega,
        show a0P20 (start20 j) - 1 + (i.val - sbP20 (start20 j)) = start20 j + 36 + i.val by omega,
        show b0P20 (start20 j) - 1 + (i.val - sbP20 (start20 j)) = 786 + i.val by omega] at vals
      exact ⟨vals.1.trans ref.1.symm, vals.2.trans ref.2.symm⟩
  · intro i
    have hi := i.isLt
    have ref := wide20 j a u.1 u.2 raw input ⟨sbP20 (start20 j) + lowsP20 (start20 j) + i.val, by (have tg' := tg; dsimp only [id] at tg'; omega)⟩
    dsimp only at ref
    rw [show start20 j + 36 + (sbP20 (start20 j) + lowsP20 (start20 j) + i.val) =
          a0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val by omega,
      show 786 + (sbP20 (start20 j) + lowsP20 (start20 j) + i.val) =
          b0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val by omega] at ref
    refine ⟨hz i, ?_⟩
    rw [orient, w.2.2.2.2.2.2.2.2.2.1 i]
    cases hu : u.1 <;> rw [hu] at ref <;>
      simpa only [Bool.false_eq_true, ite_false, ite_true] using (by first | exact ref.1.symm | exact ref.2.symm)

/-! ### Section 2: Symbolic 20-Stride Relocation Inverse & `boundaryClean20` -/

private def bankPair20 (s i : Nat) : Wire × Wire :=
  (bankW20 s (lowsP20 s + i), bTopP (s + 20) + 3 + i - nextWp20 s)

private def flagPairs20 (s : Nat) : List (Wire × Wire) :=
  [(1557, nextE0_20 s + 3), (1558, nextE0_20 s + 4),
   (e0P20 s + 5, nextE0_20 s + 5), (e0P20 s + 3, nextE0_20 s + 6),
   (e0P20 s + 7, nextE0_20 s + 7), (e0P20 s + 6, nextE0_20 s + 8)]

private theorem moves20_split (s : Nat) :
    movesP20 s = (List.range (nextWp20 s - 2)).map (bankPair20 s) ++ flagPairs20 s := rfl

private theorem flip20_fst {a b : Wire} : LeaveRelocation.flip a b a = b := by
  simp [LeaveRelocation.flip]

private theorem flip20_snd {a b : Wire} (h : a ≠ b) : LeaveRelocation.flip a b b = a := by
  simp [LeaveRelocation.flip, Ne.symm h]

private theorem flip20_ne {a b q : Wire} (h1 : q ≠ a) (h2 : q ≠ b) : LeaveRelocation.flip a b q = q := by
  simp [LeaveRelocation.flip, h1, h2]

private theorem src20_succ (f : Nat → Wire × Wire) (i : Nat) (q : Wire) :
    LeaveRelocation.source ((List.range (i + 1)).map f) q =
      LeaveRelocation.source ((List.range i).map f) (LeaveRelocation.flip (f i).1 (f i).2 q) := by
  rw [List.range_succ, List.map_append, List.map_singleton, LeaveRelocation.append]; rfl

private theorem src20_untouched (f : Nat → Wire × Wire) (n : Nat) (q : Wire)
    (h : ∀ k < n, q ≠ (f k).1 ∧ q ≠ (f k).2) :
    LeaveRelocation.source ((List.range n).map f) q = q := by
  apply LeaveRelocation.outside; intro p hp
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range] at hk; exact h k hk

private theorem src20_above (f : Nat → Wire × Wire) (i : Nat) (q : Wire) (n : Nat) (hi : i ≤ n)
    (h : ∀ k, i ≤ k → k < n → q ≠ (f k).1 ∧ q ≠ (f k).2) :
    LeaveRelocation.source ((List.range n).map f) q = LeaveRelocation.source ((List.range i).map f) q := by
  have sp : List.range n = List.range i ++ List.range' i (n - i) := by
    rw [List.range_eq_range', List.range_eq_range']
    conv_lhs => rw [show n = i + (n - i) by omega]
    rw [← List.range'_append_1, Nat.zero_add]
  rw [sp, List.map_append, LeaveRelocation.append]
  congr 1; apply LeaveRelocation.outside; intro p hp
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range'_1] at hk; exact h k hk.1 (by omega)

private theorem chain20_geo (j : Fin 10) :
    let s := start20 j
    let D0 := b0P20 s + lowsP20 s - 1
    let n := nextWp20 s - 2
    let m := wpP20 s - lowsP20 s
    (∀ i, (bankPair20 s i).2 = D0 + i) ∧
    (∀ i, i < m → (bankPair20 s i).1 = D0 + 20 + i) ∧
    (∀ i, m ≤ i → (bankPair20 s i).1 = 1603 + i - m) ∧
    m ≤ n ∧ n ≤ m + 20 ∧ 20 ≤ n ∧
    D0 + 19 + m = bTopP s ∧ D0 + n = bTopP (s + 20) + 1 ∧
    bTopP s ≤ 1043 ∧ bTopP (s + 20) ≤ bTopP s ∧
    1623 ≤ nextE0_20 s ∧ nextE0_20 s + 8 < e0P20 s ∧
    e0P20 s ≤ nextE0_20 s + 15 ∧
    lowsP20 s + 3 ≤ wpP20 s ∧ bTopP s + 1 - wpP20 s = b0P20 s + 19 := by
  have hg := geom20_facts j; dsimp only at hg
  have tg := tail20_geom j; dsimp only at tg
  have hnum : ∀ k : Fin 10,
      let s := start20 k
      let D0 := b0P20 s + lowsP20 s - 1
      let n := nextWp20 s - 2
      let m := wpP20 s - lowsP20 s
      m ≤ n ∧ n ≤ m + 20 ∧ 20 ≤ n ∧
      D0 + 19 + m = bTopP s ∧ D0 + n = bTopP (s + 20) + 1 ∧
      bTopP s ≤ 1043 ∧ bTopP (s + 20) ≤ bTopP s ∧
      1623 ≤ nextE0_20 s ∧ nextE0_20 s + 8 < e0P20 s ∧
      e0P20 s ≤ nextE0_20 s + 15 ∧
      lowsP20 s + 3 ≤ wpP20 s ∧ bTopP s + 1 - wpP20 s = b0P20 s + 19 ∧
      nextWp20 s ≤ bTopP (s + 20) + 3 := by decide +kernel
  have hn := hnum j; dsimp only at hn
  refine ⟨fun i => ?_, fun i hi => ?_, fun i hi => ?_,
    hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1, hn.2.2.2.2.2.2.1,
    hn.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.2.2.1,
    hn.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · unfold bankPair20; dsimp only; unfold Wire; omega
  · unfold bankPair20 bankW20; dsimp only
    rw [if_neg (by omega), if_pos (by omega)]; unfold Wire; omega
  · unfold bankPair20 bankW20; dsimp only
    rw [if_neg (by omega), if_neg (by omega)]; unfold Wire; omega

private theorem src20_chain (j : Fin 10) :
    ∀ i, i < nextWp20 (start20 j) - 2 →
      LeaveRelocation.source ((List.range i).map (bankPair20 (start20 j))) (b0P20 (start20 j) + lowsP20 (start20 j) - 1 + i) =
        b0P20 (start20 j) + lowsP20 (start20 j) - 1 + i % 20 := by
  obtain ⟨hd, hB, hP, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := chain20_geo j
  have ab (k : Nat) :
      ((bankPair20 (start20 j) k).1 = b0P20 (start20 j) + lowsP20 (start20 j) - 1 + 20 + k ∧ k < wpP20 (start20 j) - lowsP20 (start20 j)) ∨
      ((bankPair20 (start20 j) k).1 = 1603 + k - (wpP20 (start20 j) - lowsP20 (start20 j)) ∧ wpP20 (start20 j) - lowsP20 (start20 j) ≤ k) := by
    by_cases b : k < wpP20 (start20 j) - lowsP20 (start20 j)
    · exact Or.inl ⟨hB k b, b⟩
    · exact Or.inr ⟨hP k (by omega), by omega⟩
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases small : i < 20
    · rw [src20_untouched (bankPair20 (start20 j)) i _ (by
        intro k hk; rw [hd k]
        rcases ab k with ⟨e, ek⟩ | ⟨e, ek⟩ <;> rw [e] <;> constructor <;> (unfold Wire; omega))]
      rw [Nat.mod_eq_of_lt small]
    · have kB : i - 20 < wpP20 (start20 j) - lowsP20 (start20 j) := by omega
      rw [src20_above (bankPair20 (start20 j)) (i - 20 + 1) _ i (by omega) (by
        intro k a b; rw [hd k]
        rcases ab k with ⟨e, ek⟩ | ⟨e, ek⟩ <;> rw [e] <;> constructor <;> (unfold Wire; omega))]
      rw [src20_succ, show (b0P20 (start20 j) + lowsP20 (start20 j) - 1 + i : Wire) = (bankPair20 (start20 j) (i - 20)).1 by
        rw [hB _ kB]; unfold Wire; omega, flip20_fst, hd (i - 20), ih (i - 20) (by omega) (by omega)]
      congr 1; omega

private theorem src20_top (j : Fin 10) (i : Nat) (hi : i < nextWp20 (start20 j) - 2)
    (top : lowsP20 (start20 j) + i < wpP20 (start20 j) → nextWp20 (start20 j) - 2 ≤ i + 20) :
    LeaveRelocation.source (movesP20 (start20 j)) (bankW20 (start20 j) (lowsP20 (start20 j) + i)) =
      b0P20 (start20 j) + lowsP20 (start20 j) - 1 + i % 20 := by
  obtain ⟨hd, hB, hP, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := chain20_geo j
  have ab (k : Nat) :
      ((bankPair20 (start20 j) k).1 = b0P20 (start20 j) + lowsP20 (start20 j) - 1 + 20 + k ∧ k < wpP20 (start20 j) - lowsP20 (start20 j)) ∨
      ((bankPair20 (start20 j) k).1 = 1603 + k - (wpP20 (start20 j) - lowsP20 (start20 j)) ∧ wpP20 (start20 j) - lowsP20 (start20 j) ≤ k) := by
    by_cases b : k < wpP20 (start20 j) - lowsP20 (start20 j)
    · exact Or.inl ⟨hB k b, b⟩
    · exact Or.inr ⟨hP k (by omega), by omega⟩
  have top' : nextWp20 (start20 j) - 2 ≤ i + 20 ∨ wpP20 (start20 j) - lowsP20 (start20 j) ≤ i := by
    by_cases b : lowsP20 (start20 j) + i < wpP20 (start20 j)
    · exact Or.inl (top b)
    · exact Or.inr (by omega)
  have ai : bankW20 (start20 j) (lowsP20 (start20 j) + i) = (bankPair20 (start20 j) i).1 := rfl
  rw [moves20_split, LeaveRelocation.append, ai]
  rw [LeaveRelocation.outside (flagPairs20 (start20 j)) (bankPair20 (start20 j) i).1 (by
    intro p hp; simp only [flagPairs20, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases ab i with ⟨e, ei⟩ | ⟨e, ei⟩ <;> rw [e] <;>
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by unfold Wire; omega, by unfold Wire; omega⟩)]
  rw [src20_above (bankPair20 (start20 j)) (i + 1) _ (nextWp20 (start20 j) - 2) (by omega) (by
    intro k a b; rw [hd k]
    rcases ab k with ⟨e, ek⟩ | ⟨e, ek⟩ <;> rcases ab i with ⟨e', ei⟩ | ⟨e', ei⟩ <;> rw [e, e'] <;>
      exact ⟨by unfold Wire; omega, by unfold Wire; omega⟩)]
  rw [src20_succ, flip20_fst, hd i]
  exact src20_chain j i hi

private theorem src20_flags_back (j : Fin 10) :
    let s := start20 j
    LeaveRelocation.source (movesP20 s) 1557 = nextE0_20 s + 3 ∧
    LeaveRelocation.source (movesP20 s) 1558 = nextE0_20 s + 4 ∧
    LeaveRelocation.source (movesP20 s) (e0P20 s + 5) = nextE0_20 s + 5 ∧
    LeaveRelocation.source (movesP20 s) (e0P20 s + 3) = nextE0_20 s + 6 ∧
    LeaveRelocation.source (movesP20 s) (e0P20 s + 7) = nextE0_20 s + 7 ∧
    LeaveRelocation.source (movesP20 s) (e0P20 s + 6) = nextE0_20 s + 8 := by
  obtain ⟨hd, hB, hP, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := chain20_geo j
  have bankOut (x : Wire) (hx : nextE0_20 (start20 j) ≤ x) :
      LeaveRelocation.source ((List.range (nextWp20 (start20 j) - 2)).map (bankPair20 (start20 j))) x = x := by
    apply src20_untouched; intro k hk; rw [hd k]
    by_cases b : k < wpP20 (start20 j) - lowsP20 (start20 j)
    · rw [hB k b]; exact ⟨by unfold Wire; omega, by unfold Wire; omega⟩
    · rw [hP k (by omega)]; exact ⟨by unfold Wire; omega, by unfold Wire; omega⟩
  have fl : ∀ x, LeaveRelocation.source (flagPairs20 (start20 j)) x =
      LeaveRelocation.flip 1557 (nextE0_20 (start20 j) + 3)
        (LeaveRelocation.flip 1558 (nextE0_20 (start20 j) + 4)
          (LeaveRelocation.flip (e0P20 (start20 j) + 5) (nextE0_20 (start20 j) + 5)
            (LeaveRelocation.flip (e0P20 (start20 j) + 3) (nextE0_20 (start20 j) + 6)
              (LeaveRelocation.flip (e0P20 (start20 j) + 7) (nextE0_20 (start20 j) + 7)
                (LeaveRelocation.flip (e0P20 (start20 j) + 6) (nextE0_20 (start20 j) + 8) x))))) := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [moves20_split, LeaveRelocation.append, fl]
    simp (disch := (unfold Wire; omega)) only [flip20_ne, flip20_fst, flip20_snd]
    exact bankOut _ (by unfold Wire; omega)

private theorem src20_out (j : Fin 10) (q : Wire)
    (bank : q < b0P20 (start20 j) + lowsP20 (start20 j) - 1 ∨ (bTopP (start20 j) < q ∧ q < 1603) ∨
      1603 + (nextWp20 (start20 j) - 2) - (wpP20 (start20 j) - lowsP20 (start20 j)) ≤ q)
    (flags : q ≠ 1557 ∧ q ≠ 1558 ∧ q ≠ e0P20 (start20 j) + 3 ∧ q ≠ e0P20 (start20 j) + 5 ∧
      q ≠ e0P20 (start20 j) + 6 ∧ q ≠ e0P20 (start20 j) + 7 ∧
      (q < nextE0_20 (start20 j) + 3 ∨ nextE0_20 (start20 j) + 8 < q)) :
    LeaveRelocation.source (movesP20 (start20 j)) q = q := by
  have hg := geom20_facts j; dsimp only at hg
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  obtain ⟨hd, hB, hP, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := chain20_geo j
  apply LeaveRelocation.outside; intro p hp
  rw [moves20_split, List.mem_append] at hp
  rcases hp with hp | hp
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range] at hk; rw [hd k]
    by_cases b : k < wpP20 (start20 j) - lowsP20 (start20 j)
    · rw [hB k b]; exact ⟨by unfold Wire at *; omega, by unfold Wire at *; omega⟩
    · rw [hP k (by omega)]; exact ⟨by unfold Wire at *; omega, by unfold Wire at *; omega⟩
  · simp only [flagPairs20, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by unfold Wire at *; omega, by unfold Wire at *; omega⟩

/-- All scratch and freed B-top wires returned to `false` by `leaveP20 j`. -/
def zeros20 (j : Fin 10) : List Nat :=
  List.range' 1556 (nextE0_20 (start20 j) + 3 - 1556) ++
  List.range' (nextE0_20 (start20 j) + 9) (min 1813 (2050 - start20 j) - (nextE0_20 (start20 j) + 9)) ++
  List.range' (bTopP (start20 j + 20) + 1) (bTopP (start20 j) - bTopP (start20 j + 20))

attribute [local irreducible] run SkywalkNat.step barrel20 core20Prog fullProg20 beforeStore20 storeMapped20 leaveP20 in
theorem boundaryClean20 (j : Fin 10) (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : Inputs20 j s z g0 s0)
    (quiet : ∀ q : Nat, e0P20 (start20 j) + 8 ≤ q → q < min 1813 (2050 - start20 j) → s.basis q = false) :
    ∀ q ∈ zeros20 j, (run (leaveP20 j) m s).basis q = false := by
  have hg := geom20_facts j; dsimp only at hg
  have tg := tail20_geom j; dsimp only at tg
  obtain ⟨hd, hB, hP, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := chain20_geo j
  replace tg : id _ := tg
  replace g1 : id _ := g1
  replace g2 : id _ := g2
  replace g3 : id _ := g3
  replace g4 : id _ := g4
  replace g5 : id _ := g5
  replace g6 : id _ := g6
  replace g7 : id _ := g7
  replace g8 : id _ := g8
  replace g9 : id _ := g9
  replace g10 : id _ := g10
  replace g11 : id _ := g11
  replace g12 : id _ := g12
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  let u := flags20 z g0 s0
  let xs := SkywalkTrace.trace 20 (SkywalkRails.encode g0 s0 z.u z.v)
  have par := recordedParity20 j s z g0 s0 h.small h.odd h.record
  replace par : id _ := par
  have ev := recordedEvents20 j s z g0 s0 h.small h.odd h.record
  replace ev : id _ := ev
  have w := whole20_result j s m z u.1 u.2 h.small h.odd h.room h.toNumeric20.earlyRoom h.fit h.nextFarSmall h.ready
    h.fresh h.scratch h.temp h.clean h.cPool h.padding h.bank h.zero par h.far h.side ev.2
    xs (SkywalkTrace.trace_length _ _) (certifiedChain20 _ _ _ _ h.small h.odd)
    (firstSwap20 _ _ _ _ h.small h.odd) ev.1 (recordedFlag20 j s z g0 s0 h.small h.odd h.record h.far h.side)
  replace w : id _ := w
  have hcrt : ∀ k < 10, s.basis (poolW20 (start20 j) (22 + k)) = false := fun k hk => by
    have hp : poolW20 (start20 j) (22 + k) = 1625 + k := by unfold poolW20; rw [if_pos (by omega)]; unfold Wire; omega
    rw [hp]; exact h.cPool _ (by omega) (by omega)
  have hc := core20_result j s m z u.1 u.2 h.small h.odd h.room h.toNumeric20.earlyRoom h.fit h.ready
    h.fresh h.scratch h.temp h.clean (h.cPool 1623 (by decide) (by omega)) (h.cPool 1624 (by decide) (by omega)) hcrt
    h.padding h.bank h.zero par h.far h.side ev.2 (recordedFlag20 j s z g0 s0 h.small h.odd h.record h.far h.side)
  replace hc : id _ := hc
  have hbs := beforeStore20_result j s m z u.1 u.2 h.small h.odd h.room h.toNumeric20.earlyRoom h.fit h.nextFarSmall h.ready
    h.fresh h.scratch h.temp h.clean h.cPool h.padding h.bank h.zero par h.far h.side ev.2 (recordedFlag20 j s z g0 s0 h.small h.odd h.record h.far h.side)
  replace hbs : id _ := hbs
  have hprev : s.basis (start20 j + 35) = u.1 := by
    have hr := h.ready.2.2.1
    have hp : start20 j + 35 = windowNet20 j (IntegerPacket.ports (shape20 j) 20).previous := by
      have : ∀ k : Fin 10, start20 k + 35 = windowNet20 k (IntegerPacket.ports (shape20 k) 20).previous := by
        decide +kernel
      exact this j
    rw [hp]; change mappedBasis20 j s.basis _ = _ at hr
    cases hu : (flags20 z g0 s0).1 <;> simpa only [u, hu, mappedBasis20, SkywalkRails.encode] using hr
  have hlc := lowClose20_result j s (run (beforeStore20 j) m s)
    (m.drop (measurementCount (beforeStore20 j))) u.1 (PortalValues.negative u.2 (step^[20] z).u)
    ((step^[20] z).u + (step^[20] z).v) ((step^[20] z).u - (PortalValues.negative u.2 (step^[20] z).u).toNat)
    hprev hbs.2.2.2.2.2.2.2.1 hbs.2.2.2.2.2.2.1 hbs.2.2.2.2.2.2.2.2.1
  replace hlc : id _ := hlc
  let v := run (storeMapped20 j) m s
  have hv_eq : v = run (GateMirror.forward (leaveLowClose20 (start20 j)))
      (m.drop (measurementCount (beforeStore20 j))) (run (beforeStore20 j) m s) := by
    simp only [v, storeMapped20, run_append, run_take]
  have notLow (p : Wire) (hp : (p < a0P20 (start20 j) - 1 ∨ a0P20 (start20 j) + lowsP20 (start20 j) - 1 ≤ p) ∧
      (p < b0P20 (start20 j) - 1 ∨ b0P20 (start20 j) + lowsP20 (start20 j) - 1 ≤ p)) : p ∉ RailPair.sites (low20 j) := by
    intro hm; obtain ⟨pr, hpr, hq'⟩ := List.mem_flatMap.mp hm
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hpr; rw [List.mem_range] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with e | e <;> (unfold Wire at *; omega)
  have notHist (p : Wire) (hp : p < start20 j + 16 ∨ start20 j + 35 < p) : p ∉ history20 j := by
    intro hm; obtain ⟨k, hk, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hk; unfold Wire at *; omega
  have notSM (p : Wire) (hp : p < b0P20 (start20 j) ∨ b0P20 (start20 j) + lowsP20 (start20 j) - 1 ≤ p) : p ∉ smallM20 j := by
    intro hm; obtain ⟨k, hk, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hk; unfold Wire at *; omega
  have clean_core (p : Nat)
      (hp : (1559 ≤ p ∧ p ≤ 1602) ∨ (1623 ≤ p ∧ p < e0P20 (start20 j) + 3) ∨
        (e0P20 (start20 j) + 8 ≤ p ∧ p < min 1813 (2050 - start20 j)) ∨
        (b0P20 (start20 j) + lowsP20 (start20 j) - 1 ≤ p ∧ p < b0P20 (start20 j) + 19 + lowsP20 (start20 j))) :
      v.basis p = false := by
    rw [hv_eq, hlc.2.2.2 p (notLow p (by unfold Wire; omega)) (notHist p (by unfold Wire; omega)),
      hbs.2.2.2.2.2.2.2.2.2.1 p (by unfold Wire; omega) (by unfold Wire; omega) (by unfold Wire; omega),
      hbs.2.2.2.2.2.2.2.2.2.2 p (by unfold Wire at *; omega) (by unfold Wire at *; omega) (notSM p (by unfold Wire; omega))]
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hc.2.2.2.1 p h1 h2
    · by_cases hlt : p < e0P20 (start20 j)
      · have hout : HighBankBarrel.outside (bankW20 (start20 j)) (wpP20 (start20 j) + 20) p ∧
            (∀ r ∈ columnsP20 (start20 j), p ≠ r.shadow ∧ p ≠ r.tube) := by
          refine ⟨fun t ht e => ?_, fun r hr => ?_⟩
          · rcases bank20_cases j ht with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;> (rw [eb] at e; unfold Wire at *; (have tg' := tg; have g4' := g4; dsimp only [id] at tg' g4'; omega))
          · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at ht
            rcases bank20_cases j (i := t) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
              (dsimp only; rw [eb]; unfold Wire at *; (have tg' := tg; have g4' := g4; dsimp only [id] at tg' g4'; omega))
        rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p (by omega) (by omega) (by omega) hout.1 hout.2 (by omega)]
        exact (entry20_keep j p (by omega) s m).trans (h.cPool p h1 hlt)
      · have hk : p - e0P20 (start20 j) < 22 := by omega
        have hfr : ((columnsP20 (start20 j))[p - e0P20 (start20 j)]'(by simp [columnsP20]; exact hk)).free = p := by
          simp only [columnsP20, List.getElem_map, List.getElem_range, HighBankJoin.Column.free, decide_eq_true_eq]
          rw [if_pos (by omega)]; unfold bankW20; rw [if_pos (by omega)]; unfold Wire; omega
        have hcf := hc.2.2.1 ⟨p - e0P20 (start20 j), hk⟩; dsimp only at hcf; rwa [hfr] at hcf
    · have hout : HighBankBarrel.outside (bankW20 (start20 j)) (wpP20 (start20 j) + 20) p ∧
          (∀ r ∈ columnsP20 (start20 j), p ≠ r.shadow ∧ p ≠ r.tube) := by
        refine ⟨fun t ht e => ?_, fun r hr => ?_⟩
        · rcases bank20_cases j ht with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;> (rw [eb] at e; unfold Wire at *; (have tg' := tg; have g4' := g4; dsimp only [id] at tg' g4'; omega))
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at ht
          rcases bank20_cases j (i := t) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
            (dsimp only; rw [eb]; unfold Wire at *; (have tg' := tg; have g4' := g4; dsimp only [id] at tg' g4'; omega))
      rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p (by omega) (by omega) (by omega) hout.1 hout.2 (by omega)]
      exact (entry20_keep j p (by omega) s m).trans (quiet p h1 h2)
    · by_cases h22 : p < b0P20 (start20 j) + 21
      · have hmem : (p : Wire) ∈ fullM20 j := List.mem_map.mpr ⟨p - b0P20 (start20 j), List.mem_range.mpr (by omega), by unfold Wire; omega⟩
        exact (regValue_zero _ _).mp hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hmem
      · by_cases hp22 : p = b0P20 (start20 j) + 21
        · subst hp22
          have hout : HighBankBarrel.outside (bankW20 (start20 j)) (wpP20 (start20 j) + 20) (b0P20 (start20 j) + 21) ∧
              (∀ r ∈ columnsP20 (start20 j), (b0P20 (start20 j) + 21 : Wire) ≠ r.shadow ∧ (b0P20 (start20 j) + 21 : Wire) ≠ r.tube) := by
            refine ⟨fun t ht e => ?_, fun r hr => ?_⟩
            · rcases bank20_cases j ht with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;> (rw [eb] at e; unfold Wire at *; omega)
            · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at ht
              rcases bank20_cases j (i := t) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
                (dsimp only; rw [eb]; unfold Wire at *; omega)
          rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (by omega) (by omega) (by omega) hout.1 hout.2 (by omega)]
          exact (entry20_keep j _ (by omega) s m).trans h.parked
        · have hk : p - (b0P20 (start20 j) + 19) < lowsP20 (start20 j) := by omega
          have hfr : ((columnsP20 (start20 j))[p - (b0P20 (start20 j) + 19)]'(by simp [columnsP20]; omega)).free = p := by
            simp only [columnsP20, List.getElem_map, List.getElem_range, HighBankJoin.Column.free, decide_eq_true_eq]
            rw [if_pos hk]; unfold bankW20; rw [if_neg (by omega), if_pos (by omega)]; unfold Wire; (have g4' := g4; dsimp only [id] at g4'; omega)
          have hcf := hc.2.2.1 ⟨p - (b0P20 (start20 j) + 19), by omega⟩; dsimp only at hcf; rwa [hfr] at hcf
  have hfl := src20_flags_back j; dsimp only at hfl
  have hR : railP (start20 j + 20) ≤ railP (start20 j) ∧ railP (start20 j) ≤ railP (start20 j + 20) + 20 := by
    unfold railP; constructor <;> split_ifs <;> omega
  intro q hq
  rw [w.2.2.2.2.2.2.2.2.2.2 q]
  simp only [zeros20, List.mem_append, List.mem_range'_1] at hq
  rcases hq with (⟨lo, hi⟩ | ⟨lo, hi⟩) | ⟨lo, hi⟩
  · by_cases q56 : q = 1556
    · subst q56
      rw [src20_out j 1556 (Or.inr (Or.inl ⟨by unfold Wire; (have g4' := g4; dsimp only [id] at g4'; omega), by unfold Wire; omega⟩))
        ⟨by decide, by decide, by unfold Wire; omega, by unfold Wire; omega, by unfold Wire; omega, by unfold Wire; omega, Or.inl (by unfold Wire; omega)⟩,
        writeBit, Function.update_of_ne (by unfold Wire; omega)]
      change v.basis 1556 = false
      rw [hv_eq, hlc.2.2.2 1556 (notLow 1556 (by unfold Wire; omega)) (notHist 1556 (by unfold Wire; omega))]
      exact hbs.2.1
    by_cases q57 : q = 1557
    · subst q57; rw [hfl.1, writeBit, Function.update_of_ne (by unfold Wire; (have g9' := g9; dsimp only [id] at g9'; omega))]
      exact clean_core _ (Or.inr (Or.inl ⟨by (have tg' := tg; dsimp only [id] at tg'; omega), by (have g9' := g9; dsimp only [id] at g9'; omega)⟩))
    by_cases q58 : q = 1558
    · subst q58; rw [hfl.2.1, writeBit, Function.update_of_ne (by unfold Wire; (have g9' := g9; dsimp only [id] at g9'; omega))]
      exact clean_core _ (Or.inr (Or.inl ⟨by (have tg' := tg; dsimp only [id] at tg'; omega), by (have g9' := g9; dsimp only [id] at g9'; omega)⟩))
    by_cases pool : 1603 ≤ q ∧ q < 1603 + (nextWp20 (start20 j) - 2) - (wpP20 (start20 j) - lowsP20 (start20 j))
    · let idx := q - 1603 + (wpP20 (start20 j) - lowsP20 (start20 j))
      have hqe : (q : Wire) = bankW20 (start20 j) (lowsP20 (start20 j) + idx) := by
        show (q : Wire) = (bankPair20 (start20 j) idx).1
        rw [hP idx (by omega)]; unfold Wire; omega
      rw [hqe, src20_top j idx (by omega) (fun h' => by omega), writeBit, Function.update_of_ne (by unfold Wire; omega)]
      exact clean_core _ (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
    rw [src20_out j q (Or.inr (by unfold Wire; (have g4' := g4; dsimp only [id] at g4'; omega)))
      ⟨q57, q58, by unfold Wire; (have g9' := g9; dsimp only [id] at g9'; omega), by unfold Wire; (have g9' := g9; dsimp only [id] at g9'; omega), by unfold Wire; (have g9' := g9; dsimp only [id] at g9'; omega), by unfold Wire; (have g9' := g9; dsimp only [id] at g9'; omega), Or.inl (by unfold Wire; omega)⟩,
      writeBit, Function.update_of_ne (by unfold Wire; (have g9' := g9; dsimp only [id] at g9'; omega))]
    by_cases live : 1603 ≤ q ∧ q < 1623
    · let k := q - 1603 + wpP20 (start20 j)
      have hql : (q : Wire) = live20 j k := by
        unfold live20 bankW20; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; unfold Wire; omega
      change v.basis q = false
      rw [hql, hv_eq, hlc.2.2.2 _ (notLow _ (by rw [← hql]; unfold Wire; omega)) (notHist _ (by rw [← hql]; unfold Wire; omega)),
        hbs.2.2.2.2.2.1 k (by omega)]
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le h.narrow (Nat.pow_le_pow_right (by decide) (by (have tg' := tg; dsimp only [id] at tg'; omega)))
    · exact clean_core q (by (have g9' := g9; dsimp only [id] at g9'; omega))
  · by_cases f3 : q = e0P20 (start20 j) + 3
    · subst f3; rw [hfl.2.2.2.1, writeBit, Function.update_of_ne (by unfold Wire; omega)]
      exact clean_core _ (Or.inr (Or.inl ⟨by (have tg' := tg; dsimp only [id] at tg'; omega), by omega⟩))
    by_cases f5 : q = e0P20 (start20 j) + 5
    · subst f5; rw [hfl.2.2.1, writeBit, Function.update_of_ne (by unfold Wire; omega)]
      exact clean_core _ (Or.inr (Or.inl ⟨by (have tg' := tg; dsimp only [id] at tg'; omega), by omega⟩))
    by_cases f6 : q = e0P20 (start20 j) + 6
    · subst f6; rw [hfl.2.2.2.2.2, writeBit, Function.update_of_ne (by unfold Wire; (have g9' := g9; dsimp only [id] at g9'; omega))]
      exact clean_core _ (Or.inr (Or.inl ⟨by (have tg' := tg; dsimp only [id] at tg'; omega), by (have g9' := g9; dsimp only [id] at g9'; omega)⟩))
    by_cases f7 : q = e0P20 (start20 j) + 7
    · subst f7; rw [hfl.2.2.2.2.1, writeBit, Function.update_of_ne (by unfold Wire; (have g9' := g9; dsimp only [id] at g9'; omega))]
      exact clean_core _ (Or.inr (Or.inl ⟨by (have tg' := tg; dsimp only [id] at tg'; omega), by (have g9' := g9; dsimp only [id] at g9'; omega)⟩))
    rw [src20_out j q (Or.inr (Or.inr (by (have tg' := tg; dsimp only [id] at tg'; omega))))
      ⟨by unfold Wire; (have tg' := tg; dsimp only [id] at tg'; omega), by unfold Wire; (have tg' := tg; dsimp only [id] at tg'; omega), f3, f5, f6, f7, Or.inr (by omega)⟩]
    by_cases f4 : q = e0P20 (start20 j) + 4
    · subst f4; simp [writeBit]
    · rw [writeBit, Function.update_of_ne f4]
      exact clean_core q (by (have tg' := tg; dsimp only [id] at tg'; omega))
  · let idx := q - (b0P20 (start20 j) + lowsP20 (start20 j) + 19)
    have hqe : (q : Wire) = bankW20 (start20 j) (lowsP20 (start20 j) + idx) := by
      show (q : Wire) = (bankPair20 (start20 j) idx).1
      rw [hB idx (by (have g4' := g4; dsimp only [id] at g4'; omega))]; unfold Wire; (have tg' := tg; have g1' := g1; dsimp only [id] at tg' g1'; omega)
    rw [hqe, src20_top j idx (by (have g1' := g1; have g4' := g4; dsimp only [id] at g1' g4'; omega)) (fun _ => by (have tg' := tg; dsimp only [id] at tg'; omega)), writeBit, Function.update_of_ne (by unfold Wire; omega)]
    exact clean_core _ (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))

/-! ### Section 3: Released Origin & Frame History -/

def releasedSite20 (j : Fin 10) (q : Nat) : Prop :=
  (railP (start20 j + 20) < railP (start20 j) ∧ q = start20 j + 36 + railP (start20 j + 20)) ∨
  (785 + railP (start20 j + 20) < q ∧ q ≤ 785 + railP (start20 j)) ∨
  (1301 ≤ q ∧ q ≤ 1063 + start20 j)

def leftovers20 (j : Fin 10) (q : Wire) : Prop :=
  (start20 j + 15 ≤ q ∧ q < start20 j + 36) ∨
  (1044 + start20 j ≤ q ∧ q < 1064 + start20 j) ∨
  releasedSite20 j q ∨
  (2050 ≤ q + start20 j ∧ q + start20 j ≤ 2069 ∧ q ≤ 1812)

private theorem pool_origin20 {s prevLen curLen x p : Nat} (hprev : prevLen ≤ s) (hc : 1 ≤ curLen)
    (limit : s + curLen ≤ 512) (good : Bounds x p) (raw history : State) (dom : Domain s x p raw)
    (q : Nat) (hq1 : s + curLen + 16 ≤ q) (hq2 : q < 1044)
    (rel : q ∈ (W.compactSkywalkSignPoolA base (s + curLen)).released ∨
           q ∈ (W.compactSkywalkSignPoolB base (s + curLen)).released) :
    (WideReference20.origin s prevLen curLen raw history).basis q = false := by
  have ident : OB5.sig (s + curLen - 1) q = q := by
    unfold OB5.sig; rw [if_neg (by unfold Wire; omega)]
  have clear : q ∉ WideReference20.sites s prevLen curLen := by
    intro hit
    have old := (WideReference20.mem_sites (by omega) q).mp hit
    rw [ident] at old
    obtain ⟨r, _, lt, h | h⟩ := WideReference20.old_cell old <;> omega
  rw [WideReference20.outside s prevLen curLen raw history q clear, ident]
  obtain ⟨ref, coh, valid⟩ := dom
  have stepCoh := coherent_span s curLen limit raw ref coh []
  have stepVal := full_span s curLen x p limit good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime ref [] valid
  have notE : ¬ Earlier (s + curLen) q := by
    rintro ⟨r, hr, h | h⟩ <;> simp only [base, Wire] at * <;> omega
  rw [stepCoh.2 q notE]
  rcases rel with rA | rB
  · exact stepVal.2.1 q rA
  · exact stepVal.2.2 q rB

private theorem band_origin20 {s prevLen curLen x p : Nat} (hprev : prevLen ≤ s) (hc : 1 ≤ curLen)
    (limit : s + curLen ≤ 512) (good : Bounds x p) (raw history : State) (dom : Domain s x p raw)
    (q : Nat) (low : 1301 ≤ q) (high : q ≤ 1044 + (s + curLen - 1)) :
    (WideReference20.origin s prevLen curLen raw history).basis q = false := by
  have map : OB5.sig (s + curLen - 1) q = (3113 - q : Nat) := by
    unfold OB5.sig; rw [if_pos (by unfold Wire; omega)]
  have clear : q ∉ WideReference20.sites s prevLen curLen := by
    intro hit
    have old := (WideReference20.mem_sites (by omega) q).mp hit
    rw [map] at old
    obtain ⟨r, _, lt, h | h⟩ := WideReference20.old_cell old <;> omega
  rw [WideReference20.outside s prevLen curLen raw history q clear, map]
  exact full_carry s curLen x p limit good raw dom [] _ (by omega) (by omega)

theorem releasedOrigin20 (j : Fin 10) (x p : Nat) (good : Bounds x p) (raw history : State)
    (dom : Domain (start20 j) x p raw) (q : Nat) (site : releasedSite20 j q) :
    (WideReference20.origin (start20 j) (prevLen20 j) 20 raw history).basis q = false := by
  have hg := geom20_facts j; dsimp only at hg
  have hw := width20 j; unfold W.compactSkywalkTickPreWidth at hw
  have hR : railP (start20 j) ≤ 258 ∧ railP (start20 j + 20) ≤ railP (start20 j) := by
    unfold railP; constructor <;> split_ifs <;> omega
  have hprev : prevLen20 j ≤ start20 j := by unfold prevLen20; split_ifs <;> omega
  unfold releasedSite20 at site
  rcases site with ⟨shrink, rfl⟩ | ⟨lo, hi⟩ | ⟨lo, hi⟩
  · exact pool_origin20 hprev (by decide) (by omega) good raw history dom _ (by omega) (by omega)
      (Or.inl (poolA_released _ _ (by omega) (by omega) (by omega)))
  · exact pool_origin20 hprev (by decide) (by omega) good raw history dom _ (by omega) (by omega)
      (Or.inr (poolB_released _ _ (by omega) (by omega) (by omega)))
  · exact band_origin20 hprev (by decide) (by omega) good raw history dom q lo (by omega)

attribute [local irreducible] run SkywalkNat.step leaveP20 in
theorem releasedActual20 (j : Fin 10) (x p : Nat) (good : Bounds x p) (raw v : State)
    (dom : Domain (start20 j) x p raw) (m : List Bool)
    (pre : ∀ q : Wire, (railP (start20 j + 20) < railP (start20 j) ∧ q = start20 j + 36 + railP (start20 j + 20)) ∨
      (1301 ≤ q ∧ q ≤ 1063 + start20 j) → v.basis q = false)
    (clear : ∀ q ∈ zeros20 j, (run (leaveP20 j) m v).basis q = false) :
    ∀ q : Wire, releasedSite20 j q → (run (leaveP20 j) m v).basis q = (WideReference20.origin (start20 j) (prevLen20 j) 20 raw v).basis q := by
  have hg := geom20_facts j; dsimp only at hg
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  have hR : railP (start20 j + 20) ≤ railP (start20 j) := by unfold railP; split_ifs <;> omega
  have hrelA : railP (start20 j + 20) < railP (start20 j) → a0P20 (start20 j) + 21 < start20 j + 36 + railP (start20 j + 20) := by
    have : ∀ k : Fin 10, railP (start20 k + 20) < railP (start20 k) → a0P20 (start20 k) + 21 < start20 k + 36 + railP (start20 k + 20) := by
      decide +kernel
    exact this j
  intro q site
  rw [releasedOrigin20 j x p good raw v dom q site]
  rcases site with ⟨shrink, hq⟩ | ⟨lo, hi⟩ | ⟨lo, hi⟩
  · have hlt := hrelA shrink
    have hloB : start20 j + 36 + railP (start20 j + 20) < b0P20 (start20 j) - 1 := by
      unfold railP at *; split_ifs at * <;> omega
    rw [leave20_keeps j q (by unfold leaveBox20; unfold Wire at *; omega) m v]
    exact pre q (Or.inl ⟨shrink, hq⟩)
  · exact clear q (by simp only [zeros20, List.mem_append, List.mem_range'_1, bTopP]; right; unfold Wire at *; omega)
  · rw [leave20_keeps j q (by unfold leaveBox20; unfold Wire at *; omega) m v]
    exact pre q (Or.inr ⟨lo, hi⟩)

private theorem cells20_eq_local (j : Fin 10) (b : BasisState) :
    readCells (shape20 j) 0 20 (mappedBasis20 j b) =
      (List.range 20).map (fun k => (b (start20 j + 16 + k), b (swaps20 j k))) := by
  have hg := geom20_facts j; dsimp only at hg
  have hgeom : ∀ k : Fin 20,
      windowNet20 j (IntegerPacket.ports (shape20 j) k.val).a0 = start20 j + 16 + k.val ∧
      windowNet20 j (IntegerPacket.ports (shape20 j) k.val).history = swaps20 j k.val := fun k => by
    have hk := k.isLt
    constructor
    · show OB5.sig (start20 j + 19) (start20 j + k.val + 16) = start20 j + 16 + k.val
      rw [sig_fixed (by intro h; simp only [Wire] at *; omega) (by intro h; simp only [Wire] at *; omega)]
      unfold Wire; omega
    · show OB5.sig (start20 j + 19) (start20 j + k.val + 16 + 1028) = OB5.sig (start20 j + 19) (start20 j + 1044 + k.val)
      congr 1; unfold Wire; omega
  have aux : ∀ i n, i + n ≤ 20 → readCells (shape20 j) i n (mappedBasis20 j b) =
      (List.range' i n).map (fun k => (b (start20 j + 16 + k), b (swaps20 j k))) := by
    intro i n; induction n generalizing i with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      simp only [readCells, List.range'_succ, List.map_cons]
      have h0 := hgeom ⟨i, by omega⟩
      congr 1
      · change (b (windowNet20 j (IntegerPacket.ports (shape20 j) i).a0),
            b (windowNet20 j (IntegerPacket.ports (shape20 j) i).history)) = _
        rw [h0.1, h0.2]
      · exact ih (i + 1) (by omega)
  simpa [List.range_eq_range'] using aux 0 20 (by decide)

private theorem recorded_equal20 (j : Fin 10) (x p : Nat) (good : Bounds x p) (raw history : State)
    (dom : Domain (start20 j) x p raw) (g sg : Bool)
    (input : InputAt (start20 j) (SkywalkRails.encode g sg (unsigned (start20 j) x p).u (unsigned (start20 j) x p).v) raw)
    (record : physicalCells20 j history = SkywalkTrace.trace 20 (SkywalkRails.encode g sg (unsigned (start20 j) x p).u (unsigned (start20 j) x p).v))
    (k : Fin 20) :
    (history.basis (start20 j + 16 + k.val), history.basis (swaps20 j k.val)) =
      ((WideReference20.origin (start20 j) (prevLen20 j) 20 raw history).basis (start20 j + 16 + k.val),
       (WideReference20.origin (start20 j) (prevLen20 j) 20 raw history).basis (swaps20 j k.val)) := by
  have hg := geom20_facts j; dsimp only at hg
  have eqCan := unique_input input (fixed_input _ _ _ (by omega) good raw dom)
  rw [eqCan] at record
  have hcell : (history.basis (start20 j + 16 + k.val), history.basis (swaps20 j k.val)) =
      SkywalkTrace.code (WideReference.canonical (start20 j + k.val) x p) := by
    have hc := congrArg (fun l : List (Bool × Bool) => StairArchiveRaw.read l k.val) record
    have hread : StairArchiveRaw.read (physicalCells20 j history) k.val =
        (history.basis (start20 j + 16 + k.val), history.basis (swaps20 j k.val)) := by
      unfold physicalCells20 StairArchiveRaw.read
      rw [cells20_eq_local j history.basis]
      have hlt : k.val < ((List.range 20).map (fun r => (history.basis (start20 j + 16 + r), history.basis (swaps20 j r)))).length := by
        simp [k.isLt]
      rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_map, List.getElem_range]
    dsimp only at hc
    rw [hread, WideReference.read_trace _ _ k.isLt] at hc
    have reorder : WideReference.canonical (start20 j + k.val) x p =
        SkywalkTrace.next^[k.val] (WideReference.canonical (start20 j) x p) := by
      rw [Nat.add_comm]; exact Function.iterate_add_apply _ _ _ _
    exact hc.trans (congrArg _ reorder.symm)
  have hspan := WideReference.trace_sites (start20 j) 20 x p (by omega) good raw [] dom
    (start20 j + k.val) (by omega) (by have := k.isLt; omega)
  have h19 : start20 j + 20 - 1 = start20 j + 19 := by omega
  have hprev : prevLen20 j ≤ start20 j := by unfold prevLen20; split_ifs <;> omega
  have h1out : (start20 j + 16 + k.val : Wire) ∉ WideReference20.sites (start20 j) (prevLen20 j) 20 := by
    intro hm; have old := (WideReference20.mem_sites (by omega) _).mp hm
    rw [h19] at old
    have hfix : OB5.sig (start20 j + 19) (start20 j + 16 + k.val) = start20 j + 16 + k.val :=
      sig_fixed (by intro h; simp only [Wire] at *; omega) (by intro h; simp only [Wire] at *; omega)
    rw [hfix] at old; obtain ⟨r, _, lt, h | h⟩ := WideReference20.old_cell old <;> omega
  have h2out : swaps20 j k.val ∉ WideReference20.sites (start20 j) (prevLen20 j) 20 := by
    intro hm; have old := (WideReference20.mem_sites (by omega) _).mp hm
    rw [h19] at old
    have hinv : OB5.sig (start20 j + 19) (swaps20 j k.val) = start20 j + 1044 + k.val :=
      OB5.sig_invol (start20 j + 19) (by omega) (start20 j + 1044 + k.val)
    rw [hinv] at old; obtain ⟨r, _, lt, h | h⟩ := WideReference20.old_cell old <;> omega
  have hfix1 : OB5.sig (start20 j + 19) (start20 j + 16 + k.val) = base (start20 j + k.val) := by
    rw [sig_fixed (by intro h; simp only [Wire] at *; omega) (by intro h; simp only [Wire] at *; omega)]
    simp only [base, Wire]; omega
  have hinv2 : OB5.sig (start20 j + 19) (swaps20 j k.val) = base (1028 + (start20 j + k.val)) := by
    have hi := OB5.sig_invol (start20 j + 19) (by omega) (start20 j + 1044 + k.val)
    change OB5.sig (start20 j + 19) (swaps20 j k.val) = 1028 + (start20 j + k.val) + 16
    exact hi.trans (by unfold Wire; omega)
  rw [WideReference20.outside _ _ _ _ _ _ h1out, WideReference20.outside _ _ _ _ _ _ h2out, h19, hfix1, hinv2]
  exact hcell.trans (Prod.ext hspan.1 hspan.2).symm

attribute [local irreducible] run SkywalkNat.step leaveP20 in
theorem frameHistory20 (j : Fin 10) (x p : Nat) (good : Bounds x p) (raw s : State) (m : List Bool) (g sg : Bool)
    (domain : Domain (start20 j) x p raw)
    (input : InputAt (start20 j) (SkywalkRails.encode g sg (unsigned (start20 j) x p).u (unsigned (start20 j) x p).v) raw)
    (record : physicalCells20 j s = SkywalkTrace.trace 20 (SkywalkRails.encode g sg (unsigned (start20 j) x p).u (unsigned (start20 j) x p).v))
    (kept : physicalCells20 j (run (leaveP20 j) m s) = physicalCells20 j s)
    (extra : ∀ q : Wire, releasedSite20 j q → (run (leaveP20 j) m s).basis q = (WideReference20.origin (start20 j) (prevLen20 j) 20 raw s).basis q) :
    ∀ q, leftovers20 j q → (run (leaveP20 j) m s).basis q = (WideReference20.origin (start20 j) (prevLen20 j) 20 raw s).basis q := by
  have hg := geom20_facts j; dsimp only at hg
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  let out := run (leaveP20 j) m s
  let o := WideReference20.origin (start20 j) (prevLen20 j) 20 raw s
  have agree (k : Fin 20) : out.basis (start20 j + 16 + k.val) = o.basis (start20 j + 16 + k.val) ∧
      out.basis (swaps20 j k.val) = o.basis (swaps20 j k.val) := by
    have old := recorded_equal20 j x p good raw s domain g sg input record k
    have hnow := congrArg (fun l : List (Bool × Bool) => l[k.val]?) kept
    dsimp only at hnow
    unfold physicalCells20 at hnow
    rw [cells20_eq_local j out.basis, cells20_eq_local j s.basis] at hnow
    have hlt1 : k.val < ((List.range 20).map (fun r => (out.basis (start20 j + 16 + r), out.basis (swaps20 j r)))).length := by simp [k.isLt]
    have hlt2 : k.val < ((List.range 20).map (fun r => (s.basis (start20 j + 16 + r), s.basis (swaps20 j r)))).length := by simp [k.isLt]
    rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hnow
    simp only [Option.some.injEq, List.getElem_map, List.getElem_range] at hnow
    have eq := hnow.trans old
    exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩
  have inSites : (start20 j + 15 : Wire) ∈ WideReference20.sites (start20 j) (prevLen20 j) 20 := by
    rw [WideReference20.mem_sites (by omega), sig_fixed (by intro h; simp only [Wire] at *; omega) (by intro h; simp only [Wire] at *; omega)]
    unfold WideReference20.oldSites
    refine List.mem_flatMap.mpr ⟨start20 j - 1, List.mem_range'_1.mpr ⟨by unfold prevLen20; split_ifs <;> omega, by unfold prevLen20; split_ifs <;> omega⟩, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, base]; left; unfold Wire; omega
  have previous : out.basis (start20 j + 15) = o.basis (start20 j + 15) := by
    rw [show o.basis (start20 j + 15) = s.basis (start20 j + 15) from WideReference20.inside _ _ _ _ _ _ inSites]
    exact leave20_keeps j _ (by unfold leaveBox20; unfold Wire; omega) m s
  intro q residual
  unfold leftovers20 at residual; unfold Wire at residual
  rcases residual with ⟨lo, hi⟩ | ⟨lo, hi⟩ | rel | ⟨lo, hi, top⟩
  · by_cases e : (q : Nat) = start20 j + 15
    · rw [e]; exact previous
    · have a := (agree ⟨q - (start20 j + 16), by unfold Wire at *; omega⟩).1; dsimp only at a
      rwa [show start20 j + 16 + ((q : Nat) - (start20 j + 16)) = q by unfold Wire at *; omega] at a
  · by_cases moved : 1301 ≤ (q : Nat)
    · exact extra q (Or.inr (Or.inr ⟨moved, by omega⟩))
    · have a := (agree ⟨q - (start20 j + 1044), by unfold Wire at *; omega⟩).2; dsimp only at a
      rwa [show swaps20 j ((q : Nat) - (start20 j + 1044)) = q by
        unfold swaps20 OB5.sig; rw [if_neg (by unfold Wire at *; omega)]; unfold Wire at *; omega] at a
  · exact extra q rel
  · have a := (agree ⟨2069 - start20 j - q, by unfold Wire at *; omega⟩).2; dsimp only at a
    rwa [show swaps20 j (2069 - start20 j - (q : Nat)) = q by
      unfold swaps20 OB5.sig; rw [if_pos (by unfold Wire at *; omega)]; unfold Wire at *; omega] at a

end ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
end

section

/-!
# 20-Tick Shadow Certified Cuts & Interior Endpoints (`Shadow7Wide20CutB4`)

Closes the end-to-end forward step for all 9 twenty-tick blocks (`j : Fin 10`, `s = 165, 185, ..., 325`):
1. `box20_of_leaveBox20`, `mirror_origin20`, `band_clean20`: exterior & mirror preservation of `nextWindow20 j d`.
2. `assembleCut20_next` & `assembleCut20_reentry`: `PackedCut` assembly into `EnterJ20 ⟨j+1, _⟩` (for `j < 8`)
   and into `EnterJ7 MixedWindow.j20` (for `j = 8`, tick `345`).
3. `certifiedCut20_next`, `certifiedCut20_reentry`, `endpoint20_next`, `endpoint20_reentry`:
   full interior step `nextWindow20 j d ++ leaveP20 j` producing the next block's `PackedCut` + `PastFacts20 j`.
-/

namespace ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.Shadow
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairPacket.ArchivePortAction
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow20.WideReference20
open ECDSAAdd.Entrant.StairPacket.Shadow20.NativeJ20
open SkywalkNat IntegerHigh

set_option maxRecDepth 35000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ### Section 1: Box Containment, `mirror_origin20`, and `band_clean20` -/

private theorem route_rail20 (k : Nat) (hk : k ≤ 510) : W.narrowSkywalkRouteWidth k = railP k := by
  rw [WideReference.route_eq k hk]; rfl

theorem box20_of_leaveBox20 (j : Fin 10) (q : Wire) (h : leaveBox20 (start20 j) q)
    (nm : ¬ (2070 ≤ (q : Nat) + start20 j ∧ (q : Nat) ≤ 1812)) :
    WideReference20.Box20 (start20 j) 20 q := by
  have hg := geom20_facts j; dsimp only at hg
  have h19 : railP (start20 j) ≤ 258 ∧ railP (start20 j + 19) ≤ 258 ∧
      a0P20 (start20 j) + 21 ≤ start20 j + 35 + railP (start20 j + 19) ∧
      a0P20 (start20 j) + 21 ≤ 529 ∧
      bTopP (start20 j) = 785 + railP (start20 j) := by
    have : ∀ m : Fin 10, railP (start20 m) ≤ 258 ∧ railP (start20 m + 19) ≤ 258 ∧
        a0P20 (start20 m) + 21 ≤ start20 m + 35 + railP (start20 m + 19) ∧
        a0P20 (start20 m) + 21 ≤ 529 ∧
        bTopP (start20 m) = 785 + railP (start20 m) := by decide +kernel
    exact this j
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  unfold leaveBox20 at h
  unfold WideReference20.Box20
  rw [show start20 j + 20 - 1 = start20 j + 19 by omega,
    route_rail20 (start20 j) (by omega), route_rail20 (start20 j + 19) (by omega)]
  unfold Wire at *
  rcases h with h | h | h | h | h
  · left; omega
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · right; right; right; omega

def leaveBound20 (s : Nat) (q : Wire) : Prop := (q : Nat) + s ≤ 2069

private theorem leaveBound20_fixedBefore : ∀ j : Fin 10,
    (entryLeave20 (start20 j) ++ selPrefix20 (start20 j)).all (fun g => g.wires.all fun q =>
      decide ((q : Nat) + start20 j ≤ 2069)) = true := by
  decide +kernel

private theorem leaveBound20_fixedAfter : ∀ j : Fin 10,
    (fix8P20 (start20 j) ++ glueG3_20 (start20 j) ++ leaveJoinMove20 (start20 j) ++ fix10P20 (start20 j) ++
      leaveFix11_20 (start20 j) ++ leaveFix12_20 (start20 j)).all (fun g => g.wires.all fun q =>
      decide ((q : Nat) + start20 j ≤ 2069)) = true := by
  decide +kernel

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20.leaveBound20_events
theorem leaveBound20_e0 : ∀ j : Fin 10,
    e0P20 (start20 j) + start20 j ≤ 2045 ∧ nextE0_20 (start20 j) + start20 j ≤ 2035 := by
  decide +kernel

private theorem leaveBound20_app {s : Nat} {a b : List Gate}
    (ha : AllW (leaveBound20 s) a) (hb : AllW (leaveBound20 s) b) : AllW (leaveBound20 s) (a ++ b) :=
  fun g hg => (List.mem_append.mp hg).elim (ha g) (hb g)

private theorem leaveBound20_xsG {s : Nat} {xs : List Wire} (h : ∀ q ∈ xs, leaveBound20 s q) :
    AllW (leaveBound20 s) (xsG xs) := fun g hg q hq => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
  simp only [Gate.wires, List.mem_singleton] at hq; exact hq ▸ h x hx

private theorem leaveBound20_cxsG {s : Nat} {c : Wire} {xs : List Wire}
    (hc : leaveBound20 s c) (hx : ∀ q ∈ xs, leaveBound20 s q) : AllW (leaveBound20 s) (cxsG c xs) := fun g hg q hq => by
  obtain ⟨x, hx', rfl⟩ := List.mem_map.mp hg
  simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl; exact hc; exact hx _ hx'

private theorem leaveBound20_addG {s : Nat} : ∀ (xs cs : List Wire) (c0 : Wire),
    (∀ q ∈ xs, leaveBound20 s q) → (∀ q ∈ cs, leaveBound20 s q) → leaveBound20 s c0 →
    AllW (leaveBound20 s) (addG xs cs c0)
  | x :: y :: xs, c :: cs, c0, hx, hc, h0 => by
    unfold addG
    have h1 : AllW (leaveBound20 s) [.make x c0 c] := fun g hg q hq => by
      simp only [List.mem_singleton] at hg; subst hg
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl; exact hx _ List.mem_cons_self; exact h0; exact hc _ List.mem_cons_self
    have h2 : AllW (leaveBound20 s) [.pop x c0 c, .cx c0 x] := fun g hg q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
      · rcases hq with rfl | rfl | rfl; exact hx _ List.mem_cons_self; exact h0; exact hc _ List.mem_cons_self
      · rcases hq with rfl | rfl; exact h0; exact hx _ List.mem_cons_self
    exact leaveBound20_app (leaveBound20_app h1
      (leaveBound20_addG (y :: xs) cs c (fun q hq => hx q (List.mem_cons_of_mem _ hq))
        (fun q hq => hc q (List.mem_cons_of_mem _ hq)) (hc c List.mem_cons_self))) h2
  | [x], _, c0, hx, _, h0 => fun g hg q hq => by
    simp only [addG, List.mem_singleton] at hg; subst hg
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl; exact h0; exact hx _ List.mem_cons_self
  | [], _, _, _, _, _ => fun g hg => by simp [addG] at hg
  | _ :: _ :: _, [], _, _, _, _ => fun g hg => by simp [addG] at hg

private theorem leaveBound20_chainG {s : Nat} (w a : Nat → Wire) (body : List Gate) (hb : AllW (leaveBound20 s) body) :
    ∀ k n, (∀ i, k ≤ i → i ≤ k + n → leaveBound20 s (w i)) →
      (∀ i, k ≤ i → i < k + n → leaveBound20 s (a i)) → AllW (leaveBound20 s) (chainG w a body k n)
  | _, 0, _, _ => hb
  | k, n + 1, hw, ha => by
    have h1 : AllW (leaveBound20 s) [.make (w k) (a k) (w (k + 1))] := fun g hg q hq => by
      simp only [List.mem_singleton] at hg; subst hg
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact hw k (le_refl _) (by omega)
      · exact ha k (le_refl _) (by omega)
      · exact hw (k + 1) (by omega) (by omega)
    have h2 : AllW (leaveBound20 s) [.pop (w k) (a k) (w (k + 1))] := fun g hg q hq => by
      simp only [List.mem_singleton] at hg; subst hg
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact hw k (le_refl _) (by omega)
      · exact ha k (le_refl _) (by omega)
      · exact hw (k + 1) (by omega) (by omega)
    exact leaveBound20_app (leaveBound20_app h1
      (leaveBound20_chainG w a body hb (k + 1) n (fun i h1 h2 => hw i (by omega) (by omega))
        (fun i h1 h2 => ha i (by omega) (by omega)))) h2

theorem leaveBefore20_bound (j : Fin 10) : AllW (leaveBound20 (start20 j)) (leaveBefore20 (start20 j)) := by
  have hg := geom20_facts j; dsimp only at hg
  have he0 := leaveBound20_e0 j
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  have hbk (i : Nat) (hi : i < wpP20 (start20 j) + 20) : leaveBound20 (start20 j) (bankW20 (start20 j) i) := by
    rcases bank20_cases j hi with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
      (unfold leaveBound20; try rw [eb]; unfold Wire at *; omega)
  have hpl (i : Nat) (hi : i < wpP20 (start20 j) - 1) : leaveBound20 (start20 j) (poolW20 (start20 j) i) := by
    rcases pool20_cases j i with ⟨_, ep⟩ | ⟨_, ep⟩ <;> (unfold leaveBound20; rw [ep]; unfold Wire at *; omega)
  have hsp : leaveBefore20 (start20 j) = (entryLeave20 (start20 j) ++ selPrefix20 (start20 j)) ++ leaveAdjust20 (start20 j) := by
    simp only [leaveBefore20, entryLeave20, selPrefix20, List.append_assoc]
  rw [hsp]
  refine leaveBound20_app (fun g hg' r hr => by
    unfold leaveBound20
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (leaveBound20_fixedBefore j) g hg') r hr)) ?_
  unfold leaveAdjust20 leaveAdjustCore20 adjustG
  have hys : ∀ r ∈ (List.range (wpP20 (start20 j))).map (bankW20 (start20 j)), leaveBound20 (start20 j) r := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at hi; exact hbk i (by omega)
  have hcar : ∀ r ∈ (List.range (wpP20 (start20 j) - 1)).map (poolW20 (start20 j)), leaveBound20 (start20 j) r := by
    intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at hi; exact hpl i hi
  refine leaveBound20_app (fun g hg' r hr => by
      simp only [List.mem_singleton] at hg'; subst hg'; simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> (unfold leaveBound20 Wire; omega))
    (leaveBound20_app (leaveBound20_cxsG (by unfold leaveBound20 Wire; omega) hys)
      (leaveBound20_app (leaveBound20_addG _ _ _ hys hcar (by unfold leaveBound20 Wire; omega))
        (leaveBound20_cxsG (by unfold leaveBound20 Wire; omega) hys)))

theorem leaveAfter20_bound (j : Fin 10) : AllW (leaveBound20 (start20 j)) (leaveAfter20 (start20 j)) := by
  have hg := geom20_facts j; dsimp only at hg
  have tg := tail20_geom j; dsimp only at tg
  have he0 := leaveBound20_e0 j
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  have hbk (i : Nat) (hi : i < wpP20 (start20 j) + 20) : leaveBound20 (start20 j) (bankW20 (start20 j) i) := by
    rcases bank20_cases j hi with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
      (unfold leaveBound20; try rw [eb]; unfold Wire at *; omega)
  have hsp : leaveAfter20 (start20 j) =
      (fix8P20 (start20 j) ++ glueG3_20 (start20 j) ++ leaveJoinMove20 (start20 j) ++ fix10P20 (start20 j) ++
        leaveFix11_20 (start20 j) ++ leaveFix12_20 (start20 j)) ++
      leaveLowStore20 (start20 j) ++ leaveStoreMapped20 (start20 j) ++
      leaveLowClose20 (start20 j) ++ leaveClose20 (start20 j) := by
    simp only [leaveAfter20, List.append_assoc]
  rw [hsp]
  have hfix : AllW (leaveBound20 (start20 j)) _ := fun g hg' r hr => by
    unfold leaveBound20
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (leaveBound20_fixedAfter j) g hg') r hr)
  have h13 : AllW (leaveBound20 (start20 j)) (leaveLowStore20 (start20 j)) := by
    unfold leaveLowStore20
    have hbs : ∀ r ∈ (List.range (lowsP20 (start20 j) - 1)).map (b0P20 (start20 j) + ·), leaveBound20 (start20 j) r := by
      intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at hi; unfold leaveBound20 Wire; omega
    have hcs : ∀ r ∈ (List.range (lowsP20 (start20 j) - 1 - 1)).map (1559 + ·), leaveBound20 (start20 j) r := by
      intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at hi; unfold leaveBound20 Wire; omega
    refine leaveBound20_app (leaveBound20_app (leaveBound20_app (leaveBound20_app (leaveBound20_app
      (leaveBound20_app ?_ ?_) ?_) (leaveBound20_xsG hbs))
      (leaveBound20_addG _ _ _ hbs hcs (by unfold leaveBound20 Wire; omega))) (leaveBound20_xsG hbs)) ?_
    · intro g hg' r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
        rcases hr with rfl | rfl | rfl <;> (unfold leaveBound20 Wire; omega)
    · intro g hg' r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
        rcases hr with rfl | rfl | rfl <;> (unfold leaveBound20 Wire; omega)
    · intro g hg' r hr; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg'; rw [List.mem_range] at hi
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> (unfold leaveBound20 Wire; omega)
    · intro g hg' r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
        rcases hr with rfl | rfl | rfl <;> (unfold leaveBound20 Wire; omega)
  have h14 : AllW (leaveBound20 (start20 j)) (leaveStoreMapped20 (start20 j)) := by
    unfold leaveStoreMapped20
    have hhi : ∀ r ∈ (List.range (liveW20 (start20 j) - lowsP20 (start20 j))).map (fun i => bankW20 (start20 j) (lowsP20 (start20 j) + i)),
        leaveBound20 (start20 j) r := by
      intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at hi; exact hbk _ (by omega)
    have hseq2 : ∀ r ∈ (List.range (lowsP20 (start20 j)-1)).map (b0P20 (start20 j) - 1 + ·), leaveBound20 (start20 j) r := by
      intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at hi; unfold leaveBound20 Wire; omega
    have hsw : ∀ i, i ≤ liveW20 (start20 j) - lowsP20 (start20 j) + 1 → leaveBound20 (start20 j) (storeWire20 (start20 j) i) := by
      intro i hi; unfold leaveBound20 storeWire20; dsimp only; split_ifs <;> (unfold Wire; omega)
    refine leaveBound20_app (leaveBound20_app (leaveBound20_app (leaveBound20_app (leaveBound20_app (leaveBound20_app (leaveBound20_app (leaveBound20_app ?_
      (leaveBound20_xsG hhi))
      (leaveBound20_chainG _ _ _ (fun g hg' r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
          rcases hg' with rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hr
          · rcases hr with rfl | rfl; exact hsw _ (le_refl _); unfold leaveBound20 Wire; omega
          · exact hr ▸ (by unfold leaveBound20 Wire; omega))
        0 _ (fun i _ hi => hsw i (by omega))
        (fun i _ hi => by
          split_ifs
          · unfold leaveBound20 Wire; omega
          · exact hbk _ (by omega))))
      (leaveBound20_xsG fun r hr => hhi r (List.mem_reverse.mp hr))) ?_)
      (leaveBound20_xsG hseq2))
      (leaveBound20_chainG _ _ _ (fun g hg' r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
          rcases hg' with rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hr
          · rcases hr with rfl | rfl <;> (unfold leaveBound20 Wire; omega)
          · exact hr ▸ (by unfold leaveBound20 Wire; omega))
        0 _ (fun i _ hi => by unfold leaveBound20 Wire; omega) (fun i _ hi => by unfold leaveBound20 Wire; omega)))
      (leaveBound20_xsG fun r hr => hseq2 r (List.mem_reverse.mp hr))) ?_
    · intro g hg' r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl <;> simp only [Gate.wires, List.mem_singleton] at hr <;> (rw [hr]; unfold leaveBound20 Wire; omega)
    · intro g hg' r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl | rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
        rcases hr with rfl | rfl | rfl <;> (unfold leaveBound20 Wire; omega)
    · intro g hg' r hr; simp only [List.mem_singleton] at hg'; subst hg'
      simp only [Gate.wires, List.mem_singleton] at hr; rw [hr]; unfold leaveBound20 Wire; omega
  have h15 : AllW (leaveBound20 (start20 j)) (leaveLowClose20 (start20 j)) := by
    unfold leaveLowClose20
    refine leaveBound20_app (leaveBound20_app (leaveBound20_xsG fun r hr => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at hi; unfold leaveBound20 Wire; omega) ?_) ?_
    · intro g hg' r hr; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg'; rw [List.mem_range] at hi
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> (unfold leaveBound20 Wire; omega)
    · intro g hg' r hr; obtain ⟨i, hi, hgm⟩ := List.mem_flatMap.mp hg'; rw [List.mem_range] at hi
      simp only [cswapG, List.mem_cons, List.not_mem_nil, or_false] at hgm
      rcases hgm with rfl | rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
        rcases hr with rfl | rfl | rfl <;> (unfold leaveBound20 Wire; omega)
  have h16 : AllW (leaveBound20 (start20 j)) (leaveClose20 (start20 j)) := by
    unfold leaveClose20 closeFlag20
    have hrecs_bd : ∀ k : Fin 10, (closeRecs20 (start20 k)).all (fun r => decide ((r : Nat) + start20 k ≤ 2069)) = true := by
      decide +kernel
    refine leaveBound20_app (Shadow7.allW_parityG _ _ _ _
      (by unfold leaveBound20 Wire; omega) (by unfold leaveBound20 Wire; omega)
      (by unfold leaveBound20 Wire start20; have := j.isLt; omega)
      (fun r hr => by have h' := of_decide_eq_true (List.all_eq_true.mp (hrecs_bd j) r hr); exact h')) ?_
    · intro g hg' r hr
      obtain ⟨p, hp, hgm⟩ := List.mem_flatMap.mp hg'
      have hp' : leaveBound20 (start20 j) p.1 ∧ leaveBound20 (start20 j) p.2 := by
        simp only [movesP20, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with ⟨k, hk, rfl⟩ | hfl
        · refine ⟨hbk _ (by omega), ?_⟩
          have hbt2 : bTopP (start20 j + 20) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
          dsimp only; unfold leaveBound20 Wire; omega
        · rcases hfl with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by unfold leaveBound20 Wire; omega, by unfold leaveBound20 Wire; omega⟩
      simp only [swapG, List.mem_cons, List.not_mem_nil, or_false] at hgm
      rcases hgm with rfl | rfl | rfl <;> simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
        rcases hr with rfl | rfl
      · exact hp'.1
      · exact hp'.2
      · exact hp'.2
      · exact hp'.1
      · exact hp'.1
      · exact hp'.2
  exact leaveBound20_app (leaveBound20_app (leaveBound20_app (leaveBound20_app hfix h13) h14) h15) h16

attribute [local irreducible] run barrel20 GateMirror.forward leaveBefore20 leaveAfter20 in
theorem leave20_keeps_mirror (j : Fin 10) (q : Wire) (lo : 2070 ≤ (q : Nat) + start20 j) (m : List Bool) (s : State) :
    (run (leaveP20 j) m s).basis q = s.basis q := by
  have hg := geom20_facts j; dsimp only at hg
  have he0 := leaveBound20_e0 j
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  have hbk (i : Nat) (hi : i < wpP20 (start20 j) + 20) : leaveBound20 (start20 j) (bankW20 (start20 j) i) := by
    rcases bank20_cases j hi with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
      (unfold leaveBound20; try rw [eb]; unfold Wire at *; omega)
  refine run_preserves_outside (leaveP20 j) m s q (fun hm => ?_)
  unfold leaveP20 at hm; simp only [wires_append, Finset.mem_union] at hm
  have hle : leaveBound20 (start20 j) q := by
    rcases hm with (h | h) | h
    · exact (allW_programs (leaveBefore20_bound j)).1 q h
    · rcases barrel20_wires j false q h with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩ | ht
      · exact hbk i (by omega)
      · have hp : poolW20 (start20 j) (22 + k) = 1625 + k := by unfold poolW20; rw [if_pos (by omega)]; unfold Wire; omega
        unfold leaveBound20; rw [hp]; unfold Wire; omega
      · have tr := tagsP20_range q ht; unfold leaveBound20 Wire at *; omega
    · exact (allW_programs (leaveAfter20_bound j)).1 q h
  unfold leaveBound20 at hle; unfold Wire at hle lo; omega

private theorem sig20_moved (i q : Nat) (h : (1301 ≤ q ∧ q ≤ 1044 + i) ∨ (2069 ≤ q + i ∧ q ≤ 1812)) :
    OB5.sig i q = 3113 - q := by
  rw [OB5.sig_nat]; unfold OB5.sigNat; rw [if_pos h]

private theorem sig20_kept (i q : Nat) (h1 : ¬ (1301 ≤ q ∧ q ≤ 1044 + i)) (h2 : ¬ (2069 ≤ q + i ∧ q ≤ 1812)) :
    OB5.sig i q = q := by
  rw [OB5.sig_nat]; unfold OB5.sigNat; rw [if_neg (by omega)]

private theorem prevScratch20_bounds_local (j : Fin 10) {q : Wire} (hq : q ∈ prevScratch20 j) :
    1556 ≤ (q : Nat) ∧ (q : Nat) < 1700 := by
  unfold prevScratch20 at hq
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceIte, Archive150.scratch, List.mem_map, List.mem_range] at hq
    obtain ⟨k, hk, rfl⟩ := hq
    unfold archScratch150; split_ifs <;> (unfold Wire; omega)
  · simp only [h0, ↓reduceIte, ArchiveJ20.scratch, List.mem_map, List.mem_range] at hq
    obtain ⟨k, hk, rfl⟩ := hq
    unfold archScratch20; dsimp only; split_ifs <;> (unfold Wire; omega)

private theorem admin20_away (j : Fin 10) (q : Wire)
    (hq : (1301 ≤ (q : Nat) ∧ (q : Nat) ≤ 1063 + start20 j) ∨
          (2070 ≤ (q : Nat) + start20 j ∧ (q : Nat) ≤ 1812 ∧
           ¬ (2070 ≤ (q : Nat) + start20 j ∧ (q : Nat) + start20 j < 2070 + prevLen20 j))) :
    q ∉ support20 j ++ prevRawPortsList20 j := by
  have hg := geom20_facts j; dsimp only at hg
  intro mem
  rw [List.mem_append] at mem
  rcases mem with mem | mem
  · simp only [support20, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false] at mem
    obtain ⟨v, ⟨v1, v2⟩, e | e⟩ := mem
    · have hv : start20 j - prevLen20 j ≤ v ∧ v < start20 j := by
        by_cases h0 : j.val = 0
        · have hs0 : start20 j = 165 := by simp [start20, h0]
          simp only [prevLen20, h0, ↓reduceIte, hs0] at v1 v2 ⊢; omega
        · simp only [prevLen20, h0, ↓reduceIte] at v1 v2 ⊢; omega
      rw [sig20_kept _ _ (by simp only [base]; omega) (by simp only [base]; omega)] at e
      simp only [base, Wire] at *; omega
    · have hv : start20 j - prevLen20 j ≤ v ∧ v < start20 j := by
        by_cases h0 : j.val = 0
        · have hs0 : start20 j = 165 := by simp [start20, h0]
          simp only [prevLen20, h0, ↓reduceIte, hs0] at v1 v2 ⊢; omega
        · simp only [prevLen20, h0, ↓reduceIte] at v1 v2 ⊢; omega
      by_cases mv : 1301 ≤ 1044 + v
      · rw [sig20_moved _ _ (Or.inl ⟨by simp only [base]; omega, by simp only [base]; omega⟩)] at e
        simp only [base, Wire] at *; omega
      · rw [sig20_kept _ _ (by simp only [base]; omega) (by simp only [base]; omega)] at e
        simp only [base, Wire] at *; omega
  · rw [prevRaw_split, List.mem_append] at mem
    rcases mem with mem | mem
    · have hhead : prevRawHead20 j = cellsLoadP (start20 j) ++ [e0P20 (start20 j) + 6, e0P20 (start20 j) + 7, e0P20 (start20 j) + 8] := by
        unfold prevRawHead20
        by_cases h0 : j.val = 0
        · simp only [h0, ↓reduceIte, Archive150.rawHead, Archive150.flagBase]
          rw [show start20 j = 165 by simp [start20, h0]]
        · simp only [h0, ↓reduceIte, ArchiveJ20.rawHead, ArchiveJ20.endTick, ArchiveJ20.flagBase]
          have hpv : (prev20 j).val = j.val - 1 := rfl
          have he : start20 (prev20 j) + 20 = start20 j := by unfold start20; rw [hpv]; omega
          have hn : nextE0_20 (start20 (prev20 j)) = e0P20 (start20 j) := by
            unfold nextE0_20; rw [he, if_pos (by omega)]
          rw [he, hn]
      rw [hhead, cellsLoadP] at mem
      simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with ⟨k, hk, e | e⟩ | e
      · simp only [Wire] at *; omega
      · by_cases mv : 1301 ≤ start20 j + 1034 + k
        · rw [sig20_moved _ _ (Or.inl ⟨mv, by omega⟩)] at e
          have hpl : 10 ≤ prevLen20 j := by unfold prevLen20; split_ifs <;> decide
          simp only [Wire] at *; omega
        · rw [sig20_kept _ _ (by omega) (by omega)] at e
          simp only [Wire] at *; omega
      · have hsum := (leaveBound20_e0 j).1
        rcases e with e | e | e <;> (simp only [Wire] at *; omega)
    · have sb := prevScratch20_bounds_local j mem
      unfold Wire at *
      rcases hq with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega

attribute [local irreducible] run SkywalkNat.step enterP20 body20 withArchive20 nextWindow20 in
theorem mirror_origin20 (j : Fin 10) (d : Bool) (raw s : State) (m t : List Bool) (neg far long : Bool)
    (packed : PackedCut (EnterJ20.lowerPairs j) (EnterJ20.upperPairs j) (EnterJ20.gate j) (EnterJ20.flagN j)
      (EnterJ20.flagF j) (EnterJ20.flagU j) neg far long
      (pullState (EnterJ20.pull j) raw) (eraseSites (EnterJ20.pending j) s))
    (q : Wire) (lo : 2070 ≤ (q : Nat) + start20 j) (hi : (q : Nat) ≤ 1812) :
    let history := run (body20 j (withArchive20 j d)) t (run (enterP20 j) m s)
    history.basis q = (WideReference20.origin (start20 j) (prevLen20 j) 20 raw history).basis q := by
  intro history
  have hg := geom20_facts j; dsimp only at hg
  have f := EnterJ20.frame j
  have ext : ¬ WideReference20.Box20 (start20 j) 20 q := by
    unfold WideReference20.Box20
    rw [show start20 j + 20 - 1 = start20 j + 19 by omega,
      route_rail20 (start20 j) (by omega), route_rail20 (start20 j + 19) (by omega)]
    have hR : railP (start20 j) ≤ 258 ∧ railP (start20 j + 19) ≤ 258 := by
      unfold railP; constructor <;> split_ifs <;> omega
    unfold Wire at *; omega
  have wn : windowNet20 j q = 3113 - q := by
    show OB5.sig (start20 j + 19) q = _
    exact sig20_moved _ _ (Or.inr ⟨by unfold Wire at *; omega, hi⟩)
  have free : ¬ MayTouch20 j (windowNet20 j q) := by
    rw [wn]; unfold MayTouch20; simp only [shape20, smallBits20, Wire] at *; omega
  have port : q ∉ EnterJ20.ports j := fun mem => by
    have r := EnterJ20.portsRegion j mem
    have hsum : e0P20 (start20 j) + start20 j ≤ 2045 := by
      have : ∀ m : Fin 10, e0P20 (start20 m) + start20 m ≤ 2045 := by decide +kernel
      exact this j
    simp only [EnterJ20.h20, e0P20, Wire] at *; omega
  apply WideReference20.box_origin20 (by omega) (by decide) (by omega) ext raw history
  intro notSite
  have notAdmin : q ∉ support20 j ++ prevRawPortsList20 j := by
    by_cases hprev_band : 2070 ≤ (q : Nat) + start20 j ∧ (q : Nat) + start20 j < 2070 + prevLen20 j
    · exfalso; apply notSite
      rw [WideReference20.mem_sites (by omega), show start20 j + 20 - 1 = start20 j + 19 by omega,
        show OB5.sig (start20 j + 19) q = 3113 - q from wn]
      have hpl : prevLen20 j ≤ start20 j := by unfold prevLen20; split_ifs <;> omega
      unfold WideReference20.oldSites
      refine List.mem_flatMap.mpr ⟨2069 - (q : Nat), List.mem_range'_1.mpr ⟨by unfold Wire at *; omega, by unfold Wire at *; omega⟩, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, base]; right; unfold Wire at *; omega
    · exact admin20_away j q (Or.inr ⟨lo, hi, hprev_band⟩)
  have stay := ext_head20 (enterP20 j) j (withArchive20 j d) (support20 j ++ prevRawPortsList20 j) s m t q
    free (EnterJ20.notWire j port) notAdmin (admin_cover20 j d)
  have hpend_lt : ∀ p ∈ EnterJ20.pending j, (p : Nat) + start20 j < 2070 := by
    have : ∀ m : Fin 10, ∀ p ∈ EnterJ20.pending m, (p : Nat) + start20 m < 2070 := by decide +kernel
    exact this j
  have hflags_lt : (EnterJ20.flagN j : Nat) + start20 j < 2070 ∧
      (EnterJ20.flagF j : Nat) + start20 j < 2070 ∧ (EnterJ20.flagU j : Nat) + start20 j < 2070 := by
    have : ∀ m : Fin 10, (EnterJ20.flagN m : Nat) + start20 m < 2070 ∧
        (EnterJ20.flagF m : Nat) + start20 m < 2070 ∧ (EnterJ20.flagU m : Nat) + start20 m < 2070 := by decide +kernel
    exact this j
  have hn : q ≠ EnterJ20.flagN j := fun e => by rw [e] at lo; unfold Wire at *; omega
  have hf : q ≠ EnterJ20.flagF j := fun e => by rw [e] at lo; unfold Wire at *; omega
  have hu : q ≠ EnterJ20.flagU j := fun e => by rw [e] at lo; unfold Wire at *; omega
  have hi' : q ∉ RailPair.sites (EnterJ20.upperPairs j) := fun mm => by
    have u := EnterJ20.upperSites j mm; unfold Wire at *; omega
  have pend : q ∉ EnterJ20.pending j := fun mem => by have := hpend_lt q mem; unfold Wire at *; omega
  have old := packed.unchanged q hn hf hu hi'
  rw [stay]
  simpa only [eraseSites, if_neg pend, EnterJ20.pull] using old

attribute [local irreducible] run SkywalkNat.step enterP20 body20 withArchive20 nextWindow20 in
theorem band_clean20 (j : Fin 10) (d : Bool) (x p : Nat) (good : Bounds x p) (raw s : State) (m : List Bool)
    (domain : Domain (start20 j) x p raw) (neg far long : Bool)
    (cut : PackedCut (EnterJ20.lowerPairs j) (EnterJ20.upperPairs j) (EnterJ20.gate j) (EnterJ20.flagN j)
      (EnterJ20.flagF j) (EnterJ20.flagU j) neg far long
      (pullState (EnterJ20.pull j) raw) (eraseSites (EnterJ20.pending j) s)) :
    ∀ q : Nat, 1301 ≤ q → q ≤ 1063 + start20 j → (run (nextWindow20 j d) m s).basis q = false := by
  intro q lo hi
  have hg := geom20_facts j; dsimp only at hg
  have f := EnterJ20.frame j
  have split : run (nextWindow20 j d) m s = run (body20 j (withArchive20 j d))
      (m.drop (measurementCount (enterP20 j))) (run (enterP20 j) m s) := by
    simp only [nextWindow20, window20, run_append, run_take]
  rw [split]
  have wn : windowNet20 j q = 3113 - q := by
    show OB5.sig (start20 j + 19) q = _
    exact sig20_moved _ _ (Or.inl ⟨lo, by omega⟩)
  have free : ¬ MayTouch20 j (windowNet20 j q) := by
    rw [wn]; unfold MayTouch20; simp only [shape20, smallBits20, Wire] at *; omega
  have port : (q : Wire) ∉ EnterJ20.ports j := fun mem => by
    have r := EnterJ20.portsRegion j mem; simp only [EnterJ20.h20, Wire] at *; omega
  have notAdmin := admin20_away j q (Or.inl ⟨lo, hi⟩)
  rw [ext_head20 (enterP20 j) j (withArchive20 j d) _ s m _ q free (EnterJ20.notWire j port) notAdmin (admin_cover20 j d)]
  have hn : (q : Wire) ≠ EnterJ20.flagN j := by unfold EnterJ20.flagN EnterJ20.h20; unfold Wire; omega
  have hf : (q : Wire) ≠ EnterJ20.flagF j := by unfold EnterJ20.flagF EnterJ20.h20; unfold Wire; omega
  have hu : (q : Wire) ≠ EnterJ20.flagU j := by unfold EnterJ20.flagU EnterJ20.h20; unfold Wire; omega
  have hi' : (q : Wire) ∉ RailPair.sites (EnterJ20.upperPairs j) := fun mm => by
    have u := EnterJ20.upperSites j mm; unfold Wire at *; omega
  have pend : (q : Wire) ∉ EnterJ20.pending j := fun mem => by
    simp only [EnterJ20.pending, List.mem_cons, List.not_mem_nil, or_false, EnterJ20.h20, Wire] at mem
    rcases mem with h | h | h <;> omega
  have old := cut.unchanged q hn hf hu hi'
  have e1 : s.basis q = (eraseSites (EnterJ20.pending j) s).basis q := by simp [eraseSites, pend]
  rw [e1, old]
  show raw.basis (OB5.sig (start20 j - 1) q) = false
  by_cases mv : q ≤ 1043 + start20 j
  · rw [sig20_moved _ _ (Or.inl ⟨lo, by omega⟩)]
    have c := WideReference.full_carry (start20 j) 0 x p (by omega) good raw domain [] (3113 - q) (by omega) (by omega)
    simpa only [WideReference.span, run] using c
  · rw [sig20_kept _ _ (by omega) (by omega)]
    have qid : q = base (1028 + (q - 1044)) := by simp only [base, Wire]; omega
    rw [qid]
    exact WideReference.future_history (show start20 j ≤ q - 1044 by omega) (by omega) domain

/-! ### Section 2: `assembleCut20_next` & `assembleCut20_reentry` -/

theorem assembleCut20_next (j k : Fin 10) (hk : k.val = j.val + 1) (s o : State) (neg far long : Bool)
    (phase : s.phase = o.phase)
    (sign : s.basis (EnterJ20.flagN k) = neg)
    (mode : s.basis (EnterJ20.flagF k) = far)
    (side : s.basis (EnterJ20.flagU k) = long)
    (low : ∀ i : Fin (sbP20 (start20 k) + 22),
      s.basis (start20 k + 16 + i.val) = o.basis (start20 k + 16 + i.val) ∧
      s.basis (786 + i.val) = o.basis (786 + i.val))
    (high : ∀ i : Fin (wpP20 (start20 k) - 2),
      s.basis (start20 k + EnterJ20.h20 k + 33 + i.val) = false ∧
      s.basis (EnterJ20.h20 k + 803 + i.val) =
        (if o.basis (EnterJ20.gate k) then o.basis (EnterJ20.h20 k + 803 + i.val)
         else o.basis (start20 k + EnterJ20.h20 k + 33 + i.val)))
    (ext : ∀ q : Wire, ¬ WideReference20.Box20 (start20 j) 20 q → ¬ leftovers20 j q →
      ¬ (2070 ≤ (q : Nat) + start20 j ∧ (q : Nat) ≤ 1812) → s.basis q = o.basis q)
    (mirror : ∀ q : Nat, 2070 ≤ q + start20 j → q ≤ 1812 → s.basis q = o.basis q)
    (left : ∀ q, leftovers20 j q → s.basis q = o.basis q)
    (clear : ∀ q ∈ zeros20 j, s.basis q = false)
    (carry : ∀ q : Nat, 1556 ≤ q → q + start20 j ≤ 2049 → q ≤ 1812 → o.basis q = false) :
    PackedCut (EnterJ20.lowerPairs k) (EnterJ20.upperPairs k) (EnterJ20.gate k) (EnterJ20.flagN k)
      (EnterJ20.flagF k) (EnterJ20.flagU k) neg far long o (eraseSites (EnterJ20.pending k) s) := by
  have hg := geom20_facts j; dsimp only at hg
  have hgk := geom20_facts k; dsimp only at hgk
  have hs : start20 k = start20 j + 20 := by unfold start20; omega
  have hne : nextE0_20 (start20 j) = e0P20 (start20 k) := by
    unfold nextE0_20; rw [← hs, if_pos (by omega)]
  have h19 : railP (start20 j + 19) ≤ railP (start20 j + 20) + 1 ∧ railP (start20 j + 20) ≤ railP (start20 j) ∧
      railP (start20 j + 19) ≤ railP (start20 j) ∧
      railP (start20 j + 20) = sbP20 (start20 k) + 20 + wpP20 (start20 k) ∧
      (railP (start20 j + 20) < railP (start20 j) → railP (start20 j + 19) = railP (start20 j + 20) + 1) := by
    have : ∀ m : Fin 10, railP (start20 m + 19) ≤ railP (start20 m + 20) + 1 ∧ railP (start20 m + 20) ≤ railP (start20 m) ∧
        railP (start20 m + 19) ≤ railP (start20 m) ∧
        (m.val < 9 → railP (start20 m + 20) = sbP20 (start20 m + 20) + 20 + wpP20 (start20 m + 20)) ∧
        (railP (start20 m + 20) < railP (start20 m) → railP (start20 m + 19) = railP (start20 m + 20) + 1) := by decide +kernel
    have h := this j; exact ⟨h.1, h.2.1, h.2.2.1, by rw [hs]; exact h.2.2.2.1 (by have := k.isLt; omega), h.2.2.2.2⟩
  have away (q : Wire) (small : q < 1556) : (eraseSites (EnterJ20.pending k) s).basis q = s.basis q := by
    have no : q ∉ EnterJ20.pending k := by
      simp only [EnterJ20.pending, List.mem_cons, List.not_mem_nil, or_false, EnterJ20.h20, Wire] at *; omega
    simp [eraseSites, no]
  have flagOff (q : Wire) (hq : q = EnterJ20.flagN k ∨ q = EnterJ20.flagF k ∨ q = EnterJ20.flagU k) :
      (eraseSites (EnterJ20.pending k) s).basis q = s.basis q := by
    have no : q ∉ EnterJ20.pending k := by
      simp only [EnterJ20.pending, EnterJ20.flagN, EnterJ20.flagF, EnterJ20.flagU,
        List.mem_cons, List.not_mem_nil, or_false, EnterJ20.h20, Wire] at *
      rcases hq with rfl | rfl | rfl <;> omega
    simp [eraseSites, no]
  refine ⟨phase, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [flagOff _ (Or.inl rfl)]; exact sign
  · rw [flagOff _ (Or.inr (Or.inl rfl))]; exact mode
  · rw [flagOff _ (Or.inr (Or.inr rfl))]; exact side
  · intro pair mem
    simp only [EnterJ20.lowerPairs, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> dsimp only <;>
    · rw [away _ (by unfold EnterJ20.h20 Wire; omega), away _ (by unfold EnterJ20.h20 Wire; omega)]
      first
      | exact (show _ from by
          have l := low ⟨sbP20 (start20 k) + 20, by omega⟩; dsimp only at l
          rw [show start20 k + 16 + (sbP20 (start20 k) + 20) = start20 k + EnterJ20.h20 k + 31 by unfold EnterJ20.h20; omega,
            show 786 + (sbP20 (start20 k) + 20) = EnterJ20.h20 k + 801 by unfold EnterJ20.h20; omega] at l
          exact l)
      | exact (show _ from by
          have l := low ⟨sbP20 (start20 k) + 21, by omega⟩; dsimp only at l
          rw [show start20 k + 16 + (sbP20 (start20 k) + 21) = start20 k + EnterJ20.h20 k + 32 by unfold EnterJ20.h20; omega,
            show 786 + (sbP20 (start20 k) + 21) = EnterJ20.h20 k + 802 by unfold EnterJ20.h20; omega] at l
          exact l)
  · intro pair mem
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem; rw [List.mem_range] at hi; dsimp only
    rw [away _ (by unfold EnterJ20.h20 Wire; omega), away _ (by unfold EnterJ20.h20 Wire; omega)]
    exact high ⟨i, hi⟩
  · intro q notN notF notU notLo notHi
    have hflk : EnterJ20.flagN k = e0P20 (start20 k) + 5 ∧ EnterJ20.flagF k = e0P20 (start20 k) + 3 ∧
        EnterJ20.flagU k = e0P20 (start20 k) + 4 ∧
        EnterJ20.pending k = [e0P20 (start20 k) + 6, e0P20 (start20 k) + 7, e0P20 (start20 k) + 8] := by
      have : ∀ m : Fin 10, EnterJ20.flagN m = e0P20 (start20 m) + 5 ∧ EnterJ20.flagF m = e0P20 (start20 m) + 3 ∧
          EnterJ20.flagU m = e0P20 (start20 m) + 4 ∧
          EnterJ20.pending m = [e0P20 (start20 m) + 6, e0P20 (start20 m) + 7, e0P20 (start20 m) + 8] := by decide +kernel
      exact this k
    by_cases pend : q ∈ EnterJ20.pending k
    · have r : 1556 ≤ (q : Nat) ∧ (q : Nat) + start20 j ≤ 2049 ∧ (q : Nat) ≤ 1812 := by
        have hsum : e0P20 (start20 k) + start20 j ≤ 2035 := by
          have := (leaveBound20_e0 j).2; rwa [hne] at this
        have hlo : 1652 ≤ e0P20 (start20 k) ∧ e0P20 (start20 k) ≤ 1742 := ⟨hgk.2.2.2.2.1, hgk.2.2.2.2.2.1⟩
        rw [hflk.2.2.2] at pend
        simp only [List.mem_cons, List.not_mem_nil, or_false] at pend
        rcases pend with rfl | rfl | rfl <;> (unfold Wire at *; omega)
      simp [eraseSites, pend, carry q r.1 r.2.1 r.2.2]
    simp only [eraseSites, if_neg pend]
    by_cases lf : leftovers20 j q
    · exact left q lf
    have lf' := lf; unfold leftovers20 releasedSite20 at lf'; simp only [not_or, not_and] at lf'
    by_cases inBox : WideReference20.Box20 (start20 j) 20 q
    · have inBox' := inBox; unfold WideReference20.Box20 at inBox'
      rw [show start20 j + 20 - 1 = start20 j + 19 by omega,
        route_rail20 (start20 j) (by omega), route_rail20 (start20 j + 19) (by omega)] at inBox'
      by_cases hc : 1556 ≤ (q : Nat)
      · have top : (q : Nat) + start20 j ≤ 2049 ∧ (q : Nat) ≤ 1812 := by
          unfold Wire at *; rcases inBox' with h | h | h | h <;> omega
        rw [carry q hc top.1 top.2]
        apply clear q
        simp only [zeros20, List.mem_append, List.mem_range'_1, hne]
        rw [hflk.1] at notN; rw [hflk.2.1] at notF; rw [hflk.2.2.1] at notU; rw [hflk.2.2.2] at pend
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at pend
        unfold Wire at hc top notN notF notU pend
        rcases Nat.lt_or_ge q (e0P20 (start20 k) + 3) with hlt | hlt
        · left; left; omega
        · left; right; omega
      · have hrails : (start20 k + 16 ≤ (q : Nat) ∧ (q : Nat) < start20 k + EnterJ20.h20 k + 31 + wpP20 (start20 k)) ∨
            (786 ≤ (q : Nat) ∧ (q : Nat) < EnterJ20.h20 k + 801 + wpP20 (start20 k)) := by
          have hh20k : EnterJ20.h20 k = sbP20 (start20 k) + 5 := rfl
          have hbtop_k : bTopP (start20 k) = 785 + railP (start20 k) := by
            have : ∀ m : Fin 10, bTopP (start20 m) = 785 + railP (start20 m) := by decide +kernel
            exact this k
          rw [← hs] at h19 lf'
          rw [hh20k]; unfold Wire at *; rcases inBox' with h | h | h | h <;> omega
        rcases hrails with ⟨a1, a2⟩ | ⟨b1, b2⟩
        · by_cases lo : (q : Nat) < start20 k + EnterJ20.h20 k + 33
          · have l := (low ⟨q - (start20 k + 16), by unfold EnterJ20.h20 Wire at *; omega⟩).1; dsimp only at l
            rwa [show start20 k + 16 + ((q : Nat) - (start20 k + 16)) = q by unfold Wire at *; omega] at l
          · exfalso; apply notHi
            simp only [RailPair.sites, EnterJ20.upperPairs, List.mem_flatMap, List.mem_map, List.mem_range]
            exact ⟨_, ⟨q - (start20 k + EnterJ20.h20 k + 33), by unfold EnterJ20.h20 Wire at *; omega, rfl⟩,
              by simp only [List.mem_cons]; left; unfold Wire at *; omega⟩
        · by_cases lo : (q : Nat) < EnterJ20.h20 k + 803
          · have l := (low ⟨q - 786, by unfold EnterJ20.h20 Wire at *; omega⟩).2; dsimp only at l
            rwa [show 786 + ((q : Nat) - 786) = q by unfold Wire at *; omega] at l
          · exfalso; apply notHi
            simp only [RailPair.sites, EnterJ20.upperPairs, List.mem_flatMap, List.mem_map, List.mem_range]
            exact ⟨_, ⟨q - (EnterJ20.h20 k + 803), by unfold EnterJ20.h20 Wire at *; omega, rfl⟩,
              by simp only [List.mem_cons, List.mem_singleton]; right; unfold Wire at *; omega⟩
    · by_cases mi : 2070 ≤ (q : Nat) + start20 j ∧ (q : Nat) ≤ 1812
      · exact mirror q mi.1 mi.2
      · exact ext q inBox lf mi


/-! ### Section 3: `endpoint20_next` & `endpoint20_reentry` -/

theorem flagEq20 (g sg : Bool) (u v : Int) : (SkywalkRails.encode g sg u v).g = g := by cases g <;> rfl

theorem both20 (P Q : Prop) [Decidable P] [Decidable Q] : (decide P && decide Q) = decide (P ∧ Q) := by
  by_cases a : P <;> by_cases b : Q <;> simp [a, b]

theorem rail_step20 (j : Fin 10) :
    railP (start20 j + 20) ≤ railP (start20 j + 19) ∧
    railP (start20 j + 19) ≤ railP (start20 j) ∧
    railP (start20 j + 20) ≤ railP (start20 j) ∧
    start20 j + 35 + railP (start20 j + 20) ≤ 529 ∧
    (railP (start20 j + 20) < railP (start20 j) →
      railP (start20 j + 19) = railP (start20 j + 20) + 1 ∧
      start20 j + 36 + railP (start20 j + 20) ≤ 529) := by
  revert j; decide +kernel

theorem origin_phase20 (s prevLen curLen x p : Nat) (lim : s + curLen ≤ 512) (good : Bounds x p)
    (raw history : State) (dom : Domain s x p raw) :
    (WideReference20.origin s prevLen curLen raw history).phase = raw.phase := by
  obtain ⟨ref, same, stage⟩ := dom
  have match' := fixed_span s s curLen (Nat.le_refl _) lim raw ref [] same
  exact match'.1.trans ((span_phase s curLen x p lim good ref [] stage).trans same.1.symm)

attribute [local irreducible] run SkywalkNat.step nextWindow20 enterP20 body20 withArchive20 leaveP20 in
theorem endpoint20_next (j k : Fin 10) (hk : k.val = j.val + 1) (d : Bool) (x p : Nat) (good : Bounds x p)
    (raw s : State) (m n : List Bool) (domain : Domain (start20 j) x p raw) (G S : Bool)
    (cut : PackedCut (EnterJ20.lowerPairs j) (EnterJ20.upperPairs j) (EnterJ20.gate j) (EnterJ20.flagN j)
      (EnterJ20.flagF j) (EnterJ20.flagU j) (PortalValues.negative S (unsigned (start20 j) x p).u)
      (decide (Shadow.far (sbP20 (start20 j)) 20 (unsigned (start20 j) x p)))
      (decide (Shadow.far (sbP20 (start20 j)) 20 (unsigned (start20 j) x p) ∧
        2 ^ sbP20 (start20 j) ≤ (unsigned (start20 j) x p).u))
      (pullState (EnterJ20.pull j) raw) (eraseSites (EnterJ20.pending j) s))
    (input : SkywalkIntegerInput (EnterJ20.lay j)
      (SkywalkRails.encode G S (unsigned (start20 j) x p).u (unsigned (start20 j) x p).v).a
      (SkywalkRails.encode G S (unsigned (start20 j) x p).u (unsigned (start20 j) x p).v).b G raw.basis)
    (scratch : ∀ r : Fin 157, 23 ≤ r.val →
      let pre := run (enterP20 j) m s
      let tape := m.drop (measurementCount (enterP20 j))
      (run (packProg20 j d) (tape.drop (measurementCount (routed20 j 0 1))) (run (routed20 j 0 1) tape pre)).basis
        (prevRawPorts20 j r) = false)
    (past : SkywalkNat.State) (pg ps cross : Bool) (po : past.v % 2 = 1)
    (pm : PrevSmall20 j past) (prior : PrevPast20 j past pg ps cross s) :
    let v := run (nextWindow20 j d) m s
    let out := run (leaveP20 j) n v
    PackedCut (EnterJ20.lowerPairs k) (EnterJ20.upperPairs k) (EnterJ20.gate k) (EnterJ20.flagN k)
      (EnterJ20.flagF k) (EnterJ20.flagU k)
      (PortalValues.negative (flags20 (unsigned (start20 j) x p) G S).2 (unsigned (start20 k) x p).u)
      (decide (Shadow.far (sbP20 (start20 k)) 20 (unsigned (start20 k) x p)))
      (decide (Shadow.far (sbP20 (start20 k)) 20 (unsigned (start20 k) x p) ∧
        2 ^ sbP20 (start20 k) ≤ (unsigned (start20 k) x p).u))
      (pullState (EnterJ20.pull k) (WideReference20.endRaw (start20 j) (prevLen20 j) 20 raw v))
      (eraseSites (EnterJ20.pending k) out) ∧
    PastFacts20 j (ArchiveJ20.rawPorts j) (unsigned (start20 j) x p) G S
      (HighBankSum.crossBit (TrueMiddle20.d j (unsigned (start20 j) x p))) out := by
  have hg := geom20_facts j; dsimp only at hg
  have tg := tail20_geom j; dsimp only at tg
  obtain ⟨st1, st2, st3, st4, st5⟩ := rail_step20 j
  have hs : start20 k = start20 j + 20 := by unfold start20; omega
  have hlt8 : j.val < 9 := by have := k.isLt; omega
  have hprev : prevLen20 j ≤ start20 j := by unfold prevLen20; split_ifs <;> omega
  have adm := admitted20 j d x p good raw s m domain G S cut input scratch past pg ps cross po pm prior
  dsimp only at adm
  let v := run (nextWindow20 j d) m s
  let pre := run (enterP20 j) m s
  let tape := m.drop (measurementCount (enterP20 j))
  have runEq : v = run (body20 j (withArchive20 j d)) tape pre := by
    simp only [v, nextWindow20, window20, run_append, run_take, pre, tape]
  have origIn : InputAt (start20 j) (StockWindowTicket.signedAt (start20 j) x p G S) raw := by
    unfold InputAt StockWindowTicket.signedAt; rw [flagEq20]; exact input
  have carried := WideReference20.stepInput20 (start20 j) (prevLen20 j) (sbP20 (start20 j)) x p hprev (by omega)
    good raw v G S domain origIn adm.1.small.1
  have endpointState : step^[20] (unsigned (start20 j) x p) = unsigned (start20 k) x p := by
    show step^[20] (step^[start20 j] (init x p)) = step^[start20 k] (init x p)
    rw [hs, Nat.add_comm, Function.iterate_add_apply]
  have nextInput : SkywalkIntegerInput (L20 j)
      (SkywalkRails.encode (flags20 (unsigned (start20 j) x p) G S).1 (flags20 (unsigned (start20 j) x p) G S).2
        (step^[20] (unsigned (start20 j) x p)).u (step^[20] (unsigned (start20 j) x p)).v).a
      (SkywalkRails.encode (flags20 (unsigned (start20 j) x p) G S).1 (flags20 (unsigned (start20 j) x p) G S).2
        (step^[20] (unsigned (start20 j) x p)).u (step^[20] (unsigned (start20 j) x p)).v).b
      (flags20 (unsigned (start20 j) x p) G S).1 (WideReference20.endRaw (start20 j) (prevLen20 j) 20 raw v).basis := by
    have c2 := carried.2; unfold InputAt StockWindowTicket.signedAt at c2; rw [flagEq20] at c2
    have eA : step^[20] (unsigned (start20 j) x p) = unsigned (start20 j + 20) x p := hs ▸ endpointState
    rw [eA]; exact c2
  have upper : ∀ q : Nat, a0P20 (start20 j) + 21 ≤ q → q ≤ min (start20 j + 35 + railP (start20 j + 19)) 529 → v.basis q = false :=
    fun q lo hi => runEq ▸ upper_clear20 j d raw s x p domain m tape _ _ _ cut q lo hi
  have hrails := boundaryRails20 j v n (unsigned (start20 j) x p) G S adm.1
    (fun q lo hi => upper q lo (Nat.le_min.mpr ⟨by omega, by omega⟩)) _ nextInput
  have eo : pullState (OB5.sig (start20 j + 19)) (WideReference20.endRaw (start20 j) (prevLen20 j) 20 raw v) =
      WideReference20.origin (start20 j) (prevLen20 j) 20 raw v :=
    WideReference20.endpoint (start20 j) (prevLen20 j) 20 (by omega) raw v
  dsimp only at hrails; rw [eo] at hrails
  have harch := archiveCut20 j v n (unsigned (start20 j) x p) G S adm.1
  have hkept : physicalCells20 j (run (leaveP20 j) n v) = physicalCells20 j v :=
    harch.records.trans adm.1.record.symm
  obtain ⟨_, _, _, _, hflags⟩ := adm.2.2.1
  have hquiet : ∀ q : Nat, e0P20 (start20 j) + 8 ≤ q → q < min 1813 (2050 - start20 j) → v.basis q = false := by
    intro q lo hi
    by_cases h8 : q = e0P20 (start20 j) + 8
    · rw [h8]; simpa using hflags 2
    · by_cases h9 : q = e0P20 (start20 j) + 9
      · rw [h9]; exact adm.2.2.2.1 _ (by simp only [tailTemps20, List.mem_range'_1]; omega)
      · exact adm.2.2.2.1 q (by simp only [tailTemps20, List.mem_range'_1]; omega)
  have hclear := boundaryClean20 j v n (unsigned (start20 j) x p) G S adm.1 hquiet
  have hband := band_clean20 j d x p good raw s m domain _ _ _ cut
  have hrel := releasedActual20 j x p good raw v domain n (fun q hq => by
    rcases hq with ⟨sh, rfl⟩ | ⟨lo, hi⟩
    · have := st5 sh; exact upper _ (by
        have : ∀ r : Fin 10, railP (start20 r + 20) < railP (start20 r) → a0P20 (start20 r) + 21 ≤ start20 r + 36 + railP (start20 r + 20) := by
          decide +kernel
        exact this j sh) (Nat.le_min.mpr ⟨by omega, by omega⟩)
    · exact hband q lo hi) hclear
  have hleft := frameHistory20 j x p good raw v n G S domain origIn adm.1.record hkept hrel
  have pk : pullState (EnterJ20.pull k) (WideReference20.endRaw (start20 j) (prevLen20 j) 20 raw v) =
      WideReference20.origin (start20 j) (prevLen20 j) 20 raw v := by
    simp only [EnterJ20.pull, hs, show start20 j + 20 - 1 = start20 j + 19 by omega]; exact eo
  let u := flags20 (unsigned (start20 j) x p) G S
  let xs := SkywalkTrace.trace 20 (SkywalkRails.encode G S (unsigned (start20 j) x p).u (unsigned (start20 j) x p).v)
  have w := whole20_result j v n (unsigned (start20 j) x p) u.1 u.2 adm.1.small adm.1.odd adm.1.room adm.1.toNumeric20.earlyRoom adm.1.fit
    adm.1.nextFarSmall adm.1.ready adm.1.fresh adm.1.scratch adm.1.temp adm.1.clean adm.1.cPool adm.1.padding
    adm.1.bank adm.1.zero (recordedParity20 j v _ G S adm.1.small adm.1.odd adm.1.record) adm.1.far adm.1.side
    (recordedEvents20 j v _ G S adm.1.small adm.1.odd adm.1.record).2
    xs (SkywalkTrace.trace_length _ _) (certifiedChain20 _ _ _ _ adm.1.small adm.1.odd)
    (firstSwap20 _ _ _ _ adm.1.small adm.1.odd) (recordedEvents20 j v _ G S adm.1.small adm.1.odd adm.1.record).1
    (recordedFlag20 j v _ G S adm.1.small adm.1.odd adm.1.record adm.1.far adm.1.side)
  dsimp only at w
  have hne : nextE0_20 (start20 j) = e0P20 (start20 k) := by
    unfold nextE0_20; rw [← hs, if_pos (by unfold start20; omega)]
  have hnsb : nextSb20 (start20 j) = sbP20 (start20 k) := by
    unfold nextSb20; rw [← hs, if_pos (by unfold start20; omega)]
  have hnwp : nextWp20 (start20 j) = wpP20 (start20 k) := by
    unfold nextWp20; rw [← hs, if_pos (by unfold start20; omega)]
  have hnlen : nextLen20 j = 20 := if_pos hlt8
  have hflk : EnterJ20.flagN k = e0P20 (start20 k) + 5 ∧ EnterJ20.flagF k = e0P20 (start20 k) + 3 ∧
      EnterJ20.flagU k = e0P20 (start20 k) + 4 := by
    have : ∀ m : Fin 10, EnterJ20.flagN m = e0P20 (start20 m) + 5 ∧ EnterJ20.flagF m = e0P20 (start20 m) + 3 ∧
        EnterJ20.flagU m = e0P20 (start20 m) + 4 := by decide +kernel
    exact this k
  refine ⟨?_, harch⟩
  rw [pk]
  refine assembleCut20_next j k hk (run (leaveP20 j) n v) (WideReference20.origin (start20 j) (prevLen20 j) 20 raw v) _ _ _
    (w.1.trans (adm.2.1.trans (cut.phase.trans (origin_phase20 (start20 j) (prevLen20 j) 20 x p (by omega) good raw v domain).symm)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hleft hclear ?_
  · rw [hflk.1, ← hne, ← endpointState]; exact w.2.2.2.1
  · rw [hflk.2.1, ← hne, ← endpointState, ← hnsb]; rw [hnlen] at w; exact w.2.1
  · rw [hflk.2.2, ← hne, ← endpointState, ← hnsb]; rw [hnlen] at w; exact w.2.2.1.trans (both20 _ _)
  · intro i
    have hi : i.val < sbP20 (start20 j) + lowsP20 (start20 j) := by have := i.isLt; omega
    have e : start20 k + 16 + i.val = start20 j + 36 + i.val := by omega
    rw [e]; exact hrails.1 ⟨i.val, hi⟩
  · intro i
    have r := hrails.2 ⟨i.val, hnwp.symm ▸ i.isLt⟩
    have hh20k : EnterJ20.h20 k = sbP20 (start20 k) + 5 := rfl
    have e1 : start20 k + EnterJ20.h20 k + 33 + i.val = a0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val := by
      rw [hh20k]; unfold a0P20; omega
    have e2 : EnterJ20.h20 k + 803 + i.val = b0P20 (start20 j) + lowsP20 (start20 j) - 1 + i.val := by
      rw [hh20k]; unfold b0P20; omega
    have e3 : EnterJ20.gate k = start20 j + 35 := by unfold EnterJ20.gate Wire; omega
    rw [e1, e2, e3]; exact r
  · intro q nb nl nm
    rw [leave20_keeps j q (fun hb => nb (box20_of_leaveBox20 j q hb nm)) n v, runEq]
    unfold leftovers20 releasedSite20 at nl; simp only [not_or, not_and] at nl
    exact agree_origin20 j d raw s m tape _ _ _ cut q nb (by unfold Wire at *; omega) (by unfold Wire at *; omega)
  · intro q lo hi
    rw [leave20_keeps_mirror j q lo n v, runEq]
    exact mirror_origin20 j d raw s m tape _ _ _ cut q lo hi
  · intro q lo hs' hi
    exact WideReference20.carry_origin20 hprev (by decide) (by omega) (by omega) good raw v domain
      (fun q' l u' => sig_fixed (by intro h; simp only [Wire] at *; omega) (by intro h; simp only [Wire] at *; omega))
      q lo (by omega)

end ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
end

-- ==== begin Shadow7Wide20Roundtrip ====
section

namespace ECDSAAdd.Entrant.StairPacket.CRTBarrel.FlagCut
open Partial GateMirror LeaveJ7 LeaveSplice
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem fwd_cons (g : Gate) (gs : List Gate) : GateMirror.forward (g :: gs) = front g :: GateMirror.forward gs := rfl

theorem inv_cons (g : Gate) (gs : List Gate) : GateMirror.inverse (g :: gs) = GateMirror.inverse gs ++ [back g] := by
  simp only [GateMirror.inverse, List.map_cons, List.reverse_cons]

theorem inv_app (a b : List Gate) : GateMirror.inverse (a ++ b) = GateMirror.inverse b ++ GateMirror.inverse a := by
  simp only [GateMirror.inverse, List.map_append, List.reverse_append]

theorem run_nil_append (x y : List Gate) (t : State) :
    run (GateMirror.forward (x ++ y)) [] t = run (GateMirror.forward y) [] (run (GateMirror.forward x) [] t) := by
  simp only [forward_app, run_append, List.drop_nil, List.take_nil]

/-- A fresh flag made from `a ∧ b` holds `b` when `b` implies `a`. -/
theorem make_flag (a b t : Wire) (u : State) (ht : u.basis t = false) (hbt : b ≠ t)
    (imp : u.basis b = true → u.basis a = true) :
    (run (GateMirror.forward [.make a b t]) [] u).basis t = (run (GateMirror.forward [.make a b t]) [] u).basis b := by
  obtain ⟨ph, f⟩ := u
  simp only at ht imp
  simp only [GateMirror.forward, List.map_cons, List.map_nil, front, run, writeBit, Function.update_apply, if_pos rfl,
    if_neg hbt, ht, Bool.false_xor]
  cases hb : f b
  · simp
  · simp [imp hb]

/-- A CNOT twice is the identity. -/
theorem cx_twice (b t : Wire) (u : State) (hbt : b ≠ t) (tape : List Bool) :
    run [.CX b t] tape (run [.CX b t] [] u) = u := by
  obtain ⟨ph, f⟩ := u
  simp only [run, State.mk.injEq, true_and]
  funext q
  by_cases hq : q = t
  · subst hq
    cases h1 : f q <;> cases h2 : f b <;> simp [writeBit, Function.update_apply, hbt, h1, h2]
  · simp [writeBit, Function.update_apply, hq]

/-- When `b` implies `a`, the product `a ∧ b` is `b`: a Toffoli is a CNOT from `b`. -/
theorem ccx_cx (a b t : Wire) (u : State) (imp : u.basis b = true → u.basis a = true) (tape : List Bool) :
    run [.CX b t] tape u = run [.CCX a b t] [] u := by
  have e : (u.basis a && u.basis b) = u.basis b := by
    cases hb : u.basis b
    · simp
    · simp [imp hb]
  simp only [run, e]

theorem ccx_cx_back (a b t : Wire) (u : State) (hbt : b ≠ t) (imp : u.basis b = true → u.basis a = true)
    (tape : List Bool) : run [.CX b t] tape (run [.CCX a b t] [] u) = u := by
  rw [← ccx_cx a b t u imp []]
  exact cx_twice b t u hbt tape

/-- When the target holds `b`, the erasure is a CNOT from `b`. -/
theorem erase_cx (a b t : Wire) (u : State) (hv : u.basis t = u.basis b) (tape : List Bool) :
    run [.CX b t] tape u = run [GateMirror.erase a b t] [] u := by
  obtain ⟨ph, f⟩ := u
  simp only at hv
  simp [GateMirror.erase, run, measureAndCorrect, ECDSAAdd.correct, hv]

theorem erase_cx_back (a b t : Wire) (u : State) (hbt : b ≠ t) (hv : u.basis t = u.basis b) (tape : List Bool) :
    run [.CX b t] tape (run [GateMirror.erase a b t] [] u) = u := by
  rw [← erase_cx a b t u hv []]
  exact cx_twice b t u hbt tape

theorem keeps_of_targets (gs : List Gate) (q : Wire) (h : ∀ g ∈ gs, target g ≠ q) (m : List Bool) (t : State) :
    (run (GateMirror.forward gs) m t).basis q = t.basis q := by
  apply LeaveReadoutFrame.preserved
  rw [LeaveJ7.dest_forward]
  intro hit
  obtain ⟨g, hg, e⟩ := List.mem_map.mp hit
  exact h g hg e

end ECDSAAdd.Entrant.StairPacket.CRTBarrel.FlagCut

namespace ECDSAAdd.Entrant.StairPacket.CRTBarrel.FlagCut4
open Partial GateMirror LeaveJ7 LeaveSplice CRTBarrel.FlagCut
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- An erasure whose target holds the product is the Toffoli. -/
theorem erase_ccx (a b t : Wire) (u : State) (ha : a ≠ t) (hb : b ≠ t) (hv : u.basis t = (u.basis a && u.basis b))
    (tape : List Bool) : run [GateMirror.erase a b t] tape u = run [.CCX a b t] [] u := by
  have d := GateMirror.head_default (.pop a b t) u hv (by simp [GateMirror.proper, ha, hb]) tape
  simp only [front, transition] at d
  rw [d]
  obtain ⟨ph, f⟩ := u
  simp only at hv
  simp [GateMirror.erase, run, measureAndCorrect, ECDSAAdd.correct, hv]

theorem ccx_twice (a b t : Wire) (u : State) (ha : a ≠ t) (hb : b ≠ t) (tape : List Bool) :
    run [.CCX a b t] tape (run [.CCX a b t] [] u) = u := by
  obtain ⟨ph, f⟩ := u
  simp only [run, State.mk.injEq, true_and]
  funext q
  by_cases hq : q = t
  · subst hq
    cases h1 : f q <;> cases h2 : f a <;> cases h3 : f b <;> simp [writeBit, Function.update_apply, ha, hb, h1, h2, h3]
  · simp [writeBit, Function.update_apply, hq]

/-- `replace3` with a fourth replaced middle in front. -/
theorem replace4 (a0 b0 a1 b1 c b2 d b3 e : List Gate) (f0 r0 f1 r1 f2 r2 f3 r3 : Program) (s : State)
    (v : Valid s (a0 ++ (b0 ++ (a1 ++ (b1 ++ (c ++ (b2 ++ (d ++ (b3 ++ e)))))))))
    (same0 : ∀ t, run f0 t (run (GateMirror.forward a0) [] s) =
      run (GateMirror.forward b0) [] (run (GateMirror.forward a0) [] s))
    (back0 : ∀ t, run r0 t (run (GateMirror.forward b0) [] (run (GateMirror.forward a0) [] s)) =
      run (GateMirror.forward a0) [] s)
    (same1 : ∀ t, run f1 t (run (GateMirror.forward (a0 ++ (b0 ++ a1))) [] s) =
      run (GateMirror.forward b1) [] (run (GateMirror.forward (a0 ++ (b0 ++ a1))) [] s))
    (back1 : ∀ t, run r1 t (run (GateMirror.forward b1) [] (run (GateMirror.forward (a0 ++ (b0 ++ a1))) [] s)) =
      run (GateMirror.forward (a0 ++ (b0 ++ a1))) [] s)
    (same2 : ∀ t, run f2 t (run (GateMirror.forward (a0 ++ (b0 ++ (a1 ++ (b1 ++ c))))) [] s) =
      run (GateMirror.forward b2) [] (run (GateMirror.forward (a0 ++ (b0 ++ (a1 ++ (b1 ++ c))))) [] s))
    (back2 : ∀ t, run r2 t (run (GateMirror.forward b2) [] (run (GateMirror.forward (a0 ++ (b0 ++ (a1 ++ (b1 ++ c))))) [] s)) =
      run (GateMirror.forward (a0 ++ (b0 ++ (a1 ++ (b1 ++ c))))) [] s)
    (same3 : ∀ t, run f3 t (run (GateMirror.forward (a0 ++ (b0 ++ (a1 ++ (b1 ++ (c ++ (b2 ++ d))))))) [] s) =
      run (GateMirror.forward b3) [] (run (GateMirror.forward (a0 ++ (b0 ++ (a1 ++ (b1 ++ (c ++ (b2 ++ d))))))) [] s))
    (back3 : ∀ t, run r3 t (run (GateMirror.forward b3) []
      (run (GateMirror.forward (a0 ++ (b0 ++ (a1 ++ (b1 ++ (c ++ (b2 ++ d))))))) [] s)) =
      run (GateMirror.forward (a0 ++ (b0 ++ (a1 ++ (b1 ++ (c ++ (b2 ++ d))))))) [] s) :
    (∀ m, run (GateMirror.forward a0 ++ f0 ++ GateMirror.forward a1 ++ f1 ++ GateMirror.forward c ++ f2 ++
        GateMirror.forward d ++ f3 ++ GateMirror.forward e) m s =
      run (GateMirror.forward (a0 ++ (b0 ++ (a1 ++ (b1 ++ (c ++ (b2 ++ (d ++ (b3 ++ e))))))))) m s) ∧
    (∀ m n, run (GateMirror.inverse e ++ r3 ++ GateMirror.inverse d ++ r2 ++ GateMirror.inverse c ++ r1 ++
        GateMirror.inverse a1 ++ r0 ++ GateMirror.inverse a0) n
      (run (GateMirror.forward a0 ++ f0 ++ GateMirror.forward a1 ++ f1 ++ GateMirror.forward c ++ f2 ++
        GateMirror.forward d ++ f3 ++ GateMirror.forward e) m s) = s) := by
  simp only [run_nil_append] at same1 back1 same2 back2 same3 back3
  obtain ⟨va0, v1⟩ := v.parts
  obtain ⟨vb0, v2⟩ := v1.parts
  obtain ⟨va1, v3⟩ := v2.parts
  obtain ⟨vb1, v4⟩ := v3.parts
  obtain ⟨vc, v5⟩ := v4.parts
  obtain ⟨vb2, v6⟩ := v5.parts
  obtain ⟨vd, v7⟩ := v6.parts
  obtain ⟨vb3, ve⟩ := v7.parts
  have emitted (m : List Bool) : run (GateMirror.forward a0 ++ f0 ++ GateMirror.forward a1 ++ f1 ++ GateMirror.forward c ++ f2 ++
      GateMirror.forward d ++ f3 ++ GateMirror.forward e) m s =
      run (GateMirror.forward e) [] (run (GateMirror.forward b3) [] (run (GateMirror.forward d) []
        (run (GateMirror.forward b2) [] (run (GateMirror.forward c) [] (run (GateMirror.forward b1) []
          (run (GateMirror.forward a1) [] (run (GateMirror.forward b0) [] (run (GateMirror.forward a0) [] s)))))))) := by
    simp only [run_append, run_take, va0.default_run, same0, va1.default_run, same1, vc.default_run, same2, vd.default_run,
      same3]
    exact ve.default_run _
  have old (m : List Bool) : run (GateMirror.forward (a0 ++ (b0 ++ (a1 ++ (b1 ++ (c ++ (b2 ++ (d ++ (b3 ++ e))))))))) m s =
      run (GateMirror.forward e) [] (run (GateMirror.forward b3) [] (run (GateMirror.forward d) []
        (run (GateMirror.forward b2) [] (run (GateMirror.forward c) [] (run (GateMirror.forward b1) []
          (run (GateMirror.forward a1) [] (run (GateMirror.forward b0) [] (run (GateMirror.forward a0) [] s)))))))) := by
    simp only [forward_app, run_append, va0.default_run, vb0.default_run, va1.default_run, vb1.default_run, vc.default_run,
      vb2.default_run, vd.default_run, vb3.default_run]
    exact ve.default_run _
  refine ⟨fun m => (emitted m).trans (old m).symm, ?_⟩
  intro m n
  rw [emitted]
  have undoE (l : List Bool) := ve.undo_run [] l
  have undoD (l : List Bool) := vd.undo_run [] l
  have undoC (l : List Bool) := vc.undo_run [] l
  have undoA1 (l : List Bool) := va1.undo_run [] l
  simp only [run_append, run_take, undoE, back3, undoD, back2, undoC, back1, undoA1, back0]
  exact va0.undo_run [] _

end ECDSAAdd.Entrant.StairPacket.CRTBarrel.FlagCut4

namespace ECDSAAdd.Entrant.StairPacket.CRTBarrel.FlagCut5
open Partial GateMirror LeaveJ7 LeaveSplice CRTBarrel.FlagCut CRTBarrel.FlagCut4
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- With `y` zero, the controlled swap of `x` and `y` is a fresh product copy plus a CNOT. -/
theorem swap_make (t x y : Wire) (u : State) (hxy : x ≠ y) (htx : t ≠ x) (hty : t ≠ y) (hy : u.basis y = false)
    (tape : List Bool) : run [.CCX t x y, .CX y x] tape u = run [.CX x y, .CCX t y x, .CX x y] [] u := by
  obtain ⟨ph, f⟩ := u
  simp only at hy
  simp only [run, State.mk.injEq, true_and]
  funext q
  by_cases hqx : q = x
  · subst hqx
    cases h1 : f q <;> cases h2 : f t <;>
      simp [writeBit, Function.update_apply, hxy, htx, hty, Ne.symm hxy, Ne.symm htx, Ne.symm hty, h1, h2, hy]
  · by_cases hqy : q = y
    · subst hqy
      cases h1 : f x <;> cases h2 : f t <;>
        simp [writeBit, Function.update_apply, hxy, htx, hty, Ne.symm hxy, Ne.symm htx, Ne.symm hty, h1, h2, hy, hqx]
    · simp [writeBit, Function.update_apply, hqx, hqy]

theorem swap_make_back (t x y : Wire) (u : State) (hxy : x ≠ y) (htx : t ≠ x) (hty : t ≠ y) (hy : u.basis y = false)
    (tape : List Bool) :
    run [.CX y x, GateMirror.erase t x y] tape (run [.CX x y, .CCX t y x, .CX x y] [] u) = u := by
  rw [← swap_make t x y u hxy htx hty hy []]
  have split : run [.CX y x, GateMirror.erase t x y] tape (run [.CCX t x y, .CX y x] [] u) =
      run [GateMirror.erase t x y] tape (run [.CX y x] [] (run [.CCX t x y, .CX y x] [] u)) := by
    rw [show [Instr.CX y x, GateMirror.erase t x y] = [Instr.CX y x] ++ [GateMirror.erase t x y] from rfl, run_append]
    rfl
  rw [split]
  have pr : proper (Gate.pop t x y) = true := by simp [GateMirror.proper, hty, hxy]
  obtain ⟨ph, f⟩ := u
  simp only at hy
  have val : ValueOK (run [.CX y x] [] (run [.CCX t x y, .CX y x] [] ⟨ph, f⟩)) (Gate.pop t x y) := by
    show _ = _
    cases h1 : f x <;> cases h2 : f t <;>
      simp [run, writeBit, Function.update_apply, hxy, htx, hty, Ne.symm hxy, Ne.symm htx, Ne.symm hty, h1, h2, hy]
  have d := head_default (Gate.pop t x y) _ val pr tape
  simp only [front, transition] at d
  rw [d]
  simp only [GateMirror.erase, run, measureAndCorrect, ECDSAAdd.correct, List.headD, Bool.false_and, Bool.xor_false,
    Bool.false_eq_true, if_false, ite_false, State.mk.injEq, true_and]
  funext q
  by_cases hqx : q = x
  · subst hqx
    cases h1 : f q <;> cases h2 : f t <;>
      simp [writeBit, Function.update_apply, hxy, htx, hty, Ne.symm hxy, Ne.symm htx, Ne.symm hty, h1, h2, hy]
  · by_cases hqy : q = y
    · subst hqy
      cases h1 : f x <;> cases h2 : f t <;>
        simp [writeBit, Function.update_apply, hxy, htx, hty, Ne.symm hxy, Ne.symm htx, Ne.symm hty, h1, h2, hy, hqx]
    · simp [writeBit, Function.update_apply, hqx, hqy]

end ECDSAAdd.Entrant.StairPacket.CRTBarrel.FlagCut5

namespace ECDSAAdd.Entrant.StairPacket.CRTBarrel.FlagCut6
open Partial GateMirror LeaveJ7 LeaveSplice CRTBarrel.FlagCut CRTBarrel.FlagCut4 CRTBarrel.FlagCut5
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- A high join pair whose shadow cell is zero is the identity. -/
theorem pair_high_id (a sh tb : Wire) (u : State) (hne : sh ≠ tb) (hsh : u.basis sh = false) :
    run (GateMirror.forward (Partial.pairGM false a sh tb)) [] u = u := by
  obtain ⟨ph, f⟩ := u
  simp only at hsh
  simp only [Partial.pairGM, Bool.false_eq_true, if_false, ite_false, GateMirror.forward, List.map_cons, List.map_nil, front,
    GateMirror.erase, run, measureAndCorrect, ECDSAAdd.correct, List.headD, Bool.false_and, Bool.xor_false,
    State.mk.injEq, true_and]
  funext q
  by_cases hq : q = sh
  · subst hq
    simp [writeBit, Function.update_apply, hne, hsh]
  · by_cases hq2 : q = tb
    · subst hq2
      simp [writeBit, Function.update_apply, hq, Ne.symm hne, hsh]
    · simp [writeBit, Function.update_apply, hq, hq2]

end ECDSAAdd.Entrant.StairPacket.CRTBarrel.FlagCut6

namespace ECDSAAdd.Entrant.StairPacket.ScanRow16
open GateMirror MeasuredCodec5

def oldRow : List Gate := [.cx 1 2, .ccx 0 2 1, .cx 1 2]
def newRow : List Gate := [.cx 1 2, .cx 2 1, .cx 3 1, .pop 0 2 1, .cx 3 1, .cx 2 1, .cx 1 2]

private def packed (a b c d : Bool) := a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat

private theorem packed_bits : ∀ a b c d : Bool, let x := packed a b c d
    x < 16 ∧ x.testBit 0 = a ∧ x.testBit 1 = b ∧ x.testBit 2 = c ∧ x.testBit 3 = d := by decide

private theorem forward_check : ∀ (x : Fin 16) (p m : Bool),
    (sim (GateMirror.forward oldRow) [] p x.val).2.testBit 2 = x.val.testBit 3 →
    sim (GateMirror.forward newRow) [m] p x.val = sim (GateMirror.forward oldRow) [] p x.val := by decide +kernel

private theorem return_check : ∀ (x : Fin 16) (p : Bool),
    (sim (GateMirror.forward oldRow) [] p x.val).2.testBit 2 = x.val.testBit 3 →
    sim (GateMirror.forward oldRow ++ GateMirror.inverse newRow) [] p x.val = (p,x.val) := by decide +kernel

abbrev sites : Finset Wire := Finset.range 4
private theorem old_sites : wires (GateMirror.forward oldRow) ⊆ sites := by decide
private theorem new_sites : wires (GateMirror.forward newRow) ⊆ sites := by decide
private theorem return_sites : wires (GateMirror.forward oldRow ++ GateMirror.inverse newRow) ⊆ sites := by decide

theorem placed_pair (f : Wire → Wire) (inj : ∀ a ∈ sites, ∀ b ∈ sites, f a = f b → a=b)
    (s : State) (companion : (run (renameProgram f (GateMirror.forward oldRow)) [] s).basis (f 2) = s.basis (f 3)) :
    (∀ m, run (renameProgram f (GateMirror.forward newRow)) m s = run (renameProgram f (GateMirror.forward oldRow)) [] s) ∧
    (∀ n, run (renameProgram f (GateMirror.inverse newRow)) n (run (renameProgram f (GateMirror.forward oldRow)) [] s) = s) := by
  let x := packed (s.basis (f 0)) (s.basis (f 1)) (s.basis (f 2)) (s.basis (f 3))
  obtain ⟨lt,h0,h1,h2,h3⟩ := packed_bits (s.basis (f 0)) (s.basis (f 1)) (s.basis (f 2)) (s.basis (f 3))
  let t : State := ⟨s.phase, bitsOf x⟩
  have reads : ∀ q ∈ sites, t.basis q = s.basis (f q) := by
    intro q hq
    have hq' : q < 4 := Finset.mem_range.mp hq
    change x.testBit q = s.basis (f q)
    interval_cases q <;> assumption
  have physical := (run_rename_pool f sites inj _ old_sites [] t s rfl reads).2 2 (by decide)
  have allowed : (sim (GateMirror.forward oldRow) [] s.phase x).2.testBit 2 = x.testBit 3 := by
    have eq := physical.symm.trans (companion.trans (reads 3 (by decide)).symm)
    simpa only [t,run_sim,bitsOf] using eq
  constructor
  · intro m
    have trimmed : run (GateMirror.forward newRow) m t = run (GateMirror.forward newRow) [m.headD false] t := by cases m <;> rfl
    apply run_rename_eq_of_eq f sites inj _ _ new_sites old_sites m [] t s rfl reads
    rw [trimmed]
    simpa only [t,run_sim] using congrArg (fun y : Bool × Nat => State.mk y.1 (bitsOf y.2))
      (forward_check ⟨x,lt⟩ s.phase (m.headD false) allowed)
  · intro n
    have local_eq : run (GateMirror.forward oldRow ++ GateMirror.inverse newRow) n t = run [] [] t := by
      have trimmed : run (GateMirror.forward oldRow ++ GateMirror.inverse newRow) n t = run (GateMirror.forward oldRow ++ GateMirror.inverse newRow) [] t := rfl
      rw [trimmed]
      simpa only [t,run_sim,sim] using congrArg (fun y : Bool × Nat => State.mk y.1 (bitsOf y.2))
        (return_check ⟨x,lt⟩ s.phase allowed)
    have eq := run_rename_eq_of_eq f sites inj _ [] return_sites (by decide) n [] t s rfl reads local_eq
    change run (renameProgram f (GateMirror.forward oldRow) ++ renameProgram f (GateMirror.inverse newRow)) n s = s at eq
    rw [run_append] at eq
    exact eq

end ECDSAAdd.Entrant.StairPacket.ScanRow16

end

section

/-!
# 20-Tick Shadow Leave Exact Roundtrip (`Shadow7Wide20Roundtrip`)

Proves `leave20_roundtrip`: for every 20-tick block `j : Fin 10` (`s = 165, 185, ..., 325`) and every
admitted input state `Inputs20 j s z g0 s0`, running `leaveInvP20 j` after `leaveP20 j` recovers `s`
for arbitrary measurement tapes `m, n`.

Decomposition:
1. `barrel20_roundtrip`: exact inverse of `barrel20 (start20 j) false` / `true` from `barrel20_result`.
2. `leaveBefore20_ready` & `leaveBefore20_prepared`: `GateMirror.bit_sound` on `entryLeave20 ++ selPrefix20`
   plus `Partial.safe_addG` on `leaveAdjust20`.
3. `leaveAfter20_ready` & `leaveAfter20_prepared`: `GateMirror.bit_sound` on `afterHead20`, `lowRest20`,
   `leaveStoreMapped20`, plus `Partial.safe_eventsG` + `noMake` on `leaveLowClose20 ++ leaveClose20`.
4. `leave20_roundtrip`: composes `GateMirror.invert` + `barrel20_roundtrip` + `GateMirror.invert`.
-/

namespace ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.Shadow
open ECDSAAdd.Entrant.StairPacket.Shadow20
open SkywalkNat IntegerHigh

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ### Section 1: Tape Independence & `barrel20_roundtrip` -/

theorem run_basis_any20 (p : Program) : ∀ (m n : List Bool) (s s' : State), s.basis = s'.basis →
    (run p m s).basis = (run p n s').basis := by
  induction p with
  | nil => intro _ _ _ _ h; exact h
  | cons i p ih =>
    intro m n s s' h
    cases i <;> simp only [run, measureAndCorrect] <;> apply ih <;> simp [correct_basis, h]

theorem state_eq_of_phase_basis {a b : State} (hp : a.phase = b.phase) (hb : a.basis = b.basis) : a = b := by
  cases a; cases b; simp only at hp hb; subst hp hb; rfl

private theorem phase_step_any20 (P Q : Program) (s : State)
    (hP : ∀ t, (run P t s).phase = s.phase)
    (hPQ : ∀ t, (run (P ++ Q) t s).phase = s.phase) :
    ∀ m n, (run Q n (run P m s)).phase = (run P m s).phase := by
  intro m n
  have h1 : run P (m.take (measurementCount P) ++ List.replicate (measurementCount P - m.length) false) s = run P m s :=
    state_eq_of_phase_basis ((hP _).trans (hP m).symm) (run_basis_any20 P _ m s s rfl)
  let t0 := m.take (measurementCount P) ++ List.replicate (measurementCount P - m.length) false
  have hlen : t0.length = measurementCount P := by simp only [t0, List.length_append, List.length_take, List.length_replicate]; omega
  have hdrop : (t0 ++ n).drop (measurementCount P) = n := by rw [← hlen, List.drop_left]
  have htake : (t0 ++ n).take (measurementCount P) = t0 := by rw [← hlen, List.take_left]
  have hrun := hPQ (t0 ++ n)
  rw [run_append, htake, hdrop, h1] at hrun
  exact hrun.trans (hP m).symm

attribute [local irreducible] run barrel20 in
theorem barrel20_roundtrip (j : Fin 10) (slot : Fin 22) (v : Nat) (u : State) (m n : List Bool)
    (admitted : v < 2 ^ wpP20 (start20 j))
    (short : start20 j < 225 → v < 2 ^ (wpP20 (start20 j) - 1))
    (small : v < 2 ^ (liveW20 (start20 j) - (slot.val - 1)))
    (input : HighBankBarrel.holds (bankW20 (start20 j)) (liveW20 (start20 j))
      (v <<< CRTBarrel20.entryShift false slot.val) u)
    (tag : ∀ k < 21, u.basis (tagsP20.getD k 0) = decide (slot.val = k + 1))
    (scratch : ∀ k < 10, u.basis (poolW20 (start20 j) (22 + k)) = false) :
    run (barrel20 (start20 j) true) n (run (barrel20 (start20 j) false) m u) = u := by
  have hg := geom20_facts j; dsimp only at hg
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  have hf := barrel20_result j false slot v u m admitted short small input tag scratch
  have htag_out : ∀ k < 21, HighBankBarrel.outside (bankW20 (start20 j)) (liveW20 (start20 j)) (tagsP20.getD k 0) := by
    intro k hk i hi e
    have tr := tagsP20_getD_range hk
    rcases bank20_cases j (i := i) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
      (rw [eb] at e; unfold Wire at *; omega)
  have hscr_out : ∀ k < 10, HighBankBarrel.outside (bankW20 (start20 j)) (liveW20 (start20 j)) (poolW20 (start20 j) (22 + k)) := by
    intro k hk i hi e
    have hp : poolW20 (start20 j) (22 + k) = 1625 + k := by unfold poolW20; rw [if_pos (by omega)]; unfold Wire; omega
    rw [hp] at e
    rcases bank20_cases j (i := i) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
      (rw [eb] at e; unfold Wire at *; omega)
  have hshift : CRTBarrel20.exitShift false slot.val = CRTBarrel20.entryShift true slot.val := by
    simp [CRTBarrel20.exitShift, CRTBarrel20.entryShift]
  have hshift0 : CRTBarrel20.exitShift true slot.val = CRTBarrel20.entryShift false slot.val := by
    simp [CRTBarrel20.exitShift, CRTBarrel20.entryShift]
  have hb := barrel20_result j true slot v (run (barrel20 (start20 j) false) m u) n admitted short small
    (hshift ▸ hf.bits)
    (fun k hk => (hf.frame _ (htag_out k hk)).trans (tag k hk))
    (fun k hk => (hf.frame _ (hscr_out k hk)).trans (scratch k hk))
  apply state_eq_of_phase_basis (hb.phase.trans hf.phase)
  funext q
  by_cases hmem : ∃ i < liveW20 (start20 j), bankW20 (start20 j) i = q
  · obtain ⟨i, hi, rfl⟩ := hmem
    rw [hb.bits i hi, hshift0, input i hi]
  · have hout : HighBankBarrel.outside (bankW20 (start20 j)) (liveW20 (start20 j)) q := fun i hi e => hmem ⟨i, hi, e.symm⟩
    exact (hb.frame q hout).trans (hf.frame q hout)

/-! ### Section 2: `bitCheck` Certificates for `leaveBefore20` & `leaveAfter20` -/

private def maskSubset (a b : Nat) : Bool := (a ||| b) == b

private theorem masked_of_subset {s : State} {a b : Nat} (hsub : maskSubset a b = true)
    (hb : Masked s b) : Masked s a := by
  intro q hq
  have heq : a ||| b = b := of_decide_eq_true hsub
  have htb : (a ||| b).testBit q = b.testBit q := congrArg (fun n : Nat => n.testBit q) heq
  rw [Nat.testBit_or, hq, Bool.true_or] at htb
  exact hb q htb.symm

private theorem testBit_one_shl (a q : Nat) : (1 <<< a).testBit q = decide (a = q) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a ≤ q
  · by_cases he : a = q
    · subst he; simp
    · have hne : q - a ≠ 0 := by omega
      have hdiv : 1 / 2 ^ (q - a) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow hne)
      rw [decide_eq_true h, Bool.true_and, decide_eq_false he, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      rfl
  · rw [decide_eq_false h, Bool.false_and]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, Bool.false_eq_true, false_iff]; omega)

private theorem testBit_interval (lo w q : Nat) :
    (GateMirror.interval lo w).testBit q = decide (lo ≤ q ∧ q < lo + w) := by
  unfold GateMirror.interval
  rw [Nat.testBit_shiftLeft]
  by_cases h1 : lo ≤ q
  · simp only [decide_eq_true h1, Bool.true_and, Nat.testBit_two_pow_sub_one, ge_iff_le]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)
  · simp only [decide_eq_false h1, Bool.false_and]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, Bool.false_eq_true, false_iff, not_and]; omega)

private def checkMask (gs : List Gate) (post allow : Nat) : Bool :=
  match bitCheck gs post with
  | some pre => maskSubset pre allow
  | none => false

private theorem ready_of_checkMask (gs : List Gate) (s : State) (post allow : Nat)
    (hc : checkMask gs post allow = true) (hallow : Masked s allow) :
    Ready s gs ∧ Masked (run (GateMirror.forward gs) [] s) post := by
  unfold checkMask at hc
  cases hx : bitCheck gs post with
  | none => simp [hx] at hc
  | some pre =>
    simp only [hx] at hc
    have hs := bit_sound gs s pre post hx (masked_of_subset hc hallow)
    exact ⟨hs.2.1, hs.2.2⟩

private def preMask20 (s : Nat) : Nat :=
  GateMirror.interval 1556 47 ||| (1 <<< (e0P20 s + 6)) ||| (1 <<< (e0P20 s + 7))

private theorem beforeFixed20_check : ∀ j : Fin 10,
    checkMask (entryLeave20 (start20 j) ++ selPrefix20 (start20 j)) 0 (preMask20 (start20 j)) = true := by
  decide +kernel

private theorem beforeFixed20_targets : ∀ j : Fin 10,
    (entryLeave20 (start20 j) ++ selPrefix20 (start20 j)).all (fun g =>
      decide (GateMirror.target g < 1603 ∨ (e0P20 (start20 j) ≤ GateMirror.target g ∧ GateMirror.target g ≤ e0P20 (start20 j) + 9))) = true := by
  decide +kernel

def afterHead20 (s : Nat) : List Gate :=
  fix8P20 s ++ glueG3_20 s ++ leaveJoinMove20 s ++ fix10P20 s ++ leaveFix11_20 s ++ leaveFix12_20 s ++ lowSign20 s

def lowRest20 (s : Nat) : List Gate :=
  let L := lowsP20 s - 1
  let bs := (List.range L).map (b0P20 s + ·)
  [.cx (a0P20 s - 1) 1557, .x 1557, .make (b0P20 s - 1) 1557 1558] ++
  ((List.range L).map fun i => .make 1556 (a0P20 s + i) (b0P20 s + i)) ++ xsG bs ++
  addG bs ((List.range (L - 1)).map (1559 + ·)) 1558 ++ xsG bs ++
  [.pop (b0P20 s - 1) 1557 1558, .cx (a0P20 s - 1) 1557, .x 1557]

private theorem afterHead20_check : ∀ j : Fin 10,
    checkMask (afterHead20 (start20 j)) 0 (1 <<< 1624) = true := by
  decide +kernel

private theorem lowRest20_check : ∀ j : Fin 10,
    checkMask (lowRest20 (start20 j)) (1 <<< 1558)
      (GateMirror.interval (b0P20 (start20 j)) (lowsP20 (start20 j)) ||| GateMirror.interval 1559 44 |||
        (1 <<< 1557) ||| (1 <<< 1558)) = true := by
  decide +kernel

private def storePart1Mid20 (s : Nat) : List Gate :=
  let L := lowsP20 s
  let top := a0P20 s + L - 2
  let H := liveW20 s - L
  let hi := (List.range H).map fun i => bankW20 s (L + i)
  let seq := fun i => if i = 0 then top else bankW20 s (L + i - 1)
  [.x top] ++ xsG hi ++
  chainG (storeWire20 s) seq [.cx (storeWire20 s (H + 1)) 1557, .x 1557] 0 (H + 1) ++
  xsG hi.reverse ++ [.x top]

private def storePart1_20 (s : Nat) : List Gate :=
  [.x 1558] ++ storePart1Mid20 s ++ [.x 1558]

private def storePart2_20 (s : Nat) : List Gate :=
  let L := lowsP20 s
  let seq2 := (List.range (L-1)).map (b0P20 s - 1 + ·)
  [.x 1558] ++ xsG seq2 ++
  chainG (1558 + ·) (b0P20 s - 1 + ·) [.cx (1558 + (L-1)) 1556, .x 1556] 0 (L-1) ++
  xsG seq2.reverse ++ [.x 1558]

private def storeAllow1_20 (s : Nat) : Nat :=
  GateMirror.interval 1559 44 ||| GateMirror.interval 1623 (e0P20 s - 1623)

/-- replay relief (helper-field): `Partial.chainG` in accumulator form (its recursive call sits left of `++`, so
    the kernel peels one append per link for every gate: quadratic in the chain length). -/
private def fieldHM3_chainAcc (c seq : Nat → Wire) (body : List GateMirror.Gate) :
    Nat → Nat → List GateMirror.Gate → List GateMirror.Gate
  | _, 0, acc => body ++ acc
  | i, n + 1, acc => .make (c i) (seq i) (c (i + 1)) ::
      fieldHM3_chainAcc c seq body (i + 1) n (.pop (c i) (seq i) (c (i + 1)) :: acc)

private theorem fieldHM3_chainAcc_eq (c seq : Nat → Wire) (body : List GateMirror.Gate) :
    ∀ (n i : Nat) (acc : List GateMirror.Gate),
      fieldHM3_chainAcc c seq body i n acc = Partial.chainG c seq body i n ++ acc
  | 0, i, acc => by rw [fieldHM3_chainAcc, Partial.chainG]
  | n + 1, i, acc => by
      rw [fieldHM3_chainAcc, fieldHM3_chainAcc_eq c seq body n (i + 1), Partial.chainG]
      simp only [List.cons_append, List.append_assoc, List.nil_append]

private theorem fieldHM3_chainG_eq (c seq : Nat → Wire) (body : List GateMirror.Gate) (i n : Nat) :
    Partial.chainG c seq body i n = fieldHM3_chainAcc c seq body i n [] := by
  rw [fieldHM3_chainAcc_eq, List.append_nil]

private theorem storePart1_check : ∀ j : Fin 10,
    checkMask (storePart1_20 (start20 j)) (GateMirror.interval 1559 44) (storeAllow1_20 (start20 j)) = true := by
  simp only [storePart1_20, storePart1Mid20, fieldHM3_chainG_eq]
  decide +kernel

private theorem storePart1Mid_no1558 : ∀ j : Fin 10,
    (storePart1Mid20 (start20 j)).all (fun g => decide (GateMirror.target g ≠ 1558)) = true := by
  intro j
  let s := start20 j
  let L := lowsP20 s
  let top := a0P20 s + L - 2
  let H := liveW20 s - L
  let hi := (List.range H).map fun i => bankW20 s (L + i)
  let seq := fun i => if i = 0 then top else bankW20 s (L + i - 1)
  let A : Wire → Prop := fun _ => True
  let T : Wire → Prop := fun q => q ≠ 1558
  have geom := geom20_facts j
  dsimp only at geom
  obtain ⟨hs, _, hb, _, _, _, _, _, hL, _, _, hLive, hLow, _⟩ := geom
  have htop : T top := by
    change a0P20 (start20 j) + lowsP20 (start20 j) - 2 ≠ 1558
    unfold a0P20
    omega
  have hhi : ∀ q ∈ hi, T q := by
    intro q hq
    obtain ⟨i, hi0, rfl⟩ := List.mem_map.mp hq
    have ih : i < liveW20 (start20 j) - lowsP20 (start20 j) := List.mem_range.mp hi0
    have index : lowsP20 (start20 j) + i < wpP20 (start20 j) + 20 := by omega
    have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
    change bankW20 (start20 j) (lowsP20 (start20 j) + i) ≠ 1558
    rcases bank20_cases j index with ⟨h, _⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h, _⟩ <;>
      (unfold Wire at *; omega)
  have hcarry (k : Nat) (hk : 0 < k) : T (storeWire20 s k) := by
    change storeWire20 s k ≠ 1558
    unfold storeWire20
    dsimp only
    split_ifs <;> (unfold Wire at *; omega)
  have hx : AllAT A T [.x top] := allAT_cons (ok_x htop) allAT_nil
  have hend : AllAT A T [.cx (storeWire20 s (H + 1)) 1557, .x 1557] :=
    allAT_cons (ok_cx trivial (by decide)) (allAT_cons (ok_x (by decide)) allAT_nil)
  have hchain : AllAT A T
      (chainG (storeWire20 s) seq [.cx (storeWire20 s (H + 1)) 1557, .x 1557] 0 (H + 1)) :=
    allAT_chainG _ _ _ hend 0 (H + 1) (fun k _ _ => ⟨trivial, hcarry k⟩) (fun _ _ _ => trivial)
  have hmid : AllAT A T (storePart1Mid20 s) := by
    simp only [storePart1Mid20, List.append_assoc]
    exact allAT_append hx (allAT_append (allAT_xsG hi hhi) (allAT_append hchain
      (allAT_append (allAT_xsG hi.reverse (fun q hq => hhi q (List.mem_reverse.mp hq))) hx)))
  exact List.all_eq_true.mpr (fun g h => decide_eq_true (hmid g h).2)

private theorem storePart2_check : ∀ j : Fin 10,
    checkMask (storePart2_20 (start20 j)) 0 (GateMirror.interval 1559 44) = true := by
  decide +kernel

private theorem storeMapped20_split3 (s : Nat) :
    leaveStoreMapped20 s = storePart1_20 s ++ ([.make 1556 1557 1558] ++ storePart2_20 s) := by
  simp only [leaveStoreMapped20, storePart1_20, storePart1Mid20, storePart2_20, List.append_assoc, List.cons_append, List.nil_append]

private theorem swaps20_away_entry : ∀ j : Fin 10, ∀ i : Fin 20,
    ¬ ((a0P20 (start20 j) - 1 ≤ (swaps20 j i.val : Nat) ∧ (swaps20 j i.val : Nat) ≤ a0P20 (start20 j) + 21) ∨
       (b0P20 (start20 j) - 1 ≤ (swaps20 j i.val : Nat) ∧ (swaps20 j i.val : Nat) ≤ b0P20 (start20 j) + 21) ∨
       (start20 j + 16 ≤ (swaps20 j i.val : Nat) ∧ (swaps20 j i.val : Nat) ≤ start20 j + 35) ∨
       (1556 ≤ (swaps20 j i.val : Nat) ∧ (swaps20 j i.val : Nat) ≤ 1578) ∨
       (swaps20 j i.val : Nat) = e0P20 (start20 j) + 5) := by
  decide +kernel

theorem leaveAfter20_split4 (s : Nat) :
    leaveAfter20 s = afterHead20 s ++ (lowRest20 s ++ (leaveStoreMapped20 s ++ (leaveLowClose20 s ++ leaveClose20 s))) := by
  simp only [leaveAfter20, afterHead20, lowRest20, leaveLowStore20, lowSign20, List.append_assoc]

private theorem lowClose20_noMake (j : Fin 10) : NoMake (leaveLowClose20 (start20 j)) := by
  unfold leaveLowClose20
  refine noMake_append (noMake_append (noMake_xsG _) (noMake_map _ _ (fun _ _ => rfl)))
    (noMake_flatMap _ _ (fun _ _ => noMake_cswapG _ _ _))

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20.close20_ev_away
private theorem close20_safe (j : Fin 10) :
    Safe (leaveClose20 (start20 j)) (fun q => q = 1556 ∨ (1559 ≤ q ∧ q ≤ 1567)) (fun _ => False) := by
  have hg := geom20_facts j; dsimp only at hg
  unfold leaveClose20 closeFlag20
  exact safe_append (safe_drop (Shadow7.noMake_parityG _ _ _ _)) (safe_drop (noMake_swapsG _))

private theorem lowClose20_safe (j : Fin 10) :
    Safe (leaveLowClose20 (start20 j))
      (fun q => q = 1556 ∨ (1559 ≤ q ∧ q ≤ 1567))
      (fun q => q = 1556 ∨ (1559 ≤ q ∧ q ≤ 1567)) := by
  have hg := geom20_facts j; dsimp only at hg
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  refine safe_lit (lowClose20_noMake j) (fun g hg' => ?_)
  unfold leaveLowClose20 at hg'
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, xsG] at hg'
  rcases hg' with (⟨q, ⟨i, hi, rfl⟩, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, hc⟩
  · simp only [GateMirror.target]; unfold Wire; omega
  · simp only [GateMirror.target]; unfold Wire; omega
  · simp only [cswapG, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> (simp only [GateMirror.target]; unfold Wire; omega)

private theorem leaveBefore20_split (s : Nat) :
    leaveBefore20 s = (entryLeave20 s ++ selPrefix20 s) ++ leaveAdjust20 s := by
  simp only [leaveBefore20, entryLeave20, selPrefix20, List.append_assoc]

private theorem leaveAdjust20_forward (j : Fin 10) :
    GateMirror.forward (leaveAdjust20 (start20 j)) =
      [.CX (e0P20 (start20 j) + 6) (e0P20 (start20 j) + 3)] ++
        HighBankAdjust.adjust (ys20 j) (carries20 j) (e0P20 (start20 j) + 3) 1601 := by
  simp only [leaveAdjust20, leaveAdjustCore20, forward_app]
  congr 1; exact forward_adjustG _ _ _ _

private theorem core20_split (j : Fin 10) :
    core20Prog j = (GateMirror.forward (leaveBefore20 (start20 j)) ++ barrel20 (start20 j) false) ++
      GateMirror.forward (afterHead20 (start20 j)) := by
  simp only [core20Prog, work20Prog, leaveBefore20, entryLeave20, selPrefix20, afterHead20, forward_app, List.append_assoc]

private theorem full_release_split (j : Fin 10) :
    fullProg20 j ++ releaseMaskP20 j = core20Prog j ++ GateMirror.forward (lowRest20 (start20 j)) := by
  have hls := lowStore20_parts j
  have hls2 : GateMirror.forward (leaveLowStore20 (start20 j)) =
      GateMirror.forward (lowSign20 (start20 j)) ++ GateMirror.forward (lowRest20 (start20 j)) := by
    unfold leaveLowStore20 lowSign20 lowRest20; simp only [forward_app, List.append_assoc]
  rw [hls2] at hls
  have htail := List.append_cancel_left hls
  simp only [fullProg20, List.append_assoc]
  rw [← htail]

private theorem beforeStore20_split (j : Fin 10) :
    beforeStore20 j = (fullProg20 j ++ releaseMaskP20 j) ++ GateMirror.forward (leaveStoreMapped20 (start20 j)) := by
  simp only [beforeStore20, List.append_assoc]

private theorem storePart1_forward (s : Nat) :
    GateMirror.forward (storePart1_20 s) =
      [.X 1558] ++ GateMirror.forward (storePart1Mid20 s) ++ [.X 1558] := by
  simp only [storePart1_20, forward_app]; rfl

private theorem forward_make20 (a b t : Wire) :
    GateMirror.forward [.make a b t] = [.CCX a b t] := rfl

private theorem run_cx20 (a b : Wire) (t : List Bool) (s : State) :
    run [.CX a b] t s = ⟨s.phase, writeBit s.basis b (s.basis b ^^ s.basis a)⟩ := rfl

private theorem mc_cx20 (a b : Wire) : measurementCount [.CX a b] = 0 := rfl

private theorem run_x20 (a : Wire) (t : List Bool) (s : State) :
    run [.X a] t s = ⟨s.phase, writeBit s.basis a (!s.basis a)⟩ := rfl

private theorem run_ccx20 (a b c : Wire) (t : List Bool) (s : State) :
    run [.CCX a b c] t s = ⟨s.phase, writeBit s.basis c (s.basis c ^^ (s.basis a && s.basis b))⟩ := rfl

private theorem releaseMaskP20_notDst (j : Fin 10) (q : Wire) (h1 : q ≠ 1558) (h2 : q ≠ 1557) :
    q ∉ (releaseMaskP20 j).map LeaveReadoutFrame.destination := by
  intro hm
  simp only [releaseMaskP20, GateMirror.forward, front, erase, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false, LeaveReadoutFrame.destination] at hm
  rcases hm with rfl | rfl | rfl <;> contradiction

private theorem leaveP20_def (j : Fin 10) :
    leaveP20 j = (GateMirror.forward (leaveBefore20 (start20 j)) ++ barrel20 (start20 j) false) ++
      GateMirror.forward (leaveAfter20 (start20 j)) := rfl

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20.leaveInvP20_def
/-! ### Section 3: `leaveBefore20` / `leaveAfter20` Ready & Prepared, and `leave20_roundtrip` -/

section RoundtripPieces

-- (recut) dropped from the next local attribute (DEAD or above Mixed20D): leaveInvP20
attribute [local irreducible] run SkywalkNat.step Shadow.far LeaveSelector.sim barrel20 core20Prog fullProg20 beforeStore20 storeMapped20 leaveP20 leaveBefore20 leaveAfter20 GateMirror.forward entryLeave20 selPrefix20 leaveAdjust20 afterHead20 lowRest20 leaveStoreMapped20 storePart1_20 storePart1Mid20 storePart2_20 leaveLowClose20 leaveClose20 HighBankAdjust.adjust

private theorem hcar_after20 (j : Fin 10) (s : State) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : Inputs20 j s z g0 s0) :
    ∀ q ∈ carries20 j,
      (run (GateMirror.forward (entryLeave20 (start20 j) ++ selPrefix20 (start20 j))) [] s).basis q = false := by
  have hg := geom20_facts j; dsimp only at hg
  intro q hq
  have hnotDst : q ∉ (GateMirror.forward (entryLeave20 (start20 j) ++ selPrefix20 (start20 j))).map LeaveReadoutFrame.destination := by
    rw [forward_map_dest]; intro hm
    obtain ⟨g, hg', e⟩ := List.mem_map.mp hm
    have ht := of_decide_eq_true (List.all_eq_true.mp (beforeFixed20_targets j) g hg')
    rw [e] at ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rcases pool20_cases j i with ⟨_, ep⟩ | ⟨_, ep⟩ <;> (rw [ep] at ht; unfold Wire at *; omega)
  exact (LeaveReadoutFrame.preserved _ _ _ _ hnotDst).trans (h.clean q hq)

theorem leaveBefore20_valid (j : Fin 10) (s : State) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : Inputs20 j s z g0 s0) :
    Ready s (leaveBefore20 (start20 j)) ∧
    (∀ t, (run (GateMirror.forward (leaveBefore20 (start20 j))) t s).phase = s.phase) ∧
    Prepared s (leaveBefore20 (start20 j)) := by
  have hg := geom20_facts j; dsimp only at hg
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  let u := flags20 z g0 s0
  have hflag := recordedFlag20 j s z g0 s0 h.small h.odd h.record h.far h.side
  have ev := recordedEvents20 j s z g0 s0 h.small h.odd h.record
  have hcar_after := hcar_after20 j s z g0 s0 h
  have hbf_split := leaveBefore20_split (start20 j)
  have hbf_clean : Masked s (preMask20 (start20 j)) := by
    intro q hq
    unfold preMask20 at hq
    rw [Nat.testBit_or, Nat.testBit_or, testBit_interval, testBit_one_shl, testBit_one_shl] at hq
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hq
    rcases hq with (⟨h1, h2⟩ | h6) | h7
    · by_cases h59 : q < 1559
      · exact h.scratch q (by simp only [List.mem_cons]; unfold Wire at *; omega)
      · exact h.zero q (by simp only [watched20, List.mem_append, List.mem_range'_1]; right; unfold Wire at *; omega)
    · rw [← h6]; exact h.zero _ (by simp [watched20])
    · rw [← h7]; exact h.zero _ (by simp [watched20])
  have hbf1 := ready_of_checkMask _ s 0 (preMask20 (start20 j)) (beforeFixed20_check j) hbf_clean
  have hbf2 : Ready (run (GateMirror.forward (entryLeave20 (start20 j) ++ selPrefix20 (start20 j))) [] s) (leaveAdjust20 (start20 j)) := by
    have hadj_safe : Safe (leaveAdjust20 (start20 j)) (fun q => q ∈ carries20 j) (fun q => q ∈ carries20 j) := by
      unfold leaveAdjust20 leaveAdjustCore20 adjustG
      have hys_out : ∀ y ∈ ys20 j, y ∉ carries20 j := by
        intro y hy hc
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy; rw [List.mem_range] at hi
        obtain ⟨k, hk, e⟩ := List.mem_map.mp hc; rw [List.mem_range] at hk
        rcases bank20_cases j (i := i) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
          rcases pool20_cases j k with ⟨_, ep⟩ | ⟨_, ep⟩ <;> (rw [eb, ep] at e; unfold Wire at *; omega)
      have h3_out : (e0P20 (start20 j) + 3 : Wire) ∉ carries20 j := by
        intro hc; obtain ⟨k, hk, e⟩ := List.mem_map.mp hc; rw [List.mem_range] at hk
        rcases pool20_cases j k with ⟨_, ep⟩ | ⟨_, ep⟩ <;> (rw [ep] at e; unfold Wire at *; omega)
      have hcar_nd : (carries20 j).Nodup := by
        refine List.Nodup.map_on (fun a ha b hb e => ?_) List.nodup_range
        rw [List.mem_range] at ha hb
        rcases pool20_cases j a with ⟨_, ea⟩ | ⟨_, ea⟩ <;>
          rcases pool20_cases j b with ⟨_, eb⟩ | ⟨_, eb⟩ <;> (rw [ea, eb] at e; unfold Wire at *; omega)
      refine safe_append (safe_lit (fun g hg' => by simp at hg'; subst hg'; rfl)
        (fun g hg' => by simp at hg'; subst hg'; exact h3_out))
        (safe_append (safe_frame' (noMake_cxsG _ _) (allAT_cxsG _ _ trivial hys_out))
          (safe_append (safe_addG _ _ _ _ (fun _ h => h) hcar_nd hys_out)
            (safe_frame' (noMake_cxsG _ _) (allAT_cxsG _ _ trivial hys_out))))
    exact (hadj_safe _ hcar_after).1
  have hbf_ready : Ready s (leaveBefore20 (start20 j)) := by
    rw [hbf_split]; exact ready_append _ _ s hbf1.1 hbf2
  -- Phase preservation of `leaveBefore20` and `barrel20` + exact barrel input facts
  have hfront (t : List Bool) := entry20_core j s t z u.1 u.2 h.small h.ready h.fresh h.scratch h.temp
    (far (sbP20 (start20 j)) 20 z ∧ farKey20 (sbP20 (start20 j)) z = 0) (glueBound20 j z u.2 h.small) hflag
  have hbf_phase (t : List Bool) : (run (GateMirror.forward (leaveBefore20 (start20 j))) t s).phase = s.phase := by
    rw [hbf_split, forward_app, run_append, run_take, forward_app, run_append, run_take]
    let en := run (GateMirror.forward (entryLeave20 (start20 j))) t s
    let t1 := t.drop (measurementCount (GateMirror.forward (entryLeave20 (start20 j))))
    have hkeptE (q : Nat) (ok : ¬ ((a0P20 (start20 j) - 1 ≤ q ∧ q ≤ a0P20 (start20 j) + 21) ∨
        (b0P20 (start20 j) - 1 ≤ q ∧ q ≤ b0P20 (start20 j) + 21) ∨
        (start20 j + 16 ≤ q ∧ q ≤ start20 j + 35) ∨
        (1556 ≤ q ∧ q ≤ 1578) ∨ q = e0P20 (start20 j) + 5)) : en.basis q = s.basis q :=
      entry20_keep j q (fun hh => ok (by
        rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | hh | hh | hh
        · exact Or.inl ⟨h1, by omega⟩
        · exact Or.inr (Or.inl ⟨h1, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl hh))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hh)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hh))))) s t
    have hzeroE : ∀ q ∈ watched20 j, en.basis q = false := by
      intro q hq; simp only [watched20, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1] at hq
      rcases hq with (rfl | rfl) | ⟨lo, hi⟩
      · exact (hkeptE _ (by omega)).trans (h.zero _ (by simp [watched20]))
      · exact (hkeptE _ (by omega)).trans (h.zero _ (by simp [watched20]))
      · by_cases h78 : q ≤ 1578
        · exact ((hfront t).2.2.2.2.2.2 q (by
            simp only [List.mem_cons, fullM20, List.mem_map, List.mem_range, not_or, not_exists, not_and]
            exact ⟨by unfold Wire at *; omega, by unfold Wire at *; omega, by unfold Wire at *; omega,
              fun i hi e => by unfold Wire at *; omega⟩)
            (Or.inr (by unfold Wire at *; omega)) (by unfold Wire at *; omega) (fun hm => by
              obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hm; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
              rw [List.mem_range] at hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
              rcases hq' with e | e <;> (unfold Wire at *; omega))).trans (h.zero q (by simp only [watched20, List.mem_append, List.mem_range'_1]; right; unfold Wire at *; omega))
        · exact (hkeptE q (by unfold Wire at *; omega)).trans (h.zero q (by simp only [watched20, List.mem_append, List.mem_range'_1]; right; unfold Wire at *; omega))
    have hmodeE : actualMode20 (sbP20 (start20 j)) z =
        farMode20 (en.basis (e0P20 (start20 j) + 3)) (en.basis (e0P20 (start20 j) + 4)) z.u := by
      rw [hkeptE _ (by omega), hkeptE _ (by omega), h.far, h.side]
      by_cases hf : Shadow.far (sbP20 (start20 j)) 20 z <;> by_cases hu : 2 ^ sbP20 (start20 j) ≤ z.u <;>
        simp [actualMode20, farMode20, hf, hu]
    have hevE : Selector20.right20 (actualMode20 (sbP20 (start20 j)) z) = true →
        ∀ i < 20, i ≤ Selector20.key20 (actualMode20 (sbP20 (start20 j)) z) →
          en.basis (swaps20 j i) = decide (i = Selector20.key20 (actualMode20 (sbP20 (start20 j)) z)) := fun on i hi hle =>
      (hkeptE _ (swaps20_away_entry j ⟨i, hi⟩)).trans (ev.2 on i hi hle)
    have hsel := selPrefix20_run j en t1 z.u (actualMode20 (sbP20 (start20 j)) z) hmodeE hzeroE hevE
    have hsel_ph : (run (GateMirror.forward (selPrefix20 (start20 j))) t1 en).phase = s.phase := by
      rw [hsel]
      have aux : ∀ (rs : List MoveChain.Row) (st : State), (MoveChain.clrAll (e0P20 (start20 j) + 6) rs st).phase = st.phase := by
        intro rs; induction rs with | nil => intro _; rfl | cons _ _ ih => intro st; exact ih _
      exact (aux _ _).trans (hfront t).1
    have hsplitA := leaveAdjust20_forward j
    let uSel := run (GateMirror.forward (selPrefix20 (start20 j))) t1 en
    let uPre : State := ⟨uSel.phase, writeBit uSel.basis (e0P20 (start20 j) + 3)
      (uSel.basis (e0P20 (start20 j) + 3) ^^ uSel.basis (e0P20 (start20 j) + 6))⟩
    have hcar_uPre : ∀ q ∈ carries20 j, uPre.basis q = false := by
      intro q hq
      have hne3 : q ≠ e0P20 (start20 j) + 3 := by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
        rcases pool20_cases j i with ⟨_, ep⟩ | ⟨_, ep⟩ <;> (rw [ep]; unfold Wire at *; omega)
      have hb_eq : uSel.basis q = (run (GateMirror.forward (entryLeave20 (start20 j) ++ selPrefix20 (start20 j))) [] s).basis q := by
        have hba := run_basis_any20 (GateMirror.forward (entryLeave20 (start20 j) ++ selPrefix20 (start20 j))) t [] s s rfl
        conv_lhs at hba => rw [forward_app, run_append, run_take]
        exact congrFun hba q
      simp only [uPre, writeBit, Function.update_of_ne hne3, hb_eq]
      exact hcar_after q hq
    have habs : (1601 : Wire) ∉ ys20 j := by
      intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
      rcases bank20_cases j (i := i) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;> (rw [eb] at e; unfold Wire at *; omega)
    have hadj := HighBankAdjust.correct (ys20 j) (carries20 j) (e0P20 (start20 j) + 3) 1601
      (middle20_adjust_nodup j) habs (by simp [carries20, ys20]; omega) uPre
      (t1.drop (measurementCount (GateMirror.forward (selPrefix20 (start20 j))))) hcar_uPre
    rw [hsplitA, run_append, run_take]
    have hcx : run [.CX (e0P20 (start20 j) + 6) (e0P20 (start20 j) + 3)]
        (t1.drop (measurementCount (GateMirror.forward (selPrefix20 (start20 j))))) uSel = uPre :=
      run_cx20 _ _ _ _
    have hdropA : (t1.drop (measurementCount (GateMirror.forward (selPrefix20 (start20 j))))).drop
        (measurementCount [.CX (e0P20 (start20 j) + 6) (e0P20 (start20 j) + 3)]) =
        t1.drop (measurementCount (GateMirror.forward (selPrefix20 (start20 j)))) := by
      rw [mc_cx20, List.drop_zero]
    have hrunPre : run (GateMirror.forward (selPrefix20 (start20 j)))
        (t.drop (measurementCount (GateMirror.forward (entryLeave20 (start20 j)))))
        (run (GateMirror.forward (entryLeave20 (start20 j))) t s) = uSel := rfl
    have hdrop0 : t.drop (measurementCount (GateMirror.forward (entryLeave20 (start20 j)) ++ GateMirror.forward (selPrefix20 (start20 j)))) =
        t1.drop (measurementCount (GateMirror.forward (selPrefix20 (start20 j)))) := by
      simp only [t1, measurementCount_append, List.drop_drop, Nat.add_comm]
    rw [hrunPre, hdrop0, hcx, hdropA]
    exact hadj.1.trans hsel_ph
  have hbf_prep : Prepared s (leaveBefore20 (start20 j)) :=
    all_prepared _ s (leaveBefore20_ok j).1 hbf_phase
  exact ⟨hbf_ready, hbf_phase, hbf_prep⟩

theorem barrel20_mid_rt (j : Fin 10) (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
  (h : Inputs20 j s z g0 s0) :
  let uB := run (GateMirror.forward (leaveBefore20 (start20 j))) m s
  ∀ t, run (barrel20 (start20 j) true) t
      (run (barrel20 (start20 j) false) (m.drop (measurementCount (GateMirror.forward (leaveBefore20 (start20 j))))) uB) = uB ∧
    (run (barrel20 (start20 j) false) t uB).phase = uB.phase ∧
    (∀ q, HighBankBarrel.outside (bankW20 (start20 j)) (liveW20 (start20 j)) q →
      (run (barrel20 (start20 j) false) t uB).basis q = uB.basis q) := by
  have hg := geom20_facts j; dsimp only at hg
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  let u := flags20 z g0 s0
  have hflag := recordedFlag20 j s z g0 s0 h.small h.odd h.record h.far h.side
  have par := recordedParity20 j s z g0 s0 h.small h.odd h.record
  have ev := recordedEvents20 j s z g0 s0 h.small h.odd h.record
  have hcrt : ∀ k < 10, s.basis (poolW20 (start20 j) (22 + k)) = false := fun k hk => by
    have hp : poolW20 (start20 j) (22 + k) = 1625 + k := by unfold poolW20; rw [if_pos (by omega)]; unfold Wire; omega
    rw [hp]; exact h.cPool _ (by omega) (by omega)
  have hbf_split := leaveBefore20_split (start20 j)
  have hcar_after := hcar_after20 j s z g0 s0 h
  let uB := run (GateMirror.forward (leaveBefore20 (start20 j))) m s
  have hfront0 := entry20_core j s m z u.1 u.2 h.small h.ready h.fresh h.scratch h.temp
    (far (sbP20 (start20 j)) 20 z ∧ farKey20 (sbP20 (start20 j)) z = 0) (glueBound20 j z u.2 h.small) hflag
  let en := run (GateMirror.forward (entryLeave20 (start20 j))) m s
  let t1 := m.drop (measurementCount (GateMirror.forward (entryLeave20 (start20 j))))
  let k := actualMode20 (sbP20 (start20 j)) z
  have hkeptE (q : Nat) (ok : ¬ ((a0P20 (start20 j) - 1 ≤ q ∧ q ≤ a0P20 (start20 j) + 21) ∨
      (b0P20 (start20 j) - 1 ≤ q ∧ q ≤ b0P20 (start20 j) + 21) ∨
      (start20 j + 16 ≤ q ∧ q ≤ start20 j + 35) ∨
      (1556 ≤ q ∧ q ≤ 1578) ∨ q = e0P20 (start20 j) + 5)) : en.basis q = s.basis q :=
    entry20_keep j q (fun hh => ok (by
        rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | hh | hh | hh
        · exact Or.inl ⟨h1, by omega⟩
        · exact Or.inr (Or.inl ⟨h1, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl hh))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hh)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hh))))) s m
  have hzeroE : ∀ q ∈ watched20 j, en.basis q = false := by
    intro q hq; simp only [watched20, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1] at hq
    rcases hq with (rfl | rfl) | ⟨lo, hi⟩
    · exact (hkeptE _ (by omega)).trans (h.zero _ (by simp [watched20]))
    · exact (hkeptE _ (by omega)).trans (h.zero _ (by simp [watched20]))
    · by_cases h78 : q ≤ 1578
      · exact (hfront0.2.2.2.2.2.2 q (by
          simp only [List.mem_cons, fullM20, List.mem_map, List.mem_range, not_or, not_exists, not_and]
          exact ⟨by unfold Wire at *; omega, by unfold Wire at *; omega, by unfold Wire at *; omega,
            fun i hi e => by unfold Wire at *; omega⟩)
          (Or.inr (by unfold Wire at *; omega)) (by unfold Wire at *; omega) (fun hm => by
            obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hm; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
            rw [List.mem_range] at hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
            rcases hq' with e | e <;> (unfold Wire at *; omega))).trans (h.zero q (by simp only [watched20, List.mem_append, List.mem_range'_1]; right; unfold Wire at *; omega))
      · exact (hkeptE q (by unfold Wire at *; omega)).trans (h.zero q (by simp only [watched20, List.mem_append, List.mem_range'_1]; right; unfold Wire at *; omega))
  have hmodeE : k = farMode20 (en.basis (e0P20 (start20 j) + 3)) (en.basis (e0P20 (start20 j) + 4)) z.u := by
    rw [hkeptE _ (by omega), hkeptE _ (by omega), h.far, h.side]
    by_cases hf : Shadow.far (sbP20 (start20 j)) 20 z <;> by_cases hu : 2 ^ sbP20 (start20 j) ≤ z.u <;>
      simp [k, actualMode20, farMode20, hf, hu]
  have hevE : Selector20.right20 k = true → ∀ i < 20, i ≤ Selector20.key20 k → en.basis (swaps20 j i) = decide (i = Selector20.key20 k) := fun on i hi hle =>
    (hkeptE _ (swaps20_away_entry j ⟨i, hi⟩)).trans (ev.2 on i hi hle)
  have hsel := selPrefix20_run j en t1 z.u k hmodeE hzeroE hevE
  let uSel := run (GateMirror.forward (selPrefix20 (start20 j))) t1 en
  let uPre : State := ⟨uSel.phase, writeBit uSel.basis (e0P20 (start20 j) + 3)
    (uSel.basis (e0P20 (start20 j) + 3) ^^ uSel.basis (e0P20 (start20 j) + 6))⟩
  have hsplitA := leaveAdjust20_forward j
  have huB_eq : uB = run (HighBankAdjust.adjust (ys20 j) (carries20 j) (e0P20 (start20 j) + 3) 1601)
      (t1.drop (measurementCount (GateMirror.forward (selPrefix20 (start20 j))))) uPre := by
    simp only [uB, hbf_split, forward_app, run_append, run_take, hsplitA, en, t1, uSel]
    have hdrop0 : m.drop (measurementCount (GateMirror.forward (entryLeave20 (start20 j)) ++ GateMirror.forward (selPrefix20 (start20 j)))) =
        t1.drop (measurementCount (GateMirror.forward (selPrefix20 (start20 j)))) := by
      simp only [t1, measurementCount_append, List.drop_drop, Nat.add_comm]
    rw [hdrop0, run_cx20, mc_cx20, List.drop_zero]
  have hcar_uPre : ∀ q ∈ carries20 j, uPre.basis q = false := by
    intro q hq
    have hne3 : q ≠ e0P20 (start20 j) + 3 := by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
      rcases pool20_cases j i with ⟨_, ep⟩ | ⟨_, ep⟩ <;> (rw [ep]; unfold Wire at *; omega)
    have hb_eq : uSel.basis q = (run (GateMirror.forward (entryLeave20 (start20 j) ++ selPrefix20 (start20 j))) [] s).basis q := by
      have hba := run_basis_any20 (GateMirror.forward (entryLeave20 (start20 j) ++ selPrefix20 (start20 j))) m [] s s rfl
      conv_lhs at hba => rw [forward_app, run_append, run_take]
      exact congrFun hba q
    simp only [uPre, writeBit, Function.update_of_ne hne3, hb_eq]; exact hcar_after q hq
  have habs : (1601 : Wire) ∉ ys20 j := by
    intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
    rcases bank20_cases j (i := i) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;> (rw [eb] at e; unfold Wire at *; omega)
  have hadj := HighBankAdjust.correct (ys20 j) (carries20 j) (e0P20 (start20 j) + 3) 1601
    (middle20_adjust_nodup j) habs (by simp [carries20, ys20]; omega) uPre
    (t1.drop (measurementCount (GateMirror.forward (selPrefix20 (start20 j))))) hcar_uPre
  rw [← huB_eq] at hadj
  -- Build slot : Fin 22 and value H < 2^(liveW20 - (slot - 1))
  let slot : Fin 22 := if Selector20.enabled20 k then ⟨Selector20.key20 k + 1, by have := k.isLt; unfold Selector20.key20; omega⟩ else ⟨0, by decide⟩
  have htag_uB : ∀ r < 21, uB.basis (tagsP20.getD r 0) = decide (slot.val = r + 1) := by
    intro r hr
    have tr := tagsP20_getD_range hr
    have hnout : tagsP20.getD r 0 ∉ ys20 j := by
      intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
      rcases bank20_cases j (i := i) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;> (rw [eb] at e; unfold Wire at *; omega)
    rw [hadj.2.1 _ hnout]
    simp only [uPre, writeBit, Function.update_of_ne (show tagsP20.getD r 0 ≠ e0P20 (start20 j) + 3 by unfold Wire at *; omega)]
    change uSel.basis (tagsP20.getD r 0) = _
    dsimp only [uSel]; rw [hsel]
    have hclr_tag : ∀ (rs : List MoveChain.Row) (st : State), (∀ row ∈ rs, tagsP20.getD r 0 ≠ row.2) →
        (MoveChain.clrAll (e0P20 (start20 j) + 6) rs st).basis (tagsP20.getD r 0) = st.basis (tagsP20.getD r 0) := by
      intro rs; induction rs with | nil => intro _ _; rfl | cons row rs ih =>
        intro st hne; exact (ih _ (fun r' hr' => hne r' (List.mem_cons_of_mem _ hr'))).trans
          (MoveChain.wb_other _ _ _ _ (hne row List.mem_cons_self))
    rw [hclr_tag _ _ (fun row hrow => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrow; rw [List.mem_range] at hi; unfold Wire at *; omega)]
    have hmem : tagsP20.getD r 0 ∈ List.range' 1559 44 ∨ tagsP20.getD r 0 = e0P20 (start20 j) + 6 ∨
        tagsP20.getD r 0 = e0P20 (start20 j) + 7 := Or.inl (by simp only [List.mem_range'_1]; unfold Wire at *; omega)
    simp only [if_pos hmem, if_neg (show tagsP20.getD r 0 ≠ e0P20 (start20 j) + 6 by unfold Wire at *; omega),
      if_neg (show tagsP20.getD r 0 ≠ e0P20 (start20 j) + 7 by unfold Wire at *; omega)]
    have hval : sym20 j k en.basis (tagsP20.getD r 0) = (Selector20.enabled20 k && decide (r = Selector20.key20 k)) := by
      unfold sym20; rw [(Selector20.selector20_certs k).1 ⟨r, hr⟩]; rfl
    rw [hval]
    by_cases hen : Selector20.enabled20 k = true
    · simp only [slot, hen, ↓reduceIte, Bool.true_and]; exact decide_eq_decide.mpr (by omega)
    · have henf : Selector20.enabled20 k = false := Bool.eq_false_iff.mpr hen
      simp only [slot, henf, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      exact (decide_eq_false (by omega)).symm
  have hscr_uB : ∀ r < 10, uB.basis (poolW20 (start20 j) (22 + r)) = false := by
    intro r hr
    have hp : poolW20 (start20 j) (22 + r) = 1625 + r := by unfold poolW20; rw [if_pos (by omega)]; unfold Wire; omega
    have hnout : poolW20 (start20 j) (22 + r) ∉ ys20 j := by
      intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
      rw [hp] at e; rcases bank20_cases j (i := i) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;> (rw [eb] at e; unfold Wire at *; omega)
    rw [hadj.2.1 _ hnout]
    simp only [uPre, writeBit, Function.update_of_ne (show poolW20 (start20 j) (22 + r) ≠ e0P20 (start20 j) + 3 by rw [hp]; unfold Wire; omega)]
    have hb_eq : uSel.basis (poolW20 (start20 j) (22 + r)) =
        (run (GateMirror.forward (entryLeave20 (start20 j) ++ selPrefix20 (start20 j))) [] s).basis (poolW20 (start20 j) (22 + r)) := by
      have hba := run_basis_any20 (GateMirror.forward (entryLeave20 (start20 j) ++ selPrefix20 (start20 j))) m [] s s rfl
      conv_lhs at hba => rw [forward_app, run_append, run_take]
      exact congrFun hba _
    rw [hb_eq]
    have hnotDst : poolW20 (start20 j) (22 + r) ∉ (GateMirror.forward (entryLeave20 (start20 j) ++ selPrefix20 (start20 j))).map LeaveReadoutFrame.destination := by
      rw [forward_map_dest]; intro hm; obtain ⟨g, hg', e⟩ := List.mem_map.mp hm
      have ht := of_decide_eq_true (List.all_eq_true.mp (beforeFixed20_targets j) g hg')
      rw [e, hp] at ht; unfold Wire at *; omega
    exact (LeaveReadoutFrame.preserved _ _ _ _ hnotDst).trans (hcrt r hr)
  -- Value H = regValue (ys20 j) uB.basis, and padding bits wpP20..liveW20-1 are false in uB
  let H := regValue (ys20 j) uB.basis
  have hH_lt_wp : H < 2 ^ wpP20 (start20 j) := by
    simpa only [H, ys20, List.length_map, List.length_range] using
      regValue_lt (ys20 j) uB.basis
  have hH_holds : HighBankBarrel.holds (bankW20 (start20 j)) (liveW20 (start20 j)) (H <<< CRTBarrel20.entryShift false slot.val) uB := by
    simp only [CRTBarrel20.entryShift, Bool.false_eq_true, ↓reduceIte, Nat.shiftLeft_zero]
    intro i hi
    by_cases hwp : i < wpP20 (start20 j)
    · have hbr := HighBankAdjust.bit_read (ys20 j) i uB.basis (by simp [ys20, hwp])
      have hget : (ys20 j).getD i 0 = bankW20 (start20 j) i := by simp [ys20, List.getD_eq_getElem?_getD, hwp]
      rwa [hget] at hbr
    · have hzeroH : H.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (regValue_lt (ys20 j) uB.basis)
        (by simp only [ys20, List.length_map, List.length_range]; exact Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hzeroH]
      have hnout : bankW20 (start20 j) i ∉ ys20 j := by
        intro hm; obtain ⟨r, hr, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hr
        have := bank20_inj j (by omega) (by omega) e; omega
      rw [hadj.2.1 _ hnout]
      rcases bank20_cases j (i := i) (by omega) with ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, eb, _, _⟩
      · omega
      · omega
      · simp only [uPre, writeBit, Function.update_of_ne (show bankW20 (start20 j) i ≠ e0P20 (start20 j) + 3 by rw [eb]; unfold Wire; omega)]
        have hb_eq : uSel.basis (bankW20 (start20 j) i) =
            (run (GateMirror.forward (entryLeave20 (start20 j) ++ selPrefix20 (start20 j))) [] s).basis (bankW20 (start20 j) i) := by
          have hba := run_basis_any20 (GateMirror.forward (entryLeave20 (start20 j) ++ selPrefix20 (start20 j))) m [] s s rfl
          conv_lhs at hba => rw [forward_app, run_append, run_take]
          exact congrFun hba _
        rw [hb_eq]
        have hnotDst : bankW20 (start20 j) i ∉ (GateMirror.forward (entryLeave20 (start20 j) ++ selPrefix20 (start20 j))).map LeaveReadoutFrame.destination := by
          rw [forward_map_dest]; intro hm; obtain ⟨g, hg', e⟩ := List.mem_map.mp hm
          have ht := of_decide_eq_true (List.all_eq_true.mp (beforeFixed20_targets j) g hg')
          rw [e, eb] at ht; unfold Wire at *; omega
        exact (LeaveReadoutFrame.preserved _ _ _ _ hnotDst).trans (h.padding i (by omega) (by omega))
  have hH_small : H < 2 ^ (liveW20 (start20 j) - (slot.val - 1)) ∧
      (start20 j < 225 → H < 2 ^ (wpP20 (start20 j) - 1)) := by
    have ha0_pos : 1 ≤ a0P20 (start20 j) := by unfold a0P20; omega
    have hbt_eq : bTopP (start20 j) = b0P20 (start20 j) + 18 + wpP20 (start20 j) := by
      have : ∀ m : Fin 10, bTopP (start20 m) = b0P20 (start20 m) + 18 + wpP20 (start20 m) := by decide +kernel
      exact this j
    have hlw21 : 21 ≤ liveW20 (start20 j) := by
      have : ∀ m : Fin 10, 21 ≤ liveW20 (start20 m) := by decide +kernel
      exact this j
    have hX_en : ∀ i < 21, en.basis (a0P20 (start20 j) - 1 + i) = (TrueMiddle20.X j z).testBit i := by
      intro i hi
      rw [hfront0.2.2.2.2.2.1 i (Nat.lt_trans hi (by decide))]; rfl
    have hparE : parityBits20 (ports20 j) en.basis = oddBits (letters 20 (TrueMiddle20.r j z)) :=
      (entry20_parity j s m).trans par
    have htc := trueControls20 j z h.small h.odd h.room en.basis hX_en hparE
    have hclr_out : ∀ q : Nat, (∀ r < 21, q ≠ a0P20 (start20 j) - 1 + r) →
        (MoveChain.clrAll (e0P20 (start20 j) + 6) (moveRows20 (start20 j))
          ⟨en.phase, fun w =>
            if w ∈ List.range' 1559 44 ∨ w = e0P20 (start20 j) + 6 ∨ w = e0P20 (start20 j) + 7
            then (if w = e0P20 (start20 j) + 6 then sym20 j k en.basis 300
                  else if w = e0P20 (start20 j) + 7 then sym20 j k en.basis 301
                  else sym20 j k en.basis w)
            else en.basis w⟩).basis q =
        (if q ∈ List.range' 1559 44 ∨ q = e0P20 (start20 j) + 6 ∨ q = e0P20 (start20 j) + 7
         then (if q = e0P20 (start20 j) + 6 then sym20 j k en.basis 300
               else if q = e0P20 (start20 j) + 7 then sym20 j k en.basis 301
               else sym20 j k en.basis q)
         else en.basis q) := by
      intro q hq
      have aux : ∀ (rs : List MoveChain.Row) (st : State), (∀ row ∈ rs, q ≠ row.2) →
          (MoveChain.clrAll (e0P20 (start20 j) + 6) rs st).basis q = st.basis q := by
        intro rs; induction rs with | nil => intro _ _; rfl | cons row rs ih =>
          intro st hne; exact (ih _ (fun r' hr' => hne r' (List.mem_cons_of_mem _ hr'))).trans
            (MoveChain.wb_other _ _ _ _ (hne row List.mem_cons_self))
      exact aux _ _ (fun row hrow => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrow; rw [List.mem_range] at hi; exact hq i hi)
    have huSel_q (q : Nat) (hq : ∀ r < 21, q ≠ a0P20 (start20 j) - 1 + r) :
        uSel.basis q = (if q ∈ List.range' 1559 44 ∨ q = e0P20 (start20 j) + 6 ∨ q = e0P20 (start20 j) + 7
          then (if q = e0P20 (start20 j) + 6 then sym20 j k en.basis 300
                else if q = e0P20 (start20 j) + 7 then sym20 j k en.basis 301
                else sym20 j k en.basis q)
          else en.basis q) := by
      change (run (GateMirror.forward (selPrefix20 (start20 j))) t1 en).basis q = _
      rw [hsel]; exact hclr_out q hq
    have hbank_uPre : regValue (ys20 j) uPre.basis = regValue (ys20 j) s.basis := by
      rw [regValue_eq_iff]; intro q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
      rcases bank20_cases j (i := i) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩
      · rw [eb]
        have hne3 : (e0P20 (start20 j) + i : Wire) ≠ e0P20 (start20 j) + 3 := by omega
        simp only [uPre, writeBit, Function.update_of_ne hne3]
        rw [huSel_q (e0P20 (start20 j) + i) (fun r _ => by omega),
          if_neg (by simp only [List.mem_range'_1]; omega)]
        exact hkeptE (e0P20 (start20 j) + i) (by omega)
      · rw [eb]
        have hne3 : (bTopP (start20 j) + 1 + i - wpP20 (start20 j) : Wire) ≠ e0P20 (start20 j) + 3 := by unfold Wire; omega
        simp only [uPre, writeBit, Function.update_of_ne hne3]
        rw [huSel_q (bTopP (start20 j) + 1 + i - wpP20 (start20 j)) (fun r _ => by omega),
          if_neg (by simp only [List.mem_range'_1]; omega)]
        exact hkeptE (bTopP (start20 j) + 1 + i - wpP20 (start20 j)) (by omega)
      · omega
    have hH_val : H = HighBankAdjust.adjusted (regValue (ys20 j) s.basis) (wpP20 (start20 j))
        (uSel.basis (e0P20 (start20 j) + 3) ^^ uSel.basis (e0P20 (start20 j) + 6)) (uSel.basis 1601) := by
      have hv := hadj.2.2
      rw [show (ys20 j).length = wpP20 (start20 j) by simp [ys20], hbank_uPre] at hv
      have h3 : uPre.basis (e0P20 (start20 j) + 3) = (uSel.basis (e0P20 (start20 j) + 3) ^^ uSel.basis (e0P20 (start20 j) + 6)) := by
        simp [uPre, writeBit]
      have h1601 : uPre.basis 1601 = uSel.basis 1601 := by
        simp only [uPre, writeBit, Function.update_of_ne (show (1601 : Wire) ≠ e0P20 (start20 j) + 3 by unfold Wire; omega)]
      rw [h3, h1601] at hv; exact hv
    have hu3 : uSel.basis (e0P20 (start20 j) + 3) = decide (Shadow.far (sbP20 (start20 j)) 20 z) := by
      rw [huSel_q _ (fun r _ => by omega),
        if_neg (by simp only [List.mem_range'_1]; omega)]
      exact (hkeptE _ (by omega)).trans h.far
    have hu6 : uSel.basis (e0P20 (start20 j) + 6) =
        if Shadow.far (sbP20 (start20 j)) 20 z then !HighBankSum.cross17 (TrueMiddle20.d j z) else false := by
      rw [huSel_q _ (fun r _ => by omega),
        if_pos (Or.inr (Or.inl rfl)), if_pos rfl]
      exact htc.1
    have hu1601 : uSel.basis 1601 = sym20 j k en.basis 1601 := by
      rw [huSel_q 1601 (fun r _ => by omega),
        if_pos (Or.inl (by simp only [List.mem_range'_1]; decide)),
        if_neg (by omega), if_neg (by omega)]
    by_cases hf : Shadow.far (sbP20 (start20 j)) 20 z
    · have hH_eq : H = HighBankAdjust.adjusted (Shadow.high (sbP20 (start20 j)) 20 z) (wpP20 (start20 j))
          (HighBankSum.cross17 (TrueMiddle20.d j z)) (TrueMiddle20.neg j z) := by
        rw [hH_val, h.bank, if_pos hf, hu3, decide_eq_true hf, hu6, if_pos hf, Bool.true_xor, Bool.not_not, hu1601,
          htc.2.2.1 hf]
        unfold TrueMiddle20.neg
        exact (HighBankSum.adjusted_gate (Shadow.high (sbP20 (start20 j)) 20 z) (wpP20 (start20 j))
          (HighBankSum.cross17 (TrueMiddle20.d j z)) _ (by have := h.room; omega)).symm
      have short (active : start20 j < 225) : H < 2 ^ (wpP20 (start20 j) - 1) := by
        rw [hH_eq]
        exact adjusted_lt_short _ _ _ _ (by simpa only [Shadow.far] using hf) (h.toNumeric20.earlyRoom active)
      refine ⟨?_, short⟩
      have hkey_eq : slot.val - 1 = (TrueMiddle20.key j z).val := by
        have hen : Selector20.enabled20 k = true := by
          unfold k actualMode20 Selector20.enabled20
          by_cases hu : 2 ^ sbP20 (start20 j) ≤ z.u <;> simp [hf, hu, Fin.ext_iff]
        have hk_eq : Selector20.key20 k = (TrueMiddle20.key j z).val := by
          unfold k actualMode20 Selector20.key20 TrueMiddle20.key
          by_cases hu : 2 ^ sbP20 (start20 j) ≤ z.u <;> (simp [hf, hu]; try omega)
        simp [slot, hen, hk_eq]
      rw [hH_eq, hkey_eq]
      have hlaw := (far_result20 (sbP20 (start20 j)) (wpP20 (start20 j)) z h.small hf h.odd h.room).2
      change TrueMiddle20.F j z = 2 ^ (TrueMiddle20.key j z).val *
        HighBankAdjust.adjusted (Shadow.high (sbP20 (start20 j)) 20 z) (wpP20 (start20 j))
          (HighBankSum.cross17 (TrueMiddle20.d j z)) (TrueMiddle20.neg j z) + TrueMiddle20.X j z % 2 ^ (TrueMiddle20.key j z).val at hlaw
      have hF := h.fit
      have hmul : 2 ^ (TrueMiddle20.key j z).val *
          HighBankAdjust.adjusted (Shadow.high (sbP20 (start20 j)) 20 z) (wpP20 (start20 j))
            (HighBankSum.cross17 (TrueMiddle20.d j z)) (TrueMiddle20.neg j z) <
          2 ^ (TrueMiddle20.key j z).val * 2 ^ (liveW20 (start20 j) - (TrueMiddle20.key j z).val) := by
        rw [← pow_add, Nat.add_sub_of_le (by have := (TrueMiddle20.key j z).isLt; omega)]
        omega
      exact Nat.lt_of_mul_lt_mul_left hmul
    · have hH0 : H = 0 := by
        rw [hH_val, h.bank, if_neg hf, hu3, decide_eq_false hf, hu6, if_neg hf, Bool.false_xor]
        unfold HighBankAdjust.adjusted; cases uSel.basis 1601 <;> simp
      rw [hH0]; exact ⟨Nat.two_pow_pos _, fun _ => Nat.two_pow_pos _⟩
  dsimp only
  intro t
  have forward := barrel20_result j false slot H uB t hH_lt_wp hH_small.2 hH_small.1 hH_holds htag_uB hscr_uB
  exact ⟨barrel20_roundtrip j slot H uB _ t hH_lt_wp hH_small.2 hH_small.1 hH_holds htag_uB hscr_uB,
    forward.phase, forward.frame⟩

theorem leaveAfter20_validC (j : Fin 10) (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : Inputs20 j s z g0 s0) :
    let uB := run (GateMirror.forward (leaveBefore20 (start20 j))) m s
    let uA := run (barrel20 (start20 j) false) (m.drop (measurementCount (GateMirror.forward (leaveBefore20 (start20 j))))) uB
    (Prepared uA (leaveAfter20 (start20 j)) ∧ Ready uA (leaveAfter20 (start20 j))) ∧
    (run (GateMirror.forward (afterHead20 (start20 j) ++ (lowRest20 (start20 j) ++ leaveStoreMapped20 (start20 j))))
      [] uA).basis 1556 = false := by
  have hg := geom20_facts j; dsimp only at hg
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  let u := flags20 z g0 s0
  have hflag := recordedFlag20 j s z g0 s0 h.small h.odd h.record h.far h.side
  let xs := SkywalkTrace.trace 20 (SkywalkRails.encode g0 s0 z.u z.v)
  have par := recordedParity20 j s z g0 s0 h.small h.odd h.record
  have ev := recordedEvents20 j s z g0 s0 h.small h.odd h.record
  have hcrt : ∀ k < 10, s.basis (poolW20 (start20 j) (22 + k)) = false := fun k hk => by
    have hp : poolW20 (start20 j) (22 + k) = 1625 + k := by unfold poolW20; rw [if_pos (by omega)]; unfold Wire; omega
    rw [hp]; exact h.cPool _ (by omega) (by omega)
  have hwhole (t : List Bool) := whole20_result j s t z u.1 u.2 h.small h.odd h.room h.toNumeric20.earlyRoom h.fit h.nextFarSmall h.ready
    h.fresh h.scratch h.temp h.clean h.cPool h.padding h.bank h.zero par h.far h.side ev.2
    xs (SkywalkTrace.trace_length _ _) (certifiedChain20 _ _ _ _ h.small h.odd)
    (firstSwap20 _ _ _ _ h.small h.odd) ev.1 hflag
  have hcore (t : List Bool) := core20_result j s t z u.1 u.2 h.small h.odd h.room h.toNumeric20.earlyRoom h.fit h.ready
    h.fresh h.scratch h.temp h.clean (h.cPool 1623 (by decide) (by omega)) (h.cPool 1624 (by decide) (by omega)) hcrt
    h.padding h.bank h.zero par h.far h.side ev.2 hflag
  have hbs (t : List Bool) := beforeStore20_result j s t z u.1 u.2 h.small h.odd h.room h.toNumeric20.earlyRoom h.fit h.nextFarSmall h.ready
    h.fresh h.scratch h.temp h.clean h.cPool h.padding h.bank h.zero par h.far h.side ev.2 hflag
  have hbf_split := leaveBefore20_split (start20 j)
  have hcar_after := hcar_after20 j s z g0 s0 h
  have hbf_phase := (leaveBefore20_valid j s z g0 s0 h).2.1
  have h_mid := barrel20_mid_rt j s m z g0 s0 h
  let uB := run (GateMirror.forward (leaveBefore20 (start20 j))) m s
  let uA := run (barrel20 (start20 j) false) (m.drop (measurementCount (GateMirror.forward (leaveBefore20 (start20 j))))) uB
  have huA_phase : uA.phase = s.phase := ((h_mid _).2.1).trans (hbf_phase m)
  have haf_phase : ∀ t, (run (GateMirror.forward (leaveAfter20 (start20 j))) t uA).phase = uA.phase := by
    intro t
    have hP : ∀ t', (run (GateMirror.forward (leaveBefore20 (start20 j)) ++ barrel20 (start20 j) false) t' s).phase = s.phase := fun t' => by
      rw [run_append, run_take]
      have hbe : run (GateMirror.forward (leaveBefore20 (start20 j))) t' s = uB :=
        state_eq_of_phase_basis ((hbf_phase t').trans (hbf_phase m).symm) (run_basis_any20 _ t' m s s rfl)
      rw [hbe]; exact ((h_mid _).2.1).trans (hbf_phase m)
    have hPQ : ∀ t', (run ((GateMirror.forward (leaveBefore20 (start20 j)) ++ barrel20 (start20 j) false) ++
        GateMirror.forward (leaveAfter20 (start20 j))) t' s).phase = s.phase := fun t' => by
      rw [← leaveP20_def]; exact (hwhole t').1
    have hp := phase_step_any20 _ _ s hP hPQ m t
    have huA_eq : run (GateMirror.forward (leaveBefore20 (start20 j)) ++ barrel20 (start20 j) false) m s = uA := by
      simp only [uA, uB, run_append, run_take]
    rwa [huA_eq] at hp
  have haf_prep : Prepared uA (leaveAfter20 (start20 j)) :=
    all_prepared _ uA (leaveAfter20_ok j).1 haf_phase
  -- Ready for `leaveAfter20` via the 4 pieces
  have h1624_uA : uA.basis 1624 = false := by
    have hnot : (1624 : Wire) ∉ wires (barrel20 (start20 j) false) := by
      intro hm; rcases barrel20_wires j false 1624 hm with ⟨i, hi, e⟩ | ⟨r, hr, e⟩ | ht
      · rcases bank20_cases j (i := i) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;> (rw [eb] at e; unfold Wire at *; omega)
      · have hp : poolW20 (start20 j) (22 + r) = 1625 + r := by unfold poolW20; rw [if_pos (by omega)]; unfold Wire; omega
        rw [hp] at e; unfold Wire at *; omega
      · have := tagsP20_range 1624 ht; unfold Wire at *; omega
    rw [run_preserves_outside _ _ _ 1624 hnot]
    have hb_eq := congrFun (run_basis_any20 (GateMirror.forward (leaveBefore20 (start20 j))) m [] s s rfl) 1624
    rw [hb_eq, hbf_split, forward_app, run_append, run_take]
    -- 1624 is in carries20 j (poolW20 21 = 1624), preserved by adjustG!
    have h1624_mem : (1624 : Wire) ∈ carries20 j := by
      refine List.mem_map.mpr ⟨21, List.mem_range.mpr (by omega), ?_⟩
      unfold poolW20; rw [if_pos (by omega)]
    rw [leaveAdjust20_forward j, run_append, run_take]
    have habs : (1601 : Wire) ∉ ys20 j := by
      intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
      rcases bank20_cases j (i := i) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;> (rw [eb] at e; unfold Wire at *; omega)
    have hnout : (1624 : Wire) ∉ ys20 j := by
      intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
      rcases bank20_cases j (i := i) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;> (rw [eb] at e; unfold Wire at *; omega)
    have hcar_pre : ∀ q ∈ carries20 j, (run [.CX (e0P20 (start20 j) + 6) (e0P20 (start20 j) + 3)] []
        (run (GateMirror.forward (entryLeave20 (start20 j) ++ selPrefix20 (start20 j))) [] s)).basis q = false := by
      intro q hq
      have hne3 : q ≠ e0P20 (start20 j) + 3 := by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
        rcases pool20_cases j i with ⟨_, ep⟩ | ⟨_, ep⟩ <;> (rw [ep]; unfold Wire at *; omega)
      rw [run_cx20]; simp only [writeBit, Function.update_of_ne hne3]; exact hcar_after q hq
    have hadj := HighBankAdjust.correct (ys20 j) (carries20 j) (e0P20 (start20 j) + 3) 1601
      (middle20_adjust_nodup j) habs (by simp [carries20, ys20]; omega) _ [] hcar_pre
    simp only [List.drop_nil]
    exact (hadj.2.1 1624 hnout).trans (hcar_pre 1624 h1624_mem)
  have hrA1 := ready_of_checkMask (afterHead20 (start20 j)) uA 0 (1 <<< 1624) (afterHead20_check j) (by
    intro q hq; rw [testBit_one_shl] at hq
    have heq : 1624 = q := of_decide_eq_true hq; rw [← heq]; exact h1624_uA)
  let uCore := run (GateMirror.forward (afterHead20 (start20 j))) [] uA
  have huCore_basis : uCore.basis = (run (core20Prog j) m s).basis := by
    rw [core20_split j, run_append, run_take]
    have huA_eq : run (GateMirror.forward (leaveBefore20 (start20 j)) ++ barrel20 (start20 j) false) m s = uA := by
      simp only [uA, uB, run_append, run_take]
    rw [huA_eq]
    exact run_basis_any20 _ [] _ uA uA rfl
  have hrA2 := ready_of_checkMask (lowRest20 (start20 j)) uCore (1 <<< 1558)
    (GateMirror.interval (b0P20 (start20 j)) (lowsP20 (start20 j)) ||| GateMirror.interval 1559 44 |||
      (1 <<< 1557) ||| (1 <<< 1558)) (lowRest20_check j) (by
      have hent := entry20_core j s m z u.1 u.2 h.small h.ready h.fresh h.scratch h.temp
        (far (sbP20 (start20 j)) 20 z ∧ farKey20 (sbP20 (start20 j)) z = 0) (glueBound20 j z u.2 h.small) hflag
      intro q hq
      simp only [Nat.testBit_or, testBit_interval, testBit_one_shl, Bool.or_eq_true, decide_eq_true_eq] at hq
      rw [huCore_basis]
      rcases hq with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | h57) | h58
      · have hmem : (q : Wire) ∈ fullM20 j := List.mem_map.mpr ⟨q - b0P20 (start20 j), List.mem_range.mpr (by omega), by unfold Wire; omega⟩
        exact (regValue_zero _ _).mp (hcore m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q hmem
      · exact (hcore m).2.2.2.1 q h1 (by unfold Wire at *; omega)
      · subst h57; exact ((hcore m).2.2.2.2.2.2.2.2.2.2.1).trans hent.2.2.2.2.1.1
      · subst h58; exact ((hcore m).2.2.2.2.2.2.2.2.2.2.2.1).trans hent.2.2.2.2.1.2)
  let uLowR := run (GateMirror.forward (lowRest20 (start20 j))) [] uCore
  have huLowR_eq : uLowR.basis = (run (fullProg20 j ++ releaseMaskP20 j) m s).basis := by
    rw [full_release_split j, run_append, run_take]
    exact run_basis_any20 _ [] _ uCore _ huCore_basis
  have hrA3a := ready_of_checkMask (storePart1_20 (start20 j)) uLowR (GateMirror.interval 1559 44)
    (storeAllow1_20 (start20 j)) (storePart1_check j) (by
      intro q hq
      unfold storeAllow1_20 at hq
      rw [Nat.testBit_or, testBit_interval, testBit_interval, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hq
      rw [huLowR_eq]
      have hnotSM : (q : Wire) ∉ smallM20 j := by
        intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi; unfold Wire at *; omega
      have hnotRM : (q : Wire) ∉ (releaseMaskP20 j).map LeaveReadoutFrame.destination :=
        releaseMaskP20_notDst j q (by unfold Wire at *; omega) (by unfold Wire at *; omega)
      rw [run_append, run_take, LeaveReadoutFrame.preserved _ _ _ _ hnotRM]
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ((hbs m).2.2.2.2.2.2.2.2.2.2 q (by unfold Wire at *; omega) (by unfold Wire at *; omega) hnotSM).trans ((hcore m).2.2.2.1 q h1 (by unfold Wire at *; omega))
      · have hout : HighBankBarrel.outside (bankW20 (start20 j)) (wpP20 (start20 j) + 20) q ∧
            (∀ r ∈ columnsP20 (start20 j), (q : Wire) ≠ r.shadow ∧ (q : Wire) ≠ r.tube) := by
          refine ⟨fun t ht e => ?_, fun r hr => ?_⟩
          · rcases bank20_cases j ht with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;> (rw [eb] at e; unfold Wire at *; omega)
          · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at ht
            rcases bank20_cases j (i := t) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
              (dsimp only; rw [eb]; unfold Wire at *; omega)
        exact ((hbs m).2.2.2.2.2.2.2.2.2.2 q (by unfold Wire at *; omega) (by unfold Wire at *; omega) hnotSM).trans
          (((hcore m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 q (by unfold Wire at *; omega) (by unfold Wire at *; omega)
            (by unfold Wire at *; omega) hout.1 hout.2 (by unfold Wire at *; omega)).trans
            ((entry20_keep j q (by unfold Wire at *; omega) s m).trans (h.cPool q h1 (by unfold Wire at *; omega)))))
  let uP1 := run (GateMirror.forward (storePart1_20 (start20 j))) [] uLowR
  have huP1_1558 : uP1.basis 1558 = false := by
    have hlow58 : uLowR.basis 1558 = false := hrA2.2 1558 (by rw [testBit_one_shl]; decide)
    have hnotMid : (1558 : Wire) ∉ (GateMirror.forward (storePart1Mid20 (start20 j))).map LeaveReadoutFrame.destination := by
      rw [forward_map_dest]; intro hm; obtain ⟨g, hg', e⟩ := List.mem_map.mp hm
      have ht := of_decide_eq_true (List.all_eq_true.mp (storePart1Mid_no1558 j) g hg')
      exact ht e
    simp only [uP1, storePart1_forward, run_append, run_take, run_x20]
    simp only [writeBit, Function.update_self]
    rw [LeaveReadoutFrame.preserved _ _ _ _ hnotMid]
    simp only [run_x20, writeBit, Function.update_self, Bool.not_not, hlow58]
  have hrA3b : Ready uP1 [.make 1556 1557 1558] := ⟨huP1_1558, trivial⟩
  let uP2 := run (GateMirror.forward [.make 1556 1557 1558]) [] uP1
  have hrA3c := ready_of_checkMask (storePart2_20 (start20 j)) uP2 0 (GateMirror.interval 1559 44) (storePart2_check j) (by
    intro q hq
    rw [testBit_interval, decide_eq_true_eq] at hq
    have hne : q ≠ 1558 := by omega
    have hb : uP2.basis q = uP1.basis q := by
      simp only [uP2, forward_make20, run_ccx20, writeBit, Function.update_of_ne hne]
    rw [hb]; exact hrA3a.2 q (by rw [testBit_interval, decide_eq_true_eq]; exact hq))
  have hrA3 : Ready uLowR (leaveStoreMapped20 (start20 j)) := by
    rw [storeMapped20_split3]
    exact ready_append _ _ uLowR hrA3a.1 (ready_append _ _ uP1 hrA3b hrA3c.1)
  let uBS := run (GateMirror.forward (leaveStoreMapped20 (start20 j))) [] uLowR
  have huBS_basis : uBS.basis = (run (beforeStore20 j) m s).basis := by
    rw [beforeStore20_split j, run_append, run_take]
    exact run_basis_any20 _ [] _ uLowR _ huLowR_eq
  have hrA4 : Ready uBS (leaveLowClose20 (start20 j) ++ leaveClose20 (start20 j)) := by
    have hsafe := safe_append (lowClose20_safe j) (close20_safe j)
    refine (hsafe uBS ?_).1
    intro q hq; rw [huBS_basis]
    rcases hq with rfl | ⟨h1, h2⟩
    · exact (hbs m).2.1
    · have hnotSM : (q : Wire) ∉ smallM20 j := by
        intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi; unfold Wire at *; omega
      exact ((hbs m).2.2.2.2.2.2.2.2.2.1 q (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega)).trans
        (((hbs m).2.2.2.2.2.2.2.2.2.2 q (by unfold Wire at *; omega) (by unfold Wire at *; omega) hnotSM).trans ((hcore m).2.2.2.1 q h1 (by unfold Wire at *; omega)))
  have haf_ready : Ready uA (leaveAfter20 (start20 j)) := by
    rw [leaveAfter20_split4]
    exact ready_append _ _ uA hrA1.1 (ready_append _ _ uCore hrA2.1 (ready_append _ _ uLowR hrA3 hrA4))
  have hclean56 : (run (GateMirror.forward (afterHead20 (start20 j) ++ (lowRest20 (start20 j) ++
      leaveStoreMapped20 (start20 j)))) [] uA).basis 1556 = false := by
    have hr : run (GateMirror.forward (afterHead20 (start20 j) ++ (lowRest20 (start20 j) ++
        leaveStoreMapped20 (start20 j)))) [] uA = uBS := by
      simp only [uBS, uLowR, uCore, forward_app, run_append, run_take, List.drop_nil]
    rw [hr, huBS_basis]; exact (hbs m).2.1
  exact ⟨⟨haf_prep, haf_ready⟩, hclean56⟩

theorem leaveAfter20_valid (j : Fin 10) (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : Inputs20 j s z g0 s0) :
    let uB := run (GateMirror.forward (leaveBefore20 (start20 j))) m s
    let uA := run (barrel20 (start20 j) false) (m.drop (measurementCount (GateMirror.forward (leaveBefore20 (start20 j))))) uB
    Prepared uA (leaveAfter20 (start20 j)) ∧ Ready uA (leaveAfter20 (start20 j)) :=
  (leaveAfter20_validC j s m z g0 s0 h).1

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20.leave20_roundtrip
end RoundtripPieces


/-! ### Section 4 (Stage 6B3): `leaveP20Red_pair`, `leaveP20Red_keeps`, `leaveP20Red_keeps_mirror` -/

namespace TrimAdmission
open Shadow20.TrimHigh Partial GateMirror DeadJoin WideReference
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem mask_sound (xs : List Wire) (s : State)
    (h : ∀ q ∈ xs, s.basis q = false) : Masked s (maskSites xs) :=
  fun q hq => h q ((testBit_maskSites xs q).mp hq)

private def knownZero (m : Nat) : Gate → Bool
  | .x _ => false
  | .cx a t => m.testBit a && m.testBit t
  | .ccx a b t | .make a b t => (m.testBit a || m.testBit b) && m.testBit t
  | .pop _ _ _ => true

def zeroAfter (m : Nat) (g : Gate) : Nat :=
  if knownZero m g then addBit m (target g) else cutBit m (target g)

private theorem zeroAfter_sound (m : Nat) (g : Gate) (s : State)
    (h : Masked s m) : Masked (transition g s) (zeroAfter m g) := by
  intro q hq
  by_cases eq : q = target g
  · subst q
    have known : knownZero m g = true := by
      by_cases hg : knownZero m g = true
      · exact hg
      · simp [zeroAfter, hg, cut_bit] at hq
    cases g with
    | x t => simp [knownZero] at known
    | cx a t =>
      obtain ⟨ha, ht⟩ := Bool.and_eq_true_iff.mp known
      simp [transition, front, run, target, writeBit, h a ha, h t ht]
    | ccx a b t | make a b t =>
      obtain ⟨hab, ht⟩ := Bool.and_eq_true_iff.mp known
      rcases Bool.or_eq_true_iff.mp hab with ha | hb
      · simp [transition, front, run, target, writeBit, h a ha, h t ht]
      · simp [transition, front, run, target, writeBit, h b hb, h t ht]
    | pop a b t => exact transition_pop a b t s
  · have old : m.testBit q = true := by
      unfold zeroAfter at hq
      split at hq
      · simpa [add_bit, eq] using hq
      · simpa [cut_bit, eq] using hq
    exact (transition_ne g s q eq).trans (h q old)

theorem zeroScan_sound (gs : List Gate) (m : Nat) (s : State) (h : Masked s m) :
    Masked (run (GateMirror.forward gs) [] s) (gs.foldl zeroAfter m) := by
  induction gs generalizing m s with
  | nil => exact h
  | cons g gs ih =>
    rw [run_forward_cons]
    exact ih _ _ (zeroAfter_sound m g s h)

def farFlag (j : Fin 10) : Wire := e0P20 (start20 j) + 3

def nearInputs (j : Fin 10) : List Wire :=
  watched20 j ++ ([farFlag j, e0P20 (start20 j) + 4, e0P20 (start20 j) + 5] ++
    (1556 :: 1557 :: 1558 :: fullC20))

def beforeMove (s : Nat) : List Gate :=
  let h := sbP20 s
  firstRows20 s h ++ shortCell20 s h ++ headEnd20 s h ++
  [.pop (s + 35) (h + 807) (s + h + 57)] ++ headA1_20 s ++
  [.cx (h + 1583) 1559] ++ headC0_20 s ++
  [.make (tagsP20.getD 0 0) (a0P20 s - 1) (e0P20 s + 6), .cx (e0P20 s + 6) (a0P20 s - 1)]

def afterMove (s : Nat) : List Gate :=
  leaveFix5Post20 s ++ [.cx (e0P20 s+6) (e0P20 s+3)]

theorem beforeMove_split (s : Nat) :
    beforeCore s = beforeMove s ++ (rowGates (e0P20 s+6) ((moveRows20 s).drop 1) ++ afterMove s) := by
  simp only [beforeCore,beforeMove,afterMove,List.append_assoc]

def preMoveMask (j : Fin 10) : Nat :=
  (beforeMove (start20 j)).foldl zeroAfter (maskSites (nearInputs j))

theorem nearRowsCheck : ∀ j : Fin 10,
    ((moveRows20 (start20 j)).drop 1).all (fun r => (preMoveMask j).testBit r.1 &&
      decide (r.1 ≠ e0P20 (start20 j)+6 ∧ r.2 ≠ e0P20 (start20 j)+6)) = true := by decide +kernel

end TrimAdmission
end ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
end
