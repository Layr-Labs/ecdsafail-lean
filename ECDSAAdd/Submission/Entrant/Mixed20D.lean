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
import ECDSAAdd.Submission.Entrant.Mixed20B

set_option linter.constructorNameAsVariable false
section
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
namespace TrimAdmission
open Shadow20.TrimHigh Partial GateMirror DeadJoin WideReference
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

private theorem nearCheck : ∀ j : Fin 10,
    ((afterMove (start20 j)).foldl zeroAfter (preMoveMask j)).testBit (farFlag j) = true := by
  decide +kernel

private theorem nearInitial (j : Fin 10) (s : State) (z : SkywalkNat.State) (g sg : Bool)
    (h : Inputs20 j s z g sg) (near : ¬ Shadow.far (sbP20 (start20 j)) 20 z) :
    Masked s (maskSites (nearInputs j)) := by
  apply mask_sound
  intro q hq
  unfold nearInputs at hq
  obtain qwatched | hq := List.mem_append.mp hq
  · exact h.zero q qwatched
  obtain flags | scratch := List.mem_append.mp hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at flags
    rcases flags with rfl | rfl | rfl
    · exact h.far.trans (decide_eq_false near)
    · rw [h.side, decide_eq_false near, Bool.false_and]
    · exact h.fresh
  · exact h.scratch q scratch

attribute [local irreducible] run in
private theorem nearMove (j : Fin 10) (v : State) (masked : Masked v (preMoveMask j)) :
    run (MoveChain.rows (e0P20 (start20 j)+6) ((moveRows20 (start20 j)).drop 1)) [] v = v := by
  apply MoveChain.rows_cold
  intro r hr
  have hrow := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (nearRowsCheck j) r hr)
  exact ⟨masked _ hrow.1, of_decide_eq_true hrow.2⟩

attribute [local irreducible] run in
private theorem nearBasis (j : Fin 10) (s : State) (z : SkywalkNat.State) (g sg : Bool)
    (h : Inputs20 j s z g sg) (near : ¬ Shadow.far (sbP20 (start20 j)) 20 z) :
    (run (GateMirror.forward (beforeCore (start20 j))) [] s).basis (farFlag j) = false := by
  let v := run (GateMirror.forward (beforeMove (start20 j))) [] s
  have masked : Masked v (preMoveMask j) := zeroScan_sound _ _ _ (nearInitial j s z g sg h near)
  rw [beforeMove_split, run_forward_append, run_forward_append, rowGates_forward]
  change (run (GateMirror.forward (afterMove (start20 j))) [] (run _ [] v)).basis (farFlag j) = false
  rw [nearMove j v masked]
  exact zeroScan_sound _ _ _ masked _ (nearCheck j)

private theorem registerQuiet : ∀ j : Fin 10,
    maskSites ((beforeCore (start20 j)).map GateMirror.target) &&&
      maskSites (ys20 j ++ carries20 j) = 0 := by
  decide +kernel

attribute [local irreducible] run in
private theorem sameRegister (j : Fin 10) (s : State) (q : Wire)
    (hq : q ∈ ys20 j ++ carries20 j) :
    (run (GateMirror.forward (beforeCore (start20 j))) [] s).basis q = s.basis q := by
  apply DeadJoin.keeps_of_targets57
  intro g hg eq
  have targetBit : (maskSites ((beforeCore (start20 j)).map GateMirror.target)).testBit q = true :=
    (testBit_maskSites _ _).mpr (List.mem_map.mpr ⟨g, hg, eq⟩)
  have bankBit : (maskSites (ys20 j ++ carries20 j)).testBit q = true :=
    (testBit_maskSites _ _).mpr hq
  have same := congrArg (fun m : Nat => m.testBit q) (registerQuiet j)
  dsimp only at same
  simp [Nat.testBit_and, targetBit, bankBit] at same

attribute [local irreducible] run in
theorem widePremises (j : Fin 10) (s : State) (z : SkywalkNat.State) (g sg : Bool)
    (h : Inputs20 j s z g sg)
    (room : Shadow.high (sbP20 (start20 j)) 20 z + 1 < 2^(wpP20 (start20 j)-1)) :
    let t := run (GateMirror.forward (beforeCore (start20 j))) [] s
    (∀ q ∈ carries20 j, t.basis q = false) ∧
    regValue (ys20 j) t.basis + 1 < 2^(wpP20 (start20 j)-1) ∧
    (t.basis (farFlag j) = true → 1 ≤ regValue (ys20 j) t.basis) := by
  dsimp only
  let t := run (GateMirror.forward (beforeCore (start20 j))) [] s
  have bank : regValue (ys20 j) t.basis = regValue (ys20 j) s.basis := by
    rw [regValue_eq_iff]
    exact fun q hq => sameRegister j s q (List.mem_append_left _ hq)
  refine ⟨fun q hq => (sameRegister j s q (List.mem_append_right _ hq)).trans (h.clean q hq), ?_, ?_⟩
  · rw [bank, h.bank]
    by_cases hf : Shadow.far (sbP20 (start20 j)) 20 z
    · simpa only [if_pos hf] using room
    · rw [if_neg hf]
      have width : ∀ k : Fin 10, 0 < wpP20 (start20 k) - 1 := by decide
      exact Nat.one_lt_two_pow (Nat.ne_of_gt (width j))
  · intro active
    rw [bank, h.bank]
    by_cases hf : Shadow.far (sbP20 (start20 j)) 20 z
    · rw [if_pos hf]
      have high : 2 ≤ Shadow.high (sbP20 (start20 j)) 20 z := hf
      omega
    · exact False.elim (Bool.noConfusion ((nearBasis j s z g sg h hf).symm.trans active))

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20.TrimAdmission.wideActual
private def alwaysClean (j : Fin 10) : List Wire :=
  carries20 j ++ (watched20 j ++ ((e0P20 (start20 j) + 5) :: 1556 :: 1557 :: 1558 :: fullC20))

private def readyResult (base : Nat) : Option Nat → Bool
  | none => false
  | some req => decide (req ||| base = base)

private theorem readyResult_some (base : Nat) (req : Option Nat) (ok : readyResult base req = true) :
    ∃ need, req = some need ∧ need ||| base = base := by
  cases req with
  | none => simp [readyResult] at ok
  | some need => exact ⟨need, rfl, by simpa only [readyResult, decide_eq_true_eq] using ok⟩

private theorem readyRegisterMask : ∀ j : Fin 10,
    StairLoan.nodupMask (ys20 j ++ carries20 j) 0 = true := by
  decide +kernel

private def prefixReadyCheck (j : Fin 10) : Bool :=
  readyResult (maskSites (alwaysClean j)) (bitCheck (beforeCore (start20 j)) 0)

private theorem prefixReadyAll : ∀ j : Fin 10, prefixReadyCheck j = true := by decide +kernel

theorem reducedReady (j : Fin 10) (s : State) (z : SkywalkNat.State) (g sg : Bool)
    (h : Inputs20 j s z g sg) : Ready s (beforeRow20 (start20 j)) := by
  have initial : Masked s (maskSites (alwaysClean j)) := by
    apply mask_sound
    intro q hq
    unfold alwaysClean at hq
    obtain carry | hq := List.mem_append.mp hq
    · exact h.clean q carry
    obtain watched | fresh := List.mem_append.mp hq
    · exact h.zero q watched
    rcases List.mem_cons.mp fresh with rfl | scratch
    · exact h.fresh
    · exact h.scratch q scratch
  obtain ⟨req, eq, subset⟩ := readyResult_some (maskSites (alwaysClean j))
    (bitCheck (beforeCore (start20 j)) 0) (prefixReadyAll j)
  have needed : Masked s req := by
    intro q hq
    apply initial q
    have bit := congrArg (fun n : Nat => n.testBit q) subset
    dsimp only at bit
    rw [Nat.testBit_or, hq, Bool.true_or] at bit
    exact bit.symm
  rw [TrimHigh.before_split]
  refine GateMirror.ready_append _ _ s ((bit_sound _ _ _ _ eq needed).2.1) ?_
  have sep := List.nodup_append'.mp (StairLoan.nodup_of_mask _ (readyRegisterMask j))
  exact TruncatedAdjust.adjustG_ready (ys20 j) (carries20 j) (e0P20 (start20 j) + 3) 1601
    sep.2.1 (fun _ hy hc => List.disjoint_left.mp sep.2.2 hy hc) _
    (fun q hq => (sameRegister j s q (List.mem_append_right _ hq)).trans (h.clean q hq))

attribute [local irreducible] run in
theorem reducedBeforePair (j : Fin 10) (s : State) (z : SkywalkNat.State) (g sg : Bool)
    (barrelInput : State) (h : Inputs20 j s z g sg)
    (room : selected (start20 j) = true →
      Shadow.high (sbP20 (start20 j)) 20 z + 1 < 2^(wpP20 (start20 j)-1))
    (stockForward : ∀ m, run (GateMirror.forward (beforeRow20 (start20 j))) m s = barrelInput)
    (stockPhase : barrelInput.phase = s.phase) :
    (∀ m, run (GateMirror.forward (beforeWideTrim (start20 j))) m s = barrelInput) ∧
    (∀ n, run (inverse (beforeWideTrim (start20 j))) n barrelInput = s) := by
  have physical : Proper (beforeRow20 (start20 j)) := (leave20Red_ok j).1
  have quiet (m : List Bool) : (run (GateMirror.forward (beforeRow20 (start20 j))) m s).phase = s.phase :=
    (congrArg State.phase (stockForward m)).trans stockPhase
  have valid : DeadJoin.RawValid s (beforeRow20 (start20 j)) :=
    ⟨physical, all_prepared _ _ physical quiet, reducedReady j s z g sg h⟩
  obtain ⟨same, back⟩ := before_pair j s valid
    (fun chosen => widePremises j s z g sg h (room chosen))
  have fwd (m : List Bool) := (same m).trans (stockForward m)
  refine ⟨fwd, fun n => ?_⟩
  rw [← fwd []]
  exact back [] n

end TrimAdmission

section LeaveRed20Proofs

open TrimHigh TrimAdmission

open CRTBarrel.LeaveSplice CRTBarrel.FlagCut CRTBarrel.FlagCut4 CRTBarrel.FlagCut5 CRTBarrel.FlagCut6

private def suffix21_20 (s h : Nat) : List Gate := ((fix0P20 s h).drop 65).take 23
private def lastTwo20 (h : Nat) : List Gate := [.cx (h + 1584) (h + 806), .cx (h + 1584) (h + 807)]

private def scanPort20 (s h : Nat) : Wire → Wire
  | 0 => s + 35
  | 1 => s + h + 56
  | 2 => h + 806
  | _ => h + 1584

private theorem fix0P20_scanSplit (s h : Nat) :
    fix0P20 s h = firstRows20 s h ++ (cell21_20 s h ++ (suffix21_20 s h ++ lastTwo20 h)) := rfl

private theorem scanPort20_inj : ∀ (j : Fin 10) (a b : Fin 4),
    scanPort20 (start20 j) (sbP20 (start20 j)) a.val = scanPort20 (start20 j) (sbP20 (start20 j)) b.val → a = b := by
  decide +kernel

private theorem red20_targets_before : ∀ j : Fin 10,
    let s := start20 j; let h := sbP20 s
    (suffix21_20 s h).all (fun g => decide (GateMirror.target g ≠ h + 806 ∧ GateMirror.target g ≠ h + 1584)) = true ∧
    (cell21_20 s h).all (fun g => decide (GateMirror.target g ≠ h + 1584)) = true ∧
    ((fix0P20 s h).drop 67).all (fun g => decide (GateMirror.target g ≠ s + h + 57)) = true ∧
    (entryLeave20 s).all (fun g => decide (GateMirror.target g ≠ h + 1582 ∧ GateMirror.target g ≠ h + 1583)) = true ∧
    (entryLeave20 s ++ leaveFix3_20 h ++ leaveFix4_20 s ++ leaveFix5Pre20 s).all
      (fun g => decide (GateMirror.target g ≠ e0P20 s + 6)) = true := by
  decide +kernel

private theorem red20_targets_after : ∀ j : Fin 10,
    let s := start20 j; let h := sbP20 s
    (leaveFix1_20 s ++ fix2P20 s h ++ leaveFix3_20 h ++ leaveFix4_20 s ++ leaveFix5Move20 s ++ tailD0_20 s).all
      (fun g => decide (GateMirror.target g ≠ a0P20 s - 1 + 21)) = true ∧
    ([Gate.cx (h + 1582) 1560, Gate.cx 1559 1560] ++ leaveFix4_20 s ++ leaveFix5Move20 s ++
      tailD0_20 s ++ pairGM false 1624 (a0P20 s - 1 + 21) (bankW20 s 21) ++ tailD1_20 s).all
      (fun g => decide (GateMirror.target g ≠ 1559 ∧ GateMirror.target g ≠ e0P20 s + 4)) = true ∧
    ((storeHead20 s).drop 1).all (fun g => decide (GateMirror.target g ≠ 1558)) = true := by
  decide +kernel

private theorem lastTwo20_zero (h : Nat) (t : State)
    (clean : (run (GateMirror.forward (lastTwo20 h)) [] t).basis (h + 806) = false) :
    t.basis (h + 806) = t.basis (h + 1584) := by
  simp [lastTwo20, GateMirror.forward, front, run, writeBit] at clean
  cases hb : t.basis (h + 806) <;> cases hn : t.basis (h + 1584) <;> simp_all

private theorem adjust20_targets (j : Fin 10) :
    ∀ g ∈ leaveAdjust20 (start20 j),
      GateMirror.target g ≠ a0P20 (start20 j) - 1 + 21 ∧
      GateMirror.target g ≠ 1559 ∧
      GateMirror.target g ≠ e0P20 (start20 j) + 4 := by
  have hg := geom20_facts j
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  have hbank : ∀ y ∈ (List.range (wpP20 (start20 j))).map (bankW20 (start20 j)),
      True ∧ (y ≠ a0P20 (start20 j) - 1 + 21 ∧ y ≠ 1559 ∧ y ≠ e0P20 (start20 j) + 4) := by
    intro y hy; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy; rw [List.mem_range] at hi
    refine ⟨trivial, ?_⟩
    rcases bank20_cases j (i := i) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
      (rw [eb]; refine ⟨by unfold Wire at *; omega, by unfold Wire at *; omega, by unfold Wire at *; omega⟩)
  have hpool : ∀ c ∈ (List.range (wpP20 (start20 j) - 1)).map (poolW20 (start20 j)),
      True ∧ (c ≠ a0P20 (start20 j) - 1 + 21 ∧ c ≠ 1559 ∧ c ≠ e0P20 (start20 j) + 4) := by
    intro c hc; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hi
    refine ⟨trivial, ?_⟩
    rcases pool20_cases j i with ⟨_, ep⟩ | ⟨_, ep⟩ <;>
      (rw [ep]; refine ⟨by unfold Wire at *; omega, by unfold Wire at *; omega, by unfold Wire at *; omega⟩)
  have h : AllAT (fun _ => True)
      (fun q => q ≠ a0P20 (start20 j) - 1 + 21 ∧ q ≠ 1559 ∧ q ≠ e0P20 (start20 j) + 4)
      (leaveAdjust20 (start20 j)) := by
    unfold leaveAdjust20 leaveAdjustCore20
    refine allAT_append (allAT_cons ⟨fun _ _ => trivial,
      ⟨by simp only [GateMirror.target, e0P20, a0P20, Wire]; omega,
       by simp only [GateMirror.target, e0P20, Wire]; omega,
       by simp only [GateMirror.target, e0P20, Wire]; omega⟩⟩ allAT_nil)
      (allAT_adjustG _ _ _ _ hbank hpool trivial trivial)
  intro g hg'; exact (h g hg').2

/-- Targets of the adjust segment avoid the leave scratch `1044..1600` and `e0P20+7`. -/
theorem adjust20_safe (j : Fin 10) :
    ∀ g ∈ leaveAdjust20 (start20 j),
      GateMirror.target g ≤ 1043 ∨ (1601 ≤ GateMirror.target g ∧ GateMirror.target g ≠ e0P20 (start20 j) + 7) := by
  have hg := geom20_facts j
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  have hbank : ∀ y ∈ (List.range (wpP20 (start20 j))).map (bankW20 (start20 j)),
      True ∧ (y ≤ 1043 ∨ (1601 ≤ y ∧ y ≠ e0P20 (start20 j) + 7)) := by
    intro y hy; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy; rw [List.mem_range] at hi
    refine ⟨trivial, ?_⟩
    rcases bank20_cases j (i := i) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
      (rw [eb]; unfold Wire at *; omega)
  have hpool : ∀ c ∈ (List.range (wpP20 (start20 j) - 1)).map (poolW20 (start20 j)),
      True ∧ (c ≤ 1043 ∨ (1601 ≤ c ∧ c ≠ e0P20 (start20 j) + 7)) := by
    intro c hc; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hi
    refine ⟨trivial, ?_⟩
    rcases pool20_cases j i with ⟨_, ep⟩ | ⟨_, ep⟩ <;>
      (rw [ep]; unfold Wire at *; omega)
  have h : AllAT (fun _ => True)
      (fun q => q ≤ 1043 ∨ (1601 ≤ q ∧ q ≠ e0P20 (start20 j) + 7))
      (leaveAdjust20 (start20 j)) := by
    unfold leaveAdjust20 leaveAdjustCore20
    refine allAT_append (allAT_cons ⟨fun _ _ => trivial,
      by simp only [GateMirror.target, e0P20, Wire]; omega⟩ allAT_nil)
      (allAT_adjustG _ _ _ _ hbank hpool trivial trivial)
  intro g hg'; exact (h g hg').2

private theorem barrel20_away (j : Fin 10) (q : Wire)
    (hq : q = a0P20 (start20 j) - 1 + 21 ∨ q = 1559 ∨ q = e0P20 (start20 j) + 4) :
    q ∉ wires (barrel20 (start20 j) false) := by
  have hg := geom20_facts j
  have ha0 : a0P20 (start20 j) = start20 j + sbP20 (start20 j) + 37 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  intro hm
  rcases barrel20_wires j false q hm with ⟨i, hi, e⟩ | ⟨r, hr, e⟩ | ht
  · rcases bank20_cases j (i := i) (by omega) with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
      (rw [eb] at e; rcases hq with rfl | rfl | rfl <;> (unfold Wire at *; omega))
  · have hp : poolW20 (start20 j) (22 + r) = 1625 + r := by unfold poolW20; rw [if_pos (by omega)]; unfold Wire; omega
    rw [hp] at e; rcases hq with rfl | rfl | rfl <;> (unfold Wire at *; omega)
  · have tr := tagsP20_range q ht
    rcases hq with rfl | rfl | rfl <;> (unfold Wire at *; omega)

private theorem lowRest20_1558 (s : Nat) (t : State) :
    (run (GateMirror.forward (lowRest20_pub s)) [] t).basis 1558 = false := by
  obtain ⟨X, hX⟩ : ∃ X, lowRest20_pub s =
      X ++ [.pop (b0P20 s - 1) 1557 1558, .cx (a0P20 s - 1) 1557, .x 1557] := ⟨_, rfl⟩
  rw [hX, run_nil_append]
  generalize run (GateMirror.forward X) [] t = u
  obtain ⟨ph, f⟩ := u
  simp [GateMirror.forward, front, GateMirror.erase, run, measureAndCorrect, ECDSAAdd.correct, writeBit, Function.update_apply]

private theorem chainMid20_targets (s : Nat) : ∀ g ∈ chainMid20 s, GateMirror.target g ≠ 1558 := by
  have hb : AllAT (fun _ => True) (fun q => q ≠ 1558)
      [GateMirror.Gate.cx (storeWire20 s (liveW20 s - lowsP20 s + 1)) 1557, GateMirror.Gate.x 1557] :=
    allAT_cons (ok_cx (A := fun _ => True) (T := fun q => q ≠ 1558) trivial (by decide))
      (allAT_cons (ok_x (A := fun _ => True) (T := fun q => q ≠ 1558) (by decide)) allAT_nil)
  have h := allAT_chainG (A := fun _ => True) (T := fun q => q ≠ 1558) (storeWire20 s)
    (fun i => if i = 0 then a0P20 s + lowsP20 s - 2 else bankW20 s (lowsP20 s + i - 1)) _ hb
    1 (liveW20 s - lowsP20 s)
    (fun k h1 _ => ⟨trivial, fun hgt hk => by
      unfold storeWire20 at hk; dsimp only at hk; split_ifs at hk <;> (unfold Wire at *; omega)⟩)
    (fun _ _ _ => trivial)
  intro g hg; exact (h g hg).2

private theorem red20_preFlag_eq (sc : Nat) :
    let b := sbP20 sc
    firstRows20 sc b ++ (cell21_20 sc b ++ (headEnd20 sc b ++
      ([.ccx (sc + 35) (b + 807) (sc + b + 57)] ++ headA1_20 sc))) = entryLeave20 sc := by
  unfold entryLeave20 headA1_20; dsimp only; conv_rhs => rw [fix0P20_split5 sc (sbP20 sc)]
  simp only [List.append_assoc]

private theorem red20_preRow0_eq (sc : Nat) :
    let b := sbP20 sc
    firstRows20 sc b ++ (cell21_20 sc b ++ (headEnd20 sc b ++
      ([.ccx (sc + 35) (b + 807) (sc + b + 57)] ++ (headA1_20 sc ++
        ([.make (b + 1582) (b + 1583) 1559] ++ headC0_20 sc))))) =
      entryLeave20 sc ++ leaveFix3_20 b ++ leaveFix4_20 sc ++ leaveFix5Pre20 sc := by
  dsimp only
  rw [show firstRows20 sc (sbP20 sc) ++ (cell21_20 sc (sbP20 sc) ++ (headEnd20 sc (sbP20 sc) ++
      ([.ccx (sc + 35) (sbP20 sc + 807) (sc + sbP20 sc + 57)] ++ (headA1_20 sc ++
        ([.make (sbP20 sc + 1582) (sbP20 sc + 1583) 1559] ++ headC0_20 sc))))) =
      (firstRows20 sc (sbP20 sc) ++ (cell21_20 sc (sbP20 sc) ++ (headEnd20 sc (sbP20 sc) ++
        ([.ccx (sc + 35) (sbP20 sc + 807) (sc + sbP20 sc + 57)] ++ headA1_20 sc)))) ++
      ([.make (sbP20 sc + 1582) (sbP20 sc + 1583) 1559] ++ headC0_20 sc) by simp [List.append_assoc],
    red20_preFlag_eq sc]
  unfold leaveFix3_20 headC0_20; simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem red20_bef_split_fix0 (sc : Nat) :
    let b := sbP20 sc
    leaveBefore20 sc = fix0P20 sc b ++
      ((leaveFix1_20 sc ++ fix2P20 sc b ++ leaveFix3_20 b ++ leaveFix4_20 sc ++ leaveFix5Move20 sc) ++ leaveAdjust20 sc) := by
  unfold leaveBefore20; dsimp only; simp only [List.append_assoc]

private theorem red20_bef_split_flag (sc : Nat) :
    let b := sbP20 sc
    leaveBefore20 sc = entryLeave20 sc ++ ([.make (b + 1582) (b + 1583) 1559] ++
      (([.cx (b + 1582) 1560, .cx 1559 1560] ++ leaveFix4_20 sc ++ leaveFix5Move20 sc) ++ leaveAdjust20 sc)) := by
  unfold leaveBefore20 entryLeave20 leaveFix3_20; dsimp only; simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem red20_1558_make (j : Fin 10) (t : State) :
    (run (GateMirror.forward (tailE0_20 (start20 j))) [] t).basis 1558 = true := by
  have hta := red20_targets_after j; dsimp only at hta
  have he : storeHead20 (start20 j) = [.x 1558] ++ (storeHead20 (start20 j)).drop 1 := rfl
  rw [tailE0_20, run_nil_append, he, run_nil_append,
      keeps_of_targets _ _ (fun g hg' => of_decide_eq_true (List.all_eq_true.mp hta.2.2 g hg'))]
  have hz := lowRest20_1558 (start20 j) t
  generalize run (GateMirror.forward (lowRest20_pub (start20 j))) [] t = w at hz ⊢
  obtain ⟨ph, f⟩ := w; simp only at hz
  simp [GateMirror.forward, front, run, writeBit, Function.update_apply, hz]

private theorem ccx_basis_false (a b c : Wire) (u : State)
    (h : (run [.CCX a b c] [] u).basis c = false) :
    u.basis c = (u.basis a && u.basis b) := by
  obtain ⟨ph, f⟩ := u
  simp only [run, writeBit, Function.update_apply, if_pos rfl] at h; simp only
  revert h; cases f c <;> cases f a <;> cases f b <;> simp

private theorem run_nil_any (t : List Bool) (u : State) : run [] t u = u := rfl

private theorem red20_bef_fprog (sc : Nat) :
    let b := sbP20 sc
    GateMirror.forward (beforeRow20 sc) =
      GateMirror.forward (firstRows20 sc b) ++ GateMirror.forward (shortCell20 sc b) ++
      GateMirror.forward (headEnd20 sc b) ++ [GateMirror.erase (sc + 35) (b + 807) (sc + b + 57)] ++
      GateMirror.forward (headA1_20 sc) ++ [.CX (b + 1583) 1559] ++
      GateMirror.forward (headC0_20 sc) ++
      [.CCX (tagsP20.getD 0 0) (a0P20 sc - 1) (e0P20 sc + 6), .CX (e0P20 sc + 6) (a0P20 sc - 1)] ++
      GateMirror.forward (headC1_20 sc) := by
  simp only [beforeRow20, forward_app, fwd_cons, front, List.append_assoc, List.cons_append, List.nil_append]

private theorem red20_aft_fprog (sc : Nat) :
    let top := a0P20 sc + lowsP20 sc - 2
    GateMirror.forward (afterRow20 sc) =
      GateMirror.forward (tailD0_20 sc) ++ [] ++ GateMirror.forward (tailD1_20 sc) ++
      [.CX (e0P20 sc + 4) 1559] ++ GateMirror.forward (tailE0_20 sc) ++ [.CX top 1559] ++
      GateMirror.forward (chainMid20 sc) ++ [.CX top 1559] ++ GateMirror.forward (tailE1_20 sc) := by
  simp only [afterRow20, forward_app, fwd_cons, front, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]

private theorem red20_aft_rprog (sc : Nat) :
    let top := a0P20 sc + lowsP20 sc - 2
    inverse (afterRow20 sc) =
      inverse (tailE1_20 sc) ++ [.CX top 1559] ++ inverse (chainMid20 sc) ++ [.CX top 1559] ++
      inverse (tailE0_20 sc) ++ [.CX (e0P20 sc + 4) 1559] ++ inverse (tailD1_20 sc) ++ [] ++
      inverse (tailD0_20 sc) := by
  simp only [afterRow20, inv_app, inv_cons, GateMirror.back, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]



attribute [local irreducible] run barrel20 GateMirror.forward leaveBefore20 leaveAfter20 beforeRow20 afterRow20 in
theorem leaveP20Red_keeps (j : Fin 10) (q : Wire) (hq : ¬ leaveBox20 (start20 j) q) (m : List Bool) (s : State) :
    (run (leaveP20Red j) m s).basis q = s.basis q := by
  have h1 := WideSelectorNormalized.allWNormalizedBefore _ (TrimHigh.before_allW j (beforeRow20_allW j (leaveBefore20_inBox j)))
  have h2 := WideSelectorNormalized.allWNormalizedAfter j (afterRow20_allW j (leaveAfter20_inBox j))
  refine run_preserves_outside (leaveP20Red j) m s q (fun hm => hq ?_)
  unfold leaveP20Red at hm; simp only [wires_append, Finset.mem_union] at hm
  rcases hm with (h | h) | h
  · exact (allW_programs h1).1 q h
  · exact leave20_wires_box j q (by unfold leaveP20; simp only [wires_append, Finset.mem_union]; exact Or.inl (Or.inr h))
  · exact (allW_programs h2).1 q h

attribute [local irreducible] run barrel20 GateMirror.forward leaveBefore20 leaveAfter20 beforeRow20 afterRow20 in
theorem leaveP20Red_keeps_mirror (j : Fin 10) (q : Wire) (lo : 2070 ≤ (q : Nat) + start20 j) (m : List Bool) (s : State) :
    (run (leaveP20Red j) m s).basis q = s.basis q := by
  have hg := geom20_facts j; dsimp only at hg
  have he0 := leaveBound20_e0 j
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  have hbk (i : Nat) (hi : i < wpP20 (start20 j) + 20) : leaveBound20 (start20 j) (bankW20 (start20 j) i) := by
    rcases bank20_cases j hi with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
      (unfold leaveBound20; try rw [eb]; unfold Wire at *; omega)
  have h1 := WideSelectorNormalized.allWNormalizedBefore _ (TrimHigh.before_allW j (beforeRow20_allW j (leaveBefore20_bound j)))
  have h2 := WideSelectorNormalized.allWNormalizedAfter j (afterRow20_allW j (leaveAfter20_bound j))
  refine run_preserves_outside (leaveP20Red j) m s q (fun hm => ?_)
  have hle : leaveBound20 (start20 j) q := by
    unfold leaveP20Red at hm; simp only [wires_append, Finset.mem_union] at hm
    rcases hm with (h | h) | h
    · exact (allW_programs h1).1 q h
    · rcases barrel20_wires j false q h with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩ | ht
      · exact hbk i (by omega)
      · have hp : poolW20 (start20 j) (22 + k) = 1625 + k := by unfold poolW20; rw [if_pos (by omega)]; unfold Wire; omega
        unfold leaveBound20; rw [hp]; unfold Wire; omega
      · have tr := tagsP20_range q ht; unfold leaveBound20 Wire at *; omega
    · exact (allW_programs h2).1 q h
  unfold leaveBound20 at hle; unfold Wire at hle lo; omega

end LeaveRed20Proofs

end ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
end
-- ==== end Shadow7Wide20Roundtrip ====

-- ==== begin TickCut20b (Leaf20 + Reentry20) ====
section
namespace ECDSAAdd.Entrant.StairPacket.TickCut.Leaf20
open ECDSAAdd Arithmetic MappedCompressed IntegerPacket ArchivePortAction
open Partial WideReference
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow20.WideReference20
open ECDSAAdd.Entrant.StairPacket.Shadow20.NativeJ20
open ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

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
    (∀ t, run (TickCut.Wide.nextUnwind20 j d) t out = s) := by
  have old := Shadow20.LeaveCut20.admitted20 j d x p good raw s m domain G S cut input scratch past pg ps cross po pm prior
  have numbers := actualNumbers20 j x p good
  have hist := WideReference20.pulled_history20 j domain
  have win := TickCut.Wide.next_window20 j d raw s m (unsigned (start20 j) x p) G S
    numbers.odd numbers.small.1 cut input hist scratch past pg ps cross po pm prior
  exact ⟨old.1, old.2.1, old.2.2.1, old.2.2.2.1, win.2.2.2⟩

end ECDSAAdd.Entrant.StairPacket.TickCut.Leaf20
end

-- ==== end TickCut20b ====
-- ==== end Mixed20D content ====


namespace ECDSAAdd.Entrant.StairPacket.Shadow20.WideSelectorG2
open GateMirror
set_option maxHeartbeats 2500000

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.WideSelectorG2.old
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.WideSelectorG2.replacement
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.WideSelectorG2.oldForward
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.WideSelectorG2.oldInverse
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.WideSelectorG2.newPrefix
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.WideSelectorG2.prefix_eq
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.WideSelectorG2.forward_eq
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.WideSelectorG2.swapMeasure
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.WideSelectorG2.inverse_eq
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.WideSelectorG2.placed_eq
section Clean1556
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
/-! Clean1556-Wide: the selector bit `2` (wire 1556) enters the glue clean, so its
middle Toffoli is a `make` whose reverse is a measured erasure. -/

def old6 : List Gate :=
  [.cx 1 2, .x 2, .ccx 0 1 2, .make 3 4 5, .ccx 5 1 2, .pop 3 4 5]

def new6 : List Gate :=
  [.make 3 4 5, .cx 0 5, .make 5 1 2, .cx 0 5, .pop 3 4 5, .cx 1 2, .x 2]

set_option linter.unusedSimpArgs false in
theorem forward6_eq (s : State) (m : List Bool) :
    run (GateMirror.forward old6) m s = run (GateMirror.forward new6) m s := by
  obtain ⟨ph, f⟩ := s
  apply State.extensionality
  · cases m with
    | nil => simp [GateMirror.forward, old6, new6, front, erase, run, measureAndCorrect, ECDSAAdd.correct,
        writeBit, Function.update_apply]
    | cons b tail =>
      cases b <;> simp [GateMirror.forward, old6, new6, front, erase, run, measureAndCorrect, ECDSAAdd.correct,
        writeBit, Function.update_apply]
  · funext q
    cases m with
    | nil =>
      simp only [GateMirror.forward, old6, new6, List.map, front, erase, run, measureAndCorrect,
        ECDSAAdd.correct, writeBit, Function.update_apply]
      by_cases h2 : q = 2 <;> by_cases h5 : q = 5 <;> simp [h2, h5] <;> subst_vars <;>
        cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> cases f 5 <;> simp
    | cons b tail =>
      simp only [GateMirror.forward, old6, new6, List.map, front, erase, run, measureAndCorrect,
        ECDSAAdd.correct, writeBit, Function.update_apply, List.headD, List.tail]
      by_cases h2 : q = 2 <;> by_cases h5 : q = 5 <;> simp [h2, h5] <;> subst_vars <;>
        cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> cases f 5 <;> simp

set_option linter.unusedSimpArgs false in
theorem roundtrip6 (s : State) (h2 : s.basis 2 = false) (h5 : s.basis 5 = false) (m n : List Bool) :
    run (inverse new6) n (run (GateMirror.forward old6) m s) = s := by
  obtain ⟨ph, f⟩ := s
  simp only at h2 h5
  apply State.extensionality
  · rcases m with _ | ⟨_ | _, m⟩ <;> rcases n with _ | ⟨_ | _, _ | ⟨_ | _, n⟩⟩ <;>
      simp [GateMirror.forward, inverse, old6, new6, front, back, erase, run, measureAndCorrect,
        ECDSAAdd.correct, writeBit, Function.update_apply, h2, h5] <;>
      cases f 0 <;> cases f 1 <;> cases f 3 <;> cases f 4 <;> simp_all
  · funext q
    rcases m with _ | ⟨_ | _, m⟩ <;> rcases n with _ | ⟨_ | _, _ | ⟨_ | _, n⟩⟩ <;>
      simp only [GateMirror.forward, inverse, old6, new6, List.map, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, front, back, erase, run, measureAndCorrect, ECDSAAdd.correct,
        writeBit, Function.update_apply, List.headD, List.tail] <;>
      by_cases q2 : q = 2 <;> by_cases q5 : q = 5 <;> simp [q2, q5] <;> subst_vars <;>
        simp [h2, h5] <;> cases f 0 <;> cases f 1 <;> cases f 3 <;> cases f 4 <;> simp

set_option linter.unusedSimpArgs false in
theorem forward6_default (s : State) (h5 : s.basis 5 = false) (m n : List Bool) :
    run (GateMirror.forward old6) m s = run (GateMirror.forward old6) n s := by
  obtain ⟨ph, f⟩ := s
  simp only at h5
  apply State.extensionality
  · rcases m with _ | ⟨_ | _, m⟩ <;> rcases n with _ | ⟨_ | _, n⟩ <;>
      simp [GateMirror.forward, old6, front, erase, run, measureAndCorrect, ECDSAAdd.correct,
        writeBit, Function.update_apply, h5] <;>
      cases f 0 <;> cases f 1 <;> cases f 3 <;> cases f 4 <;> simp_all
  · funext q
    rcases m with _ | ⟨_ | _, m⟩ <;> rcases n with _ | ⟨_ | _, n⟩ <;>
      simp [GateMirror.forward, old6, List.map, front, erase, run, measureAndCorrect,
        ECDSAAdd.correct, writeBit, Function.update_apply, List.headD, List.tail]

theorem placed6_forward (wire : Wire → Wire)
    (unique : ∀ a ∈ Finset.range 6, ∀ b ∈ Finset.range 6, wire a = wire b → a = b)
    (s : State) (m n : List Bool) (h5 : s.basis (wire 5) = false) :
    run (renameProgram wire (GateMirror.forward new6)) m s =
      run (renameProgram wire (GateMirror.forward old6)) n s := by
  let t : State := ⟨s.phase, fun q => s.basis (wire q)⟩
  have same : run (GateMirror.forward new6) m t = run (GateMirror.forward old6) n t := by
    rw [← forward6_eq t m]
    exact forward6_default t h5 m n
  exact run_rename_eq_of_eq wire (Finset.range 6) unique _ _ (by decide) (by decide)
    m n t s rfl (fun _ _ => rfl) same

theorem placed6_roundtrip (wire : Wire → Wire)
    (unique : ∀ a ∈ Finset.range 6, ∀ b ∈ Finset.range 6, wire a = wire b → a = b)
    (s : State) (h2 : s.basis (wire 2) = false) (h5 : s.basis (wire 5) = false) (n : List Bool) :
    run (renameProgram wire (inverse new6)) n (run (renameProgram wire (GateMirror.forward old6)) [] s) = s := by
  let t : State := ⟨s.phase, fun q => s.basis (wire q)⟩
  have same : run (GateMirror.forward old6 ++ inverse new6) (false :: n) t = run [] [] t := by
    rw [run_append, show measurementCount (GateMirror.forward old6) = 1 from rfl]
    exact roundtrip6 t h2 h5 _ _
  have comp := run_rename_eq_of_eq wire (Finset.range 6) unique _ _ (by decide) (by decide)
    (false :: n) [] t s rfl (fun _ _ => rfl) same
  have split : renameProgram wire (GateMirror.forward old6 ++ inverse new6) =
      renameProgram wire (GateMirror.forward old6) ++ renameProgram wire (inverse new6) :=
    List.map_append
  rw [split, run_append, show measurementCount (renameProgram wire (GateMirror.forward old6)) = 1 from rfl] at comp
  have dflt : run (renameProgram wire (GateMirror.forward old6)) (List.take 1 (false :: n)) s =
      run (renameProgram wire (GateMirror.forward old6)) [] s := rfl
  rw [dflt] at comp
  exact comp

end Clean1556

end ECDSAAdd.Entrant.StairPacket.Shadow20.WideSelectorG2


namespace ECDSAAdd.Entrant.StairPacket.Shadow20.WideSelectorTransport

def xorBit (target : Wire) (value : Bool) (s : State) : State :=
  ⟨s.phase, writeBit s.basis target (s.basis target ^^ value)⟩

theorem xorBit_other (s : State) (value : Bool) {target q : Wire} (outside : q ≠ target) :
    (xorBit target value s).basis q = s.basis q := by
  simp [xorBit, writeBit, Function.update_of_ne outside]

theorem xorBit_twice (s : State) (target : Wire) (a b : Bool) :
    xorBit target b (xorBit target a s) = xorBit target (a ^^ b) s := by
  apply State.extensionality
  · rfl
  · funext q
    by_cases same : q = target
    · subst q
      simp [xorBit, writeBit]
    · simp [xorBit, writeBit, Function.update_of_ne same]

theorem xorBit_false (s : State) (target : Wire) : xorBit target false s = s := by
  apply State.extensionality
  · rfl
  · funext q
    by_cases same : q = target
    · subst q; simp [xorBit, writeBit]
    · exact xorBit_other s false same

theorem xorBit_run (p : Program) (m : List Bool) (s : State) (value : Bool) {target : Wire}
    (outside : target ∉ wires p) :
    run p m (xorBit target value s) = xorBit target value (run p m s) := by
  have agree : ∀ q ∈ wires p, (xorBit target value s).basis q = s.basis q := by
    intro q hq
    exact xorBit_other s value (fun e => outside (e ▸ hq))
  obtain ⟨phaseEq, basisEq⟩ := ECDSAAdd.Arithmetic.run_local_increment p (xorBit target value s) s m agree
  have phase : (run p m (xorBit target value s)).phase = (run p m s).phase := by
    have cancel (left right flip : Bool) : ((left ^^ flip) = (right ^^ flip)) → left = right := by
      cases left <;> cases right <;> cases flip <;> decide
    exact cancel _ _ s.phase phaseEq
  apply State.extensionality
  · exact phase
  · funext q
    by_cases same : q = target
    · subst q
      rw [run_preserves_outside p m (xorBit target value s) target outside]
      have keep := run_preserves_outside p m s target outside
      simp only [xorBit, writeBit, Function.update_self, keep]
    · rw [xorBit_other _ _ same]
      by_cases used : q ∈ wires p
      · exact basisEq q used
      · exact (run_preserves_outside p m (xorBit target value s) q used).trans
          ((xorBit_other s value same).trans (run_preserves_outside p m s q used).symm)

theorem undoIndependentOfBit (p inverse : Program) (m n : List Bool) (s : State)
    (value : Bool) (target : Wire)
    (offP : target ∉ wires p) (offInverse : target ∉ wires inverse)
    (undo : run inverse n (run p m (xorBit target value s)) = xorBit target value s) :
    run inverse n (run p m s) = s := by
  rw [xorBit_run p m _ _ offP, xorBit_run inverse n _ _ offInverse] at undo
  have cancel := congrArg (xorBit target value) undo
  simpa only [xorBit_twice, Bool.xor_self, xorBit_false] using cancel

theorem moveXor (p q : Program) (pm qm : List Bool) (s : State) (value : Bool) (a b : Wire)
    (different : a ≠ b) (offP : b ∉ wires p) (offQ : b ∉ wires q)
    (delta : (s.basis a ^^ (run q qm (run p pm s)).basis a) = value) :
    let result := run q qm (run p pm (xorBit b (s.basis a) s))
    xorBit b (result.basis a) result = run q qm (xorBit b value (run p pm s)) := by
  dsimp only
  rw [xorBit_run p pm _ _ offP, xorBit_run q qm _ _ offQ,
    xorBit_other _ _ different, xorBit_twice, delta, xorBit_run q qm _ _ offQ]

theorem undoMovedXor
    (p q pInv qInv : Program) (pm qm pIm qIm : List Bool) (s : State) (value : Bool) (a b : Wire)
    (different : a ≠ b) (offQ : b ∉ wires q) (offQInv : b ∉ wires qInv) (offPInv : b ∉ wires pInv)
    (undoP : run pInv pIm (run p pm s) = s)
    (undoQ : run qInv qIm (run q qm (run p pm s)) = run p pm s)
    (delta : (s.basis a ^^ (run q qm (run p pm s)).basis a) = value) :
    let oldResult := run q qm (xorBit b value (run p pm s))
    let restored := run pInv pIm (run qInv qIm (xorBit b (oldResult.basis a) oldResult))
    xorBit b (restored.basis a) restored = s := by
  dsimp only
  rw [xorBit_run q qm _ _ offQ, xorBit_other _ _ different, xorBit_twice,
    xorBit_run qInv qIm _ _ offQInv, undoQ, xorBit_run pInv pIm _ _ offPInv, undoP,
    xorBit_other _ _ different, xorBit_twice, ← delta]
  have clear (x y : Bool) : (((x ^^ y) ^^ y) ^^ x) = false := by
    cases x <;> cases y <;> rfl
  rw [clear, xorBit_false]

end ECDSAAdd.Entrant.StairPacket.Shadow20.WideSelectorTransport

-- Swap parity induction adapted from dadon, https://github.com/Layr-Labs/ecdsafail-lean/pull/862
-- Donor CRT20.lean at e5d3e24a266fd1dbf4a4e9a2334dd6ebb4518e82, blob aed1ecf2ec9e9f92d587f857d97a52631a1488c6.
namespace ECDSAAdd.Entrant.StairPacket.Shadow20.WideSelector862
end ECDSAAdd.Entrant.StairPacket.Shadow20.WideSelector862
namespace ECDSAAdd.Entrant.StairPacket.Shadow20.WideLowBitJoin

open ECDSAAdd.Arithmetic
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
open ECDSAAdd.Entrant.StairPacket.LeaveReadoutFrame
open ECDSAAdd.Entrant.StairPacket.Shadow
open ECDSAAdd.Entrant.StairPacket.HighBankSum
open SkywalkNat IntegerHigh

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option autoImplicit false

private theorem noDestination (p : Program) (q : Wire)
    (h : p.all (fun i => decide (destination i ≠ q)) = true) :
    q ∉ p.map destination := by
  intro hq
  obtain ⟨i, hi, eq⟩ := List.mem_map.mp hq
  exact (of_decide_eq_true (List.all_eq_true.mp h i hi)) eq

private def tail (sc : Nat) : Program :=
  GateMirror.forward (fix10P20 sc ++ leaveFix11_20 sc ++ leaveFix12_20 sc ++ lowSign20 sc)

private def hasTargets (j : Fin 10) : Prop :=
  let sc := start20 j
  let A := a0P20 sc - 1
  let B := b0P20 sc - 1
  (GateMirror.forward (selPrefix20 sc ++ leaveAdjust20 sc)).all
      (fun i => decide (destination i ≠ B)) = true ∧
  (GateMirror.forward (fix8P20 sc)).all (fun i => decide (destination i ≠ B)) = true ∧
  (tail sc).all (fun i => decide (destination i ≠ A)) = true ∧
  (tail sc).all (fun i => decide (destination i ≠ B)) = true

private theorem mainAddG_consNe (y : ECDSAAdd.Wire) (ys : List ECDSAAdd.Wire) (c : ECDSAAdd.Wire)
    (cs : List ECDSAAdd.Wire) (cin : ECDSAAdd.Wire) (h : ys ≠ []) :
    Partial.addG (y :: ys) (c :: cs) cin = .make y cin c :: (Partial.addG ys cs c ++ [.pop y cin c, .cx cin y]) := by
  cases ys with
  | nil => exact absurd rfl h
  | cons y' ys => rfl

/-- replay relief (helper-main): closed form of `Partial.addG` over `List.range` maps (no left-nested `++`). -/
private theorem mainAddG_rangeMap : ∀ (w k : Nat) (f g : Nat → ECDSAAdd.Wire) (cin : ECDSAAdd.Wire),
    Partial.addG ((List.range w).map f) ((List.range k).map g) cin =
      if w = 0 then [] else
      (List.range (min k (w - 1))).map
          (fun i => GateMirror.Gate.make (f i) (if i = 0 then cin else g (i - 1)) (g i)) ++
        ((if w - 1 ≤ k then [GateMirror.Gate.cx (if w - 1 = 0 then cin else g (w - 2)) (f (w - 1))] else []) ++
        (List.range (min k (w - 1))).reverse.flatMap (fun i =>
          [GateMirror.Gate.pop (f i) (if i = 0 then cin else g (i - 1)) (g i),
            GateMirror.Gate.cx (if i = 0 then cin else g (i - 1)) (f i)])) := by
  intro w
  induction w with
  | zero => intro k f g cin; simp [Partial.addG]
  | succ n ih =>
    intro k f g cin
    cases n with
    | zero => simp [Partial.addG]
    | succ n =>
      cases k with
      | zero => simp [List.range_succ_eq_map, Partial.addG]
      | succ k =>
        have hr : List.range (n + 1 + 1) = 0 :: (List.range (n + 1)).map Nat.succ := List.range_succ_eq_map
        have hk : List.range (k + 1) = 0 :: (List.range k).map Nat.succ := List.range_succ_eq_map
        have hc : ∀ i, (if i = 0 then g 0 else (g ∘ Nat.succ) (i - 1)) = g i := by
          intro i; cases i <;> simp
        rw [hr, hk, List.map_cons, List.map_cons, List.map_map, List.map_map,
          mainAddG_consNe _ _ _ _ _ (by simp), ih k (f ∘ Nat.succ) (g ∘ Nat.succ) (g 0)]
        simp only [hc]
        cases n with
        | zero => simp
        | succ n => simp [Nat.succ_min_succ, List.range_succ_eq_map, Function.comp_def, ← List.map_reverse,
            List.flatMap_map]

private theorem targets : ∀ j : Fin 10, hasTargets j := by
  unfold hasTargets
  simp only [leaveAdjust20, leaveAdjustCore20, Partial.adjustG, mainAddG_rangeMap]
  decide +kernel

private theorem joinOffB : ∀ j : Fin 10,
    (GateMirror.forward (leaveJoinMove20 (start20 j))).all
      (fun i => decide ((b0P20 (start20 j) - 1 : Wire) ∉ i.wires)) = true :=
  ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20.g3_off_join_all

private def barrelSites (sc : Nat) : List Wire :=
  ((List.range (liveW20 sc)).map (bankW20 sc) ++
    (List.range 10).map (fun k => poolW20 sc (22 + k))) ++ tagsP20

private theorem barrelOffB (j : Fin 10) :
    (b0P20 (start20 j) - 1 : Wire) ∉ wires (barrel20 (start20 j) false) := by
  have ports : ∀ k : Fin 10, (barrelSites (start20 k)).all
      (fun q => decide (q ≠ b0P20 (start20 k) - 1)) = true := by decide +kernel
  intro h
  have used : (b0P20 (start20 j) - 1 : Wire) ∈ barrelSites (start20 j) := by
    simp only [barrelSites, List.mem_append, List.mem_map, List.mem_range]
    rcases barrel20_wires j false _ h with ⟨i, hi, eq⟩ | ⟨k, hk, eq⟩ | ht
    · exact Or.inl (Or.inl ⟨i, hi, eq.symm⟩)
    · exact Or.inl (Or.inr ⟨k, hk, eq.symm⟩)
    · exact Or.inr ht
  exact (of_decide_eq_true (List.all_eq_true.mp (ports j) _ used)) rfl

private theorem glueGeometry : ∀ j : Fin 10,
    let sc := start20 j
    let A := a0P20 sc - 1
    let B := b0P20 sc - 1
    A ≠ B ∧ e0P20 sc + 6 ≠ bankW20 sc 0 ∧ tagsP20.getD 0 0 ≠ bankW20 sc 0 ∧
    B ≠ e0P20 sc + 6 ∧ B ≠ bankW20 sc 0 ∧ B ≠ tagsP20.getD 0 0 := by
  decide +kernel

attribute [local irreducible] run SkywalkNat.step barrel20

private theorem basisAfterOutsideWrite (p : Program) (s : State) (m : List Bool)
    (q w : Wire) (different : q ≠ w) (outside : w ∉ wires p) (bit : Bool) :
    (run p m ⟨s.phase, writeBit s.basis w bit⟩).basis q = (run p m s).basis q := by
  let t : State := ⟨s.phase, writeBit s.basis w bit⟩
  change (run p m t).basis q = _
  by_cases read : q ∈ wires p
  · refine (run_local_increment p t s m ?_).2 q read
    intro r hr
    have ne : r ≠ w := fun eq => outside (eq ▸ hr)
    simp only [t, writeBit, Function.update_of_ne ne]
  · rw [run_preserves_outside p m t q read, run_preserves_outside p m s q read]
    simp only [t, writeBit, Function.update_of_ne different]

private theorem digit (x b : Nat) : (x / 2 ^ b).testBit 0 = x.testBit b := by
  simp only [Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one]

private theorem xor_sync (r a f g d : Bool)
    (ht : (r ^^ d) = g) (hs : g = ((r ^^ a) ^^ f)) : (a ^^ f) = d := by
  cases r <;> cases a <;> cases f <;> cases g <;> cases d <;> simp_all

private theorem cancel_delta (b x y : Bool) (h : (b ^^ x) = (b ^^ y)) : x = y := by
  cases b <;> cases x <;> cases y <;> simp_all

private theorem arithmeticDelta (j : Fin 10) (z : SkywalkNat.State) (sg : Bool)
    (small : Small20 (sbP20 (start20 j)) z) :
    ((TrueMiddle20.X j z).testBit 0 ^^ (TrueMiddle20.F j z).testBit 0) =
      (decide (far (sbP20 (start20 j)) 20 z ∧ farKey20 (sbP20 (start20 j)) z = 0) &&
        ((HighBankAdjust.adjusted (high (sbP20 (start20 j)) 20 z) (wpP20 (start20 j))
          (cross17 (TrueMiddle20.d j z)) (TrueMiddle20.neg j z)).testBit 0 ^^ !cross17 (TrueMiddle20.d j z))) := by
  have geom := geom20_facts j
  dsimp only at geom
  have g3 := g3_math20 (sbP20 (start20 j)) (wpP20 (start20 j)) z sg small.1 (by omega)
    (cross17 (TrueMiddle20.d j z)) (TrueMiddle20.neg j z)
  simp only [digit] at g3
  apply xor_sync _ _ _ _ _ g3
  simpa only [TrueMiddle20.X, TrueMiddle20.F, HighBankSum.total, digit] using
    WideSelector862.lowBitSync (sbP20 (start20 j)) z small sg

theorem admittedLowJoin (j : Fin 10) (s : State) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : Inputs20 j s z g0 s0) (m : List Bool) :
    let sc := start20 j
    let en := run (GateMirror.forward (entryLeave20 sc)) m s
    let pre := GateMirror.forward (entryLeave20 sc ++ selPrefix20 sc ++ leaveAdjust20 sc) ++
      barrel20 sc false ++ GateMirror.forward (fix8P20 sc)
    let edge := run pre m s
    let joined := run (GateMirror.forward (leaveJoinMove20 sc)) (m.drop (measurementCount pre)) edge
    (en.basis (a0P20 sc - 1) ^^ joined.basis (a0P20 sc - 1)) =
      (edge.basis (tagsP20.getD 0 0) && (edge.basis (bankW20 sc 0) ^^ edge.basis (e0P20 sc + 6))) := by
  intro sc en pre edge joined
  let A : Wire := a0P20 sc - 1
  let B : Wire := b0P20 sc - 1
  let delta := edge.basis (tagsP20.getD 0 0) && (edge.basis (bankW20 sc 0) ^^ edge.basis (e0P20 sc + 6))
  change (en.basis A ^^ joined.basis A) = delta
  have geom := geom20_facts j
  dsimp only at geom
  let u := flags20 z g0 s0
  have flag := recordedFlag20 j s z g0 s0 h.small h.odd h.record h.far h.side
  have ent := entry20_core j s m z u.1 u.2 h.small h.ready h.fresh h.scratch h.temp
    _ (glueBound20 j z u.2 h.small) flag
  have enA : en.basis A = (TrueMiddle20.X j z).testBit 0 := by
    simpa only [en, A, sc, Nat.add_zero, TrueMiddle20.X, HighBankSum.total] using ent.2.2.2.2.2.1 0 (by decide)
  have crt : ∀ k < 10, s.basis (poolW20 sc (22 + k)) = false := fun k hk => by
    have hp : poolW20 sc (22 + k) = 1625 + k := by
      unfold poolW20
      rw [if_pos (show 1603 + (22 + k) < e0P20 sc by
        change 1603 + (22 + k) < e0P20 (start20 j)
        omega)]
      unfold Wire
      omega
    rw [hp]
    exact h.cPool _ (by omega) (by omega)
  have hc := core20_result j s m z u.1 u.2 h.small h.odd h.room h.toNumeric20.earlyRoom h.fit h.ready
    h.fresh h.scratch h.temp h.clean (h.cPool 1623 (by decide) (by omega))
    (h.cPool 1624 (by decide) (by omega)) crt h.padding h.bank h.zero
    (recordedParity20 j s z g0 s0 h.small h.odd h.record) h.far h.side
    (recordedEvents20 j s z g0 s0 h.small h.odd h.record).2 flag
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, finalA, finalB, _, _⟩ := hc
  have checks := targets j
  let F := GateMirror.forward (entryLeave20 sc)
  let P := GateMirror.forward (selPrefix20 sc ++ leaveAdjust20 sc)
  let E := GateMirror.forward (fix8P20 sc)
  have preSplit : pre = F ++ (P ++ (barrel20 sc false ++ E)) := by
    simp only [pre, F, P, E, GateMirror.forward, List.map_append, List.append_assoc]
  have edgeB : edge.basis B = en.basis B := by
    dsimp only [edge, en]
    rw [preSplit, run_append F, run_take, run_append P, run_take, run_append (barrel20 sc false), run_take]
    rw [preserved E _ _ B (noDestination E B checks.2.1),
      run_preserves_outside (barrel20 sc false) _ _ B (barrelOffB j),
      preserved P _ _ B (noDestination P B checks.1)]
  let G := GateMirror.forward (glueG3_20 sc)
  let J := GateMirror.forward (leaveJoinMove20 sc)
  let rest := m.drop (measurementCount pre)
  let afterG : State := ⟨edge.phase, writeBit edge.basis B (edge.basis B ^^ delta)⟩
  have gg := glueGeometry j
  have glueRun : run G rest edge = afterG := by
    change run [.CX (e0P20 sc + 6) (bankW20 sc 0), .CCX (tagsP20.getD 0 0) (bankW20 sc 0) B,
      .CX (e0P20 sc + 6) (bankW20 sc 0)] rest edge = _
    exact LeaveJ7.run_g3 _ _ _ _ gg.2.1 gg.2.2.1 gg.2.2.2.1 gg.2.2.2.2.1 gg.2.2.2.2.2 rest edge
  have hcSplit : core20Prog j = pre ++ (G ++ (J ++ tail sc)) := by
    simp only [core20Prog, work20Prog, pre, G, J, tail, sc, GateMirror.forward, List.map_append,
      List.append_assoc]
  have gmc : measurementCount G = 0 := rfl
  have execution : run (core20Prog j) m s =
      run (tail sc) (rest.drop (measurementCount J)) (run J rest afterG) := by
    rw [hcSplit, run_append pre, run_take, run_append G, run_take, gmc, List.drop_zero,
      run_append J, run_take, glueRun]
  have joinB : B ∉ wires J :=
    CompareDecoder.BoundaryLoan.not_mem_wires_of_all J B (joinOffB j)
  have endA : (run (core20Prog j) m s).basis A = joined.basis A := by
    rw [execution, preserved (tail sc) _ _ A (noDestination (tail sc) A checks.2.2.1)]
    exact basisAfterOutsideWrite J edge rest A B gg.1 joinB (edge.basis B ^^ delta)
  have endB : (run (core20Prog j) m s).basis B = (en.basis B ^^ delta) := by
    rw [execution, preserved (tail sc) _ _ B (noDestination (tail sc) B checks.2.2.2),
      run_preserves_outside J _ _ B joinB]
    simp only [afterG, writeBit, Function.update_self, edgeB]
  rw [enA, ← endA, finalA, arithmeticDelta j z u.2 h.small]
  exact (cancel_delta _ _ _ (endB.symm.trans finalB)).symm

end ECDSAAdd.Entrant.StairPacket.Shadow20.WideLowBitJoin

-- Normalized low companion bit from dadon, https://github.com/Layr-Labs/ecdsafail-lean/pull/862.
-- Donor CRT20.lean at e5d3e24a266fd1dbf4a4e9a2334dd6ebb4518e82, blob aed1ecf2ec9e9f92d587f857d97a52631a1488c6.
-- The two original latch controls use a single conjugated CCX.
namespace ECDSAAdd.Entrant.StairPacket.Shadow20.WideSelectorNormalized
open Arithmetic Partial GateMirror
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false


theorem barrelAvoidsCompanion (j : Fin 10) (mirror : Bool) :
    (b0P20 (start20 j) - 1 : Wire) ∉ wires (barrel20 (start20 j) mirror) := by
  intro used
  have geometry := geom20_facts j
  have companion : b0P20 (start20 j) - 1 = 786 + sbP20 (start20 j) := by
    unfold b0P20
    omega
  rcases barrel20_wires j mirror _ used with ⟨i, hi, eq⟩ | ⟨i, hi, eq⟩ | tag
  · rcases bank20_cases j (i := i) (by omega) with ⟨_, bank⟩ |
      ⟨_, _, bank, low, _⟩ | ⟨_, bank, low, _⟩ <;>
      (rw [companion, bank] at eq; unfold Wire at *; omega)
  · have pool := pool20_cases j (22 + i)
    rcases pool with ⟨_, atPool⟩ | ⟨_, atPool⟩ <;>
      (rw [companion, atPool] at eq; unfold Wire at *; omega)
  · have bounds := tagsP20_range _ tag
    rw [companion] at bounds
    unfold Wire at *
    omega



private def entryTail (s : Nat) (reduced : Bool) : List Gate :=
  let h := sbP20 s
  (if reduced then shortCell20 s h else cell21_20 s h) ++ headEnd20 s h ++
    [if reduced then .pop (s + 35) (h + 807) (s + h + 57)
      else .ccx (s + 35) (h + 807) (s + h + 57)] ++ headA1_20 s

private theorem entryTailKeepsA : ∀ (j : Fin 10) (reduced : Bool),
    let s := start20 j
    (entryTail s reduced).all (fun g => decide (GateMirror.target g ≠ a0P20 s - 1)) = true := by
  decide +kernel

attribute [local irreducible] run in
theorem reducedEntryA (j : Fin 10) (s : State) (reducedTape fullTape : List Bool) :
    let sc := start20 j
    let low := a0P20 sc - 1
    (run (GateMirror.forward (beforeEntry sc)) reducedTape s).basis low =
      (run (GateMirror.forward (LeaveCut20.entryLeave20 sc)) fullTape s).basis low := by
  let sc := start20 j
  let rows := firstRows20 sc (sbP20 sc)
  let low := a0P20 sc - 1
  have keep (reduced : Bool) : ∀ g ∈ entryTail sc reduced, GateMirror.target g ≠ low :=
    fun g hg => of_decide_eq_true (List.all_eq_true.mp (entryTailKeepsA j reduced) g hg)
  have full : LeaveCut20.entryLeave20 sc = rows ++ entryTail sc false := by
    unfold LeaveCut20.entryLeave20
    rw [fix0P20_split5]
    simp only [entryTail, headA1_20, rows, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
  have reduced : beforeEntry sc = rows ++ entryTail sc true := by
    simp only [beforeEntry, commonEntry, entryTail, rows, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
  have afterRows (mode : Bool) (tape : List Bool) :
      (run (GateMirror.forward (rows ++ entryTail sc mode)) tape s).basis low =
        (run (GateMirror.forward rows) tape s).basis low := by
    rw [forward_app, run_append, run_take]
    exact CRTBarrel.FlagCut.keeps_of_targets _ _ (keep mode) _ _
  change (run (GateMirror.forward (beforeEntry sc)) reducedTape s).basis low =
    (run (GateMirror.forward (LeaveCut20.entryLeave20 sc)) fullTape s).basis low
  rw [reduced, full]
  have sameBasis := congrFun (LeaveCut20.run_basis_any20 (GateMirror.forward rows) reducedTape fullTape s s rfl) low
  exact (afterRows true reducedTape).trans (sameBasis.trans (afterRows false fullTape).symm)



private def middleGates (s : Nat) : List Gate :=
  beforeRest s ++ fix8P20 s ++ joinCore s

/-- replay relief (helper-field): `Partial.addG` in accumulator form (its recursive call sits left of `++`, so
    the kernel peels one append per carry for every gate: quadratic in the register width). -/
private def fieldHM1_addAcc : List Wire → List Wire → Wire → List GateMirror.Gate → List GateMirror.Gate
  | y :: y' :: ys, c :: cs, cin, acc => .make y cin c :: fieldHM1_addAcc (y' :: ys) cs c (.pop y cin c :: .cx cin y :: acc)
  | [y], _, cin, acc => .cx cin y :: acc
  | _, _, _, acc => acc

private theorem fieldHM1_addAcc_eq : ∀ (ys cs : List Wire) (cin : Wire) (acc : List GateMirror.Gate),
    fieldHM1_addAcc ys cs cin acc = Partial.addG ys cs cin ++ acc
  | y :: y' :: ys, c :: cs, cin, acc => by
      rw [fieldHM1_addAcc, fieldHM1_addAcc_eq (y' :: ys) cs c, Partial.addG]
      simp only [List.cons_append, List.append_assoc, List.nil_append]
  | [y], cs, cin, acc => by cases cs <;> rfl
  | [], cs, cin, acc => by cases cs <;> rfl
  | _ :: _ :: _, [], cin, acc => rfl

private theorem fieldHM1_addG_eq (ys cs : List Wire) (cin : Wire) :
    Partial.addG ys cs cin = fieldHM1_addAcc ys cs cin [] := by
  rw [fieldHM1_addAcc_eq, List.append_nil]

private theorem noCompanion : ∀ j : Fin 10,
    let s := start20 j
    (middleGates s).all (fun g => !(g.wires.contains (b0P20 s - 1))) = true := by
  simp only [middleGates, beforeRest, restTrim, TrimHigh.core, TrimHigh.short, leaveAdjustCore20, adjustG, fieldHM1_addG_eq]
  decide +kernel

theorem middleGatesAvoidCompanion (j : Fin 10) :
    let s := start20 j
    AllW (fun q => q ≠ b0P20 s - 1) (beforeRest s) ∧
    AllW (fun q => q ≠ b0P20 s - 1) (fix8P20 s) ∧
    AllW (fun q => q ≠ b0P20 s - 1) (joinCore s) := by
  let s := start20 j
  have all : AllW (fun q => q ≠ b0P20 s - 1) (middleGates s) := by
    intro g hg q hq
    rintro rfl
    have absent := List.all_eq_true.mp (noCompanion j) g hg
    simp [List.contains_iff_mem] at absent
    exact absent (show b0P20 (start20 j) - 1 ∈ g.wires from hq)
  simpa only [s, middleGates, allW_append_iff, and_assoc] using all

private theorem glueDistinct : ∀ j : Fin 10,
    let s := start20 j
    e0P20 s + 6 ≠ bankW20 s 0 ∧ tagsP20.getD 0 0 ≠ bankW20 s 0 ∧
    b0P20 s - 1 ≠ e0P20 s + 6 ∧ b0P20 s - 1 ≠ bankW20 s 0 ∧
    b0P20 s - 1 ≠ tagsP20.getD 0 0 := by
  decide +kernel

theorem runOldGlue (j : Fin 10) (state : State) (tape : List Bool) :
    let s := start20 j
    let low := b0P20 s - 1
    run (GateMirror.forward (glueG3_20 s)) tape state =
      ⟨state.phase, writeBit state.basis low (state.basis low ^^
        (state.basis (tagsP20.getD 0 0) && (state.basis (bankW20 s 0) ^^ state.basis (e0P20 s + 6))))⟩ := by
  obtain ⟨cb, xb, tc, tb, tx⟩ := glueDistinct j
  exact LeaveJ7.run_g3 _ _ _ _ cb xb tc tb tx tape state

theorem replaceTwo (pre first mid second tail : List Gate)
    (firstF firstR secondF secondR : Program) (s : State)
    (valid : CRTBarrel.LeaveSplice.Valid s (pre ++ (first ++ (mid ++ (second ++ tail)))))
    (firstForward : ∀ t, run firstF t (run (GateMirror.forward pre) [] s) =
      run (GateMirror.forward first) [] (run (GateMirror.forward pre) [] s))
    (firstReverse : ∀ t, run firstR t
      (run (GateMirror.forward first) [] (run (GateMirror.forward pre) [] s)) =
        run (GateMirror.forward pre) [] s)
    (secondForward : ∀ t, run secondF t (run (GateMirror.forward (pre ++ (first ++ mid))) [] s) =
      run (GateMirror.forward second) [] (run (GateMirror.forward (pre ++ (first ++ mid))) [] s))
    (secondReverse : ∀ t, run secondR t
      (run (GateMirror.forward second) [] (run (GateMirror.forward (pre ++ (first ++ mid))) [] s)) =
        run (GateMirror.forward (pre ++ (first ++ mid))) [] s) :
    (∀ m, run (GateMirror.forward pre ++ firstF ++ GateMirror.forward mid ++ secondF ++
      GateMirror.forward tail) m s =
        run (GateMirror.forward (pre ++ (first ++ (mid ++ (second ++ tail))))) m s) ∧
    (∀ m n, run (inverse tail ++ secondR ++ inverse mid ++ firstR ++ inverse pre) n
      (run (GateMirror.forward pre ++ firstF ++ GateMirror.forward mid ++ secondF ++
        GateMirror.forward tail) m s) = s) := by
  have expanded :
      CRTBarrel.LeaveSplice.Valid s (pre ++ (first ++ (mid ++ (second ++ (tail ++ ([] ++ ([] ++ ([] ++ [])))))))) := by
    simpa only [List.nil_append, List.append_nil] using valid
  have replacement := CRTBarrel.FlagCut4.replace4 pre first mid second tail [] [] [] []
    firstF firstR secondF secondR [] [] [] [] s expanded
    firstForward firstReverse secondForward secondReverse
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  simpa only [GateMirror.forward, inverse, List.map_nil, List.reverse_nil, List.nil_append,
    List.append_nil] using replacement

end ECDSAAdd.Entrant.StairPacket.Shadow20.WideSelectorNormalized


namespace ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
open ECDSAAdd.Arithmetic
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.Shadow20
open CRTBarrel.LeaveSplice CRTBarrel.FlagCut

/-- Generic low-link splice: if `u` is clean right after the old link in a reference run `Q`
whose prefix agrees with `P` up to the link, the old link `make; cx; x; pop` can be replaced
by `x; pop` on `u`, keeping validity and the forward run. -/
theorem lowLinkSplice (P Pr pre post tail Q : List Gate) (x y t u : Wire) (uB : State)
    (v : Valid uB (P ++ (pre ++ ([.make x y t, .cx t u, .x u, .pop x y t] ++ (post ++ tail)))))
    (prefEq : run (GateMirror.forward P) [] uB = run (GateMirror.forward Pr) [] uB)
    (hQ : Q = Pr ++ (pre ++ ([.make x y t, .cx t u, .x u, .pop x y t] ++ post)))
    (hclean : (run (GateMirror.forward Q) [] uB).basis u = false)
    (keep : post.all (fun g => decide (GateMirror.target g ≠ u)) = true)
    (xu : x ≠ u) (yu : y ≠ u) (tu : t ≠ u) (xt : x ≠ t) (yt : y ≠ t) :
    Valid uB (P ++ (pre ++ ([.x u, .pop x y u] ++ (post ++ tail)))) ∧
    run (GateMirror.forward (P ++ (pre ++ ([.x u, .pop x y u] ++ (post ++ tail))))) [] uB =
      run (GateMirror.forward (P ++ (pre ++ ([.make x y t, .cx t u, .x u, .pop x y t] ++ (post ++ tail))))) [] uB := by
  have hu : (run (GateMirror.forward ((P ++ pre) ++ [.make x y t, .cx t u, .x u, .pop x y t])) [] uB).basis u = false := by
    have e1 : run (GateMirror.forward ((P ++ pre) ++ [.make x y t, .cx t u, .x u, .pop x y t])) [] uB =
        run (GateMirror.forward ((Pr ++ pre) ++ [.make x y t, .cx t u, .x u, .pop x y t])) [] uB := by
      rw [run_nil_append, run_nil_append P, prefEq, ← run_nil_append Pr, ← run_nil_append]
    have e2 : (run (GateMirror.forward Q) [] uB).basis u =
        (run (GateMirror.forward ((Pr ++ pre) ++ [.make x y t, .cx t u, .x u, .pop x y t])) [] uB).basis u := by
      rw [hQ, show Pr ++ (pre ++ ([.make x y t, .cx t u, .x u, .pop x y t] ++ post)) =
        ((Pr ++ pre) ++ [.make x y t, .cx t u, .x u, .pop x y t]) ++ post by simp only [List.append_assoc],
        run_nil_append]
      exact DeadJoin.keeps_targets post u (fun g hg => of_decide_eq_true (List.all_eq_true.mp keep g hg)) _
    rw [e1, ← e2]; exact hclean
  have raw : DeadJoin.RawValid uB ((P ++ pre) ++ ([.make x y t, .cx t u, .x u, .pop x y t] ++ (post ++ tail))) := by
    have v' := v
    rw [show P ++ (pre ++ ([.make x y t, .cx t u, .x u, .pop x y t] ++ (post ++ tail))) =
      (P ++ pre) ++ ([.make x y t, .cx t u, .x u, .pop x y t] ++ (post ++ tail)) by simp only [List.append_assoc]] at v'
    exact ⟨v'.physical, v'.prepared, v'.ready⟩
  have hu' : (run (GateMirror.forward ((P ++ pre) ++ [.make x y t, .cx t u, .x u, .pop x y t])) [] uB).basis u = false := hu
  obtain ⟨vN, eqN⟩ := DI7Affine.rawReplaceLinkLow (P ++ pre) (post ++ tail) x y t u uB raw hu' xu yu tu xt yt
  refine ⟨?_, ?_⟩
  · rw [show P ++ (pre ++ ([.x u, .pop x y u] ++ (post ++ tail))) =
      (P ++ pre) ++ ([.x u, .pop x y u] ++ (post ++ tail)) by simp only [List.append_assoc]]
    exact ⟨vN.physical, vN.prepared, vN.ready⟩
  · rw [show P ++ (pre ++ ([.x u, .pop x y u] ++ (post ++ tail))) =
        ((P ++ pre) ++ [.x u, .pop x y u]) ++ (post ++ tail) by simp only [List.append_assoc],
      show P ++ (pre ++ ([.make x y t, .cx t u, .x u, .pop x y t] ++ (post ++ tail))) =
        ((P ++ pre) ++ [.make x y t, .cx t u, .x u, .pop x y t]) ++ (post ++ tail) by simp only [List.append_assoc],
      run_nil_append _ (post ++ tail), run_nil_append _ (post ++ tail),
      run_nil_append (P ++ pre), run_nil_append (P ++ pre), eqN]

end ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150

namespace ECDSAAdd.Entrant.StairPacket.Shadow20.WideSelectorAssembly

open Challenge Partial GateMirror CRTBarrel.FlagCut LeaveCut20 WideSelectorTransport WideSelectorNormalized
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private theorem oneCopy (a b : Wire) (s : State) (tape : List Bool) :
    run [.CX a b] tape s = xorBit b (s.basis a) s := rfl

theorem moveRecordedXor (p glue q : Program) (tape : List Bool) (s : State) (value : Bool)
    (a b : Wire) (different : a ≠ b) (offP : b ∉ wires p) (offQ : b ∉ wires q)
    (glueMeasurements : measurementCount glue = 0)
    (glueAction : let edge := run p (tape.take (measurementCount p)) s
      run glue [] edge = xorBit b value edge)
    (delta : let edge := run p (tape.take (measurementCount p)) s
      let joined := run q ((tape.drop (measurementCount p)).take (measurementCount q)) edge
      (s.basis a ^^ joined.basis a) = value) :
    run ([.CX a b] ++ p ++ q ++ [.CX a b]) tape s = run (p ++ glue ++ q) tape s := by
  have copyMeasurements : measurementCount ([.CX a b] : Program) = 0 := rfl
  let pm := tape.take (measurementCount p)
  let qm := (tape.drop (measurementCount p)).take (measurementCount q)
  have result := moveXor p q pm qm s value a b different offP offQ delta
  simp only [List.append_assoc, run_append, glueMeasurements, copyMeasurements, List.drop_zero, List.take_zero,
    oneCopy, glueAction]
  simpa only [pm, qm, run_take] using result

theorem undoRecordedXor (p q pInv qInv : Program) (tape undoTape : List Bool) (s : State)
    (value : Bool) (a b : Wire) (different : a ≠ b) (offQ : b ∉ wires q)
    (offQInv : b ∉ wires qInv) (offPInv : b ∉ wires pInv)
    (undoP : ∀ m n, run pInv n (run p m s) = s)
    (undoQ : ∀ l m n, run qInv n (run q m (run p l s)) = run p l s)
    (delta : let edge := run p (tape.take (measurementCount p)) s
      let joined := run q ((tape.drop (measurementCount p)).take (measurementCount q)) edge
      (s.basis a ^^ joined.basis a) = value) :
    let edge := run p (tape.take (measurementCount p)) s
    let output := run q ((tape.drop (measurementCount p)).take (measurementCount q))
      (xorBit b value edge)
    run ([.CX a b] ++ qInv ++ pInv ++ [.CX a b]) undoTape output = s := by
  have copyMeasurements : measurementCount ([.CX a b] : Program) = 0 := rfl
  let pm := tape.take (measurementCount p)
  let qm := (tape.drop (measurementCount p)).take (measurementCount q)
  let qIm := undoTape.take (measurementCount qInv)
  let pIm := (undoTape.drop (measurementCount qInv)).take (measurementCount pInv)
  have result := undoMovedXor p q pInv qInv pm qm pIm qIm s value a b different offQ offQInv offPInv
    (undoP pm pIm) (undoQ pm qm qIm) delta
  simp only [List.append_assoc, run_append, copyMeasurements, List.drop_zero, List.take_zero, oneCopy]
  exact result

def normalizedLeave (j : Fin 10) : Program :=
  let s := start20 j
  GateMirror.forward (beforeRow s) ++ barrel20 s false ++ GateMirror.forward (afterRow s)

def normalizedUnleave (j : Fin 10) : Program :=
  let s := start20 j
  inverse (afterRow s) ++ barrel20 s true ++ inverse (beforeRow s)

def beforeJoin (s : Nat) : Program :=
  GateMirror.forward (beforeRest s) ++ barrel20 s false ++ GateMirror.forward (fix8P20 s)

def beforeJoinInv (s : Nat) : Program :=
  inverse (fix8P20 s) ++ barrel20 s true ++ inverse (beforeRest s)

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.WideSelectorAssembly.originalLeaveParts
theorem normalizedLeaveParts (j : Fin 10) :
    let s := start20 j
    normalizedLeave j = GateMirror.forward (beforeEntryG2 s) ++
      GateMirror.forward (copyCompanion s) ++ beforeJoin s ++ GateMirror.forward (joinCore s) ++
      GateMirror.forward (copyCompanion s) ++ GateMirror.forward (afterRest s) := by
  simp only [normalizedLeave, normalizedBeforeParts, normalizedAfterParts, beforeJoin,
    forward_app, List.append_assoc]

theorem normalizedUnleaveParts (j : Fin 10) :
    let s := start20 j
    normalizedUnleave j = inverse (afterRest s) ++ inverse (copyCompanion s) ++
      inverse (joinCore s) ++ beforeJoinInv s ++ inverse (copyCompanion s) ++ inverse (beforeEntryG2 s) := by
  simp only [normalizedUnleave, normalizedBeforeParts, normalizedAfterParts, beforeJoinInv,
    inv_app, List.append_assoc]

private theorem replaceContext (lead p q rest : Program)
    (sem : ∀ m s, run p m s = run q m s)
    (count : measurementCount p = measurementCount q) (m : List Bool) (s : State) :
    run (lead ++ p ++ rest) m s = run (lead ++ q ++ rest) m s := by
  simp only [List.append_assoc, run_append, count, sem]

private theorem measureContext (lead p q rest : Program) (count : measurementCount p = measurementCount q) :
    measurementCount (lead ++ p ++ rest) = measurementCount (lead ++ q ++ rest) := by
  simp only [measurementCount_append, count]

theorem sameEntry (j : Fin 10) :
    let start := start20 j
    let old := beforeEntry start
    let new := beforeEntryG2 start
    (∀ m s, run (GateMirror.forward old) m s = run (GateMirror.forward new) m s) ∧
    measurementCount (GateMirror.forward old) = measurementCount (GateMirror.forward new) := by
  let start := start20 j
  let cutoff := sbP20 start
  let w := g2Wire start cutoff
  let old : List Gate :=
    [.cx (w 1) (w 2), .x (w 2), .ccx (w 0) (w 1) (w 2), .make (w 3) (w 4) (w 5),
     .ccx (w 5) (w 1) (w 2), .pop (w 3) (w 4) (w 5)]
  let new : List Gate :=
    [.make (w 3) (w 4) (w 5), .cx (w 0) (w 5), .make (w 5) (w 1) (w 2),
     .cx (w 0) (w 5), .pop (w 3) (w 4) (w 5), .cx (w 1) (w 2), .x (w 2)]
  have distinct : ∀ a ∈ Finset.range 6, ∀ b ∈ Finset.range 6, w a = w b → a = b := by
    intro a ha b hb eq
    exact congrArg Fin.val (g2WireInj j ⟨a, Finset.mem_range.mp ha⟩
      ⟨b, Finset.mem_range.mp hb⟩ eq)
  have phaseLocal (m : List Bool) (s : State) :
      run (GateMirror.forward old) m s = run (GateMirror.forward new) m s :=
    run_rename_eq_of_eq w (Finset.range 6) distinct _ _ (by decide) (by decide)
      m m ⟨s.phase, fun q => s.basis (w q)⟩ s rfl (fun _ _ => rfl) (WideSelectorG2.forward6_eq _ m)
  let head := commonEntry start ++ ((fix0P20 start cutoff).drop 67 ++ leaveFix1_20 start) ++
    fix2Prefix cutoff
  let tail := fix2Tail start cutoff
  have oldFix : fix2P20 start (sbP20 start) = fix2Prefix (sbP20 start) ++ old ++ tail :=
    originalFix2Parts start (sbP20 start)
  have newFix : fix2Core start (sbP20 start) = fix2Prefix (sbP20 start) ++ new ++ tail :=
    normalizedFix2CoreParts start (sbP20 start)
  have oldCut : beforeEntry start = head ++ old ++ tail := by
    simp only [beforeEntry, headA1_20, head, cutoff, oldFix, List.append_assoc]
  have newCut : beforeEntryG2 start = head ++ new ++ tail := by
    simp only [beforeEntryG2, head, cutoff, newFix, List.append_assoc]
  have sameF : measurementCount (GateMirror.forward old) =
      measurementCount (GateMirror.forward new) := rfl
  have oldF : GateMirror.forward (beforeEntry start) =
      GateMirror.forward head ++ GateMirror.forward old ++ GateMirror.forward tail := by
    rw [oldCut, forward_app (head ++ old) tail, forward_app head old]
  have newF : GateMirror.forward (beforeEntryG2 start) =
      GateMirror.forward head ++ GateMirror.forward new ++ GateMirror.forward tail := by
    rw [newCut, forward_app (head ++ new) tail, forward_app head new]
  dsimp only
  rw [oldF, newF]
  exact ⟨replaceContext _ _ _ _ (fun m s => phaseLocal m s) sameF,
    measureContext _ _ _ _ sameF⟩

theorem companionOff (j : Fin 10) :
    let s := start20 j
    let b := b0P20 s - 1
    b ∉ wires (beforeJoin s) ∧ b ∉ wires (beforeJoinInv s) ∧
      b ∉ wires (GateMirror.forward (joinCore s)) ∧ b ∉ wires (inverse (joinCore s)) := by
  obtain ⟨early, fixed, joined⟩ := middleGatesAvoidCompanion j
  obtain ⟨earlyF, earlyR⟩ := allW_programs early
  obtain ⟨fixedF, fixedR⟩ := allW_programs fixed
  obtain ⟨joinF, joinR⟩ := allW_programs joined
  dsimp only [beforeJoin, beforeJoinInv]
  simp only [wires_append, Finset.mem_union, not_or]
  exact ⟨⟨⟨fun used => earlyF _ used rfl, barrelAvoidsCompanion j false⟩, fun used => fixedF _ used rfl⟩,
    ⟨⟨fun used => fixedR _ used rfl, barrelAvoidsCompanion j true⟩, fun used => earlyR _ used rfl⟩,
    fun used => joinF _ used rfl, fun used => joinR _ used rfl⟩

private theorem lowDistinct : ∀ j : Fin 10,
    a0P20 (start20 j) - 1 ≠ b0P20 (start20 j) - 1 := by
  decide +kernel

def glueValue (start : Nat) (state : State) : Bool :=
  state.basis (tagsP20.getD 0 0) &&
    (state.basis (bankW20 start 0) ^^ state.basis (e0P20 start + 6))

def reducedJoinCondition (j : Fin 10) (s : State) (m : List Bool) : Prop :=
  let start := start20 j
  let entry := GateMirror.forward (beforeEntry start)
  let mid := beforeJoin start
  let rows := GateMirror.forward (joinCore start)
  let rest := m.drop (measurementCount entry)
  let first := run entry (m.take (measurementCount entry)) s
  let edge := run mid (rest.take (measurementCount mid)) first
  let joined := run rows ((rest.drop (measurementCount mid)).take (measurementCount rows)) edge
  let a := a0P20 start - 1
  (first.basis a ^^ joined.basis a) = glueValue start edge

def joinLead (s : Nat) : List Gate :=
  KeptParity20.placed20 s ++ CRTBarrel.wordPre 1624 (colsC20 s)

def highLast (s : Nat) : List Gate :=
  pairGM false 1624 (a0P20 s - 1 + 21) (bankW20 s 21)

def joinTail (s : Nat) : List Gate := CRTBarrel.wordPost 1624 (colsC20 s)

private theorem fullJoinParts (j : Fin 10) :
    let s := start20 j
    leaveJoinMove20 s = joinLead s ++ (highLast s ++ joinTail s) := by
  let s := start20 j
  have geometry := geom20_facts j
  have low : lowsP20 s ≤ 21 := by dsimp only [s]; omega
  let last : HighBankJoin.Column := ⟨false, none, a0P20 s - 1 + 21, bankW20 s 21⟩
  have cols : columnsP20 s = colsC20 s ++ [last] := columnsP20_snoc s low
  change leaveJoinMove20 s = joinLead s ++ (highLast s ++ joinTail s)
  rw [leaveJoinMove20, cols, CRTWindow.wordGM_snoc 1624 last rfl]
  simp only [joinLead, highLast, joinTail, last, List.append_assoc]

private theorem joinTailKeepsA : ∀ j : Fin 10,
    let s := start20 j
    ((highLast s ++ joinTail s).all (fun g => decide (target g ≠ a0P20 s - 1))) = true ∧
    ((joinTail s ++ fix10P20 s).all (fun g => decide (target g ≠ a0P20 s - 1))) = true := by
  decide +kernel

attribute [local irreducible] run in
theorem sameJoinedA (j : Fin 10) (s : State) (m n : List Bool) :
    let sc := start20 j
    (run (GateMirror.forward (joinCore sc)) m s).basis (a0P20 sc - 1) =
      (run (GateMirror.forward (leaveJoinMove20 sc)) n s).basis (a0P20 sc - 1) := by
  let sc := start20 j
  let a := a0P20 sc - 1
  have full := fullJoinParts j
  have reduced : joinCore sc = joinLead sc ++ (joinTail sc ++ fix10P20 sc) := by
    simp only [joinCore, joinLead, joinTail, List.append_assoc]
  have keepF : ∀ g ∈ highLast sc ++ joinTail sc, target g ≠ a :=
    fun g hg => of_decide_eq_true (List.all_eq_true.mp (joinTailKeepsA j).1 g hg)
  have keepR : ∀ g ∈ joinTail sc ++ fix10P20 sc, target g ≠ a :=
    fun g hg => of_decide_eq_true (List.all_eq_true.mp (joinTailKeepsA j).2 g hg)
  have afterLead (tail : List Gate) (tape : List Bool) (keep : ∀ g ∈ tail, target g ≠ a) :
      (run (GateMirror.forward (joinLead sc ++ tail)) tape s).basis a =
        (run (GateMirror.forward (joinLead sc)) tape s).basis a := by
    rw [forward_app, run_append, run_take]
    exact CRTBarrel.FlagCut.keeps_of_targets _ _ keep _ _
  change (run (GateMirror.forward (joinCore sc)) m s).basis a =
    (run (GateMirror.forward (leaveJoinMove20 sc)) n s).basis a
  rw [reduced, full]
  have sameBasis := congrFun (LeaveCut20.run_basis_any20 (GateMirror.forward (joinLead sc)) m n s s rfl) a
  exact (afterLead _ m keepR).trans (sameBasis.trans (afterLead _ n keepF).symm)

private theorem fix8Tape (sc : Nat) (s : State) (m : List Bool) :
    run (GateMirror.forward (fix8P20 sc)) m s = run (GateMirror.forward (fix8P20 sc)) [] s := rfl

attribute [local irreducible] run in
theorem admittedReducedJoin (j : Fin 10) (s : State) (z : SkywalkNat.State) (g0 s0 : Bool)
    (admitted : Inputs20 j s z g0 s0) (m : List Bool)
    (beforeClose afterBarrel : State)
    (reducedBefore : let sc := start20 j
      ∀ t, run (GateMirror.forward (TrimHigh.beforeWideTrim sc)) t s = beforeClose)
    (fullBefore : let sc := start20 j
      ∀ t, run (GateMirror.forward (leaveBefore20 sc)) t s = beforeClose)
    (barrelResult : let sc := start20 j
      ∀ t, run (barrel20 sc false) t beforeClose = afterBarrel) :
    reducedJoinCondition j s m := by
  let sc := start20 j
  let a := a0P20 sc - 1
  let e := GateMirror.forward (beforeEntry sc)
  let p := beforeJoin sc
  let q := GateMirror.forward (joinCore sc)
  let fullEntry := GateMirror.forward (entryLeave20 sc)
  let fullP := GateMirror.forward (entryLeave20 sc ++ selPrefix20 sc ++ leaveAdjust20 sc) ++
    barrel20 sc false ++ GateMirror.forward (fix8P20 sc)
  let left := run e (m.take (measurementCount e)) s
  let rest := m.drop (measurementCount e)
  let reducedEdge := run p (rest.take (measurementCount p)) left
  let fullEdge := run fullP m s
  have fullShape : entryLeave20 sc ++ selPrefix20 sc ++ leaveAdjust20 sc = leaveBefore20 sc := by
    simp only [entryLeave20, selPrefix20, leaveBefore20, List.append_assoc]
  have reducedShape : e ++ p = GateMirror.forward (TrimHigh.beforeWideTrim sc) ++
      barrel20 sc false ++ GateMirror.forward (fix8P20 sc) := by
    dsimp only [e, p, beforeJoin]
    rw [wideTrimParts sc, forward_app (beforeEntry sc) (beforeRest sc)]
    simp only [List.append_assoc]
  have edgeFrom (before : Program) (ready : ∀ t, run before t s = beforeClose) :
      run (before ++ barrel20 sc false ++ GateMirror.forward (fix8P20 sc)) m s =
        run (GateMirror.forward (fix8P20 sc)) [] afterBarrel := by
    rw [run_append (before ++ barrel20 sc false), run_append before, ready, barrelResult, fix8Tape]
  have fullEdgeEq : fullEdge = run (GateMirror.forward (fix8P20 sc)) [] afterBarrel := by
    dsimp only [fullEdge, fullP]
    rw [fullShape]
    exact edgeFrom _ fullBefore
  have reducedEdgeEq : reducedEdge = fullEdge := by
    rw [fullEdgeEq]
    change run p (rest.take (measurementCount p)) left = _
    have fromParts : run (e ++ p) m s = run p rest left := run_append e p m s
    rw [run_take p, ← fromParts, reducedShape]
    exact edgeFrom _ reducedBefore
  have lowEntry : left.basis a = (run fullEntry m s).basis a :=
    reducedEntryA j s (m.take (measurementCount e)) m
  have lowJoin := sameJoinedA j fullEdge ((rest.drop (measurementCount p)).take (measurementCount q))
    (m.drop (measurementCount fullP))
  change (left.basis a ^^
    (run q ((rest.drop (measurementCount p)).take (measurementCount q)) reducedEdge).basis a) =
      glueValue sc reducedEdge
  rw [lowEntry, reducedEdgeEq, lowJoin]
  exact WideLowBitJoin.admittedLowJoin j s z g0 s0 admitted m

def lastScanToffoli (s : Nat) : List Gate :=
  let h := sbP20 s
  [.ccx (s + 35) (h + 807) (s + h + 57)]

def fullBeforeEntry (s : Nat) : List Gate :=
  let h := sbP20 s
  firstRows20 s h ++ cell21_20 s h ++ headEnd20 s h ++ lastScanToffoli s ++ headA1_20 s

theorem fullBeforeEntryIsEntry (s : Nat) : fullBeforeEntry s = entryLeave20 s := by
  unfold entryLeave20
  rw [fix0P20_split5]
  simp only [fullBeforeEntry, lastScanToffoli, headA1_20, List.append_assoc]

theorem lastScanDistinct : ∀ j : Fin 10,
    let s := start20 j
    let h := sbP20 s
    s + 35 ≠ s + h + 57 ∧ h + 807 ≠ s + h + 57 := by
  decide +kernel

theorem beforeEntryPair (j : Fin 10) (initial : State)
    (valid : let s := start20 j
      CRTBarrel.LeaveSplice.Valid initial (fullBeforeEntry s))
    (scanForward : let s := start20 j; let h := sbP20 s
      let u := run (GateMirror.forward (firstRows20 s h)) [] initial
      ∀ m, run (GateMirror.forward (shortCell20 s h)) m u =
        run (GateMirror.forward (cell21_20 s h)) [] u)
    (scanReverse : let s := start20 j; let h := sbP20 s
      let u := run (GateMirror.forward (firstRows20 s h)) [] initial
      ∀ m, run (inverse (shortCell20 s h)) m (run (GateMirror.forward (cell21_20 s h)) [] u) = u)
    (lastValue : let s := start20 j; let h := sbP20 s
      let u := run (GateMirror.forward (firstRows20 s h ++ (cell21_20 s h ++ headEnd20 s h))) [] initial
      u.basis (s + h + 57) = (u.basis (s + 35) && u.basis (h + 807))) :
    let s := start20 j
    (∀ m, run (GateMirror.forward (beforeEntry s)) m initial =
      run (GateMirror.forward (entryLeave20 s)) [] initial) ∧
    (∀ m n, run (inverse (beforeEntry s)) n (run (GateMirror.forward (beforeEntry s)) m initial) =
      initial) := by
  let s := start20 j
  let h := sbP20 s
  obtain ⟨diffA, diffB⟩ := lastScanDistinct j
  have ready : CRTBarrel.LeaveSplice.Valid initial
      (firstRows20 s h ++ (cell21_20 s h ++ (headEnd20 s h ++ (lastScanToffoli s ++ headA1_20 s)))) := by
    simpa only [fullBeforeEntry, List.append_assoc] using valid
  have replacement := replaceTwo (firstRows20 s h) (cell21_20 s h) (headEnd20 s h)
    (lastScanToffoli s) (headA1_20 s) (GateMirror.forward (shortCell20 s h))
    (inverse (shortCell20 s h))
    [GateMirror.erase (s + 35) (h + 807) (s + h + 57)] [.CCX (s + 35) (h + 807) (s + h + 57)]
    initial ready scanForward scanReverse
    (fun m => CRTBarrel.FlagCut4.erase_ccx _ _ _ _ diffA diffB lastValue m)
    (fun m => CRTBarrel.FlagCut4.ccx_twice _ _ _ _ diffA diffB m)
  have fwd : GateMirror.forward (beforeEntry s) =
      GateMirror.forward (firstRows20 s h) ++ GateMirror.forward (shortCell20 s h) ++
        GateMirror.forward (headEnd20 s h) ++ [GateMirror.erase (s + 35) (h + 807) (s + h + 57)] ++
        GateMirror.forward (headA1_20 s) := by
    simp only [beforeEntry, commonEntry, h, forward_app, fwd_cons, front, List.append_assoc,
      List.cons_append, List.nil_append]
  have rev : inverse (beforeEntry s) =
      inverse (headA1_20 s) ++ [.CCX (s + 35) (h + 807) (s + h + 57)] ++
        inverse (headEnd20 s h) ++ inverse (shortCell20 s h) ++ inverse (firstRows20 s h) := by
    simp only [beforeEntry, commonEntry, h, inv_app, inv_cons, GateMirror.back, List.append_assoc,
      List.cons_append, List.nil_append, List.append_nil]
  dsimp only
  rw [fwd, rev, ← fullBeforeEntryIsEntry]
  refine ⟨fun m => ?_, replacement.2⟩
  simpa only [fullBeforeEntry, List.append_assoc] using (replacement.1 m).trans (ready.default_run m)

def g2EntryHead (s : Nat) : List Gate :=
  let h := sbP20 s
  firstRows20 s h ++ (cell21_20 s h ++ (headEnd20 s h ++ (lastScanToffoli s ++
    ((fix0P20 s h).drop 67 ++ leaveFix1_20 s ++ fix2Prefix h))))

theorem g2EntryHeadKeeps : ∀ j : Fin 10,
    (g2EntryHead (start20 j)).all (fun g => decide (GateMirror.target g ≠ 1556) &&
      decide (GateMirror.target g ≠ 1576)) = true := by
  decide +kernel

theorem beforeEntryPairG2 (j : Fin 10) (initial : State)
    (valid : let s := start20 j
      CRTBarrel.LeaveSplice.Valid initial (fullBeforeEntry s))
    (scanForward : let s := start20 j; let h := sbP20 s
      let u := run (GateMirror.forward (firstRows20 s h)) [] initial
      ∀ m, run (GateMirror.forward (shortCell20 s h)) m u =
        run (GateMirror.forward (cell21_20 s h)) [] u)
    (scanReverse : let s := start20 j; let h := sbP20 s
      let u := run (GateMirror.forward (firstRows20 s h)) [] initial
      ∀ m, run (inverse (shortCell20 s h)) m (run (GateMirror.forward (cell21_20 s h)) [] u) = u)
    (lastValue : let s := start20 j; let h := sbP20 s
      let u := run (GateMirror.forward (firstRows20 s h ++ (cell21_20 s h ++ headEnd20 s h))) [] initial
      u.basis (s + h + 57) = (u.basis (s + 35) && u.basis (h + 807)))
    (clean2 : initial.basis 1556 = false) (clean5 : initial.basis 1576 = false) :
    let s := start20 j
    ∀ m n, run (inverse (beforeEntryG2 s)) n (run (GateMirror.forward (beforeEntryG2 s)) m initial) =
      initial := by
  dsimp only at valid scanForward scanReverse lastValue ⊢
  obtain ⟨diffA, diffB⟩ := lastScanDistinct j
  have keeps := List.all_eq_true.mp (g2EntryHeadKeeps j)
  simp only [g2EntryHead] at keeps
  set s := start20 j with hs
  set h := sbP20 s with hh
  let w := g2Wire s h
  let c := (fix0P20 s h).drop 67 ++ leaveFix1_20 s ++ fix2Prefix h
  let old : List Gate :=
    [.cx (w 1) (w 2), .x (w 2), .ccx (w 0) (w 1) (w 2), .make (w 3) (w 4) (w 5),
     .ccx (w 5) (w 1) (w 2), .pop (w 3) (w 4) (w 5)]
  let new : List Gate :=
    [.make (w 3) (w 4) (w 5), .cx (w 0) (w 5), .make (w 5) (w 1) (w 2),
     .cx (w 0) (w 5), .pop (w 3) (w 4) (w 5), .cx (w 1) (w 2), .x (w 2)]
  have distinct : ∀ a ∈ Finset.range 6, ∀ b ∈ Finset.range 6, w a = w b → a = b := by
    intro a ha b hb eq
    exact congrArg Fin.val (g2WireInj j ⟨a, Finset.mem_range.mp ha⟩
      ⟨b, Finset.mem_range.mp hb⟩ eq)
  have oldFix : fix2P20 s h = fix2Prefix h ++ old ++ fix2Tail s h :=
    originalFix2Parts s h
  have newFix : fix2Core s h = fix2Prefix h ++ new ++ fix2Tail s h :=
    normalizedFix2CoreParts s h
  have ready : CRTBarrel.LeaveSplice.Valid initial
      (firstRows20 s h ++ (cell21_20 s h ++ (headEnd20 s h ++ (lastScanToffoli s ++
        (c ++ (old ++ (fix2Tail s h ++ ([] ++ [])))))))) := by
    have e : fullBeforeEntry s = firstRows20 s h ++ (cell21_20 s h ++ (headEnd20 s h ++
        (lastScanToffoli s ++ (c ++ (old ++ (fix2Tail s h ++ ([] ++ []))))))) := by
      simp only [fullBeforeEntry, headA1_20, ← hh, oldFix, c, List.append_assoc, List.nil_append,
        List.append_nil]
    rw [← e]
    exact valid
  let P := firstRows20 s h ++ (cell21_20 s h ++ (headEnd20 s h ++ (lastScanToffoli s ++ c)))
  let Y := run (GateMirror.forward P) [] initial
  have Y2' : Y.basis 1556 = false :=
    (keeps_of_targets P 1556 (fun g hg => by
      have k := keeps g (by simpa only [P, c, List.append_assoc] using hg)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at k
      exact k.1) [] initial).trans clean2
  have Y5' : Y.basis 1576 = false :=
    (keeps_of_targets P 1576 (fun g hg => by
      have k := keeps g (by simpa only [P, c, List.append_assoc] using hg)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at k
      exact k.2) [] initial).trans clean5
  have w2 : w 2 = 1556 := rfl
  have w5 : w 5 = 1576 := rfl
  have Y2 : Y.basis (w 2) = false := by rw [w2]; exact Y2'
  have Y5 : Y.basis (w 5) = false := by rw [w5]; exact Y5'
  have same2 : ∀ t, run (GateMirror.forward new) t Y = run (GateMirror.forward old) [] Y :=
    fun t => WideSelectorG2.placed6_forward w distinct Y t [] Y5
  have back2 : ∀ t, run (inverse new) t (run (GateMirror.forward old) [] Y) = Y :=
    fun t => WideSelectorG2.placed6_roundtrip w distinct Y Y2 Y5 t
  have rep := CRTBarrel.FlagCut4.replace4 (firstRows20 s h) (cell21_20 s h) (headEnd20 s h)
    (lastScanToffoli s) c old (fix2Tail s h) [] []
    (GateMirror.forward (shortCell20 s h)) (inverse (shortCell20 s h))
    [GateMirror.erase (s + 35) (h + 807) (s + h + 57)] [.CCX (s + 35) (h + 807) (s + h + 57)]
    (GateMirror.forward new) (inverse new) [] []
    initial ready scanForward scanReverse
    (fun m => CRTBarrel.FlagCut4.erase_ccx _ _ _ _ diffA diffB lastValue m)
    (fun m => CRTBarrel.FlagCut4.ccx_twice _ _ _ _ diffA diffB m)
    same2 back2 (fun _ => rfl) (fun _ => rfl)
  have shape : beforeEntryG2 s = firstRows20 s h ++ (shortCell20 s h ++ (headEnd20 s h ++
      ([.pop (s + 35) (h + 807) (s + h + 57)] ++ (c ++ (new ++ fix2Tail s h))))) := by
    simp only [beforeEntryG2, commonEntry, ← hh, newFix, c, List.append_assoc, List.cons_append,
      List.nil_append]
  have fwdNil : GateMirror.forward ([] : List Gate) = [] := rfl
  have invNil : inverse ([] : List Gate) = [] := rfl
  have fwd : GateMirror.forward (beforeEntryG2 s) =
      GateMirror.forward (firstRows20 s h) ++ GateMirror.forward (shortCell20 s h) ++
        GateMirror.forward (headEnd20 s h) ++ [GateMirror.erase (s + 35) (h + 807) (s + h + 57)] ++
        GateMirror.forward c ++ GateMirror.forward new ++ GateMirror.forward (fix2Tail s h) ++ [] ++
        GateMirror.forward [] := by
    rw [shape]
    simp only [forward_app, fwd_cons, front, fwdNil, List.append_assoc, List.cons_append,
      List.nil_append, List.append_nil]
  have rev : inverse (beforeEntryG2 s) =
      inverse [] ++ [] ++ inverse (fix2Tail s h) ++ inverse new ++ inverse c ++
        [.CCX (s + 35) (h + 807) (s + h + 57)] ++ inverse (headEnd20 s h) ++
        inverse (shortCell20 s h) ++ inverse (firstRows20 s h) := by
    rw [shape]
    simp only [inv_app, inv_cons, GateMirror.back, invNil, List.append_assoc, List.cons_append,
      List.nil_append, List.append_nil]
  intro m n
  rw [fwd, rev]
  exact rep.2 m n

def flagBuild (s : Nat) : List Gate :=
  [.make (sbP20 s + 1582) (sbP20 s + 1583) 1559]

def firstRowSwap (s : Nat) : List Gate :=
  let a := a0P20 s - 1
  let d := e0P20 s + 6
  [.cx a d, .ccx (tagsP20.getD 0 0) d a, .cx a d]

def fullBeforeRest (s : Nat) : List Gate :=
  flagBuild s ++ headC0_20 s ++ firstRowSwap s ++ headC1_20 s

private theorem restDistinct : ∀ j : Fin 10,
    let s := start20 j
    sbP20 s + 1583 ≠ 1559 ∧ a0P20 s - 1 ≠ e0P20 s + 6 ∧
      tagsP20.getD 0 0 ≠ a0P20 s - 1 ∧ tagsP20.getD 0 0 ≠ e0P20 s + 6 := by
  decide +kernel

theorem beforeRestPair (j : Fin 10) (entered : State)
    (valid : CRTBarrel.LeaveSplice.Valid entered (fullBeforeRest (start20 j)))
    (flag : let s := start20 j
      entered.basis (sbP20 s + 1583) = true → entered.basis (sbP20 s + 1582) = true)
    (clean : let s := start20 j
      (run (GateMirror.forward (flagBuild s ++ headC0_20 s)) [] entered).basis (e0P20 s + 6) = false) :
    let s := start20 j
    (∀ m, run (GateMirror.forward (beforeRestOriginal s)) m entered =
      run (GateMirror.forward (fullBeforeRest s)) [] entered) ∧
    (∀ m n, run (inverse (beforeRestOriginal s)) n (run (GateMirror.forward (beforeRestOriginal s)) m entered) =
      entered) := by
  let s := start20 j
  let a := a0P20 s - 1
  let d := e0P20 s + 6
  let tag := tagsP20.getD 0 0
  obtain ⟨flagDiff, swapDiff, tagA, tagD⟩ := restDistinct j
  have ready : CRTBarrel.LeaveSplice.Valid entered
      ([] ++ (flagBuild s ++ (headC0_20 s ++ (firstRowSwap s ++ headC1_20 s)))) := by
    simpa only [fullBeforeRest, List.nil_append, List.append_assoc] using valid
  have routed := replaceTwo [] (flagBuild s) (headC0_20 s) (firstRowSwap s) (headC1_20 s)
    [.CX (sbP20 s + 1583) 1559] [.CX (sbP20 s + 1583) 1559]
    [.CCX tag a d, .CX d a] [.CX d a, GateMirror.erase tag a d] entered ready
    (fun t => CRTBarrel.FlagCut.ccx_cx _ _ _ _ flag t)
    (fun t => CRTBarrel.FlagCut.ccx_cx_back _ _ _ _ flagDiff flag t)
    (fun t => CRTBarrel.FlagCut5.swap_make tag a d _ swapDiff tagA tagD clean t)
    (fun t => CRTBarrel.FlagCut5.swap_make_back tag a d _ swapDiff tagA tagD clean t)
  have headF : GateMirror.forward (beforeRestOriginal s) =
      [.CX (sbP20 s + 1583) 1559] ++ GateMirror.forward (headC0_20 s) ++
        [.CCX tag a d, .CX d a] ++ GateMirror.forward (headC1_20 s) := by
    simp only [beforeRestOriginal, a, d, tag, forward_app, fwd_cons, front, List.append_assoc, List.cons_append,
      List.nil_append]
  have headR : inverse (beforeRestOriginal s) =
      inverse (headC1_20 s) ++ [.CX d a, GateMirror.erase tag a d] ++
        inverse (headC0_20 s) ++ [.CX (sbP20 s + 1583) 1559] := by
    simp only [beforeRestOriginal, a, d, tag, inv_app, inv_cons, GateMirror.back, List.append_assoc, List.cons_append,
      List.nil_append, List.append_nil]
  dsimp only
  rw [headF, headR]
  have emptyForward : GateMirror.forward ([] : List Gate) = [] := rfl
  have emptyInverse : inverse ([] : List Gate) = [] := rfl
  refine ⟨fun m => ?_, fun m n => ?_⟩
  · simpa only [fullBeforeRest, emptyForward, List.nil_append, List.append_assoc] using
      (routed.1 m).trans (ready.default_run m)
  · simpa only [emptyForward, emptyInverse, List.nil_append, List.append_nil] using routed.2 m n

def fullJoinThroughClear (s : Nat) : List Gate :=
  joinLead s ++ highLast s ++ joinTail s ++ fix10P20 s

private theorem highLastDistinct : ∀ j : Fin 10,
    let s := start20 j
    a0P20 s - 1 + 21 ≠ bankW20 s 21 := by
  decide +kernel

attribute [local irreducible] run in
theorem joinCorePair (j : Fin 10) (edge : State)
    (valid : CRTBarrel.LeaveSplice.Valid edge (fullJoinThroughClear (start20 j)))
    (zero : let s := start20 j
      (run (GateMirror.forward (joinLead s)) [] edge).basis (a0P20 s - 1 + 21) = false) :
    let s := start20 j
    (∀ m, run (GateMirror.forward (joinCore s)) m edge =
      run (GateMirror.forward (fullJoinThroughClear s)) [] edge) ∧
    (∀ m n, run (inverse (joinCore s)) n (run (GateMirror.forward (joinCore s)) m edge) = edge) := by
  let s := start20 j
  let lead := joinLead s
  let high := highLast s
  let tail := joinTail s ++ fix10P20 s
  let middle := run (GateMirror.forward lead) [] edge
  have fullShape : fullJoinThroughClear s = lead ++ (high ++ tail) := by
    simp only [fullJoinThroughClear, lead, high, tail, List.append_assoc]
  have shortShape : joinCore s = lead ++ tail := by
    simp only [joinCore, joinLead, joinTail, lead, tail, List.append_assoc]
  have ready : CRTBarrel.LeaveSplice.Valid edge (lead ++ (high ++ tail)) :=
    fullShape ▸ valid
  obtain ⟨leadReady, remaining⟩ := ready.parts
  have same : run (GateMirror.forward high) [] middle = middle :=
    CRTBarrel.FlagCut6.pair_high_id 1624 _ _ _ (highLastDistinct j) zero
  have tailReady : CRTBarrel.LeaveSplice.Valid middle tail := same ▸ remaining.parts.2
  have fullOutput : run (GateMirror.forward (fullJoinThroughClear s)) [] edge =
      run (GateMirror.forward tail) [] middle := by
    rw [fullShape, run_nil_append lead]
    change run (GateMirror.forward (high ++ tail)) [] middle = _
    rw [run_nil_append high, same]
  have shortOutput (m : List Bool) : run (GateMirror.forward (joinCore s)) m edge =
      run (GateMirror.forward tail) [] middle := by
    rw [shortShape, forward_app, run_append (GateMirror.forward lead), run_take, leadReady.default_run]
    exact tailReady.default_run _
  change (∀ m, run (GateMirror.forward (joinCore s)) m edge = _) ∧
    (∀ m n, run (inverse (joinCore s)) n (run (GateMirror.forward (joinCore s)) m edge) = edge)
  refine ⟨fun m => (shortOutput m).trans fullOutput.symm, fun m n => ?_⟩
  rw [shortOutput m, shortShape, inv_app, run_append (inverse tail), tailReady.undo_run []]
  exact leadReady.undo_run [] _

def tailLead (s : Nat) : List Gate :=
  leaveFix11_20 s ++ leaveFix12_20 s ++ [.cx (e0P20 s + 3) 1560, .cx 1559 1560]

def sidePop (s : Nat) : List Gate := [.pop (e0P20 s + 3) (e0P20 s + 4) 1559]
def topWire (s : Nat) : Wire := a0P20 s + lowsP20 s - 2
def topMake (s : Nat) : List Gate := [.make 1558 (topWire s) 1559]
def topPop (s : Nat) : List Gate := [.pop 1558 (topWire s) 1559]

def fullAfterRest (s : Nat) : List Gate :=
  tailLead s ++ sidePop s ++ tailE0_20 s ++ topMake s ++ chainMid20 s ++ topPop s ++ tailE1_20 s

private theorem tailDistinct : ∀ j : Fin 10,
    let s := start20 j
    e0P20 s + 4 ≠ 1559 ∧ topWire s ≠ 1559 := by
  decide +kernel

def restFull (mid : List Gate) (s : Nat) : List Gate :=
  sidePop s ++ (tailE0_20 s ++ (topMake s ++ (mid ++ (topPop s ++ tailE1_20 s))))

def restFullT (mid tl : List Gate) (s : Nat) : List Gate :=
  sidePop s ++ (tailE0_20 s ++ (topMake s ++ (mid ++ (topPop s ++ tl))))

def restWithT (lead mid tl : List Gate) (s : Nat) : List Gate :=
  lead ++ [.cx (e0P20 s + 4) 1559] ++ tailE0_20 s ++
    [.cx (topWire s) 1559] ++ mid ++ [.cx (topWire s) 1559] ++ tl

theorem afterRestPairG (j : Fin 10) (lead mid tl : List Gate) (joined : State)
    (valid : CRTBarrel.LeaveSplice.Valid joined (lead ++ restFullT mid tl (start20 j)))
    (side : let s := start20 j
      let u := run (GateMirror.forward lead) [] joined
      u.basis 1559 = u.basis (e0P20 s + 4))
    (seed : let s := start20 j
      let u := run (GateMirror.forward (lead ++ (sidePop s ++ tailE0_20 s))) [] joined
      u.basis 1558 = true)
    (top : let s := start20 j
      let u := run (GateMirror.forward (lead ++
        (sidePop s ++ (tailE0_20 s ++ (topMake s ++ mid))))) [] joined
      u.basis 1559 = u.basis (topWire s)) :
    let s := start20 j
    (∀ m, run (GateMirror.forward (restWithT lead mid tl s)) m joined =
      run (GateMirror.forward (lead ++ restFullT mid tl s)) [] joined) ∧
    (∀ m n, run (inverse (restWithT lead mid tl s)) n (run (GateMirror.forward (restWithT lead mid tl s)) m joined) =
      joined) := by
  let s := start20 j
  let t := topWire s
  obtain ⟨sideDiff, topDiff⟩ := tailDistinct j
  have expanded : CRTBarrel.LeaveSplice.Valid joined
      (lead ++ (sidePop s ++ (tailE0_20 s ++ (topMake s ++
        (mid ++ (topPop s ++ (tl ++ ([] ++ [])))))))) := by
    simpa only [restFullT, List.nil_append, List.append_nil, List.append_assoc] using valid
  have routed := CRTBarrel.FlagCut4.replace4
    lead (sidePop s) (tailE0_20 s) (topMake s) mid (topPop s) tl [] []
    [.CX (e0P20 s + 4) 1559] [.CX (e0P20 s + 4) 1559]
    [.CX t 1559] [.CX t 1559] [.CX t 1559] [.CX t 1559] [] [] joined expanded
    (fun tape => CRTBarrel.FlagCut.erase_cx _ _ _ _ side tape)
    (fun tape => CRTBarrel.FlagCut.erase_cx_back _ _ _ _ sideDiff side tape)
    (fun tape => CRTBarrel.FlagCut.ccx_cx 1558 t 1559 _ (fun _ => seed) tape)
    (fun tape => CRTBarrel.FlagCut.ccx_cx_back 1558 t 1559 _ topDiff (fun _ => seed) tape)
    (fun tape => CRTBarrel.FlagCut.erase_cx 1558 t 1559 _ top tape)
    (fun tape => CRTBarrel.FlagCut.erase_cx_back 1558 t 1559 _ topDiff top tape)
    (fun _ => rfl) (fun _ => rfl)
  have emptyForward : GateMirror.forward ([] : List Gate) = [] := rfl
  have emptyInverse : inverse ([] : List Gate) = [] := rfl
  have fwd : GateMirror.forward (restWithT lead mid tl s) =
      GateMirror.forward lead ++ [.CX (e0P20 s + 4) 1559] ++ GateMirror.forward (tailE0_20 s) ++
        [.CX t 1559] ++ GateMirror.forward mid ++ [.CX t 1559] ++
        GateMirror.forward tl := by
    simp only [restWithT, t, forward_app, fwd_cons, front, emptyForward, List.append_assoc,
      List.cons_append, List.nil_append]
  have rev : inverse (restWithT lead mid tl s) =
      inverse tl ++ [.CX t 1559] ++ inverse mid ++ [.CX t 1559] ++
        inverse (tailE0_20 s) ++ [.CX (e0P20 s + 4) 1559] ++ inverse lead := by
    simp only [restWithT, t, inv_app, inv_cons, GateMirror.back, emptyInverse,
      List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
  dsimp only
  rw [fwd, rev]
  refine ⟨fun m => ?_, fun m n => ?_⟩
  · simpa only [restFullT, emptyForward, List.append_nil, List.nil_append,
      List.append_assoc] using (routed.1 m).trans (expanded.default_run m)
  · simpa only [emptyForward, emptyInverse, List.nil_append, List.append_nil] using routed.2 m n

theorem runNilAppendS (x y : List Gate) (t : State) :
    run (GateMirror.forward (x ++ y)) [] t = run (GateMirror.forward y) [] (run (GateMirror.forward x) [] t) := by
  simp only [forward_app, run_append, List.drop_nil, List.take_nil]

theorem linkRun (x y t u : Wire) (w : State) (ht : w.basis t = false) (hu : w.basis u = false)
    (tu : t ≠ u) :
    run (GateMirror.forward [.make x y u, .x u]) [] w =
      run (GateMirror.forward [.make x y t, .cx t u, .x u, .pop x y t]) [] w := by
  obtain ⟨ph, f⟩ := w
  simp only at ht hu
  simp only [GateMirror.forward, List.map_cons, List.map_nil, front, erase, run, measureAndCorrect,
    writeBit, List.headD]
  show _ = (⟨_, _⟩ : State)
  congr 1
  simp [ht, hu, tu, Ne.symm tu]
  funext q
  by_cases h1 : q = t <;> by_cases h2 : q = u <;> simp_all [Function.update_apply]

/-- Chain top: replace `make x y t, cx t u, x u, pop x y t` by `make x y u, x u` on a clean `u`. -/
theorem rawReplaceLink (a b : List Gate) (x y t u : Wire) (s : State)
    (v : DeadJoin.RawValid s (a ++ ([.make x y t, .cx t u, .x u, .pop x y t] ++ b)))
    (hu : (run (GateMirror.forward a) [] s).basis u = false)
    (xu : x ≠ u) (yu : y ≠ u) (tu : t ≠ u) :
    DeadJoin.RawValid s (a ++ ([.make x y u, .x u] ++ b)) ∧
    run (GateMirror.forward [.make x y u, .x u]) [] (run (GateMirror.forward a) [] s) =
      run (GateMirror.forward [.make x y t, .cx t u, .x u, .pop x y t]) [] (run (GateMirror.forward a) [] s) := by
  obtain ⟨va, vrest⟩ := v.parts
  obtain ⟨vold, vb⟩ := vrest.parts
  have ht : (run (GateMirror.forward a) [] s).basis t = false := vold.ready.1
  have e := linkRun x y t u _ ht hu tu
  have vnew : DeadJoin.RawValid (run (GateMirror.forward a) [] s) [.make x y u, .x u] :=
    ⟨fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp [proper, xu, yu],
     ⟨trivial, trivial, trivial⟩, ⟨hu, trivial, trivial⟩⟩
  rw [← e] at vb
  exact ⟨DeadJoin.raw_append va (DeadJoin.raw_append vnew vb), e⟩

def tailLeadS (s : Nat) : List Gate :=
  leaveFix11_20 s ++ leaveFix12S s ++ [.cx (e0P20 s + 3) 1560, .cx 1559 1560]

/-- The state in front of the selector pop. -/
def selPoint (s : Nat) : List Gate := leaveFix11_20 s ++ (leaveFix12_20 s).take 21

def sel20Expr (s : Nat) : DI7Affine.Expr := (false, 1570 :: sel20Sources s)

/-- The state in front of the innermost chain link. -/
def linkPoint (s : Nat) : List Gate :=
  tailLeadS s ++ (sidePop s ++ (tailE0_20 s ++ (topMake s ++ chainHead20 s)))

theorem afterRestPair (j : Fin 10) (joined : State)
    (valid : CRTBarrel.LeaveSplice.Valid joined (fullAfterRest (start20 j)))
    (side : let s := start20 j
      let u := run (GateMirror.forward (tailLead s)) [] joined
      u.basis 1559 = u.basis (e0P20 s + 4))
    (seed : let s := start20 j
      let u := run (GateMirror.forward (tailLead s ++ (sidePop s ++ tailE0_20 s))) [] joined
      u.basis 1558 = true)
    (top : let s := start20 j
      let u := run (GateMirror.forward (tailLead s ++
        (sidePop s ++ (tailE0_20 s ++ (topMake s ++ chainMid20 s))))) [] joined
      u.basis 1559 = u.basis (topWire s))
    (sel : DI7Affine.eval (sel20Expr (start20 j))
      (run (GateMirror.forward (selPoint (start20 j))) [] joined).basis = false)
    (link : (run (GateMirror.forward (linkPoint (start20 j))) [] joined).basis 1557 = false)
    (low : (run (GateMirror.forward (tailLead (start20 j) ++ (sidePop (start20 j) ++ (tailE0_20 (start20 j) ++
      (topMake (start20 j) ++ (chainMid20 (start20 j) ++ (topPop (start20 j) ++ (lowPre20 (start20 j) ++
        (lowOld20 (start20 j) ++ lowPost20 (start20 j)))))))))) [] joined).basis 1556 = false) :
    let s := start20 j
    (∀ m, run (GateMirror.forward (afterRest s)) m joined =
      run (GateMirror.forward (fullAfterRest s)) [] joined) ∧
    (∀ m n, run (inverse (afterRest s)) n (run (GateMirror.forward (afterRest s)) m joined) =
      joined) := by
  dsimp only at side seed top ⊢
  have split := sel20_split j
  have away := sel20_away j
  have split2 := chain20_split j
  have dist := link20_distinct j
  dsimp only at dist
  have split3 := tailE1_20_low_split j
  have keep3 := lowPost20_keeps j
  have dist3 := low20_dist j
  generalize hs : start20 j = s at *
  let C : List Gate := (leaveFix12_20 s).drop 22 ++ [.cx (e0P20 s + 3) 1560, .cx 1559 1560]
  have fullShape : fullAfterRest s = tailLead s ++ restFull (chainMid20 s) s := by
    simp only [fullAfterRest, restFull, List.append_assoc]
  have leadShape : tailLead s = selPoint s ++ (sel20Pop s :: C) := by
    show leaveFix11_20 s ++ leaveFix12_20 s ++ [.cx (e0P20 s + 3) 1560, .cx 1559 1560] = _
    conv_lhs => rw [split]
    simp only [selPoint, C, List.append_assoc, List.cons_append]
  have leadSShape : tailLeadS s = selPoint s ++ (DI7Affine.clear false (sel20Sources s) 1570 ++ C) := by
    simp only [tailLeadS, leaveFix12S, sel20Recv, selPoint, C, List.append_assoc]
  rw [fullShape] at valid
  obtain ⟨vLead, vRest⟩ := valid.parts
  have raw : DeadJoin.RawValid joined (selPoint s ++ (Gate.pop 1560 (OB5.sig (s + 19) (s + 1044 + 9)) 1570 :: C)) := by
    have v := vLead
    rw [leadShape] at v
    exact ⟨v.physical, v.prepared, v.ready⟩
  obtain ⟨vS, sameS⟩ := DI7Affine.raw_replace_pop _ _ _ _ _ false (sel20Sources s) joined raw
    (fun q hq => of_decide_eq_true (List.all_eq_true.mp away q hq)) sel
  have leadEq : run (GateMirror.forward (tailLeadS s)) [] joined = run (GateMirror.forward (tailLead s)) [] joined := by
    rw [leadSShape, leadShape]; exact sameS []
  have vLeadS : DeadJoin.RawValid joined (tailLeadS s) := by rw [leadSShape]; exact vS
  have vRestS : DeadJoin.RawValid (run (GateMirror.forward (tailLeadS s)) [] joined) (restFull (chainMid20 s) s) := by
    rw [leadEq]; exact ⟨vRest.physical, vRest.prepared, vRest.ready⟩
  have vAll := DeadJoin.raw_append vLeadS vRestS
  -- chain top: the innermost link of the store chain computes straight into the clean wire 1557
  let B2 : List Gate := chainTail20 s ++ (topPop s ++ tailE1_20 s)
  have shapeL : tailLeadS s ++ restFull (chainMid20 s) s = linkPoint s ++ (linkOld20 s ++ B2) := by
    rw [split2]; simp only [restFull, linkPoint, B2, List.append_assoc]
  have shapeN : tailLeadS s ++ restFull (chainMidS s) s = linkPoint s ++ (linkNew20 s ++ B2) := by
    simp only [restFull, chainMidS, linkPoint, B2, List.append_assoc]
  have rawO : DeadJoin.RawValid joined (linkPoint s ++
      ([.make (storeWire20 s (chainH20 s)) (chainSeq20 s (chainH20 s)) (storeWire20 s (chainH20 s + 1)),
        .cx (storeWire20 s (chainH20 s + 1)) 1557, .x 1557,
        .pop (storeWire20 s (chainH20 s)) (chainSeq20 s (chainH20 s)) (storeWire20 s (chainH20 s + 1))] ++ B2)) := by
    have v := vAll
    rw [shapeL] at v
    exact v
  obtain ⟨vN, eqN⟩ := rawReplaceLink _ _ _ _ _ _ joined rawO link dist.2.2.1 dist.2.2.2.1 dist.2.2.2.2
  have midEq : run (GateMirror.forward (linkPoint s ++ linkNew20 s)) [] joined =
      run (GateMirror.forward (linkPoint s ++ linkOld20 s)) [] joined := by
    rw [runNilAppendS, runNilAppendS]; exact eqN
  have validS : CRTBarrel.LeaveSplice.Valid joined (tailLeadS s ++ restFull (chainMidS s) s) := by
    rw [shapeN]; exact ⟨vN.physical, vN.prepared, vN.ready⟩
  have side' : (run (GateMirror.forward (tailLeadS s)) [] joined).basis 1559 =
      (run (GateMirror.forward (tailLeadS s)) [] joined).basis (e0P20 s + 4) := by
    rw [leadEq]; exact side
  have seed' : (run (GateMirror.forward (tailLeadS s ++ (sidePop s ++ tailE0_20 s))) [] joined).basis 1558 = true := by
    rw [runNilAppendS, leadEq, ← runNilAppendS]; exact seed
  have top' : (run (GateMirror.forward (tailLeadS s ++
      (sidePop s ++ (tailE0_20 s ++ (topMake s ++ chainMid20 s))))) [] joined).basis 1559 =
      (run (GateMirror.forward (tailLeadS s ++
      (sidePop s ++ (tailE0_20 s ++ (topMake s ++ chainMid20 s))))) [] joined).basis (topWire s) := by
    rw [runNilAppendS, leadEq, ← runNilAppendS]; exact top
  have pN : tailLeadS s ++ (sidePop s ++ (tailE0_20 s ++ (topMake s ++ chainMidS s))) =
      (linkPoint s ++ linkNew20 s) ++ chainTail20 s := by
    simp only [chainMidS, linkPoint, List.append_assoc]
  have pO : tailLeadS s ++ (sidePop s ++ (tailE0_20 s ++ (topMake s ++ chainMid20 s))) =
      (linkPoint s ++ linkOld20 s) ++ chainTail20 s := by
    rw [split2]; simp only [linkPoint, List.append_assoc]
  have top'' : (run (GateMirror.forward (tailLeadS s ++
      (sidePop s ++ (tailE0_20 s ++ (topMake s ++ chainMidS s))))) [] joined).basis 1559 =
      (run (GateMirror.forward (tailLeadS s ++
      (sidePop s ++ (tailE0_20 s ++ (topMake s ++ chainMidS s))))) [] joined).basis (topWire s) := by
    rw [pN, runNilAppendS, midEq, ← runNilAppendS, ← pO]; exact top'
  have e1 : run (GateMirror.forward (tailLeadS s ++ restFull (chainMidS s) s)) [] joined =
      run (GateMirror.forward (tailLeadS s ++ restFull (chainMid20 s) s)) [] joined := by
    rw [shapeN, shapeL, show linkPoint s ++ (linkNew20 s ++ B2) = (linkPoint s ++ linkNew20 s) ++ B2 from
      (List.append_assoc _ _ _).symm, show linkPoint s ++ (linkOld20 s ++ B2) = (linkPoint s ++ linkOld20 s) ++ B2 from
      (List.append_assoc _ _ _).symm, runNilAppendS (linkPoint s ++ linkNew20 s), midEq, ← runNilAppendS]
  have endEq : run (GateMirror.forward (tailLeadS s ++ restFull (chainMidS s) s)) [] joined =
      run (GateMirror.forward (fullAfterRest s)) [] joined := by
    rw [e1, fullShape, runNilAppendS, leadEq, ← runNilAppendS]
  -- low chain top: the innermost link of the low chain computes straight into the clean wire 1556
  let P : List Gate := tailLeadS s ++ (sidePop s ++ (tailE0_20 s ++ (topMake s ++ (chainMidS s ++ topPop s))))
  let Pr : List Gate := tailLead s ++ (sidePop s ++ (tailE0_20 s ++ (topMake s ++ (chainMid20 s ++ topPop s))))
  let T : List Gate := leaveLowClose20 s ++ leaveClose20 s
  have prefEq : run (GateMirror.forward P) [] joined = run (GateMirror.forward Pr) [] joined := by
    have eP : P = (tailLeadS s ++ (sidePop s ++ (tailE0_20 s ++ (topMake s ++ chainMidS s)))) ++ topPop s := by
      simp only [P, List.append_assoc]
    have eR : Pr = tailLead s ++ (sidePop s ++ (tailE0_20 s ++ (topMake s ++ (chainMid20 s ++ topPop s)))) := rfl
    have eO : tailLeadS s ++ (sidePop s ++ (tailE0_20 s ++ (topMake s ++ (chainMid20 s ++ topPop s)))) =
        (tailLeadS s ++ (sidePop s ++ (tailE0_20 s ++ (topMake s ++ chainMid20 s)))) ++ topPop s := by
      simp only [List.append_assoc]
    rw [eP, runNilAppendS _ (topPop s), pN, runNilAppendS (linkPoint s ++ linkNew20 s), midEq,
      ← runNilAppendS (linkPoint s ++ linkOld20 s), ← pO, ← runNilAppendS _ (topPop s), ← eO, eR,
      runNilAppendS (tailLeadS s), leadEq, ← runNilAppendS]
  have vOld : CRTBarrel.LeaveSplice.Valid joined (P ++ (lowPre20 s ++ (lowOld20 s ++ (lowPost20 s ++ T)))) := by
    have e : P ++ (lowPre20 s ++ (lowOld20 s ++ (lowPost20 s ++ T))) = tailLeadS s ++ restFull (chainMidS s) s := by
      simp only [P, T, restFull, split3, List.append_assoc]
    rw [e]; exact validS
  have hcleanQ : (run (GateMirror.forward (Pr ++ (lowPre20 s ++ (lowOld20 s ++ lowPost20 s)))) [] joined).basis 1556 = false := by
    have e : Pr ++ (lowPre20 s ++ (lowOld20 s ++ lowPost20 s)) = tailLead s ++ (sidePop s ++ (tailE0_20 s ++
        (topMake s ++ (chainMid20 s ++ (topPop s ++ (lowPre20 s ++ (lowOld20 s ++ lowPost20 s))))))) := by
      simp only [Pr, List.append_assoc]
    rw [e]; exact low
  obtain ⟨vL, eqL⟩ := Trans150.lowLinkSplice P Pr (lowPre20 s) (lowPost20 s) T
    (Pr ++ (lowPre20 s ++ (lowOld20 s ++ lowPost20 s)))
    (1558 + (lowsP20 s - 2)) (b0P20 s - 1 + (lowsP20 s - 2)) (1558 + (lowsP20 s - 1)) 1556 joined
    vOld prefEq rfl hcleanQ keep3 dist3.1 dist3.2.1 dist3.2.2.1 dist3.2.2.2.1 dist3.2.2.2.2
  have eNew : tailLeadS s ++ restFullT (chainMidS s) (tailE1_20S s) s =
      P ++ (lowPre20 s ++ (lowNew20 s ++ (lowPost20 s ++ T))) := by
    simp only [P, T, restFullT, tailE1_20S, List.append_assoc]
  have validL : CRTBarrel.LeaveSplice.Valid joined (tailLeadS s ++ restFullT (chainMidS s) (tailE1_20S s) s) := by
    rw [eNew]; exact vL
  have endL : run (GateMirror.forward (tailLeadS s ++ restFullT (chainMidS s) (tailE1_20S s) s)) [] joined =
      run (GateMirror.forward (fullAfterRest s)) [] joined := by
    have e2 : tailLeadS s ++ restFull (chainMidS s) s = P ++ (lowPre20 s ++ (lowOld20 s ++ (lowPost20 s ++ T))) := by
      simp only [P, T, restFull, split3, List.append_assoc]
    rw [eNew, ← endEq, e2]; exact eqL
  have restEq : afterRest s = restWithT (tailLeadS s) (chainMidS s) (tailE1_20S s) s := by
    simp only [afterRest, restWithT, tailLeadS, topWire, List.append_assoc, List.cons_append, List.nil_append]
  rw [restEq]
  subst hs
  have pair := afterRestPairG j (tailLeadS (start20 j)) (chainMidS (start20 j)) (tailE1_20S (start20 j)) joined
    validL side' seed' top''
  exact ⟨fun m => (pair.1 m).trans endL, pair.2⟩

private theorem replaceRecordedCenter (oldEntry newEntry oldMiddle newMiddle tail : Program)
    (m : List Bool) (s : State)
    (entryEq : ∀ t u, run oldEntry t u = run newEntry t u)
    (entryCount : measurementCount oldEntry = measurementCount newEntry)
    (middleCount : measurementCount newMiddle = measurementCount oldMiddle)
    (middleEq : let rest := m.drop (measurementCount oldEntry)
      let first := run oldEntry (m.take (measurementCount oldEntry)) s
      run newMiddle rest first = run oldMiddle rest first) :
    run (newEntry ++ (newMiddle ++ tail)) m s = run (oldEntry ++ (oldMiddle ++ tail)) m s := by
  simp only [run_append newEntry _ m s, run_append oldEntry _ m s,
    run_append newMiddle tail, run_append oldMiddle tail, ← entryCount, ← entryEq, run_take]
  rw [middleCount]
  apply congrArg (run tail _)
  simpa only [run_take] using middleEq

attribute [local irreducible] run in
theorem normalizedForwardAny (j : Fin 10) (s : State) (m : List Bool)
    (atJoin : reducedJoinCondition j s m) (tail : Program) :
    run (GateMirror.forward (beforeEntryG2 (start20 j)) ++
      (([.CX (a0P20 (start20 j) - 1) (b0P20 (start20 j) - 1)] ++ beforeJoin (start20 j) ++
        GateMirror.forward (joinCore (start20 j)) ++ [.CX (a0P20 (start20 j) - 1) (b0P20 (start20 j) - 1)]) ++ tail)) m s =
    run (GateMirror.forward (beforeEntry (start20 j)) ++
      ((beforeJoin (start20 j) ++ GateMirror.forward (glueG3_20 (start20 j)) ++
        GateMirror.forward (joinCore (start20 j))) ++ tail)) m s := by
  let start := start20 j
  let a := a0P20 start - 1
  let b := b0P20 start - 1
  let oldEntry := GateMirror.forward (beforeEntry start)
  let newEntry := GateMirror.forward (beforeEntryG2 start)
  let oldGlue := GateMirror.forward (glueG3_20 start)
  let mid := beforeJoin start
  let rows := GateMirror.forward (joinCore start)
  let copy : Program := [.CX a b]
  let rest := m.drop (measurementCount oldEntry)
  let first := run oldEntry (m.take (measurementCount oldEntry)) s
  have countGlue : measurementCount oldGlue = 0 := rfl
  have countCopy : measurementCount copy = 0 := rfl
  have countMiddle :
      measurementCount (copy ++ mid ++ rows ++ copy) = measurementCount (mid ++ oldGlue ++ rows) := by
    simp only [measurementCount_append, countGlue, countCopy, Nat.zero_add, Nat.add_zero]
  obtain ⟨entry, countEntry⟩ := sameEntry j
  obtain ⟨freeP, _, freeQ, _⟩ := companionOff j
  have middleEq :
      run (copy ++ mid ++ rows ++ copy) rest first = run (mid ++ oldGlue ++ rows) rest first := by
    exact moveRecordedXor mid oldGlue rows rest first _ a b (lowDistinct j) freeP freeQ countGlue
      (runOldGlue j _ []) atJoin
  exact replaceRecordedCenter oldEntry newEntry (mid ++ oldGlue ++ rows) (copy ++ mid ++ rows ++ copy)
    tail m s entry countEntry countMiddle middleEq

theorem normalizedLeaveShape (j : Fin 10) :
    normalizedLeave j = GateMirror.forward (beforeEntryG2 (start20 j)) ++
      (([.CX (a0P20 (start20 j) - 1) (b0P20 (start20 j) - 1)] ++ beforeJoin (start20 j) ++
        GateMirror.forward (joinCore (start20 j)) ++ [.CX (a0P20 (start20 j) - 1) (b0P20 (start20 j) - 1)]) ++
        GateMirror.forward (afterRest (start20 j))) := by
  have copyF : GateMirror.forward (copyCompanion (start20 j)) =
      [.CX (a0P20 (start20 j) - 1) (b0P20 (start20 j) - 1)] := rfl
  simpa only [copyF, List.append_assoc] using normalizedLeaveParts j

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.WideSelectorAssembly.originalUnleaveParts
private theorem restoreRecordedCenter (tail middle entry : Program) (tape : List Bool)
    (finished output first initial : State)
    (undoTail : ∀ n, run tail n finished = output)
    (undoMiddle : run middle (tape.drop (measurementCount tail)) output = first)
    (undoEntry : ∀ n, run entry n first = initial) :
    run (tail ++ (middle ++ entry)) tape finished = initial := by
  rw [run_append tail, undoTail, run_append middle, run_take middle, undoMiddle, undoEntry]

attribute [local irreducible] run in
theorem normalizedReturn (j : Fin 10) (initial first finished : State) (tape undoTape : List Bool)
    (value : Bool)
    (undoEntry : let s := start20 j
      ∀ n, run (inverse (beforeEntryG2 s)) n first = initial)
    (undoMiddle : let s := start20 j
      ∀ m n, run (beforeJoinInv s) n (run (beforeJoin s) m first) = first)
    (undoRows : let s := start20 j
      ∀ l m n, run (inverse (joinCore s)) n
        (run (GateMirror.forward (joinCore s)) m (run (beforeJoin s) l first)) =
          run (beforeJoin s) l first)
    (undoTail : let s := start20 j
      let p := beforeJoin s
      let q := GateMirror.forward (joinCore s)
      let b := b0P20 s - 1
      let edge := run p (tape.take (measurementCount p)) first
      let output := run q ((tape.drop (measurementCount p)).take (measurementCount q))
        (xorBit b value edge)
      ∀ n, run (inverse (afterRest s)) n finished = output)
    (atJoin : let s := start20 j
      let p := beforeJoin s
      let q := GateMirror.forward (joinCore s)
      let a := a0P20 s - 1
      let edge := run p (tape.take (measurementCount p)) first
      let joined := run q ((tape.drop (measurementCount p)).take (measurementCount q)) edge
      (first.basis a ^^ joined.basis a) = value) :
    run (normalizedUnleave j) undoTape finished = initial := by
  let s := start20 j
  let a := a0P20 s - 1
  let b := b0P20 s - 1
  let entry := inverse (beforeEntryG2 s)
  let after := inverse (afterRest s)
  let copy : Program := [.CX a b]
  let middle := copy ++ inverse (joinCore s) ++ beforeJoinInv s ++ copy
  have copyR : inverse (copyCompanion (start20 j)) = copy := rfl
  have shape : normalizedUnleave j = after ++ (middle ++ entry) := by
    simpa only [after, middle, entry, copyR, List.append_assoc] using normalizedUnleaveParts j
  obtain ⟨_, freeP, freeQ, freeQInv⟩ := companionOff j
  have undoCenter := undoRecordedXor (beforeJoin s) (GateMirror.forward (joinCore s))
    (beforeJoinInv s) (inverse (joinCore s)) tape (undoTape.drop (measurementCount after))
    first value a b (lowDistinct j) freeQ freeQInv freeP undoMiddle undoRows atJoin
  have undoFirst (n : List Bool) : run entry n first = initial := undoEntry n
  rw [shape]
  exact restoreRecordedCenter after middle entry undoTape finished _ first initial undoTail undoCenter undoFirst

end ECDSAAdd.Entrant.StairPacket.Shadow20.WideSelectorAssembly

namespace ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
open Arithmetic Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket ECDSAAdd.Entrant.StairPacket
open Partial GateMirror Shadow Shadow20 SkywalkNat IntegerHigh
open CRTBarrel.LeaveSplice CRTBarrel.FlagCut CRTBarrel.FlagCut4 CRTBarrel.FlagCut5 CRTBarrel.FlagCut6
open WideSelectorNormalized WideSelectorTransport WideSelectorAssembly
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def AdjustPremises (j : Fin 10) (s : State) : Prop :=
  (∀ q ∈ carries20 j, s.basis q = false) ∧
  regValue (ys20 j) s.basis + 1 < 2 ^ (wpP20 (start20 j) - 1) ∧
  (s.basis (e0P20 (start20 j) + 3) = true → 1 ≤ regValue (ys20 j) s.basis)

attribute [local irreducible] run in
theorem restTrimPair (j : Fin 10) (entered : State)
    (valid : DeadJoin.RawValid entered
      (restBeforeAdjust (start20 j) ++ leaveAdjustCore20 (start20 j)))
    (fit : TrimHigh.selected (start20 j) = true →
      AdjustPremises j (run (GateMirror.forward (restBeforeAdjust (start20 j))) [] entered)) :
    (∀ m, run (GateMirror.forward (restTrim (start20 j))) m entered =
      run (GateMirror.forward (restBeforeAdjust (start20 j) ++ leaveAdjustCore20 (start20 j))) [] entered) ∧
    (∀ m n, run (inverse (restTrim (start20 j))) n
      (run (GateMirror.forward (restTrim (start20 j))) m entered) = entered) := by
  let s := start20 j
  let p := restBeforeAdjust s
  let b := leaveAdjustCore20 s
  have coreOk : DeadJoin.RawValid (run (GateMirror.forward p) [] entered) b := valid.parts.2
  obtain ⟨same, back⟩ := TrimHigh.core_pair j _ coreOk fit
  have raw : DeadJoin.RawValid entered (p ++ (b ++ [])) := by
    simpa only [List.append_nil] using valid
  obtain ⟨fwd, rev⟩ := DeadJoin.raw_replace p b [] _ _ entered raw same back
  have fNil : GateMirror.forward [] = [] := rfl
  have rNil : inverse [] = [] := rfl
  refine ⟨fun m => ?_, ?_⟩
  · have sameDefault := (fwd m).trans (raw.default_run m)
    simpa only [restTrim, forward_app, fNil, List.append_nil] using sameDefault
  · simpa only [restTrim, forward_app, DeadJoin.inverse_append, fNil, rNil,
      List.append_nil, List.nil_append] using rev


attribute [local irreducible] run in
theorem admittedRestTrimPair (j : Fin 10) (initial : State)
    (z : SkywalkNat.State) (g sg : Bool) (h : LeaveCut20.Inputs20 j initial z g sg)
    (stockQuiet : ∀ m, (run (GateMirror.forward (beforeRow20 (start20 j))) m initial).phase = initial.phase) :
    let s := start20 j
    let entered := run (GateMirror.forward (beforeEntry s)) [] initial
    (∀ m, run (GateMirror.forward (restTrim s)) m entered =
      run (GateMirror.forward (restBeforeAdjust s ++ leaveAdjustCore20 s)) [] entered) ∧
    (∀ m n, run (inverse (restTrim s)) n
      (run (GateMirror.forward (restTrim s)) m entered) = entered) := by
  let s := start20 j
  let entered := run (GateMirror.forward (beforeEntry s)) [] initial
  have good : Proper (beforeRow20 s) := (leave20Red_ok j).1
  have full : DeadJoin.RawValid initial (beforeRow20 s) :=
    ⟨good, all_prepared _ _ good stockQuiet, LeaveCut20.TrimAdmission.reducedReady j initial z g sg h⟩
  have split : beforeRow20 s = beforeEntry s ++ (restBeforeAdjust s ++ leaveAdjustCore20 s) := by
    rw [TrimHigh.before_split, oldCoreBoundary, List.append_assoc]
  rw [split] at full
  have fit (chosen : TrimHigh.selected s = true) :
      AdjustPremises j (run (GateMirror.forward (restBeforeAdjust s)) [] entered) := by
    have ready := LeaveCut20.TrimAdmission.widePremises j initial z g sg h (h.shortRoom chosen)
    dsimp only at ready
    rw [oldCoreBoundary, Partial.run_forward_append] at ready
    exact ready
  exact restTrimPair j entered full.parts.2 fit
def leaveBeforeCore20 (s : Nat) : List Gate :=
  fix0P20 s (sbP20 s) ++ leaveFix1_20 s ++ fix2P20 s (sbP20 s) ++ leaveFix3_20 (sbP20 s) ++
  leaveFix4_20 s ++ leaveFix5Move20 s

theorem leaveBefore20_core (s : Nat) : leaveBefore20 s = leaveBeforeCore20 s ++ leaveAdjust20 s := rfl

/-- A wire the adjust segment never writes. -/
def adjustSafe (s q : Nat) : Bool := decide (1043 < q ∧ (q < 1601 ∨ q = e0P20 s + 7))

/-- Selector receiver (20-tick): the selector relation pulls back through the join, avoids the bank words
(the barrel's frame), avoids the adjust targets, and pulls back through the rest of `leaveBefore20` to the
clean wire `e0P20+7`. -/
def sel20Check (j : Fin 10) : Bool :=
  let s := start20 j
  match DI7Affine.pull (fix8P20 s ++ glueG3_20 s ++ fullJoinThroughClear s ++ selPoint s) (sel20Expr s) with
  | none => false
  | some e1 => e1.2.all (fun q => (List.range (liveW20 s)).all (fun i => q != bankW20 s i)) &&
      e1.2.all (adjustSafe s) &&
      decide (DI7Affine.pull (leaveBeforeCore20 s) e1 = some (false, [e0P20 s + 7]))

theorem sel20Check_ok : ∀ j : Fin 10, sel20Check j = true := by
  decide +kernel

/-- Chain top (20-tick): `1557` is clean in front of the innermost store-chain link. -/
def link20Check (j : Fin 10) : Bool :=
  let s := start20 j
  match DI7Affine.pull (fix8P20 s ++ glueG3_20 s ++ fullJoinThroughClear s ++ linkPoint s) (false, [1557]) with
  | none => false
  | some e1 => e1.2.all (fun q => (List.range (liveW20 s)).all (fun i => q != bankW20 s i)) &&
      e1.2.all (adjustSafe s) &&
      decide (DI7Affine.pull (leaveBeforeCore20 s) e1 = some (false, []))

theorem link20Check_ok : ∀ j : Fin 10, link20Check j = true := by
  decide +kernel

attribute [local irreducible] run SkywalkNat.step barrel20 leaveBefore20 leaveAfter20 beforeRow20 afterRow20
  fix0P20 leaveFix1_20 fix2P20 leaveFix3_20 leaveFix4_20 leaveFix5Pre20 leaveFix5Post20 leaveFix5Move20 leaveAdjust20
  firstRows20 headEnd20 headA1_20 headC0_20 headC1_20 tailD0_20 tailD1_20 lowRest20_pub storeHead20 tailE0_20 chainMid20 tailE1_20 pairGM in
theorem leaveP20Red_pair (j : Fin 10) (s : State) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : Inputs20 j s z g0 s0) :
    (∀ m, run (leaveP20Red j) m s = run (leaveP20 j) m s) ∧
    (∀ m n, run (leaveInvP20Red j) n (run (leaveP20Red j) m s) = s) := by
  change (∀ m, run (normalizedLeave j) m s = run (leaveP20 j) m s) ∧
    (∀ m n, run (normalizedUnleave j) n (run (normalizedLeave j) m s) = s)
  let sc := start20 j; let b := sbP20 sc; let top := a0P20 sc + lowsP20 sc - 2
  have hg := geom20_facts j; dsimp only at hg
  have hsc_eq : sc = start20 j := rfl
  have hb_eq : b = sbP20 (start20 j) := rfl
  have ha0 : a0P20 sc = sc + b + 37 := rfl
  have hb0 : b0P20 sc = 787 + b := rfl
  have he0 : e0P20 sc = 1579 + b := rfl
  have htags0 : tagsP20.getD 0 0 = 1581 := rfl
  have hL : lowsP20 sc ≤ 21 := by
    have : ∀ k : Fin 10, lowsP20 (start20 k) ≤ 21 := by decide
    exact this j
  -- 1. Valid for leaveBefore20 and leaveAfter20
  obtain ⟨hbf_ready, hbf_phase, hbf_prep⟩ := leaveBefore20_valid j s z g0 s0 h
  have vBef : Valid s (leaveBefore20 sc) := ⟨(leaveBefore20_ok j).1, hbf_prep, hbf_ready⟩
  let uB := run (GateMirror.forward (leaveBefore20 sc)) [] s
  have hbar := barrel20_mid_rt j s [] z g0 s0 h
  simp only [List.drop_nil] at hbar
  have hbar_def (t : List Bool) : run (barrel20 sc false) t uB = run (barrel20 sc false) [] uB :=
    state_eq_of_phase_basis ((hbar t).2.1.trans (hbar []).2.1.symm) (run_basis_any20 _ t [] uB uB rfl)
  let uA := run (barrel20 sc false) [] uB
  obtain ⟨haf_prep, haf_ready⟩ := leaveAfter20_valid j s [] z g0 s0 h
  simp only [List.drop_nil] at haf_prep haf_ready
  have vAft : Valid uA (leaveAfter20 sc) := ⟨(leaveAfter20_ok j).1, haf_prep, haf_ready⟩
  have haf_clean : (run (GateMirror.forward (afterHead20 sc ++ (lowRest20 sc ++ leaveStoreMapped20 sc))) [] uA).basis 1556 = false := by
    obtain ⟨_, hc⟩ := leaveAfter20_validC j s [] z g0 s0 h
    simp only [List.drop_nil] at hc
    exact hc
  -- 2. Scan facts from inputScan20_result + inputTight22 + inputRow20
  let u := flags20 z g0 s0
  have hflag := recordedFlag20 j s z g0 s0 h.small h.odd h.record h.far h.side
  have hscan := inputScan20_result j s [] _ _ u.1 u.2 h.ready h.fresh
  have htight := inputTight21 b z h.small.1
  have hrow20 := inputRow19 b z h.small.1
  have htb := red20_targets_before j; dsimp only at htb
  have hta := red20_targets_after j; dsimp only at hta
  -- Row 21 companion = sign (for ScanRow21)
  have h21_zero : (run (GateMirror.forward (fix0P20 sc b)) [] s).basis (b + 806) = false := by
    have hbit := (hscan.2.2.1 20 (by decide)).2
    rw [show b0P20 sc - 1 + 20 = b + 806 by unfold b0P20; omega] at hbit
    rw [hbit]; apply Nat.testBit_lt_two_pow
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mpr (lt_of_le_of_lt (Nat.sub_le _ _) hrow20.1)
  have hcomp21 :
      (run (GateMirror.forward (cell21_20 sc b)) [] (run (GateMirror.forward (firstRows20 sc b)) [] s)).basis (b + 806) =
        (run (GateMirror.forward (firstRows20 sc b)) [] s).basis (b + 1584) := by
    rw [fix0P20_scanSplit, run_nil_append, run_nil_append, run_nil_append] at h21_zero
    have hlt := lastTwo20_zero b _ h21_zero
    have ks1 := keeps_of_targets (suffix21_20 sc b) (b + 806)
      (fun g hg' => (of_decide_eq_true (List.all_eq_true.mp htb.1 g hg')).1) []
    have ks2 := keeps_of_targets (suffix21_20 sc b) (b + 1584)
      (fun g hg' => (of_decide_eq_true (List.all_eq_true.mp htb.1 g hg')).2) []
    have kc := keeps_of_targets (cell21_20 sc b) (b + 1584)
      (fun g hg' => of_decide_eq_true (List.all_eq_true.mp htb.2.1 g hg')) []
    exact (ks1 _).symm.trans (hlt.trans ((ks2 _).trans (kc _)))
  have oldPlaced21 : renameProgram (scanPort20 sc b) (GateMirror.forward ScanRow16.oldRow) = GateMirror.forward (cell21_20 sc b) := by
    unfold cell21_20; rfl
  have newPlaced21 : renameProgram (scanPort20 sc b) (GateMirror.forward ScanRow16.newRow) = GateMirror.forward (shortCell20 sc b) := by
    unfold shortCell20; rfl
  have invPlaced21 : renameProgram (scanPort20 sc b) (GateMirror.inverse ScanRow16.newRow) = inverse (shortCell20 sc b) := by
    unfold shortCell20; rfl
  have hphys21 : (run (renameProgram (scanPort20 sc b) (GateMirror.forward ScanRow16.oldRow)) [] (run (GateMirror.forward (firstRows20 sc b)) [] s)).basis (scanPort20 sc b 2) =
      (run (GateMirror.forward (firstRows20 sc b)) [] s).basis (scanPort20 sc b 3) := by
    rw [oldPlaced21]; exact hcomp21
  obtain ⟨hscan21_f, hscan21_r⟩ := ScanRow16.placed_pair (scanPort20 sc b)
    (fun a ha b' hb' e => congrArg Fin.val (scanPort20_inj j ⟨a, Finset.mem_range.mp ha⟩ ⟨b', Finset.mem_range.mp hb'⟩ e))
    (run (GateMirror.forward (firstRows20 sc b)) [] s) hphys21
  rw [oldPlaced21, newPlaced21] at hscan21_f
  rw [oldPlaced21, invPlaced21] at hscan21_r
  -- Row 22 zero after fix0P20 (for beforeC4_20 & afterPartC2_20)
  have h22_zero : (run (GateMirror.forward (fix0P20 sc b)) [] s).basis (sc + b + 57) = false := by
    have hbit := (hscan.2.2.1 21 (by decide)).1
    rw [show a0P20 sc - 1 + 21 = sc + b + 57 by unfold a0P20; omega] at hbit
    rw [hbit]; exact Nat.testBit_eq_false_of_lt htight
  have hv22 :
      let u1 := run (GateMirror.forward (firstRows20 sc b ++ (cell21_20 sc b ++ headEnd20 sc b))) [] s
      u1.basis (sc + b + 57) = (u1.basis (sc + 35) && u1.basis (b + 807)) := by
    have h0 := h22_zero
    rw [fix0P20_split5, show firstRows20 sc b ++ (cell21_20 sc b ++ (headEnd20 sc b ++
        ([.ccx (sc + 35) (b + 807) (sc + b + 57)] ++ (fix0P20 sc b).drop 67))) =
      (firstRows20 sc b ++ (cell21_20 sc b ++ headEnd20 sc b)) ++
        ([.ccx (sc + 35) (b + 807) (sc + b + 57)] ++ (fix0P20 sc b).drop 67) by simp [List.append_assoc],
      run_nil_append, run_nil_append] at h0
    rw [keeps_of_targets _ _ (fun g hg' => of_decide_eq_true (List.all_eq_true.mp htb.2.2.1 g hg'))] at h0
    change (run [.CCX (sc + 35) (b + 807) (sc + b + 57)] [] _).basis _ = false at h0
    exact ccx_basis_false _ _ _ _ h0
  -- Flag implication (side -> far) for beforeC_20 & make_flag
  have imp0 : s.basis (b + 1583) = true → s.basis (b + 1582) = true := by
    rw [show b + 1583 = e0P20 sc + 4 by unfold e0P20; omega,
        show b + 1582 = e0P20 sc + 3 by unfold e0P20; omega, h.side, h.far]
    intro hs'; exact ((Bool.and_eq_true _ _).mp hs').1
  have hpreFlag_eq := red20_preFlag_eq sc
  have imp1 : (run (GateMirror.forward (entryLeave20 sc)) [] s).basis (b + 1583) = true →
      (run (GateMirror.forward (entryLeave20 sc)) [] s).basis (b + 1582) = true := by
    rw [keeps_of_targets _ _ (fun g hg' => (of_decide_eq_true (List.all_eq_true.mp htb.2.2.2.1 g hg')).2),
        keeps_of_targets _ _ (fun g hg' => (of_decide_eq_true (List.all_eq_true.mp htb.2.2.2.1 g hg')).1)]
    exact imp0
  -- Row 0 partner e0P20+6 is 0 before moveRows20 (for beforeC5_20)
  have hpreRow0_eq := red20_preRow0_eq sc
  have hyR : (run (GateMirror.forward (entryLeave20 sc ++ leaveFix3_20 b ++ leaveFix4_20 sc ++ leaveFix5Pre20 sc)) [] s).basis (e0P20 sc + 6) = false :=
    (keeps_of_targets _ _ (fun g hg' => of_decide_eq_true (List.all_eq_true.mp htb.2.2.2.2 g hg')) [] s).trans
      (h.zero _ (by simp [watched20]))
  -- 3. Apply FlagCut4.replace4 to leaveBefore20 -> beforeRow20!
  have vBef4 : Valid s (firstRows20 sc b ++ (cell21_20 sc b ++ (headEnd20 sc b ++
      ([.ccx (sc + 35) (b + 807) (sc + b + 57)] ++ (headA1_20 sc ++
        ([.make (b + 1582) (b + 1583) 1559] ++ (headC0_20 sc ++
          ([.cx (a0P20 sc - 1 + 0) (e0P20 sc + 6), .ccx (tagsP20.getD 0 0) (e0P20 sc + 6) (a0P20 sc - 1 + 0),
            .cx (a0P20 sc - 1 + 0) (e0P20 sc + 6)] ++ headC1_20 sc)))))))) :=
    leaveBefore20_split4 sc ▸ vBef
  have hbef_rep := replace4
    (firstRows20 sc b) (cell21_20 sc b) (headEnd20 sc b) [.ccx (sc + 35) (b + 807) (sc + b + 57)]
    (headA1_20 sc) [.make (b + 1582) (b + 1583) 1559] (headC0_20 sc)
    [.cx (a0P20 sc - 1 + 0) (e0P20 sc + 6), .ccx (tagsP20.getD 0 0) (e0P20 sc + 6) (a0P20 sc - 1 + 0),
     .cx (a0P20 sc - 1 + 0) (e0P20 sc + 6)] (headC1_20 sc)
    (GateMirror.forward (shortCell20 sc b)) (inverse (shortCell20 sc b))
    [GateMirror.erase (sc + 35) (b + 807) (sc + b + 57)] [.CCX (sc + 35) (b + 807) (sc + b + 57)]
    [.CX (b + 1583) 1559] [.CX (b + 1583) 1559]
    [.CCX (tagsP20.getD 0 0) (a0P20 sc - 1) (e0P20 sc + 6), .CX (e0P20 sc + 6) (a0P20 sc - 1)]
    [.CX (e0P20 sc + 6) (a0P20 sc - 1), GateMirror.erase (tagsP20.getD 0 0) (a0P20 sc - 1) (e0P20 sc + 6)]
    s vBef4
    hscan21_f hscan21_r
    (fun t => erase_ccx _ _ _ _ (by unfold Wire; omega) (by unfold Wire; omega) hv22 t)
    (fun t => ccx_twice _ _ _ _ (by unfold Wire; omega) (by unfold Wire; omega) t)
    (fun t => by rw [hpreFlag_eq]; exact ccx_cx _ _ _ _ imp1 t)
    (fun t => by rw [hpreFlag_eq]; exact ccx_cx_back _ _ _ _ (by unfold Wire; omega) imp1 t)
    (fun t => by rw [hpreRow0_eq]; exact swap_make _ _ _ _ (by unfold Wire; omega) (by rw [htags0]; unfold Wire; omega) (by rw [htags0]; unfold Wire; omega) hyR t)
    (fun t => by rw [hpreRow0_eq]; exact swap_make_back _ _ _ _ (by unfold Wire; omega) (by rw [htags0]; unfold Wire; omega) (by rw [htags0]; unfold Wire; omega) hyR t)
  have hbef_fprog := red20_bef_fprog sc
  have hbef_fwd (m : List Bool) : run (GateMirror.forward (beforeRow20 sc)) m s = uB := by
    rw [hbef_fprog, hbef_rep.1 m, ← leaveBefore20_split4 sc]; exact vBef.default_run m
  -- 4. Prepare the 3 invariants for afterRow20 (on uA)
  -- (a) top cell a0P20+21 = 0 after tailD0_20
  have huA_a21 : (run (GateMirror.forward (tailD0_20 sc)) [] uA).basis (a0P20 sc - 1 + 21) = false := by
    have hsp := red20_bef_split_fix0 sc
    rw [keeps_of_targets _ _ (fun g hg' => of_decide_eq_true (List.all_eq_true.mp hta.1 g (List.mem_append_right _ hg')))]
    dsimp only [uA]
    rw [run_preserves_outside _ _ _ _ (barrel20_away j _ (Or.inl rfl))]
    dsimp only [uB]; rw [hsp, run_nil_append, run_nil_append]
    rw [keeps_of_targets _ _ (fun g hg' => (adjust20_targets j g hg').1),
        keeps_of_targets _ _ (fun g hg' => of_decide_eq_true (List.all_eq_true.mp hta.1 g (List.mem_append_left _ hg')))]
    simpa only [show a0P20 sc - 1 + 21 = sc + b + 57 by unfold a0P20; omega] using h22_zero
  have hne21 : a0P20 sc - 1 + 21 ≠ bankW20 sc 21 := by
    have : ∀ k : Fin 10, a0P20 (start20 k) - 1 + 21 ≠ bankW20 (start20 k) 21 := by decide
    exact this j
  -- (b) flag 1559 = e0P20+4 before [.pop (e0+3) (e0+4) 1559]
  have hv1559 :
      let uMid := run (GateMirror.forward (tailD0_20 sc ++ (pairGM false 1624 (a0P20 sc - 1 + 21) (bankW20 sc 21) ++ tailD1_20 sc))) [] uA
      uMid.basis 1559 = uMid.basis (e0P20 sc + 4) := by
    have hbf_flag := red20_bef_split_flag sc
    have vFl : Valid s (entryLeave20 sc ++ ([.make (b + 1582) (b + 1583) 1559] ++
        (([.cx (b + 1582) 1560, .cx 1559 1560] ++ leaveFix4_20 sc ++ leaveFix5Move20 sc) ++ leaveAdjust20 sc))) :=
      hbf_flag ▸ vBef
    have hfresh59 : (run (GateMirror.forward (entryLeave20 sc)) [] s).basis 1559 = false := vFl.parts.2.parts.1.ready.1
    have hmk := make_flag (b + 1582) (b + 1583) 1559 _ hfresh59 (by unfold Wire; omega) imp1
    have hmid_keep (q : Wire) (hq : q = 1559 ∨ q = e0P20 sc + 4) :
        (run (GateMirror.forward (tailD0_20 sc ++ (pairGM false 1624 (a0P20 sc - 1 + 21) (bankW20 sc 21) ++ tailD1_20 sc))) [] uA).basis q =
        (run (GateMirror.forward [.make (b + 1582) (b + 1583) 1559]) [] (run (GateMirror.forward (entryLeave20 sc)) [] s)).basis q := by
      have kA (g : Gate) (hg' : g ∈ tailD0_20 sc ++ (pairGM false 1624 (a0P20 sc - 1 + 21) (bankW20 sc 21) ++ tailD1_20 sc)) :
          GateMirror.target g ≠ q := by
        have hm : g ∈ [Gate.cx (b + 1582) 1560, Gate.cx 1559 1560] ++ leaveFix4_20 sc ++ leaveFix5Move20 sc ++
            tailD0_20 sc ++ pairGM false 1624 (a0P20 sc - 1 + 21) (bankW20 sc 21) ++ tailD1_20 sc := by
          rcases List.mem_append.mp hg' with h1 | h2
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h1))
          · rcases List.mem_append.mp h2 with h2a | h2b
            · exact List.mem_append_left _ (List.mem_append_right _ h2a)
            · exact List.mem_append_right _ h2b
        have ht := of_decide_eq_true (List.all_eq_true.mp hta.2.1 g hm)
        rcases hq with rfl | rfl; exact ht.1; exact ht.2
      have kB (g : Gate) (hg' : g ∈ [.cx (b + 1582) 1560, .cx 1559 1560] ++ leaveFix4_20 sc ++ leaveFix5Move20 sc) :
          GateMirror.target g ≠ q := by
        have hm : g ∈ [Gate.cx (b + 1582) 1560, Gate.cx 1559 1560] ++ leaveFix4_20 sc ++ leaveFix5Move20 sc ++
            tailD0_20 sc ++ pairGM false 1624 (a0P20 sc - 1 + 21) (bankW20 sc 21) ++ tailD1_20 sc :=
          List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hg'))
        have ht := of_decide_eq_true (List.all_eq_true.mp hta.2.1 g hm)
        rcases hq with rfl | rfl; exact ht.1; exact ht.2
      rw [keeps_of_targets _ q kA]
      dsimp only [uA]
      rw [run_preserves_outside _ _ _ q (barrel20_away j q (Or.inr hq))]
      dsimp only [uB]; rw [hbf_flag, run_nil_append, run_nil_append, run_nil_append]
      rw [keeps_of_targets _ q (fun g hg' => by rcases hq with rfl | rfl; exact (adjust20_targets j g hg').2.1; exact (adjust20_targets j g hg').2.2),
          keeps_of_targets _ q kB]
    dsimp only
    rw [hmid_keep 1559 (Or.inl rfl), hmid_keep (e0P20 sc + 4) (Or.inr rfl), show e0P20 sc + 4 = b + 1583 by unfold e0P20; omega]
    exact hmk
  -- (c) carry-in 1558 = true at level-0 make & pop of leaveStoreMapped20
  have h1558_make (t : State) : (run (GateMirror.forward (tailE0_20 sc)) [] t).basis 1558 = true :=
    red20_1558_make j t
  have vAft4 : Valid uA (tailD0_20 sc ++ (pairGM false 1624 (a0P20 sc - 1 + 21) (bankW20 sc 21) ++
      (tailD1_20 sc ++ ([.pop (e0P20 sc + 3) (e0P20 sc + 4) 1559] ++ (tailE0_20 sc ++
        ([.make 1558 top 1559] ++ (chainMid20 sc ++ ([.pop 1558 top 1559] ++ tailE1_20 sc)))))))) :=
    leaveAfter20_split4_red sc hL ▸ vAft
  have h1558_M : (run (GateMirror.forward (tailD0_20 sc ++ (pairGM false 1624 (a0P20 sc - 1 + 21) (bankW20 sc 21) ++
      (tailD1_20 sc ++ ([.pop (e0P20 sc + 3) (e0P20 sc + 4) 1559] ++ tailE0_20 sc))))) [] uA).basis 1558 = true := by
    simp only [run_nil_append]; exact h1558_make _
  have h1558_P : (run (GateMirror.forward (tailD0_20 sc ++ (pairGM false 1624 (a0P20 sc - 1 + 21) (bankW20 sc 21) ++
      (tailD1_20 sc ++ ([.pop (e0P20 sc + 3) (e0P20 sc + 4) 1559] ++ (tailE0_20 sc ++
        ([.make 1558 top 1559] ++ chainMid20 sc))))))) [] uA).basis 1558 = true := by
    simp only [run_nil_append]
    rw [keeps_of_targets _ _ (fun g hg' => chainMid20_targets sc g hg'),
        keeps_of_targets [.make 1558 top 1559] 1558 (fun g hg' => by simp at hg'; subst hg'; simp [GateMirror.target])]
    exact h1558_make _
  have hvPop59 :
      let uP := run (GateMirror.forward (tailD0_20 sc ++ (pairGM false 1624 (a0P20 sc - 1 + 21) (bankW20 sc 21) ++
        (tailD1_20 sc ++ ([.pop (e0P20 sc + 3) (e0P20 sc + 4) 1559] ++ (tailE0_20 sc ++
          ([.make 1558 top 1559] ++ chainMid20 sc))))))) [] uA
      uP.basis 1559 = uP.basis top := by
    have vP : Valid uA ((tailD0_20 sc ++ (pairGM false 1624 (a0P20 sc - 1 + 21) (bankW20 sc 21) ++
        (tailD1_20 sc ++ ([.pop (e0P20 sc + 3) (e0P20 sc + 4) 1559] ++ (tailE0_20 sc ++
          ([.make 1558 top 1559] ++ chainMid20 sc)))))) ++ ([.pop 1558 top 1559] ++ tailE1_20 sc)) := by
      simpa only [List.append_assoc] using vAft4
    have val := vP.parts.2.parts.1.prepared.1
    simp only [GateMirror.ValueOK] at val
    dsimp only; rw [val, h1558_P, Bool.true_and]
  have htop_ne : top ≠ 1559 := by unfold top a0P20; omega
  -- 5. Apply FlagCut4.replace4 to leaveAfter20 -> afterRow20!
  have haft_rep := replace4
    (tailD0_20 sc) (pairGM false 1624 (a0P20 sc - 1 + 21) (bankW20 sc 21))
    (tailD1_20 sc) [.pop (e0P20 sc + 3) (e0P20 sc + 4) 1559]
    (tailE0_20 sc) [.make 1558 top 1559]
    (chainMid20 sc) [.pop 1558 top 1559]
    (tailE1_20 sc)
    [] []
    [.CX (e0P20 sc + 4) 1559] [.CX (e0P20 sc + 4) 1559]
    [.CX top 1559] [.CX top 1559]
    [.CX top 1559] [.CX top 1559]
    uA vAft4
    (fun t => (run_nil_any t _).trans (pair_high_id 1624 _ _ _ hne21 huA_a21).symm)
    (fun t => (run_nil_any t _).trans (pair_high_id 1624 _ _ _ hne21 huA_a21))
    (fun t => erase_cx _ _ _ _ hv1559 t)
    (fun t => erase_cx_back _ _ _ _ (by unfold Wire; omega) hv1559 t)
    (fun t => ccx_cx 1558 top 1559 _ (fun _ => h1558_M) t)
    (fun t => ccx_cx_back 1558 top 1559 _ htop_ne (fun _ => h1558_M) t)
    (fun t => erase_cx 1558 top 1559 _ hvPop59 t)
    (fun t => erase_cx_back 1558 top 1559 _ htop_ne hvPop59 t)
  have haft_fprog := red20_aft_fprog sc
  have haft_rprog := red20_aft_rprog sc
  have haft_fwd (m : List Bool) : run (GateMirror.forward (afterRow20 sc)) m uA =
      run (GateMirror.forward (leaveAfter20 sc)) [] uA := by
    rw [haft_fprog, haft_rep.1 m, ← leaveAfter20_split4_red sc hL]; exact vAft.default_run m
  have haft_rev (n : List Bool) : run (inverse (afterRow20 sc)) n (run (GateMirror.forward (leaveAfter20 sc)) [] uA) = uA := by
    rw [← haft_fwd [], haft_rprog, haft_fprog]; exact haft_rep.2 [] n
  obtain ⟨shortForward, _⟩ :=
    TrimAdmission.reducedBeforePair j s z g0 s0 uB h h.shortRoom hbef_fwd (hbf_phase [])
  -- 6. Compose beforeRow20 + barrel20 + afterRow20
  have hred_eq (m : List Bool) : run (leaveP20BaselineRed j) m s = run (GateMirror.forward (leaveAfter20 sc)) [] uA := by
    unfold leaveP20BaselineRed; simp only [run_append, run_take]
    rw [shortForward, hbar_def, haft_fwd]
  have hold_eq (m : List Bool) : run (leaveP20 j) m s = run (GateMirror.forward (leaveAfter20 sc)) [] uA := by
    unfold leaveP20; simp only [run_append, run_take]
    rw [vBef.default_run, hbar_def, vAft.default_run]
  have joinedInput (m : List Bool) : reducedJoinCondition j s m :=
    admittedReducedJoin j s z g0 s0 h m uB uA shortForward (fun t => vBef.default_run t) hbar_def

  let entered := run (GateMirror.forward (entryLeave20 sc)) [] s
  have fullB : leaveBefore20 sc = entryLeave20 sc ++ fullBeforeRest sc := by
    rw [leaveBefore20_split4 sc, ← red20_preFlag_eq sc]
    simp only [fullBeforeRest, flagBuild, firstRowSwap, Nat.add_zero, List.append_assoc]
  have validB : Valid s (entryLeave20 sc ++ fullBeforeRest sc) := fullB ▸ vBef
  obtain ⟨entryValid, restValid⟩ := validB.parts
  have firstValid : Valid s (fullBeforeEntry sc) := by
    simpa only [fullBeforeEntryIsEntry] using entryValid
  have firstPair := beforeEntryPair j s firstValid hscan21_f hscan21_r hv22
  have firstForward (m : List Bool) : run (GateMirror.forward (beforeEntry sc)) m s = entered :=
    firstPair.1 m
  have restRowZero :
      (run (GateMirror.forward (flagBuild sc ++ headC0_20 sc)) [] entered).basis (e0P20 sc + 6) = false := by
    have shape : entryLeave20 sc ++ (flagBuild sc ++ headC0_20 sc) =
        entryLeave20 sc ++ leaveFix3_20 b ++ leaveFix4_20 sc ++ leaveFix5Pre20 sc := by
      simp only [b, flagBuild, leaveFix3_20, headC0_20, List.append_assoc, List.cons_append, List.nil_append]
    rw [← shape, run_nil_append] at hyR
    exact hyR
  have referenceRest := beforeRestPair j entered restValid imp1 restRowZero
  have stockQuiet (m : List Bool) :
      (run (GateMirror.forward (beforeRow20 (start20 j))) m s).phase = s.phase :=
    (congrArg State.phase (hbef_fwd m)).trans (hbf_phase [])
  have actualRest := admittedRestTrimPair j s z g0 s0 h stockQuiet
  have actualEntry : run (GateMirror.forward (beforeEntry (start20 j))) [] s = entered :=
    firstForward []
  dsimp only at actualRest
  rw [actualEntry] at actualRest
  have restForward (m : List Bool) :
      run (GateMirror.forward (beforeRest sc)) m entered = uB := by
    calc
      _ = run (GateMirror.forward (beforeRestOriginal sc)) [] entered := by
        rw [restTrimParts sc]
        exact actualRest.1 m
      _ = run (GateMirror.forward (fullBeforeRest sc)) [] entered := referenceRest.1 []
      _ = uB := by simp only [uB, fullB, run_nil_append, entered]
  have restReverse (m n : List Bool) :
      run (inverse (beforeRest sc)) n (run (GateMirror.forward (beforeRest sc)) m entered) = entered :=
    actualRest.2 m n

  let edge := run (GateMirror.forward (fix8P20 sc)) [] uA
  let glued := run (GateMirror.forward (glueG3_20 sc)) [] edge
  let joined := run (GateMirror.forward (fullJoinThroughClear sc)) [] glued
  have fullA : leaveAfter20 sc =
    fix8P20 sc ++ (glueG3_20 sc ++ (fullJoinThroughClear sc ++ fullAfterRest sc)) := by
    rw [leaveAfter20_split4_red sc hL]
    simp only [tailD0_20, tailD1_20, fullJoinThroughClear, joinLead, highLast, joinTail, fullAfterRest,
      tailLead, sidePop, topMake, topPop, topWire, top, List.append_assoc]
  have validA : Valid uA (fix8P20 sc ++ (glueG3_20 sc ++ (fullJoinThroughClear sc ++ fullAfterRest sc))) :=
    fullA ▸ vAft
  obtain ⟨fix8Valid, after8Valid⟩ := validA.parts
  obtain ⟨_, afterGlueValid⟩ := after8Valid.parts
  obtain ⟨joinValid, tailValid⟩ := afterGlueValid.parts
  have joinHighZero :
      (run (GateMirror.forward (joinLead sc)) [] glued).basis (a0P20 sc - 1 + 21) = false := by
    simpa only [tailD0_20, joinLead, glued, edge, List.append_assoc, run_nil_append] using huA_a21
  have joinPair := joinCorePair j glued joinValid joinHighZero
  have tailSide :
      let u := run (GateMirror.forward (tailLead sc)) [] joined
      u.basis 1559 = u.basis (e0P20 sc + 4) := by
    simpa only [tailD0_20, tailD1_20, tailLead, fullJoinThroughClear, joinLead, highLast, joinTail,
      joined, glued, edge, List.append_assoc, run_nil_append] using hv1559
  have tailSeed :
      (run (GateMirror.forward (tailLead sc ++ (sidePop sc ++ tailE0_20 sc))) [] joined).basis 1558 = true := by
    simpa only [tailD0_20, tailD1_20, tailLead, sidePop, fullJoinThroughClear, joinLead, highLast, joinTail,
      joined, glued, edge, List.append_assoc, run_nil_append] using h1558_M
  have tailTop :
      let u := run (GateMirror.forward (tailLead sc ++
        (sidePop sc ++ (tailE0_20 sc ++ (topMake sc ++ chainMid20 sc))))) [] joined
      u.basis 1559 = u.basis (topWire sc) := by
    simpa only [tailD0_20, tailD1_20, tailLead, sidePop, topMake, topWire, top, fullJoinThroughClear,
      joinLead, highLast, joinTail, joined, glued, edge, List.append_assoc, run_nil_append] using hvPop59
  have selRel : DI7Affine.eval (sel20Expr sc) (run (GateMirror.forward (selPoint sc)) [] joined).basis = false := by
    have hc := sel20Check_ok j
    unfold sel20Check at hc
    dsimp only at hc
    split at hc
    · exact absurd hc (by simp)
    · rename_i e1 hp
      rw [Bool.and_eq_true, Bool.and_eq_true] at hc
      obtain ⟨⟨quiet, safe⟩, hbefore⟩ := hc
      have hb := of_decide_eq_true hbefore
      have p1 := DI7Affine.pull_sound _ _ _ hp uA
      have p2 := DI7Affine.pull_sound _ _ _ hb s
      have s3 : DI7Affine.eval e1 uB.basis =
          DI7Affine.eval e1 (run (GateMirror.forward (leaveBeforeCore20 sc)) [] s).basis := by
        unfold DI7Affine.eval; congr 1
        apply DI7Affine.parity_congr
        intro q hq
        have hq' : 1043 < q ∧ (q < 1601 ∨ q = e0P20 (start20 j) + 7) :=
          of_decide_eq_true (List.all_eq_true.mp safe q hq)
        show (run (GateMirror.forward (leaveBefore20 (start20 j))) [] s).basis q = _
        rw [leaveBefore20_core, run_nil_append]
        apply keeps_of_targets
        intro g hg eq
        have := adjust20_safe j g hg
        rw [eq] at this
        unfold Wire at *
        omega
      have z : s.basis (e0P20 sc + 7) = false := h.zero _ (by simp [watched20, sc])
      have s1 : run (GateMirror.forward (selPoint sc)) [] joined =
          run (GateMirror.forward (fix8P20 sc ++ glueG3_20 sc ++ fullJoinThroughClear sc ++ selPoint sc)) [] uA := by
        simp only [joined, glued, edge, run_nil_append]
      have s2 : DI7Affine.eval e1 uA.basis = DI7Affine.eval e1 uB.basis := by
        unfold DI7Affine.eval; congr 1
        apply DI7Affine.parity_congr
        intro q hq
        have out : HighBankBarrel.outside (bankW20 sc) (liveW20 sc) q := by
          intro i hi
          have hb := List.all_eq_true.mp (List.all_eq_true.mp quiet q hq) i (List.mem_range.mpr hi)
          simpa using hb
        exact ((hbar []).2.2 q out)
      calc DI7Affine.eval (sel20Expr sc) (run (GateMirror.forward (selPoint sc)) [] joined).basis
          = DI7Affine.eval (sel20Expr sc) (run (GateMirror.forward
              (fix8P20 sc ++ glueG3_20 sc ++ fullJoinThroughClear sc ++ selPoint sc)) [] uA).basis := by rw [s1]
        _ = DI7Affine.eval e1 uA.basis := p1.symm
        _ = DI7Affine.eval e1 uB.basis := s2
        _ = DI7Affine.eval e1 (run (GateMirror.forward (leaveBeforeCore20 sc)) [] s).basis := s3
        _ = DI7Affine.eval (false, [e0P20 sc + 7]) s.basis := p2.symm
        _ = false := by simp [DI7Affine.eval, DI7Affine.parity, z]
  have linkRel : (run (GateMirror.forward (linkPoint sc)) [] joined).basis 1557 = false := by
    have hc := link20Check_ok j
    unfold link20Check at hc
    dsimp only at hc
    split at hc
    · exact absurd hc (by simp)
    · rename_i e1 hp
      rw [Bool.and_eq_true, Bool.and_eq_true] at hc
      obtain ⟨⟨quiet, safe⟩, hbefore⟩ := hc
      have hb := of_decide_eq_true hbefore
      have p1 := DI7Affine.pull_sound _ _ _ hp uA
      have p2 := DI7Affine.pull_sound _ _ _ hb s
      have s3 : DI7Affine.eval e1 uB.basis =
          DI7Affine.eval e1 (run (GateMirror.forward (leaveBeforeCore20 sc)) [] s).basis := by
        unfold DI7Affine.eval; congr 1
        apply DI7Affine.parity_congr
        intro q hq
        have hq' : 1043 < q ∧ (q < 1601 ∨ q = e0P20 (start20 j) + 7) :=
          of_decide_eq_true (List.all_eq_true.mp safe q hq)
        show (run (GateMirror.forward (leaveBefore20 (start20 j))) [] s).basis q = _
        rw [leaveBefore20_core, run_nil_append]
        apply keeps_of_targets
        intro g hg eq
        have := adjust20_safe j g hg
        rw [eq] at this
        unfold Wire at *
        omega
      have s1 : run (GateMirror.forward (linkPoint sc)) [] joined =
          run (GateMirror.forward (fix8P20 sc ++ glueG3_20 sc ++ fullJoinThroughClear sc ++ linkPoint sc)) [] uA := by
        simp only [joined, glued, edge, run_nil_append]
      have s2 : DI7Affine.eval e1 uA.basis = DI7Affine.eval e1 uB.basis := by
        unfold DI7Affine.eval; congr 1
        apply DI7Affine.parity_congr
        intro q hq
        have out : HighBankBarrel.outside (bankW20 sc) (liveW20 sc) q := by
          intro i hi
          have hb := List.all_eq_true.mp (List.all_eq_true.mp quiet q hq) i (List.mem_range.mpr hi)
          simpa using hb
        exact ((hbar []).2.2 q out)
      have chain : DI7Affine.eval (false, [1557]) (run (GateMirror.forward (linkPoint sc)) [] joined).basis = false :=
        calc DI7Affine.eval (false, [1557]) (run (GateMirror.forward (linkPoint sc)) [] joined).basis
            = DI7Affine.eval (false, [1557]) (run (GateMirror.forward
                (fix8P20 sc ++ glueG3_20 sc ++ fullJoinThroughClear sc ++ linkPoint sc)) [] uA).basis := by rw [s1]
          _ = DI7Affine.eval e1 uA.basis := p1.symm
          _ = DI7Affine.eval e1 uB.basis := s2
          _ = DI7Affine.eval e1 (run (GateMirror.forward (leaveBeforeCore20 sc)) [] s).basis := s3
          _ = DI7Affine.eval (false, []) s.basis := p2.symm
          _ = false := rfl
      simpa [DI7Affine.eval, DI7Affine.parity] using chain
  have lowRel : (run (GateMirror.forward (tailLead sc ++ (sidePop sc ++ (tailE0_20 sc ++ (topMake sc ++
      (chainMid20 sc ++ (topPop sc ++ (lowPre20 sc ++ (lowOld20 sc ++ lowPost20 sc))))))))) [] joined).basis 1556 = false := by
    have hsplit : tailE1_20 sc = lowPre20 sc ++ (lowOld20 sc ++ (lowPost20 sc ++ (leaveLowClose20 sc ++ leaveClose20 sc))) :=
      tailE1_20_low_split j
    have eL : fix8P20 sc ++ (glueG3_20 sc ++ (fullJoinThroughClear sc ++ (tailLead sc ++ (sidePop sc ++ (tailE0_20 sc ++
        (topMake sc ++ (chainMid20 sc ++ (topPop sc ++ (lowPre20 sc ++ (lowOld20 sc ++ lowPost20 sc)))))))))) =
        afterHead20 sc ++ (lowRest20 sc ++ leaveStoreMapped20 sc) := by
      have e : (fix8P20 sc ++ (glueG3_20 sc ++ (fullJoinThroughClear sc ++ (tailLead sc ++ (sidePop sc ++ (tailE0_20 sc ++
          (topMake sc ++ (chainMid20 sc ++ (topPop sc ++ (lowPre20 sc ++ (lowOld20 sc ++ lowPost20 sc))))))))))) ++
          (leaveLowClose20 sc ++ leaveClose20 sc) =
          (afterHead20 sc ++ (lowRest20 sc ++ leaveStoreMapped20 sc)) ++ (leaveLowClose20 sc ++ leaveClose20 sc) := by
        have e1 := fullA
        rw [leaveAfter20_split4, fullAfterRest, hsplit] at e1
        simp only [List.append_assoc] at e1 ⊢
        exact e1.symm
      exact List.append_cancel_right e
    have hc := haf_clean
    rw [← eL] at hc
    simpa only [joined, glued, edge, run_nil_append] using hc
  have tailPair := afterRestPair j joined tailValid tailSide tailSeed tailTop selRel linkRel lowRel

  have barrelDefault (t : List Bool) : run (barrel20 sc false) t uB = uA := hbar_def t
  have fix8Default (t : List Bool) : run (GateMirror.forward (fix8P20 sc)) t uA = edge :=
    fix8Valid.default_run t
  have fixedEdge (m : List Bool) : run (beforeJoin sc) m entered = edge := by
    simp only [beforeJoin, run_append, restForward, barrelDefault, fix8Default]
  have undoBarrel (t : List Bool) : run (barrel20 sc true) t uA = uB := (hbar t).1
  have undoBeforeJoin (m n : List Bool) :
      run (beforeJoinInv sc) n (run (beforeJoin sc) m entered) = entered := by
    rw [fixedEdge m]
    simp only [beforeJoinInv, run_append, edge, fix8Valid.undo_run, undoBarrel]
    rw [← restForward []]
    exact restReverse [] _
  have gluedEq : glued = xorBit (b0P20 sc - 1) (glueValue sc edge) edge :=
    runOldGlue j edge []
  obtain ⟨_, _, offJoin, offJoinInv⟩ := companionOff j
  have undoJoin (l m n : List Bool) :
      run (inverse (joinCore sc)) n
        (run (GateMirror.forward (joinCore sc)) m (run (beforeJoin sc) l entered)) =
          run (beforeJoin sc) l entered := by
    rw [fixedEdge l]
    apply undoIndependentOfBit _ _ _ _ _ (glueValue sc edge) _ offJoin offJoinInv
    rw [← gluedEq]
    exact joinPair.2 m n
  have undoEntry (n : List Bool) : run (inverse (beforeEntry sc)) n entered = s := by
    rw [← firstForward []]
    exact firstPair.2 [] n
  have clean1556 : s.basis 1556 = false := h.scratch 1556 (by simp)
  have clean1576 : s.basis 1576 = false := by
    have cl := native_carry20 j _ s h.ready h.top h.top2
    have hlt : ∀ k : Fin 10, (1576 : Nat) < e0P20 (start20 k) := by decide
    exact cl 1576 (by decide) (hlt j)
  have undoEntryG2 (n : List Bool) : run (inverse (beforeEntryG2 sc)) n entered = s := by
    have pair := beforeEntryPairG2 j s firstValid hscan21_f hscan21_r hv22 clean1556 clean1576
    have fwdEq : run (GateMirror.forward (beforeEntryG2 sc)) [] s = entered := by
      rw [← (sameEntry j).1 [] s]
      exact firstForward []
    rw [← fwdEq]
    exact pair [] n

  have endState : run (GateMirror.forward (fullAfterRest sc)) [] joined =
      run (GateMirror.forward (leaveAfter20 sc)) [] uA := by
    simp only [fullA, joined, glued, edge, run_nil_append]
  have glueAny (t : List Bool) : run (GateMirror.forward (glueG3_20 sc)) t edge = glued := by
    rw [← run_take]; rfl
  have oldPrefix (t : List Bool) :
      run (GateMirror.forward (beforeEntry sc) ++ (beforeJoin sc ++ GateMirror.forward (glueG3_20 sc) ++
        GateMirror.forward (joinCore sc))) t s = joined := by
    rw [run_append, firstForward, run_append, run_append, fixedEdge, glueAny]
    exact joinPair.1 _
  have movedForward (m : List Bool) :
      run (normalizedLeave j) m s = run (GateMirror.forward (leaveAfter20 sc)) [] uA := by
    rw [normalizedLeaveShape j, normalizedForwardAny j s m (joinedInput m), ← List.append_assoc, run_append,
      oldPrefix, tailPair.1, endState]
  refine ⟨fun m => (movedForward m).trans (hold_eq m).symm, ?_⟩
  intro m n
  let midTape := m.drop (measurementCount (GateMirror.forward (beforeEntry sc)))
  have undoTail (l : List Bool) :
      run (inverse (afterRest sc)) l (run (normalizedLeave j) m s) = joined := by
    rw [movedForward m, ← endState, ← tailPair.1 []]
    exact tailPair.2 [] l
  let p := beforeJoin sc
  let q := GateMirror.forward (joinCore sc)
  let tp := midTape.take (measurementCount p)
  let tq := (midTape.drop (measurementCount p)).take (measurementCount q)
  have fixedJoin (t : List Bool) : run q t glued = joined := joinPair.1 t
  have reached : run p tp entered = edge := fixedEdge tp
  apply normalizedReturn j s entered (run (normalizedLeave j) m s) midTape n (glueValue sc edge)
    undoEntryG2 undoBeforeJoin undoJoin
  · change ∀ l, run (inverse (afterRest sc)) l (run (normalizedLeave j) m s) =
      run q tq (xorBit (b0P20 sc - 1) (glueValue sc edge) (run p tp entered))
    rw [reached, ← gluedEq, fixedJoin]
    exact undoTail
  · have cut := joinedInput m
    let a := a0P20 sc - 1
    let entry := GateMirror.forward (beforeEntry sc)
    let first := run entry (m.take (measurementCount entry)) s
    let atJoin (u : State) := run p tp u
    let afterJoin (u : State) := run q tq (atJoin u)
    change (first.basis a ^^ (afterJoin first).basis a) = glueValue sc (atJoin first) at cut
    change (entered.basis a ^^ (afterJoin entered).basis a) = glueValue sc edge
    have startEq : first = entered := firstForward _
    have edgeEq : atJoin entered = edge := reached
    simpa only [startEq, edgeEq] using cut

end ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20

-- ===== recut (n1): piece moved from MainW3 (src e346d07999744e96) =====
section
-- ===== recut (n1): moved from MainW3 (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

section
set_option linter.constructorNameAsVariable false

-- ==== assemble.py: piece MainA [1673..] ====
section
section
section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Arithmetic.MappedCompressed

section
section
section
section
namespace ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.PortalAnd
open ECDSAAdd.Entrant.StairPacket.RailPair
open ECDSAAdd.Entrant.StairPacket.Shadow
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
open SkywalkNat IntegerHigh

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem scan150_sites_lt :
    ∀ q ∈ RailPair.sites (LeaveJ7.scanPairs MixedWindow.j7), q < 976 := by
  decide +kernel

end ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
end
end
end
end
end
end
end
end
end
end

-- ===== recut (n1): piece moved from MainW3 (src 38c6c8a3d5e2059d) =====
section
-- ===== recut (n1): moved from MainW3 (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

section
set_option linter.constructorNameAsVariable false

-- ==== assemble.py: piece MainA [1673..] ====
section
section
section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Arithmetic.MappedCompressed

section
section
section
section
namespace ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.PortalAnd
open ECDSAAdd.Entrant.StairPacket.RailPair
open ECDSAAdd.Entrant.StairPacket.Shadow
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
open SkywalkNat IntegerHigh

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

section Forward150
-- (recut) dropped from the next local attribute (DEAD or above Mixed20D): head150Prog full150Prog beforeStore150Prog storeMapped150Prog afterHead150 lowRest150 releaseMaskP150
attribute [local irreducible] run SkywalkNat.step Shadow.far CRTBarrel.barrel GateMirror.forward leave150To20 Shadow7.leaveHeadOps Shadow7.fix0P leaveFix1 leaveStoreMapped150 leaveLowClose150 leaveClose150To20 Companion.restore PortalAnd.latch RailPair.store

theorem stock_full_eq_head150 (s : State) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : LeaveJ7.Admission.Inputs MixedWindow.j7 s z g0 s0) (q : Wire)
    (hq : q ∉ LeaveJ7.smallM MixedWindow.j7) (h7 : q ≠ 1557) (h8 : q ≠ 1558) :
    (run (LeaveJ7.fullProgram MixedWindow.j7) [] s).basis q =
      (run (GateMirror.forward (Shadow7.leaveHeadOps 150)) [] s).basis q := by
  let u := LeaveJ7.Admission.flags z g0 s0
  have hi : MixedWindow.j7.val ≤ 24 := by decide
  have par := LeaveJ7.RecordedParity.result MixedWindow.j7 (by decide) hi s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have mode : LeaveSelector.actualMode (Shadow7.sbP (start MixedWindow.j7)) z =
      LeaveSelector.farMode (s.basis (Shadow7.e0P (start MixedWindow.j7) + 3))
        (s.basis (Shadow7.e0P (start MixedWindow.j7) + 4)) z.u := by
    rw [h.far, h.side]; exact LeaveTraceHistory.flags _ _
  have ev := LeaveJ7.RecordedEvents.result MixedWindow.j7 (by decide) hi s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have gflag := LeaveJ7.RecordedEvents.glueFlag MixedWindow.j7 (by decide) hi s z g0 s0 ⟨h.farSmall, h.endSmall⟩
    h.odd h.record h.far h.side
  have front := LeaveJ7.entry_core MixedWindow.j7 (by decide) hi s [] z u.1 u.2 ⟨h.farSmall, h.endSmall⟩
    h.ready h.fresh h.scratch h.temp
    (Shadow.far (Shadow7.sbP (start MixedWindow.j7)) 15 z ∧
      LeaveShadowRails.farKey (Shadow7.sbP (start MixedWindow.j7)) z = 0)
    (LeaveJ7.glueBound MixedWindow.j7 z u.2 ⟨h.farSmall, h.endSmall⟩) gflag
  have used := LeaveJ7.full_routed MixedWindow.j7 (by decide) hi s [] z u.1 u.2 ⟨h.farSmall, h.endSmall⟩
    h.ready h.fresh h.scratch h.temp h.odd h.room h.clean h.padding h.bank h.zero par mode ev.2 gflag
  have bm1 := LeaveJ7.full_bm1 MixedWindow.j7 (by decide) hi s [] z u.1 u.2 ⟨h.farSmall, h.endSmall⟩
    h.ready h.fresh h.scratch h.temp h.odd h.room h.clean h.padding h.bank h.zero par mode ev.2 gflag
  dsimp only at front used
  rw [List.drop_nil] at used bm1
  have restored := LeaveJ7.routedRestore_result MixedWindow.j7 (by decide) hi z u.2
    (run (GateMirror.forward (LeaveJ7.entryOps (start MixedWindow.j7))) [] s) [] [] ⟨h.farSmall, h.endSmall⟩
    front.2.1 ⟨front.2.2.2.1, front.2.2.2.2.1⟩ used.2.1 bm1 used.2.2.2.1
  dsimp only at restored
  have hhead : run (GateMirror.forward (Shadow7.leaveHeadOps 150)) [] s =
      run (GateMirror.forward (LeaveJ7.bodyOps MixedWindow.j7)) []
        (run (GateMirror.forward (LeaveJ7.entryOps 150)) [] s) := by
    rw [show Shadow7.leaveHeadOps 150 = LeaveJ7.entryOps 150 ++ LeaveJ7.bodyOps MixedWindow.j7 from
        (LeaveJ7.head_eq MixedWindow.j7).symm, forward_app, run_append, run_take, List.drop_nil]
  have r := restored.2.1 q h7 h8 hq
  rw [hhead]
  simp only [LeaveJ7.fullProgram, forward_app, List.append_assoc, run_append, run_take, List.drop_nil,
    List.take_nil] at r ⊢
  rw [show start MixedWindow.j7 = 150 from rfl] at r
  exact r

end Forward150
end ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
end
end
end
end
end
end
end
end
end
end

-- ===== recut (n1): piece moved from MainW3 (src 3162a3f1ad8c5648) =====
section
-- ===== recut (n1): moved from MainW3 (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

section
set_option linter.constructorNameAsVariable false

-- ==== assemble.py: piece MainA [1673..] ====
section
section
section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Arithmetic.MappedCompressed

section
section
section
section
namespace ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.PortalAnd
open ECDSAAdd.Entrant.StairPacket.RailPair
open ECDSAAdd.Entrant.StairPacket.Shadow
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
open SkywalkNat IntegerHigh

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem leaveAfter150_box2 :
    leaveAfter150To20.all (fun g => g.wires.all fun q =>
      decide ((166 ≤ (q : Nat) ∧ (q : Nat) ≤ 180) ∨
        (Shadow7.a0P 150 - 1 ≤ (q : Nat) ∧ (q : Nat) ≤ Shadow7.a0P 150 + 15) ∨
        (Shadow7.b0P 150 - 1 ≤ (q : Nat) ∧ (q : Nat) ≤ bTopP 150) ∨
        (1194 ≤ (q : Nat) ∧ (q : Nat) ≤ 1208) ∨
        (1556 ≤ (q : Nat) ∧ (q : Nat) ≤ 1812))) = true ∧
    leaveAfter150To20.all (fun g => g.wires.all fun q => decide ((q : Nat) + 150 ≤ 2069)) = true := by
  decide +kernel

end ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
end
end
end
end
end
end
end
end
end
end

-- ===== recut (n1): piece moved from MainW3 (src 403129a0307a34ba) =====
section
-- ===== recut (n1): moved from MainW3 (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

section
set_option linter.constructorNameAsVariable false

-- ==== assemble.py: piece MainA [1673..] ====
section
section
section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Arithmetic.MappedCompressed

section
section
section
section
namespace ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.PortalAnd
open ECDSAAdd.Entrant.StairPacket.RailPair
open ECDSAAdd.Entrant.StairPacket.Shadow
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
open SkywalkNat IntegerHigh

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem lowClose150_safe :
    Safe (leaveLowClose150 ++ leaveClose150To20)
      (fun q => q = 1556 ∨ (1559 ≤ q ∧ q ≤ 1562)) (fun _ => False) := by
  have hlc : Safe leaveLowClose150 (fun q => q = 1556 ∨ (1559 ≤ q ∧ q ≤ 1562))
      (fun q => q = 1556 ∨ (1559 ≤ q ∧ q ≤ 1562)) := by
    refine safe_lit ?_ ?_
    · unfold leaveLowClose150
      exact noMake_append (noMake_append (noMake_xsG _) (noMake_map _ _ fun _ _ => rfl))
        (noMake_flatMap _ _ fun _ _ => noMake_cswapG _ _ _)
    · intro g hg
      have hall : leaveLowClose150.all (fun g => decide (¬ (GateMirror.target g = 1556 ∨ (1559 ≤ GateMirror.target g ∧ GateMirror.target g ≤ 1562)))) = true := by
        decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hall g hg)
  have hcl : Safe leaveClose150To20 (fun q => q = 1556 ∨ (1559 ≤ q ∧ q ≤ 1562)) (fun _ => False) := by
    unfold leaveClose150To20 Shadow7.closeFlag
    exact safe_append (safe_drop (Shadow7.noMake_parityG _ _ _ _)) (safe_drop (noMake_swapsG _))
  exact safe_append hlc hcl

end ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
end
end
end
end
end
end
end
end
end
end

-- ===== recut (n1): piece moved from MainW3 (src d62b28110831810b) =====
section
-- ===== recut (n1): moved from MainW3 (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

section
set_option linter.constructorNameAsVariable false

-- ==== assemble.py: piece MainA [1673..] ====
section
section
section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Arithmetic.MappedCompressed

section
section
section
section
namespace ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.PortalAnd
open ECDSAAdd.Entrant.StairPacket.RailPair
open ECDSAAdd.Entrant.StairPacket.Shadow
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
open SkywalkNat IntegerHigh

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

section LeaveRed150Proofs
open CRTBarrel.LeaveSplice CRTBarrel.FlagCut CRTBarrel.FlagCut4 CRTBarrel.FlagCut6

theorem red150_targets :
    ([Gate.make (Shadow7.sbP 150 + 1577) (Shadow7.sbP 150 + 1578) 1559, Gate.cx (Shadow7.sbP 150 + 1577) 1560,
      Gate.cx 1559 1560] ++ leaveFix4 150 (Shadow7.sbP 150) ++ Shadow7.leaveFix5Move 150 (Shadow7.sbP 150) ++
      Shadow7.leaveAdjust 150 ++ Shadow7.leaveBarrel 150 ++ tailD0_150).all
      (fun g => decide (GateMirror.target g ≠ Shadow7.a0P 150 - 1 + 16)) = true ∧
    (LeaveJ7.entryOps 150).all
      (fun g => decide (GateMirror.target g ≠ Shadow7.sbP 150 + 1577 ∧ GateMirror.target g ≠ Shadow7.sbP 150 + 1578)) = true ∧
    ([Gate.cx (Shadow7.sbP 150 + 1577) 1560, Gate.cx 1559 1560] ++ leaveFix4 150 (Shadow7.sbP 150) ++
      Shadow7.leaveFix5Move 150 (Shadow7.sbP 150) ++ Shadow7.leaveAdjust 150 ++ Shadow7.leaveBarrel 150 ++
      tailD0_150 ++ pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++ tailD1_150).all
      (fun g => decide (GateMirror.target g ≠ 1559 ∧ GateMirror.target g ≠ Shadow7.e0P 150 + 4)) = true ∧
    (storeHead150.drop 1).all (fun g => decide (GateMirror.target g ≠ 1558)) = true ∧
    chainMid150.all (fun g => decide (GateMirror.target g ≠ 1558)) = true ∧
    Shadow7.sbP 150 + 1578 = Shadow7.e0P 150 + 4 ∧ Shadow7.sbP 150 + 1577 = Shadow7.e0P 150 + 3 := by
  decide +kernel

end LeaveRed150Proofs
end ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
end
end
end
end
end
end
end
end
end
end

-- ===== recut (n1): piece moved from MainW3 (src ed3501a7452a0c48) =====
section
-- ===== recut (n1): moved from MainW3 (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

section
set_option linter.constructorNameAsVariable false

-- ==== assemble.py: piece MainA [1673..] ====
section
section
section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Arithmetic.MappedCompressed

section
section
section
section
namespace ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.PortalAnd
open ECDSAAdd.Entrant.StairPacket.RailPair
open ECDSAAdd.Entrant.StairPacket.Shadow
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
open SkywalkNat IntegerHigh

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

section LeaveRed150Proofs
open CRTBarrel.LeaveSplice CRTBarrel.FlagCut CRTBarrel.FlagCut4 CRTBarrel.FlagCut6

theorem red150_box2 :
    (CRTBarrel.before 150).all (fun g => g.wires.all fun q =>
      decide ((166 ≤ (q : Nat) ∧ (q : Nat) ≤ 180) ∨
        (Shadow7.a0P 150 - 1 ≤ (q : Nat) ∧ (q : Nat) ≤ Shadow7.a0P 150 + 15) ∨
        (Shadow7.b0P 150 - 1 ≤ (q : Nat) ∧ (q : Nat) ≤ bTopP 150) ∨
        (1194 ≤ (q : Nat) ∧ (q : Nat) ≤ 1208) ∨
        (1556 ≤ (q : Nat) ∧ (q : Nat) ≤ 1812))) = true ∧
    (CRTBarrel.before 150).all (fun g => g.wires.all fun q => decide ((q : Nat) + 150 ≤ 2069)) = true ∧
    afterRow150.all (fun g => g.wires.all fun q =>
      decide ((166 ≤ (q : Nat) ∧ (q : Nat) ≤ 180) ∨
        (Shadow7.a0P 150 - 1 ≤ (q : Nat) ∧ (q : Nat) ≤ Shadow7.a0P 150 + 15) ∨
        (Shadow7.b0P 150 - 1 ≤ (q : Nat) ∧ (q : Nat) ≤ bTopP 150) ∨
        (1194 ≤ (q : Nat) ∧ (q : Nat) ≤ 1208) ∨
        (1556 ≤ (q : Nat) ∧ (q : Nat) ≤ 1812))) = true ∧
    afterRow150.all (fun g => g.wires.all fun q => decide ((q : Nat) + 150 ≤ 2069)) = true := by
  decide +kernel

end LeaveRed150Proofs
end ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
end
end
end
end
end
end
end
end
end
end

-- ===== recut (n1): piece moved from MainW3 (src d5073be4c26bc405) =====
section
-- ===== recut (n1): moved from MainW3 (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

section
set_option linter.constructorNameAsVariable false

-- ==== assemble.py: piece MainA [1673..] ====
section
section
section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Arithmetic.MappedCompressed

section
section
section
section
namespace ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.PortalAnd
open ECDSAAdd.Entrant.StairPacket.RailPair
open ECDSAAdd.Entrant.StairPacket.Shadow
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
open SkywalkNat IntegerHigh

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

section LeaveRed150Proofs
open CRTBarrel.LeaveSplice CRTBarrel.FlagCut CRTBarrel.FlagCut4 CRTBarrel.FlagCut6

theorem red150_aft_fprog :
    let top : Wire := Shadow7.a0P 150 + lows150 - 2
    GateMirror.forward afterRow150 =
      GateMirror.forward tailD0_150 ++ [] ++ GateMirror.forward tailD1S150 ++
      [.CX (Shadow7.e0P 150 + 4) 1559] ++ GateMirror.forward tailE0_150 ++ [.CX top 1559] ++
      GateMirror.forward chainMid150S ++ [.CX top 1559] ++ GateMirror.forward tailE1_150S := by
  simp only [afterRow150, forward_app, fwd_cons, front, List.append_assoc, List.cons_append, List.nil_append,
    List.append_nil]

theorem red150_aft_rprog :
    let top : Wire := Shadow7.a0P 150 + lows150 - 2
    inverse afterRow150 =
      inverse tailE1_150S ++ [.CX top 1559] ++ inverse chainMid150S ++ [.CX top 1559] ++
      inverse tailE0_150 ++ [.CX (Shadow7.e0P 150 + 4) 1559] ++ inverse tailD1S150 ++ [] ++
      inverse tailD0_150 := by
  simp only [afterRow150, inv_app, inv_cons, GateMirror.back, List.append_assoc, List.cons_append, List.nil_append,
    List.append_nil]

end LeaveRed150Proofs
end ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
end
end
end
end
end
end
end
end
end
end

-- ===== recut (n1): piece moved from MainW3 (src 5e236da327f8c46e) =====
section
-- ===== recut (n1): moved from MainW3 (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

section
set_option linter.constructorNameAsVariable false

-- ==== assemble.py: piece MainA [1673..] ====
section
section
section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Arithmetic.MappedCompressed

section
section
section
section
namespace ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Challenge
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.PortalAnd
open ECDSAAdd.Entrant.StairPacket.RailPair
open ECDSAAdd.Entrant.StairPacket.Shadow
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
open SkywalkNat IntegerHigh

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem physicalCells150_eq (s t : State)
    (ha : ∀ i : Fin 15, t.basis (166 + i.val) = s.basis (166 + i.val))
    (hs : ∀ i : Fin 15, t.basis (1194 + i.val) = s.basis (1194 + i.val)) :
    Shadow7.physicalCells MixedWindow.j7 t = Shadow7.physicalCells MixedWindow.j7 s := by
  apply readCells_congr
  intro k _ hk
  have hgeo : windowNet MixedWindow.j7 (IntegerPacket.ports (Shadow7.shape MixedWindow.j7) k).a0 = 166 + k ∧
      windowNet MixedWindow.j7 (IntegerPacket.ports (Shadow7.shape MixedWindow.j7) k).history = 1194 + k := by
    constructor
    · show OB5.sig 164 (150 + k + 16) = 166 + k
      unfold OB5.sig; rw [if_neg (by unfold Wire; omega)]; unfold Wire; omega
    · show OB5.sig 164 (150 + k + 16 + 1028) = 1194 + k
      unfold OB5.sig; rw [if_neg (by unfold Wire; omega)]; unfold Wire; omega
  unfold IntegerPacket.cell mappedBasis
  rw [hgeo.1, hgeo.2, ha ⟨k, by omega⟩, hs ⟨k, by omega⟩]

theorem archive150_flag_ports :
    Archive150.rawPorts 20 = e0P20 165 + 6 ∧
    Archive150.rawPorts 21 = e0P20 165 + 7 ∧
    Archive150.rawPorts 22 = e0P20 165 + 8 := by
  decide +kernel

end ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
end
end
end
end
end
end
end
end
end
end

-- ===== recut (n1): piece moved from MainW3 (src cf1e3f212eca42b6) =====
section
-- ===== recut (n1): moved from MainW3 (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

section
set_option linter.constructorNameAsVariable false

-- ==== assemble.py: piece MainA [1673..] ====
section
section
section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Arithmetic.MappedCompressed

section
section
section
section
namespace ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Challenge
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.PortalAnd
open ECDSAAdd.Entrant.StairPacket.RailPair
open ECDSAAdd.Entrant.StairPacket.Shadow
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
open SkywalkNat IntegerHigh

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem row150_free_vals :
    (LeaveJ7.row MixedWindow.j7 ⟨10, by decide⟩).free = 364 ∧
    (LeaveJ7.row MixedWindow.j7 ⟨11, by decide⟩).free = 365 ∧
    (∀ k : Fin 5, (LeaveJ7.row MixedWindow.j7 ⟨12 + k.val, by omega⟩).free = Shadow7.a0P 150 + 11 + k.val) := by
  have ha0 : Shadow7.a0P 150 = 355 := by decide
  have hlows : Shadow7.lowsP 150 = 10 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [LeaveJ7.row_free, if_neg (by decide), show start MixedWindow.j7 = 150 from rfl, ha0]
  · rw [LeaveJ7.row_free, if_neg (by decide), show start MixedWindow.j7 = 150 from rfl, ha0]
  · intro k; rw [LeaveJ7.row_free, if_neg (by rw [show start MixedWindow.j7 = 150 from rfl, hlows]; omega),
      show start MixedWindow.j7 = 150 from rfl, ha0]; simp only [Wire] at *; omega

end ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
end
end
end
end
end
end
end
end
end
end

-- ===== recut (n1): piece moved from MainW3 (src 94f8f37308242718) =====
section
-- ===== recut (n1): moved from MainW3 (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

section
set_option linter.constructorNameAsVariable false

-- ==== assemble.py: piece MainA [1673..] ====
section
section
section
section
section
section
namespace ECDSAAdd.Entrant.StairPacket.Shadow15End.LeaveCut15E
open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.Shadow
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairPacket.ArchivePortAction
open ECDSAAdd.Entrant.StairPacket.Shadow15End
open ECDSAAdd.Entrant.StairPacket.Shadow15End.NativeJ15E
open ECDSAAdd.Entrant.StairPacket.Shadow20.WideReference20
open SkywalkNat IntegerHigh

set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem pool_origin15E {s prevLen x p : Nat} (hprev : prevLen ≤ s)
    (limit : s + 15 ≤ 512) (good : Bounds x p) (raw history : State) (dom : Domain s x p raw)
    (q : Nat) (hq1 : s + 15 + 16 ≤ q) (hq2 : q < 1044)
    (rel : q ∈ (W.compactSkywalkSignPoolA base (s + 15)).released ∨
           q ∈ (W.compactSkywalkSignPoolB base (s + 15)).released) :
    (Shadow20.WideReference20.origin s prevLen 15 raw history).basis q = false := by
  have ident : OB5.sig (s + 14) q = q := by unfold OB5.sig; rw [if_neg (by unfold Wire; omega)]
  have clear : q ∉ Shadow20.WideReference20.sites s prevLen 15 := by
    intro hit; have old := (Shadow20.WideReference20.mem_sites (by omega) q).mp hit
    rw [show s + 15 - 1 = s + 14 by omega, ident] at old
    obtain ⟨r, _, lt, h | h⟩ := Shadow20.WideReference20.old_cell old <;> omega
  rw [Shadow20.WideReference20.outside s prevLen 15 raw history q clear, show s + 15 - 1 = s + 14 by omega, ident]
  obtain ⟨ref, coh, valid⟩ := dom
  have stepCoh := coherent_span s 15 limit raw ref coh []
  have stepVal := full_span s 15 x p limit good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime ref [] valid
  have notE : ¬ Earlier (s + 15) q := by rintro ⟨r, hr, h | h⟩ <;> simp only [base, Wire] at * <;> omega
  rw [stepCoh.2 q notE]; rcases rel with rA | rB; exact stepVal.2.1 q rA; exact stepVal.2.2 q rB

theorem band_origin15E {s prevLen x p : Nat} (hprev : prevLen ≤ s)
    (limit : s + 15 ≤ 512) (good : Bounds x p) (raw history : State) (dom : Domain s x p raw)
    (q : Nat) (low : 1301 ≤ q) (high : q ≤ 1044 + (s + 14)) :
    (Shadow20.WideReference20.origin s prevLen 15 raw history).basis q = false := by
  have map : OB5.sig (s + 14) q = (3113 - q : Nat) := by unfold OB5.sig; rw [if_pos (by unfold Wire; omega)]
  have clear : q ∉ Shadow20.WideReference20.sites s prevLen 15 := by
    intro hit; have old := (Shadow20.WideReference20.mem_sites (by omega) q).mp hit
    rw [show s + 15 - 1 = s + 14 by omega, map] at old
    obtain ⟨r, _, lt, h | h⟩ := Shadow20.WideReference20.old_cell old <;> omega
  rw [Shadow20.WideReference20.outside s prevLen 15 raw history q clear, show s + 15 - 1 = s + 14 by omega, map]
  exact full_carry s 15 x p limit good raw dom [] _ (by omega) (by omega)

end ECDSAAdd.Entrant.StairPacket.Shadow15End.LeaveCut15E
end
end
end
end
end
end
end
end
end

-- ===== recut (n1): piece moved from MainW3 (src fc995c27af00e7bc) =====
section
-- ===== recut (n1): moved from MainW3 (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

section
set_option linter.constructorNameAsVariable false

-- ==== assemble.py: piece MainA [1673..] ====
section
section
section
section
section
section
namespace ECDSAAdd.Entrant.StairPacket.Shadow20.MixedChain425
open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Secp256k1
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.ArchivePortAction
open ECDSAAdd.Entrant.StairPacket.ArchiveStockRows
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairPacket.StockWindowTicket
open ECDSAAdd.Entrant.StairPacket.WindowFold
open ECDSAAdd.Entrant.StairPacket.WindowChain
-- (recut) dropped: open ECDSAAdd.Entrant.StairPacket.StockCanonicalRow (no declaration at/below Mixed20D)
open ECDSAAdd.Entrant.StairPacket.StockWindowW7
-- (recut) dropped: open ECDSAAdd.Entrant.StairPacket.StockStrongChain (no declaration at/below Mixed20D)
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow20.NativeJ20
open ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
open ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
open ECDSAAdd.Entrant.StairPacket.Shadow15End
open ECDSAAdd.Entrant.StairPacket.Shadow15End.NativeJ15E
open ECDSAAdd.Entrant.StairPacket.Shadow15End.LeaveCut15E
-- (recut) dropped: open ECDSAAdd.Entrant.StairPacket.Shadow15End.EnterJ15E (enterP15E enterInvP15E) (DEAD or above Mixed20D)
open SkywalkRails

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

-- (recut) dropped from the next local attribute (DEAD or above Mixed20D): leaveInvP20 enterP15E enterInvP15E routed15E unrouted15E TickCut15E.unrouted15EHigh leaveP15E leaveInvP15E archiveLoadP15E archiveRestoreP15E ParkEndpoint425.parkP425 ParkEndpoint425.parkInvP425 EndOrient425.physP EndTick425.physP EndTick425.physQ
attribute [local irreducible] run Shadow7.portalP Shadow7.portalInvP Shadow7.parkP Shadow7.parkInvP Shadow7.enterP Shadow7.enterInvP Shadow7.routed Shadow7.unrouted Shadow7.archiveLoadP Shadow7.archiveRestoreP Shadow7.exitLoadP Shadow7.exitRestoreP CRTBarrel.leave CRTBarrel.unleave leave150To20 leaveInv150To20 leave150To20Red leaveInv150To20Red enterP20 enterInvP20 routed20 unrouted20 TickCut.Wide.unroutedHigh leaveP20 leaveP20Red leaveInvP20Red archiveLoadP20 archiveRestoreP20 archiveLoad150To20 archiveRestore150To20 Rolling1588.packAtTick Rolling1588.unpackAtTick

theorem keep_cells_15 (i k : Fin 26) (hk : k.val = i.val + 1) (h1 : 1 ≤ k.val) (h24 : k.val ≤ 24)
    (d : Bool) (t : Nat) (ht0 : 60 ≤ t) (ht1 : t + 15 ≤ start k) (q : Wire) (hq : q ∈ cellsRestoreP t)
    (s : State) (m : List Bool) :
    (run (MixedWindow.block15F d i k).flatten m s).basis q = s.basis q := by
  have c := StockWindowW7.cells_rangeG t (by simp only [start] at ht1; omega) q hq
  have w1 : 45 ≤ start k := by simp only [start]; omega
  have w2 : start k ≤ 405 := by simp only [start]; omega
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, ew, ew', ee, ee', et, et', ea, eb, el, r20, r21⟩ := Shadow7.rail_win w1 w2
  have pk : NativeJ7.prev k = i := Fin.ext (by simp only [NativeJ7.prev]; omega)
  have hfl : (MixedWindow.block15F d i k).flatten = NativeJ7.nextWindow k d ++ CRTBarrel.leave k := by
    rw [← pk]; simp only [MixedWindow.block15F, MixedWindow.packW, NativeJ7.nextWindow, NativeJ7.window,
      Shadow7.body, NativeJ7.withArchive, NativeJ7.program, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc]
  rw [hfl, run_append, run_take]
  rw [CRTWindow.leave_keeps k (by omega) (by omega) q (by unfold Shadow7.leaveBox2; simp only [Wire] at *; omega)]
  simp only [NativeJ7.nextWindow, NativeJ7.window, run_append, run_take]
  have native : ¬ Shadow7.MayTouch k (windowNet k q) := by
    have mid : (Shadow7.shape k).mid = Shadow7.sbP (start k) + 15 := rfl
    rcases c with c | c | c
    · rw [show windowNet k q = q from NativeJ7.sig_kept _ _ (by omega) (by omega)]
      unfold Shadow7.MayTouch; rw [mid]; simp only [Wire] at *; omega
    · rw [show windowNet k q = q from NativeJ7.sig_kept _ _ (by omega) (by omega)]
      unfold Shadow7.MayTouch; rw [mid]; simp only [Wire] at *; omega
    · rw [show windowNet k q = 3113 - q from NativeJ7.sig_moved _ _ (Or.inr ⟨by omega, c.2.2⟩)]
      unfold Shadow7.MayTouch; rw [mid]; simp only [Wire] at *; omega
  have port : q ∉ EnterJ7.ports k := fun hm => by have r := EnterJ7.portsRegion k hm; simp only [Wire] at *; omega
  have admin : q ∉ NativeJ7.support k ++ ArchiveJ7.rawPortsList (NativeJ7.prev k) := by
    rw [List.mem_append, ArchiveJ7.raw_split]; rintro (mem | mem)
    · simp only [NativeJ7.support, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false] at mem
      obtain ⟨v, ⟨v1, v2⟩, e | e⟩ := mem
      · rw [NativeJ7.sig_kept _ _ (by simp only [base, Wire] at *; omega) (by simp only [base, Wire] at *; omega)] at e
        simp only [base, Wire] at *; omega
      · by_cases mv : 1301 ≤ 1044 + v
        · rw [NativeJ7.sig_moved _ _ (Or.inl ⟨by simp only [base, Wire] at *; omega, by simp only [base, Wire] at *; omega⟩)] at e
          simp only [base, Wire] at *; omega
        · rw [NativeJ7.sig_kept _ _ (by simp only [base, Wire] at *; omega) (by simp only [base, Wire] at *; omega)] at e
          simp only [base, Wire] at *; omega
    · rw [List.mem_append] at mem; rcases mem with mem | mem
      · rw [ArchiveJ7.rawHead, cellsLoadP, List.mem_append] at mem
        have hs : start (NativeJ7.prev k) + 15 = start k := by simp only [NativeJ7.prev, start]; omega
        rcases mem with mem | mem
        · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at mem
          obtain ⟨v, hv, e | e⟩ := mem
          · rw [hs] at e; simp only [Wire] at *; omega
          · rw [hs] at e
            by_cases mv : 1301 ≤ start k + 1034 + v
            · rw [NativeJ7.sig_moved _ _ (Or.inl ⟨mv, by omega⟩)] at e; simp only [Wire] at *; omega
            · rw [NativeJ7.sig_kept _ _ (by omega) (by omega)] at e; simp only [Wire] at *; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false, hs] at mem
          rcases mem with rfl | rfl | rfl <;> (simp only [Shadow7.e0P, Wire] at *; omega)
      · obtain ⟨v, hv, eq⟩ := List.mem_map.mp mem; have hv' := List.mem_range.mp hv
        have hs : start (NativeJ7.prev k) + 15 = start k := by simp only [NativeJ7.prev, start]; omega
        rw [hs] at eq; have qv : (q : Nat) = Shadow7.scratchS (start k) v := eq.symm
        rcases Shadow7.scratchS_cases (start k) v (by omega) hv' with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
          (simp only [Wire] at *; omega)
  exact Shadow7.ext_head (Shadow7.enterP k) k (NativeJ7.withArchive k d) _ s _ _ q native
    (EnterJ7.notWire k port) admin (NativeJ7.admin_cover k (by omega) h24 d)

end ECDSAAdd.Entrant.StairPacket.Shadow20.MixedChain425
end
end
end
end
end
end
end
end
end

-- ===== recut (n1): piece moved from MainW3 (src dfb570ded47497ae) =====
section
-- ===== recut (n1): moved from MainW3 (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

section
set_option linter.constructorNameAsVariable false

-- ==== assemble.py: piece MainA [1673..] ====
section
section
section
section
section
section
namespace ECDSAAdd.Entrant.StairPacket.Shadow20.MixedChain425
open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Secp256k1
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.ArchivePortAction
open ECDSAAdd.Entrant.StairPacket.ArchiveStockRows
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairPacket.StockWindowTicket
open ECDSAAdd.Entrant.StairPacket.WindowFold
open ECDSAAdd.Entrant.StairPacket.WindowChain
-- (recut) dropped: open ECDSAAdd.Entrant.StairPacket.StockCanonicalRow (no declaration at/below Mixed20D)
open ECDSAAdd.Entrant.StairPacket.StockWindowW7
-- (recut) dropped: open ECDSAAdd.Entrant.StairPacket.StockStrongChain (no declaration at/below Mixed20D)
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow20.NativeJ20
open ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
open ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
open ECDSAAdd.Entrant.StairPacket.Shadow15End
open ECDSAAdd.Entrant.StairPacket.Shadow15End.NativeJ15E
open ECDSAAdd.Entrant.StairPacket.Shadow15End.LeaveCut15E
-- (recut) dropped: open ECDSAAdd.Entrant.StairPacket.Shadow15End.EnterJ15E (enterP15E enterInvP15E) (DEAD or above Mixed20D)
open SkywalkRails

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

-- (recut) dropped from the next local attribute (DEAD or above Mixed20D): leaveInvP20 enterP15E enterInvP15E routed15E unrouted15E TickCut15E.unrouted15EHigh leaveP15E leaveInvP15E archiveLoadP15E archiveRestoreP15E ParkEndpoint425.parkP425 ParkEndpoint425.parkInvP425 EndOrient425.physP EndTick425.physP EndTick425.physQ
attribute [local irreducible] run Shadow7.portalP Shadow7.portalInvP Shadow7.parkP Shadow7.parkInvP Shadow7.enterP Shadow7.enterInvP Shadow7.routed Shadow7.unrouted Shadow7.archiveLoadP Shadow7.archiveRestoreP Shadow7.exitLoadP Shadow7.exitRestoreP CRTBarrel.leave CRTBarrel.unleave leave150To20 leaveInv150To20 leave150To20Red leaveInv150To20Red enterP20 enterInvP20 routed20 unrouted20 TickCut.Wide.unroutedHigh leaveP20 leaveP20Red leaveInvP20Red archiveLoadP20 archiveRestoreP20 archiveLoad150To20 archiveRestore150To20 Rolling1588.packAtTick Rolling1588.unpackAtTick

theorem keep_leave20Red (j : Fin 10) (t : Nat) (ht0 : 60 ≤ t) (ht1 : t ≤ start20 j) (q : Wire) (hq : q ∈ cellsRestoreP t)
    (s : State) (m : List Bool) :
    (run (leaveP20Red j) m s).basis q = s.basis q := by
  have hg := geom20_facts j
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  have c := StockWindowW7.cells_rangeG t (by omega) q hq
  rcases c with c | c | c
  · exact leaveP20Red_keeps j q (by unfold leaveBox20 a0P20 b0P20; simp only [Wire] at *; omega) m s
  · exact leaveP20Red_keeps j q (by unfold leaveBox20 a0P20 b0P20; simp only [Wire] at *; omega) m s
  · exact leaveP20Red_keeps_mirror j q (by simp only [Wire] at *; omega) m s

theorem keep_cells_20 (j : Fin 10) (d : Bool) (t : Nat) (ht0 : 60 ≤ t)
    (ht1 : t + prevLen20 j ≤ start20 j) (q : Wire) (hq : q ∈ cellsRestoreP t)
    (s : State) (m : List Bool) :
    (run (nextWindow20 j d ++ leaveP20Red j) m s).basis q = s.basis q := by
  have hg := geom20_facts j
  have hpl : 15 ≤ prevLen20 j ∧ prevLen20 j ≤ 20 := by unfold prevLen20; split_ifs <;> omega
  have c := StockWindowW7.cells_rangeG t (by omega) q hq
  rw [run_append, run_take, keep_leave20Red j t ht0 (by omega) q hq]
  simp only [nextWindow20, window20, run_append, run_take]
  have native : ¬ MayTouch20 j (windowNet20 j q) := by
    have mid : (shape20 j).mid = sbP20 (start20 j) + 20 := rfl
    rcases c with c | c | c
    · rw [show windowNet20 j q = q from NativeJ7.sig_kept _ _ (by omega) (by omega)]
      unfold MayTouch20; rw [mid]; simp only [Wire] at *; omega
    · rw [show windowNet20 j q = q from NativeJ7.sig_kept _ _ (by omega) (by omega)]
      unfold MayTouch20; rw [mid]; simp only [Wire] at *; omega
    · rw [show windowNet20 j q = 3113 - q from NativeJ7.sig_moved _ _ (Or.inr ⟨by omega, c.2.2⟩)]
      unfold MayTouch20; rw [mid]; simp only [Wire] at *; omega
  have port : q ∉ EnterJ20.ports j := fun hm => by
    have r := EnterJ20.portsRegion j hm
    have hsum : ∀ m : Fin 10, e0P20 (start20 m) + start20 m ≤ 2045 := by decide +kernel
    have := hsum j; simp only [EnterJ20.h20, e0P20, Wire] at *; omega
  have admin : q ∉ support20 j ++ prevRawPortsList20 j := by
    rw [List.mem_append, prevRaw_split, List.mem_append]
    rintro (mem | mem | mem)
    · simp only [support20, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false] at mem
      obtain ⟨v, ⟨v1, v2⟩, e | e⟩ := mem
      · have hv : start20 j - prevLen20 j ≤ v ∧ v < start20 j := by
          unfold prevLen20 at *; split_ifs at v1 v2 ⊢ <;> (try simp only [start20] at *) <;> omega
        rw [NativeJ7.sig_kept _ _ (by simp only [base, Wire] at *; omega) (by simp only [base, Wire] at *; omega)] at e
        simp only [base, Wire] at *; omega
      · have hv : start20 j - prevLen20 j ≤ v ∧ v < start20 j := by
          unfold prevLen20 at *; split_ifs at v1 v2 ⊢ <;> (try simp only [start20] at *) <;> omega
        by_cases mv : 1301 ≤ 1044 + v
        · rw [NativeJ7.sig_moved _ _ (Or.inl ⟨by simp only [base, Wire] at *; omega, by simp only [base, Wire] at *; omega⟩)] at e
          simp only [base, Wire] at *; omega
        · rw [NativeJ7.sig_kept _ _ (by simp only [base, Wire] at *; omega) (by simp only [base, Wire] at *; omega)] at e
          simp only [base, Wire] at *; omega
    · have hhead : prevRawHead20 j = cellsLoadP (start20 j) ++ [e0P20 (start20 j) + 6, e0P20 (start20 j) + 7, e0P20 (start20 j) + 8] := by
        unfold prevRawHead20; split_ifs with h0
        · simp only [Archive150.rawHead, Archive150.flagBase, show start20 j = 165 by simp [start20, h0]]
        · simp only [ArchiveJ20.rawHead, ArchiveJ20.endTick, ArchiveJ20.flagBase]
          have hpv : (prev20 j).val = j.val - 1 := rfl
          have he : start20 (prev20 j) + 20 = start20 j := by unfold start20; rw [hpv]; omega
          have hn : nextE0_20 (start20 (prev20 j)) = e0P20 (start20 j) := by unfold nextE0_20; rw [he, if_pos (by omega)]
          rw [he, hn]
      rw [hhead, cellsLoadP, List.mem_append] at mem
      rcases mem with mem | mem
      · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at mem
        obtain ⟨v, hv, e | e⟩ := mem
        · simp only [Wire] at *; omega
        · by_cases mv : 1301 ≤ start20 j + 1034 + v
          · rw [NativeJ7.sig_moved _ _ (Or.inl ⟨mv, by omega⟩)] at e; simp only [Wire] at *; omega
          · rw [NativeJ7.sig_kept _ _ (by omega) (by omega)] at e; simp only [Wire] at *; omega
      · have hsum : ∀ m : Fin 10, e0P20 (start20 m) + start20 m ≤ 2045 := by decide +kernel
        have := hsum j; simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl <;> (simp only [Wire] at *; omega)
    · have sb : 1556 ≤ (q : Nat) ∧ (q : Nat) < 1700 := by
        unfold prevScratch20 at mem; split_ifs at mem with h0
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp mem; rw [List.mem_range] at hv
          unfold archScratch150; split_ifs <;> (unfold Wire; omega)
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp mem; rw [List.mem_range] at hv
          unfold archScratch20; dsimp only; split_ifs <;> (unfold Wire; omega)
      simp only [Wire] at *; omega
  exact ext_head20 (enterP20 j) j (withArchive20 j d) _ s _ _ q native (EnterJ20.notWire j port) admin (admin_cover20 j d)

end ECDSAAdd.Entrant.StairPacket.Shadow20.MixedChain425
end
end
end
end
end
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 4a867bea2c0947fa) =====
section
-- ===== recut (n1): moved from Q18A (20 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodec
open ECDSAAdd Challenge

abbrev ProgramValid (p : Program) : Prop := ∀ i ∈ p, Challenge.instructionValid i

theorem programValid_append {p q : Program} :
    ProgramValid (p ++ q) ↔ ProgramValid p ∧ ProgramValid q := by
  simp only [ProgramValid, List.mem_append, or_imp, forall_and]

structure Layout where
  S : Nat → Wire
  D : Nat → Wire
  A : Nat → Wire
  C : Nat → Wire

def reg (f : Nat → Wire) (n : Nat) : List Wire :=
  (List.range n).map f

def railSegment (f : Nat → Wire) (j n : Nat) : List Wire :=
  (List.range' j n).map f

def regValue : List Wire → BasisState → Nat
  | [], _ => 0
  | q :: qs, b => (b q).toNat + 2 * regValue qs b

def carryBit (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)
def sumBit (a b c : Bool) : Bool := a ^^ b ^^ c

def bitWidth (B : Nat) : Nat :=
  if B ≤ 1 then 1 else Nat.log2 (B - 1) + 1

def bitLen (n : Nat) : Nat :=
  if n = 0 then 0 else Nat.log2 n + 1

@[simp] theorem railSegment_zero (f : Nat → Wire) (j : Nat) :
    railSegment f j 0 = [] := rfl

@[simp] theorem railSegment_succ (f : Nat → Wire) (j n : Nat) :
    railSegment f j (n + 1) = f j :: railSegment f (j + 1) n := by
  simp [railSegment, List.range'_succ]

theorem reg_eq_railSegment (f : Nat → Wire) (n : Nat) :
    reg f n = railSegment f 0 n := by
  simp [reg, railSegment, List.range_eq_range']

@[simp] theorem railSegment_length (f : Nat → Wire) (j n : Nat) :
    (railSegment f j n).length = n := by
  simp [railSegment]

@[simp] theorem reg_length (f : Nat → Wire) (n : Nat) :
    (reg f n).length = n := by
  simp [reg]

theorem regValue_cons (q : Wire) (qs : List Wire) (b : BasisState) :
    regValue (q :: qs) b = (b q).toNat + 2 * regValue qs b := rfl

theorem regValue_congr (qs : List Wire) {b₁ b₂ : BasisState}
    (h : ∀ q ∈ qs, b₁ q = b₂ q) : regValue qs b₁ = regValue qs b₂ := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [regValue, h q List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem regValue_lt (qs : List Wire) (b : BasisState) :
    regValue qs b < 2 ^ qs.length := by
  induction qs with
  | nil => simp [regValue]
  | cons q qs ih =>
    simp only [regValue, List.length_cons, Nat.pow_succ]
    cases b q <;> simp <;> omega

theorem regValue_append (xs ys : List Wire) (b : BasisState) :
    regValue (xs ++ ys) b = regValue xs b + 2 ^ xs.length * regValue ys b := by
  induction xs with
  | nil => simp [regValue]
  | cons x xs ih =>
    simp only [List.cons_append, regValue, List.length_cons, ih]
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ xs.length) 2, Nat.mul_assoc]
    omega

theorem railSegment_append (f : Nat → Wire) (j a b : Nat) :
    railSegment f j (a + b) = railSegment f j a ++ railSegment f (j + a) b := by
  unfold railSegment
  rw [← List.map_append]
  congr 1
  rw [show j + a = j + 1 * a by omega, List.range'_append]

end ECDSAAdd.Entrant.W4_ShadowCodec
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src ac007db443d91fba) =====
section
-- ===== recut (n1): moved from Q18A (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodec
open ECDSAAdd Challenge

theorem nodup_of_subcount {α : Type} [BEq α] [LawfulBEq α]
    (xs ys : List α) (hn : xs.Nodup)
    (hsub : ∀ q, ys.count q ≤ xs.count q) : ys.Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro q
  exact (hsub q).trans (List.nodup_iff_count_le_one.mp hn q)

theorem not_mem_cons_pair {α : Type} {x a : α} {as : List α}
    (h : x ∉ a :: as) : x ≠ a ∧ x ∉ as :=
  ⟨fun heq => h (heq ▸ List.mem_cons_self), fun hm => h (List.mem_cons_of_mem _ hm)⟩

end ECDSAAdd.Entrant.W4_ShadowCodec
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 85cdff87dd539c1e) =====
section
-- ===== recut (n1): moved from Q18A (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodec
open ECDSAAdd Challenge

theorem run_append_meas0 (p q : Program) (m : List Bool) (s : State)
    (hm : measurementCount p = 0) :
    run (p ++ q) m s = run q m (run p [] s) := by
  rw [run_append, hm, List.drop_zero, List.take_zero]

theorem run_triple_mid_meas (p₁ p₂ p₃ : Program) (m : List Bool) (s : State)
    (hm₁ : measurementCount p₁ = 0) :
    run (p₁ ++ p₂ ++ p₃) m s =
      run p₃ (m.drop (measurementCount p₂))
        (run p₂ (m.take (measurementCount p₂)) (run p₁ [] s)) := by
  rw [List.append_assoc, run_append_meas0 p₁ (p₂ ++ p₃) m s hm₁, run_append]

end ECDSAAdd.Entrant.W4_ShadowCodec
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 9875259c07bfa636) =====
section
-- ===== recut (n1): moved from Q18A (15 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodec
open ECDSAAdd Challenge

def xOnL (ws : List Wire) : Program := ws.map Instr.X
def cxIntoL (c : Wire) (ws : List Wire) : Program := ws.map (Instr.CX c)

def swapRegs (ctrl : Wire) : List Wire → List Wire → Program
  | x :: xs, y :: ys => [.CX x y, .CCX ctrl y x, .CX x y] ++ swapRegs ctrl xs ys
  | _, _ => []

theorem xOnL_counts (ws : List Wire) :
    toffoliCount (xOnL ws) = 0 ∧ measurementCount (xOnL ws) = 0 := by
  induction ws with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ ws ih => simpa [xOnL, toffoliCount, measurementCount] using ih

theorem xOnL_valid (ws : List Wire) : ProgramValid (xOnL ws) := by
  intro i hi; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi; trivial

theorem xOnL_wires (ws : List Wire) : ∀ q ∈ wires (xOnL ws), q ∈ ws := by
  induction ws with
  | nil => intro q hq; simp [xOnL, wires] at hq
  | cons w ws ih =>
    intro q hq
    simp only [xOnL, List.map_cons, wires, Instr.wires, Finset.mem_union,
      Finset.mem_singleton] at hq
    rcases hq with rfl | hq
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih q hq)

theorem xOnL_run (ws : List Wire) (hn : ws.Nodup) (s : State) (m : List Bool) :
    (run (xOnL ws) m s).phase = s.phase ∧
    (∀ q ∈ ws, (run (xOnL ws) m s).basis q = !s.basis q) ∧
    (∀ q ∉ ws, (run (xOnL ws) m s).basis q = s.basis q) := by
  induction ws generalizing s with
  | nil => exact ⟨rfl, fun _ h => absurd h (List.not_mem_nil), fun _ _ => rfl⟩
  | cons w ws ih =>
    have ⟨hw, hws⟩ := List.nodup_cons.mp hn
    have hstep := ih hws (run [.X w] m s)
    have hrun : run (xOnL (w :: ws)) m s = run (xOnL ws) m (run [.X w] m s) := rfl
    rw [hrun]
    refine ⟨hstep.1, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with hqw | hq'
      · subst hqw; rw [hstep.2.2 q hw]; simp [run, writeBit, Function.update]
      · rw [hstep.2.1 q hq']
        have hne : q ≠ w := fun h => hw (h ▸ hq')
        simp [run, writeBit, Function.update, hne]
    · intro q hq
      have ⟨hne, hq'⟩ := not_mem_cons_pair hq
      rw [hstep.2.2 q hq']
      simp [run, writeBit, Function.update, hne]

theorem cxIntoL_counts (c : Wire) (ws : List Wire) :
    toffoliCount (cxIntoL c ws) = 0 ∧ measurementCount (cxIntoL c ws) = 0 := by
  induction ws with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ ws ih => simpa [cxIntoL, toffoliCount, measurementCount] using ih

theorem cxIntoL_valid (c : Wire) (ws : List Wire) (hc : c ∉ ws) :
    ProgramValid (cxIntoL c ws) := by
  intro i hi
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hi
  have hne : c ≠ w := fun h => hc (h ▸ hw)
  simp [Challenge.instructionValid, hne]

theorem cxIntoL_wires (c : Wire) (ws : List Wire) :
    ∀ q ∈ wires (cxIntoL c ws), q = c ∨ q ∈ ws := by
  induction ws with
  | nil => intro q hq; simp [cxIntoL, wires] at hq
  | cons w ws ih =>
    intro q hq
    simp only [cxIntoL, List.map_cons, wires, Instr.wires, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with (rfl | rfl) | hq
    · exact Or.inl rfl
    · exact Or.inr List.mem_cons_self
    · rcases ih q hq with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hmem)

theorem cxIntoL_run (c : Wire) (ws : List Wire) (hn : (c :: ws).Nodup) (s : State) (m : List Bool) :
    (run (cxIntoL c ws) m s).phase = s.phase ∧
    (∀ q ∈ ws, (run (cxIntoL c ws) m s).basis q = (s.basis q ^^ s.basis c)) ∧
    (∀ q ∉ ws, (run (cxIntoL c ws) m s).basis q = s.basis q) := by
  induction ws generalizing s with
  | nil => exact ⟨rfl, fun _ h => absurd h (List.not_mem_nil), fun _ _ => rfl⟩
  | cons w ws ih =>
    have h1 := List.nodup_cons.mp hn
    have hcw : c ≠ w := fun h => h1.1 (h ▸ List.mem_cons_self)
    have hws_nd : (c :: ws).Nodup := List.nodup_cons.mpr ⟨fun h => h1.1 (List.mem_cons_of_mem _ h), (List.nodup_cons.mp h1.2).2⟩
    have hw_not_ws : w ∉ ws := (List.nodup_cons.mp h1.2).1
    have hstep := ih hws_nd (run [.CX c w] m s)
    have hc1 : (run [.CX c w] m s).basis c = s.basis c := by
      simp [run, writeBit, Function.update, hcw]
    have hrun : run (cxIntoL c (w :: ws)) m s = run (cxIntoL c ws) m (run [.CX c w] m s) := rfl
    rw [hrun]
    refine ⟨hstep.1, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with hqw | hq'
      · subst hqw; rw [hstep.2.2 q hw_not_ws]; simp [run, writeBit, Function.update]
      · rw [hstep.2.1 q hq', hc1]
        have hne : q ≠ w := fun h => hw_not_ws (h ▸ hq')
        simp [run, writeBit, Function.update, hne]
    · intro q hq
      have ⟨hne, hq'⟩ := not_mem_cons_pair hq
      rw [hstep.2.2 q hq']
      simp [run, writeBit, Function.update, hne]

theorem swapRegs_counts (ctrl : Wire) : ∀ (xs ys : List Wire),
    xs.length = ys.length →
    toffoliCount (swapRegs ctrl xs ys) = xs.length ∧
    measurementCount (swapRegs ctrl xs ys) = 0
  | [], [], _ => ⟨rfl, rfl⟩
  | x :: xs, y :: ys, hlen => by
      have ih := swapRegs_counts ctrl xs ys (by simp at hlen; exact hlen)
      change toffoliCount ([.CX x y, .CCX ctrl y x, .CX x y] ++ swapRegs ctrl xs ys) = (x :: xs).length ∧
        measurementCount ([.CX x y, .CCX ctrl y x, .CX x y] ++ swapRegs ctrl xs ys) = 0
      rw [toffoliCount_append, measurementCount_append, ih.1, ih.2]
      simp [toffoliCount, measurementCount]; omega
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

theorem swapRegs_wires (ctrl : Wire) : ∀ (xs ys : List Wire) (q : Wire),
    q ∈ wires (swapRegs ctrl xs ys) → q = ctrl ∨ q ∈ xs ∨ q ∈ ys
  | [], _, q, hq => by simp [swapRegs, wires] at hq
  | _ :: _, [], q, hq => by simp [swapRegs, wires] at hq
  | x :: xs, y :: ys, q, hq => by
      simp only [swapRegs, wires_append, Finset.mem_union] at hq
      rcases hq with hq | hq
      · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.notMem_empty, or_false] at hq
        rcases hq with (rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl)
        · exact Or.inr (Or.inl List.mem_cons_self)
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact Or.inr (Or.inl List.mem_cons_self)
        · exact Or.inr (Or.inl List.mem_cons_self)
        · exact Or.inr (Or.inr List.mem_cons_self)
      · rcases swapRegs_wires ctrl xs ys q hq with rfl | hx | hy
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ hx))
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hy))

theorem swapRegs_valid (ctrl : Wire) : ∀ (xs ys : List Wire),
    (ctrl :: (xs ++ ys)).Nodup → ProgramValid (swapRegs ctrl xs ys)
  | [], _, _ => by intro i hi; simp [swapRegs] at hi
  | _ :: _, [], _ => by intro i hi; simp [swapRegs] at hi
  | x :: xs, y :: ys, hn => by
      have h1 := List.nodup_cons.mp hn
      have hcx : ctrl ≠ x := fun h => h1.1 (h ▸ List.mem_append_left _ List.mem_cons_self)
      have hcy : ctrl ≠ y := fun h => h1.1 (h ▸ List.mem_append_right _ List.mem_cons_self)
      have hxy : x ≠ y := (List.nodup_append.mp h1.2).2.2 x List.mem_cons_self y List.mem_cons_self
      have hsub : (ctrl :: (xs ++ ys)).Nodup := by
        apply nodup_of_subcount (ctrl :: ((x :: xs) ++ (y :: ys))) _ hn
        intro q; simp only [List.count_cons, List.count_append]; omega
      change ProgramValid ([.CX x y, .CCX ctrl y x, .CX x y] ++ swapRegs ctrl xs ys)
      rw [programValid_append]
      refine ⟨?_, swapRegs_valid ctrl xs ys hsub⟩
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;>
        simp [Challenge.instructionValid, hcx, hcy, hxy, Ne.symm hxy]

theorem swapRegs_run (ctrl : Wire) : ∀ (xs ys : List Wire) (s : State) (m : List Bool),
    xs.length = ys.length →
    (ctrl :: (xs ++ ys)).Nodup →
    let out := run (swapRegs ctrl xs ys) m s
    out.phase = s.phase ∧
    regValue xs out.basis = (if s.basis ctrl then regValue ys s.basis else regValue xs s.basis) ∧
    regValue ys out.basis = (if s.basis ctrl then regValue xs s.basis else regValue ys s.basis) ∧
    (∀ q, q ∉ xs → q ∉ ys → out.basis q = s.basis q)
  | [], [], s, _, _, _ => ⟨rfl, by simp [swapRegs, run, regValue], by simp [swapRegs, run, regValue], fun _ _ _ => rfl⟩
  | x :: xs, y :: ys, s, m, hlen, hn => by
      have h1 := List.nodup_cons.mp hn
      have hcx : ctrl ≠ x := fun h => h1.1 (h ▸ List.mem_append_left _ List.mem_cons_self)
      have hcy : ctrl ≠ y := fun h => h1.1 (h ▸ List.mem_append_right _ List.mem_cons_self)
      have hxy : x ≠ y := (List.nodup_append.mp h1.2).2.2 x List.mem_cons_self y List.mem_cons_self
      have hx_xs : x ∉ xs := (List.nodup_cons.mp (List.nodup_append.mp h1.2).1).1
      have hy_ys : y ∉ ys := (List.nodup_cons.mp (List.nodup_append.mp h1.2).2.1).1
      have hx_ys : x ∉ ys := fun h => (List.nodup_append.mp h1.2).2.2 x List.mem_cons_self x (List.mem_cons_of_mem _ h) rfl
      have hy_xs : y ∉ xs := fun h => (List.nodup_append.mp h1.2).2.2 y (List.mem_cons_of_mem _ h) y List.mem_cons_self rfl
      have hsub : (ctrl :: (xs ++ ys)).Nodup := by
        apply nodup_of_subcount (ctrl :: ((x :: xs) ++ (y :: ys))) _ hn
        intro q; simp only [List.count_cons, List.count_append]; omega
      set s1 := run [.CX x y, .CCX ctrl y x, .CX x y] [] s
      have hs1 : s1.phase = s.phase ∧
          s1.basis x = (if s.basis ctrl then s.basis y else s.basis x) ∧
          s1.basis y = (if s.basis ctrl then s.basis x else s.basis y) ∧
          (∀ q, q ≠ x → q ≠ y → s1.basis q = s.basis q) := by
        refine ⟨rfl, ?_, ?_, ?_⟩
        · cases hc : s.basis ctrl <;> cases hx : s.basis x <;> cases hy : s.basis y <;>
            simp [s1, run, writeBit, Function.update, hcx, hcy, hxy, Ne.symm hxy, hc, hx, hy]
        · cases hc : s.basis ctrl <;> cases hx : s.basis x <;> cases hy : s.basis y <;>
            simp [s1, run, writeBit, Function.update, hcx, hcy, hxy, Ne.symm hxy, hc, hx, hy]
        · intro q hqx hqy; simp [s1, run, writeBit, Function.update, hqx, hqy]
      have ih := swapRegs_run ctrl xs ys s1 m (by simp at hlen; exact hlen) hsub
      have hrun : run (swapRegs ctrl (x :: xs) (y :: ys)) m s = run (swapRegs ctrl xs ys) m s1 :=
        run_append_meas0 [.CX x y, .CCX ctrl y x, .CX x y] (swapRegs ctrl xs ys) m s rfl
      rw [hrun]
      have hc1 : s1.basis ctrl = s.basis ctrl := hs1.2.2.2 ctrl hcx hcy
      have hxs1 : regValue xs s1.basis = regValue xs s.basis := by
        apply regValue_congr; intro q hq
        exact hs1.2.2.2 q (fun h => hx_xs (h ▸ hq)) (fun h => hy_xs (h ▸ hq))
      have hys1 : regValue ys s1.basis = regValue ys s.basis := by
        apply regValue_congr; intro q hq
        exact hs1.2.2.2 q (fun h => hx_ys (h ▸ hq)) (fun h => hy_ys (h ▸ hq))
      refine ⟨ih.1.trans hs1.1, ?_, ?_, ?_⟩
      · rw [regValue_cons, ih.2.2.2 x hx_xs hx_ys, hs1.2.1, ih.2.1, hc1, hxs1, hys1]
        cases s.basis ctrl <;> simp [regValue_cons]
      · rw [regValue_cons, ih.2.2.2 y hy_xs hy_ys, hs1.2.2.1, ih.2.2.1, hc1, hxs1, hys1]
        cases s.basis ctrl <;> simp [regValue_cons]
      · intro q hqx hqy
        have ⟨hqx0, hqxs⟩ := not_mem_cons_pair hqx
        have ⟨hqy0, hqys⟩ := not_mem_cons_pair hqy
        rw [ih.2.2.2 q hqxs hqys, hs1.2.2.2 q hqx0 hqy0]
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen

end ECDSAAdd.Entrant.W4_ShadowCodec
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 9cef17b4807c1704) =====
section
-- ===== recut (n1): moved from Q18A (10 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodec
open ECDSAAdd Challenge

def incChain : List Wire → List Wire → Wire → Program
  | [], _, _ => []
  | [y], _, cin => [.CX cin y]
  | y :: y' :: ys, c :: cs, cin =>
      [.CCX y cin c] ++ incChain (y' :: ys) cs c ++
        [.measureX c [] [.CZ y cin], .CX cin y]
  | _ :: _ :: _, [], _ => []

def decChain (ys cs : List Wire) (cin : Wire) : Program :=
  xOnL ys ++ incChain ys cs cin ++ xOnL ys

theorem incChain_counts : ∀ (ys cs : List Wire) (cin : Wire),
    ys.length ≤ cs.length + 1 →
    toffoliCount (incChain ys cs cin) = ys.length - 1 ∧
    measurementCount (incChain ys cs cin) = ys.length - 1
  | [], _, _, _ => ⟨rfl, rfl⟩
  | [_], _, _, _ => ⟨rfl, rfl⟩
  | y :: y' :: ys, c :: cs, cin, hlen => by
      have ih := incChain_counts (y' :: ys) cs c (by simp at hlen ⊢; omega)
      change toffoliCount ([.CCX y cin c] ++ incChain (y' :: ys) cs c ++ [.measureX c [] [.CZ y cin], .CX cin y]) =
          (y :: y' :: ys).length - 1 ∧
        measurementCount ([.CCX y cin c] ++ incChain (y' :: ys) cs c ++ [.measureX c [] [.CZ y cin], .CX cin y]) =
          (y :: y' :: ys).length - 1
      rw [toffoliCount_append, toffoliCount_append, measurementCount_append, measurementCount_append, ih.1, ih.2]
      simp [toffoliCount, measurementCount]; omega
  | _ :: _ :: _, [], _, hlen => by simp at hlen

theorem decChain_counts (ys cs : List Wire) (cin : Wire) (hlen : ys.length ≤ cs.length + 1) :
    toffoliCount (decChain ys cs cin) = ys.length - 1 ∧
    measurementCount (decChain ys cs cin) = ys.length - 1 := by
  have hx := xOnL_counts ys
  have hi := incChain_counts ys cs cin hlen
  simp only [decChain, toffoliCount_append, measurementCount_append, hx.1, hx.2, hi.1, hi.2]
  omega

theorem incChain_wires : ∀ (ys cs : List Wire) (cin : Wire) (q : Wire),
    q ∈ wires (incChain ys cs cin) → q = cin ∨ q ∈ ys ∨ q ∈ cs
  | [], _, _, q, hq => by simp [incChain, wires] at hq
  | [y], _, cin, q, hq => by
      simp only [incChain, wires, Instr.wires, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, or_false] at hq
      rcases hq with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl List.mem_cons_self)
  | y :: y' :: ys, c :: cs, cin, q, hq => by
      change q ∈ wires ([.CCX y cin c] ++ incChain (y' :: ys) cs c ++ [.measureX c [] [.CZ y cin], .CX cin y]) at hq
      simp only [wires_append, Finset.mem_union] at hq
      rcases hq with (hq | hq) | hq
      · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.notMem_empty, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact Or.inr (Or.inl List.mem_cons_self)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr List.mem_cons_self)
      · rcases incChain_wires (y' :: ys) cs c q hq with rfl | hy | hc
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ hy))
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hc))
      · simp only [wires, Instr.wires, correctionWires, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.notMem_empty, or_false, false_or] at hq
        rcases hq with (rfl | rfl | rfl) | (rfl | rfl)
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact Or.inr (Or.inl List.mem_cons_self)
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl List.mem_cons_self)
  | _ :: _ :: _, [], _, q, hq => by simp [incChain, wires] at hq

theorem decChain_wires (ys cs : List Wire) (cin : Wire) :
    ∀ q ∈ wires (decChain ys cs cin), q = cin ∨ q ∈ ys ∨ q ∈ cs := by
  intro q hq
  simp only [decChain, wires_append, Finset.mem_union] at hq
  rcases hq with (hq | hq) | hq
  · exact Or.inr (Or.inl (xOnL_wires ys q hq))
  · exact incChain_wires ys cs cin q hq
  · exact Or.inr (Or.inl (xOnL_wires ys q hq))

theorem incChain_valid : ∀ (ys cs : List Wire) (cin : Wire),
    (cin :: (ys ++ cs)).Nodup → ProgramValid (incChain ys cs cin)
  | [], _, _, _ => by intro i hi; simp [incChain] at hi
  | [y], _, cin, hn => by
      have hne : cin ≠ y := fun h =>
        (List.nodup_cons.mp hn).1 (h ▸ List.mem_append_left _ List.mem_cons_self)
      intro i hi; simp only [incChain, List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi
      simp [Challenge.instructionValid, hne]
  | y :: y' :: ys, c :: cs, cin, hn => by
      have h1 := List.nodup_cons.mp hn
      have hcin_y : cin ≠ y := fun h => h1.1 (h ▸ List.mem_append_left _ List.mem_cons_self)
      have hcin_c : cin ≠ c := fun h => h1.1 (h ▸ List.mem_append_right _ List.mem_cons_self)
      have hy_c : y ≠ c := (List.nodup_append.mp h1.2).2.2 y List.mem_cons_self c List.mem_cons_self
      have hsub : (c :: ((y' :: ys) ++ cs)).Nodup := by
        apply nodup_of_subcount (cin :: ((y :: y' :: ys) ++ (c :: cs))) _ hn
        intro q; simp only [List.count_cons, List.count_append]; omega
      change ProgramValid ([.CCX y cin c] ++ incChain (y' :: ys) cs c ++ [.measureX c [] [.CZ y cin], .CX cin y])
      rw [programValid_append, programValid_append]
      refine ⟨⟨?_, incChain_valid (y' :: ys) cs c hsub⟩, ?_⟩
      · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi
        simp [Challenge.instructionValid, Ne.symm hcin_y, hy_c, hcin_c]
      · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · simp [Challenge.instructionValid, Challenge.correctionValid, Ne.symm hcin_y]
        · simp [Challenge.instructionValid, hcin_y]
  | _ :: _ :: _, [], _, _ => by intro i hi; simp [incChain] at hi

theorem decChain_valid (ys cs : List Wire) (cin : Wire) (hn : (cin :: (ys ++ cs)).Nodup) :
    ProgramValid (decChain ys cs cin) := by
  unfold decChain
  rw [programValid_append, programValid_append]
  exact ⟨⟨xOnL_valid ys, incChain_valid ys cs cin hn⟩, xOnL_valid ys⟩

theorem incChain_run : ∀ (ys cs : List Wire) (cin : Wire) (s : State) (m : List Bool),
    ys.length ≤ cs.length + 1 →
    (cin :: (ys ++ cs)).Nodup →
    (∀ q ∈ cs.take (ys.length - 1), s.basis q = false) →
    let out := run (incChain ys cs cin) m s
    out.phase = s.phase ∧
    regValue ys out.basis = (regValue ys s.basis + (s.basis cin).toNat) % 2 ^ ys.length ∧
    (∀ q ∉ ys, out.basis q = s.basis q)
  | [], _, _, s, _, _, _, _ => ⟨rfl, by simp [incChain, run, regValue, Nat.mod_one], fun _ _ => rfl⟩
  | [y], _, cin, s, m, _, hn, _ => by
      have hne : cin ≠ y := fun h =>
        (List.nodup_cons.mp hn).1 (h ▸ List.mem_append_left _ List.mem_cons_self)
      refine ⟨rfl, ?_, ?_⟩
      · cases hy : s.basis y <;> cases hc : s.basis cin <;>
          simp [incChain, run, regValue, writeBit, Function.update, hne, hy, hc]
      · intro q hq
        have hqy : q ≠ y := fun h => hq (h ▸ List.mem_cons_self)
        simp [incChain, run, writeBit, Function.update, hqy]
  | y :: y' :: ys, c :: cs, cin, s, m, hlen, hn, hclean => by
      have h1 := List.nodup_cons.mp hn
      have hcin_not_ys : cin ∉ (y :: y' :: ys) := fun h => h1.1 (List.mem_append_left _ h)
      have hcin_not_cs : cin ∉ (c :: cs) := fun h => h1.1 (List.mem_append_right _ h)
      have hy_not_yys : y ∉ (y' :: ys) := (List.nodup_cons.mp (List.nodup_append.mp h1.2).1).1
      have hcin_y : cin ≠ y := fun h => hcin_not_ys (h ▸ List.mem_cons_self)
      have hcin_c : cin ≠ c := fun h => hcin_not_cs (h ▸ List.mem_cons_self)
      have hy_c : y ≠ c := (List.nodup_append.mp h1.2).2.2 y List.mem_cons_self c List.mem_cons_self
      have hc0 : s.basis c = false := hclean c (by simp)
      have hsub_nd : (c :: ((y' :: ys) ++ cs)).Nodup := by
        apply nodup_of_subcount (cin :: ((y :: y' :: ys) ++ (c :: cs))) _ hn
        intro q; simp only [List.count_cons, List.count_append]; omega
      set s1 := run [.CCX y cin c] [] s
      have hs1_c : s1.basis c = (s.basis y && s.basis cin) := by
        simp [s1, run, writeBit, Function.update, hc0]
      have hs1_other : ∀ q, q ≠ c → s1.basis q = s.basis q := by
        intro q hq; simp [s1, run, writeBit, Function.update, hq]
      have hclean1 : ∀ q ∈ cs.take ((y' :: ys).length - 1), s1.basis q = false := by
        intro q hq
        have hqc : q ≠ c := fun h =>
          (List.nodup_cons.mp (List.nodup_append.mp h1.2).2.1).1 (h ▸ List.mem_of_mem_take hq)
        rw [hs1_other q hqc]
        exact hclean q (by
          have : (c :: cs).take ((y :: y' :: ys).length - 1) = c :: cs.take ((y' :: ys).length - 1) := by
            simp [List.take]
          rw [this]; exact List.mem_cons_of_mem _ hq)
      set mm := m.take (measurementCount (incChain (y' :: ys) cs c))
      set mt := m.drop (measurementCount (incChain (y' :: ys) cs c))
      have ih := incChain_run (y' :: ys) cs c s1 mm (by simp at hlen ⊢; omega) hsub_nd hclean1
      set s2 := run (incChain (y' :: ys) cs c) mm s1
      have hs2_y : s2.basis y = s.basis y := by rw [ih.2.2 y hy_not_yys, hs1_other y hy_c]
      have hs2_cin : s2.basis cin = s.basis cin := by
        rw [ih.2.2 cin (fun h => hcin_not_ys (List.mem_cons_of_mem _ h)), hs1_other cin hcin_c]
      have hs2_c : s2.basis c = (s.basis y && s.basis cin) := by
        have hc_not_yys : c ∉ (y' :: ys) := fun h =>
          (List.nodup_append.mp h1.2).2.2 c (List.mem_cons_of_mem _ h) c List.mem_cons_self rfl
        rw [ih.2.2 c hc_not_yys, hs1_c]
      have hrun_eq : run (incChain (y :: y' :: ys) (c :: cs) cin) m s =
          run [.measureX c [] [.CZ y cin], .CX cin y] mt s2 :=
        run_triple_mid_meas [.CCX y cin c] (incChain (y' :: ys) cs c)
          [.measureX c [] [.CZ y cin], .CX cin y] m s rfl
      rw [hrun_eq]
      have hstep3 :
          let out := run [.measureX c [] [.CZ y cin], .CX cin y] mt s2
          out.phase = s2.phase ∧ out.basis c = false ∧
          out.basis y = (s.basis y ^^ s.basis cin) ∧
          (∀ q, q ≠ c → q ≠ y → out.basis q = s2.basis q) := by
        cases hy : s.basis y <;> cases hci : s.basis cin <;> cases hmt : mt.headD false <;>
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp_all [run, measureAndCorrect, ECDSAAdd.correct, writeBit, Function.update,
            hy_c, hcin_c, hcin_y, Ne.symm hy_c, Ne.symm hcin_c, Ne.symm hcin_y]
      refine ⟨hstep3.1.trans ih.1, ?_, ?_⟩
      · have htail_eq : regValue (y' :: ys) (run [.measureX c [] [.CZ y cin], .CX cin y] mt s2).basis =
            regValue (y' :: ys) s2.basis := by
          apply regValue_congr; intro q hq
          have hqc : q ≠ c := (List.nodup_append.mp h1.2).2.2 q (List.mem_cons_of_mem _ hq) c List.mem_cons_self
          exact hstep3.2.2.2 q hqc (fun h => hy_not_yys (h ▸ hq))
        have htail_s1 : regValue (y' :: ys) s1.basis = regValue (y' :: ys) s.basis := by
          apply regValue_congr; intro q hq
          exact hs1_other q ((List.nodup_append.mp h1.2).2.2 q (List.mem_cons_of_mem _ hq) c List.mem_cons_self)
        rw [regValue_cons, htail_eq, hstep3.2.2.1, ih.2.1, hs1_c, htail_s1]
        conv_rhs => rw [regValue_cons]
        have hpow : 2 ^ (y :: y' :: ys).length = 2 * 2 ^ (y' :: ys).length := by
          simp [List.length_cons, Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        cases s.basis y <;> cases s.basis cin <;> simp only [Bool.false_and, Bool.true_and,
          Bool.false_xor, Bool.true_xor, Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true]
        · rw [show 0 + 2 * regValue (y' :: ys) s.basis + 0 = 0 + 2 * (regValue (y' :: ys) s.basis + 0) by omega]
          exact (mod_two_mul_bit 0 _ _ (by decide)).symm
        · rw [show 0 + 2 * regValue (y' :: ys) s.basis + 1 = 1 + 2 * (regValue (y' :: ys) s.basis + 0) by omega]
          exact (mod_two_mul_bit 1 _ _ (by decide)).symm
        · rw [show 1 + 2 * regValue (y' :: ys) s.basis + 0 = 1 + 2 * (regValue (y' :: ys) s.basis + 0) by omega]
          exact (mod_two_mul_bit 1 _ _ (by decide)).symm
        · rw [show 1 + 2 * regValue (y' :: ys) s.basis + 1 = 0 + 2 * (regValue (y' :: ys) s.basis + 1) by omega]
          exact (mod_two_mul_bit 0 _ _ (by decide)).symm
      · intro q hq
        have ⟨hqy, hqyys⟩ := not_mem_cons_pair hq
        by_cases hqc : q = c
        · subst hqc; exact hstep3.2.1.trans hc0.symm
        · rw [hstep3.2.2.2 q hqc hqy, ih.2.2 q hqyys, hs1_other q hqc]
  | _ :: _ :: _, [], _, _, _, hlen, _, _ => by simp at hlen

theorem decChain_run (ys cs : List Wire) (cin : Wire) (s : State) (m : List Bool)
    (hlen : ys.length ≤ cs.length + 1)
    (hn : (cin :: (ys ++ cs)).Nodup)
    (hclean : ∀ q ∈ cs.take (ys.length - 1), s.basis q = false) :
    let out := run (decChain ys cs cin) m s
    out.phase = s.phase ∧
    regValue ys out.basis =
      (regValue ys s.basis + 2 ^ ys.length - (s.basis cin).toNat) % 2 ^ ys.length ∧
    (∀ q ∉ ys, out.basis q = s.basis q) := by
  have h1 := List.nodup_cons.mp hn
  have hys_nd : ys.Nodup := (List.nodup_append.mp h1.2).1
  have hcin_not_ys : cin ∉ ys := fun h => h1.1 (List.mem_append_left _ h)
  have hflip_val : ∀ (ws : List Wire) (b b' : BasisState),
      (∀ q ∈ ws, b' q = !b q) → regValue ws b' + regValue ws b = 2 ^ ws.length - 1 := by
    intro ws b b' hb
    induction ws with
    | nil => simp [regValue]
    | cons w ws ih =>
      have h1w := hb w List.mem_cons_self
      have iht := ih (fun q hq => hb q (List.mem_cons_of_mem _ hq))
      rw [regValue_cons, regValue_cons, h1w]
      have hpow : 2 ^ (w :: ws).length = 2 * 2 ^ ws.length := by
        simp [List.length_cons, Nat.pow_succ, Nat.mul_comm]
      have hpos : 1 ≤ 2 ^ ws.length := Nat.one_le_two_pow
      rw [hpow]; cases b w <;> simp <;> omega
  set s1 := run (xOnL ys) [] s
  have hx1 := xOnL_run ys hys_nd s []
  have hclean1 : ∀ q ∈ cs.take (ys.length - 1), s1.basis q = false := by
    intro q hq
    have hq_not_ys : q ∉ ys := fun h =>
      (List.nodup_append.mp h1.2).2.2 q h q (List.mem_of_mem_take hq) rfl
    rw [hx1.2.2 q hq_not_ys]; exact hclean q hq
  set mm := m.take (measurementCount (incChain ys cs cin))
  set mt := m.drop (measurementCount (incChain ys cs cin))
  have hi := incChain_run ys cs cin s1 mm hlen hn hclean1
  set s2 := run (incChain ys cs cin) mm s1
  have hx2 := xOnL_run ys hys_nd s2 mt
  have hrun : run (decChain ys cs cin) m s = run (xOnL ys) mt s2 :=
    run_triple_mid_meas (xOnL ys) (incChain ys cs cin) (xOnL ys) m s (xOnL_counts ys).2
  rw [hrun]
  refine ⟨hx2.1.trans (hi.1.trans hx1.1), ?_, ?_⟩
  · have hv1 := hflip_val ys s.basis s1.basis hx1.2.1
    have hv2 := hflip_val ys s2.basis (run (xOnL ys) mt s2).basis hx2.2.1
    have hcin1 : s1.basis cin = s.basis cin := hx1.2.2 cin hcin_not_ys
    have hpos : 1 ≤ 2 ^ ys.length := Nat.one_le_two_pow
    have hlt : regValue ys s.basis < 2 ^ ys.length := regValue_lt ys s.basis
    rw [hi.2.1, hcin1] at hv2
    cases hcv : s.basis cin
    · simp only [hcv, Bool.toNat_false, Nat.add_zero, Nat.sub_zero] at hv2 ⊢
      have hlt1 : regValue ys s1.basis < 2 ^ ys.length := regValue_lt ys s1.basis
      rw [Nat.mod_eq_of_lt hlt1] at hv2
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      omega
    · simp only [hcv, Bool.toNat_true] at hv2 ⊢
      by_cases h0 : regValue ys s.basis = 0
      · have h1s : regValue ys s1.basis = 2 ^ ys.length - 1 := by omega
        rw [h1s, show 2 ^ ys.length - 1 + 1 = 2 ^ ys.length by omega, Nat.mod_self] at hv2
        rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
      · have hlt1 : regValue ys s1.basis + 1 < 2 ^ ys.length := by omega
        rw [Nat.mod_eq_of_lt hlt1] at hv2
        have hlt2 : regValue ys s.basis - 1 < 2 ^ ys.length := by omega
        have heq : regValue ys s.basis + 2 ^ ys.length - 1 = (regValue ys s.basis - 1) + 2 ^ ys.length := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
        omega
  · intro q hq; rw [hx2.2.2 q hq, hi.2.2 q hq, hx1.2.2 q hq]

end ECDSAAdd.Entrant.W4_ShadowCodec
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 39b6e6c736cf9269) =====
section
-- ===== recut (n1): moved from Q18A (7 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodec
open ECDSAAdd Challenge

theorem adderUp_step (sWire dWire prev carry : Wire)
    (hn : [sWire, dWire, prev, carry].Nodup) (s : State) (m : List Bool)
    (hclean : s.basis carry = false) :
    let out := run [.CX prev sWire, .CX prev dWire, .CCX sWire dWire carry, .CX prev carry] m s
    out.phase = s.phase ∧
    out.basis sWire = (s.basis sWire ^^ s.basis prev) ∧
    out.basis dWire = (s.basis dWire ^^ s.basis prev) ∧
    out.basis carry = carryBit (s.basis dWire) (s.basis sWire) (s.basis prev) ∧
    (∀ q, q ∉ [sWire, dWire, carry] → out.basis q = s.basis q) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, not_false_eq_true, and_true] at hn
  obtain ⟨⟨hsd, hsp, hsc⟩, ⟨hdp, hdc⟩, hpc⟩ := hn
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp [run, writeBit, Function.update, hsd, hsp, hsc, hdp, hdc, hpc,
      Ne.symm hsd, Ne.symm hsp, Ne.symm hsc, Ne.symm hdp, Ne.symm hdc, Ne.symm hpc]
  · simp [run, writeBit, Function.update, hsd, hsp, hsc, hdp, hdc, hpc,
      Ne.symm hsd, Ne.symm hsp, Ne.symm hsc, Ne.symm hdp, Ne.symm hdc, Ne.symm hpc]
  · cases hs : s.basis sWire <;> cases hd : s.basis dWire <;> cases hp : s.basis prev <;>
      simp [run, writeBit, Function.update, hsd, hsp, hsc, hdp, hdc, hpc,
        Ne.symm hsd, Ne.symm hsp, Ne.symm hsc, Ne.symm hdp, Ne.symm hdc, Ne.symm hpc,
        hclean, carryBit, hs, hd, hp]
  · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [run, writeBit, Function.update, hq.1, hq.2.1, hq.2.2]

theorem adderDown_step (sWire dWire prev carry : Wire)
    (hn : [sWire, dWire, prev, carry].Nodup) (s : State) (m : List Bool)
    (S D P : Bool)
    (hs : s.basis sWire = (S ^^ P)) (hd : s.basis dWire = (D ^^ P))
    (hp : s.basis prev = P) (hc : s.basis carry = carryBit D S P) :
    let out := run [.CX prev carry, .measureX carry [] [.CZ sWire dWire], .CX prev dWire, .CX dWire sWire] m s
    out.phase = s.phase ∧ out.basis sWire = sumBit D S P ∧
    out.basis dWire = D ∧ out.basis carry = false ∧
    (∀ q, q ∉ [sWire, dWire, carry] → out.basis q = s.basis q) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, not_false_eq_true, and_true] at hn
  obtain ⟨⟨hsd, hsp, hsc⟩, ⟨hdp, hdc⟩, hpc⟩ := hn
  cases S <;> cases D <;> cases P <;> cases hm : m.headD false <;>
    simp_all [run, measureAndCorrect, ECDSAAdd.correct, writeBit, Function.update,
      carryBit, sumBit, Ne.symm hsd, Ne.symm hsp, Ne.symm hsc, Ne.symm hdp, Ne.symm hdc, Ne.symm hpc]

def addLadderWithPeak (S D C : Nat → Wire) : Nat → Nat → Wire → (Wire → Program) → Program
  | _, 0, prev, peak => peak prev
  | j, n + 1, prev, peak =>
      [.CX prev (S j), .CX prev (D j), .CCX (S j) (D j) (C j), .CX prev (C j)] ++
      addLadderWithPeak S D C (j + 1) n (C j) peak ++
      [.CX prev (C j), .measureX (C j) [] [.CZ (S j) (D j)], .CX prev (D j), .CX (D j) (S j)]

theorem addLadderWithPeak_counts (S D C : Nat → Wire) (j n : Nat) (prev : Wire) (peak : Wire → Program)
    (tP mP : Nat)
    (hP : ∀ w, toffoliCount (peak w) = tP ∧ measurementCount (peak w) = mP) :
    toffoliCount (addLadderWithPeak S D C j n prev peak) = n + tP ∧
    measurementCount (addLadderWithPeak S D C j n prev peak) = n + mP := by
  induction n generalizing j prev with
  | zero => simpa [addLadderWithPeak] using hP prev
  | succ n ih =>
    have hsub := ih (j + 1) (C j)
    simp only [addLadderWithPeak, toffoliCount_append, measurementCount_append, toffoliCount,
      measurementCount] at hsub ⊢
    omega

theorem addLadderWithPeak_wires (S D C : Nat → Wire) (j n : Nat) (prev : Wire) (peak : Wire → Program) :
    ∀ q ∈ wires (addLadderWithPeak S D C j n prev peak),
      q = prev ∨ q ∈ railSegment S j n ∨ q ∈ railSegment D j n ∨ q ∈ railSegment C j n ∨
        ∃ w, (w = prev ∨ w ∈ railSegment C j n) ∧ q ∈ wires (peak w) := by
  induction n generalizing j prev with
  | zero => intro q hq; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨prev, Or.inl rfl, hq⟩)))
  | succ n ih =>
    intro q hq
    simp only [addLadderWithPeak, wires_append, Finset.mem_union] at hq
    rcases hq with (hq | hq) | hq
    · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, or_false] at hq
      rcases hq with (rfl | rfl) | (rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl) <;>
        simp [railSegment_succ]
    · rcases ih (j + 1) (C j) q hq with rfl | hS | hD | hC | ⟨w, hw, hqw⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [railSegment_succ]))))
      · exact Or.inr (Or.inl (by simp [railSegment_succ, hS]))
      · exact Or.inr (Or.inr (Or.inl (by simp [railSegment_succ, hD])))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [railSegment_succ, hC]))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨w, ?_, hqw⟩)))
        rcases hw with rfl | hC <;> [exact Or.inr (by simp [railSegment_succ]); exact Or.inr (by simp [railSegment_succ, hC])]
    · simp only [wires, Instr.wires, correctionWires, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, or_false, false_or] at hq
      rcases hq with (rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;>
        simp [railSegment_succ]

theorem addLadderWithPeak_valid (S D C : Nat → Wire) (j n : Nat) (prev : Wire) (peak : Wire → Program)
    (hn : (prev :: (railSegment S j n ++ railSegment D j n ++ railSegment C j n)).Nodup)
    (hpeak : ∀ w, (w = prev ∨ w ∈ railSegment C j n) → ProgramValid (peak w)) :
    ProgramValid (addLadderWithPeak S D C j n prev peak) := by
  induction n generalizing j prev with
  | zero => exact hpeak prev (Or.inl rfl)
  | succ n ih =>
    have h4 : [S j, D j, prev, C j].Nodup := by
      apply nodup_of_subcount (prev :: (railSegment S j (n + 1) ++ railSegment D j (n + 1) ++ railSegment C j (n + 1))) _ hn
      intro q; simp only [railSegment_succ, List.count_cons, List.count_append, List.count_nil]; omega
    have h4' := h4
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, not_false_eq_true, and_true] at h4'
    obtain ⟨⟨hsd, hsp, hsc⟩, ⟨hdp, hdc⟩, hpc⟩ := h4'
    have hsub : (C j :: (railSegment S (j + 1) n ++ railSegment D (j + 1) n ++ railSegment C (j + 1) n)).Nodup := by
      apply nodup_of_subcount (prev :: (railSegment S j (n + 1) ++ railSegment D j (n + 1) ++ railSegment C j (n + 1))) _ hn
      intro q; simp only [railSegment_succ, List.count_cons, List.count_append]; omega
    rw [addLadderWithPeak, programValid_append, programValid_append]
    refine ⟨⟨?_, ih (j + 1) (C j) hsub (fun w hw => hpeak w (by
      rcases hw with rfl | hC <;> [exact Or.inr (by simp [railSegment_succ]); exact Or.inr (by simp [railSegment_succ, hC])]))⟩, ?_⟩
    · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;>
        simp [Challenge.instructionValid, hsd, hsp, hsc, hdp, hdc, hpc,
          Ne.symm hsp, Ne.symm hdp, Ne.symm hpc]
    · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;>
        simp [Challenge.instructionValid, Challenge.correctionValid, hsd, hsp, hsc, hdp, hdc, hpc,
          Ne.symm hsp, Ne.symm hdp, Ne.symm hpc, Ne.symm hsd]

theorem addLadderWithPeak_run (S D C : Nat → Wire) (j n : Nat) (prev : Wire)
    (peak : Wire → Program) (ext anc : List Wire) (P : Bool → Nat → Nat → Prop)
    (hpeak : ∀ (cin : Wire) (st : State) (mt : List Bool),
      (cin = prev ∨ cin ∈ railSegment C j n) →
      (∀ q ∈ anc, st.basis q = false) →
      let out := run (peak cin) mt st
      out.phase = st.phase ∧
      P (st.basis cin) (regValue ext st.basis) (regValue ext out.basis) ∧
      (∀ q ∉ ext, out.basis q = st.basis q))
    (s : State) (m : List Bool)
    (hn : (prev :: (railSegment S j n ++ railSegment D j n ++ railSegment C j n ++ ext ++ anc)).Nodup)
    (hclean : ∀ q ∈ railSegment C j n, s.basis q = false)
    (hanc : ∀ q ∈ anc, s.basis q = false) :
    let tot := regValue (railSegment D j n) s.basis + regValue (railSegment S j n) s.basis + (s.basis prev).toNat
    let out := run (addLadderWithPeak S D C j n prev peak) m s
    out.phase = s.phase ∧
    regValue (railSegment S j n) out.basis = tot % 2 ^ n ∧
    P (decide (2 ^ n ≤ tot)) (regValue ext s.basis) (regValue ext out.basis) ∧
    (∀ q, q ∉ railSegment S j n → q ∉ ext → out.basis q = s.basis q) := by
  induction n generalizing j prev s m with
  | zero =>
    have hp := hpeak prev s m (Or.inl rfl) hanc
    refine ⟨hp.1, by simp [regValue, Nat.mod_one], ?_, fun q _ hqe => hp.2.2 q hqe⟩
    simp only [addLadderWithPeak, railSegment_zero, regValue, Nat.zero_add, Nat.pow_zero]
    cases h : s.basis prev <;> simpa [h] using hp.2.1
  | succ n ih =>
    have h4 : [S j, D j, prev, C j].Nodup := by
      apply nodup_of_subcount (prev :: (railSegment S j (n + 1) ++ railSegment D j (n + 1) ++ railSegment C j (n + 1) ++ ext ++ anc)) _ hn
      intro q; simp only [railSegment_succ, List.count_cons, List.count_append, List.count_nil]; omega
    have hsub_nd : (C j :: (railSegment S (j + 1) n ++ railSegment D (j + 1) n ++ railSegment C (j + 1) n ++ ext ++ anc)).Nodup := by
      apply nodup_of_subcount (prev :: (railSegment S j (n + 1) ++ railSegment D j (n + 1) ++ railSegment C j (n + 1) ++ ext ++ anc)) _ hn
      intro q; simp only [railSegment_succ, List.count_cons, List.count_append]; omega
    have hc_clean : s.basis (C j) = false := hclean (C j) (by simp [railSegment_succ])
    have hdisj : ∀ w, w ∈ [S j, D j, prev, C j] → w ∉ railSegment S (j + 1) n ∧ w ∉ ext := by
      intro w hw
      have hcnt := List.nodup_iff_count_le_one.mp hn w
      simp only [railSegment_succ, List.count_cons, List.count_append] at hcnt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      constructor <;> intro hm
      · have hpos : 1 ≤ (railSegment S (j + 1) n).count w := List.count_pos_iff.mpr hm
        rcases hw with rfl | rfl | rfl | rfl <;> simp at hcnt <;> omega
      · have hpos : 1 ≤ ext.count w := List.count_pos_iff.mpr hm
        rcases hw with rfl | rfl | rfl | rfl <;> simp at hcnt <;> omega
    have hup := adderUp_step (S j) (D j) prev (C j) h4 s [] hc_clean
    set s1 := run [.CX prev (S j), .CX prev (D j), .CCX (S j) (D j) (C j), .CX prev (C j)] [] s
    have hclean1 : ∀ q ∈ railSegment C (j + 1) n, s1.basis q = false := by
      intro q hq
      have hq_not3 : q ∉ [S j, D j, C j] := by
        intro hm
        have hcnt := List.nodup_iff_count_le_one.mp hn q
        simp only [railSegment_succ, List.count_cons, List.count_append] at hcnt
        have hpos : 1 ≤ (railSegment C (j + 1) n).count q := List.count_pos_iff.mpr hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> simp at hcnt <;> omega
      rw [hup.2.2.2.2 q hq_not3]; exact hclean q (by simp [railSegment_succ, hq])
    have hanc1 : ∀ q ∈ anc, s1.basis q = false := by
      intro q hq
      have hq_not3 : q ∉ [S j, D j, C j] := by
        intro hm
        have hcnt := List.nodup_iff_count_le_one.mp hn q
        simp only [railSegment_succ, List.count_cons, List.count_append] at hcnt
        have hpos : 1 ≤ anc.count q := List.count_pos_iff.mpr hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> simp at hcnt <;> omega
      rw [hup.2.2.2.2 q hq_not3]; exact hanc q hq
    have hpeak' : ∀ (cin : Wire) (st : State) (mt : List Bool),
        (cin = C j ∨ cin ∈ railSegment C (j + 1) n) →
        (∀ q ∈ anc, st.basis q = false) →
        let out := run (peak cin) mt st
        out.phase = st.phase ∧ P (st.basis cin) (regValue ext st.basis) (regValue ext out.basis) ∧
        (∀ q ∉ ext, out.basis q = st.basis q) := by
      intro cin st mt hcin ha
      apply hpeak cin st mt _ ha
      rcases hcin with rfl | hC <;> [exact Or.inr (by simp [railSegment_succ]); exact Or.inr (by simp [railSegment_succ, hC])]
    set mm := m.take (measurementCount (addLadderWithPeak S D C (j + 1) n (C j) peak))
    set mt := m.drop (measurementCount (addLadderWithPeak S D C (j + 1) n (C j) peak))
    have hrec := ih (j + 1) (C j) hpeak' s1 mm hsub_nd hclean1 hanc1
    set s2 := run (addLadderWithPeak S D C (j + 1) n (C j) peak) mm s1
    have hs2_S : s2.basis (S j) = (s.basis (S j) ^^ s.basis prev) := by
      rw [hrec.2.2.2 (S j) (hdisj _ (by simp)).1 (hdisj _ (by simp)).2, hup.2.1]
    have hs2_D : s2.basis (D j) = (s.basis (D j) ^^ s.basis prev) := by
      rw [hrec.2.2.2 (D j) (hdisj _ (by simp)).1 (hdisj _ (by simp)).2, hup.2.2.1]
    have hs2_P : s2.basis prev = s.basis prev := by
      have hp_not3 : prev ∉ [S j, D j, C j] := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h4
        simp [Ne.symm h4.1.2.1, Ne.symm h4.2.1.1, h4.2.2.1]
      rw [hrec.2.2.2 prev (hdisj _ (by simp)).1 (hdisj _ (by simp)).2, hup.2.2.2.2 prev hp_not3]
    have hs2_C : s2.basis (C j) = carryBit (s.basis (D j)) (s.basis (S j)) (s.basis prev) := by
      rw [hrec.2.2.2 (C j) (hdisj _ (by simp)).1 (hdisj _ (by simp)).2, hup.2.2.2.1]
    have hdown := adderDown_step (S j) (D j) prev (C j) h4 s2 mt
      (s.basis (S j)) (s.basis (D j)) (s.basis prev) hs2_S hs2_D hs2_P hs2_C
    have hrun_eq : run (addLadderWithPeak S D C j (n + 1) prev peak) m s =
        run [.CX prev (C j), .measureX (C j) [] [.CZ (S j) (D j)], .CX prev (D j), .CX (D j) (S j)] mt s2 :=
      run_triple_mid_meas [.CX prev (S j), .CX prev (D j), .CCX (S j) (D j) (C j), .CX prev (C j)]
        (addLadderWithPeak S D C (j + 1) n (C j) peak)
        [.CX prev (C j), .measureX (C j) [] [.CZ (S j) (D j)], .CX prev (D j), .CX (D j) (S j)] m s rfl
    rw [hrun_eq]
    set out := run [.CX prev (C j), .measureX (C j) [] [.CZ (S j) (D j)], .CX prev (D j), .CX (D j) (S j)] mt s2
    have hseg_S1 : regValue (railSegment S (j + 1) n) s1.basis = regValue (railSegment S (j + 1) n) s.basis := by
      apply regValue_congr; intro q hq
      exact hup.2.2.2.2 q (fun hm => (hdisj q (by simp at hm ⊢; tauto)).1 hq)
    have hseg_D1 : regValue (railSegment D (j + 1) n) s1.basis = regValue (railSegment D (j + 1) n) s.basis := by
      apply regValue_congr; intro q hq
      apply hup.2.2.2.2 q; intro hm
      have hcnt := List.nodup_iff_count_le_one.mp hn q
      simp only [railSegment_succ, List.count_cons, List.count_append] at hcnt
      have hpos : 1 ≤ (railSegment D (j + 1) n).count q := List.count_pos_iff.mpr hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> simp at hcnt <;> omega
    have hseg_Sout : regValue (railSegment S (j + 1) n) out.basis = regValue (railSegment S (j + 1) n) s2.basis := by
      apply regValue_congr; intro q hq
      exact hdown.2.2.2.2 q (fun hm => (hdisj q (by simp at hm ⊢; tauto)).1 hq)
    have hext_s1 : regValue ext s1.basis = regValue ext s.basis := by
      apply regValue_congr; intro q hq
      exact hup.2.2.2.2 q (fun hm => (hdisj q (by simp at hm ⊢; tauto)).2 hq)
    have hext_out : regValue ext out.basis = regValue ext s2.basis := by
      apply regValue_congr; intro q hq
      exact hdown.2.2.2.2 q (fun hm => (hdisj q (by simp at hm ⊢; tauto)).2 hq)
    have hbit_arith : ∀ (d0 s0 p0 : Bool),
        d0.toNat + s0.toNat + p0.toNat = (sumBit d0 s0 p0).toNat + 2 * (carryBit d0 s0 p0).toNat := by
      intro d0 s0 p0; cases d0 <;> cases s0 <;> cases p0 <;> decide
    have hb := hbit_arith (s.basis (D j)) (s.basis (S j)) (s.basis prev)
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    refine ⟨hdown.1.trans (hrec.1.trans hup.1), ?_, ?_, ?_⟩
    · rw [railSegment_succ, regValue_cons, hdown.2.1, hseg_Sout, hrec.2.1, hseg_S1, hseg_D1, hup.2.2.2.1]
      rw [railSegment_succ, regValue_cons, regValue_cons, hpow]
      have hsum_lt : (sumBit (s.basis (D j)) (s.basis (S j)) (s.basis prev)).toNat < 2 := by
        cases sumBit (s.basis (D j)) (s.basis (S j)) (s.basis prev) <;> decide
      have htot :
          (s.basis (D j)).toNat + 2 * regValue (railSegment D (j + 1) n) s.basis +
            ((s.basis (S j)).toNat + 2 * regValue (railSegment S (j + 1) n) s.basis) + (s.basis prev).toNat =
          (sumBit (s.basis (D j)) (s.basis (S j)) (s.basis prev)).toNat +
            2 * (regValue (railSegment D (j + 1) n) s.basis + regValue (railSegment S (j + 1) n) s.basis +
              (carryBit (s.basis (D j)) (s.basis (S j)) (s.basis prev)).toNat) := by omega
      rw [htot, mod_two_mul_bit _ _ _ hsum_lt]
    · have hP := hrec.2.2.1
      rw [hseg_S1, hseg_D1, hup.2.2.2.1, hext_s1, ← hext_out] at hP
      have hcond : decide (2 ^ n ≤ regValue (railSegment D (j + 1) n) s.basis +
            regValue (railSegment S (j + 1) n) s.basis + (carryBit (s.basis (D j)) (s.basis (S j)) (s.basis prev)).toNat) =
          decide (2 ^ (n + 1) ≤ regValue (railSegment D j (n + 1)) s.basis +
            regValue (railSegment S j (n + 1)) s.basis + (s.basis prev).toNat) := by
        rw [railSegment_succ, railSegment_succ, regValue_cons, regValue_cons, hpow]
        have hsum_le : (sumBit (s.basis (D j)) (s.basis (S j)) (s.basis prev)).toNat ≤ 1 := by
          cases sumBit (s.basis (D j)) (s.basis (S j)) (s.basis prev) <;> decide
        by_cases h1 : 2 ^ n ≤ regValue (railSegment D (j + 1) n) s.basis +
          regValue (railSegment S (j + 1) n) s.basis +
          (carryBit (s.basis (D j)) (s.basis (S j)) (s.basis prev)).toNat <;> simp [h1] <;> omega
      rw [hcond] at hP
      exact hP
    · intro q hqS hqe
      have hqSj : q ≠ S j := fun h => hqS (by simp [railSegment_succ, h])
      have hqSrest : q ∉ railSegment S (j + 1) n := fun h => hqS (by simp [railSegment_succ, h])
      by_cases hqD : q = D j
      · subst hqD; exact hdown.2.2.1
      · by_cases hqC : q = C j
        · subst hqC; exact hdown.2.2.2.1.trans hc_clean.symm
        · have hnot3 : q ∉ [S j, D j, C j] := by simp [hqSj, hqD, hqC]
          rw [hdown.2.2.2.2 q hnot3, hrec.2.2.2 q hqSrest hqe, hup.2.2.2.2 q hnot3]

end ECDSAAdd.Entrant.W4_ShadowCodec
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 7c9cce6ba4cabba3) =====
section
-- ===== recut (n1): moved from Q18A (12 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodec
open ECDSAAdd Challenge

def routeHiLoopPack (S D : Nat → Wire) (f4 : Wire) : Nat → Nat → Program
  | _, 0 => []
  | j, n + 1 => [.CCX f4 (D j) (S j), .CX (S j) (D j)] ++ routeHiLoopPack S D f4 (j + 1) n

def routeHiLoopUnpack (S D : Nat → Wire) (f4 : Wire) : Nat → Nat → Program
  | _, 0 => []
  | j, n + 1 => [.CX (S j) (D j), .measureX (S j) [] [.CZ f4 (D j)]] ++ routeHiLoopUnpack S D f4 (j + 1) n

def routeHiPack (L : Layout) (B m : Nat) (f4 sgn : Wire) : Program :=
  [.X f4] ++ routeHiLoopPack L.S L.D f4 (m + 2) (B - m - 3) ++
  [.X f4, .CX sgn (L.D (B - 1)), .CX (L.D (B - 1)) sgn]

def routeHiUnpack (L : Layout) (B m : Nat) (f4 sgn : Wire) : Program :=
  [.CX (L.D (B - 1)) sgn, .CX sgn (L.D (B - 1)), .X f4] ++
  routeHiLoopUnpack L.S L.D f4 (m + 2) (B - m - 3) ++ [.X f4]

theorem routeHiLoopPack_counts (S D : Nat → Wire) (f4 : Wire) (j n : Nat) :
    toffoliCount (routeHiLoopPack S D f4 j n) = n ∧
    measurementCount (routeHiLoopPack S D f4 j n) = 0 := by
  induction n generalizing j with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have h := ih (j + 1)
    change toffoliCount ([.CCX f4 (D j) (S j), .CX (S j) (D j)] ++ routeHiLoopPack S D f4 (j + 1) n) = n + 1 ∧
      measurementCount ([.CCX f4 (D j) (S j), .CX (S j) (D j)] ++ routeHiLoopPack S D f4 (j + 1) n) = 0
    rw [toffoliCount_append, measurementCount_append, h.1, h.2]
    simp [toffoliCount, measurementCount]; omega

theorem routeHiLoopUnpack_counts (S D : Nat → Wire) (f4 : Wire) (j n : Nat) :
    toffoliCount (routeHiLoopUnpack S D f4 j n) = 0 ∧
    measurementCount (routeHiLoopUnpack S D f4 j n) = n := by
  induction n generalizing j with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have h := ih (j + 1)
    change toffoliCount ([.CX (S j) (D j), .measureX (S j) [] [.CZ f4 (D j)]] ++ routeHiLoopUnpack S D f4 (j + 1) n) = 0 ∧
      measurementCount ([.CX (S j) (D j), .measureX (S j) [] [.CZ f4 (D j)]] ++ routeHiLoopUnpack S D f4 (j + 1) n) = n + 1
    rw [toffoliCount_append, measurementCount_append, h.1, h.2]
    simp [toffoliCount, measurementCount]; omega

theorem routeHiPack_counts (L : Layout) (B m : Nat) (f4 sgn : Wire) :
    toffoliCount (routeHiPack L B m f4 sgn) = B - m - 3 ∧
    measurementCount (routeHiPack L B m f4 sgn) = 0 := by
  have hl := routeHiLoopPack_counts L.S L.D f4 (m + 2) (B - m - 3)
  unfold routeHiPack
  rw [toffoliCount_append, toffoliCount_append, measurementCount_append, measurementCount_append, hl.1, hl.2]
  simp [toffoliCount, measurementCount]

theorem routeHiUnpack_counts (L : Layout) (B m : Nat) (f4 sgn : Wire) :
    toffoliCount (routeHiUnpack L B m f4 sgn) = 0 ∧
    measurementCount (routeHiUnpack L B m f4 sgn) = B - m - 3 := by
  have hl := routeHiLoopUnpack_counts L.S L.D f4 (m + 2) (B - m - 3)
  unfold routeHiUnpack
  rw [toffoliCount_append, toffoliCount_append, measurementCount_append, measurementCount_append, hl.1, hl.2]
  simp [toffoliCount, measurementCount]

theorem routeHiLoopPack_valid (S D : Nat → Wire) (f4 : Wire) (j n : Nat)
    (hn : (f4 :: (railSegment S j n ++ railSegment D j n)).Nodup) :
    ProgramValid (routeHiLoopPack S D f4 j n) := by
  induction n generalizing j with
  | zero => intro i hi; simp [routeHiLoopPack] at hi
  | succ n ih =>
    have h1 := List.nodup_cons.mp hn
    have hfS : f4 ≠ S j := fun h => h1.1 (h ▸ List.mem_append_left _ (by simp [railSegment_succ]))
    have hfD : f4 ≠ D j := fun h => h1.1 (h ▸ List.mem_append_right _ (by simp [railSegment_succ]))
    have hSD : S j ≠ D j := (List.nodup_append.mp h1.2).2.2 (S j) (by simp [railSegment_succ]) (D j) (by simp [railSegment_succ])
    have hsub : (f4 :: (railSegment S (j + 1) n ++ railSegment D (j + 1) n)).Nodup := by
      apply nodup_of_subcount (f4 :: (railSegment S j (n + 1) ++ railSegment D j (n + 1))) _ hn
      intro q; simp only [railSegment_succ, List.count_cons, List.count_append]; omega
    rw [routeHiLoopPack, programValid_append]
    refine ⟨?_, ih (j + 1) hsub⟩
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> simp [Challenge.instructionValid, hfS, hfD, hSD, Ne.symm hSD]

theorem routeHiLoopUnpack_valid (S D : Nat → Wire) (f4 : Wire) (j n : Nat)
    (hn : (f4 :: (railSegment S j n ++ railSegment D j n)).Nodup) :
    ProgramValid (routeHiLoopUnpack S D f4 j n) := by
  induction n generalizing j with
  | zero => intro i hi; simp [routeHiLoopUnpack] at hi
  | succ n ih =>
    have h1 := List.nodup_cons.mp hn
    have hfD : f4 ≠ D j := fun h => h1.1 (h ▸ List.mem_append_right _ (by simp [railSegment_succ]))
    have hSD : S j ≠ D j := (List.nodup_append.mp h1.2).2.2 (S j) (by simp [railSegment_succ]) (D j) (by simp [railSegment_succ])
    have hsub : (f4 :: (railSegment S (j + 1) n ++ railSegment D (j + 1) n)).Nodup := by
      apply nodup_of_subcount (f4 :: (railSegment S j (n + 1) ++ railSegment D j (n + 1))) _ hn
      intro q; simp only [railSegment_succ, List.count_cons, List.count_append]; omega
    rw [routeHiLoopUnpack, programValid_append]
    refine ⟨?_, ih (j + 1) hsub⟩
    intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> simp [Challenge.instructionValid, Challenge.correctionValid, hfD, hSD]

theorem routeHiLoopPack_run (S D : Nat → Wire) (f4 : Wire) (j n : Nat) (s : State) (m : List Bool)
    (hn : (f4 :: (railSegment S j n ++ railSegment D j n)).Nodup)
    (hS0 : ∀ q ∈ railSegment S j n, s.basis q = false) :
    let out := run (routeHiLoopPack S D f4 j n) m s
    out.phase = s.phase ∧
    regValue (railSegment S j n) out.basis = (if s.basis f4 then regValue (railSegment D j n) s.basis else 0) ∧
    regValue (railSegment D j n) out.basis = (if s.basis f4 then 0 else regValue (railSegment D j n) s.basis) ∧
    (∀ q, q ∉ railSegment S j n → q ∉ railSegment D j n → out.basis q = s.basis q) := by
  induction n generalizing j s with
  | zero => exact ⟨rfl, by simp [routeHiLoopPack, run, regValue], by simp [routeHiLoopPack, run, regValue], fun _ _ _ => rfl⟩
  | succ n ih =>
    have h1 := List.nodup_cons.mp hn
    have hfS : f4 ≠ S j := fun h => h1.1 (h ▸ List.mem_append_left _ (by simp [railSegment_succ]))
    have hfD : f4 ≠ D j := fun h => h1.1 (h ▸ List.mem_append_right _ (by simp [railSegment_succ]))
    have hSD : S j ≠ D j := (List.nodup_append.mp h1.2).2.2 (S j) (by simp [railSegment_succ]) (D j) (by simp [railSegment_succ])
    have hSj_rest : S j ∉ railSegment S (j + 1) n := (List.nodup_cons.mp (by simpa [railSegment_succ] using (List.nodup_append.mp h1.2).1)).1
    have hDj_rest : D j ∉ railSegment D (j + 1) n := (List.nodup_cons.mp (by simpa [railSegment_succ] using (List.nodup_append.mp h1.2).2.1)).1
    have hSj_Drest : S j ∉ railSegment D (j + 1) n := fun h =>
      (List.nodup_append.mp h1.2).2.2 (S j) (by simp [railSegment_succ]) (S j) (by simp [railSegment_succ, h]) rfl
    have hDj_Srest : D j ∉ railSegment S (j + 1) n := fun h =>
      (List.nodup_append.mp h1.2).2.2 (D j) (by simp [railSegment_succ, h]) (D j) (by simp [railSegment_succ]) rfl
    have hsub : (f4 :: (railSegment S (j + 1) n ++ railSegment D (j + 1) n)).Nodup := by
      apply nodup_of_subcount (f4 :: (railSegment S j (n + 1) ++ railSegment D j (n + 1))) _ hn
      intro q; simp only [railSegment_succ, List.count_cons, List.count_append]; omega
    have hSj0 : s.basis (S j) = false := hS0 (S j) (by simp [railSegment_succ])
    set s1 := run [.CCX f4 (D j) (S j), .CX (S j) (D j)] [] s
    have hs1 : s1.phase = s.phase ∧
        s1.basis (S j) = (if s.basis f4 then s.basis (D j) else false) ∧
        s1.basis (D j) = (if s.basis f4 then false else s.basis (D j)) ∧
        (∀ q, q ≠ S j → q ≠ D j → s1.basis q = s.basis q) := by
      refine ⟨rfl, ?_, ?_, ?_⟩
      · cases hf : s.basis f4 <;> cases hd : s.basis (D j) <;>
          simp [s1, run, writeBit, Function.update, hfS, hfD, hSD, Ne.symm hSD, hSj0, hf, hd]
      · cases hf : s.basis f4 <;> cases hd : s.basis (D j) <;>
          simp [s1, run, writeBit, Function.update, hfS, hfD, hSD, Ne.symm hSD, hSj0, hf, hd]
      · intro q hq1 hq2; simp [s1, run, writeBit, Function.update, hq1, hq2]
    have hS01 : ∀ q ∈ railSegment S (j + 1) n, s1.basis q = false := by
      intro q hq
      rw [hs1.2.2.2 q (fun h => hSj_rest (h ▸ hq)) (fun h => hDj_Srest (h ▸ hq))]
      exact hS0 q (by simp [railSegment_succ, hq])
    have hrec := ih (j + 1) s1 hsub hS01
    have hrun : run (routeHiLoopPack S D f4 j (n + 1)) m s = run (routeHiLoopPack S D f4 (j + 1) n) m s1 :=
      run_append_meas0 [.CCX f4 (D j) (S j), .CX (S j) (D j)] (routeHiLoopPack S D f4 (j + 1) n) m s rfl
    rw [hrun]
    have hf1 : s1.basis f4 = s.basis f4 := hs1.2.2.2 f4 hfS hfD
    have hD1 : regValue (railSegment D (j + 1) n) s1.basis = regValue (railSegment D (j + 1) n) s.basis := by
      apply regValue_congr; intro q hq
      exact hs1.2.2.2 q (fun h => hSj_Drest (h ▸ hq)) (fun h => hDj_rest (h ▸ hq))
    refine ⟨hrec.1.trans hs1.1, ?_, ?_, ?_⟩
    · rw [railSegment_succ, regValue_cons, hrec.2.2.2 (S j) hSj_rest hSj_Drest, hs1.2.1, hrec.2.1, hf1, hD1]
      cases s.basis f4 <;> simp [railSegment_succ, regValue_cons]
    · rw [railSegment_succ, regValue_cons, hrec.2.2.2 (D j) hDj_Srest hDj_rest, hs1.2.2.1, hrec.2.2.1, hf1, hD1]
      cases s.basis f4 <;> simp [railSegment_succ, regValue_cons]
    · intro q hqS hqD
      have hqS' : q ∉ S j :: railSegment S (j + 1) n := by simpa [railSegment_succ] using hqS
      have hqD' : q ∉ D j :: railSegment D (j + 1) n := by simpa [railSegment_succ] using hqD
      have ⟨h1S, h2S⟩ := not_mem_cons_pair hqS'
      have ⟨h1D, h2D⟩ := not_mem_cons_pair hqD'
      rw [hrec.2.2.2 q h2S h2D, hs1.2.2.2 q h1S h1D]

theorem routeHiLoopUnpack_run (S D : Nat → Wire) (f4 : Wire) (j n : Nat) (s : State) (m : List Bool)
    (hn : (f4 :: (railSegment S j n ++ railSegment D j n)).Nodup)
    (hdisj_val : if s.basis f4 then (∀ q ∈ railSegment D j n, s.basis q = false)
                 else (∀ q ∈ railSegment S j n, s.basis q = false)) :
    let out := run (routeHiLoopUnpack S D f4 j n) m s
    out.phase = s.phase ∧
    (∀ q ∈ railSegment S j n, out.basis q = false) ∧
    regValue (railSegment D j n) out.basis =
      (if s.basis f4 then regValue (railSegment S j n) s.basis else regValue (railSegment D j n) s.basis) ∧
    (∀ q, q ∉ railSegment S j n → q ∉ railSegment D j n → out.basis q = s.basis q) := by
  induction n generalizing j s m with
  | zero => exact ⟨rfl, fun _ h => absurd h (List.not_mem_nil), by simp [routeHiLoopUnpack, run, regValue], fun _ _ _ => rfl⟩
  | succ n ih =>
    have h1 := List.nodup_cons.mp hn
    have hfS : f4 ≠ S j := fun h => h1.1 (h ▸ List.mem_append_left _ (by simp [railSegment_succ]))
    have hfD : f4 ≠ D j := fun h => h1.1 (h ▸ List.mem_append_right _ (by simp [railSegment_succ]))
    have hSD : S j ≠ D j := (List.nodup_append.mp h1.2).2.2 (S j) (by simp [railSegment_succ]) (D j) (by simp [railSegment_succ])
    have hSj_rest : S j ∉ railSegment S (j + 1) n := (List.nodup_cons.mp (by simpa [railSegment_succ] using (List.nodup_append.mp h1.2).1)).1
    have hDj_rest : D j ∉ railSegment D (j + 1) n := (List.nodup_cons.mp (by simpa [railSegment_succ] using (List.nodup_append.mp h1.2).2.1)).1
    have hSj_Drest : S j ∉ railSegment D (j + 1) n := fun h =>
      (List.nodup_append.mp h1.2).2.2 (S j) (by simp [railSegment_succ]) (S j) (by simp [railSegment_succ, h]) rfl
    have hDj_Srest : D j ∉ railSegment S (j + 1) n := fun h =>
      (List.nodup_append.mp h1.2).2.2 (D j) (by simp [railSegment_succ, h]) (D j) (by simp [railSegment_succ]) rfl
    have hsub : (f4 :: (railSegment S (j + 1) n ++ railSegment D (j + 1) n)).Nodup := by
      apply nodup_of_subcount (f4 :: (railSegment S j (n + 1) ++ railSegment D j (n + 1))) _ hn
      intro q; simp only [railSegment_succ, List.count_cons, List.count_append]; omega
    set m1 := m.take 1
    set s1 := run [.CX (S j) (D j), .measureX (S j) [] [.CZ f4 (D j)]] m1 s
    have hs1 : s1.phase = s.phase ∧ s1.basis (S j) = false ∧
        s1.basis (D j) = (if s.basis f4 then s.basis (S j) else s.basis (D j)) ∧
        (∀ q, q ≠ S j → q ≠ D j → s1.basis q = s.basis q) := by
      cases hf : s.basis f4
      · have hSj0 : s.basis (S j) = false := by
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdisj_val
          exact hdisj_val (S j) (by simp [railSegment_succ])
        cases hd : s.basis (D j) <;> cases hm : m1.headD false <;>
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp_all [s1, run, measureAndCorrect, ECDSAAdd.correct, writeBit, Function.update,
            hfS, hfD, hSD, Ne.symm hfS, Ne.symm hfD, Ne.symm hSD]
      · have hDj0 : s.basis (D j) = false := by
          simp only [hf, ↓reduceIte] at hdisj_val
          exact hdisj_val (D j) (by simp [railSegment_succ])
        cases hs : s.basis (S j) <;> cases hm : m1.headD false <;>
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp_all [s1, run, measureAndCorrect, ECDSAAdd.correct, writeBit, Function.update,
            hfS, hfD, hSD, Ne.symm hfS, Ne.symm hfD, Ne.symm hSD]
    have hf1 : s1.basis f4 = s.basis f4 := hs1.2.2.2 f4 hfS hfD
    have hdisj1 : if s1.basis f4 then (∀ q ∈ railSegment D (j + 1) n, s1.basis q = false)
                  else (∀ q ∈ railSegment S (j + 1) n, s1.basis q = false) := by
      rw [hf1]
      cases hf : s.basis f4
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hdisj_val ⊢
        intro q hq
        rw [hs1.2.2.2 q (fun h => hSj_rest (h ▸ hq)) (fun h => hDj_Srest (h ▸ hq))]
        exact hdisj_val q (by simp [railSegment_succ, hq])
      · simp only [hf, ↓reduceIte] at hdisj_val ⊢
        intro q hq
        rw [hs1.2.2.2 q (fun h => hSj_Drest (h ▸ hq)) (fun h => hDj_rest (h ▸ hq))]
        exact hdisj_val q (by simp [railSegment_succ, hq])
    have hrec := ih (j + 1) s1 (m.drop 1) hsub hdisj1
    have hrun : run (routeHiLoopUnpack S D f4 j (n + 1)) m s =
        run (routeHiLoopUnpack S D f4 (j + 1) n) (m.drop 1) s1 := by
      change run ([.CX (S j) (D j), .measureX (S j) [] [.CZ f4 (D j)]] ++ routeHiLoopUnpack S D f4 (j + 1) n) m s = _
      rw [run_append]; rfl
    rw [hrun]
    have hS1 : regValue (railSegment S (j + 1) n) s1.basis = regValue (railSegment S (j + 1) n) s.basis := by
      apply regValue_congr; intro q hq
      exact hs1.2.2.2 q (fun h => hSj_rest (h ▸ hq)) (fun h => hDj_Srest (h ▸ hq))
    have hD1 : regValue (railSegment D (j + 1) n) s1.basis = regValue (railSegment D (j + 1) n) s.basis := by
      apply regValue_congr; intro q hq
      exact hs1.2.2.2 q (fun h => hSj_Drest (h ▸ hq)) (fun h => hDj_rest (h ▸ hq))
    refine ⟨hrec.1.trans hs1.1, ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp (by simpa [railSegment_succ] using hq) with rfl | hqr
      · rw [hrec.2.2.2 (S j) hSj_rest hSj_Drest, hs1.2.1]
      · exact hrec.2.1 q hqr
    · rw [railSegment_succ, regValue_cons, hrec.2.2.2 (D j) hDj_Srest hDj_rest, hs1.2.2.1, hrec.2.2.1, hf1, hS1, hD1]
      cases s.basis f4 <;> simp [railSegment_succ, regValue_cons]
    · intro q hqS hqD
      have hqS' : q ∉ S j :: railSegment S (j + 1) n := by simpa [railSegment_succ] using hqS
      have hqD' : q ∉ D j :: railSegment D (j + 1) n := by simpa [railSegment_succ] using hqD
      have ⟨h1S, h2S⟩ := not_mem_cons_pair hqS'
      have ⟨h1D, h2D⟩ := not_mem_cons_pair hqD'
      rw [hrec.2.2.2 q h2S h2D, hs1.2.2.2 q h1S h1D]

end ECDSAAdd.Entrant.W4_ShadowCodec
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 867291f737e62080) =====
section
-- ===== recut (n1): moved from Q18A (3 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodec
open ECDSAAdd Challenge

def constGeRec (A anc : List Wire) (K : Nat) (f3 f4 cur : Wire) : Program :=
  match A, anc with
  | [], _ => [.CCX f3 cur f4]
  | a :: as, w :: ws =>
      if K % 2 = 0 then
        [.CCX a cur w] ++ constGeRec as ws (K / 2) f3 f4 w ++
          [.measureX w [] [.CZ a cur]]
      else
        [.X a, .X cur, .CCX a cur w, .X w, .X cur, .X a] ++
        constGeRec as ws (K / 2) f3 f4 w ++
        [.X a, .X cur, .X w, .measureX w [] [.CZ a cur], .X cur, .X a]
  | _ :: _, [] => []

def constGeSkip (A anc : List Wire) (K : Nat) (f3 f4 : Wire) : Program :=
  match A, anc with
  | [], _ => []
  | a :: as, _ :: ws =>
      if K % 2 = 0 then constGeSkip as ws (K / 2) f3 f4
      else constGeRec as ws (K / 2) f3 f4 a
  | _ :: _, [] => []

def constGeToggle (L : Layout) (B m : Nat) (f3 f4 : Wire) : Program :=
  let nb := bitWidth B
  let K := 2 ^ nb - (m + 1)
  constGeSkip (reg L.A nb) (reg L.C nb) K f3 f4

end ECDSAAdd.Entrant.W4_ShadowCodec
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 64c360374f8b7c2a) =====
section
-- ===== recut (n1): moved from Q18A (6 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodec
open ECDSAAdd Challenge

theorem constGeRec_valid : ∀ (A anc : List Wire) (K : Nat) (f3 f4 cur : Wire),
    ([f3, f4, cur] ++ A ++ anc).Nodup → ProgramValid (constGeRec A anc K f3 f4 cur)
  | [], _, _, f3, f4, cur, hn => by
      have h3 : [f3, f4, cur].Nodup := by
        apply nodup_of_subcount ([f3, f4, cur] ++ [] ++ _) _ hn
        intro q; simp only [List.count_cons, List.count_append, List.count_nil]; omega
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, not_false_eq_true, and_true] at h3
      intro i hi; simp only [constGeRec, List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi
      simp [Challenge.instructionValid, h3.1.1, h3.1.2, Ne.symm h3.2]
  | a :: as, w :: ws, K, f3, f4, cur, hn => by
      have h5 : [f3, f4, cur, a, w].Nodup := by
        apply nodup_of_subcount ([f3, f4, cur] ++ (a :: as) ++ (w :: ws)) _ hn
        intro q; simp only [List.count_cons, List.count_append, List.count_nil]; omega
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, not_false_eq_true, and_true] at h5
      obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _⟩, ⟨hca, hcw⟩, haw⟩ := h5
      have hsub : ([f3, f4, w] ++ as ++ ws).Nodup := by
        apply nodup_of_subcount ([f3, f4, cur] ++ (a :: as) ++ (w :: ws)) _ hn
        intro q; simp only [List.count_cons, List.count_append, List.count_nil]; omega
      unfold constGeRec
      split_ifs
      · rw [programValid_append, programValid_append]
        refine ⟨⟨?_, constGeRec_valid as ws (K / 2) f3 f4 w hsub⟩, ?_⟩
        · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi
          simp [Challenge.instructionValid, Ne.symm hca, haw, hcw]
        · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi
          simp [Challenge.instructionValid, Challenge.correctionValid, Ne.symm hca]
      · rw [programValid_append, programValid_append]
        refine ⟨⟨?_, constGeRec_valid as ws (K / 2) f3 f4 w hsub⟩, ?_⟩
        · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Challenge.instructionValid, Ne.symm hca, haw, hcw]
        · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Challenge.instructionValid, Challenge.correctionValid, Ne.symm hca]
  | _ :: _, [], _, _, _, _, _ => by intro i hi; simp [constGeRec] at hi

theorem constGeSkip_valid : ∀ (A anc : List Wire) (K : Nat) (f3 f4 : Wire),
    ([f3, f4] ++ A ++ anc).Nodup → ProgramValid (constGeSkip A anc K f3 f4)
  | [], _, _, _, _, _ => by intro i hi; simp [constGeSkip] at hi
  | a :: as, w :: ws, K, f3, f4, hn => by
      unfold constGeSkip
      split_ifs
      · apply constGeSkip_valid as ws (K / 2) f3 f4
        apply nodup_of_subcount ([f3, f4] ++ (a :: as) ++ (w :: ws)) _ hn
        intro q; simp only [List.count_cons, List.count_append, List.count_nil]; omega
      · apply constGeRec_valid as ws (K / 2) f3 f4 a
        apply nodup_of_subcount ([f3, f4] ++ (a :: as) ++ (w :: ws)) _ hn
        intro q; simp only [List.count_cons, List.count_append, List.count_nil]; omega
  | _ :: _, [], _, _, _, _ => by intro i hi; simp [constGeSkip] at hi

theorem constGeToggle_valid (L : Layout) (B m : Nat) (f3 f4 : Wire)
    (hn : ([f3, f4] ++ reg L.A (bitWidth B) ++ reg L.C (bitWidth B)).Nodup) :
    ProgramValid (constGeToggle L B m f3 f4) :=
  constGeSkip_valid _ _ _ _ _ hn

theorem constGeRec_run : ∀ (A anc : List Wire) (K : Nat) (f3 f4 cur : Wire) (s : State) (m : List Bool),
    A.length ≤ anc.length →
    ([f3, f4, cur] ++ A ++ anc).Nodup →
    (∀ q ∈ anc.take A.length, s.basis q = false) →
    let out := run (constGeRec A anc K f3 f4 cur) m s
    out.phase = s.phase ∧
    out.basis f4 = (s.basis f4 ^^ (s.basis f3 &&
      decide (2 ^ A.length ≤ regValue A s.basis + K % 2 ^ A.length + (s.basis cur).toNat))) ∧
    (∀ q, q ≠ f4 → out.basis q = s.basis q)
  | [], _, K, f3, f4, cur, s, m, _, hn, _ => by
      refine ⟨rfl, ?_, ?_⟩
      · cases hcur : s.basis cur <;> simp [constGeRec, run, regValue, writeBit, Function.update, hcur, Nat.mod_one]
      · intro q hq; simp [constGeRec, run, writeBit, Function.update, hq]
  | a :: as, w :: ws, K, f3, f4, cur, s, m, hlen, hn, hclean => by
      have hw0 : s.basis w = false := hclean w (by simp)
      have hsub_nd : ([f3, f4, w] ++ as ++ ws).Nodup := by
        apply nodup_of_subcount ([f3, f4, cur] ++ (a :: as) ++ (w :: ws)) _ hn
        intro q; simp only [List.count_cons, List.count_append, List.count_nil]; omega
      have h5 : [f3, f4, cur, a, w].Nodup := by
        apply nodup_of_subcount ([f3, f4, cur] ++ (a :: as) ++ (w :: ws)) _ hn
        intro q; simp only [List.count_cons, List.count_append, List.count_nil]; omega
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, not_false_eq_true, and_true] at h5
      obtain ⟨⟨h34, h3c, h3a, h3w⟩, ⟨h4c, h4a, h4w⟩, ⟨hca, hcw⟩, haw⟩ := h5
      have hpow : 2 ^ (a :: as).length = 2 * 2 ^ as.length := by
        simp [List.length_cons, Nat.pow_succ, Nat.mul_comm]
      have hKsplit : K % (2 * 2 ^ as.length) = K % 2 + 2 * ((K / 2) % 2 ^ as.length) := by
        have hdiv := Nat.mod_mul_right_div_self K 2 (2 ^ as.length)
        have hmod2 : (K % (2 * 2 ^ as.length)) % 2 = K % 2 :=
          Nat.mod_mod_of_dvd K (Nat.dvd_mul_right 2 (2 ^ as.length))
        have hdm := (Nat.div_add_mod (K % (2 * 2 ^ as.length)) 2).symm
        omega
      by_cases hK : K % 2 = 0
      · set s1 := run [.CCX a cur w] [] s
        have hs1_w : s1.basis w = (s.basis a && s.basis cur) := by
          simp [s1, run, writeBit, Function.update, hw0]
        have hs1_oth : ∀ q, q ≠ w → s1.basis q = s.basis q := by
          intro q hq; simp [s1, run, writeBit, Function.update, hq]
        have hcl1 : ∀ q ∈ ws.take as.length, s1.basis q = false := by
          intro q hq
          have hqw : q ≠ w := by
            have hcnt := List.nodup_iff_count_le_one.mp hn q
            simp only [List.count_cons, List.count_append] at hcnt
            have hp : 1 ≤ ws.count q := List.count_pos_iff.mpr (List.mem_of_mem_take hq)
            intro heq; subst heq; simp at hcnt; omega
          rw [hs1_oth q hqw]; exact hclean q (by simp [List.take]; exact Or.inr hq)
        set mm := m.take (measurementCount (constGeRec as ws (K / 2) f3 f4 w))
        set mt := m.drop (measurementCount (constGeRec as ws (K / 2) f3 f4 w))
        have ih := constGeRec_run as ws (K / 2) f3 f4 w s1 mm (by simp at hlen ⊢; omega) hsub_nd hcl1
        set s2 := run (constGeRec as ws (K / 2) f3 f4 w) mm s1
        have hrun' : run (constGeRec (a :: as) (w :: ws) K f3 f4 cur) m s =
            run [.measureX w [] [.CZ a cur]] mt s2 := by
          rw [constGeRec, if_pos hK]
          exact run_triple_mid_meas [.CCX a cur w] (constGeRec as ws (K / 2) f3 f4 w)
            [.measureX w [] [.CZ a cur]] m s rfl
        rw [hrun']
        have hs2_w : s2.basis w = (s.basis a && s.basis cur) := by rw [ih.2.2 w (Ne.symm h4w), hs1_w]
        have hs2_a : s2.basis a = s.basis a := by rw [ih.2.2 a (Ne.symm h4a), hs1_oth a haw]
        have hs2_c : s2.basis cur = s.basis cur := by rw [ih.2.2 cur (Ne.symm h4c), hs1_oth cur hcw]
        have hs2_as : regValue as s1.basis = regValue as s.basis := by
          apply regValue_congr; intro q hq
          apply hs1_oth q; intro heq
          have hcnt := List.nodup_iff_count_le_one.mp hn q
          simp only [List.count_cons, List.count_append] at hcnt
          have hp : 1 ≤ as.count q := List.count_pos_iff.mpr hq
          rw [heq] at hcnt hp; simp at hcnt; omega
        have hpop :
            let out := run [.measureX w [] [.CZ a cur]] mt s2
            out.phase = s2.phase ∧ out.basis w = false ∧ (∀ q, q ≠ w → out.basis q = s2.basis q) := by
          cases ha : s.basis a <;> cases hc : s.basis cur <;> cases hm : mt.headD false <;>
            refine ⟨?_, ?_, ?_⟩ <;>
            simp_all [run, measureAndCorrect, ECDSAAdd.correct, writeBit, Function.update,
              haw, hcw, Ne.symm haw, Ne.symm hcw]
        refine ⟨hpop.1.trans ih.1, ?_, ?_⟩
        · rw [hpop.2.2 f4 h4w, ih.2.1, hs1_oth f4 h4w, hs1_oth f3 h3w, hs1_w, hs2_as, regValue_cons, hpow, hKsplit, hK]
          cases s.basis a <;> cases s.basis cur <;> simp only [Bool.false_and, Bool.true_and,
            Bool.toNat_false, Bool.toNat_true] <;>
          · congr 2; by_cases h1 : 2 ^ as.length ≤ regValue as s.basis + (K / 2) % 2 ^ as.length + 1 <;>
              by_cases h2 : 2 ^ as.length ≤ regValue as s.basis + (K / 2) % 2 ^ as.length <;>
              simp_all <;> omega
        · intro q hq4
          by_cases hqw : q = w
          · subst hqw; exact hpop.2.1.trans hw0.symm
          · rw [hpop.2.2 q hqw, ih.2.2 q hq4, hs1_oth q hqw]
      · have hK1 : K % 2 = 1 := by omega
        set s1 := run [.X a, .X cur, .CCX a cur w, .X w, .X cur, .X a] [] s
        have hs1_w : s1.basis w = (s.basis a || s.basis cur) := by
          cases ha : s.basis a <;> cases hc : s.basis cur <;>
            simp [s1, run, writeBit, Function.update, hw0, hca, hcw, haw, Ne.symm hca, Ne.symm hcw, Ne.symm haw, ha, hc]
        have hs1_oth : ∀ q, q ≠ w → s1.basis q = s.basis q := by
          intro q hq
          by_cases hqa : q = a
          · subst hqa; simp [s1, run, writeBit, Function.update, hca, hcw, haw, Ne.symm hca, Ne.symm hcw, Ne.symm haw]
          · by_cases hqc : q = cur
            · subst hqc; simp [s1, run, writeBit, Function.update, hca, hcw, haw, Ne.symm hca, Ne.symm hcw, Ne.symm haw]
            · simp [s1, run, writeBit, Function.update, hq, hqa, hqc]
        have hcl1 : ∀ q ∈ ws.take as.length, s1.basis q = false := by
          intro q hq
          have hqw : q ≠ w := by
            have hcnt := List.nodup_iff_count_le_one.mp hn q
            simp only [List.count_cons, List.count_append] at hcnt
            have hp : 1 ≤ ws.count q := List.count_pos_iff.mpr (List.mem_of_mem_take hq)
            intro heq; subst heq; simp at hcnt; omega
          rw [hs1_oth q hqw]; exact hclean q (by simp [List.take]; exact Or.inr hq)
        set mm := m.take (measurementCount (constGeRec as ws (K / 2) f3 f4 w))
        set mt := m.drop (measurementCount (constGeRec as ws (K / 2) f3 f4 w))
        have ih := constGeRec_run as ws (K / 2) f3 f4 w s1 mm (by simp at hlen ⊢; omega) hsub_nd hcl1
        set s2 := run (constGeRec as ws (K / 2) f3 f4 w) mm s1
        have hrun' : run (constGeRec (a :: as) (w :: ws) K f3 f4 cur) m s =
            run [.X a, .X cur, .X w, .measureX w [] [.CZ a cur], .X cur, .X a] mt s2 := by
          rw [constGeRec, if_neg hK]
          exact run_triple_mid_meas [.X a, .X cur, .CCX a cur w, .X w, .X cur, .X a]
            (constGeRec as ws (K / 2) f3 f4 w)
            [.X a, .X cur, .X w, .measureX w [] [.CZ a cur], .X cur, .X a] m s rfl
        rw [hrun']
        have hs2_w : s2.basis w = (s.basis a || s.basis cur) := by rw [ih.2.2 w (Ne.symm h4w), hs1_w]
        have hs2_a : s2.basis a = s.basis a := by rw [ih.2.2 a (Ne.symm h4a), hs1_oth a haw]
        have hs2_c : s2.basis cur = s.basis cur := by rw [ih.2.2 cur (Ne.symm h4c), hs1_oth cur hcw]
        have hs2_as : regValue as s1.basis = regValue as s.basis := by
          apply regValue_congr; intro q hq
          apply hs1_oth q; intro heq
          have hcnt := List.nodup_iff_count_le_one.mp hn q
          simp only [List.count_cons, List.count_append] at hcnt
          have hp : 1 ≤ as.count q := List.count_pos_iff.mpr hq
          rw [heq] at hcnt hp; simp at hcnt; omega
        have hpop :
            let out := run [.X a, .X cur, .X w, .measureX w [] [.CZ a cur], .X cur, .X a] mt s2
            out.phase = s2.phase ∧ out.basis w = false ∧ (∀ q, q ≠ w → out.basis q = s2.basis q) := by
          refine ⟨?_, ?_, ?_⟩
          · cases ha : s.basis a <;> cases hc : s.basis cur <;> cases hm : mt.headD false <;>
              simp_all [run, measureAndCorrect, ECDSAAdd.correct, writeBit, Function.update,
                hca, hcw, haw, Ne.symm hca, Ne.symm hcw, Ne.symm haw]
          · cases ha : s.basis a <;> cases hc : s.basis cur <;> cases hm : mt.headD false <;>
              simp_all [run, measureAndCorrect, ECDSAAdd.correct, writeBit, Function.update,
                hca, hcw, haw, Ne.symm hca, Ne.symm hcw, Ne.symm haw]
          · intro q hqw
            by_cases hqa : q = a
            · subst hqa
              cases ha : s.basis q <;> cases hc : s.basis cur <;> cases hm : mt.headD false <;>
                simp_all [run, measureAndCorrect, ECDSAAdd.correct, writeBit, Function.update,
                  hca, hcw, haw, Ne.symm hca, Ne.symm hcw, Ne.symm haw]
            · by_cases hqc : q = cur
              · subst hqc
                cases ha : s.basis a <;> cases hc : s.basis q <;> cases hm : mt.headD false <;>
                  simp_all [run, measureAndCorrect, ECDSAAdd.correct, writeBit, Function.update,
                    hca, hcw, haw, Ne.symm hca, Ne.symm hcw, Ne.symm haw]
              · simp [run, measureAndCorrect, ECDSAAdd.correct, writeBit, Function.update, hqw, hqa, hqc]
        refine ⟨hpop.1.trans ih.1, ?_, ?_⟩
        · rw [hpop.2.2 f4 h4w, ih.2.1, hs1_oth f4 h4w, hs1_oth f3 h3w, hs1_w, hs2_as, regValue_cons, hpow, hKsplit, hK1]
          cases s.basis a <;> cases s.basis cur <;> simp only [Bool.false_or, Bool.true_or,
            Bool.toNat_false, Bool.toNat_true] <;>
          · congr 2; by_cases h1 : 2 ^ as.length ≤ regValue as s.basis + (K / 2) % 2 ^ as.length + 1 <;>
              by_cases h2 : 2 ^ as.length ≤ regValue as s.basis + (K / 2) % 2 ^ as.length <;>
              simp_all <;> omega
        · intro q hq4
          by_cases hqw : q = w
          · subst hqw; exact hpop.2.1.trans hw0.symm
          · rw [hpop.2.2 q hqw, ih.2.2 q hq4, hs1_oth q hqw]
  | _ :: _, [], _, _, _, _, _, _, hlen, _, _ => by simp at hlen

theorem constGeSkip_run : ∀ (A anc : List Wire) (K : Nat) (f3 f4 : Wire) (s : State) (m : List Bool),
    A.length ≤ anc.length →
    ([f3, f4] ++ A ++ anc).Nodup →
    (∀ q ∈ anc.take A.length, s.basis q = false) →
    let out := run (constGeSkip A anc K f3 f4) m s
    out.phase = s.phase ∧
    out.basis f4 = (s.basis f4 ^^ (s.basis f3 &&
      decide (2 ^ A.length ≤ regValue A s.basis + K % 2 ^ A.length))) ∧
    (∀ q, q ≠ f4 → out.basis q = s.basis q)
  | [], _, _, _, _, s, _, _, _, _ => ⟨rfl, by simp [constGeSkip, run, regValue, Nat.mod_one], fun _ _ => rfl⟩
  | a :: as, w :: ws, K, f3, f4, s, m, hlen, hn, hclean => by
      have hpow : 2 ^ (a :: as).length = 2 * 2 ^ as.length := by
        simp [List.length_cons, Nat.pow_succ, Nat.mul_comm]
      have hKsplit : K % (2 * 2 ^ as.length) = K % 2 + 2 * ((K / 2) % 2 ^ as.length) := by
        have hdiv := Nat.mod_mul_right_div_self K 2 (2 ^ as.length)
        have hmod2 : (K % (2 * 2 ^ as.length)) % 2 = K % 2 :=
          Nat.mod_mod_of_dvd K (Nat.dvd_mul_right 2 (2 ^ as.length))
        have hdm := (Nat.div_add_mod (K % (2 * 2 ^ as.length)) 2).symm
        omega
      by_cases hK : K % 2 = 0
      · have hsub_nd : ([f3, f4] ++ as ++ ws).Nodup := by
          apply nodup_of_subcount ([f3, f4] ++ (a :: as) ++ (w :: ws)) _ hn
          intro q; simp only [List.count_cons, List.count_append, List.count_nil]; omega
        have hcl1 : ∀ q ∈ ws.take as.length, s.basis q = false := fun q hq =>
          hclean q (by simp [List.take]; exact Or.inr hq)
        have ih := constGeSkip_run as ws (K / 2) f3 f4 s m (by simp at hlen ⊢; omega) hsub_nd hcl1
        simp only [constGeSkip, if_pos hK]
        refine ⟨ih.1, ?_, ih.2.2⟩
        rw [ih.2.1, regValue_cons, hpow, hKsplit, hK]
        cases s.basis a <;> simp only [Bool.toNat_false, Bool.toNat_true] <;>
        · congr 2; by_cases h1 : 2 ^ as.length ≤ regValue as s.basis + (K / 2) % 2 ^ as.length <;>
            simp_all <;> omega
      · have hK1 : K % 2 = 1 := by omega
        have hsub_nd : ([f3, f4, a] ++ as ++ ws).Nodup := by
          apply nodup_of_subcount ([f3, f4] ++ (a :: as) ++ (w :: ws)) _ hn
          intro q; simp only [List.count_cons, List.count_append, List.count_nil]; omega
        have hcl1 : ∀ q ∈ ws.take as.length, s.basis q = false := fun q hq =>
          hclean q (by simp [List.take]; exact Or.inr hq)
        have hrec := constGeRec_run as ws (K / 2) f3 f4 a s m (by simp at hlen ⊢; omega) hsub_nd hcl1
        simp only [constGeSkip, if_neg hK]
        refine ⟨hrec.1, ?_, hrec.2.2⟩
        rw [hrec.2.1, regValue_cons, hpow, hKsplit, hK1]
        cases s.basis a <;> simp only [Bool.toNat_false, Bool.toNat_true] <;>
        · congr 2; by_cases h1 : 2 ^ as.length ≤ regValue as s.basis + (K / 2) % 2 ^ as.length + 1 <;>
            by_cases h2 : 2 ^ as.length ≤ regValue as s.basis + (K / 2) % 2 ^ as.length <;>
            simp_all <;> omega
  | _ :: _, [], _, _, _, _, _, hlen, _, _ => by simp at hlen

theorem constGeToggle_run (L : Layout) (B m : Nat) (f3 f4 : Wire) (s : State) (mt : List Bool)
    (hmb : m + 1 ≤ 2 ^ bitWidth B)
    (hn : ([f3, f4] ++ reg L.A (bitWidth B) ++ reg L.C (bitWidth B)).Nodup)
    (hclean : ∀ q ∈ reg L.C (bitWidth B), s.basis q = false) :
    let out := run (constGeToggle L B m f3 f4) mt s
    out.phase = s.phase ∧
    out.basis f4 = (s.basis f4 ^^ (s.basis f3 && decide (m + 1 ≤ regValue (reg L.A (bitWidth B)) s.basis))) ∧
    (∀ q, q ≠ f4 → out.basis q = s.basis q) := by
  have hskip := constGeSkip_run (reg L.A (bitWidth B)) (reg L.C (bitWidth B))
    (2 ^ bitWidth B - (m + 1)) f3 f4 s mt (by simp) hn (fun q hq => hclean q (List.mem_of_mem_take hq))
  unfold constGeToggle
  refine ⟨hskip.1, ?_, hskip.2.2⟩
  rw [hskip.2.1, reg_length]
  have hlt : regValue (reg L.A (bitWidth B)) s.basis < 2 ^ bitWidth B := by
    simpa [reg_length] using regValue_lt (reg L.A (bitWidth B)) s.basis
  have hmod : (2 ^ bitWidth B - (m + 1)) % 2 ^ bitWidth B = 2 ^ bitWidth B - (m + 1) := by
    apply Nat.mod_eq_of_lt; omega
  rw [hmod]
  congr 2
  by_cases h : m + 1 ≤ regValue (reg L.A (bitWidth B)) s.basis <;> simp [h] <;> omega

end ECDSAAdd.Entrant.W4_ShadowCodec
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src be00505c3a585c79) =====
section
-- ===== recut (n1): moved from Q18A (7 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodec
open ECDSAAdd Challenge

def lowOrient (letter : Wire) (L : Layout) (m : Nat) : Program :=
  swapRegs letter (reg L.S (m + 2)) (reg L.D (m + 2))

def lowPackSubDec (L : Layout) (B m : Nat) (sgn : Wire) : Program :=
  cxIntoL sgn (reg L.D (m + 2)) ++
  xOnL (reg L.S (m + 2)) ++
  addLadderWithPeak L.S L.D L.C 0 (m + 2) sgn
    (fun cin => decChain (railSegment L.D (m + 2) (B - m - 2)) (railSegment L.S (m + 2) (B - m - 3)) cin) ++
  xOnL (reg L.S (m + 2)) ++ [.X (L.S 0)]

def lowUnpackAddInc (L : Layout) (B m : Nat) (sgn : Wire) : Program :=
  [.X (L.S 0)] ++
  addLadderWithPeak L.S L.D L.C 0 (m + 2) sgn
    (fun cin => incChain (railSegment L.D (m + 2) (B - m - 2)) (railSegment L.S (m + 2) (B - m - 3)) cin) ++
  cxIntoL sgn (reg L.D (m + 2))

def shadowPackPre (L : Layout) (B m : Nat) (letter f4 sgn : Wire) : Program :=
  lowOrient letter L m ++ lowPackSubDec L B m sgn ++ routeHiPack L B m f4 sgn

def shadowUnpackPost (L : Layout) (B m : Nat) (letter f4 sgn : Wire) : Program :=
  routeHiUnpack L B m f4 sgn ++ lowUnpackAddInc L B m sgn ++ lowOrient letter L m

theorem lowPackSubDec_counts (L : Layout) (B m : Nat) (sgn : Wire) (hBm : m + 3 ≤ B) :
    toffoliCount (lowPackSubDec L B m sgn) = B - 1 ∧
    measurementCount (lowPackSubDec L B m sgn) = B - 1 := by
  have hdec : ∀ w,
      toffoliCount (decChain (railSegment L.D (m + 2) (B - m - 2)) (railSegment L.S (m + 2) (B - m - 3)) w) = B - m - 3 ∧
      measurementCount (decChain (railSegment L.D (m + 2) (B - m - 2)) (railSegment L.S (m + 2) (B - m - 3)) w) = B - m - 3 := by
    intro w; simpa [railSegment] using decChain_counts (railSegment L.D (m + 2) (B - m - 2))
      (railSegment L.S (m + 2) (B - m - 3)) w (by simp [railSegment]; omega)
  have hlad := addLadderWithPeak_counts L.S L.D L.C 0 (m + 2) sgn _ (B - m - 3) (B - m - 3) hdec
  have hcx := cxIntoL_counts sgn (reg L.D (m + 2))
  have hx := xOnL_counts (reg L.S (m + 2))
  simp only [lowPackSubDec, toffoliCount_append, measurementCount_append, toffoliCount,
    measurementCount, hcx.1, hcx.2, hx.1, hx.2, hlad.1, hlad.2]
  omega

theorem lowUnpackAddInc_counts (L : Layout) (B m : Nat) (sgn : Wire) (hBm : m + 3 ≤ B) :
    toffoliCount (lowUnpackAddInc L B m sgn) = B - 1 ∧
    measurementCount (lowUnpackAddInc L B m sgn) = B - 1 := by
  have hinc : ∀ w,
      toffoliCount (incChain (railSegment L.D (m + 2) (B - m - 2)) (railSegment L.S (m + 2) (B - m - 3)) w) = B - m - 3 ∧
      measurementCount (incChain (railSegment L.D (m + 2) (B - m - 2)) (railSegment L.S (m + 2) (B - m - 3)) w) = B - m - 3 := by
    intro w; simpa [railSegment] using incChain_counts (railSegment L.D (m + 2) (B - m - 2))
      (railSegment L.S (m + 2) (B - m - 3)) w (by simp [railSegment]; omega)
  have hlad := addLadderWithPeak_counts L.S L.D L.C 0 (m + 2) sgn _ (B - m - 3) (B - m - 3) hinc
  have hcx := cxIntoL_counts sgn (reg L.D (m + 2))
  simp only [lowUnpackAddInc, toffoliCount_append, measurementCount_append, toffoliCount,
    measurementCount, hcx.1, hcx.2, hlad.1, hlad.2]
  omega

end ECDSAAdd.Entrant.W4_ShadowCodec
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 55190a7df5b746fe) =====
section
-- ===== recut (n1): moved from Q18A (5 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodec
open ECDSAAdd Challenge

/-- Key Wire-Budget Theorem: `lowPackSubDec` ONLY touches carry wires `L.C[0..m+1]` (width `m + 2`),
    NEVER `L.C[m+2..B-3]`! Therefore `d_pack = 0` at every checkpoint down to `Q = 1,460`! -/
theorem lowPackSubDec_wires_bounded (L : Layout) (B m : Nat) (sgn : Wire) (hBm : m + 3 ≤ B) :
    ∀ q ∈ wires (lowPackSubDec L B m sgn),
      q = sgn ∨ q ∈ reg L.S B ∨ q ∈ reg L.D B ∨ q ∈ reg L.C (m + 2) := by
  intro q hq
  have hSsub : ∀ (a b : Nat), a + b ≤ B → ∀ x ∈ railSegment L.S a b, x ∈ reg L.S B := by
    intro a b hab x hx
    simp only [railSegment, List.mem_map, List.mem_range'] at hx
    obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := hx
    simp only [reg, List.mem_map, List.mem_range]; exact ⟨i, by omega, rfl⟩
  have hDsub : ∀ (a b : Nat), a + b ≤ B → ∀ x ∈ railSegment L.D a b, x ∈ reg L.D B := by
    intro a b hab x hx
    simp only [railSegment, List.mem_map, List.mem_range'] at hx
    obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := hx
    simp only [reg, List.mem_map, List.mem_range]; exact ⟨i, by omega, rfl⟩
  simp only [lowPackSubDec, wires_append, Finset.mem_union] at hq
  rcases hq with (((hq | hq) | hq) | hq) | hq
  · rcases cxIntoL_wires sgn (reg L.D (m + 2)) q hq with rfl | hD
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl (hDsub 0 (m + 2) (by omega) q (by rwa [← reg_eq_railSegment]))))
  · exact Or.inr (Or.inl (hSsub 0 (m + 2) (by omega) q (by rw [← reg_eq_railSegment]; exact xOnL_wires _ q hq)))
  · rcases addLadderWithPeak_wires L.S L.D L.C 0 (m + 2) sgn _ q hq with rfl | hS | hD | hC | ⟨w, hw, hqw⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (hSsub 0 (m + 2) (by omega) q hS))
    · exact Or.inr (Or.inr (Or.inl (hDsub 0 (m + 2) (by omega) q hD)))
    · exact Or.inr (Or.inr (Or.inr (by rwa [reg_eq_railSegment])))
    · rcases decChain_wires _ _ w q hqw with rfl | hD | hS
      · rcases hw with rfl | hC
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (by rwa [reg_eq_railSegment])))
      · exact Or.inr (Or.inr (Or.inl (hDsub (m + 2) (B - m - 2) (by omega) q hD)))
      · exact Or.inr (Or.inl (hSsub (m + 2) (B - m - 3) (by omega) q hS))
  · exact Or.inr (Or.inl (hSsub 0 (m + 2) (by omega) q (by rw [← reg_eq_railSegment]; exact xOnL_wires _ q hq)))
  · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at hq
    subst hq
    exact Or.inr (Or.inl (by simp only [reg, List.mem_map, List.mem_range]; exact ⟨0, by omega, rfl⟩))

theorem shadowPackPre_valid (L : Layout) (B m : Nat) (letter f4 sgn : Wire) (hBm : m + 3 ≤ B)
    (hn : ([letter, f4, sgn] ++ reg L.S B ++ reg L.D B ++ reg L.C (m + 2)).Nodup) :
    ProgramValid (shadowPackPre L B m letter f4 sgn) := by
  have hSsub_c : ∀ q (a b : Nat), a + b ≤ B → (railSegment L.S a b).count q ≤ (reg L.S B).count q := by
    intro q a b hab
    have heq : reg L.S B = railSegment L.S 0 a ++ railSegment L.S a b ++ railSegment L.S (a + b) (B - (a + b)) := by
      calc reg L.S B = railSegment L.S 0 ((a + b) + (B - (a + b))) := by rw [reg_eq_railSegment, Nat.add_sub_of_le hab]
        _ = railSegment L.S 0 (a + b) ++ railSegment L.S (a + b) (B - (a + b)) := by rw [railSegment_append, Nat.zero_add]
        _ = railSegment L.S 0 a ++ railSegment L.S a b ++ railSegment L.S (a + b) (B - (a + b)) := by rw [railSegment_append, Nat.zero_add]
    rw [heq]; simp only [List.count_append]; omega
  have hDsub_c : ∀ q (a b : Nat), a + b ≤ B → (railSegment L.D a b).count q ≤ (reg L.D B).count q := by
    intro q a b hab
    have heq : reg L.D B = railSegment L.D 0 a ++ railSegment L.D a b ++ railSegment L.D (a + b) (B - (a + b)) := by
      calc reg L.D B = railSegment L.D 0 ((a + b) + (B - (a + b))) := by rw [reg_eq_railSegment, Nat.add_sub_of_le hab]
        _ = railSegment L.D 0 (a + b) ++ railSegment L.D (a + b) (B - (a + b)) := by rw [railSegment_append, Nat.zero_add]
        _ = railSegment L.D 0 a ++ railSegment L.D a b ++ railSegment L.D (a + b) (B - (a + b)) := by rw [railSegment_append, Nat.zero_add]
    rw [heq]; simp only [List.count_append]; omega
  have hsgn_not_D : sgn ∉ reg L.D (m + 2) := by
    intro hm
    have hcnt := List.nodup_iff_count_le_one.mp hn sgn
    have hp : 1 ≤ (reg L.D (m + 2)).count sgn := List.count_pos_iff.mpr hm
    have hd := hDsub_c sgn 0 (m + 2) (by omega)
    rw [← reg_eq_railSegment] at hd
    simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at hcnt; omega
  have hsgn_ne_DB : sgn ≠ L.D (B - 1) := by
    intro heq
    have hcnt := List.nodup_iff_count_le_one.mp hn sgn
    have hmem : L.D (B - 1) ∈ reg L.D B := by
      simp only [reg, List.mem_map, List.mem_range]; exact ⟨B - 1, by omega, rfl⟩
    have hp : 1 ≤ (reg L.D B).count sgn := List.count_pos_iff.mpr (heq ▸ hmem)
    simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at hcnt; omega
  unfold shadowPackPre lowOrient lowPackSubDec routeHiPack
  simp only [programValid_append]
  refine ⟨⟨?_, ⟨⟨⟨⟨cxIntoL_valid sgn _ hsgn_not_D, xOnL_valid _⟩, ?_⟩, xOnL_valid _⟩, ?_⟩⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · apply swapRegs_valid
    apply nodup_of_subcount _ _ hn
    intro q; simp only [List.count_cons, List.count_append]
    have h1 := hSsub_c q 0 (m + 2) (by omega); rw [← reg_eq_railSegment] at h1
    have h2 := hDsub_c q 0 (m + 2) (by omega); rw [← reg_eq_railSegment] at h2
    omega
  · apply addLadderWithPeak_valid
    · apply nodup_of_subcount _ _ hn
      intro q; simp only [List.count_cons, List.count_append]
      have h1 := hSsub_c q 0 (m + 2) (by omega)
      have h2 := hDsub_c q 0 (m + 2) (by omega)
      rw [reg_eq_railSegment L.C]; omega
    · intro w hw
      apply decChain_valid
      apply nodup_of_subcount _ _ hn
      intro q; simp only [List.count_cons, List.count_append]
      have h1 := hSsub_c q (m + 2) (B - m - 3) (by omega)
      have h2 := hDsub_c q (m + 2) (B - m - 2) (by omega)
      rcases hw with rfl | hC
      · omega
      · have hcw : (if w == q then 1 else 0) ≤ (reg L.C (m + 2)).count q := by
          split_ifs with heq
          · have : q = w := (beq_iff_eq.mp heq).symm
            subst this; exact List.count_pos_iff.mpr (by rwa [reg_eq_railSegment])
          · omega
        omega
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · apply routeHiLoopPack_valid
    apply nodup_of_subcount _ _ hn
    intro q; simp only [List.count_cons, List.count_append]
    have h1 := hSsub_c q (m + 2) (B - m - 3) (by omega)
    have h2 := hDsub_c q (m + 2) (B - m - 3) (by omega)
    omega
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> simp [Challenge.instructionValid, hsgn_ne_DB, Ne.symm hsgn_ne_DB]

theorem shadowUnpackPost_valid (L : Layout) (B m : Nat) (letter f4 sgn : Wire) (hBm : m + 3 ≤ B)
    (hn : ([letter, f4, sgn] ++ reg L.S B ++ reg L.D B ++ reg L.C (m + 2)).Nodup) :
    ProgramValid (shadowUnpackPost L B m letter f4 sgn) := by
  have hSsub_c : ∀ q (a b : Nat), a + b ≤ B → (railSegment L.S a b).count q ≤ (reg L.S B).count q := by
    intro q a b hab
    have heq : reg L.S B = railSegment L.S 0 a ++ railSegment L.S a b ++ railSegment L.S (a + b) (B - (a + b)) := by
      calc reg L.S B = railSegment L.S 0 ((a + b) + (B - (a + b))) := by rw [reg_eq_railSegment, Nat.add_sub_of_le hab]
        _ = railSegment L.S 0 (a + b) ++ railSegment L.S (a + b) (B - (a + b)) := by rw [railSegment_append, Nat.zero_add]
        _ = railSegment L.S 0 a ++ railSegment L.S a b ++ railSegment L.S (a + b) (B - (a + b)) := by rw [railSegment_append, Nat.zero_add]
    rw [heq]; simp only [List.count_append]; omega
  have hDsub_c : ∀ q (a b : Nat), a + b ≤ B → (railSegment L.D a b).count q ≤ (reg L.D B).count q := by
    intro q a b hab
    have heq : reg L.D B = railSegment L.D 0 a ++ railSegment L.D a b ++ railSegment L.D (a + b) (B - (a + b)) := by
      calc reg L.D B = railSegment L.D 0 ((a + b) + (B - (a + b))) := by rw [reg_eq_railSegment, Nat.add_sub_of_le hab]
        _ = railSegment L.D 0 (a + b) ++ railSegment L.D (a + b) (B - (a + b)) := by rw [railSegment_append, Nat.zero_add]
        _ = railSegment L.D 0 a ++ railSegment L.D a b ++ railSegment L.D (a + b) (B - (a + b)) := by rw [railSegment_append, Nat.zero_add]
    rw [heq]; simp only [List.count_append]; omega
  have hsgn_not_D : sgn ∉ reg L.D (m + 2) := by
    intro hm
    have hcnt := List.nodup_iff_count_le_one.mp hn sgn
    have hp : 1 ≤ (reg L.D (m + 2)).count sgn := List.count_pos_iff.mpr hm
    have hd := hDsub_c sgn 0 (m + 2) (by omega)
    rw [← reg_eq_railSegment] at hd
    simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at hcnt; omega
  have hsgn_ne_DB : sgn ≠ L.D (B - 1) := by
    intro heq
    have hcnt := List.nodup_iff_count_le_one.mp hn sgn
    have hmem : L.D (B - 1) ∈ reg L.D B := by
      simp only [reg, List.mem_map, List.mem_range]; exact ⟨B - 1, by omega, rfl⟩
    have hp : 1 ≤ (reg L.D B).count sgn := List.count_pos_iff.mpr (heq ▸ hmem)
    simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at hcnt; omega
  unfold shadowUnpackPost lowOrient lowUnpackAddInc routeHiUnpack
  simp only [programValid_append]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, cxIntoL_valid sgn _ hsgn_not_D⟩⟩, ?_⟩
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> simp [Challenge.instructionValid, hsgn_ne_DB, Ne.symm hsgn_ne_DB]
  · apply routeHiLoopUnpack_valid
    apply nodup_of_subcount _ _ hn
    intro q; simp only [List.count_cons, List.count_append]
    have h1 := hSsub_c q (m + 2) (B - m - 3) (by omega)
    have h2 := hDsub_c q (m + 2) (B - m - 3) (by omega)
    omega
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi; trivial
  · apply addLadderWithPeak_valid
    · apply nodup_of_subcount _ _ hn
      intro q; simp only [List.count_cons, List.count_append]
      have h1 := hSsub_c q 0 (m + 2) (by omega)
      have h2 := hDsub_c q 0 (m + 2) (by omega)
      rw [reg_eq_railSegment L.C]; omega
    · intro w hw
      apply incChain_valid
      apply nodup_of_subcount _ _ hn
      intro q; simp only [List.count_cons, List.count_append]
      have h1 := hSsub_c q (m + 2) (B - m - 3) (by omega)
      have h2 := hDsub_c q (m + 2) (B - m - 2) (by omega)
      rcases hw with rfl | hC
      · omega
      · have hcw : (if w == q then 1 else 0) ≤ (reg L.C (m + 2)).count q := by
          split_ifs with heq
          · have : q = w := (beq_iff_eq.mp heq).symm
            subst this; exact List.count_pos_iff.mpr (by rwa [reg_eq_railSegment])
          · omega
        omega
  · apply swapRegs_valid
    apply nodup_of_subcount _ _ hn
    intro q; simp only [List.count_cons, List.count_append]
    have h1 := hSsub_c q 0 (m + 2) (by omega); rw [← reg_eq_railSegment] at h1
    have h2 := hDsub_c q 0 (m + 2) (by omega); rw [← reg_eq_railSegment] at h2
    omega

theorem regValue_flip (ws : List Wire) (b b' : BasisState)
    (hb : ∀ q ∈ ws, b' q = !b q) :
    regValue ws b' + regValue ws b = 2 ^ ws.length - 1 := by
  induction ws with
  | nil => simp [regValue]
  | cons w ws ih =>
    have h1w := hb w List.mem_cons_self
    have iht := ih (fun q hq => hb q (List.mem_cons_of_mem _ hq))
    rw [regValue_cons, regValue_cons, h1w]
    have hpow : 2 ^ (w :: ws).length = 2 * 2 ^ ws.length := by
      simp [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ ws.length := Nat.one_le_two_pow
    rw [hpow]; cases b w <;> simp <;> omega

theorem regValue_xor_const (ws : List Wire) (b b' : BasisState) (c : Bool)
    (hb : ∀ q ∈ ws, b' q = (b q ^^ c)) :
    regValue ws b' = if c then 2 ^ ws.length - 1 - regValue ws b else regValue ws b := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply regValue_congr; intro q hq; simpa using hb q hq
  · simp only [↓reduceIte]
    have hsum := regValue_flip ws b b' (fun q hq => by simpa using hb q hq)
    omega

end ECDSAAdd.Entrant.W4_ShadowCodec
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 654d36e0819902d4) =====
section
-- ===== recut (n1): moved from Q18A (4 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodec
open ECDSAAdd Challenge

theorem railSegment_count_le (f : Nat → Wire) (B a b : Nat) (hab : a + b ≤ B) (q : Wire) :
    (railSegment f a b).count q ≤ (reg f B).count q := by
  have heq : reg f B = railSegment f 0 a ++ railSegment f a b ++ railSegment f (a + b) (B - (a + b)) := by
    calc reg f B = railSegment f 0 ((a + b) + (B - (a + b))) := by rw [reg_eq_railSegment, Nat.add_sub_of_le hab]
      _ = railSegment f 0 (a + b) ++ railSegment f (a + b) (B - (a + b)) := by rw [railSegment_append, Nat.zero_add]
      _ = railSegment f 0 a ++ railSegment f a b ++ railSegment f (a + b) (B - (a + b)) := by rw [railSegment_append, Nat.zero_add]
  rw [heq]; simp only [List.count_append]; omega

theorem reg_split_at (f : Nat → Wire) (B k : Nat) (hk : k ≤ B) :
    reg f B = reg f k ++ railSegment f k (B - k) := by
  calc reg f B = railSegment f 0 (k + (B - k)) := by rw [reg_eq_railSegment, Nat.add_sub_of_le hk]
    _ = railSegment f 0 k ++ railSegment f k (B - k) := by rw [railSegment_append, Nat.zero_add]
    _ = reg f k ++ railSegment f k (B - k) := by rw [reg_eq_railSegment]

/-- End-to-End Operational Semantics of `lowPackSubDec`:
    using ONLY `L.C[0..m+1]` carries (and clean `L.S[m+2..B-2]` as carries for the high decrement),
    maps oriented `(S_lo, D_lo, S_hi, σ)` to `(v_lo - 1, D'_lo, (S_hi - borrow) mod 2^(B-m-2), σ)`
    with `L.S 0 = false`, `L.C[0..m+1] = 0`, `L.S[m+2..B-1] = 0`, and zero phase change! -/
theorem lowPackSubDec_run (L : Layout) (B m : Nat) (sgn : Wire) (s : State) (mt : List Bool)
    (hBm : m + 3 ≤ B)
    (hn : (sgn :: (reg L.S B ++ reg L.D B ++ reg L.C (m + 2))).Nodup)
    (hS_hi0 : ∀ q ∈ railSegment L.S (m + 2) (B - m - 3), s.basis q = false)
    (hC0 : ∀ q ∈ reg L.C (m + 2), s.basis q = false)
    (hv_odd : (s.basis (L.S 0) ^^ s.basis (L.D 0)) = true) :
    let S_lo := regValue (reg L.S (m + 2)) s.basis
    let D_lo := regValue (reg L.D (m + 2)) s.basis
    let S_hi := regValue (railSegment L.D (m + 2) (B - m - 2)) s.basis
    let σ := s.basis sgn
    let D'_lo := if σ then 2 ^ (m + 2) - 1 - D_lo else D_lo
    let v_lo := (S_lo + 2 ^ (m + 2) - D'_lo - σ.toNat) % 2 ^ (m + 2)
    let out := run (lowPackSubDec L B m sgn) mt s
    out.phase = s.phase ∧
    out.basis (L.S 0) = false ∧
    regValue (reg L.S (m + 2)) out.basis + 1 = v_lo ∧
    regValue (reg L.D (m + 2)) out.basis = D'_lo ∧
    regValue (railSegment L.D (m + 2) (B - m - 2)) out.basis =
      (S_hi + 2 ^ (B - m - 2) - (decide (S_lo < D'_lo + σ.toNat)).toNat) % 2 ^ (B - m - 2) ∧
    (∀ q, q ∉ reg L.S (m + 2) → q ∉ reg L.D B → out.basis q = s.basis q) := by
  have hS_split : reg L.S B = reg L.S (m + 2) ++ railSegment L.S (m + 2) (B - m - 2) := by
    simpa [Nat.sub_sub] using reg_split_at L.S B (m + 2) (by omega)
  have hD_split : reg L.D B = reg L.D (m + 2) ++ railSegment L.D (m + 2) (B - m - 2) := by
    simpa [Nat.sub_sub] using reg_split_at L.D B (m + 2) (by omega)
  have hnd_cx : (sgn :: reg L.D (m + 2)).Nodup := by
    apply nodup_of_subcount _ _ hn
    intro q; simp only [List.count_cons, List.count_append]
    have := railSegment_count_le L.D B 0 (m + 2) (by omega) q
    rw [← reg_eq_railSegment] at this; omega
  have hnd_xS : (reg L.S (m + 2)).Nodup := by
    apply nodup_of_subcount _ _ hn
    intro q; simp only [List.count_cons, List.count_append]
    have := railSegment_count_le L.S B 0 (m + 2) (by omega) q
    rw [← reg_eq_railSegment] at this; omega
  have hnd_lad : (sgn :: (railSegment L.S 0 (m + 2) ++ railSegment L.D 0 (m + 2) ++
      railSegment L.C 0 (m + 2) ++ railSegment L.D (m + 2) (B - m - 2) ++
      railSegment L.S (m + 2) (B - m - 3))).Nodup := by
    apply nodup_of_subcount _ _ hn
    intro q; simp only [List.count_cons, List.count_append]
    have hS1 : (railSegment L.S 0 (m + 2)).count q + (railSegment L.S (m + 2) (B - m - 3)).count q ≤ (reg L.S B).count q := by
      rw [hS_split, List.count_append, ← reg_eq_railSegment]
      have htail : railSegment L.S (m + 2) (B - m - 2) = railSegment L.S (m + 2) (B - m - 3) ++ railSegment L.S (B - 1) 1 := by
        rw [show B - m - 2 = (B - m - 3) + 1 by omega, railSegment_append, show m + 2 + (B - m - 3) = B - 1 by omega]
      rw [htail, List.count_append]; omega
    have hD1 : (railSegment L.D 0 (m + 2)).count q + (railSegment L.D (m + 2) (B - m - 2)).count q = (reg L.D B).count q := by
      rw [hD_split, List.count_append, ← reg_eq_railSegment]
    simp only [← reg_eq_railSegment] at hS1 hD1 ⊢; omega
  have hdisj_SD : ∀ q, q ∈ reg L.S (m + 2) → q ∉ reg L.D (m + 2) := by
    intro q hS hD
    have hcnt := List.nodup_iff_count_le_one.mp hn q
    have h1 : 1 ≤ (reg L.S B).count q := List.count_pos_iff.mpr (by rw [hS_split]; exact List.mem_append_left _ hS)
    have h2 : 1 ≤ (reg L.D B).count q := List.count_pos_iff.mpr (by rw [hD_split]; exact List.mem_append_left _ hD)
    simp only [List.count_cons, List.count_append] at hcnt; omega
  have hdisj_DS : ∀ q, q ∈ reg L.D (m + 2) → q ∉ reg L.S (m + 2) := fun q hD hS => hdisj_SD q hS hD
  have hdisj_Dhi_Dlo : ∀ q, q ∈ railSegment L.D (m + 2) (B - m - 2) → q ∉ reg L.D (m + 2) := by
    intro q hhi hlo
    have hcnt := List.nodup_iff_count_le_one.mp hn q
    rw [hD_split] at hcnt
    have h1 : 1 ≤ (reg L.D (m + 2)).count q := List.count_pos_iff.mpr hlo
    have h2 : 1 ≤ (railSegment L.D (m + 2) (B - m - 2)).count q := List.count_pos_iff.mpr hhi
    simp only [List.count_cons, List.count_append] at hcnt; omega
  have hdisj_Dhi_Slo : ∀ q, q ∈ railSegment L.D (m + 2) (B - m - 2) → q ∉ reg L.S (m + 2) := by
    intro q hhi hlo
    have hcnt := List.nodup_iff_count_le_one.mp hn q
    have h1 : 1 ≤ (reg L.S B).count q := List.count_pos_iff.mpr (by rw [hS_split]; exact List.mem_append_left _ hlo)
    have h2 : 1 ≤ (reg L.D B).count q := List.count_pos_iff.mpr (by rw [hD_split]; exact List.mem_append_right _ hhi)
    simp only [List.count_cons, List.count_append] at hcnt; omega
  have hsgn_not_D : sgn ∉ reg L.D (m + 2) := (List.nodup_cons.mp hnd_cx).1
  have hsgn_not_S : sgn ∉ reg L.S (m + 2) := by
    intro hm; have hcnt := List.nodup_iff_count_le_one.mp hn sgn
    have h1 : 1 ≤ (reg L.S B).count sgn := List.count_pos_iff.mpr (by rw [hS_split]; exact List.mem_append_left _ hm)
    simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at hcnt; omega
  -- Stage 1: cxIntoL sgn (reg L.D (m + 2))
  set s1 := run (cxIntoL sgn (reg L.D (m + 2))) [] s
  have h1 := cxIntoL_run sgn (reg L.D (m + 2)) hnd_cx s []
  -- Stage 2: xOnL (reg L.S (m + 2))
  set s2 := run (xOnL (reg L.S (m + 2))) [] s1
  have h2 := xOnL_run (reg L.S (m + 2)) hnd_xS s1 []
  -- Stage 3: addLadderWithPeak
  let peakP := fun cin => decChain (railSegment L.D (m + 2) (B - m - 2)) (railSegment L.S (m + 2) (B - m - 3)) cin
  let lad := addLadderWithPeak L.S L.D L.C 0 (m + 2) sgn peakP
  set m_lad := mt.take (measurementCount lad)
  set m_post := mt.drop (measurementCount lad)
  have hC_s2 : ∀ q ∈ railSegment L.C 0 (m + 2), s2.basis q = false := by
    intro q hq; rw [← reg_eq_railSegment] at hq
    have hqS : q ∉ reg L.S (m + 2) := by
      intro hm; have hcnt := List.nodup_iff_count_le_one.mp hn q
      have h1' : 1 ≤ (reg L.S B).count q := List.count_pos_iff.mpr (by rw [hS_split]; exact List.mem_append_left _ hm)
      have h2' : 1 ≤ (reg L.C (m + 2)).count q := List.count_pos_iff.mpr hq
      simp only [List.count_cons, List.count_append] at hcnt; omega
    have hqD : q ∉ reg L.D (m + 2) := by
      intro hm; have hcnt := List.nodup_iff_count_le_one.mp hn q
      have h1' : 1 ≤ (reg L.D B).count q := List.count_pos_iff.mpr (by rw [hD_split]; exact List.mem_append_left _ hm)
      have h2' : 1 ≤ (reg L.C (m + 2)).count q := List.count_pos_iff.mpr hq
      simp only [List.count_cons, List.count_append] at hcnt; omega
    rw [h2.2.2 q hqS, h1.2.2 q hqD, hC0 q hq]
  have hShi_s2 : ∀ q ∈ railSegment L.S (m + 2) (B - m - 3), s2.basis q = false := by
    intro q hq
    have hq_in_Shi : q ∈ railSegment L.S (m + 2) (B - m - 2) := by
      rw [show B - m - 2 = (B - m - 3) + 1 by omega, railSegment_append]
      exact List.mem_append_left _ hq
    have hqS : q ∉ reg L.S (m + 2) := by
      intro hm; have hcnt := List.nodup_iff_count_le_one.mp hn q; rw [hS_split] at hcnt
      have h1' : 1 ≤ (reg L.S (m + 2)).count q := List.count_pos_iff.mpr hm
      have h2' : 1 ≤ (railSegment L.S (m + 2) (B - m - 2)).count q := List.count_pos_iff.mpr hq_in_Shi
      simp only [List.count_cons, List.count_append] at hcnt; omega
    have hqD : q ∉ reg L.D (m + 2) := by
      intro hm; have hcnt := List.nodup_iff_count_le_one.mp hn q
      have h1' : 1 ≤ (reg L.S B).count q := List.count_pos_iff.mpr (by rw [hS_split]; exact List.mem_append_right _ hq_in_Shi)
      have h2' : 1 ≤ (reg L.D B).count q := List.count_pos_iff.mpr (by rw [hD_split]; exact List.mem_append_left _ hm)
      simp only [List.count_cons, List.count_append] at hcnt; omega
    rw [h2.2.2 q hqS, h1.2.2 q hqD, hS_hi0 q hq]
  have hpeak_run : ∀ (cin : Wire) (st : State) (m' : List Bool),
      (cin = sgn ∨ cin ∈ railSegment L.C 0 (m + 2)) →
      (∀ q ∈ railSegment L.S (m + 2) (B - m - 3), st.basis q = false) →
      let out := run (peakP cin) m' st
      out.phase = st.phase ∧
      regValue (railSegment L.D (m + 2) (B - m - 2)) out.basis =
        (regValue (railSegment L.D (m + 2) (B - m - 2)) st.basis + 2 ^ (B - m - 2) - (st.basis cin).toNat) % 2 ^ (B - m - 2) ∧
      (∀ q ∉ railSegment L.D (m + 2) (B - m - 2), out.basis q = st.basis q) := by
    intro cin st m' hcin ha
    have hnd_dec : (cin :: (railSegment L.D (m + 2) (B - m - 2) ++ railSegment L.S (m + 2) (B - m - 3))).Nodup := by
      apply nodup_of_subcount _ _ hnd_lad
      intro q; simp only [List.count_cons, List.count_append]
      rcases hcin with rfl | hC
      · omega
      · have hcw : (if cin == q then 1 else 0) ≤ (railSegment L.C 0 (m + 2)).count q := by
          split_ifs with heq
          · have : q = cin := (beq_iff_eq.mp heq).symm; subst this; exact List.count_pos_iff.mpr hC
          · omega
        omega
    have hd := decChain_run (railSegment L.D (m + 2) (B - m - 2)) (railSegment L.S (m + 2) (B - m - 3))
      cin st m' (by simp [railSegment]; omega) hnd_dec (fun q hq => ha q (List.mem_of_mem_take hq))
    simpa [railSegment] using hd
  have h3 := addLadderWithPeak_run L.S L.D L.C 0 (m + 2) sgn peakP
    (railSegment L.D (m + 2) (B - m - 2)) (railSegment L.S (m + 2) (B - m - 3))
    (fun cv hiIn hiOut => hiOut = (hiIn + 2 ^ (B - m - 2) - cv.toNat) % 2 ^ (B - m - 2))
    hpeak_run s2 m_lad hnd_lad hC_s2 hShi_s2
  set s3 := run lad m_lad s2
  -- Stage 4: xOnL (reg L.S (m + 2))
  set s4 := run (xOnL (reg L.S (m + 2))) [] s3
  have h4 := xOnL_run (reg L.S (m + 2)) hnd_xS s3 []
  -- Stage 5: [.X (L.S 0)]
  set s5 := run [.X (L.S 0)] m_post s4
  have hrun_eq : run (lowPackSubDec L B m sgn) mt s = s5 := by
    unfold lowPackSubDec
    simp only [List.append_assoc]
    rw [run_append_meas0 _ _ mt s (cxIntoL_counts _ _).2]
    rw [run_append_meas0 _ _ mt s1 (xOnL_counts _).2]
    rw [run_append]
    exact run_append_meas0 _ _ m_post s3 (xOnL_counts _).2
  rw [hrun_eq]
  -- Evaluate register values cleanly
  have hD_s1 : regValue (reg L.D (m + 2)) s1.basis =
      if s.basis sgn then 2 ^ (m + 2) - 1 - regValue (reg L.D (m + 2)) s.basis else regValue (reg L.D (m + 2)) s.basis := by
    simpa [reg_length] using regValue_xor_const (reg L.D (m + 2)) s.basis s1.basis (s.basis sgn) h1.2.1
  have hD_s2 : regValue (reg L.D (m + 2)) s2.basis = regValue (reg L.D (m + 2)) s1.basis :=
    regValue_congr _ (fun q hq => h2.2.2 q (hdisj_DS q hq))
  have hS_s1 : regValue (reg L.S (m + 2)) s1.basis = regValue (reg L.S (m + 2)) s.basis :=
    regValue_congr _ (fun q hq => h1.2.2 q (hdisj_SD q hq))
  have hS_s2 : regValue (reg L.S (m + 2)) s2.basis + regValue (reg L.S (m + 2)) s.basis = 2 ^ (m + 2) - 1 := by
    have := regValue_flip (reg L.S (m + 2)) s1.basis s2.basis h2.2.1
    simpa [reg_length, hS_s1] using this
  have hsgn_s2 : s2.basis sgn = s.basis sgn := by rw [h2.2.2 sgn hsgn_not_S, h1.2.2 sgn hsgn_not_D]
  have hShi_s2_val : regValue (railSegment L.D (m + 2) (B - m - 2)) s2.basis =
      regValue (railSegment L.D (m + 2) (B - m - 2)) s.basis := by
    apply regValue_congr; intro q hq
    rw [h2.2.2 q (hdisj_Dhi_Slo q hq), h1.2.2 q (hdisj_Dhi_Dlo q hq)]
  have hS4_sum : regValue (reg L.S (m + 2)) s4.basis + regValue (reg L.S (m + 2)) s3.basis = 2 ^ (m + 2) - 1 := by
    simpa [reg_length] using regValue_flip (reg L.S (m + 2)) s3.basis s4.basis h4.2.1
  set M := 2 ^ (m + 2)
  set Slo := regValue (reg L.S (m + 2)) s.basis
  set Dlo := regValue (reg L.D (m + 2)) s.basis
  set D'lo := if s.basis sgn then M - 1 - Dlo else Dlo
  set σN := (s.basis sgn).toNat
  have hSlo_lt : Slo < M := by simpa [reg_length] using regValue_lt (reg L.S (m + 2)) s.basis
  have hDlo_lt : Dlo < M := by simpa [reg_length] using regValue_lt (reg L.D (m + 2)) s.basis
  have hD'lo_lt : D'lo < M := by dsimp only [D'lo]; cases s.basis sgn <;> simp <;> omega
  have hσ_le : σN ≤ 1 := by dsimp only [σN]; cases s.basis sgn <;> decide
  have hS3_eq : regValue (reg L.S (m + 2)) s3.basis = (D'lo + (M - 1 - Slo) + σN) % M := by
    have h := h3.2.1; rw [← reg_eq_railSegment, ← reg_eq_railSegment, hD_s2, hD_s1, hsgn_s2] at h
    rw [h]; congr 1; omega
  have hS4_eq : regValue (reg L.S (m + 2)) s4.basis = (Slo + M - D'lo - σN) % M := by
    by_cases hlt : Slo < D'lo + σN
    · have hge : M ≤ D'lo + (M - 1 - Slo) + σN := by omega
      have hlt2 : D'lo + (M - 1 - Slo) + σN < 2 * M := by omega
      have hmod1 : (D'lo + (M - 1 - Slo) + σN) % M = D'lo + (M - 1 - Slo) + σN - M := by
        calc (D'lo + (M - 1 - Slo) + σN) % M
            = ((D'lo + (M - 1 - Slo) + σN - M) + M) % M := by congr 1; omega
          _ = (D'lo + (M - 1 - Slo) + σN - M) % M := Nat.add_mod_right _ _
          _ = D'lo + (M - 1 - Slo) + σN - M := Nat.mod_eq_of_lt (by omega)
      have hmod2 : (Slo + M - D'lo - σN) % M = Slo + M - D'lo - σN := Nat.mod_eq_of_lt (by omega)
      omega
    · have hmod1 : (D'lo + (M - 1 - Slo) + σN) % M = D'lo + (M - 1 - Slo) + σN := Nat.mod_eq_of_lt (by omega)
      have hmod2 : (Slo + M - D'lo - σN) % M = Slo - D'lo - σN := by
        calc (Slo + M - D'lo - σN) % M
            = ((Slo - D'lo - σN) + M) % M := by congr 1; omega
          _ = (Slo - D'lo - σN) % M := Nat.add_mod_right _ _
          _ = Slo - D'lo - σN := Nat.mod_eq_of_lt (by omega)
      omega
  have hM_even : M % 2 = 0 := by
    have : M = 2 * 2 ^ (m + 1) := by simp [M, Nat.pow_succ, Nat.mul_comm]
    omega
  have hSlo_b0 : Slo % 2 = (s.basis (L.S 0)).toNat := by
    have hcons : reg L.S (m + 2) = L.S 0 :: railSegment L.S 1 (m + 1) := by
      rw [reg_eq_railSegment, railSegment_succ]
    change regValue (reg L.S (m + 2)) s.basis % 2 = _
    rw [hcons, regValue_cons]; cases s.basis (L.S 0) <;> simp
  have hDlo_b0 : Dlo % 2 = (s.basis (L.D 0)).toNat := by
    have hcons : reg L.D (m + 2) = L.D 0 :: railSegment L.D 1 (m + 1) := by
      rw [reg_eq_railSegment, railSegment_succ]
    change regValue (reg L.D (m + 2)) s.basis % 2 = _
    rw [hcons, regValue_cons]; cases s.basis (L.D 0) <;> simp
  have hS4_odd : regValue (reg L.S (m + 2)) s4.basis % 2 = 1 := by
    rw [hS4_eq]
    have hmod_par : ((Slo + M - D'lo - σN) % M) % 2 = (Slo + M - D'lo - σN) % 2 :=
      Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hM_even)
    rw [hmod_par]
    cases hσ : s.basis sgn <;> cases hs0 : s.basis (L.S 0) <;> cases hd0 : s.basis (L.D 0) <;>
      simp only [hσ, hs0, hd0, D'lo, σN, ↓reduceIte, Bool.false_eq_true, Bool.toNat_false,
        Bool.toNat_true, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true] at hv_odd hSlo_b0 hDlo_b0 ⊢ <;>
      omega
  have hS4_b0 : s4.basis (L.S 0) = true := by
    have hcons : reg L.S (m + 2) = L.S 0 :: railSegment L.S 1 (m + 1) := by
      rw [reg_eq_railSegment, railSegment_succ]
    rw [hcons, regValue_cons] at hS4_odd
    cases h : s4.basis (L.S 0) <;> simp [h] at hS4_odd ⊢
  have hS5_b0 : s5.basis (L.S 0) = false := by
    simp [s5, run, writeBit, Function.update, hS4_b0]
  have hS5_val : regValue (reg L.S (m + 2)) s5.basis + 1 = (Slo + M - D'lo - σN) % M := by
    have hcons : reg L.S (m + 2) = L.S 0 :: railSegment L.S 1 (m + 1) := by
      rw [reg_eq_railSegment, railSegment_succ]
    have hS0_not_rest : L.S 0 ∉ railSegment L.S 1 (m + 1) :=
      (List.nodup_cons.mp (hcons ▸ hnd_xS)).1
    have hrest : regValue (railSegment L.S 1 (m + 1)) s5.basis = regValue (railSegment L.S 1 (m + 1)) s4.basis := by
      apply regValue_congr; intro q hq
      have hne : q ≠ L.S 0 := fun h => hS0_not_rest (h ▸ hq)
      simp [s5, run, writeBit, Function.update, hne]
    rw [← hS4_eq, hcons, regValue_cons, regValue_cons, hS5_b0, hS4_b0, hrest]; simp; omega
  have hS0_mem : L.S 0 ∈ reg L.S (m + 2) := by
    simp only [reg, List.mem_map, List.mem_range]; exact ⟨0, by omega, rfl⟩
  have hD_s5 : regValue (reg L.D (m + 2)) s5.basis = D'lo := by
    rw [← hD_s1]; apply regValue_congr; intro q hq
    have hqS : q ∉ reg L.S (m + 2) := hdisj_DS q hq
    have hqne0 : q ≠ L.S 0 := fun h => hqS (h ▸ hS0_mem)
    have hqDhi : q ∉ railSegment L.D (m + 2) (B - m - 2) := fun h => hdisj_Dhi_Dlo q h hq
    simp only [s5, run, writeBit, Function.update, hqne0, ↓reduceDIte]
    rw [h4.2.2 q hqS, h3.2.2.2 q (by rwa [← reg_eq_railSegment]) hqDhi, h2.2.2 q hqS]
  have hDhi_s5 : regValue (railSegment L.D (m + 2) (B - m - 2)) s5.basis =
      (regValue (railSegment L.D (m + 2) (B - m - 2)) s.basis + 2 ^ (B - m - 2) -
        (decide (Slo < D'lo + σN)).toNat) % 2 ^ (B - m - 2) := by
    have hrest : regValue (railSegment L.D (m + 2) (B - m - 2)) s5.basis =
        regValue (railSegment L.D (m + 2) (B - m - 2)) s3.basis := by
      apply regValue_congr; intro q hq
      have hqS : q ∉ reg L.S (m + 2) := hdisj_Dhi_Slo q hq
      have hqne0 : q ≠ L.S 0 := fun h => hqS (h ▸ hS0_mem)
      simp only [s5, run, writeBit, Function.update, hqne0, ↓reduceDIte]
      exact h4.2.2 q hqS
    rw [hrest]
    have hP := h3.2.2.1
    rw [← reg_eq_railSegment, ← reg_eq_railSegment, hD_s2, hD_s1, hsgn_s2, hShi_s2_val] at hP
    rw [hP]
    have hdec : decide (M ≤ D'lo + regValue (reg L.S (m + 2)) s2.basis + σN) = decide (Slo < D'lo + σN) := by
      by_cases hc : Slo < D'lo + σN <;> simp [hc] <;> omega
    rw [hdec]
  refine ⟨by simpa [s5, run] using h4.1.trans (h3.1.trans (h2.1.trans h1.1)),
    hS5_b0, hS5_val, hD_s5, hDhi_s5, ?_⟩
  intro q hqS hqD
  have hqne0 : q ≠ L.S 0 := fun h => hqS (h ▸ hS0_mem)
  have hqDlo : q ∉ reg L.D (m + 2) := fun h => hqD (by rw [hD_split]; exact List.mem_append_left _ h)
  have hqDhi : q ∉ railSegment L.D (m + 2) (B - m - 2) := fun h => hqD (by rw [hD_split]; exact List.mem_append_right _ h)
  simp only [s5, run, writeBit, Function.update, hqne0, ↓reduceDIte]
  rw [h4.2.2 q hqS, h3.2.2.2 q (by rwa [← reg_eq_railSegment]) hqDhi, h2.2.2 q hqS, h1.2.2 q hqDlo]

/-- End-to-End Operational Semantics of `lowUnpackAddInc` (Exact Inverse of `lowPackSubDec`). -/
theorem lowUnpackAddInc_run (L : Layout) (B m : Nat) (sgn : Wire) (s : State) (mt : List Bool)
    (hBm : m + 3 ≤ B)
    (hn : (sgn :: (reg L.S B ++ reg L.D B ++ reg L.C (m + 2))).Nodup)
    (hS0 : s.basis (L.S 0) = false)
    (hS_hi0 : ∀ q ∈ railSegment L.S (m + 2) (B - m - 3), s.basis q = false)
    (hC0 : ∀ q ∈ reg L.C (m + 2), s.basis q = false) :
    let v_lo := regValue (reg L.S (m + 2)) s.basis + 1
    let D'_lo := regValue (reg L.D (m + 2)) s.basis
    let H_hi := regValue (railSegment L.D (m + 2) (B - m - 2)) s.basis
    let σ := s.basis sgn
    let out := run (lowUnpackAddInc L B m sgn) mt s
    out.phase = s.phase ∧
    regValue (reg L.S (m + 2)) out.basis = (D'_lo + v_lo + σ.toNat) % 2 ^ (m + 2) ∧
    regValue (reg L.D (m + 2)) out.basis = (if σ then 2 ^ (m + 2) - 1 - D'_lo else D'_lo) ∧
    regValue (railSegment L.D (m + 2) (B - m - 2)) out.basis =
      (H_hi + (decide (2 ^ (m + 2) ≤ D'_lo + v_lo + σ.toNat)).toNat) % 2 ^ (B - m - 2) ∧
    (∀ q, q ∉ reg L.S (m + 2) → q ∉ reg L.D B → out.basis q = s.basis q) := by
  have hS_split : reg L.S B = reg L.S (m + 2) ++ railSegment L.S (m + 2) (B - m - 2) := by
    simpa [Nat.sub_sub] using reg_split_at L.S B (m + 2) (by omega)
  have hD_split : reg L.D B = reg L.D (m + 2) ++ railSegment L.D (m + 2) (B - m - 2) := by
    simpa [Nat.sub_sub] using reg_split_at L.D B (m + 2) (by omega)
  have hnd_cx : (sgn :: reg L.D (m + 2)).Nodup := by
    apply nodup_of_subcount _ _ hn
    intro q; simp only [List.count_cons, List.count_append]
    have := railSegment_count_le L.D B 0 (m + 2) (by omega) q
    rw [← reg_eq_railSegment] at this; omega
  have hnd_xS : (reg L.S (m + 2)).Nodup := by
    apply nodup_of_subcount _ _ hn
    intro q; simp only [List.count_cons, List.count_append]
    have := railSegment_count_le L.S B 0 (m + 2) (by omega) q
    rw [← reg_eq_railSegment] at this; omega
  have hnd_lad : (sgn :: (railSegment L.S 0 (m + 2) ++ railSegment L.D 0 (m + 2) ++
      railSegment L.C 0 (m + 2) ++ railSegment L.D (m + 2) (B - m - 2) ++
      railSegment L.S (m + 2) (B - m - 3))).Nodup := by
    apply nodup_of_subcount _ _ hn
    intro q; simp only [List.count_cons, List.count_append]
    have hS1 : (railSegment L.S 0 (m + 2)).count q + (railSegment L.S (m + 2) (B - m - 3)).count q ≤ (reg L.S B).count q := by
      rw [hS_split, List.count_append, ← reg_eq_railSegment]
      have htail : railSegment L.S (m + 2) (B - m - 2) = railSegment L.S (m + 2) (B - m - 3) ++ railSegment L.S (B - 1) 1 := by
        rw [show B - m - 2 = (B - m - 3) + 1 by omega, railSegment_append, show m + 2 + (B - m - 3) = B - 1 by omega]
      rw [htail, List.count_append]; omega
    have hD1 : (railSegment L.D 0 (m + 2)).count q + (railSegment L.D (m + 2) (B - m - 2)).count q = (reg L.D B).count q := by
      rw [hD_split, List.count_append, ← reg_eq_railSegment]
    simp only [← reg_eq_railSegment] at hS1 hD1 ⊢; omega
  have hS0_mem : L.S 0 ∈ reg L.S (m + 2) := by
    simp only [reg, List.mem_map, List.mem_range]; exact ⟨0, by omega, rfl⟩
  have hdisj_SD : ∀ q, q ∈ reg L.S (m + 2) → q ∉ reg L.D (m + 2) := by
    intro q hS hD; have hcnt := List.nodup_iff_count_le_one.mp hn q
    have h1 : 1 ≤ (reg L.S B).count q := List.count_pos_iff.mpr (by rw [hS_split]; exact List.mem_append_left _ hS)
    have h2 : 1 ≤ (reg L.D B).count q := List.count_pos_iff.mpr (by rw [hD_split]; exact List.mem_append_left _ hD)
    simp only [List.count_cons, List.count_append] at hcnt; omega
  have hdisj_DS : ∀ q, q ∈ reg L.D (m + 2) → q ∉ reg L.S (m + 2) := fun q hD hS => hdisj_SD q hS hD
  have hdisj_Dhi_Dlo : ∀ q, q ∈ railSegment L.D (m + 2) (B - m - 2) → q ∉ reg L.D (m + 2) := by
    intro q hhi hlo; have hcnt := List.nodup_iff_count_le_one.mp hn q; rw [hD_split] at hcnt
    have h1 : 1 ≤ (reg L.D (m + 2)).count q := List.count_pos_iff.mpr hlo
    have h2 : 1 ≤ (railSegment L.D (m + 2) (B - m - 2)).count q := List.count_pos_iff.mpr hhi
    simp only [List.count_cons, List.count_append] at hcnt; omega
  have hdisj_Dhi_Slo : ∀ q, q ∈ railSegment L.D (m + 2) (B - m - 2) → q ∉ reg L.S (m + 2) := by
    intro q hhi hlo; have hcnt := List.nodup_iff_count_le_one.mp hn q
    have h1 : 1 ≤ (reg L.S B).count q := List.count_pos_iff.mpr (by rw [hS_split]; exact List.mem_append_left _ hlo)
    have h2 : 1 ≤ (reg L.D B).count q := List.count_pos_iff.mpr (by rw [hD_split]; exact List.mem_append_right _ hhi)
    simp only [List.count_cons, List.count_append] at hcnt; omega
  have hsgn_not_S : sgn ∉ reg L.S (m + 2) := by
    intro hm; have hcnt := List.nodup_iff_count_le_one.mp hn sgn
    have h1 : 1 ≤ (reg L.S B).count sgn := List.count_pos_iff.mpr (by rw [hS_split]; exact List.mem_append_left _ hm)
    simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at hcnt; omega
  have hsgn_not_Dhi : sgn ∉ railSegment L.D (m + 2) (B - m - 2) := by
    intro hm; have hcnt := List.nodup_iff_count_le_one.mp hn sgn
    have h1 : 1 ≤ (reg L.D B).count sgn := List.count_pos_iff.mpr (by rw [hD_split]; exact List.mem_append_right _ hm)
    simp only [List.count_cons, List.count_append, beq_self_eq_true, ↓reduceIte] at hcnt; omega
  -- Stage 1: [.X (L.S 0)]
  set s1 := run [.X (L.S 0)] [] s
  have hS1_val : regValue (reg L.S (m + 2)) s1.basis = regValue (reg L.S (m + 2)) s.basis + 1 := by
    have hcons : reg L.S (m + 2) = L.S 0 :: railSegment L.S 1 (m + 1) := by
      rw [reg_eq_railSegment, railSegment_succ]
    have hS0_not_rest : L.S 0 ∉ railSegment L.S 1 (m + 1) :=
      (List.nodup_cons.mp (hcons ▸ hnd_xS)).1
    have hrest : regValue (railSegment L.S 1 (m + 1)) s1.basis = regValue (railSegment L.S 1 (m + 1)) s.basis := by
      apply regValue_congr; intro q hq
      have hne : q ≠ L.S 0 := fun h => hS0_not_rest (h ▸ hq)
      simp [s1, run, writeBit, Function.update, hne]
    rw [hcons, regValue_cons, regValue_cons, hS0, hrest]
    simp [s1, run, writeBit, Function.update, hS0]; omega
  -- Stage 2: addLadderWithPeak with incChain
  let peakU := fun cin => incChain (railSegment L.D (m + 2) (B - m - 2)) (railSegment L.S (m + 2) (B - m - 3)) cin
  let lad := addLadderWithPeak L.S L.D L.C 0 (m + 2) sgn peakU
  set m_lad := mt.take (measurementCount lad)
  set m_post := mt.drop (measurementCount lad)
  have hC_s1 : ∀ q ∈ railSegment L.C 0 (m + 2), s1.basis q = false := by
    intro q hq; rw [← reg_eq_railSegment] at hq
    have hne : q ≠ L.S 0 := by
      intro heq; subst heq; have hcnt := List.nodup_iff_count_le_one.mp hn (L.S 0)
      have h1' : 1 ≤ (reg L.S B).count (L.S 0) := List.count_pos_iff.mpr (by rw [hS_split]; exact List.mem_append_left _ hS0_mem)
      have h2' : 1 ≤ (reg L.C (m + 2)).count (L.S 0) := List.count_pos_iff.mpr hq
      simp only [List.count_cons, List.count_append] at hcnt; omega
    simp [s1, run, writeBit, Function.update, hne, hC0 q hq]
  have hShi_s1 : ∀ q ∈ railSegment L.S (m + 2) (B - m - 3), s1.basis q = false := by
    intro q hq
    have hq_in_Shi : q ∈ railSegment L.S (m + 2) (B - m - 2) := by
      rw [show B - m - 2 = (B - m - 3) + 1 by omega, railSegment_append]
      exact List.mem_append_left _ hq
    have hne : q ≠ L.S 0 := by
      intro heq; subst heq; have hcnt := List.nodup_iff_count_le_one.mp hn (L.S 0); rw [hS_split] at hcnt
      have h1' : 1 ≤ (reg L.S (m + 2)).count (L.S 0) := List.count_pos_iff.mpr hS0_mem
      have h2' : 1 ≤ (railSegment L.S (m + 2) (B - m - 2)).count (L.S 0) := List.count_pos_iff.mpr hq_in_Shi
      simp only [List.count_cons, List.count_append] at hcnt; omega
    simp [s1, run, writeBit, Function.update, hne, hS_hi0 q hq]
  have hpeak_run : ∀ (cin : Wire) (st : State) (m' : List Bool),
      (cin = sgn ∨ cin ∈ railSegment L.C 0 (m + 2)) →
      (∀ q ∈ railSegment L.S (m + 2) (B - m - 3), st.basis q = false) →
      let out := run (peakU cin) m' st
      out.phase = st.phase ∧
      regValue (railSegment L.D (m + 2) (B - m - 2)) out.basis =
        (regValue (railSegment L.D (m + 2) (B - m - 2)) st.basis + (st.basis cin).toNat) % 2 ^ (B - m - 2) ∧
      (∀ q ∉ railSegment L.D (m + 2) (B - m - 2), out.basis q = st.basis q) := by
    intro cin st m' hcin ha
    have hnd_inc : (cin :: (railSegment L.D (m + 2) (B - m - 2) ++ railSegment L.S (m + 2) (B - m - 3))).Nodup := by
      apply nodup_of_subcount _ _ hnd_lad
      intro q; simp only [List.count_cons, List.count_append]
      rcases hcin with rfl | hC
      · omega
      · have hcw : (if cin == q then 1 else 0) ≤ (railSegment L.C 0 (m + 2)).count q := by
          split_ifs with heq
          · have : q = cin := (beq_iff_eq.mp heq).symm; subst this; exact List.count_pos_iff.mpr hC
          · omega
        omega
    have hi := incChain_run (railSegment L.D (m + 2) (B - m - 2)) (railSegment L.S (m + 2) (B - m - 3))
      cin st m' (by simp [railSegment]; omega) hnd_inc (fun q hq => ha q (List.mem_of_mem_take hq))
    simpa [railSegment] using hi
  have h2 := addLadderWithPeak_run L.S L.D L.C 0 (m + 2) sgn peakU
    (railSegment L.D (m + 2) (B - m - 2)) (railSegment L.S (m + 2) (B - m - 3))
    (fun cv hiIn hiOut => hiOut = (hiIn + cv.toNat) % 2 ^ (B - m - 2))
    hpeak_run s1 m_lad hnd_lad hC_s1 hShi_s1
  set s2 := run lad m_lad s1
  -- Stage 3: cxIntoL sgn (reg L.D (m + 2))
  set s3 := run (cxIntoL sgn (reg L.D (m + 2))) m_post s2
  have h3 := cxIntoL_run sgn (reg L.D (m + 2)) hnd_cx s2 m_post
  have hrun_eq : run (lowUnpackAddInc L B m sgn) mt s = s3 := by
    unfold lowUnpackAddInc
    simp only [List.append_assoc]
    rw [run_append_meas0 _ _ mt s rfl, run_append]
  rw [hrun_eq]
  have hs1_notS0 : ∀ q, q ≠ L.S 0 → s1.basis q = s.basis q := fun q hne => by
    simp [s1, run, writeBit, Function.update, hne]
  have hDlo_s1 : regValue (reg L.D (m + 2)) s1.basis = regValue (reg L.D (m + 2)) s.basis :=
    regValue_congr _ (fun q hq => hs1_notS0 q (fun h => hdisj_DS q hq (h ▸ hS0_mem)))
  have hDhi_s1 : regValue (railSegment L.D (m + 2) (B - m - 2)) s1.basis =
      regValue (railSegment L.D (m + 2) (B - m - 2)) s.basis :=
    regValue_congr _ (fun q hq => hs1_notS0 q (fun h => hdisj_Dhi_Slo q hq (h ▸ hS0_mem)))
  have hsgn_s1 : s1.basis sgn = s.basis sgn := hs1_notS0 sgn (fun h => hsgn_not_S (h ▸ hS0_mem))
  have hsgn_s2 : s2.basis sgn = s.basis sgn := by
    rw [h2.2.2.2 sgn (by rwa [← reg_eq_railSegment]) hsgn_not_Dhi, hsgn_s1]
  have hDlo_s2 : regValue (reg L.D (m + 2)) s2.basis = regValue (reg L.D (m + 2)) s.basis := by
    rw [← hDlo_s1]; apply regValue_congr; intro q hq
    exact h2.2.2.2 q (by rw [← reg_eq_railSegment]; exact hdisj_DS q hq) (fun h => hdisj_Dhi_Dlo q h hq)
  refine ⟨by simpa [s1, run] using h3.1.trans h2.1, ?_, ?_, ?_, ?_⟩
  · have hS3 : regValue (reg L.S (m + 2)) s3.basis = regValue (reg L.S (m + 2)) s2.basis :=
      regValue_congr _ (fun q hq => h3.2.2 q (hdisj_SD q hq))
    rw [hS3]; have hv := h2.2.1
    rw [← reg_eq_railSegment, ← reg_eq_railSegment, hDlo_s1, hS1_val, hsgn_s1] at hv
    exact hv
  · have hD3 := regValue_xor_const (reg L.D (m + 2)) s2.basis s3.basis (s2.basis sgn) h3.2.1
    simpa [reg_length, hsgn_s2, hDlo_s2] using hD3
  · have hDhi3 : regValue (railSegment L.D (m + 2) (B - m - 2)) s3.basis =
        regValue (railSegment L.D (m + 2) (B - m - 2)) s2.basis :=
      regValue_congr _ (fun q hq => h3.2.2 q (hdisj_Dhi_Dlo q hq))
    rw [hDhi3]; have hP := h2.2.2.1
    rw [← reg_eq_railSegment, ← reg_eq_railSegment, hDlo_s1, hS1_val, hsgn_s1, hDhi_s1] at hP
    exact hP
  · intro q hqS hqD
    have hqne0 : q ≠ L.S 0 := fun h => hqS (h ▸ hS0_mem)
    have hqDlo : q ∉ reg L.D (m + 2) := fun h => hqD (by rw [hD_split]; exact List.mem_append_left _ h)
    have hqDhi : q ∉ railSegment L.D (m + 2) (B - m - 2) := fun h => hqD (by rw [hD_split]; exact List.mem_append_right _ h)
    rw [h3.2.2 q hqDlo, h2.2.2.2 q (by rwa [← reg_eq_railSegment]) hqDhi, hs1_notS0 q hqne0]

end ECDSAAdd.Entrant.W4_ShadowCodec
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 704d6a81bfb74f1c) =====
section
-- ===== recut (n1): moved from Q18A (6 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodec
open ECDSAAdd Challenge

def unpackCutEval (kind : Nat) (h l z loNext loLast : Bool) : Bool :=
  if kind = 1 then h else if kind = 2 then (h ^^ z) else if kind = 3 then l
  else if kind = 4 then (l ^^ z) else if kind = 5 then (h ^^ loNext)
  else if kind = 6 then (h ^^ loNext ^^ loLast) else (h && l)

def unpackCutOK (B j kind : Nat) : Bool :=
  (List.range B).all (fun a =>
    (a != 0 && !decide (j + 1 ≤ a)) ||
      (unpackCutEval kind
        (decide ((j + 1) / 2 ^ (bitWidth B / 2) = a / 2 ^ (bitWidth B / 2)))
        (decide ((j + 1) % 2 ^ (bitWidth B / 2) = a % 2 ^ (bitWidth B / 2)))
        (decide (a = 0))
        (decide ((j + 2) % 2 ^ (bitWidth B / 2) = a % 2 ^ (bitWidth B / 2)))
        (decide ((j + 3) % 2 ^ (bitWidth B / 2) = a % 2 ^ (bitWidth B / 2))) == decide (j + 1 = a)))

def findCutKind (B j : Nat) : Nat :=
  if unpackCutOK B j 1 then 1
  else if unpackCutOK B j 2 then 2
  else if unpackCutOK B j 3 then 3
  else if unpackCutOK B j 4 then 4
  else if unpackCutOK B j 5 then 5
  else if unpackCutOK B j 6 then 6
  else 0

def optCutTable (B : Nat) : List Nat :=
  (List.range (B - 2)).map (findCutKind B)

def optCutSavings (B : Nat) : Nat :=
  ((optCutTable B).map (fun k => if k = 0 then 0 else 1)).sum

theorem optCutTable_all_valid (B : Nat) :
    ∀ j < B - 2, (optCutTable B).getD j 0 ≠ 0 →
      unpackCutOK B j ((optCutTable B).getD j 0) = true := by
  intro j hj hne
  have hget : (optCutTable B).getD j 0 = findCutKind B j := by
    simp [optCutTable, List.getD, hj]
  rw [hget] at hne ⊢
  unfold findCutKind at hne ⊢
  split_ifs at hne ⊢ <;> first | assumption | exact absurd rfl hne

end ECDSAAdd.Entrant.W4_ShadowCodec
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 11f20dc609707c48) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodecBridge
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

-- `regValue` below is always `W4_ShadowCodec.regValue` (the bare name would resolve to the framework `ECDSAAdd.regValue`).

/-- Exact `h4 := decide (2^(m+1) ≤ u - σ)` identity (`+0b` zero-rest-bit mode). -/
theorem h4_eq_bitLen_ge (m u : Nat) (σ : Bool) :
    decide (2 ^ (m + 1) ≤ u - σ.toNat) = decide (m + 2 ≤ bitLen (u - σ.toNat)) := by
  set x := u - σ.toNat
  by_cases hx : x = 0
  · have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    simp [hx, bitLen, show ¬(2 ^ (m + 1) ≤ 0) by omega]
  · have hbl : m + 2 ≤ bitLen x ↔ 2 ^ (m + 1) ≤ x := by
      simp only [bitLen, if_neg hx]
      rw [show m + 2 ≤ Nat.log2 x + 1 ↔ m + 1 ≤ Nat.log2 x by omega, Nat.le_log2 hx]
    by_cases h2 : 2 ^ (m + 1) ≤ x
    · simp [h2, hbl.mpr h2]
    · simp [h2, show ¬(m + 2 ≤ bitLen x) from fun hm => h2 (hbl.mp hm)]

end ECDSAAdd.Entrant.W4_ShadowCodecBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src c2513768ff85b74c) =====
section
-- ===== recut (n1): moved from Q18A (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodecBridge
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

-- `regValue` below is always `W4_ShadowCodec.regValue` (the bare name would resolve to the framework `ECDSAAdd.regValue`).

theorem reg_split_at' (f : Nat → Wire) (n k : Nat) (hk : k ≤ n) :
    reg f n = reg f k ++ railSegment f k (n - k) := by
  rw [reg_eq_railSegment, reg_eq_railSegment]
  have h := railSegment_append f 0 k (n - k)
  rw [Nat.zero_add, show k + (n - k) = n by omega] at h
  exact h

theorem reg_split_m2 (f : Nat → Wire) (B m : Nat) (hBm : m + 3 ≤ B) :
    reg f B = reg f (m + 2) ++ railSegment f (m + 2) (B - m - 2) := by
  simpa [Nat.sub_sub] using reg_split_at' f B (m + 2) (by omega)

end ECDSAAdd.Entrant.W4_ShadowCodecBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 220d0c2f6554c303) =====
section
-- ===== recut (n1): moved from Q18A (5 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodecBridge
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

-- `regValue` below is always `W4_ShadowCodec.regValue` (the bare name would resolve to the framework `ECDSAAdd.regValue`).

theorem list_all_congr {α : Type} {f g : α → Bool} :
    ∀ (xs : List α), (∀ x ∈ xs, f x = g x) → xs.all f = xs.all g
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.all_cons, h x List.mem_cons_self,
        list_all_congr xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem run_append_meas0 (p q : Program) (m : List Bool) (s : State)
    (hm : measurementCount p = 0) :
    run (p ++ q) m s = run q m (run p [] s) := by
  rw [run_append, hm, List.take_zero, List.drop_zero]

theorem run_zero_meas : ∀ (p : Program), measurementCount p = 0 → ∀ (s : State) (m : List Bool),
    run p m s = run p [] s
  | [], _, _, _ => rfl
  | .X _ :: ps, h, s, m => run_zero_meas ps h _ m
  | .CX _ _ :: ps, h, s, m => run_zero_meas ps h _ m
  | .CCX _ _ _ :: ps, h, s, m => run_zero_meas ps h _ m
  | .measureX _ _ _ :: _, h, _, _ => by simp [measurementCount] at h

theorem run_take : ∀ (p : Program) (m : List Bool) (s : State),
    run p (m.take (measurementCount p)) s = run p m s
  | [], _, _ => rfl
  | .X _ :: ps, m, s => run_take ps m _
  | .CX _ _ :: ps, m, s => run_take ps m _
  | .CCX _ _ _ :: ps, m, s => run_take ps m _
  | .measureX q c0 c1 :: ps, m, s => by
      cases m with
      | nil => simp [run, measurementCount]
      | cons b bs =>
        simp only [measurementCount, Nat.one_add, List.take_succ_cons, run, List.head?_cons, Option.getD_some, List.tail_cons, List.headD_cons]
        exact run_take ps bs _

theorem run_triple_mid_meas (p₁ p₂ p₃ : Program) (m : List Bool) (s : State)
    (hm₁ : measurementCount p₁ = 0) :
    run (p₁ ++ p₂ ++ p₃) m s =
      run p₃ (m.drop (measurementCount p₂)) (run p₂ (m.take (measurementCount p₂)) (run p₁ [] s)) := by
  rw [List.append_assoc, run_append_meas0 p₁ (p₂ ++ p₃) m s hm₁, run_append]

end ECDSAAdd.Entrant.W4_ShadowCodecBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 4c2423614ddbdd9c) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodecBridge
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

-- `regValue` below is always `W4_ShadowCodec.regValue` (the bare name would resolve to the framework `ECDSAAdd.regValue`).

theorem railSegment_split_top (f : Nat → Wire) (B m : Nat) (hBm : m + 3 ≤ B) :
    railSegment f (m + 2) (B - m - 2) = railSegment f (m + 2) (B - m - 3) ++ [f (B - 1)] := by
  have h1 : B - m - 2 = (B - m - 3) + 1 := by omega
  rw [h1, railSegment_append]
  congr 1
  simp [railSegment, show m + 2 + (B - m - 3) = B - 1 by omega]

end ECDSAAdd.Entrant.W4_ShadowCodecBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src e8df2aee29a33b8d) =====
section
-- ===== recut (n1): moved from Q18A (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodecBridge
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

-- `regValue` below is always `W4_ShadowCodec.regValue` (the bare name would resolve to the framework `ECDSAAdd.regValue`).

theorem regValue_zero_of_all_false (ws : List Wire) (b : BasisState)
    (h : ∀ q ∈ ws, b q = false) : W4_ShadowCodec.regValue ws b = 0 := by
  induction ws with
  | nil => rfl
  | cons q qs ih =>
    rw [regValue_cons, h q List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

theorem all_false_of_regValue_zero (ws : List Wire) (b : BasisState)
    (h : W4_ShadowCodec.regValue ws b = 0) : ∀ q ∈ ws, b q = false := by
  induction ws with
  | nil => intro _ hm; cases hm
  | cons q qs ih =>
    rw [regValue_cons] at h
    have hq : b q = false := by cases hb : b q <;> simp [hb] at h ⊢
    have hqs : W4_ShadowCodec.regValue qs b = 0 := by rw [hq] at h; simp at h; omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hq
    · exact ih hqs x hx'

end ECDSAAdd.Entrant.W4_ShadowCodecBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 096aeae5b10cde2f) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodecBridge
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

-- `regValue` below is always `W4_ShadowCodec.regValue` (the bare name would resolve to the framework `ECDSAAdd.regValue`).

theorem mem_reg_of_lt (f : Nat → Wire) (n k : Nat) (hk : k < n) :
    f k ∈ reg f n := by
  simp [reg]; exact ⟨k, hk, rfl⟩

end ECDSAAdd.Entrant.W4_ShadowCodecBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 275386096e046f5d) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodecBridge
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

-- `regValue` below is always `W4_ShadowCodec.regValue` (the bare name would resolve to the framework `ECDSAAdd.regValue`).

theorem railSegment_sub_reg (f : Nat → Wire) (B j n : Nat) (h : j + n ≤ B) :
    ∀ q ∈ railSegment f j n, q ∈ reg f B := by
  intro q hq
  simp only [railSegment, List.mem_map, List.mem_range'_1] at hq
  rcases hq with ⟨i, ⟨_, hi⟩, rfl⟩
  exact mem_reg_of_lt f B i (by omega)

end ECDSAAdd.Entrant.W4_ShadowCodecBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 37c9017267aa1008) =====
section
-- ===== recut (n1): moved from Q18A (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodecBridge
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

-- `regValue` below is always `W4_ShadowCodec.regValue` (the bare name would resolve to the framework `ECDSAAdd.regValue`).

/-- Zero-orient `G = 0` unpack variant (drops `lowOrient`, saving `m + 2` Toffolis/pass = `2*(m+2)` 2-pass
    when entering the next shadow block with `G = false`, e.g. `dropCtl 440 (enter15EC e4)` at `t = 425`!). -/
def shadowUnpackPostG0 (L : Layout) (B m : Nat) (f4 sgn : Wire) : Program :=
  routeHiUnpack L B m f4 sgn ++ lowUnpackAddInc L B m sgn

theorem shadowUnpackPostG0_counts (L : Layout) (B m : Nat) (f4 sgn : Wire) (hBm : m + 3 ≤ B) :
    toffoliCount (shadowUnpackPostG0 L B m f4 sgn) = B - 1 ∧
    measurementCount (shadowUnpackPostG0 L B m f4 sgn) = 2 * B - m - 4 := by
  have hr := routeHiUnpack_counts L B m f4 sgn
  have hl := lowUnpackAddInc_counts L B m sgn hBm
  simp only [shadowUnpackPostG0, toffoliCount_append, measurementCount_append, hr.1, hr.2, hl.1, hl.2]
  omega

end ECDSAAdd.Entrant.W4_ShadowCodecBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src a7de046c9ad6d79b) =====
section
-- ===== recut (n1): moved from Q18A (12 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodecBridge
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

-- `regValue` below is always `W4_ShadowCodec.regValue` (the bare name would resolve to the framework `ECDSAAdd.regValue`).

/-- Recursive AND-tree (used inside `norChain` to compute `NOR(xs)` on the top ancilla
    and uncompute all ancillae cleanly via `.measureX`!). -/
def andChainWithPeak : List Wire → List Wire → Wire → (Wire → Program) → Program
  | [], _, cur, peak => peak cur
  | x :: xs, a :: as, cur, peak =>
      [.CCX cur x a] ++ andChainWithPeak xs as a peak ++ [.measureX a [] [.CZ cur x]]
  | _ :: _, [], _, _ => []

/-- Compute `nor_w := !(xs.any b)` (true iff ALL bits of `xs` are false) via `xOnL xs`,
    run `peak nor_w`, and cleanly uncompute everything (`len(xs) - 1` CCX, `len(xs) - 1` MX). -/
def norWithPeak : List Wire → List Wire → (Wire → Program) → Program
  | [], _, _ => []
  | x :: xs, anc, peak =>
      xOnL (x :: xs) ++ andChainWithPeak xs anc x peak ++ xOnL (x :: xs)

/-- Exact zero-rest-bit `+0b` self-inverse adapter run AFTER `lowOrient` and BEFORE `lowPackSubDec`:
    1. Computes `nor_w := (D[m+2..B-1] == 0)` using clean `S[m+2..B-3]` (`B - m - 3` CCX).
    2. Computes `t1 := nor_w && S[m+1]` on `C[0]` (`1` CCX),
       `t2 := (D[m] ^ sgn) && !(D[m+1] ^ sgn)` on `C[1]` (`1` CCX).
    3. Toggles `f3` with ZERO CCXs using `S[m+1] || !nor_w = 1 ^ nor_w ^ t1`!
    4. Toggles `f4` by `t1 && t2` (`1` CCX), converting `f4 ↔ h4 := decide (2^(m+1) ≤ u - σ)`.
    5. Cleanly uncomputes `t2, t1, nor_w` via `.measureX` (`0` CCX)!
    TOTAL COST: **`B - m` Toffolis, `B - m - 1` Measurements**, ZERO extra rest bits! -/
def adapt0bPeak (L : Layout) (m : Nat) (f3 f4 sgn nor_w : Wire) : Program :=
  let t1 := L.C 0
  let t2 := L.C 1
  [.CX sgn (L.D m), .CX sgn (L.D (m + 1)), .X (L.D (m + 1)),
   .CCX nor_w (L.S (m + 1)) t1,
   .CCX (L.D m) (L.D (m + 1)) t2,
   .X f3, .CX nor_w f3, .CX t1 f3,
   .CCX t1 t2 f4,
   .measureX t2 [] [.CZ (L.D m) (L.D (m + 1))],
   .measureX t1 [] [.CZ nor_w (L.S (m + 1))],
   .X (L.D (m + 1)), .CX sgn (L.D (m + 1)), .CX sgn (L.D m)]

def adapt0b (L : Layout) (B m : Nat) (f3 f4 sgn : Wire) : Program :=
  norWithPeak (railSegment L.D (m + 2) (B - m - 2)) (railSegment L.S (m + 2) (B - m - 3))
    (adapt0bPeak L m f3 f4 sgn)

/-- Unconditional constant comparator `target ^= decide (constVal ≤ W4_ShadowCodec.regValue A)` (no `f3` needed!).
    Saves 1 Toffoli over `constGeToggle` by using a plain `.CX cur target` at the peak! -/
def constGeUncondRec (A anc : List Wire) (K : Nat) (target cur : Wire) : Program :=
  match A, anc with
  | [], _ => [.CX cur target]
  | a :: as, w :: ws =>
      if K % 2 = 0 then
        [.CCX a cur w] ++ constGeUncondRec as ws (K / 2) target w ++
          [.measureX w [] [.CZ a cur]]
      else
        [.X a, .X cur, .CCX a cur w, .X w, .X cur, .X a] ++
        constGeUncondRec as ws (K / 2) target w ++
        [.X a, .X cur, .X w, .measureX w [] [.CZ a cur], .X cur, .X a]
  | _ :: _, [] => []

def constGeUncondSkip (A anc : List Wire) (K : Nat) (target : Wire) : Program :=
  match A, anc with
  | [], _ => []
  | a :: as, _ :: ws =>
      if K % 2 = 0 then constGeUncondSkip as ws (K / 2) target
      else constGeUncondRec as ws (K / 2) target a
  | _ :: _, [] => []

def constGeUncond (L : Layout) (B m : Nat) (f4 : Wire) : Program :=
  let nb := bitWidth B
  let K := 2 ^ nb - (m + 2)
  constGeUncondSkip (reg L.A nb) (reg L.C nb) K f4

/-- Complete Zero-Rest-Bit (`+0b`) Shadow-Frame Pack Pre-Transform & Unpack Post-Transform. -/
def shadowPack0bPre (L : Layout) (B m : Nat) (letter f3 f4 sgn : Wire) : Program :=
  lowOrient letter L m ++ adapt0b L B m f3 f4 sgn ++ lowPackSubDec L B m sgn ++ routeHiPack L B m f4 sgn

def shadowUnpack0bPost (L : Layout) (B m : Nat) (letter f3 f4 sgn : Wire) : Program :=
  routeHiUnpack L B m f4 sgn ++ lowUnpackAddInc L B m sgn ++ adapt0b L B m f3 f4 sgn ++ lowOrient letter L m

def shadowUnpack0bPostG0 (L : Layout) (B m : Nat) (f3 f4 sgn : Wire) : Program :=
  routeHiUnpack L B m f4 sgn ++ lowUnpackAddInc L B m sgn ++ adapt0b L B m f3 f4 sgn

theorem andChainWithPeak_counts : ∀ (xs anc : List Wire) (cur : Wire) (peak : Wire → Program) (tP mP : Nat),
    xs.length ≤ anc.length →
    (∀ w, toffoliCount (peak w) = tP ∧ measurementCount (peak w) = mP) →
    toffoliCount (andChainWithPeak xs anc cur peak) = xs.length + tP ∧
    measurementCount (andChainWithPeak xs anc cur peak) = xs.length + mP
  | [], _, cur, peak, _, _, _, hp => by simpa [andChainWithPeak] using hp cur
  | x :: xs, a :: as, cur, peak, tP, mP, hlen, hp => by
    have ih := andChainWithPeak_counts xs as a peak tP mP (by simp at hlen ⊢; omega) hp
    simp only [andChainWithPeak, toffoliCount_append, measurementCount_append, toffoliCount,
      measurementCount, List.length_cons, ih.1, ih.2]
    omega
  | _ :: _, [], _, _, _, _, hlen, _ => by simp at hlen

theorem adapt0b_counts (L : Layout) (B m : Nat) (f3 f4 sgn : Wire) (hBm : m + 3 ≤ B) :
    toffoliCount (adapt0b L B m f3 f4 sgn) = B - m ∧
    measurementCount (adapt0b L B m f3 f4 sgn) = B - m - 1 := by
  have hp : ∀ w, toffoliCount (adapt0bPeak L m f3 f4 sgn w) = 3 ∧
      measurementCount (adapt0bPeak L m f3 f4 sgn w) = 2 := fun _ => ⟨rfl, rfl⟩
  have hlen : B - m - 2 = (B - m - 3) + 1 := by omega
  unfold adapt0b
  rw [hlen, railSegment_succ]
  unfold norWithPeak
  have hx := xOnL_counts (L.D (m + 2) :: railSegment L.D (m + 2 + 1) (B - m - 3))
  have hc := andChainWithPeak_counts (railSegment L.D (m + 2 + 1) (B - m - 3))
    (railSegment L.S (m + 2) (B - m - 3)) (L.D (m + 2)) (adapt0bPeak L m f3 f4 sgn) 3 2
    (by simp [railSegment]) hp
  simp only [toffoliCount_append, measurementCount_append, hx.1, hx.2, hc.1, hc.2, railSegment_length]
  omega

end ECDSAAdd.Entrant.W4_ShadowCodecBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src f57ba3831de49384) =====
section
-- ===== recut (n1): moved from Q18A (3 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodecBridge
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

-- `regValue` below is always `W4_ShadowCodec.regValue` (the bare name would resolve to the framework `ECDSAAdd.regValue`).

theorem shadowUnpack0bPostG0_counts (L : Layout) (B m : Nat) (f3 f4 sgn : Wire) (hBm : m + 3 ≤ B) :
    toffoliCount (shadowUnpack0bPostG0 L B m f3 f4 sgn) = 2 * B - m - 1 ∧
    measurementCount (shadowUnpack0bPostG0 L B m f3 f4 sgn) = 3 * B - 2 * m - 5 := by
  have hr := routeHiUnpack_counts L B m f4 sgn
  have hl := lowUnpackAddInc_counts L B m sgn hBm
  have ha := adapt0b_counts L B m f3 f4 sgn hBm
  simp only [shadowUnpack0bPostG0, toffoliCount_append, measurementCount_append,
    hr.1, hr.2, hl.1, hl.2, ha.1, ha.2]
  omega

theorem andChainWithPeak_valid : ∀ (xs anc : List Wire) (cur : Wire) (peak : Wire → Program),
    (cur :: (xs ++ anc)).Nodup →
    (∀ w, (w = cur ∨ w ∈ anc) → ProgramValid (peak w)) →
    ProgramValid (andChainWithPeak xs anc cur peak)
  | [], _, cur, peak, _, hp => hp cur (Or.inl rfl)
  | x :: xs, a :: as, cur, peak, hn, hp => by
    have h3 : [cur, x, a].Nodup := by
      apply nodup_of_subcount (cur :: ((x :: xs) ++ (a :: as))) _ hn
      intro q; simp only [List.count_cons, List.count_append, List.count_nil]; omega
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, not_false_eq_true, and_true] at h3
    obtain ⟨⟨hcx, hca⟩, hxa⟩ := h3
    have hsub : (a :: (xs ++ as)).Nodup := by
      apply nodup_of_subcount (cur :: ((x :: xs) ++ (a :: as))) _ hn
      intro q; simp only [List.count_cons, List.count_append, List.count_nil]; omega
    rw [andChainWithPeak, programValid_append, programValid_append]
    refine ⟨⟨?_, andChainWithPeak_valid xs as a peak hsub (fun w hw => hp w (by
      rcases hw with rfl | hmem; exact Or.inr List.mem_cons_self; exact Or.inr (List.mem_cons_of_mem _ hmem)))⟩, ?_⟩
    · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi
      simp [Challenge.instructionValid, hcx, hca, hxa]
    · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi
      simp [Challenge.instructionValid, Challenge.correctionValid, hcx]
  | _ :: _, [], _, _, _, _ => by intro i hi; simp [andChainWithPeak] at hi

theorem adapt0b_nine_nodup (L : Layout) (B m : Nat) (f3 f4 sgn w : Wire) (hBm : m + 3 ≤ B)
    (hn : ([f3, f4, sgn] ++ reg L.S B ++ reg L.D B ++ reg L.C 2).Nodup)
    (hw : w = L.D (m + 2) ∨ w ∈ railSegment L.S (m + 2) (B - m - 3)) :
    [f3, f4, sgn, L.S (m + 1), L.D m, L.D (m + 1), L.C 0, L.C 1, w].Nodup := by
  have hlen : B - m - 2 = (B - m - 3) + 1 := by omega
  apply nodup_of_subcount _ _ hn
  intro q; simp only [List.count_cons, List.count_append, List.count_nil]
  have hS1 : (if L.S (m + 1) == q then 1 else 0) ≤ (reg L.S (m + 2)).count q := by
    split_ifs with hq
    · simp only [beq_iff_eq] at hq; subst hq; exact List.count_pos_iff.mpr (mem_reg_of_lt L.S (m + 2) (m + 1) (by omega))
    · omega
  have hDlo : (if L.D m == q then 1 else 0) + (if L.D (m + 1) == q then 1 else 0) ≤ (reg L.D (m + 2)).count q := by
    rw [reg_split_at' L.D (m + 2) m (by omega), List.count_append,
      show m + 2 - m = 2 by omega, railSegment_succ, railSegment_succ, railSegment_zero]
    simp only [List.count_cons, List.count_nil]; omega
  have hC : (if L.C 0 == q then 1 else 0) + (if L.C 1 == q then 1 else 0) ≤ (reg L.C 2).count q := by
    rw [show reg L.C 2 = [L.C 0, L.C 1] by rfl]
    simp only [List.count_cons, List.count_nil]; omega
  rw [reg_split_m2 L.S B m hBm, railSegment_split_top L.S B m hBm, reg_split_m2 L.D B m hBm]
  simp only [List.count_append]
  rcases hw with rfl | hmem
  · have hDw : (if L.D (m + 2) == q then 1 else 0) ≤ (railSegment L.D (m + 2) (B - m - 2)).count q := by
      split_ifs with hq
      · simp only [beq_iff_eq] at hq; subst hq
        exact List.count_pos_iff.mpr (by rw [hlen, railSegment_succ]; exact List.mem_cons_self)
      · omega
    omega
  · have hSw : (if w == q then 1 else 0) ≤ (railSegment L.S (m + 2) (B - m - 3)).count q := by
      split_ifs with hq
      · simp only [beq_iff_eq] at hq; subst hq; exact List.count_pos_iff.mpr hmem
      · omega
    omega

end ECDSAAdd.Entrant.W4_ShadowCodecBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 77601a9e1258dad0) =====
section
-- ===== recut (n1): moved from Q18A (9 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodecBridge
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

-- `regValue` below is always `W4_ShadowCodec.regValue` (the bare name would resolve to the framework `ECDSAAdd.regValue`).

theorem adapt0b_valid (L : Layout) (B m : Nat) (f3 f4 sgn : Wire) (hBm : m + 3 ≤ B)
    (hn : ([f3, f4, sgn] ++ reg L.S B ++ reg L.D B ++ reg L.C 2).Nodup) :
    ProgramValid (adapt0b L B m f3 f4 sgn) := by
  have hlen : B - m - 2 = (B - m - 3) + 1 := by omega
  unfold adapt0b; rw [hlen, railSegment_succ]; unfold norWithPeak
  rw [programValid_append, programValid_append]
  refine ⟨⟨xOnL_valid _, ?_⟩, xOnL_valid _⟩
  have hnd_ac : (L.D (m + 2) :: (railSegment L.D (m + 2 + 1) (B - m - 3) ++ railSegment L.S (m + 2) (B - m - 3))).Nodup := by
    apply nodup_of_subcount _ _ hn
    intro q; simp only [List.count_cons, List.count_append, List.count_nil]
    have hD : (L.D (m + 2) :: railSegment L.D (m + 2 + 1) (B - m - 3)).count q ≤ (reg L.D B).count q := by
      rw [← railSegment_succ, ← hlen, reg_split_m2 L.D B m hBm, List.count_append]; omega
    have hS : (railSegment L.S (m + 2) (B - m - 3)).count q ≤ (reg L.S B).count q := by
      rw [reg_split_m2 L.S B m hBm, railSegment_split_top L.S B m hBm, List.count_append, List.count_append]; omega
    simp only [List.count_cons] at hD; omega
  apply andChainWithPeak_valid _ _ _ _ hnd_ac
  intro w hw
  have h9 := adapt0b_nine_nodup L B m f3 f4 sgn w hBm hn hw
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    not_or, not_false_eq_true, and_true] at h9
  intro i hi
  simp only [adapt0bPeak, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [Challenge.instructionValid, Challenge.correctionValid, Ne.symm]

/-- Exact operational semantics of `andChainWithPeak` with a peak `peak w` that ONLY modifies wires
    disjoint from `xs ++ anc` (e.g., `adapt0bPeak` only modifies `f3, f4`!). -/

theorem measureX_cz_uncomp (a b t : Wire) (s : State) (mt : List Bool)
    (hat : a ≠ t) (hbt : b ≠ t) (ht : s.basis t = (s.basis a && s.basis b)) :
    let out := run [.measureX t [] [.CZ a b]] mt s
    out.phase = s.phase ∧ out.basis t = false ∧ (∀ q, q ≠ t → out.basis q = s.basis q) := by
  cases ha : s.basis a <;> cases hb : s.basis b <;> cases hm : mt.head?.getD false
  all_goals
    rw [ha, hb] at ht
    refine ⟨?_, ?_, ?_⟩
    · simp [run, measureAndCorrect, ECDSAAdd.correct, writeBit, Function.update, ht, ha, hb, hm, hat, hbt, Ne.symm hat, Ne.symm hbt]
    · simp [run, measureAndCorrect, ECDSAAdd.correct, writeBit, Function.update, ht, ha, hb, hm, hat, hbt, Ne.symm hat, Ne.symm hbt]
    · intro q hqt; simp [run, measureAndCorrect, ECDSAAdd.correct, writeBit, Function.update, ht, ha, hb, hm, hqt]

theorem andChain_run_disj : ∀ (xs anc : List Wire) (cur : Wire) (peak : Wire → Program)
    (s : State) (m : List Bool) (f3 f4 : Wire) (v3 v4 : Bool),
    xs.length ≤ anc.length →
    ([f3, f4, cur] ++ xs ++ anc).Nodup →
    (∀ q ∈ anc.take xs.length, s.basis q = false) →
    (∀ w (st : State) (mp : List Bool),
      (w = cur ∨ w ∈ anc.take xs.length) →
      (∀ q, q ∉ anc → st.basis q = s.basis q) →
      st.basis w = (s.basis cur && xs.all s.basis) →
      let o := run (peak w) mp st
      o.phase = st.phase ∧
      o.basis f3 = v3 ∧ o.basis f4 = v4 ∧
      (∀ q, q ≠ f3 → q ≠ f4 → o.basis q = st.basis q)) →
    let out := run (andChainWithPeak xs anc cur peak) m s
    out.phase = s.phase ∧
    out.basis f3 = v3 ∧ out.basis f4 = v4 ∧
    (∀ q, q ≠ f3 → q ≠ f4 → out.basis q = s.basis q)
  | [], _, cur, peak, s, m, f3, f4, v3, v4, _, _, _, hpeak => by
    have hp := hpeak cur s m (Or.inl rfl) (fun _ _ => rfl) (by simp)
    exact hp
  | x :: xs, a :: as, cur, peak, s, m, f3, f4, v3, v4, hlen, hn, hcl, hpeak => by
    have ha0 : s.basis a = false := hcl a (by simp)
    have h5 : [f3, f4, cur, x, a].Nodup := by
      apply nodup_of_subcount ([f3, f4, cur] ++ (x :: xs) ++ (a :: as)) _ hn
      intro q; simp only [List.count_cons, List.count_append, List.count_nil]; omega
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, not_false_eq_true, and_true] at h5
    obtain ⟨⟨h34, h3c, h3x, h3a⟩, ⟨h4c, h4x, h4a⟩, ⟨hcx, hca⟩, hxa⟩ := h5
    have hsub_nd : ([f3, f4, a] ++ xs ++ as).Nodup := by
      apply nodup_of_subcount ([f3, f4, cur] ++ (x :: xs) ++ (a :: as)) _ hn
      intro q; simp only [List.count_cons, List.count_append, List.count_nil]; omega
    set s1 := run [.CCX cur x a] [] s
    have hs1_a : s1.basis a = (s.basis cur && s.basis x) := by simp [s1, run, writeBit, Function.update, ha0]
    have hs1_oth : ∀ q, q ≠ a → s1.basis q = s.basis q := fun q hq => by simp [s1, run, writeBit, Function.update, hq]
    have hcl1 : ∀ q ∈ as.take xs.length, s1.basis q = false := fun q hq => by
      have hqa : q ≠ a := by
        intro e; subst e; have hcnt := List.nodup_iff_count_le_one.mp hn q
        simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
        have := List.count_pos_iff.mpr (List.mem_of_mem_take hq); simp at hcnt; omega
      rw [hs1_oth q hqa]; exact hcl q (by simp [List.take]; exact Or.inr hq)
    have hpeak1 : ∀ w (st : State) (mp : List Bool),
        (w = a ∨ w ∈ as.take xs.length) →
        (∀ q, q ∉ as → st.basis q = s1.basis q) →
        st.basis w = (s1.basis a && xs.all s1.basis) →
        let o := run (peak w) mp st
        o.phase = st.phase ∧ o.basis f3 = v3 ∧ o.basis f4 = v4 ∧
        (∀ q, q ≠ f3 → q ≠ f4 → o.basis q = st.basis q) := by
      intro w st mp hw hst hval
      have hw' : w = cur ∨ w ∈ (a :: as).take (x :: xs).length := by
        right; simp only [List.length_cons, List.take_succ_cons, List.mem_cons]; exact hw
      have hst' : ∀ q, q ∉ a :: as → st.basis q = s.basis q := fun q hq => by
        simp only [List.mem_cons, not_or] at hq
        rw [hst q hq.2, hs1_oth q hq.1]
      have hall_eq : xs.all s1.basis = xs.all s.basis := by
        apply list_all_congr; intro q hq
        have hqa : q ≠ a := by
          intro e; subst e; have hcnt := List.nodup_iff_count_le_one.mp hn q
          simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
          have := List.count_pos_iff.mpr hq; simp at hcnt; omega
        rw [hs1_oth q hqa]
      have hval' : st.basis w = (s.basis cur && (x :: xs).all s.basis) := by
        rw [hval, hs1_a, hall_eq]; simp [Bool.and_assoc]
      exact hpeak w st mp hw' hst' hval'
    set mm := m.take (measurementCount (andChainWithPeak xs as a peak))
    set mt := m.drop (measurementCount (andChainWithPeak xs as a peak))
    have ih := andChain_run_disj xs as a peak s1 mm f3 f4 v3 v4 (by simp at hlen ⊢; omega) hsub_nd hcl1 hpeak1
    set s2 := run (andChainWithPeak xs as a peak) mm s1
    have hrun' : run (andChainWithPeak (x :: xs) (a :: as) cur peak) m s =
        run [.measureX a [] [.CZ cur x]] mt s2 := by
      rw [andChainWithPeak]
      exact run_triple_mid_meas [.CCX cur x a] (andChainWithPeak xs as a peak) [.measureX a [] [.CZ cur x]] m s rfl
    rw [hrun']
    have hs2_a : s2.basis a = (s.basis cur && s.basis x) := by rw [ih.2.2.2 a (Ne.symm h3a) (Ne.symm h4a), hs1_a]
    have hs2_c : s2.basis cur = s.basis cur := by rw [ih.2.2.2 cur (Ne.symm h3c) (Ne.symm h4c), hs1_oth cur hca]
    have hs2_x : s2.basis x = s.basis x := by rw [ih.2.2.2 x (Ne.symm h3x) (Ne.symm h4x), hs1_oth x hxa]
    have hpop : let out := run [.measureX a [] [.CZ cur x]] mt s2
        out.phase = s2.phase ∧ out.basis a = false ∧ (∀ q, q ≠ a → out.basis q = s2.basis q) :=
      measureX_cz_uncomp cur x a s2 mt hca hxa (by rw [hs2_a, hs2_c, hs2_x])
    refine ⟨hpop.1.trans ih.1, ?_, ?_, ?_⟩
    · rw [hpop.2.2 f3 h3a, ih.2.1]
    · rw [hpop.2.2 f4 h4a, ih.2.2.1]
    · intro q hq3 hq4
      by_cases hqa : q = a
      · subst hqa; exact hpop.2.1.trans ha0.symm
      · rw [hpop.2.2 q hqa, ih.2.2.2 q hq3 hq4, hs1_oth q hqa]
  | _ :: _, [], _, _, _, _, _, _, _, _, hlen, _, _, _ => by simp at hlen

/-- Exact operational semantics of `adapt0b`:
    on ANY oriented shadow state (after `lowOrient`), toggles `f3` by `S[m+1] || (D[m+2..B-1] ≠ 0)`
    and toggles `f4` by `(D[m+2..B-1] == 0) && S[m+1] && (D[m]^sgn) && !(D[m+1]^sgn)`,
    preserving phase and EVERY other wire! -/
theorem adapt0b_run (L : Layout) (B m : Nat) (f3 f4 sgn : Wire) (s : State) (mt : List Bool)
    (hBm : m + 3 ≤ B)
    (hn : ([f3, f4, sgn] ++ reg L.S B ++ reg L.D B ++ reg L.C 2).Nodup)
    (hShi0 : ∀ q ∈ railSegment L.S (m + 2) (B - m - 3), s.basis q = false)
    (hC0 : s.basis (L.C 0) = false ∧ s.basis (L.C 1) = false) :
    let norHi := decide (W4_ShadowCodec.regValue (railSegment L.D (m + 2) (B - m - 2)) s.basis = 0)
    let out := run (adapt0b L B m f3 f4 sgn) mt s
    out.phase = s.phase ∧
    out.basis f3 = (s.basis f3 ^^ (s.basis (L.S (m + 1)) || !norHi)) ∧
    out.basis f4 = (s.basis f4 ^^ (norHi && s.basis (L.S (m + 1)) &&
      (s.basis (L.D m) ^^ s.basis sgn) && !(s.basis (L.D (m + 1)) ^^ s.basis sgn))) ∧
    (∀ q, q ≠ f3 → q ≠ f4 → out.basis q = s.basis q) := by
  have hlen : B - m - 2 = (B - m - 3) + 1 := by omega
  set hiD := railSegment L.D (m + 2) (B - m - 2)
  set ancS := railSegment L.S (m + 2) (B - m - 3)
  have hhiD_eq : hiD = L.D (m + 2) :: railSegment L.D (m + 2 + 1) (B - m - 3) := by
    simp only [hiD]; rw [hlen, railSegment_succ]
  have hnd_hiD : hiD.Nodup := by
    apply nodup_of_subcount _ _ hn
    intro q; simp only [List.count_cons, List.count_append, List.count_nil]
    have hD : hiD.count q ≤ (reg L.D B).count q := by
      rw [reg_split_m2 L.D B m hBm, List.count_append]; dsimp only [hiD]; omega
    omega
  have hnd_ac : ([f3, f4, L.D (m + 2)] ++ railSegment L.D (m + 2 + 1) (B - m - 3) ++ ancS).Nodup := by
    apply nodup_of_subcount _ _ hn
    intro q; simp only [List.count_cons, List.count_append, List.count_nil]
    have hD : (L.D (m + 2) :: railSegment L.D (m + 2 + 1) (B - m - 3)).count q ≤ (reg L.D B).count q := by
      rw [← hhiD_eq, reg_split_m2 L.D B m hBm, List.count_append]; dsimp only [hiD]; omega
    have hS : ancS.count q ≤ (reg L.S B).count q := by
      rw [reg_split_m2 L.S B m hBm, railSegment_split_top L.S B m hBm, List.count_append, List.count_append]; dsimp only [ancS]; omega
    simp only [List.count_cons] at hD; omega
  have hnot_hiD : ∀ q, q ∈ [f3, f4, sgn, L.S (m + 1), L.D m, L.D (m + 1), L.C 0, L.C 1] ++ ancS →
      q ∉ hiD := by
    intro q hq hm
    have hcnt := List.nodup_iff_count_le_one.mp hn q
    rw [reg_split_m2 L.D B m hBm] at hcnt
    simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
    have hhi : 1 ≤ (railSegment L.D (m + 2) (B - m - 2)).count q := List.count_pos_iff.mpr hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hmem
    · simp at hcnt; omega
    · simp at hcnt; omega
    · simp at hcnt; omega
    · have := List.count_pos_iff.mpr (mem_reg_of_lt L.S B (m + 1) (by omega)); omega
    · have := List.count_pos_iff.mpr (mem_reg_of_lt L.D (m + 2) m (by omega)); omega
    · have := List.count_pos_iff.mpr (mem_reg_of_lt L.D (m + 2) (m + 1) (by omega)); omega
    · have := List.count_pos_iff.mpr (mem_reg_of_lt L.C 2 0 (by omega)); omega
    · have := List.count_pos_iff.mpr (mem_reg_of_lt L.C 2 1 (by omega)); omega
    · have := List.count_pos_iff.mpr (railSegment_sub_reg L.S B (m + 2) (B - m - 3) (by omega) q hmem); omega
  -- Step 1: xOnL hiD
  set s1 := run (xOnL hiD) [] s
  have hx1 := xOnL_run hiD hnd_hiD s []
  have hrun_full : run (adapt0b L B m f3 f4 sgn) mt s =
      run (xOnL hiD) [] (run (andChainWithPeak (railSegment L.D (m + 2 + 1) (B - m - 3)) ancS (L.D (m + 2))
        (adapt0bPeak L m f3 f4 sgn)) mt s1) := by
    unfold adapt0b; rw [hlen, railSegment_succ]; dsimp only [norWithPeak]
    rw [← hhiD_eq, List.append_assoc, run_append_meas0 (xOnL hiD) _ mt s (xOnL_counts hiD).2,
      run_append, run_zero_meas (xOnL hiD) (xOnL_counts hiD).2, run_take]
  rw [hrun_full]
  -- Evaluate `s1.basis (L.D (m+2)) && (railSegment L.D (m+3) (B-m-3)).all s1.basis = norHi`!
  have hnor_eq : (s1.basis (L.D (m + 2)) && (railSegment L.D (m + 2 + 1) (B - m - 3)).all s1.basis) =
      decide (W4_ShadowCodec.regValue hiD s.basis = 0) := by
    have hall : hiD.all s1.basis = decide (W4_ShadowCodec.regValue hiD s.basis = 0) := by
      by_cases hz : W4_ShadowCodec.regValue hiD s.basis = 0
      · rw [decide_eq_true hz]
        have hf := all_false_of_regValue_zero hiD s.basis hz
        exact List.all_eq_true.mpr (fun q hq => by rw [hx1.2.1 q hq, hf q hq]; rfl)
      · rw [decide_eq_false hz]
        by_contra htr
        have htrue : hiD.all s1.basis = true := by
          cases h' : hiD.all s1.basis
          · exact absurd h' htr
          · rfl
        have hf : ∀ q ∈ hiD, s.basis q = false := fun q hq => by
          have h1 := List.all_eq_true.mp htrue q hq
          rw [hx1.2.1 q hq] at h1
          cases hb : s.basis q
          · rfl
          · rw [hb] at h1; exact absurd h1 (by decide)
        exact hz (regValue_zero_of_all_false hiD s.basis hf)
    conv_lhs at hall => rw [hhiD_eq, List.all_cons]
    exact hall
  have hcl1 : ∀ q ∈ ancS.take (railSegment L.D (m + 2 + 1) (B - m - 3)).length, s1.basis q = false := fun q hq => by
    have hm := List.mem_of_mem_take hq
    rw [hx1.2.2 q (hnot_hiD q (List.mem_append_right _ hm)), hShi0 q hm]
  set norHi := decide (W4_ShadowCodec.regValue hiD s.basis = 0)
  set v3 := s.basis f3 ^^ (s.basis (L.S (m + 1)) || !norHi)
  set v4 := s.basis f4 ^^ (norHi && s.basis (L.S (m + 1)) &&
    (s.basis (L.D m) ^^ s.basis sgn) && !(s.basis (L.D (m + 1)) ^^ s.basis sgn))
  -- Verify peak semantics on `adapt0bPeak`!
  have hpeak : ∀ w (st : State) (mp : List Bool),
      (w = L.D (m + 2) ∨ w ∈ ancS.take (railSegment L.D (m + 2 + 1) (B - m - 3)).length) →
      (∀ q, q ∉ ancS → st.basis q = s1.basis q) →
      st.basis w = (s1.basis (L.D (m + 2)) && (railSegment L.D (m + 2 + 1) (B - m - 3)).all s1.basis) →
      let o := run (adapt0bPeak L m f3 f4 sgn w) mp st
      o.phase = st.phase ∧ o.basis f3 = v3 ∧ o.basis f4 = v4 ∧
      (∀ q, q ≠ f3 → q ≠ f4 → o.basis q = st.basis q) := by
    intro w st mp hw hst hval
    rw [hnor_eq] at hval
    have h9 := adapt0b_nine_nodup L B m f3 f4 sgn w hBm hn (hw.imp id List.mem_of_mem_take)
    have hnot_anc : ∀ q ∈ [f3, f4, sgn, L.S (m + 1), L.D m, L.D (m + 1), L.C 0, L.C 1], q ∉ ancS := by
      intro q hq hm
      have hcnt := List.nodup_iff_count_le_one.mp hn q
      rw [reg_split_m2 L.S B m hBm, railSegment_split_top L.S B m hBm] at hcnt
      simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
      have hS : 1 ≤ (railSegment L.S (m + 2) (B - m - 3)).count q := List.count_pos_iff.mpr hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp at hcnt; omega
      · simp at hcnt; omega
      · simp at hcnt; omega
      · have := List.count_pos_iff.mpr (mem_reg_of_lt L.S (m + 2) (m + 1) (by omega)); omega
      · have := List.count_pos_iff.mpr (mem_reg_of_lt L.D B m (by omega)); omega
      · have := List.count_pos_iff.mpr (mem_reg_of_lt L.D B (m + 1) (by omega)); omega
      · have := List.count_pos_iff.mpr (mem_reg_of_lt L.C 2 0 (by omega)); omega
      · have := List.count_pos_iff.mpr (mem_reg_of_lt L.C 2 1 (by omega)); omega
    have hst_eq : ∀ q ∈ [f3, f4, sgn, L.S (m + 1), L.D m, L.D (m + 1), L.C 0, L.C 1], st.basis q = s.basis q := by
      intro q hq; rw [hst q (hnot_anc q hq), hx1.2.2 q (hnot_hiD q (List.mem_append_left _ hq))]
    have hst_c0 : st.basis (L.C 0) = false := (hst_eq _ (by simp)).trans hC0.1
    have hst_c1 : st.basis (L.C 1) = false := (hst_eq _ (by simp)).trans hC0.2
    have hst_f3 : st.basis f3 = s.basis f3 := hst_eq _ (by simp)
    have hst_f4 : st.basis f4 = s.basis f4 := hst_eq _ (by simp)
    have hst_sgn : st.basis sgn = s.basis sgn := hst_eq _ (by simp)
    have hst_Sm1 : st.basis (L.S (m + 1)) = s.basis (L.S (m + 1)) := hst_eq _ (by simp)
    have hst_Dm : st.basis (L.D m) = s.basis (L.D m) := hst_eq _ (by simp)
    have hst_Dm1 : st.basis (L.D (m + 1)) = s.basis (L.D (m + 1)) := hst_eq _ (by simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      not_or, not_false_eq_true, and_true] at h9
    obtain ⟨⟨h34, h3s, h3S, h3Dm, h3Dm1, h3c0, h3c1, h3w⟩,
            ⟨h4s, h4S, h4Dm, h4Dm1, h4c0, h4c1, h4w⟩,
            ⟨hsS, hsDm, hsDm1, hsc0, hsc1, hsw⟩,
            ⟨hSDm, hSDm1, hSc0, hSc1, hSw⟩,
            ⟨hDmDm1, hDmc0, hDmc1, hDmw⟩,
            ⟨hDm1c0, hDm1c1, hDm1w⟩,
            ⟨hc0c1, hc0w⟩, hc1w⟩ := h9
    -- Break adapt0bPeak into 3 short deterministic steps so case-split is instant!
    set pA := run [.CX sgn (L.D m), .CX sgn (L.D (m + 1)), .X (L.D (m + 1)),
      .CCX w (L.S (m + 1)) (L.C 0), .CCX (L.D m) (L.D (m + 1)) (L.C 1),
      .X f3, .CX w f3, .CX (L.C 0) f3, .CCX (L.C 0) (L.C 1) f4] [] st
    set pB := run [.measureX (L.C 1) [] [.CZ (L.D m) (L.D (m + 1))],
      .measureX (L.C 0) [] [.CZ w (L.S (m + 1))]] mp pA
    set pC := run [.X (L.D (m + 1)), .CX sgn (L.D (m + 1)), .CX sgn (L.D m)] [] pB
    have hpeak_eq : run (adapt0bPeak L m f3 f4 sgn w) mp st = pC := by
      unfold adapt0bPeak
      change run (([.CX sgn (L.D m), .CX sgn (L.D (m + 1)), .X (L.D (m + 1)),
        .CCX w (L.S (m + 1)) (L.C 0), .CCX (L.D m) (L.D (m + 1)) (L.C 1),
        .X f3, .CX w f3, .CX (L.C 0) f3, .CCX (L.C 0) (L.C 1) f4] ++
        [.measureX (L.C 1) [] [.CZ (L.D m) (L.D (m + 1))],
         .measureX (L.C 0) [] [.CZ w (L.S (m + 1))]]) ++
        [.X (L.D (m + 1)), .CX sgn (L.D (m + 1)), .CX sgn (L.D m)]) mp st = pC
      rw [run_append, run_zero_meas [.X (L.D (m + 1)), .CX sgn (L.D (m + 1)), .CX sgn (L.D m)] rfl,
        run_take, run_append_meas0 _ _ mp st rfl]
    dsimp only; rw [hpeak_eq]
    have h9' := adapt0b_nine_nodup L B m f3 f4 sgn w hBm hn (hw.imp id List.mem_of_mem_take)
    have hpA_raw := adapt0bPeak_pA_run f3 f4 sgn (L.S (m + 1)) (L.D m) (L.D (m + 1)) (L.C 0) (L.C 1) w st h9' hst_c0 hst_c1
    have hpA_vals :
        pA.phase = st.phase ∧
        pA.basis (L.D m) = (st.basis (L.D m) ^^ st.basis sgn) ∧
        pA.basis (L.D (m + 1)) = !(st.basis (L.D (m + 1)) ^^ st.basis sgn) ∧
        pA.basis (L.C 0) = (st.basis w && st.basis (L.S (m + 1))) ∧
        pA.basis (L.C 1) = ((st.basis (L.D m) ^^ st.basis sgn) && !(st.basis (L.D (m + 1)) ^^ st.basis sgn)) ∧
        pA.basis w = st.basis w ∧ pA.basis (L.S (m + 1)) = st.basis (L.S (m + 1)) ∧ pA.basis sgn = st.basis sgn ∧
        pA.basis f3 = v3 ∧ pA.basis f4 = v4 ∧
        (∀ q, q ≠ L.D m → q ≠ L.D (m + 1) → q ≠ L.C 0 → q ≠ L.C 1 → q ≠ f3 → q ≠ f4 → pA.basis q = st.basis q) := by
      refine ⟨hpA_raw.1, hpA_raw.2.1, hpA_raw.2.2.1, hpA_raw.2.2.2.1, hpA_raw.2.2.2.2.1,
        hpA_raw.2.2.2.2.2.1, hpA_raw.2.2.2.2.2.2.1, hpA_raw.2.2.2.2.2.2.2.1, ?_, ?_, hpA_raw.2.2.2.2.2.2.2.2.2.2⟩
      · rw [hpA_raw.2.2.2.2.2.2.2.2.1, hst_f3, hst_Sm1, hval]
      · rw [hpA_raw.2.2.2.2.2.2.2.2.2.1, hst_f4, hval, hst_Sm1, hst_Dm, hst_Dm1, hst_sgn]
        dsimp only [v4]; simp [Bool.and_assoc]
    have hpB : pB.phase = pA.phase ∧ pB.basis (L.C 1) = false ∧ pB.basis (L.C 0) = false ∧
        (∀ q, q ≠ L.C 1 → q ≠ L.C 0 → pB.basis q = pA.basis q) := by
      have hm1 : let s' := run [.measureX (L.C 1) [] [.CZ (L.D m) (L.D (m + 1))]] (mp.take 1) pA
          s'.phase = pA.phase ∧ s'.basis (L.C 1) = false ∧ (∀ q, q ≠ L.C 1 → s'.basis q = pA.basis q) :=
        measureX_cz_uncomp (L.D m) (L.D (m + 1)) (L.C 1) pA (mp.take 1) hDmc1 hDm1c1
          (by rw [hpA_vals.2.2.2.2.1, hpA_vals.2.1, hpA_vals.2.2.1])
      set s' := run [.measureX (L.C 1) [] [.CZ (L.D m) (L.D (m + 1))]] (mp.take 1) pA
      have hpB_eq : pB = run [.measureX (L.C 0) [] [.CZ w (L.S (m + 1))]] (mp.drop 1) s' := by
        change run ([.measureX (L.C 1) [] [.CZ (L.D m) (L.D (m + 1))]] ++
          [.measureX (L.C 0) [] [.CZ w (L.S (m + 1))]]) mp pA = _
        rw [run_append]; rfl
      have hm2 : let s'' := run [.measureX (L.C 0) [] [.CZ w (L.S (m + 1))]] (mp.drop 1) s'
          s''.phase = s'.phase ∧ s''.basis (L.C 0) = false ∧ (∀ q, q ≠ L.C 0 → s''.basis q = s'.basis q) :=
        measureX_cz_uncomp w (L.S (m + 1)) (L.C 0) s' (mp.drop 1) (Ne.symm hc0w) hSc0
          (by rw [hm1.2.2 (L.C 0) hc0c1, hm1.2.2 w (Ne.symm hc1w), hm1.2.2 (L.S (m + 1)) hSc1,
            hpA_vals.2.2.2.1, hpA_vals.2.2.2.2.2.1, hpA_vals.2.2.2.2.2.2.1])
      rw [hpB_eq]
      refine ⟨hm2.1.trans hm1.1, (hm2.2.2 (L.C 1) (Ne.symm hc0c1)).trans hm1.2.1, hm2.2.1,
        fun q hq1 hq0 => (hm2.2.2 q hq0).trans (hm1.2.2 q hq1)⟩
    refine ⟨hpB.1.trans hpA_vals.1, ?_, ?_, ?_⟩
    · simp [pC, run, writeBit, Function.update, h3Dm, h3Dm1, hpB.2.2.2 f3 h3c1 h3c0, hpA_vals.2.2.2.2.2.2.2.2.1]
    · simp [pC, run, writeBit, Function.update, h4Dm, h4Dm1, hpB.2.2.2 f4 h4c1 h4c0, hpA_vals.2.2.2.2.2.2.2.2.2.1]
    · intro q hq3 hq4
      by_cases h1 : q = L.D m
      · subst h1
        rw [show pC.basis (L.D m) = (pB.basis (L.D m) ^^ pB.basis sgn) by
          simp [pC, run, writeBit, Function.update, hDmDm1, hsDm, hsDm1, Ne.symm hDmDm1, Ne.symm hsDm, Ne.symm hsDm1, Bool.xor_comm]]
        rw [hpB.2.2.2 (L.D m) hDmc1 hDmc0, hpB.2.2.2 sgn hsc1 hsc0, hpA_vals.2.1, hpA_vals.2.2.2.2.2.2.2.1]
        cases st.basis (L.D m) <;> cases st.basis sgn <;> rfl
      · by_cases h2 : q = L.D (m + 1)
        · subst h2
          rw [show pC.basis (L.D (m + 1)) = (!pB.basis (L.D (m + 1)) ^^ pB.basis sgn) by
            simp [pC, run, writeBit, Function.update, hDmDm1, hsDm1, Ne.symm hDmDm1, Ne.symm hsDm1, Bool.xor_comm]]
          rw [hpB.2.2.2 (L.D (m + 1)) hDm1c1 hDm1c0, hpB.2.2.2 sgn hsc1 hsc0, hpA_vals.2.2.1, hpA_vals.2.2.2.2.2.2.2.1]
          cases st.basis (L.D (m + 1)) <;> cases st.basis sgn <;> rfl
        · by_cases h3 : q = L.C 0
          · subst h3; simp [pC, run, writeBit, Function.update, hDmc0, hDm1c0, Ne.symm hDmc0, Ne.symm hDm1c0, hpB.2.2.1, hst_c0]
          · by_cases h4 : q = L.C 1
            · subst h4; simp [pC, run, writeBit, Function.update, hDmc1, hDm1c1, Ne.symm hDmc1, Ne.symm hDm1c1, hpB.2.1, hst_c1]
            · simp [pC, run, writeBit, Function.update, h1, h2, hpB.2.2.2 q h4 h3, hpA_vals.2.2.2.2.2.2.2.2.2.2 q h1 h2 h3 h4 hq3 hq4]
  have hmid := andChain_run_disj (railSegment L.D (m + 2 + 1) (B - m - 3)) ancS (L.D (m + 2))
    (adapt0bPeak L m f3 f4 sgn) s1 mt f3 f4 v3 v4 (by simp [railSegment, ancS]) hnd_ac hcl1 hpeak
  set s2 := run (andChainWithPeak (railSegment L.D (m + 2 + 1) (B - m - 3)) ancS (L.D (m + 2))
    (adapt0bPeak L m f3 f4 sgn)) mt s1
  have hx2 := xOnL_run hiD hnd_hiD s2 []
  refine ⟨hx2.1.trans (hmid.1.trans hx1.1), ?_, ?_, ?_⟩
  · rw [hx2.2.2 f3 (hnot_hiD f3 (by simp)), hmid.2.1]
  · rw [hx2.2.2 f4 (hnot_hiD f4 (by simp)), hmid.2.2.1]
  · intro q hq3 hq4
    by_cases hm : q ∈ hiD
    · rw [hx2.2.1 q hm, hmid.2.2.2 q hq3 hq4, hx1.2.1 q hm, Bool.not_not]
    · rw [hx2.2.2 q hm, hmid.2.2.2 q hq3 hq4, hx1.2.2 q hm]

/-- Operational semantics of `constGeUncond`: unconditional `f4 ^= decide (m + 2 ≤ W4_ShadowCodec.regValue A)`. -/

theorem push_or_comp (a cur w : Wire) (s : State)
    (hca : cur ≠ a) (hcw : cur ≠ w) (haw : a ≠ w) (hw0 : s.basis w = false) :
    let s1 := run [.X a, .X cur, .CCX a cur w, .X w, .X cur, .X a] [] s
    s1.basis w = (s.basis a || s.basis cur) ∧
    (∀ q, q ≠ w → s1.basis q = s.basis q) := by
  let t1 := run [.X a] [] s
  let t2 := run [.X cur] [] t1
  let t3 := run [.CCX a cur w] [] t2
  let t4 := run [.X w] [] t3
  let t5 := run [.X cur] [] t4
  let t6 := run [.X a] [] t5
  have h1 : ∀ q, t1.basis q = if q = a then !s.basis a else s.basis q := fun q => by by_cases h : q = a <;> simp [t1, run, writeBit, Function.update, h]
  have h2 : ∀ q, t2.basis q = if q = cur then !t1.basis cur else t1.basis q := fun q => by by_cases h : q = cur <;> simp [t2, run, writeBit, Function.update, h]
  have h3 : ∀ q, t3.basis q = if q = w then (t2.basis w ^^ (t2.basis a && t2.basis cur)) else t2.basis q := fun q => by by_cases h : q = w <;> simp [t3, run, writeBit, Function.update, h]
  have h4 : ∀ q, t4.basis q = if q = w then !t3.basis w else t3.basis q := fun q => by by_cases h : q = w <;> simp [t4, run, writeBit, Function.update, h]
  have h5 : ∀ q, t5.basis q = if q = cur then !t4.basis cur else t4.basis q := fun q => by by_cases h : q = cur <;> simp [t5, run, writeBit, Function.update, h]
  have h6 : ∀ q, t6.basis q = if q = a then !t5.basis a else t5.basis q := fun q => by by_cases h : q = a <;> simp [t6, run, writeBit, Function.update, h]
  change t6.basis w = _ ∧ ∀ q, q ≠ w → t6.basis q = s.basis q
  have ht2a : t2.basis a = !s.basis a := by rw [h2, if_neg (Ne.symm hca), h1, if_pos rfl]
  have ht2c : t2.basis cur = !s.basis cur := by rw [h2, if_pos rfl, h1, if_neg hca]
  have ht2w : t2.basis w = false := by rw [h2, if_neg (Ne.symm hcw), h1, if_neg (Ne.symm haw), hw0]
  constructor
  · rw [h6, if_neg (Ne.symm haw), h5, if_neg (Ne.symm hcw), h4, if_pos rfl, h3, if_pos rfl, ht2w, ht2a, ht2c]
    cases s.basis a <;> cases s.basis cur <;> rfl
  · intro q hqw
    by_cases hqa : q = a
    · subst hqa; rw [h6, if_pos rfl, h5, if_neg (Ne.symm hca), h4, if_neg haw, h3, if_neg haw, ht2a, Bool.not_not]
    · by_cases hqc : q = cur
      · subst hqc; rw [h6, if_neg hca, h5, if_pos rfl, h4, if_neg hcw, h3, if_neg hcw, ht2c, Bool.not_not]
      · rw [h6, if_neg hqa, h5, if_neg hqc, h4, if_neg hqw, h3, if_neg hqw, h2, if_neg hqc, h1, if_neg hqa]

theorem pop_or_uncomp (a cur w : Wire) (s2 : State) (mt : List Bool)
    (hca : cur ≠ a) (hcw : cur ≠ w) (haw : a ≠ w)
    (hw : s2.basis w = (s2.basis a || s2.basis cur)) :
    let out := run [.X a, .X cur, .X w, .measureX w [] [.CZ a cur], .X cur, .X a] mt s2
    out.phase = s2.phase ∧ out.basis w = false ∧ (∀ q, q ≠ w → out.basis q = s2.basis q) := by
  let t1 := run [.X a] [] s2
  let t2 := run [.X cur] [] t1
  let t3 := run [.X w] [] t2
  let t4 := run [.measureX w [] [.CZ a cur]] mt t3
  let t5 := run [.X cur] [] t4
  let t6 := run [.X a] [] t5
  have h1 : ∀ q, t1.basis q = if q = a then !s2.basis a else s2.basis q := fun q => by by_cases h : q = a <;> simp [t1, run, writeBit, Function.update, h]
  have h2 : ∀ q, t2.basis q = if q = cur then !t1.basis cur else t1.basis q := fun q => by by_cases h : q = cur <;> simp [t2, run, writeBit, Function.update, h]
  have h3 : ∀ q, t3.basis q = if q = w then !t2.basis w else t2.basis q := fun q => by by_cases h : q = w <;> simp [t3, run, writeBit, Function.update, h]
  have ht3a : t3.basis a = !s2.basis a := by rw [h3, if_neg haw, h2, if_neg (Ne.symm hca), h1, if_pos rfl]
  have ht3c : t3.basis cur = !s2.basis cur := by rw [h3, if_neg hcw, h2, if_pos rfl, h1, if_neg hca]
  have ht3w : t3.basis w = (!s2.basis a && !s2.basis cur) := by
    rw [h3, if_pos rfl, h2, if_neg (Ne.symm hcw), h1, if_neg (Ne.symm haw), hw]
    cases s2.basis a <;> cases s2.basis cur <;> rfl
  have hm4 : t4.phase = t3.phase ∧ t4.basis w = false ∧ (∀ q, q ≠ w → t4.basis q = t3.basis q) :=
    measureX_cz_uncomp a cur w t3 mt haw hcw (by rw [ht3w, ht3a, ht3c])
  have h5 : ∀ q, t5.basis q = if q = cur then !t4.basis cur else t4.basis q := fun q => by by_cases h : q = cur <;> simp [t5, run, writeBit, Function.update, h]
  have h6 : ∀ q, t6.basis q = if q = a then !t5.basis a else t5.basis q := fun q => by by_cases h : q = a <;> simp [t6, run, writeBit, Function.update, h]
  change t6.phase = s2.phase ∧ t6.basis w = false ∧ ∀ q, q ≠ w → t6.basis q = s2.basis q
  refine ⟨hm4.1, ?_, ?_⟩
  · rw [h6, if_neg (Ne.symm haw), h5, if_neg (Ne.symm hcw), hm4.2.1]
  · intro q hqw
    by_cases hqa : q = a
    · subst q; rw [h6, if_pos rfl, h5, if_neg (Ne.symm hca), hm4.2.2 a haw, ht3a, Bool.not_not]
    · by_cases hqc : q = cur
      · subst q; rw [h6, if_neg hca, h5, if_pos rfl, hm4.2.2 cur hcw, ht3c, Bool.not_not]
      · rw [h6, if_neg hqa, h5, if_neg hqc, hm4.2.2 q hqw, h3, if_neg hqw, h2, if_neg hqc, h1, if_neg hqa]

theorem constGeUncondRec_run : ∀ (A anc : List Wire) (K : Nat) (target cur : Wire) (s : State) (m : List Bool),
    A.length ≤ anc.length →
    ([target, cur] ++ A ++ anc).Nodup →
    (∀ q ∈ anc.take A.length, s.basis q = false) →
    let out := run (constGeUncondRec A anc K target cur) m s
    out.phase = s.phase ∧
    out.basis target = (s.basis target ^^
      decide (2 ^ A.length ≤ W4_ShadowCodec.regValue A s.basis + K % 2 ^ A.length + (s.basis cur).toNat)) ∧
    (∀ q, q ≠ target → out.basis q = s.basis q)
  | [], _, K, target, cur, s, m, _, hn, _ => by
      have htc : target ≠ cur := by
        have hcnt := List.nodup_iff_count_le_one.mp hn target
        simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
        intro e; subst e; simp at hcnt; omega
      refine ⟨rfl, ?_, ?_⟩
      · cases hcur : s.basis cur <;> simp [constGeUncondRec, run, W4_ShadowCodec.regValue, writeBit, Function.update, hcur, Nat.mod_one]
      · intro q hq; simp [constGeUncondRec, run, writeBit, Function.update, hq]
  | a :: as, w :: ws, K, target, cur, s, m, hlen, hn, hclean => by
      have hw0 : s.basis w = false := hclean w (by simp)
      have hsub_nd : ([target, w] ++ as ++ ws).Nodup := by
        apply nodup_of_subcount ([target, cur] ++ (a :: as) ++ (w :: ws)) _ hn
        intro q; simp only [List.count_cons, List.count_append, List.count_nil]; omega
      have h4 : [target, cur, a, w].Nodup := by
        apply nodup_of_subcount ([target, cur] ++ (a :: as) ++ (w :: ws)) _ hn
        intro q; simp only [List.count_cons, List.count_append, List.count_nil]; omega
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, not_false_eq_true, and_true] at h4
      obtain ⟨⟨htc, hta, htw⟩, ⟨hca, hcw⟩, haw⟩ := h4
      have hpow : 2 ^ (a :: as).length = 2 * 2 ^ as.length := by
        simp [List.length_cons, Nat.pow_succ, Nat.mul_comm]
      have hKsplit : K % (2 * 2 ^ as.length) = K % 2 + 2 * ((K / 2) % 2 ^ as.length) := by
        have hdiv := Nat.mod_mul_right_div_self K 2 (2 ^ as.length)
        have hmod2 : (K % (2 * 2 ^ as.length)) % 2 = K % 2 :=
          Nat.mod_mod_of_dvd K (Nat.dvd_mul_right 2 (2 ^ as.length))
        have hdm := (Nat.div_add_mod (K % (2 * 2 ^ as.length)) 2).symm
        omega
      by_cases hK : K % 2 = 0
      · set s1 := run [.CCX a cur w] [] s
        have hs1_w : s1.basis w = (s.basis a && s.basis cur) := by simp [s1, run, writeBit, Function.update, hw0]
        have hs1_oth : ∀ q, q ≠ w → s1.basis q = s.basis q := fun q hq => by simp [s1, run, writeBit, Function.update, hq]
        have hcl1 : ∀ q ∈ ws.take as.length, s1.basis q = false := fun q hq => by
          have hqw : q ≠ w := by
            intro e; subst e; have hcnt := List.nodup_iff_count_le_one.mp hn q
            simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
            have := List.count_pos_iff.mpr (List.mem_of_mem_take hq); simp at hcnt; omega
          rw [hs1_oth q hqw]; exact hclean q (by simp [List.take]; exact Or.inr hq)
        set mm := m.take (measurementCount (constGeUncondRec as ws (K / 2) target w))
        set mt := m.drop (measurementCount (constGeUncondRec as ws (K / 2) target w))
        have ih := constGeUncondRec_run as ws (K / 2) target w s1 mm (by simp at hlen ⊢; omega) hsub_nd hcl1
        set s2 := run (constGeUncondRec as ws (K / 2) target w) mm s1
        have hrun' : run (constGeUncondRec (a :: as) (w :: ws) K target cur) m s =
            run [.measureX w [] [.CZ a cur]] mt s2 := by
          rw [constGeUncondRec, if_pos hK]
          exact run_triple_mid_meas [.CCX a cur w] (constGeUncondRec as ws (K / 2) target w)
            [.measureX w [] [.CZ a cur]] m s rfl
        rw [hrun']
        have hs2_w : s2.basis w = (s.basis a && s.basis cur) := by rw [ih.2.2 w (Ne.symm htw), hs1_w]
        have hs2_a : s2.basis a = s.basis a := by rw [ih.2.2 a (Ne.symm hta), hs1_oth a haw]
        have hs2_c : s2.basis cur = s.basis cur := by rw [ih.2.2 cur (Ne.symm htc), hs1_oth cur hcw]
        have hs2_as : W4_ShadowCodec.regValue as s1.basis = W4_ShadowCodec.regValue as s.basis := by
          apply regValue_congr; intro q hq; apply hs1_oth q; intro e; subst e
          have hcnt := List.nodup_iff_count_le_one.mp hn q
          simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
          have := List.count_pos_iff.mpr hq; simp at hcnt; omega
        have hpop : let out := run [.measureX w [] [.CZ a cur]] mt s2
            out.phase = s2.phase ∧ out.basis w = false ∧ (∀ q, q ≠ w → out.basis q = s2.basis q) :=
          measureX_cz_uncomp a cur w s2 mt haw hcw (by rw [hs2_w, hs2_a, hs2_c])
        refine ⟨hpop.1.trans ih.1, ?_, ?_⟩
        · rw [hpop.2.2 target htw, ih.2.1, hs1_oth target htw, hs1_w, hs2_as, regValue_cons, hpow, hKsplit, hK]
          cases s.basis a <;> cases s.basis cur <;> simp only [Bool.false_and, Bool.true_and,
            Bool.toNat_false, Bool.toNat_true] <;>
          · congr 1; by_cases h1 : 2 ^ as.length ≤ W4_ShadowCodec.regValue as s.basis + (K / 2) % 2 ^ as.length + 1 <;>
              by_cases h2 : 2 ^ as.length ≤ W4_ShadowCodec.regValue as s.basis + (K / 2) % 2 ^ as.length <;> simp_all <;> omega
        · intro q hqt
          by_cases hqw : q = w
          · subst hqw; exact hpop.2.1.trans hw0.symm
          · rw [hpop.2.2 q hqw, ih.2.2 q hqt, hs1_oth q hqw]
      · have hK1 : K % 2 = 1 := by omega
        set s1 := run [.X a, .X cur, .CCX a cur w, .X w, .X cur, .X a] [] s
        have hpush := push_or_comp a cur w s hca hcw haw hw0
        have hs1_w : s1.basis w = (s.basis a || s.basis cur) := hpush.1
        have hs1_oth : ∀ q, q ≠ w → s1.basis q = s.basis q := hpush.2
        have hcl1 : ∀ q ∈ ws.take as.length, s1.basis q = false := fun q hq => by
          have hqw : q ≠ w := by
            intro e; subst e; have hcnt := List.nodup_iff_count_le_one.mp hn q
            simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
            have := List.count_pos_iff.mpr (List.mem_of_mem_take hq); simp at hcnt; omega
          rw [hs1_oth q hqw]; exact hclean q (by simp [List.take]; exact Or.inr hq)
        set mm := m.take (measurementCount (constGeUncondRec as ws (K / 2) target w))
        set mt := m.drop (measurementCount (constGeUncondRec as ws (K / 2) target w))
        have ih := constGeUncondRec_run as ws (K / 2) target w s1 mm (by simp at hlen ⊢; omega) hsub_nd hcl1
        set s2 := run (constGeUncondRec as ws (K / 2) target w) mm s1
        have hrun' : run (constGeUncondRec (a :: as) (w :: ws) K target cur) m s =
            run [.X a, .X cur, .X w, .measureX w [] [.CZ a cur], .X cur, .X a] mt s2 := by
          rw [constGeUncondRec, if_neg hK]
          exact run_triple_mid_meas [.X a, .X cur, .CCX a cur w, .X w, .X cur, .X a]
            (constGeUncondRec as ws (K / 2) target w)
            [.X a, .X cur, .X w, .measureX w [] [.CZ a cur], .X cur, .X a] m s rfl
        rw [hrun']
        have hs2_w : s2.basis w = (s.basis a || s.basis cur) := by rw [ih.2.2 w (Ne.symm htw), hs1_w]
        have hs2_a : s2.basis a = s.basis a := by rw [ih.2.2 a (Ne.symm hta), hs1_oth a haw]
        have hs2_c : s2.basis cur = s.basis cur := by rw [ih.2.2 cur (Ne.symm htc), hs1_oth cur hcw]
        have hs2_as : W4_ShadowCodec.regValue as s1.basis = W4_ShadowCodec.regValue as s.basis := by
          apply regValue_congr; intro q hq; apply hs1_oth q; intro e; subst e
          have hcnt := List.nodup_iff_count_le_one.mp hn q
          simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
          have := List.count_pos_iff.mpr hq; simp at hcnt; omega
        have hpop : let out := run [.X a, .X cur, .X w, .measureX w [] [.CZ a cur], .X cur, .X a] mt s2
            out.phase = s2.phase ∧ out.basis w = false ∧ (∀ q, q ≠ w → out.basis q = s2.basis q) :=
          pop_or_uncomp a cur w s2 mt hca hcw haw (by rw [hs2_w, hs2_a, hs2_c])
        refine ⟨hpop.1.trans ih.1, ?_, ?_⟩
        · rw [hpop.2.2 target htw, ih.2.1, hs1_oth target htw, hs1_w, hs2_as, regValue_cons, hpow, hKsplit, hK1]
          cases s.basis a <;> cases s.basis cur <;> simp only [Bool.false_or, Bool.true_or,
            Bool.toNat_false, Bool.toNat_true] <;>
          · congr 1; by_cases h1 : 2 ^ as.length ≤ W4_ShadowCodec.regValue as s.basis + (K / 2) % 2 ^ as.length + 1 <;>
              by_cases h2 : 2 ^ as.length ≤ W4_ShadowCodec.regValue as s.basis + (K / 2) % 2 ^ as.length <;> simp_all <;> omega
        · intro q hqt
          by_cases hqw : q = w
          · subst hqw; exact hpop.2.1.trans hw0.symm
          · rw [hpop.2.2 q hqw, ih.2.2 q hqt, hs1_oth q hqw]
  | _ :: _, [], _, _, _, _, _, hlen, _, _ => by simp at hlen

theorem constGeUncondSkip_run : ∀ (A anc : List Wire) (K : Nat) (target : Wire) (s : State) (m : List Bool),
    A.length ≤ anc.length →
    (target :: (A ++ anc)).Nodup →
    (∀ q ∈ anc.take A.length, s.basis q = false) →
    let out := run (constGeUncondSkip A anc K target) m s
    out.phase = s.phase ∧
    out.basis target = (s.basis target ^^
      decide (2 ^ A.length ≤ W4_ShadowCodec.regValue A s.basis + K % 2 ^ A.length)) ∧
    (∀ q, q ≠ target → out.basis q = s.basis q)
  | [], _, _, _, s, _, _, _, _ => ⟨rfl, by simp [constGeUncondSkip, run, W4_ShadowCodec.regValue, Nat.mod_one], fun _ _ => rfl⟩
  | a :: as, w :: ws, K, target, s, m, hlen, hn, hclean => by
      have hpow : 2 ^ (a :: as).length = 2 * 2 ^ as.length := by simp [List.length_cons, Nat.pow_succ, Nat.mul_comm]
      have hKsplit : K % (2 * 2 ^ as.length) = K % 2 + 2 * ((K / 2) % 2 ^ as.length) := by
        have hdiv := Nat.mod_mul_right_div_self K 2 (2 ^ as.length)
        have hmod2 : (K % (2 * 2 ^ as.length)) % 2 = K % 2 := Nat.mod_mod_of_dvd K (Nat.dvd_mul_right 2 (2 ^ as.length))
        have hdm := (Nat.div_add_mod (K % (2 * 2 ^ as.length)) 2).symm
        omega
      by_cases hK : K % 2 = 0
      · have hsub_nd : (target :: (as ++ ws)).Nodup := by
          apply nodup_of_subcount (target :: ((a :: as) ++ (w :: ws))) _ hn
          intro q; simp only [List.count_cons, List.count_append]; omega
        have hcl1 : ∀ q ∈ ws.take as.length, s.basis q = false := fun q hq => hclean q (by simp [List.take]; exact Or.inr hq)
        have ih := constGeUncondSkip_run as ws (K / 2) target s m (by simp at hlen ⊢; omega) hsub_nd hcl1
        simp only [constGeUncondSkip, if_pos hK]
        refine ⟨ih.1, ?_, ih.2.2⟩
        rw [ih.2.1, regValue_cons, hpow, hKsplit, hK]
        cases s.basis a <;> simp only [Bool.toNat_false, Bool.toNat_true] <;>
        · congr 1; by_cases h1 : 2 ^ as.length ≤ W4_ShadowCodec.regValue as s.basis + (K / 2) % 2 ^ as.length <;> simp_all <;> omega
      · have hK1 : K % 2 = 1 := by omega
        have hsub_nd : ([target, a] ++ as ++ ws).Nodup := by
          apply nodup_of_subcount (target :: ((a :: as) ++ (w :: ws))) _ hn
          intro q; simp only [List.count_cons, List.count_append, List.count_nil]; omega
        have hcl1 : ∀ q ∈ ws.take as.length, s.basis q = false := fun q hq => hclean q (by simp [List.take]; exact Or.inr hq)
        have hrec := constGeUncondRec_run as ws (K / 2) target a s m (by simp at hlen ⊢; omega) hsub_nd hcl1
        simp only [constGeUncondSkip, if_neg hK]
        refine ⟨hrec.1, ?_, hrec.2.2⟩
        rw [hrec.2.1, regValue_cons, hpow, hKsplit, hK1]
        cases s.basis a <;> simp only [Bool.toNat_false, Bool.toNat_true] <;>
        · congr 1; by_cases h1 : 2 ^ as.length ≤ W4_ShadowCodec.regValue as s.basis + (K / 2) % 2 ^ as.length + 1 <;>
            by_cases h2 : 2 ^ as.length ≤ W4_ShadowCodec.regValue as s.basis + (K / 2) % 2 ^ as.length <;> simp_all <;> omega
  | _ :: _, [], _, _, _, _, hlen, _, _ => by simp at hlen

theorem constGeUncond_run (L : Layout) (B m : Nat) (f4 : Wire) (s : State) (mt : List Bool)
    (hmb : m + 2 ≤ 2 ^ bitWidth B)
    (hn : (f4 :: (reg L.A (bitWidth B) ++ reg L.C (bitWidth B))).Nodup)
    (hclean : ∀ q ∈ reg L.C (bitWidth B), s.basis q = false) :
    let out := run (constGeUncond L B m f4) mt s
    out.phase = s.phase ∧
    out.basis f4 = (s.basis f4 ^^ decide (m + 2 ≤ W4_ShadowCodec.regValue (reg L.A (bitWidth B)) s.basis)) ∧
    (∀ q, q ≠ f4 → out.basis q = s.basis q) := by
  have hskip := constGeUncondSkip_run (reg L.A (bitWidth B)) (reg L.C (bitWidth B))
    (2 ^ bitWidth B - (m + 2)) f4 s mt (by simp) hn (fun q hq => hclean q (List.mem_of_mem_take hq))
  unfold constGeUncond
  refine ⟨hskip.1, ?_, hskip.2.2⟩
  rw [hskip.2.1, reg_length]
  have hlt : W4_ShadowCodec.regValue (reg L.A (bitWidth B)) s.basis < 2 ^ bitWidth B := by
    simpa [reg_length] using regValue_lt (reg L.A (bitWidth B)) s.basis
  have hmod : (2 ^ bitWidth B - (m + 2)) % 2 ^ bitWidth B = 2 ^ bitWidth B - (m + 2) :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod]; congr 1
  by_cases h : m + 2 ≤ W4_ShadowCodec.regValue (reg L.A (bitWidth B)) s.basis <;> simp [h] <;> omega

end ECDSAAdd.Entrant.W4_ShadowCodecBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src e0746758a89042dc) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodecBridge
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

-- `regValue` below is always `W4_ShadowCodec.regValue` (the bare name would resolve to the framework `ECDSAAdd.regValue`).

section ConcreteQ1524
def swB (a b q : Nat) : Nat := cond (Nat.beq q a) b (cond (Nat.beq q b) a q)

end ConcreteQ1524
end ECDSAAdd.Entrant.W4_ShadowCodecBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 595255d1b99adec7) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodecBridge
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

-- `regValue` below is always `W4_ShadowCodec.regValue` (the bare name would resolve to the framework `ECDSAAdd.regValue`).

section ConcreteQ1524
def swapPermB : List (Nat × Nat) → Nat → Nat
  | [], q => q
  | (a, b) :: ps, q => swB a b (swapPermB ps q)

end ConcreteQ1524
end ECDSAAdd.Entrant.W4_ShadowCodecBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 71dd819293d874f9) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_ShadowCodecBridge
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

-- `regValue` below is always `W4_ShadowCodec.regValue` (the bare name would resolve to the framework `ECDSAAdd.regValue`).

section ConcreteQ1524
def nodupMaskB : List Nat → Nat → Bool
  | [], _ => true
  | x :: xs, mask => if mask.testBit x then false else nodupMaskB xs (mask ||| (1 <<< x))

end ConcreteQ1524
end ECDSAAdd.Entrant.W4_ShadowCodecBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 4f30ab1dce897f33) =====
section
-- ===== recut (n1): moved from Q18A (6 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_Roles
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

def baseW (i : Nat) : Wire := i + 16
def swB (a b q : Nat) : Nat := cond (Nat.beq q a) b (cond (Nat.beq q b) a q)

def metaB (j : Nat) : Nat :=
  cond (Nat.beq j 0) 4113 (cond (Nat.beq j 1) 1 (cond (Nat.beq j 2) 0 (cond (Nat.beq j 3) 9816
  (cond (Nat.beq j 4) 9815 (cond (Nat.beq j 5) 9814 (cond (Nat.beq j 6) 4111
  (cond (Nat.beq j 7) 4112 (cond (Nat.beq j 8) 4114 (cond (Nat.beq j 9) 5917
  (cond (Nat.beq j 10) 5918 (cond (Nat.beq j 11) 5919 0)))))))))))

def pwB (i : Nat) : Nat :=
  cond (Nat.blt i 2314)
    (cond (Nat.ble 770 i && Nat.blt i 1026) (i - 768)
      (cond (Nat.ble 2056 i && Nat.blt i 2312) (i - 1798)
        (4115 + (i - cond (Nat.ble 1026 i) 256 0 - cond (Nat.ble 2312 i) 256 0))))
    (metaB (i - 2400))

def kernelPlaceB (q : Nat) : Nat :=
  swB 4799 4832 (swB 9815 0 (swB 9815 5655 (swB 4112 4799 (swB 4113 9814 (swB 4799 4832
    (swB 1 5515 (pwB (swB 785 1813 q - 16))))))))

def fieldPlaceB (q : Nat) : Nat := swB 1813 1559 (swB 2426 1558 (swB 2425 527 (swB 784 16 q)))
end ECDSAAdd.Entrant.W4_Q1518_Roles
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 5853e4e3e4b23d1f) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_Roles
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

def outerPlaceB (q : Nat) : Nat := kernelPlaceB (fieldPlaceB q)
end ECDSAAdd.Entrant.W4_Q1518_Roles
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 7810e1149c7321e3) =====
section
-- ===== recut (n1): moved from Q18A (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_Roles
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

def ob5Sig511 (q : Nat) : Nat :=
  if (1301 ≤ q ∧ q ≤ 1555) ∨ (1558 ≤ q ∧ q ≤ 1812) then 3113 - q else q

def arenaB (v : Nat) : Bool :=
  v == 1 || (decide (2 ≤ v) && decide (v < 514)) || v == 0 || v == 9815 || v == 9814 || v == 4112 ||
    (decide (4115 ≤ v) && decide (v < 4630)) || (decide (4833 ≤ v) && decide (v < 5144)) ||
    (decide (5399 ≤ v) && decide (v < 5656)) || v == 5915

end ECDSAAdd.Entrant.W4_Q1518_Roles
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src f8d6c4b2abf0d9d0) =====
section
-- ===== recut (n1): moved from Q18A (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_Roles
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

def newHolesList : List Wire :=
  List.range' 4835 40 ++ List.range' 4876 4

def oldB (v : Nat) : Bool :=
  v == 5515 || v == 5915 || v == 4881 || v == 4880 || v == 4882 || v == 5655 ||
  v == 4885 || v == 5400 || v == 5401 || v == 4884 || v == 4883 || v == 4833 ||
  v == 4834 || v == 4875 || v == 9815

end ECDSAAdd.Entrant.W4_Q1518_Roles
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src b4784cb3c403b790) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_Roles
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

def Hidx (k : Nat) : Nat := 1030 + 5 * (k / 2) + 2 * (k % 2)
end ECDSAAdd.Entrant.W4_Q1518_Roles
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 1ee997dd59ce4643) =====
section
-- ===== recut (n1): moved from Q18A (12 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_Roles
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

def letterSiteW (t : Nat) : Wire := baseW t
def sLetterW (t : Nat) : Wire := ob5Sig511 (baseW (1028 + t))
def payloadTickW (l i : Nat) : Nat :=
  l + 5 * (i / 3) + (if i % 3 = 0 then 0 else if i % 3 = 1 then 1 else 3)

def bNumW (k : Nat) : Nat :=
  if k < 50 then 1035 + 5 * k else if k < 84 then 2046 - 5 * k
  else if k = 84 then 514 else if k = 85 then 1027 else if k = 86 then 1544 else 1545

def cNumW (k : Nat) : Nat :=
  if k < 50 then 1037 + 5 * k else if k < 84 then 2044 - 5 * k
  else if k = 84 then 1540 else if k = 85 then 1797 else 1546

def bSiteW (k : Nat) : Wire := baseW (bNumW k)
def cSiteW (k : Nat) : Wire := baseW (cNumW k)

/-- The 24 omitted C3 packet hole indices `k = 30..53` (packets `15..26`, ticks `75..134`). -/
def omit24Ks : List Nat := List.range' 30 24
def omit24Base : List Wire := omit24Ks.map (fun k => baseW (Hidx k))

/-- Explicit physical wire numbers of `Omit24` (`4964..5021`, length 24). -/
def omit24Phys : List Wire :=
  [4964, 4966, 4969, 4971, 4974, 4976, 4979, 4981, 4984, 4986, 4989, 4991,
   4994, 4996, 4999, 5001, 5004, 5006, 5009, 5011, 5014, 5016, 5019, 5021]

/-- The 68 new omitted physical wires: `newHolesList (44) ++ omit24Phys (24)`.
    Together with `oldHolesList (15)` this yields `83` omitted wires and **`Q = 1,601 - 83 = 1,518`**! -/
def holes68 : List Wire := newHolesList ++ omit24Phys

/-- Closed-form membership test for `omit24Phys`: `[4964..5021]` with `(v - 4964) % 5 ∈ {0, 2}`. -/
def omit24B (v : Nat) : Bool :=
  decide (4964 ≤ v) && decide (v ≤ 5021) &&
    ((v - 4964) % 5 == 0 || (v - 4964) % 5 == 2)

end ECDSAAdd.Entrant.W4_Q1518_Roles
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 20bf58328e9d341e) =====
section
-- ===== recut (n1): moved from Q18A (5 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_Roles
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

def nodupMaskB : List Nat → Nat → Bool
  | [], _ => true
  | x :: xs, mask => if mask.testBit x then false else nodupMaskB xs (mask ||| (1 <<< x))

theorem nodupMaskB_spec : ∀ (xs : List Nat) (mask : Nat),
    nodupMaskB xs mask = true → xs.Nodup ∧ ∀ x ∈ xs, mask.testBit x = false
  | [], _, _ => ⟨List.nodup_nil, fun _ h => by cases h⟩
  | x :: xs, mask, h => by
    unfold nodupMaskB at h
    cases hbit : mask.testBit x
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at h
      have ih := nodupMaskB_spec xs (mask ||| (1 <<< x)) h
      refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, ih.1⟩, fun y hy => ?_⟩
      · have h1 := ih.2 x hm
        simp [Nat.testBit_or, Nat.testBit_shiftLeft] at h1
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact hbit
        · have h1 := ih.2 y hy'
          rw [Nat.testBit_or] at h1
          exact (Bool.or_eq_false_iff.mp h1).1
    · simp [hbit] at h

theorem nodup_of_maskB (xs : List Nat) (h : nodupMaskB xs 0 = true) : xs.Nodup :=
  (nodupMaskB_spec xs 0 h).1

/-- Exact `HoleList` properties of `holes68`: length 68, `Nodup`, inside arena, IO-free (`≥ 514`),
    disjoint from `oldHolesList`, and exact match to `omit24Phys` (`Q = 1,518`, `D = 68 ≤ 68`)! -/
theorem omit24_and_holes68_verified :
    omit24Base.map (fun q => outerPlaceB (ob5Sig511 q)) = omit24Phys ∧
    omit24Phys.length = 24 ∧
    holes68.length = 68 ∧
    holes68.Nodup ∧
    holes68.all (fun v => arenaB v && decide (514 ≤ v) && !oldB v) = true ∧
    omit24Phys.all omit24B = true ∧
    (List.range' 4964 58).all (fun v => !omit24B v || decide (v ∈ omit24Phys)) = true := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    nodup_of_maskB _ (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem omit24B_iff (v : Nat) : omit24B v = true ↔ v ∈ omit24Phys := by
  constructor
  · intro h
    have hlo : 4964 ≤ v ∧ v ≤ 5021 := by
      simp only [omit24B, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    have hv : v ∈ List.range' 4964 58 := by simp only [List.mem_range'_1]; omega
    have hchk := List.all_eq_true.mp omit24_and_holes68_verified.2.2.2.2.2.2 v hv
    simp only [h, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hchk
    exact hchk
  · intro hm
    exact List.all_eq_true.mp omit24_and_holes68_verified.2.2.2.2.2.1 v hm

end ECDSAAdd.Entrant.W4_Q1518_Roles
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 2ae80c35fee8ab45) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_Roles
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

/-- Verified collision-free 24-wire clean targets for every post-425 row `B ∈ {87, 62, 47, 32, 22, 12}`
    (first 12 replace `bSite[14..25]`, last 12 replace `cSite[14..25]`; 100% `Nodup`, `good1518B`,
    disjoint from `rowSites B`, `hosts1518 B`, `rowOmit24W`, and 100% fixed by `phaseRelabelB`). -/
def rowTargets24 (B : Nat) : List Wire :=
  if B = 87 then
    [1046, 1048, 1617, 1615, 1612, 1610, 1607, 1605, 1602, 1600, 1597, 1595,
     1592, 1590, 1587, 1585, 1582, 1580, 1577, 1575, 1572, 1570, 1567, 1565]
  else if B = 62 then
    [1750, 1747, 1745, 1742, 1740, 1737, 1735, 1732, 1730, 1727, 1725, 1722,
     1720, 1717, 1715, 1712, 1710, 1707, 1705, 1702, 1700, 1697, 1695, 1692]
  else if B = 47 then
    [1046, 1048, 1288, 1293, 1298, 1810, 1805, 1800, 1795, 1790, 1785, 1780,
     1775, 1770, 1765, 1760, 1755, 1750, 1745, 1740, 1735, 1730, 1725, 1720]
  else if B = 32 then
    [1046, 1048, 1213, 1216, 1218, 1221, 1223, 1226, 1228, 1231, 1233, 1236,
     1238, 1241, 1243, 1246, 1248, 1251, 1253, 1256, 1258, 1261, 1263, 1266]
  else if B = 22 then
    [1046, 1048, 1181, 1183, 1186, 1188, 1191, 1193, 1196, 1198, 1201, 1203,
     1206, 1208, 1211, 1213, 1216, 1218, 1221, 1223, 1226, 1228, 1231, 1233]
  else
    [1046, 1048, 1113, 1118, 1181, 1183, 1186, 1188, 1191, 1193, 1196, 1198,
     1201, 1203, 1206, 1208, 1211, 1213, 1216, 1218, 1221, 1223, 1226, 1228]

end ECDSAAdd.Entrant.W4_Q1518_Roles
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 5bf6661e706cf251) =====
section
-- ===== recut (n1): moved from Q18A (4 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_Roles
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

/-- Exact `StairCodec.bitWidth B` (note: `bitWidth 32 = 5`, matching `W3_Walk395`!). -/
def bitWidth1518 (B : Nat) : Nat :=
  if B = 132 then 8 else if B = 102 then 7 else if B = 87 then 7
  else if B = 62 then 6 else if B = 47 then 6 else if B = 32 then 5
  else if B = 22 then 5 else 4

def rowFutHosts1518 (B : Nat) : List Wire :=
  let s := 512 - B
  let bw := bitWidth1518 B
  (List.range (3 * ((510 - s) / 5) - bw)).map (fun i => sLetterW (payloadTickW s (bw + i)))

/-- Exact `Q = 1,518` (`D = 68 ≤ 68`) row host counts & deficits on schedule `[380, 410, 425, 450, 465, 480, 490, 500]`:
    - `B = 132` (`t = 380`, pkts `0..75`):  `70` future hosts → `68` hosts (`d = 0`), PLUS 2 spare hosts
      (`archTag132 = 1563`, `f3Host132 = 1561`)!
    - `B = 102` (`t = 410`, pkts `76..81`): `53 + 1 = 54` hosts (`d = 14`, archived `d = 15`)
    - `B =  87` (`t = 425`, pkts `82..84`): `44 + 1 = 45` hosts (`d = 23`, archived `d = 24`)
    - `B =  62` (`t = 450`, pkts `85..89`): `30 + 1 = 31` hosts (`d = 37`, archived `d = 38`)
    - `B =  47` (`t = 465`, pkts `90..92`): `21 + 1 = 22` hosts (`d = 46`)
    - `B =  32` (`t = 480`, pkts `93..95`): `13 + 1 = 14` hosts (`d = 54`)
    - `B =  22` (`t = 490`, pkts `96..97`): ` 7 + 1 =  8` hosts (`d = 60`)
    - `B =  12` (`t = 500`, pkts `98..99`): ` 2 + 1 =  3` hosts (`d = 65`)
    - Tail (`100..101`):                    `0` hosts (`d = 68 ≤ 68`!) -/
def depth1518 (B : Nat) (archived : Bool) : Nat :=
  if B = 132 then 0
  else if B = 102 then (if archived then 15 else 14)
  else if B = 87 then (if archived then 24 else 23)
  else if B = 62 then (if archived then 38 else 37)
  else if B = 47 then 46
  else if B = 32 then 54
  else if B = 22 then 60
  else if B = 12 then 65
  else 68

def rowSitesW (B : Nat) : List Wire :=
  let s := 512 - B
  let bw := bitWidth1518 B
  [letterSiteW (s - 1), baseW 510] ++
    (List.range B).map (fun i => if s + i = 511 then baseW 2409 else letterSiteW (s + i)) ++
    (List.range bw).map (fun i => sLetterW (payloadTickW s i)) ++
    rowFutHosts1518 B ++
    (List.range (B + 1)).map bSiteW ++
    (List.range B).map cSiteW

end ECDSAAdd.Entrant.W4_Q1518_Roles
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 1aaaddb17ae5ad2d) =====
section
-- ===== recut (n1): moved from Q18A (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_Roles
open ECDSAAdd.Challenge ECDSAAdd.Entrant.W4_ShadowCodec

def archTag132 : Wire := (rowFutHosts1518 132).getD 68 0
def f3Host132 : Wire := (rowFutHosts1518 132).getD 69 0

end ECDSAAdd.Entrant.W4_Q1518_Roles
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 33c388db1a159027) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Walk380
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairLoan StairPhysicalLayout StairSiteAvoidance
-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

theorem omit24B_iff (v : Nat) : omit24B v = true ↔ v ∈ omit24Phys := by
  exact W4_Q1518_Roles.omit24B_iff v

end ECDSAAdd.Entrant.W4_Q1518_Walk380
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src e7de82accbe76847) =====
section
-- ===== recut (n1): moved from Q18A (3 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Walk380
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairLoan StairPhysicalLayout StairSiteAvoidance
-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

theorem good1518B_sound (v : Nat) (h : good1518B v = true) :
    v ∈ StairHoleSupport.recordArena ∧ v ∉ StairHoleSupport.oldHoles ∧ v ∉ holes68 := by
  simp only [good1518B, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨ha, ho⟩, hn⟩, hom⟩
  rw [StairPhysicalLayout.recordArena_eq, StairPhysicalLayout.oldHoles_eq]
  refine ⟨arenaB_sound v ha, ?_, ?_⟩
  · intro hm; exact Bool.false_ne_true (ho.symm.trans ((oldB_iff v).mpr hm))
  · intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact Bool.false_ne_true (hn.symm.trans ((newB_iff v).mpr h1))
    · exact Bool.false_ne_true (hom.symm.trans ((omit24B_iff v).mpr h2))

theorem pieceOK_of_good1518 {f : Wire → Wire} {P : Program}
    (h : ∀ x ∈ wires P, good1518B (f x) = true) :
    StairSiteAvoidance.PieceOK holes68 f P := by
  refine ⟨fun x hx => ?_, fun x hx hh => ?_⟩
  · have hg := good1518B_sound (f x) (h x hx)
    exact ⟨hg.1, hg.2.1⟩
  · exact (good1518B_sound (f x) (h x hx)).2.2 hh

theorem holes68_holeList : StairCertificate.HoleList holes68 where
  nodup := PeakNodup.nodup_of_mask holes68 (by decide +kernel)
  inside := by
    rw [StairPhysicalLayout.recordArena_eq]
    have hchk : holes68.all StairPhysicalLayout.arenaB = true := by decide +kernel
    exact fun q hq => arenaB_sound q (List.all_eq_true.mp hchk q hq)
  ioFree := by
    have hchk : holes68.all (fun q => decide (514 ≤ q)) = true := by decide +kernel
    intro q hq hio
    have hge : 514 ≤ q := of_decide_eq_true (List.all_eq_true.mp hchk q hq)
    have hlt : q < 514 := by
      rw [ioWires, Finset.mem_range] at hio
      exact hio
    exact Nat.not_lt.mpr hge hlt
  disjoint := by
    rw [StairPhysicalLayout.oldHoles_eq]
    have hchk : StairPhysicalLayout.oldHolesNat.all (fun q => !(StairPhysicalLayout.newB q) && !(omit24B q)) = true := by
      decide +kernel
    intro q ho hh
    have h := List.all_eq_true.mp hchk q ho
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases List.mem_append.mp hh with h1 | h2
    · exact Bool.false_ne_true (h.1.symm.trans ((newB_iff q).mpr h1))
    · exact Bool.false_ne_true (h.2.symm.trans ((omit24B_iff q).mpr h2))

end ECDSAAdd.Entrant.W4_Q1518_Walk380
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src e58c620340a3be10) =====
section
-- ===== recut (n1): moved from Q18A (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Walk380
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairLoan StairPhysicalLayout StairSiteAvoidance
-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

def swapPermB : List (Nat × Nat) → Nat → Nat
  | [], q => q
  | (a, b) :: ps, q => StairPlaceFast.swB a b (swapPermB ps q)

theorem swapPerm_eqB (ps : List (Nat × Nat)) (q : Nat) :
    swapPerm ps q = swapPermB ps q := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    simp only [swapPerm, swapPermB, Equiv.trans_apply, ih,
      StairPlaceFast.swap_eq_sw, StairPlaceFast.swB_eq]

end ECDSAAdd.Entrant.W4_Q1518_Walk380
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src a612c917ba4abe99) =====
section
-- ===== recut (n1): moved from Q18A (5 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Walk380
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairLoan StairPhysicalLayout StairSiteAvoidance
-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

def piExt24_0B (q : Nat) : Nat := swapPermB swap24HPairs (StairField2V3Groups.pi0K q)
def piExt24_0InvB (q : Nat) : Nat := StairField2V3Groups.pi0K (swapPermB swap24HPairs.reverse q)

theorem piExt24_0_eqB (q : Nat) : piExt24_0 q = piExt24_0B q := by
  simp only [piExt24_0, piExt24_0B, swap24H, Equiv.trans_apply, swapPerm_eqB,
    StairField2V3Groups.pi0K_eq]

theorem pi0_symm_eq (x : Nat) : Placement5.pi0.symm x = Placement5.pi0 x := rfl

theorem piExt24_0_symm_eqB (q : Nat) : piExt24_0.symm q = piExt24_0InvB q := by
  simp only [piExt24_0, piExt24_0InvB, swap24H, Equiv.symm_trans_apply, pi0_symm_eq,
    swapPerm_symm_eq, swapPerm_eqB, StairField2V3Groups.pi0K_eq]

end ECDSAAdd.Entrant.W4_Q1518_Walk380
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src b63e5ed40f7fc493) =====
section
-- ===== recut (n1): moved from Q18A (4 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Walk380
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairLoan StairPhysicalLayout StairSiteAvoidance
-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

def piExt24AB (j q : Nat) : Nat :=
  let h0 := Placement5.H (2 * j)
  let h1 := Placement5.H (2 * j + 1)
  let w0 := piExt24_0InvB h0
  let w1 := piExt24_0InvB h1
  piExt24_0B (StairPlaceFast.swB h1 (Placement5.H 203)
    (StairPlaceFast.swB h0 (Placement5.H 202)
      (StairPlaceFast.swB w1 h1
        (StairPlaceFast.swB w0 h0 q))))

def piExt24B (j q : Nat) : Nat :=
  if 15 ≤ j ∧ j ≤ 26 then
    piExt24AB 0 (StairPlaceFast.swB (Placement5.H (2 * j + 1)) (Placement5.H 1)
      (StairPlaceFast.swB (Placement5.H (2 * j)) (Placement5.H 0) q))
  else
    piExt24AB j q

theorem piExt24A_eqB (j q : Nat) : piExt24A j q = piExt24AB j q := by
  simp only [piExt24A, piExt24AB, Equiv.trans_apply, piExt24_0_eqB, piExt24_0_symm_eqB,
    StairPlaceFast.swap_eq_sw, StairPlaceFast.swB_eq]

theorem piExt24_eqB (j q : Nat) : piExt24 j q = piExt24B j q := by
  unfold piExt24 piExt24B
  split_ifs
  · simp only [Equiv.trans_apply, piExt24A_eqB, StairPlaceFast.swap_eq_sw, StairPlaceFast.swB_eq]
  · exact piExt24A_eqB j q

end ECDSAAdd.Entrant.W4_Q1518_Walk380
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src cb88cec698cb95ac) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Walk380
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairLoan StairPhysicalLayout StairSiteAvoidance
-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

/-- Bridge from `W4_ShadowCodec.ProgramValid` to `RecordedQuantum.GatePhysical`. -/
theorem gatePhysical_of_programValid {P : Program} (h : W4_ShadowCodec.ProgramValid P) :
    GatePhysical P := by
  intro i hi
  have hv := h i hi
  cases i with
  | X a => simp [RecordedQuantum.PhysicalInstr, ProperGate]
  | CX a b =>
    simp only [Challenge.instructionValid] at hv
    simp [RecordedQuantum.PhysicalInstr, ProperGate, hv]
  | CCX a b c =>
    simp only [Challenge.instructionValid] at hv
    simp [RecordedQuantum.PhysicalInstr, ProperGate, hv]
  | measureX _ _ _ => trivial

end ECDSAAdd.Entrant.W4_Q1518_Walk380
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 53b7af2286c4c71e) =====
section
-- ===== recut (n1): moved from Q18A (4 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Walk380
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairLoan StairPhysicalLayout StairSiteAvoidance
-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

def rowSwapPairs24 (B : Nat) : List (Wire × Wire) :=
  rowOmit24.zip (W4_Q1518_Roles.rowTargets24 B)

def rowSwapPerm24 (B : Nat) : Equiv.Perm Wire :=
  swapPerm (rowSwapPairs24 B)

def rowSwap24B (B : Nat) (q : Wire) : Wire :=
  swapPermB (rowSwapPairs24 B) q

theorem rowSwapPerm24_eqB (B : Nat) (q : Wire) : rowSwapPerm24 B q = rowSwap24B B q :=
  swapPerm_eqB (rowSwapPairs24 B) q

end ECDSAAdd.Entrant.W4_Q1518_Walk380
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 7cc496c84ebc05f7) =====
section
-- ===== recut (n1): moved from Q18A (12 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Walk380
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairLoan StairPhysicalLayout StairSiteAvoidance
-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

/-- Row `B = 87` swap for the STOCK codec and tick programs (`pack 87`, `unpack 87`, ticks `425..450`):
    `rowSwapPerm24 87` after the five `codecSpare87` swaps.  `bSite 16..20` still land on `1617 .. 1607`
    (where the `380 → 410 → 425` walk keeps them), and the stock `lowWork 8..12` scratch moves from those five
    wires to the idle payload letters `1581 .. 1574`.  With the plain `rowSwapPerm24 87` the stock `lowWork 8..12`
    land on five `Omit24` holes (`Q = 1,523`). -/
def rowSwapPairs24C87 : List (Wire × Wire) := rowSwapPairs24 87 ++ codecSpare87

def rowSwapPerm24C87 : Equiv.Perm Wire := swapPerm rowSwapPairs24C87

def rowSwap24C87B (q : Wire) : Wire := swapPermB rowSwapPairs24C87 q

theorem rowSwapPerm24C87_eqB (q : Wire) : rowSwapPerm24C87 q = rowSwap24C87B q :=
  swapPerm_eqB rowSwapPairs24C87 q

/-- Closed-form avoidance helper: if `(ps.map Prod.fst ++ ps.map Prod.snd).Nodup`, `swapPermB ps q`
    lands in `ps.map Prod.snd` when `q ∈ ps.map Prod.fst`, and fixes `q` when `q ∉ ps.map Prod.fst ++ ps.map Prod.snd`. -/
theorem swapPermB_mem_or_fix (ps : List (Nat × Nat))
    (hnd : (ps.map Prod.fst ++ ps.map Prod.snd).Nodup) :
    (∀ q ∈ ps.map Prod.fst, swapPermB ps q ∈ ps.map Prod.snd) ∧
    (∀ q, q ∉ ps.map Prod.fst → q ∉ ps.map Prod.snd → swapPermB ps q = q) := by
  induction ps with
  | nil => exact ⟨fun _ h => (by cases h), fun _ _ _ => rfl⟩
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, not_or] at hnd
    have hnd_tail : (ps.map Prod.fst ++ ps.map Prod.snd).Nodup := by
      rw [List.nodup_append] at hnd ⊢
      have hsub := List.nodup_cons.mp hnd.2.2.1
      refine ⟨hnd.2.1, hsub.2, fun x hx y hy => hnd.2.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩
    have ha_ne_b : a ≠ b := hnd.1.2.1
    have ha_nfst : a ∉ ps.map Prod.fst := hnd.1.1
    have ha_nsnd : a ∉ ps.map Prod.snd := hnd.1.2.2
    have hb_nfst : b ∉ ps.map Prod.fst := by
      rw [List.nodup_append] at hnd
      intro h; exact hnd.2.2.2 b h b List.mem_cons_self rfl
    have hb_nsnd : b ∉ ps.map Prod.snd := (List.nodup_cons.mp ((List.nodup_append.mp hnd.2).2.1)).1
    obtain ⟨ih_in, ih_fix⟩ := ih hnd_tail
    constructor
    · intro q hq
      simp only [swapPermB, List.map_cons, List.mem_cons] at hq ⊢
      rcases hq with rfl | hq'
      · rw [ih_fix q ha_nfst ha_nsnd, StairPlaceFast.swB_eq, ← StairPlaceFast.swap_eq_sw, Equiv.swap_apply_left]
        exact Or.inl rfl
      · have hm := ih_in q hq'
        have hne_a : swapPermB ps q ≠ a := fun e => ha_nsnd (e ▸ hm)
        have hne_b : swapPermB ps q ≠ b := fun e => hb_nsnd (e ▸ hm)
        rw [StairPlaceFast.swB_eq, ← StairPlaceFast.swap_eq_sw, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
        exact Or.inr hm
    · intro q hnf hns
      simp only [List.map_cons, List.mem_cons, not_or] at hnf hns
      simp only [swapPermB]
      rw [ih_fix q hnf.2 hns.2, StairPlaceFast.swB_eq, ← StairPlaceFast.swap_eq_sw,
        Equiv.swap_apply_of_ne_of_ne hnf.1 hns.1]

/-- All 6 post-425 rows (`B ∈ {87, 62, 47, 32, 22, 12}`) map EVERY wire of `StairPhysicalLayout.rowSites B`
    strictly into `good1518B` under `outerPlaceB ∘ rowSwap24B B`, with 24 disjoint `phaseRelabel`-fixed targets! -/
theorem rowSites_swapped_good1518 :
    ∀ B ∈ ([87, 62, 47, 32, 22, 12] : List Nat),
      (W4_Q1518_Roles.rowTargets24 B).length = 24 ∧
      (rowOmit24 ++ W4_Q1518_Roles.rowTargets24 B).Nodup ∧
      ∀ q ∈ W4_Q1518_Roles.rowSitesW B,
        good1518B (StairPlaceFast.outerPlaceB (rowSwap24B B q)) = true := by
  have hfast : ([87, 62, 47, 32, 22, 12] : List Nat).all (fun B =>
      let ts := W4_Q1518_Roles.rowTargets24 B
      (ts.length == 24) &&
      PeakNodup.nodupMask (rowOmit24 ++ ts) 0 &&
      ts.all (fun q => good1518B (StairPlaceFast.outerPlaceB q)) &&
      (W4_Q1518_Roles.rowSitesW B).all (fun q =>
        rowOmit24.contains q || (!(ts.contains q) && good1518B (StairPlaceFast.outerPlaceB q)))) = true := by
    decide +kernel
  have hlen24 : rowOmit24.length = 24 := by decide +kernel
  intro B hB
  have h := List.all_eq_true.mp hfast B hB
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hlen, hndM⟩, htsG⟩, hrow⟩
  have hnd : (rowOmit24 ++ W4_Q1518_Roles.rowTargets24 B).Nodup := PeakNodup.nodup_of_mask _ hndM
  refine ⟨hlen, hnd, fun q hq => ?_⟩
  have hfst : (rowSwapPairs24 B).map Prod.fst = rowOmit24 := List.map_fst_zip (by omega)
  have hsnd : (rowSwapPairs24 B).map Prod.snd = W4_Q1518_Roles.rowTargets24 B := List.map_snd_zip (by omega)
  have hsw := swapPermB_mem_or_fix (rowSwapPairs24 B) (by rw [hfst, hsnd]; exact hnd)
  have hq' := List.all_eq_true.mp hrow q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hq'
  by_cases ho : q ∈ rowOmit24
  · have hm := hsw.1 q (by rw [hfst]; exact ho)
    rw [hsnd] at hm
    exact List.all_eq_true.mp htsG _ hm
  · have hrest : (W4_Q1518_Roles.rowTargets24 B).contains q = false ∧
        good1518B (StairPlaceFast.outerPlaceB q) = true := by
      rcases hq' with h1 | h2
      · exact absurd h1 ho
      · exact h2
    have hnts : q ∉ W4_Q1518_Roles.rowTargets24 B := by
      intro hm; exact Bool.false_ne_true (hrest.1.symm.trans (List.contains_iff_mem.mpr hm))
    have hfix : rowSwap24B B q = q := hsw.2 q (by rw [hfst]; exact ho) (by rw [hsnd]; exact hnts)
    rw [hfix]; exact hrest.2

/-- 12-wire 0-T move transitioning `bSite[14..25]` from `rowSwap24 87` to `rowSwap24 62` (`0 T, 0 M, 24 slots`). -/
def move12Pairs87To62 : List (Wire × Wire) :=
  ((W4_Q1518_Roles.rowTargets24 87).take 12).zip ((W4_Q1518_Roles.rowTargets24 62).take 12)

def move12_87_62 : Program :=
  move12Pairs87To62.flatMap (fun p => StairPhysicalLayout.moveWire p.1 p.2)

def move12_62_87 : Program :=
  move12Pairs87To62.reverse.flatMap (fun p => StairPhysicalLayout.moveWire p.2 p.1)

theorem move12_counts :
    move12Pairs87To62.length = 12 ∧
    toffoliCount move12_87_62 = 0 ∧ measurementCount move12_87_62 = 0 ∧
    Challenge.gateSlots move12_87_62 = 24 ∧
    toffoliCount move12_62_87 = 0 ∧ measurementCount move12_62_87 = 0 ∧
    Challenge.gateSlots move12_62_87 = 24 := by
  decide +kernel

theorem move12_physical : GatePhysical move12_87_62 ∧ GatePhysical move12_62_87 :=
  ⟨gatePhysical_of_physBool (by decide +kernel), gatePhysical_of_physBool (by decide +kernel)⟩

theorem move12_good1518 :
    (move12Pairs87To62.flatMap (fun p => [p.1, p.2])).all
      (fun q => good1518B (StairPlaceFast.outerPlaceB q)) = true ∧
    StairLoan.nodupMask (move12Pairs87To62.flatMap (fun p => [p.1, p.2])) 0 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

end ECDSAAdd.Entrant.W4_Q1518_Walk380
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 89f876efb8faa1b5) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Walk380
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairLoan StairPhysicalLayout StairSiteAvoidance
-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

theorem spare_hosts_exact :
    (rowFutHosts1518 132).length = 70 ∧
    (rowFutHosts1518 102).length = 53 ∧
    (rowFutHosts1518 87).length = 44 ∧
    archTag132 = 1563 ∧ f3Host132 = 1561 ∧
    archTag132 = W4_Q1518_Roles.archTag132 ∧ f3Host132 = W4_Q1518_Roles.f3Host132 ∧
    tagHost102 = 1648 ∧ tagHost87 = 1633 := by
  decide +kernel

end ECDSAAdd.Entrant.W4_Q1518_Walk380
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src b2ce7ebb5383b0a3) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Walk380
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairLoan StairPhysicalLayout StairSiteAvoidance
-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

theorem b87EffList_spec :
    b87EffList = (List.range 88).map (fun i => rowSwap24B 87 (bSite i)) ∧
    c87EffList = (List.range 60).map (fun i => rowSwap24B 87 (cSite i)) := by
  exact ⟨by decide +kernel, by decide +kernel⟩

end ECDSAAdd.Entrant.W4_Q1518_Walk380
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 543b3d2fa07b4907) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Walk380
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairLoan StairPhysicalLayout StairSiteAvoidance
-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

/-- Aligned concrete `W4_ShadowCodec.Layout` at `t = 380 (B = 132, m = 73, bw = 8)` (`ShadowCodec +1b`, FREE `f3Host132 = 1561`). -/
def layout380Aligned : W4_ShadowCodec.Layout where
  S i := if 380 + i = 511 then base 2409 else letterSite (380 + i)
  D i := dSite132 i
  A i := sLetter (payloadTick 380 i)
  C i := cSite132 i

end ECDSAAdd.Entrant.W4_Q1518_Walk380
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 4a91d6243677408c) =====
section
-- ===== recut (n1): moved from Q18A (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Walk380
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairLoan StairPhysicalLayout StairSiteAvoidance
-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

def sites380Aligned : List Wire :=
  [letter380F, f3_380F, f4_380F, sgn_380F] ++
    W4_ShadowCodec.reg layout380Aligned.S 132 ++
    W4_ShadowCodec.reg layout380Aligned.D 132 ++
    W4_ShadowCodec.reg layout380Aligned.C 75 ++
    W4_ShadowCodec.reg layout380Aligned.A 8

/-- Aligned concrete `W4_ShadowCodec.Layout` at `t = 410 (B = 102, m = 58, bw = 7)` (`ShadowCodec +0b`, ZERO rest bits!). -/
def layout410Aligned : W4_ShadowCodec.Layout where
  S i := if 410 + i = 511 then base 2409 else letterSite (410 + i)
  D i := dSite102 i
  A i := sLetter (payloadTick 410 i)
  C i := cSite102 i

end ECDSAAdd.Entrant.W4_Q1518_Walk380
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 62ff422f3275dc21) =====
section
-- ===== recut (n1): moved from Q18A (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Walk380
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairLoan StairPhysicalLayout StairSiteAvoidance
-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

def sites410Aligned : List Wire :=
  [letter410F, f3_410F, f4_410F, sgn_410F] ++
    W4_ShadowCodec.reg layout410Aligned.S 102 ++
    W4_ShadowCodec.reg layout410Aligned.D 102 ++
    W4_ShadowCodec.reg layout410Aligned.C 60 ++
    W4_ShadowCodec.reg layout410Aligned.A 7

/-- Concrete `Q = 1,518` `W4_ShadowCodec.Layout` at `t = 425 (B = 87, m = 51, bw = 7)` under `rowSwap24B 87` (`ShadowCodec +0b`). -/
def layout425Q1518 : W4_ShadowCodec.Layout where
  S i := if 425 + i = 511 then base 2409 else letterSite (425 + i)
  D i := bSite87Eff i
  A i := sLetter (payloadTick 425 i)
  C i := cSite87Eff i

end ECDSAAdd.Entrant.W4_Q1518_Walk380
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 291d4ccafa3db085) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Walk380
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairLoan StairPhysicalLayout StairSiteAvoidance
-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

def sites425Q1518 : List Wire :=
  [letter425F, f3_425F, f4_425F, sgn_425F] ++
    W4_ShadowCodec.reg layout425Q1518.S 87 ++
    W4_ShadowCodec.reg layout425Q1518.D 87 ++
    W4_ShadowCodec.reg layout425Q1518.C 53 ++
    W4_ShadowCodec.reg layout425Q1518.A 7

end ECDSAAdd.Entrant.W4_Q1518_Walk380
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 4e2270dfcc5bcbad) =====
section
-- ===== recut (n1): moved from Q18A (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Walk380
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairLoan StairPhysicalLayout StairSiteAvoidance
-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

theorem sites425Q1518_nodup : sites425Q1518.Nodup :=
  PeakNodup.nodup_of_mask _ (by decide +kernel)

theorem shadowCodec_380_410_425_good1518 :
    sites380Aligned.all (fun q => good1518B (StairPlaceFast.outerPlaceB q)) = true ∧
    !(sites380Aligned.contains f3Host132) = true ∧
    !(sites380Aligned.contains archTag132) = true ∧
    good1518B (StairPlaceFast.outerPlaceB f3Host132) = true ∧
    good1518B (StairPlaceFast.outerPlaceB archTag132) = true ∧
    sites410Aligned.all (fun q => good1518B (StairPlaceFast.outerPlaceB q)) = true ∧
    sites425Q1518.all (fun q => good1518B (StairPlaceFast.outerPlaceB q)) = true := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end ECDSAAdd.Entrant.W4_Q1518_Walk380
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 884504d2856739e1) =====
section
-- ===== recut (n1): moved from Q18A (8 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Walk380
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairLoan StairPhysicalLayout StairSiteAvoidance
-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

theorem railSegment_mem_reg (f : Nat → Wire) (B a b : Nat) (hab : a + b ≤ B) :
    ∀ x ∈ W4_ShadowCodec.railSegment f a b, x ∈ W4_ShadowCodec.reg f B := by
  intro x hx
  simp only [W4_ShadowCodec.railSegment, List.mem_map, List.mem_range'] at hx
  obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := hx
  simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]
  exact ⟨i, by omega, rfl⟩

theorem routeHiLoopPack_wires (S D : Nat → Wire) (f4 : Wire) (B : Nat) :
    ∀ (j n : Nat), j + n ≤ B → ∀ q ∈ wires (W4_ShadowCodec.routeHiLoopPack S D f4 j n),
      q = f4 ∨ q ∈ W4_ShadowCodec.reg S B ∨ q ∈ W4_ShadowCodec.reg D B
  | _, 0, _, _, hq => by simp [W4_ShadowCodec.routeHiLoopPack, wires] at hq
  | j, n + 1, hjn, q, hq => by
    simp only [W4_ShadowCodec.routeHiLoopPack, wires_append, Finset.mem_union] at hq
    rcases hq with h1 | h2
    · simp only [wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, or_false] at h1
      have hSj : S j ∈ W4_ShadowCodec.reg S B := by
        simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨j, by omega, rfl⟩
      have hDj : D j ∈ W4_ShadowCodec.reg D B := by
        simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨j, by omega, rfl⟩
      rcases h1 with (rfl | rfl | rfl) | (rfl | rfl) <;> tauto
    · exact routeHiLoopPack_wires S D f4 B (j + 1) n (by omega) q h2

theorem routeHiLoopUnpack_wires (S D : Nat → Wire) (f4 : Wire) (B : Nat) :
    ∀ (j n : Nat), j + n ≤ B → ∀ q ∈ wires (W4_ShadowCodec.routeHiLoopUnpack S D f4 j n),
      q = f4 ∨ q ∈ W4_ShadowCodec.reg S B ∨ q ∈ W4_ShadowCodec.reg D B
  | _, 0, _, _, hq => by simp [W4_ShadowCodec.routeHiLoopUnpack, wires] at hq
  | j, n + 1, hjn, q, hq => by
    simp only [W4_ShadowCodec.routeHiLoopUnpack, wires_append, Finset.mem_union] at hq
    rcases hq with h1 | h2
    · simp only [wires, Instr.wires, correctionWires, List.foldr,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at h1
      have hSj : S j ∈ W4_ShadowCodec.reg S B := by
        simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨j, by omega, rfl⟩
      have hDj : D j ∈ W4_ShadowCodec.reg D B := by
        simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨j, by omega, rfl⟩
      repeat' cases_type Or
      all_goals (subst_vars; tauto)
    · exact routeHiLoopUnpack_wires S D f4 B (j + 1) n (by omega) q h2

theorem lowUnpackAddInc_wires_bounded (L : W4_ShadowCodec.Layout) (B m : Nat) (sgn : Wire) (hBm : m + 3 ≤ B) :
    ∀ q ∈ wires (W4_ShadowCodec.lowUnpackAddInc L B m sgn),
      q = sgn ∨ q ∈ W4_ShadowCodec.reg L.S B ∨ q ∈ W4_ShadowCodec.reg L.D B ∨ q ∈ W4_ShadowCodec.reg L.C (m + 2) := by
  intro q hq
  simp only [W4_ShadowCodec.lowUnpackAddInc, wires_append, Finset.mem_union] at hq
  rcases hq with (hq | hq) | hq
  · simp only [wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at hq
    subst hq
    exact Or.inr (Or.inl (by simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨0, by omega, rfl⟩))
  · rcases W4_ShadowCodec.addLadderWithPeak_wires L.S L.D L.C 0 (m + 2) sgn _ q hq with rfl | hS | hD | hC | ⟨w, hw, hqw⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (railSegment_mem_reg L.S B 0 (m + 2) (by omega) q hS))
    · exact Or.inr (Or.inr (Or.inl (railSegment_mem_reg L.D B 0 (m + 2) (by omega) q hD)))
    · exact Or.inr (Or.inr (Or.inr (by rwa [W4_ShadowCodec.reg_eq_railSegment])))
    · rcases W4_ShadowCodec.incChain_wires _ _ w q hqw with rfl | hD | hS
      · rcases hw with rfl | hC
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (by rwa [W4_ShadowCodec.reg_eq_railSegment])))
      · exact Or.inr (Or.inr (Or.inl (railSegment_mem_reg L.D B (m + 2) (B - m - 2) (by omega) q hD)))
      · exact Or.inr (Or.inl (railSegment_mem_reg L.S B (m + 2) (B - m - 3) (by omega) q hS))
  · rcases W4_ShadowCodec.cxIntoL_wires sgn (W4_ShadowCodec.reg L.D (m + 2)) q hq with rfl | hD
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl (railSegment_mem_reg L.D B 0 (m + 2) (by omega) q (by rwa [← W4_ShadowCodec.reg_eq_railSegment]))))

theorem andChainWithPeak_wires : ∀ (xs anc : List Wire) (cur : Wire) (peak : Wire → Program) (q : Wire),
    q ∈ wires (W4_ShadowCodecBridge.andChainWithPeak xs anc cur peak) →
      q = cur ∨ q ∈ xs ∨ q ∈ anc ∨ ∃ w, (w = cur ∨ w ∈ anc) ∧ q ∈ wires (peak w)
  | [], _, cur, _, _, hq => Or.inr (Or.inr (Or.inr ⟨cur, Or.inl rfl, hq⟩))
  | _ :: _, [], _, _, _, hq => by simp [W4_ShadowCodecBridge.andChainWithPeak, wires] at hq
  | x :: xs, a :: as, cur, peak, q, hq => by
    simp only [W4_ShadowCodecBridge.andChainWithPeak, wires_append, Finset.mem_union] at hq
    rcases hq with (h1 | hmid) | h2
    · simp only [wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, or_false] at h1
      rcases h1 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl List.mem_cons_self)
      · exact Or.inr (Or.inr (Or.inl List.mem_cons_self))
    · rcases andChainWithPeak_wires xs as a peak q hmid with hqa | hxs | has | ⟨w, hw, hqw⟩
      · exact Or.inr (Or.inr (Or.inl (hqa ▸ List.mem_cons_self)))
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ hxs))
      · exact Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ has)))
      · rcases hw with hwa | hwa
        · exact Or.inr (Or.inr (Or.inr ⟨w, Or.inr (hwa ▸ List.mem_cons_self), hqw⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨w, Or.inr (List.mem_cons_of_mem _ hwa), hqw⟩))
    · simp only [wires, Instr.wires, correctionWires, List.foldr,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at h2
      repeat' cases_type Or
      all_goals (subst_vars; simp only [List.mem_cons]; tauto)

theorem adapt0b_wires_bounded (L : W4_ShadowCodec.Layout) (B m : Nat) (f3 f4 sgn : Wire) (hBm : m + 3 ≤ B) :
    ∀ q ∈ wires (W4_ShadowCodecBridge.adapt0b L B m f3 f4 sgn),
      q = f3 ∨ q = f4 ∨ q = sgn ∨ q ∈ W4_ShadowCodec.reg L.S B ∨ q ∈ W4_ShadowCodec.reg L.D B ∨ q ∈ W4_ShadowCodec.reg L.C (m + 2) := by
  intro q hq
  unfold W4_ShadowCodecBridge.adapt0b W4_ShadowCodecBridge.norWithPeak at hq
  have hS : ∀ x ∈ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3), x ∈ W4_ShadowCodec.reg L.S B :=
    railSegment_mem_reg L.S B (m + 2) (B - m - 3) (by omega)
  have hD : ∀ x ∈ W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 2), x ∈ W4_ShadowCodec.reg L.D B :=
    railSegment_mem_reg L.D B (m + 2) (B - m - 2) (by omega)
  have hDm : L.D m ∈ W4_ShadowCodec.reg L.D B := by
    simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨m, by omega, rfl⟩
  have hDm1 : L.D (m + 1) ∈ W4_ShadowCodec.reg L.D B := by
    simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨m + 1, by omega, rfl⟩
  have hSm1 : L.S (m + 1) ∈ W4_ShadowCodec.reg L.S B := by
    simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨m + 1, by omega, rfl⟩
  have hC0 : L.C 0 ∈ W4_ShadowCodec.reg L.C (m + 2) := by
    simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨0, by omega, rfl⟩
  have hC1 : L.C 1 ∈ W4_ShadowCodec.reg L.C (m + 2) := by
    simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨1, by omega, rfl⟩
  have hpeak : ∀ w, (w ∈ W4_ShadowCodec.reg L.D B ∨ w ∈ W4_ShadowCodec.reg L.S B) →
      q ∈ wires (W4_ShadowCodecBridge.adapt0bPeak L m f3 f4 sgn w) →
      q = f3 ∨ q = f4 ∨ q = sgn ∨ q ∈ W4_ShadowCodec.reg L.S B ∨ q ∈ W4_ShadowCodec.reg L.D B ∨ q ∈ W4_ShadowCodec.reg L.C (m + 2) := by
    intro w hw hp
    simp only [W4_ShadowCodecBridge.adapt0bPeak, wires, Instr.wires, correctionWires,
      List.foldr, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at hp
    repeat' cases_type Or
    all_goals (subst_vars; tauto)
  cases hds : W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 2) with
  | nil => simp [hds, wires] at hq
  | cons d0 ds =>
    rw [hds] at hq
    have hd0 : d0 ∈ W4_ShadowCodec.reg L.D B := hD d0 (by rw [hds]; exact List.mem_cons_self)
    have hds_sub : ∀ x ∈ ds, x ∈ W4_ShadowCodec.reg L.D B := fun x hx => hD x (by rw [hds]; exact List.mem_cons_of_mem _ hx)
    simp only [wires_append, Finset.mem_union] at hq
    rcases hq with (h1 | h2) | h3
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hD q (by rw [hds]; exact W4_ShadowCodec.xOnL_wires _ q h1))))))
    · rcases andChainWithPeak_wires ds _ d0 _ q h2 with rfl | hxd | hxs | ⟨w, hw, hqw⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hd0))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hds_sub q hxd)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hS q hxs))))
      · exact hpeak w (hw.elim (fun e => Or.inl (e ▸ hd0)) (fun hs => Or.inr (hS w hs))) hqw
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hD q (by rw [hds]; exact W4_ShadowCodec.xOnL_wires _ q h3))))))

theorem shadowPack_wires_in_sites (L : W4_ShadowCodec.Layout) (B m : Nat) (lt f3 f4 sgn : Wire) (hBm : m + 3 ≤ B) :
    let S := [lt, f3, f4, sgn] ++ W4_ShadowCodec.reg L.S B ++ W4_ShadowCodec.reg L.D B ++ W4_ShadowCodec.reg L.C (m + 2)
    (∀ q ∈ wires (W4_ShadowCodec.shadowPackPre L B m lt f4 sgn), q ∈ S) ∧
    (∀ q ∈ wires (W4_ShadowCodec.shadowUnpackPost L B m lt f4 sgn), q ∈ S) ∧
    (∀ q ∈ wires (W4_ShadowCodecBridge.shadowPack0bPre L B m lt f3 f4 sgn), q ∈ S) ∧
    (∀ q ∈ wires (W4_ShadowCodecBridge.shadowUnpack0bPost L B m lt f3 f4 sgn), q ∈ S) := by
  intro S
  have hmem : ∀ q, q = lt ∨ q = f3 ∨ q = f4 ∨ q = sgn ∨
      q ∈ W4_ShadowCodec.reg L.S B ∨ q ∈ W4_ShadowCodec.reg L.D B ∨ q ∈ W4_ShadowCodec.reg L.C (m + 2) → q ∈ S := by
    intro q hq
    simp only [S, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  have hDB1 : L.D (B - 1) ∈ W4_ShadowCodec.reg L.D B := by
    simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨B - 1, by omega, rfl⟩
  have hlo : ∀ q ∈ wires (W4_ShadowCodec.lowOrient lt L m), q ∈ S := by
    intro q hq
    rcases W4_ShadowCodec.swapRegs_wires lt _ _ q hq with rfl | hS | hD
    · exact hmem _ (Or.inl rfl)
    · exact hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (railSegment_mem_reg L.S B 0 (m + 2) (by omega) q (by rwa [← W4_ShadowCodec.reg_eq_railSegment])))))))
    · exact hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (railSegment_mem_reg L.D B 0 (m + 2) (by omega) q (by rwa [← W4_ShadowCodec.reg_eq_railSegment]))))))))
  have hsub : ∀ q ∈ wires (W4_ShadowCodec.lowPackSubDec L B m sgn), q ∈ S := fun q hq => by
    rcases W4_ShadowCodec.lowPackSubDec_wires_bounded L B m sgn hBm q hq with rfl | h1 | h2 | h3 <;> exact hmem _ (by tauto)
  have hadd : ∀ q ∈ wires (W4_ShadowCodec.lowUnpackAddInc L B m sgn), q ∈ S := fun q hq => by
    rcases lowUnpackAddInc_wires_bounded L B m sgn hBm q hq with rfl | h1 | h2 | h3 <;> exact hmem _ (by tauto)
  have hrp : ∀ q ∈ wires (W4_ShadowCodec.routeHiPack L B m f4 sgn), q ∈ S := fun q hq => by
    simp only [W4_ShadowCodec.routeHiPack, wires_append, Finset.mem_union] at hq
    rcases hq with (h1 | h2) | h3
    · simp only [wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at h1
      exact hmem _ (by tauto)
    · rcases routeHiLoopPack_wires L.S L.D f4 B (m + 2) (B - m - 3) (by omega) q h2 with rfl | h1 | h2 <;> exact hmem _ (by tauto)
    · simp only [wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at h3
      repeat' cases_type Or
      all_goals (subst_vars; exact hmem _ (by tauto))
  have hru : ∀ q ∈ wires (W4_ShadowCodec.routeHiUnpack L B m f4 sgn), q ∈ S := fun q hq => by
    simp only [W4_ShadowCodec.routeHiUnpack, wires_append, Finset.mem_union] at hq
    rcases hq with (h1 | h2) | h3
    · simp only [wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at h1
      repeat' cases_type Or
      all_goals (subst_vars; exact hmem _ (by tauto))
    · rcases routeHiLoopUnpack_wires L.S L.D f4 B (m + 2) (B - m - 3) (by omega) q h2 with rfl | h1 | h2 <;> exact hmem _ (by tauto)
    · simp only [wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at h3
      exact hmem _ (by tauto)
  have had : ∀ q ∈ wires (W4_ShadowCodecBridge.adapt0b L B m f3 f4 sgn), q ∈ S := fun q hq => by
    rcases adapt0b_wires_bounded L B m f3 f4 sgn hBm q hq with rfl | rfl | rfl | h1 | h2 | h3 <;> exact hmem _ (by tauto)
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · simp only [W4_ShadowCodec.shadowPackPre, wires_append, Finset.mem_union] at hq
    rcases hq with (h | h) | h; exact hlo q h; exact hsub q h; exact hrp q h
  · simp only [W4_ShadowCodec.shadowUnpackPost, wires_append, Finset.mem_union] at hq
    rcases hq with (h | h) | h; exact hru q h; exact hadd q h; exact hlo q h
  · simp only [W4_ShadowCodecBridge.shadowPack0bPre, wires_append, Finset.mem_union] at hq
    rcases hq with ((h | h) | h) | h; exact hlo q h; exact had q h; exact hsub q h; exact hrp q h
  · simp only [W4_ShadowCodecBridge.shadowUnpack0bPost, wires_append, Finset.mem_union] at hq
    rcases hq with ((h | h) | h) | h; exact hru q h; exact hadd q h; exact had q h; exact hlo q h

/-- **DIRECT `PieceOK holes68 outerPlaceB` (`0 Omit24` HITS!) FOR ALL `[380, 410, 425]` `ShadowCodec` PROGRAMS!**
    Proved structurally from `shadowCodec_380_410_425_good1518` + `shadowPack_wires_in_sites` (`< 0.1s`!). -/
theorem shadowCodec_380_410_425_pieceOK :
    PieceOK holes68 StairPlaceFast.outerPlaceB (W4_ShadowCodec.shadowPackPre layout380Aligned 132 73 letter380F f4_380F sgn_380F) ∧
    PieceOK holes68 StairPlaceFast.outerPlaceB (W4_ShadowCodec.shadowUnpackPost layout380Aligned 132 73 letter380F f4_380F sgn_380F) ∧
    PieceOK holes68 StairPlaceFast.outerPlaceB (W4_ShadowCodec.constGeToggle layout380Aligned 132 73 f3_380F f4_380F) ∧
    PieceOK holes68 StairPlaceFast.outerPlaceB (W4_ShadowCodecBridge.shadowPack0bPre layout410Aligned 102 58 letter410F f3_410F f4_410F sgn_410F) ∧
    PieceOK holes68 StairPlaceFast.outerPlaceB (W4_ShadowCodecBridge.shadowUnpack0bPost layout410Aligned 102 58 letter410F f3_410F f4_410F sgn_410F) ∧
    PieceOK holes68 StairPlaceFast.outerPlaceB (W4_ShadowCodecBridge.constGeUncond layout410Aligned 102 58 f4_410F) ∧
    PieceOK holes68 StairPlaceFast.outerPlaceB (W4_ShadowCodecBridge.shadowPack0bPre layout425Q1518 87 51 letter425F f3_425F f4_425F sgn_425F) ∧
    PieceOK holes68 StairPlaceFast.outerPlaceB (W4_ShadowCodecBridge.shadowUnpack0bPost layout425Q1518 87 51 letter425F f3_425F f4_425F sgn_425F) ∧
    PieceOK holes68 StairPlaceFast.outerPlaceB (W4_ShadowCodecBridge.constGeUncond layout425Q1518 87 51 f4_425F) := by
  have hOK_small : ∀ P : Program,
      allSitesQ (fun q => good1518B (StairPlaceFast.outerPlaceB q)) P = true →
      PieceOK holes68 StairPlaceFast.outerPlaceB P := fun P hP => pieceOK_of_good1518 (allSitesQ_sound hP)
  have hg := shadowCodec_380_410_425_good1518
  have hw380 := shadowPack_wires_in_sites layout380Aligned 132 73 letter380F f3_380F f4_380F sgn_380F (by decide)
  have hw410 := shadowPack_wires_in_sites layout410Aligned 102 58 letter410F f3_410F f4_410F sgn_410F (by decide)
  have hw425 := shadowPack_wires_in_sites layout425Q1518 87 51 letter425F f3_425F f4_425F sgn_425F (by decide)
  refine ⟨pieceOK_of_good1518 (fun q hq => List.all_eq_true.mp hg.1 q (List.mem_append_left _ (hw380.1 q hq))),
          pieceOK_of_good1518 (fun q hq => List.all_eq_true.mp hg.1 q (List.mem_append_left _ (hw380.2.1 q hq))),
          hOK_small _ (by decide +kernel),
          pieceOK_of_good1518 (fun q hq => List.all_eq_true.mp hg.2.2.2.2.2.1 q (List.mem_append_left _ (hw410.2.2.1 q hq))),
          pieceOK_of_good1518 (fun q hq => List.all_eq_true.mp hg.2.2.2.2.2.1 q (List.mem_append_left _ (hw410.2.2.2 q hq))),
          hOK_small _ (by decide +kernel),
          pieceOK_of_good1518 (fun q hq => List.all_eq_true.mp hg.2.2.2.2.2.2 q (List.mem_append_left _ (hw425.2.2.1 q hq))),
          pieceOK_of_good1518 (fun q hq => List.all_eq_true.mp hg.2.2.2.2.2.2 q (List.mem_append_left _ (hw425.2.2.2 q hq))),
          hOK_small _ (by decide +kernel)⟩

end ECDSAAdd.Entrant.W4_Q1518_Walk380
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 15740512f8981781) =====
section
-- ===== recut (n1): moved from Q18A (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Walk380
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairLoan StairPhysicalLayout StairSiteAvoidance
-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

/-- Relocation & sign-extension primitives at `B = 132` and `B = 102` (`0 T, 0 M`). -/
def relocate132 : Program :=
  (List.range 130).flatMap (fun i => StairPhysicalLayout.moveWire (dSite132 i) (layout380Aligned.S i)) ++
    StairPhysicalLayout.moveWire (dSite132 131) (layout380Aligned.S 130)

def unrelocate132 : Program :=
  StairPhysicalLayout.moveWire (layout380Aligned.S 130) (dSite132 131) ++
    (List.range 130).flatMap (fun i => StairPhysicalLayout.moveWire (layout380Aligned.S i) (dSite132 i))

end ECDSAAdd.Entrant.W4_Q1518_Walk380
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 6794ebef252c024f) =====
section
-- ===== recut (n1): moved from Q18A (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Walk380
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairLoan StairPhysicalLayout StairSiteAvoidance
-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

def relocate102 : Program :=
  (List.range 100).flatMap (fun i => StairPhysicalLayout.moveWire (dSite102 i) (layout410Aligned.S i)) ++
    StairPhysicalLayout.moveWire (dSite102 101) (layout410Aligned.S 100)

def unrelocate102 : Program :=
  StairPhysicalLayout.moveWire (layout410Aligned.S 100) (dSite102 101) ++
    (List.range 100).flatMap (fun i => StairPhysicalLayout.moveWire (layout410Aligned.S i) (dSite102 i))

end ECDSAAdd.Entrant.W4_Q1518_Walk380
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 724cfda0f92be448) =====
section
-- ===== recut (n1): moved from Q18A (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Walk380
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairLoan StairPhysicalLayout StairSiteAvoidance
-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

theorem relocate_132_102_verified :
    toffoliCount relocate132 = 0 ∧ measurementCount relocate132 = 0 ∧ Challenge.gateSlots relocate132 = 262 ∧
    toffoliCount unrelocate132 = 0 ∧ measurementCount unrelocate132 = 0 ∧ Challenge.gateSlots unrelocate132 = 262 ∧
    toffoliCount signExt132 = 0 ∧ measurementCount signExt132 = 0 ∧ Challenge.gateSlots signExt132 = 1 ∧
    toffoliCount relocate102 = 0 ∧ measurementCount relocate102 = 0 ∧ Challenge.gateSlots relocate102 = 202 ∧
    toffoliCount unrelocate102 = 0 ∧ measurementCount unrelocate102 = 0 ∧ Challenge.gateSlots unrelocate102 = 202 ∧
    toffoliCount signExt102 = 0 ∧ measurementCount signExt102 = 0 ∧ Challenge.gateSlots signExt102 = 1 := by
  decide +kernel

theorem relocate_132_102_physical :
    GatePhysical relocate132 ∧ GatePhysical unrelocate132 ∧ GatePhysical signExt132 ∧
    GatePhysical relocate102 ∧ GatePhysical unrelocate102 ∧ GatePhysical signExt102 :=
  ⟨gatePhysical_of_physBool (by decide +kernel), gatePhysical_of_physBool (by decide +kernel),
   gatePhysical_of_physBool (by decide +kernel), gatePhysical_of_physBool (by decide +kernel),
   gatePhysical_of_physBool (by decide +kernel), gatePhysical_of_physBool (by decide +kernel)⟩

end ECDSAAdd.Entrant.W4_Q1518_Walk380
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src b59f54e7596cf1cd) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Walk380
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairLoan StairPhysicalLayout StairSiteAvoidance
-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

def depth1518 (B : Nat) (archived : Bool) : Nat := W4_Q1518_Roles.depth1518 B archived

end ECDSAAdd.Entrant.W4_Q1518_Walk380
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src cc00313a15d871c6) =====
section
-- ===== recut (n1): moved from Q18A (4 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Walk380
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairLoan StairPhysicalLayout StairSiteAvoidance
-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

/-- Spare-0 and spare-1 preimages under `piExt24 j` (`piExt24_spares` in `W4_Q1518_LoanDefs`). -/
def w0Ext24 (j : Nat) : Nat :=
  if 15 ≤ j ∧ j ≤ 26 then piExt24_0InvB (Placement5.H 0) else piExt24_0InvB (Placement5.H (2 * j))

def w1Ext24 (j : Nat) : Nat :=
  if 15 ≤ j ∧ j ≤ 26 then piExt24_0InvB (Placement5.H 1) else piExt24_0InvB (Placement5.H (2 * j + 1))

/-- Packet-level carry wire: the role that `piExt24 j` sends to `spare1` (wire `734`, old hole `4833`). -/
def packetCarryExt24 (j : Nat) : Wire := base (w1Ext24 j)

/-- Raw-packet permutation (W3's `rawPiExt` at `Q = 1,518`): swaps `W (2*k+1)` with `w1Ext24 k` before `piExt24 k`.
    `RouteA.Rolling1588.rawBasePacket` avoids `packetCarry k = base (W (2*k+1))`, so the renamed packet avoids
    `packetCarryExt24 k`, the one role that `piExt24 k` sends to `spare1`.  The swap is the identity except for
    `15 ≤ k ≤ 26` (`w1Ext24 k = W 1`, which the raw packet uses) and `87 ≤ k ≤ 98`.  Without it the raw packets
    `15..26` of `group75Body24` put `W 1` on `spare1`: old hole `4833`, `Q = 1,519`. -/
def rawPiExt24 (k : Nat) : Equiv.Perm Nat :=
  (Equiv.swap (Placement5.W (2 * k + 1)) (w1Ext24 k)).trans (piExt24 k)

end ECDSAAdd.Entrant.W4_Q1518_Walk380
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 6756e969452b64b8) =====
section
-- ===== recut (n1): moved from Q18A (6 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairPhysicalLayout StairSiteAvoidance StairConcreteAssembly StairPacket
open W4_Q1518_Walk380

open private
  ECDSAAdd.Entrant.StairCodec.xOn
  ECDSAAdd.Entrant.StairCodec.cxTo
  ECDSAAdd.Entrant.StairCodec.eraseEntry
  ECDSAAdd.Entrant.StairCodec.eraseDecoder
  ECDSAAdd.Entrant.StairCodec.packAdder_counts
  ECDSAAdd.Entrant.StairCodec.decoder_pair_cost
  ECDSAAdd.Entrant.StairCodec.eraseDecoder_counts
  ECDSAAdd.Entrant.StairCodec.packFirstStep_counts
  ECDSAAdd.Entrant.StairCodec.packStep_counts_normal
  ECDSAAdd.Entrant.StairCodec.flatMap_uniform_counts
  ECDSAAdd.Entrant.StairCodec.eraseLowHigh_measurements
  from ECDSAAdd.Submission.Entrant.FullLogic

theorem natBitLength_eq_bitLen (n : Nat) :
    StairCodec.natBitLength n = W4_ShadowCodec.bitLen n := by
  unfold StairCodec.natBitLength W4_ShadowCodec.bitLen
  rfl

theorem shadow_reg_eq_codec_reg (f : Nat → Wire) (n : Nat) :
    W4_ShadowCodec.reg f n = StairCodec.reg f n := by
  rfl

theorem shadow_regValue_eq_codec (xs : List Wire) (b : BasisState) :
    W4_ShadowCodec.regValue xs b = regValue xs b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hbx : b x <;> simp [W4_ShadowCodec.regValue, regValue, hbx, ih]

theorem codec_bitWidth_eq_shadow (B : Nat) :
    StairCodec.bitWidth B = W4_ShadowCodec.bitWidth B := by
  unfold StairCodec.bitWidth W4_ShadowCodec.bitWidth
  split_ifs with h
  · have h0 : B - 1 = 0 := by omega
    rw [h0]; rfl
  · rfl

theorem unpackCutEval_eq (kind : Nat) (h l z loNext loLast : Bool) :
    StairCodec.unpackCutEval kind h l z loNext loLast =
      W4_ShadowCodec.unpackCutEval kind h l z loNext loLast := by
  rfl

theorem unpackCutOK_eq (B j kind : Nat) :
    StairCodec.unpackCutOK B j kind = W4_ShadowCodec.unpackCutOK B j kind := by
  unfold StairCodec.unpackCutOK W4_ShadowCodec.unpackCutOK
  simp only [codec_bitWidth_eq_shadow, unpackCutEval_eq]

end ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src c3186766167b97dc) =====
section
-- ===== recut (n1): moved from Q18A (3 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairPhysicalLayout StairSiteAvoidance StairConcreteAssembly StairPacket
open W4_Q1518_Walk380

open private
  ECDSAAdd.Entrant.StairCodec.xOn
  ECDSAAdd.Entrant.StairCodec.cxTo
  ECDSAAdd.Entrant.StairCodec.eraseEntry
  ECDSAAdd.Entrant.StairCodec.eraseDecoder
  ECDSAAdd.Entrant.StairCodec.packAdder_counts
  ECDSAAdd.Entrant.StairCodec.decoder_pair_cost
  ECDSAAdd.Entrant.StairCodec.eraseDecoder_counts
  ECDSAAdd.Entrant.StairCodec.packFirstStep_counts
  ECDSAAdd.Entrant.StairCodec.packStep_counts_normal
  ECDSAAdd.Entrant.StairCodec.flatMap_uniform_counts
  ECDSAAdd.Entrant.StairCodec.eraseLowHigh_measurements
  from ECDSAAdd.Submission.Entrant.FullLogic

/-- Optimal inverse-sweep step using `W4_ShadowCodec.findCutKind B j` (works for `B = 132, 102, 87`!). -/
def unpackStepOpt (L : StairCodec.Layout) (B j : Nat) : Program :=
  StairCodec.unpackCutFront L B j (W4_ShadowCodec.findCutKind B j) ++
    (StairCodec.unpackStep L B j).tail

def unpackSweepOpt (L : StairCodec.Layout) (B : Nat) : Nat → Nat → Program
  | _, 0 => []
  | j, n + 1 => unpackStepOpt L B j ++ unpackSweepOpt L B (j + 1) n

theorem unpackSweepOpt_eq_range (L : StairCodec.Layout) (B : Nat) :
    ∀ j n, unpackSweepOpt L B j n = (List.range' j n).flatMap (unpackStepOpt L B)
  | _, 0 => rfl
  | j, n + 1 => by
    simp only [unpackSweepOpt, List.range'_succ, List.flatMap_cons, unpackSweepOpt_eq_range L B (j + 1) n]

end ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 9a03e67af46c408f) =====
section
-- ===== recut (n1): moved from Q18A (3 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairPhysicalLayout StairSiteAvoidance StairConcreteAssembly StairPacket
open W4_Q1518_Walk380

open private
  ECDSAAdd.Entrant.StairCodec.xOn
  ECDSAAdd.Entrant.StairCodec.cxTo
  ECDSAAdd.Entrant.StairCodec.eraseEntry
  ECDSAAdd.Entrant.StairCodec.eraseDecoder
  ECDSAAdd.Entrant.StairCodec.packAdder_counts
  ECDSAAdd.Entrant.StairCodec.decoder_pair_cost
  ECDSAAdd.Entrant.StairCodec.eraseDecoder_counts
  ECDSAAdd.Entrant.StairCodec.packFirstStep_counts
  ECDSAAdd.Entrant.StairCodec.packStep_counts_normal
  ECDSAAdd.Entrant.StairCodec.flatMap_uniform_counts
  ECDSAAdd.Entrant.StairCodec.eraseLowHigh_measurements
  from ECDSAAdd.Submission.Entrant.FullLogic

def unpackSweepPrefixOptWithHigh (L : StairCodec.Layout) (B : Nat) (high : Program) : Program :=
  let ld := StairCodec.lowDecoder L B
  let hd := StairCodec.highDecoder L B
  ld.program ++ high ++
  [.CCX (StairCodec.outAt hd 0 L.z) (StairCodec.outAt ld 0 L.z) L.z] ++
  (List.range (B - 2)).flatMap (unpackStepOpt L B) ++
  StairCodec.unpackLastStep L B

def unpackDecOptWithHigh (L : StairCodec.Layout) (B : Nat) (high : Program) : Program :=
  unpackSweepPrefixOptWithHigh L B high ++ unpackCleanupNoX L B

def unpackDecOpt (L : StairCodec.Layout) (B : Nat) : Program :=
  unpackDecOptWithHigh L B (StairCodec.highProgram L B)

end ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 0b08a5bc3c7043df) =====
section
-- ===== recut (n1): moved from Q18A (6 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairPhysicalLayout StairSiteAvoidance StairConcreteAssembly StairPacket
open W4_Q1518_Walk380

open private
  ECDSAAdd.Entrant.StairCodec.xOn
  ECDSAAdd.Entrant.StairCodec.cxTo
  ECDSAAdd.Entrant.StairCodec.eraseEntry
  ECDSAAdd.Entrant.StairCodec.eraseDecoder
  ECDSAAdd.Entrant.StairCodec.packAdder_counts
  ECDSAAdd.Entrant.StairCodec.decoder_pair_cost
  ECDSAAdd.Entrant.StairCodec.eraseDecoder_counts
  ECDSAAdd.Entrant.StairCodec.packFirstStep_counts
  ECDSAAdd.Entrant.StairCodec.packStep_counts_normal
  ECDSAAdd.Entrant.StairCodec.flatMap_uniform_counts
  ECDSAAdd.Entrant.StairCodec.eraseLowHigh_measurements
  from ECDSAAdd.Submission.Entrant.FullLogic

theorem unpackStepOpt_run (L : StairCodec.Layout) (B u v j : Nat) (sigma : Bool)
    (hd : StairCodec.CodecDomain B u v sigma) (hn : L.Nodup B) (hj : j < B - 2)
    (st : StairCodec.SweepState) (s : State) (m : List Bool)
    (hinv : StairCodec.UnpackSweepInvariant B u v sigma j st)
    (hr : StairCodec.RealizesUnpackSweep L B st s.basis) :
    run (unpackStepOpt L B j) m s = run (StairCodec.unpackStep L B j) m s := by
  by_cases hk0 : W4_ShadowCodec.findCutKind B j = 0
  · unfold unpackStepOpt
    rw [hk0]
    conv_rhs => rw [StairCodec.unpackStep_cons1]
    simp [StairCodec.unpackCutFront]
  have hB : 3 ≤ B := hd.1
  obtain ⟨haB, hreach, hzst⟩ := StairCodec.unpackCut_reach B u v j sigma hd (by omega) st hinv
  rcases hr with ⟨ha, hz, ht, hdrail, hsrail, hlow, hhigh⟩
  have haBound : st.a < 2 ^ StairCodec.bitWidth B := by
    rw [← ha]
    simpa [StairCodec.reg] using regValue_lt (StairCodec.reg L.A (StairCodec.bitWidth B)) s.basis
  have hk : j + 1 < 2 ^ StairCodec.bitWidth B :=
    lt_of_lt_of_le (by omega : j + 1 < B) (StairCodec.bitWidth_bound B (by omega))
  obtain ⟨hH, hL⟩ := StairCodec.pairDecoder_parts_of_sites L B st.a (j + 1) hn s.basis ha haBound hk hlow hhigh
  have hsel := StairCodec.pairDecoder_selected_of_sites L B st.a (j + 1) hn s.basis ha haBound hk hlow hhigh
  have hopt_ok : StairCodec.unpackCutOK B j (W4_ShadowCodec.findCutKind B j) = true := by
    rw [unpackCutOK_eq]
    have hget : (W4_ShadowCodec.optCutTable B).getD j 0 = W4_ShadowCodec.findCutKind B j := by
      simp [W4_ShadowCodec.optCutTable, List.getD, hj]
    rw [← hget]
    exact W4_ShadowCodec.optCutTable_all_valid B j hj (by rwa [hget])
  have hok := (List.all_eq_true.mp hopt_ok) st.a (List.mem_range.mpr haB)
  try dsimp only at hok
  have hpre : (st.a != 0 && !decide (j + 1 ≤ st.a)) = false := by
    rcases hreach with h0 | h0 <;> simp [h0]
  rw [hpre, Bool.false_or, beq_iff_eq] at hok
  have neighbor (x : Nat) :
      s.basis (StairCodec.outAt (StairCodec.lowDecoder L B) (x % 2 ^ (StairCodec.bitWidth B / 2)) L.z) =
      decide (x % 2 ^ (StairCodec.bitWidth B / 2) = st.a % 2 ^ (StairCodec.bitWidth B / 2)) := by
    let radix := 2 ^ (StairCodec.bitWidth B / 2)
    have small : x % radix < 2 ^ StairCodec.bitWidth B :=
      lt_of_lt_of_le (Nat.mod_lt x (Nat.two_pow_pos _))
        (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _))
    simpa only [radix, Nat.mod_mod] using
      (StairCodec.pairDecoder_parts_of_sites L B st.a (x % radix) hn s.basis ha haBound small hlow hhigh).2
  have hkey : StairCodec.unpackCutEval (W4_ShadowCodec.findCutKind B j)
      (s.basis (StairCodec.outAt (StairCodec.highDecoder L B) ((j + 1) / 2 ^ (StairCodec.bitWidth B / 2)) L.z))
      (s.basis (StairCodec.outAt (StairCodec.lowDecoder L B) ((j + 1) % 2 ^ (StairCodec.bitWidth B / 2)) L.z))
      (s.basis L.z)
      (s.basis (StairCodec.outAt (StairCodec.lowDecoder L B) ((j + 2) % 2 ^ (StairCodec.bitWidth B / 2)) L.z))
      (s.basis (StairCodec.outAt (StairCodec.lowDecoder L B) ((j + 3) % 2 ^ (StairCodec.bitWidth B / 2)) L.z)) =
      (s.basis (StairCodec.outAt (StairCodec.highDecoder L B) ((j + 1) / 2 ^ (StairCodec.bitWidth B / 2)) L.z) &&
        s.basis (StairCodec.outAt (StairCodec.lowDecoder L B) ((j + 1) % 2 ^ (StairCodec.bitWidth B / 2)) L.z)) := by
    rw [hsel, hH, hL, hz, hzst, neighbor (j + 2), neighbor (j + 3)]
    exact hok
  rw [unpackStepOpt, StairCodec.unpackCutFront_run L B j _ _ m s (StairCodec.sep_z_t L B hn)
    (StairCodec.unpack_neighbor_ne L B (j + 2) hn) (StairCodec.unpack_neighbor_ne L B (j + 3) hn), hkey]
  conv_rhs => rw [StairCodec.unpackStep_cons1]
  rfl

theorem unpackSweepOpt_correct (L : StairCodec.Layout) (B u v : Nat) (sigma : Bool)
    (hd : StairCodec.CodecDomain B u v sigma) (hn : L.Nodup B) :
    ∀ n j, j + n ≤ B - 2 →
      ∀ st s m,
        StairCodec.UnpackSweepInvariant B u v sigma j st →
        StairCodec.RealizesUnpackSweep L B st s.basis →
        (run (unpackSweepOpt L B j n) m s).phase = s.phase ∧
        StairCodec.RealizesUnpackSweep L B (StairCodec.unpackSweepRun B j n st)
          (run (unpackSweepOpt L B j n) m s).basis
  | 0, _, _, _, _, _, _, hr => ⟨rfl, hr⟩
  | n + 1, j, hjn, st, s, m, hinv, hr => by
    simp only [unpackSweepOpt, StairCodec.unpackSweepRun, run_append]
    have hstep : (run (unpackStepOpt L B j) (m.take (measurementCount (unpackStepOpt L B j))) s).phase = s.phase ∧
        StairCodec.RealizesUnpackSweep L B (StairCodec.unpackSweepStep B j st)
          (run (unpackStepOpt L B j) (m.take (measurementCount (unpackStepOpt L B j))) s).basis := by
      rw [unpackStepOpt_run L B u v j sigma hd hn (by omega) st s _ hinv hr]
      exact StairCodec.unpackStep_correct L B u v j sigma hd hn (by omega) st s _ hinv hr
    have hnext := StairCodec.unpackSweepStep_invariant B u v sigma j hd (by omega) st hinv
    have hrest := unpackSweepOpt_correct L B u v sigma hd hn n (j + 1) (by omega)
      (StairCodec.unpackSweepStep B j st) _ (m.drop (measurementCount (unpackStepOpt L B j))) hnext hstep.2
    exact ⟨hrest.1.trans hstep.1, hrest.2⟩

theorem unpackDecOpt_wires_sub (L : StairCodec.Layout) (B : Nat) (hB : 3 ≤ B) :
    wires (unpackDecOpt L B) ⊆ (decSites L B).toFinset := by
  have hlowS : ∀ q ∈ (StairCodec.lowDecoder L B).sites, q ∈ decSites L B := fun q hq => by
    simp only [decSites, List.mem_append]; exact Or.inl (Or.inr hq)
  have hhighS : ∀ q ∈ (StairCodec.highDecoder L B).sites, q ∈ decSites L B := fun q hq => by
    simp only [decSites, List.mem_append]; exact Or.inr hq
  have hA : ∀ q ∈ StairCodec.reg L.A (StairCodec.bitWidth B), q ∈ decSites L B := fun q hq => by
    simp only [decSites, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr hq)))
  have hS : ∀ q ∈ StairCodec.reg L.S B, q ∈ decSites L B := fun q hq => by
    simp only [decSites, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hq))))
  have hD : ∀ q ∈ StairCodec.reg L.D B, q ∈ decSites L B := fun q hq => by
    simp only [decSites, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hq))))
  have hzD : L.z ∈ decSites L B :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  have htD : L.t ∈ decSites L B :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hlowB : ∀ q ∈ StairCodec.lowBits L B, q ∈ decSites L B := fun q hq =>
    hA q (by simpa only [StairCodec.lowBits] using List.mem_of_mem_take hq)
  have hhighB : ∀ q ∈ StairCodec.highBits L B, q ∈ decSites L B := fun q hq =>
    hA q (by simpa only [StairCodec.highBits] using List.mem_of_mem_drop hq)
  have houtL : ∀ k, StairCodec.outAt (StairCodec.lowDecoder L B) k L.z ∈ decSites L B := fun k => by
    by_cases hk : k < (StairCodec.lowDecoder L B).outputs.length
    · have hm : StairCodec.outAt (StairCodec.lowDecoder L B) k L.z ∈ (StairCodec.lowDecoder L B).outputs := by
        unfold StairCodec.outAt; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      rcases List.mem_append.mp ((StairCodec.oneHot_structural _ _).2.1 _ hm) with hb | hs
      · exact hlowB _ hb
      · exact hlowS _ hs
    · have : StairCodec.outAt (StairCodec.lowDecoder L B) k L.z = L.z := by
        unfold StairCodec.outAt; exact List.getD_eq_default _ _ (Nat.le_of_not_lt hk)
      rw [this]; exact hzD
  have houtH : ∀ k, StairCodec.outAt (StairCodec.highDecoder L B) k L.z ∈ decSites L B := fun k => by
    by_cases hk : k < (StairCodec.highDecoder L B).outputs.length
    · have hm : StairCodec.outAt (StairCodec.highDecoder L B) k L.z ∈ (StairCodec.highDecoder L B).outputs := by
        unfold StairCodec.outAt; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      rcases List.mem_append.mp ((StairCodec.oneHot_structural _ _).2.1 _ hm) with hb | hs
      · exact hhighB _ hb
      · exact hhighS _ hs
    · have : StairCodec.outAt (StairCodec.highDecoder L B) k L.z = L.z := by
        unfold StairCodec.outAt; exact List.getD_eq_default _ _ (Nat.le_of_not_lt hk)
      rw [this]; exact hzD
  have hld : wires (StairCodec.lowDecoder L B).program ⊆ (decSites L B).toFinset := fun q hq => by
    have hm := StairCodec.oneHot_program_support (StairCodec.lowBits L B) L.lowWork hq
    rcases List.mem_append.mp (List.mem_toFinset.mp hm) with ha | hw
    · exact List.mem_toFinset.mpr (hlowB q ha)
    · exact List.mem_toFinset.mpr (hlowS q hw)
  have hhd : wires (StairCodec.highProgram L B) ⊆ (decSites L B).toFinset := fun q hq => by
    have hm := StairCodec.oneHot_program_support (StairCodec.highBits L B) L.highWork (StairCodec.highProgram_wires L B hq)
    rcases List.mem_append.mp (List.mem_toFinset.mp hm) with ha | hw
    · exact List.mem_toFinset.mpr (hhighB q ha)
    · exact List.mem_toFinset.mpr (hhighS q hw)
  have hus : ∀ q ∈ StairCodec.unpackSweepSites L B, q ∈ decSites L B := by
    intro q hq
    simp only [StairCodec.unpackSweepSites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (((((h | h) | h) | (rfl | rfl)) | h) | h)
    · exact hA q h
    · exact hD q (StairCodec.reg_mem_mono L.D (B - 1) B (by omega) h)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have hi' := List.mem_range.mp hi
      exact hS _ (StairCodec.reg_mem L.S B (i + 1) (by omega))
    · exact hzD
    · exact htD
    · exact hlowS q h
    · exact hhighS q h
  have hstep : ∀ j < B - 2, wires (unpackStepOpt L B j) ⊆ (decSites L B).toFinset := by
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
  have hlast : wires (StairCodec.unpackLastStep L B) ⊆ (decSites L B).toFinset := fun q hq =>
    List.mem_toFinset.mpr (hus q (List.mem_toFinset.mp (StairCodec.unpackStep_support_active L B (B - 2) (by omega)
      (StairCodec.unpackLastStep_wires L B hq))))
  have hcln : wires (unpackCleanupNoX L B) ⊆ (decSites L B).toFinset := by
    intro q hq
    unfold unpackCleanupNoX at hq
    simp only [wires_append, Finset.mem_union] at hq
    rcases hq with (h | h) | h
    · simp only [wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at h
      subst h; exact List.mem_toFinset.mpr hzD
    · exact List.mem_toFinset.mpr (hlowS q (List.mem_toFinset.mp (decoderInit_wires_sub _ _ h)))
    · exact List.mem_toFinset.mpr (hhighS q (List.mem_toFinset.mp (decoderInit_wires_sub _ _ h)))
  intro q hq
  unfold unpackDecOpt unpackDecOptWithHigh unpackSweepPrefixOptWithHigh at hq
  simp only [wires_append, Finset.mem_union] at hq
  rcases hq with (((((h | h) | h) | h) | h) | h)
  · exact hld h
  · exact hhd h
  · simp only [wires, Instr.wires, List.foldr, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact List.mem_toFinset.mpr (houtH 0)
    · exact List.mem_toFinset.mpr (houtL 0)
    · exact List.mem_toFinset.mpr hzD
  · rw [wires_flatMap_local] at h
    obtain ⟨j, hj, hqj⟩ := h
    exact hstep j (List.mem_range.mp hj) hqj
  · exact hlast h
  · exact hcln h

theorem unpackDecOpt_physical (L : StairCodec.Layout) (B : Nat) (hB : 3 ≤ B) (hnd : (decSites L B).Nodup) :
    GatePhysical (unpackDecOpt L B) := by
  let Lv := virtLayout L B
  have hvn : Lv.Nodup B := virtLayout_nodup L B hnd
  have hu := StairCodec.unpack_physical Lv B hB hvn
  rw [StairCodec.unpack, StairCodec.unpackWithHigh_eq] at hu
  simp only [StairCodec.unpackTail, gatePhysical_append] at hu
  have hfront : ∀ j, GatePhysical (StairCodec.unpackCutFront L B j (W4_ShadowCodec.findCutKind B j)) := by
    intro j
    have hzt : L.z ≠ L.t := StairCodec.sep_z_t Lv B hvn
    have hlt : ∀ k, StairCodec.outAt (StairCodec.lowDecoder L B) k L.z ≠ L.t := fun k => by
      by_cases hk : k < (StairCodec.lowDecoder L B).outputs.length
      · have hmem : StairCodec.outAt (StairCodec.lowDecoder L B) k L.z ∈ (StairCodec.lowDecoder L B).outputs := by
          unfold StairCodec.outAt; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
        have hm := (StairCodec.oneHot_structural _ _).2.1 _ hmem
        rcases List.mem_append.mp hm with hb | hs
        · have hA : StairCodec.outAt (StairCodec.lowDecoder L B) k L.z ∈ StairCodec.reg Lv.A (StairCodec.bitWidth B) := by
            simpa only [StairCodec.lowBits] using List.mem_of_mem_take hb
          exact StairCodec.sep_A_rest Lv B hvn hA (by simp [Lv, virtLayout])
        · exact fun e => StairCodec.sep_ZT_decoders Lv B hvn (by simp [Lv, virtLayout]) (List.mem_append_left _ hs) e.symm
      · unfold StairCodec.outAt; rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; exact hzt
    have hht : ∀ k, StairCodec.outAt (StairCodec.highDecoder L B) k L.z ≠ L.t := fun k => by
      by_cases hk : k < (StairCodec.highDecoder L B).outputs.length
      · have hmem : StairCodec.outAt (StairCodec.highDecoder L B) k L.z ∈ (StairCodec.highDecoder L B).outputs := by
          unfold StairCodec.outAt; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
        have hm := (StairCodec.oneHot_structural _ _).2.1 _ hmem
        rcases List.mem_append.mp hm with hb | hs
        · have hA : StairCodec.outAt (StairCodec.highDecoder L B) k L.z ∈ StairCodec.reg Lv.A (StairCodec.bitWidth B) := by
            simpa only [StairCodec.highBits] using List.mem_of_mem_drop hb
          exact StairCodec.sep_A_rest Lv B hvn hA (by simp [Lv, virtLayout])
        · exact fun e => StairCodec.sep_ZT_decoders Lv B hvn (by simp [Lv, virtLayout]) (List.mem_append_right _ hs) e.symm
      · unfold StairCodec.outAt; rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; exact hzt
    have hkind_le : W4_ShadowCodec.findCutKind B j ≤ 6 := by
      unfold W4_ShadowCodec.findCutKind; split_ifs <;> omega
    generalize W4_ShadowCodec.findCutKind B j = kind at hkind_le
    interval_cases kind <;> unfold StairCodec.unpackCutFront <;>
      simp only [Nat.reduceEqDiff, ↓reduceIte] <;> intro i hi <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    · subst hi; simp [PhysicalInstr, ProperGate, hht, hlt]
    · subst hi; simp [PhysicalInstr, ProperGate, hht]
    · rcases hi with rfl | rfl <;> simp [PhysicalInstr, ProperGate, hht, hzt]
    · subst hi; simp [PhysicalInstr, ProperGate, hlt]
    · rcases hi with rfl | rfl <;> simp [PhysicalInstr, ProperGate, hlt, hzt]
    · rcases hi with rfl | rfl <;> simp [PhysicalInstr, ProperGate, hht, hlt]
    · rcases hi with rfl | rfl | rfl <;> simp [PhysicalInstr, ProperGate, hht, hlt]
  have hsteps : GatePhysical ((List.range (B - 2)).flatMap (unpackStepOpt L B)) := by
    intro i hi
    obtain ⟨j, hj, hij⟩ := List.mem_flatMap.mp hi
    unfold unpackStepOpt at hij
    rcases List.mem_append.mp hij with hf | ht
    · exact hfront j i hf
    · have hst := hu.2.2.1.1.1.1.1.1.1.2
      have hmem : i ∈ (List.range (B - 2)).flatMap (StairCodec.unpackStepX Lv B) :=
        List.mem_flatMap.mpr ⟨j, hj, List.mem_append_right _ ht⟩
      exact hst i hmem
  unfold unpackDecOpt unpackDecOptWithHigh unpackSweepPrefixOptWithHigh unpackCleanupNoX
  simp only [gatePhysical_append]
  exact ⟨⟨⟨⟨⟨hu.1, hu.2.1⟩, hu.2.2.1.1.1.1.1.1.1.1⟩, hsteps⟩, hu.2.2.1.1.1.1.1.1.2⟩,
         ⟨⟨hu.2.2.1.1.1.1.1.2, hu.2.2.1.1.1.1.2⟩, hu.2.2.1.1.1.2⟩⟩

theorem unpackDecOpt_counts (L : StairCodec.Layout) (B : Nat) (hB : 3 ≤ B) :
    toffoliCount (unpackDecOpt L B) =
      2 * B - 3 - W4_ShadowCodec.optCutSavings B + StairCodec.decoderCost (StairCodec.bitWidth B) -
        StairCodec.highSaving B ∧
    measurementCount (unpackDecOpt L B) = B - 1 := by
  have hd := ECDSAAdd.Entrant.StairCodec.decoder_pair_cost L B
  have hh := StairCodec.highProgram_counts L B
  have hl := StairCodec.unpackLastStep_counts L B
  have hli := StairCodec.decoderInit_counts (StairCodec.lowDecoder L B) (StairCodec.lowBits L B)
  have hhi := StairCodec.decoderInit_counts (StairCodec.highDecoder L B) (StairCodec.highBits L B)
  have hcx0 : ∀ (c : Wire) (xs : List Wire),
      toffoliCount (StairCodec.cxInto c xs) = 0 ∧ measurementCount (StairCodec.cxInto c xs) = 0 := by
    intro c xs; induction xs with
    | nil => exact ⟨rfl, rfl⟩
    | cons x xs ih =>
      simp only [StairCodec.cxInto, List.map_cons, toffoliCount, measurementCount] at ih ⊢
      exact ⟨ih.1, ih.2⟩
  have hstep : ∀ j ∈ List.range (B - 2),
      toffoliCount (unpackStepOpt L B j) + (if W4_ShadowCodec.findCutKind B j = 0 then 0 else 1) = 2 ∧
      measurementCount (unpackStepOpt L B j) = 1 := by
    intro j hj
    have hj_lt : j < B - 2 := List.mem_range.mp hj
    have hfr := StairCodec.unpackCutFront_counts L B j (W4_ShadowCodec.findCutKind B j)
    have htail : toffoliCount (StairCodec.unpackStep L B j).tail = 1 ∧
        measurementCount (StairCodec.unpackStep L B j).tail = 1 := by
      unfold StairCodec.unpackStep
      simp only [hj_lt, ↓reduceIte, List.cons_append, List.nil_append, List.tail_cons,
        toffoliCount_append, measurementCount_append, (hcx0 _ _).1, (hcx0 _ _).2]
      simp [toffoliCount, measurementCount]
    have htailT : toffoliCount (StairCodec.unpackStep L B j).tail = 1 := htail.1
    have htailM : measurementCount (StairCodec.unpackStep L B j).tail = 1 := htail.2
    have hkind_le : W4_ShadowCodec.findCutKind B j ≤ 6 := by
      unfold W4_ShadowCodec.findCutKind; split_ifs <;> omega
    have hksav : StairCodec.unpackCutSaves (W4_ShadowCodec.findCutKind B j) =
        if W4_ShadowCodec.findCutKind B j = 0 then 0 else 1 := by
      generalize W4_ShadowCodec.findCutKind B j = k at hkind_le ⊢
      interval_cases k <;> rfl
    have hfr1 := hfr.1
    have hfr2 := hfr.2
    rw [hksav] at hfr1
    unfold unpackStepOpt
    rw [toffoliCount_append, measurementCount_append, htailT, htailM, hfr2]
    exact ⟨by omega, by omega⟩
  have hfm := StairCodec.flatMap_saving_counts (List.range (B - 2)) (unpackStepOpt L B)
    (fun j => if W4_ShadowCodec.findCutKind B j = 0 then 0 else 1) hstep
  have hopt_sum : ((List.range (B - 2)).map (fun j => if W4_ShadowCodec.findCutKind B j = 0 then 0 else 1)).sum =
      W4_ShadowCodec.optCutSavings B := by
    simp only [W4_ShadowCodec.optCutSavings, W4_ShadowCodec.optCutTable, List.map_map]; rfl
  rw [hopt_sum, List.length_range] at hfm
  have hfm1 := hfm.1
  have hfm2 := hfm.2
  have hd1 := hd.1
  have hh1 := hh.1
  unfold unpackDecOpt unpackDecOptWithHigh unpackSweepPrefixOptWithHigh unpackCleanupNoX
  simp only [toffoliCount_append, measurementCount_append, hli.1, hli.2, hhi.1, hhi.2,
    hl.1, hl.2, hd.2.1, hd.2.2.1, hh.2, hfm2]
  simp only [toffoliCount, measurementCount]
  exact ⟨by omega, by omega⟩

/-- **MAIN ZERO-`L.C` `unpackDecOpt` CORRECTNESS THEOREM (`B = 132, 102, 87`):**
    From ANY `CompactCodeDec L B u v σ` state, running `unpackDecOpt L B` restores
    `S = v - 1`, `D[0..B-2] = u - σ`, `D[B-1] = σ`, `decWorkSites = 0`, preserves phase,
    and preserves EVERY wire outside `decSites L B`! -/
theorem unpackDecOpt_run (L : StairCodec.Layout) (B u v : Nat) (sigma : Bool)
    (hBcase : B = 132 ∨ B = 102 ∨ B = 87)
    (hd : StairCodec.CodecDomain B u v sigma) (hnd : (decSites L B).Nodup)
    (s : State) (m : List Bool)
    (hc : CompactCodeDec L B u v sigma s.basis) :
    let out := run (unpackDecOpt L B) m s
    out.phase = s.phase ∧
    regValue (StairCodec.reg L.S B) out.basis = v - 1 ∧
    regValue (StairCodec.reg L.D (B - 1)) out.basis = u - sigma.toNat ∧
    out.basis (L.D (B - 1)) = sigma ∧
    StairCodec.cleanOn (decWorkSites L B) out.basis ∧
    (∀ q, q ∉ decSites L B → out.basis q = s.basis q) := by
  have hB : 3 ≤ B := hd.1
  let Lv := virtLayout L B
  have hvn : Lv.Nodup B := virtLayout_nodup L B hnd
  -- Build virtual state `s0` agreeing with `s` on `decSites L B` and `false` on `Lv.C`
  let s0 : State := ⟨s.phase, fun q => if q ∈ StairCodec.reg Lv.C (B - 2) then false else s.basis q⟩
  have hC_out : ∀ q ∈ decSites L B, q ∉ StairCodec.reg Lv.C (B - 2) := by
    intro q hq hm
    have hlt : q < (decSites L B).foldr max 0 + 1 := Nat.lt_succ_of_le (le_foldr_max _ q hq)
    simp only [StairCodec.reg, Lv, virtLayout, List.mem_map, List.mem_range] at hm
    obtain ⟨i, _, rfl⟩ := hm
    exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_right _ _))
  have hag0 : ∀ q ∈ decSites L B, s0.basis q = s.basis q := fun q hq => by simp [s0, hC_out q hq]
  have hdec_in : ∀ (q : Wire), (q ∈ StairCodec.reg L.S B ∨ q ∈ StairCodec.reg L.D B ∨ q ∈ StairCodec.reg L.A (StairCodec.bitWidth B) ∨ q = L.z ∨ q = L.t ∨ q ∈ (StairCodec.lowDecoder L B).sites ∨ q ∈ (StairCodec.highDecoder L B).sites) → q ∈ decSites L B := by
    intro q hq
    simp only [decSites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases hq with h | h | h | h | h | h | h <;> simp only [h, true_or, or_true]
  have hlo_dec_eq : StairCodec.lowDecoder Lv B = StairCodec.lowDecoder L B := rfl
  have hhi_dec_eq : StairCodec.highDecoder Lv B = StairCodec.highDecoder L B := rfl
  have hcc0 : StairCodec.CompactCode Lv B u v sigma s0.basis := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [Lv, virtLayout]; rw [regValue_congr _ _ _ (fun q hq => hag0 q (hdec_in q (Or.inr (Or.inr (Or.inl hq)))))]; exact hc.1
    · dsimp only [Lv, virtLayout]; rw [regValue_congr _ _ _ (fun q hq => hag0 q (hdec_in q (Or.inr (Or.inl (StairCodec.reg_mem_mono L.D (B - 2) B (by omega) hq)))))]; exact hc.2.1
    · dsimp only [Lv, virtLayout]; rw [hag0 _ (hdec_in _ (Or.inr (Or.inl (StairCodec.reg_mem L.D B (B - 2) (by omega)))))]; exact hc.2.2.1
    · dsimp only [Lv, virtLayout]; rw [hag0 _ (hdec_in _ (Or.inr (Or.inl (StairCodec.reg_mem L.D B (B - 1) (by omega)))))]; exact hc.2.2.2.1
    · dsimp only [Lv, virtLayout]; rw [regValue_congr _ _ _ (fun q hq => hag0 q (hdec_in q (Or.inl hq)))]; exact hc.2.2.2.2.1
    · intro q hq
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hlo_dec_eq, hhi_dec_eq] at hq
      rcases hq with (((hC | (rfl | rfl)) | hl) | hh)
      · simp [s0, hC]
      · dsimp only [Lv, virtLayout]; rw [hag0 _ (hdec_in _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; exact hc.2.2.2.2.2 L.z (by simp)
      · dsimp only [Lv, virtLayout]; rw [hag0 _ (hdec_in _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))]; exact hc.2.2.2.2.2 L.t (by simp)
      · rw [hag0 _ (hdec_in _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl)))))))]; exact hc.2.2.2.2.2 q (by simp only [List.mem_append]; left; right; exact hl)
      · rw [hag0 _ (hdec_in _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hh)))))))]; exact hc.2.2.2.2.2 q (by simp only [List.mem_append]; right; exact hh)
  -- Prove `unpackSweepPrefixOptWithHigh Lv B (highProgram Lv B)` matches `unpackSweepPrefix Lv B`!
  let mP := m.take (measurementCount (unpackSweepPrefixOptWithHigh L B (StairCodec.highProgram L B)))
  let mC := m.drop (measurementCount (unpackSweepPrefixOptWithHigh L B (StairCodec.highProgram L B)))
  have hpref : let outP := run (unpackSweepPrefixOptWithHigh Lv B (StairCodec.highProgram Lv B)) mP s0
      outP.phase = s0.phase ∧
      StairCodec.RealizesUnpackSweep Lv B
        (StairCodec.unpackSweepRun B 0 (B - 1) (StairCodec.initialUnpackSweepState B (u - sigma.toNat) v))
        outP.basis := by
    have hhi_eq : run (StairCodec.highProgram Lv B) [] (run (StairCodec.lowDecoder Lv B).program [] s0) =
        run (StairCodec.highDecoder Lv B).program [] (run (StairCodec.lowDecoder Lv B).program [] s0) := by
      rcases hBcase with rfl | rfl | rfl
      · rw [StairCodec.highProgram_other Lv 132 (by decide) (by decide) (by decide) (by decide)]
      · rw [StairCodec.highProgram_other Lv 102 (by decide) (by decide) (by decide) (by decide)]
      · rw [StairCodec.highProgram_87]
        rcases hcc0 with ⟨hvalue, _, _, _, _, hclean⟩
        have hlen := StairCodec.domain_w_bitLength_le 87 u v sigma hd
        change StairCodec.natBitLength (u - sigma.toNat) ≤ 86 at hlen
        have hlo := StairCodec.lowDecoder_output Lv 87 (StairCodec.natBitLength (u - sigma.toNat)) hvn s0 []
          hvalue (by change _ < 128; omega) (fun q hq => hclean q (by simp [hq]))
        exact StairCodec.high87_run Lv hvn (StairCodec.natBitLength (u - sigma.toNat) / 8) (by omega) _ []
          (fun i hi => by
            rw [hlo.2.1 (Lv.A (3 + i)) (fun hq =>
              StairCodec.sep_A_rest Lv 87 hvn (StairCodec.reg_mem Lv.A _ (3 + i) (by change 3 + i < 7; omega))
                (by simp [hq]) rfl)]
            have hh := StairCodec.highBits_read Lv 87 (StairCodec.natBitLength (u - sigma.toNat)) i s0.basis
              hvalue (by change i < 4; exact hi)
            have hw : (StairCodec.highBits Lv 87).getD i 0 = Lv.A (3 + i) := by interval_cases i <;> rfl
            rwa [hw] at hh)
          (fun q hq => by
            rw [hlo.2.1 q (fun hlq => StairCodec.sep_low_high Lv 87 hvn hlq hq rfl)]
            exact hclean q (by simp [hq]))
    have hlm : measurementCount (StairCodec.lowDecoder Lv B).program = 0 := StairCodec.oneHot_program_measurements _ _
    have hhm : measurementCount (StairCodec.highDecoder Lv B).program = 0 := StairCodec.oneHot_program_measurements _ _
    have hpm : measurementCount (StairCodec.highProgram Lv B) = 0 := (StairCodec.highProgram_counts Lv B).2.trans hhm
    have hhead : run (unpackSweepPrefixOptWithHigh Lv B (StairCodec.highProgram Lv B)) mP s0 =
        run (unpackSweepPrefixOptWithHigh Lv B (StairCodec.highDecoder Lv B).program) mP s0 := by
      unfold unpackSweepPrefixOptWithHigh
      simp only [run_append, measurementCount_append, hlm, hhm, hpm, Nat.zero_add, Nat.add_zero,
        List.take_zero, List.drop_zero, hhi_eq]
    dsimp only; rw [hhead]
    -- Now step through `init + unpackSweepOpt + unpackLastStep`!
    let decInit := (StairCodec.lowDecoder Lv B).program ++ (StairCodec.highDecoder Lv B).program ++
      [.CCX (StairCodec.outAt (StairCodec.highDecoder Lv B) 0 Lv.z) (StairCodec.outAt (StairCodec.lowDecoder Lv B) 0 Lv.z) Lv.z]
    have hdec_m0 : measurementCount decInit = 0 := by
      simp only [decInit, measurementCount_append, hlm, hhm]; rfl
    have hinit : (run decInit [] s0).phase = s0.phase ∧
        StairCodec.RealizesUnpackSweep Lv B (StairCodec.initialUnpackSweepState B (u - sigma.toNat) v)
          (run decInit [] s0).basis := by
      have h0 := StairCodec.compact_unpack_sweep_n Lv B u v sigma hd hvn s0 [] hcc0 0 (by omega)
      simpa only [decInit, StairCodec.unpackSweepProgram, StairCodec.unpackSweepRun, List.append_nil] using h0
    have hinv0 := StairCodec.initialUnpackSweepState_invariant B u v sigma hd
    have hsp : unpackSweepPrefixOptWithHigh Lv B (StairCodec.highDecoder Lv B).program =
        decInit ++ (unpackSweepOpt Lv B 0 (B - 2) ++ StairCodec.unpackLastStep Lv B) := by
      unfold unpackSweepPrefixOptWithHigh
      rw [unpackSweepOpt_eq_range, ← List.range_eq_range']
      simp only [decInit, List.append_assoc]
    rw [hsp, run_append, hdec_m0, List.take_zero, List.drop_zero, run_append]
    have hsw := unpackSweepOpt_correct Lv B u v sigma hd hvn (B - 2) 0 (by omega)
      (StairCodec.initialUnpackSweepState B (u - sigma.toNat) v) (run decInit [] s0)
      (mP.take (measurementCount (unpackSweepOpt Lv B 0 (B - 2)))) hinv0 hinit.2
    have hinv_end := StairCodec.unpackSweepRun_invariant B u v sigma 0 (B - 2) hd (by omega)
      (StairCodec.initialUnpackSweepState B (u - sigma.toNat) v) hinv0
    rw [Nat.zero_add] at hinv_end
    have hlast_run := StairCodec.unpackLastStep_run Lv B u v sigma hd hvn _ _
      (mP.drop (measurementCount (unpackSweepOpt Lv B 0 (B - 2)))) hinv_end hsw.2
    have hlast := StairCodec.unpackStep_correct Lv B u v (B - 2) sigma hd hvn (by omega) _ _
      (mP.drop (measurementCount (unpackSweepOpt Lv B 0 (B - 2)))) hinv_end hsw.2
    rw [hlast_run]
    have hrun_eq : StairCodec.unpackSweepRun B 0 (B - 1) (StairCodec.initialUnpackSweepState B (u - sigma.toNat) v) =
        StairCodec.unpackSweepStep B (B - 2) (StairCodec.unpackSweepRun B 0 (B - 2)
          (StairCodec.initialUnpackSweepState B (u - sigma.toNat) v)) := by
      have hstep_end : ∀ n j st, StairCodec.unpackSweepRun B j (n + 1) st =
          StairCodec.unpackSweepStep B (j + n) (StairCodec.unpackSweepRun B j n st) := by
        intro n; induction n with
        | zero => intro j st; rfl
        | succ n ih =>
          intro j st
          change StairCodec.unpackSweepRun B (j + 1) (n + 1) (StairCodec.unpackSweepStep B j st) = _
          rw [ih (j + 1) (StairCodec.unpackSweepStep B j st), show j + 1 + n = j + (n + 1) by omega]; rfl
      rw [show B - 1 = (B - 2) + 1 by omega, hstep_end (B - 2) 0, Nat.zero_add]
    rw [hrun_eq]
    exact ⟨hlast.1.trans (hsw.1.trans hinit.1), hlast.2⟩
  -- Run `unpackCleanupNoX` and relate to `unpackCleanup_adder_input` via trailing `[.X (L.S 0)]`!
  let pref0 := run (unpackSweepPrefixOptWithHigh Lv B (StairCodec.highProgram Lv B)) mP s0
  have hpref_sub : wires (unpackSweepPrefixOptWithHigh Lv B (StairCodec.highProgram Lv B)) ⊆ (decSites L B).toFinset := by
    intro q hq
    exact unpackDecOpt_wires_sub L B hB (by unfold unpackDecOpt unpackDecOptWithHigh; rw [wires_append]; exact Finset.mem_union_left _ hq)
  have hS0_zero : ∀ q ∈ StairCodec.reg Lv.S B, s0.basis q = false :=
    (regValue_zero _ _).mp hcc0.2.2.2.2.1
  have hpref_out : ∀ q, q ∉ decSites L B → pref0.basis q = s0.basis q := fun q hq =>
    run_preserves_outside _ mP s0 q (fun hw => hq (List.mem_toFinset.mp (hpref_sub hw)))
  have hpC : ∀ q ∈ StairCodec.reg Lv.C (B - 2), pref0.basis q = false := fun q hq => by
    rw [hpref_out q (fun hd' => hC_out q hd' hq)]; simp [s0, hq]
  have houtL_work : ∀ k, StairCodec.outAt (StairCodec.lowDecoder Lv B) k Lv.z ∈ StairCodec.workSites Lv B := by
    intro k
    by_cases hk : k < (StairCodec.lowDecoder Lv B).outputs.length
    · have hmem : StairCodec.outAt (StairCodec.lowDecoder Lv B) k Lv.z ∈ (StairCodec.lowDecoder Lv B).outputs := by
        unfold StairCodec.outAt; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      have hm := (StairCodec.oneHot_structural _ _).2.1 _ hmem
      rcases List.mem_append.mp hm with hb | hs
      · have hA : StairCodec.outAt (StairCodec.lowDecoder Lv B) k Lv.z ∈ StairCodec.reg Lv.A (StairCodec.bitWidth B) := by
          simpa only [StairCodec.lowBits] using List.mem_of_mem_take hb
        simp only [StairCodec.workSites, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl hA)))
      · simp only [StairCodec.workSites, List.mem_append]; exact Or.inl (Or.inr hs)
    · unfold StairCodec.outAt; rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
      simp [StairCodec.workSites]
  have hpSig : pref0.basis (Lv.D (B - 1)) = sigma := by
    have hnot : Lv.D (B - 1) ∉ wires (unpackSweepPrefixOptWithHigh Lv B (StairCodec.highProgram Lv B)) := by
      intro hw
      unfold unpackSweepPrefixOptWithHigh at hw
      simp only [wires_append, Finset.mem_union] at hw
      have hne_s := StairCodec.sign_not_unpackSweepSites Lv B hB hvn
      rcases hw with ((((h | h) | h) | h) | h)
      · exact hne_s (by
          have hm := StairCodec.oneHot_program_support (StairCodec.lowBits Lv B) Lv.lowWork h
          rcases List.mem_append.mp (List.mem_toFinset.mp hm) with ha | hl
          · have : Lv.D (B - 1) ∈ StairCodec.reg Lv.A (StairCodec.bitWidth B) := by simpa [StairCodec.lowBits] using List.mem_of_mem_take ha
            simp [StairCodec.unpackSweepSites, this]
          · simp [StairCodec.unpackSweepSites, StairCodec.lowDecoder, hl])
      · exact hne_s (by
          have hm := StairCodec.oneHot_program_support (StairCodec.highBits Lv B) Lv.highWork (StairCodec.highProgram_wires Lv B h)
          rcases List.mem_append.mp (List.mem_toFinset.mp hm) with ha | hh
          · have : Lv.D (B - 1) ∈ StairCodec.reg Lv.A (StairCodec.bitWidth B) := by simpa [StairCodec.highBits] using List.mem_of_mem_drop ha
            simp [StairCodec.unpackSweepSites, this]
          · simp [StairCodec.unpackSweepSites, StairCodec.highDecoder, hh])
      · exact hne_s (by
          have h1 : Lv.D (B - 1) ∈ wires (StairCodec.unpackSweepPrefix Lv B) := by
            unfold StairCodec.unpackSweepPrefix; simp only [wires_append, Finset.mem_union, h, true_or, or_true]
          exact List.mem_toFinset.mp (StairCodec.unpackSweepPrefix_support_active Lv B hB h1))
      · rw [wires_flatMap_local] at h
        obtain ⟨j, hj, hqj⟩ := h
        have hht : (StairCodec.unpackStep Lv B j).tail = .CX Lv.t Lv.z :: (StairCodec.unpackStep Lv B j).tail.tail := rfl
        rw [unpackStepOpt, hht] at hqj
        have hw' := StairCodec.unpackCutFront_wires Lv B j _ _ hqj
        rw [← StairCodec.unpackStep_cons] at hw'
        simp only [Finset.mem_insert] at hw'
        rcases hw' with he | he | hw'
        · exact StairCodec.sep_D_work Lv B hvn (StairCodec.reg_mem Lv.D B (B - 1) (by omega)) (houtL_work _) he
        · exact StairCodec.sep_D_work Lv B hvn (StairCodec.reg_mem Lv.D B (B - 1) (by omega)) (houtL_work _) he
        · exact hne_s (List.mem_toFinset.mp (StairCodec.unpackStep_support_active Lv B j (by have := List.mem_range.mp hj; omega) hw'))
      · exact hne_s (List.mem_toFinset.mp (StairCodec.unpackStep_support_active Lv B (B - 2) (by omega)
          (StairCodec.unpackLastStep_wires Lv B h)))
    rw [run_preserves_outside _ mP s0 _ hnot]; exact hcc0.2.2.2.1
  have hpS0 : pref0.basis (Lv.S 0) = false := by
    have hnot : Lv.S 0 ∉ wires (unpackSweepPrefixOptWithHigh Lv B (StairCodec.highProgram Lv B)) := by
      intro hw
      have hne_s := StairCodec.sZero_not_unpackSweepSites Lv B hB hvn
      unfold unpackSweepPrefixOptWithHigh at hw
      simp only [wires_append, Finset.mem_union] at hw
      rcases hw with ((((h | h) | h) | h) | h)
      · exact hne_s (by
          have hm := StairCodec.oneHot_program_support (StairCodec.lowBits Lv B) Lv.lowWork h
          rcases List.mem_append.mp (List.mem_toFinset.mp hm) with ha | hl
          · have : Lv.S 0 ∈ StairCodec.reg Lv.A (StairCodec.bitWidth B) := by simpa [StairCodec.lowBits] using List.mem_of_mem_take ha
            simp [StairCodec.unpackSweepSites, this]
          · simp [StairCodec.unpackSweepSites, StairCodec.lowDecoder, hl])
      · exact hne_s (by
          have hm := StairCodec.oneHot_program_support (StairCodec.highBits Lv B) Lv.highWork (StairCodec.highProgram_wires Lv B h)
          rcases List.mem_append.mp (List.mem_toFinset.mp hm) with ha | hh
          · have : Lv.S 0 ∈ StairCodec.reg Lv.A (StairCodec.bitWidth B) := by simpa [StairCodec.highBits] using List.mem_of_mem_drop ha
            simp [StairCodec.unpackSweepSites, this]
          · simp [StairCodec.unpackSweepSites, StairCodec.highDecoder, hh])
      · exact hne_s (List.mem_toFinset.mp (StairCodec.unpackSweepPrefix_support_active Lv B hB
          (by unfold StairCodec.unpackSweepPrefix; simp only [wires_append, Finset.mem_union, h, true_or, or_true])))
      · rw [wires_flatMap_local] at h
        obtain ⟨j, hj, hqj⟩ := h
        have hht : (StairCodec.unpackStep Lv B j).tail = .CX Lv.t Lv.z :: (StairCodec.unpackStep Lv B j).tail.tail := rfl
        rw [unpackStepOpt, hht] at hqj
        have hw' := StairCodec.unpackCutFront_wires Lv B j _ _ hqj
        rw [← StairCodec.unpackStep_cons] at hw'
        simp only [Finset.mem_insert] at hw'
        rcases hw' with he | he | hw'
        · exact StairCodec.sep_S_rest Lv B hvn (StairCodec.reg_mem Lv.S B 0 (by omega)) (List.mem_append_right _ (houtL_work _)) he
        · exact StairCodec.sep_S_rest Lv B hvn (StairCodec.reg_mem Lv.S B 0 (by omega)) (List.mem_append_right _ (houtL_work _)) he
        · exact hne_s (List.mem_toFinset.mp (StairCodec.unpackStep_support_active Lv B j (by have := List.mem_range.mp hj; omega) hw'))
      · exact hne_s (List.mem_toFinset.mp (StairCodec.unpackStep_support_active Lv B (B - 2) (by omega)
          (StairCodec.unpackLastStep_wires Lv B h)))
    rw [run_preserves_outside _ mP s0 _ hnot]; exact hS0_zero _ (StairCodec.reg_mem Lv.S B 0 (by omega))
  have hpStop : pref0.basis (Lv.S (B - 1)) = false := by
    have hnot : Lv.S (B - 1) ∉ wires (unpackSweepPrefixOptWithHigh Lv B (StairCodec.highProgram Lv B)) := by
      intro hw
      have hne_s := StairCodec.sTop_not_unpackSweepSites Lv B hB hvn
      unfold unpackSweepPrefixOptWithHigh at hw
      simp only [wires_append, Finset.mem_union] at hw
      rcases hw with ((((h | h) | h) | h) | h)
      · exact hne_s (by
          have hm := StairCodec.oneHot_program_support (StairCodec.lowBits Lv B) Lv.lowWork h
          rcases List.mem_append.mp (List.mem_toFinset.mp hm) with ha | hl
          · have : Lv.S (B - 1) ∈ StairCodec.reg Lv.A (StairCodec.bitWidth B) := by simpa [StairCodec.lowBits] using List.mem_of_mem_take ha
            simp [StairCodec.unpackSweepSites, this]
          · simp [StairCodec.unpackSweepSites, StairCodec.lowDecoder, hl])
      · exact hne_s (by
          have hm := StairCodec.oneHot_program_support (StairCodec.highBits Lv B) Lv.highWork (StairCodec.highProgram_wires Lv B h)
          rcases List.mem_append.mp (List.mem_toFinset.mp hm) with ha | hh
          · have : Lv.S (B - 1) ∈ StairCodec.reg Lv.A (StairCodec.bitWidth B) := by simpa [StairCodec.highBits] using List.mem_of_mem_drop ha
            simp [StairCodec.unpackSweepSites, this]
          · simp [StairCodec.unpackSweepSites, StairCodec.highDecoder, hh])
      · exact hne_s (List.mem_toFinset.mp (StairCodec.unpackSweepPrefix_support_active Lv B hB
          (by unfold StairCodec.unpackSweepPrefix; simp only [wires_append, Finset.mem_union, h, true_or, or_true])))
      · rw [wires_flatMap_local] at h
        obtain ⟨j, hj, hqj⟩ := h
        have hht : (StairCodec.unpackStep Lv B j).tail = .CX Lv.t Lv.z :: (StairCodec.unpackStep Lv B j).tail.tail := rfl
        rw [unpackStepOpt, hht] at hqj
        have hw' := StairCodec.unpackCutFront_wires Lv B j _ _ hqj
        rw [← StairCodec.unpackStep_cons] at hw'
        simp only [Finset.mem_insert] at hw'
        rcases hw' with he | he | hw'
        · exact StairCodec.sep_S_rest Lv B hvn (StairCodec.reg_mem Lv.S B (B - 1) (by omega)) (List.mem_append_right _ (houtL_work _)) he
        · exact StairCodec.sep_S_rest Lv B hvn (StairCodec.reg_mem Lv.S B (B - 1) (by omega)) (List.mem_append_right _ (houtL_work _)) he
        · exact hne_s (List.mem_toFinset.mp (StairCodec.unpackStep_support_active Lv B j (by have := List.mem_range.mp hj; omega) hw'))
      · exact hne_s (List.mem_toFinset.mp (StairCodec.unpackStep_support_active Lv B (B - 2) (by omega)
          (StairCodec.unpackLastStep_wires Lv B h)))
    rw [run_preserves_outside _ mP s0 _ hnot]; exact hS0_zero _ (StairCodec.reg_mem Lv.S B (B - 1) (by omega))
  have hcl := StairCodec.unpackCleanup_adder_input Lv B (u - sigma.toNat) v sigma hB hvn _ pref0 mC
    hpref.2 (StairCodec.unpackSweep_full_values B u v sigma hd)
    (StairCodec.domain_w_lt_top B u v sigma hd) hd.2.2.1 (StairCodec.domain_v_lt_top B u v sigma hd)
    hpC hpSig hpS0 hpStop
  -- Relate `out0 = run (unpackDecOpt L B) m s0` to `run (StairCodec.unpackCleanup Lv B) mC pref0 = run [.X (L.S 0)] [] out0`!
  let out0 := run (unpackDecOpt L B) m s0
  have hcl_m0 : measurementCount (unpackCleanupNoX Lv B) = 0 := by
    have hlo := (StairCodec.decoderInit_counts (StairCodec.lowDecoder Lv B) (StairCodec.lowBits Lv B)).2
    have hhi := (StairCodec.decoderInit_counts (StairCodec.highDecoder Lv B) (StairCodec.highBits Lv B)).2
    unfold unpackCleanupNoX; simp [measurementCount_append, measurementCount, hlo, hhi]
  have hout0_eq : run (StairCodec.unpackCleanup Lv B) mC pref0 = run [.X (L.S 0)] [] out0 := by
    rw [unpackCleanup_eq_noX_append, run_append, hcl_m0, List.take_zero, List.drop_zero]
    have hrun_out0 : out0 = run (unpackCleanupNoX Lv B) mC pref0 := by
      unfold out0 unpackDecOpt unpackDecOptWithHigh; rw [run_append]; rfl
    have hz0 : run (unpackCleanupNoX Lv B) [] pref0 = run (unpackCleanupNoX Lv B) mC pref0 := by
      have : ∀ (P : Program), measurementCount P = 0 → ∀ (st : State) (m1 m2 : List Bool), run P m1 st = run P m2 st := by
        intro P hPm; induction P with
        | nil => intros; rfl
        | cons g gs ih =>
          cases g with
          | X _ => intro st m1 m2; exact ih hPm _ m1 m2
          | CX _ _ => intro st m1 m2; exact ih hPm _ m1 m2
          | CCX _ _ _ => intro st m1 m2; exact ih hPm _ m1 m2
          | measureX _ _ _ => simp [measurementCount] at hPm
      exact this _ hcl_m0 pref0 [] mC
    rw [hz0, ← hrun_out0]; rfl
  have hout0_basis : ∀ q, out0.basis q = (if q = L.S 0 then !(run (StairCodec.unpackCleanup Lv B) mC pref0).basis q else (run (StairCodec.unpackCleanup Lv B) mC pref0).basis q) := by
    intro q
    rw [hout0_eq]
    by_cases hq : q = L.S 0
    · subst hq; simp [run, writeBit, Function.update]
    · simp [run, writeBit, Function.update, hq]
  have hout0_ph : out0.phase = s.phase := by
    have h1 : (run (StairCodec.unpackCleanup Lv B) mC pref0).phase = out0.phase := by rw [hout0_eq]; rfl
    exact h1.symm.trans (hcl.1.trans hpref.1)
  have hout0_S : regValue (StairCodec.reg L.S B) out0.basis = v - 1 := by
    have hS_full : StairCodec.reg L.S B = L.S 0 :: (List.range' 1 (B - 1)).map L.S := by
      unfold StairCodec.reg
      rw [show B = 1 + (B - 1) by omega, List.range_add, List.map_append]
      simp [List.range_one, List.range'_eq_map_range]
    have hS0_ne : ∀ q ∈ (List.range' 1 (B - 1)).map L.S, q ≠ L.S 0 := by
      intro q hq heq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi' := List.mem_range'_1.mp hi
      exact StairCodec.reg_ne Lv.S B i 0 (StairCodec.S_nodup Lv B hvn) (by omega) (by omega) (by omega) heq
    have hSv : regValue (StairCodec.reg L.S B) (run (StairCodec.unpackCleanup Lv B) mC pref0).basis = v := hcl.2.2.1
    have hreg_cons : ∀ w ws bs, regValue (w :: ws) bs = (if bs w = true then 1 else 0) + 2 * regValue ws bs := fun _ _ _ => rfl
    rw [hS_full, hreg_cons] at hSv ⊢
    have htail : regValue ((List.range' 1 (B - 1)).map L.S) out0.basis =
        regValue ((List.range' 1 (B - 1)).map L.S) (run (StairCodec.unpackCleanup Lv B) mC pref0).basis :=
      regValue_congr _ _ _ (fun q hq => by rw [hout0_basis q, if_neg (hS0_ne q hq)])
    rw [htail]
    have hlsb : (run (StairCodec.unpackCleanup Lv B) mC pref0).basis (L.S 0) = true := by
      have hv_odd := hd.2.2.1
      cases hb : (run (StairCodec.unpackCleanup Lv B) mC pref0).basis (L.S 0)
      · rw [hb] at hSv; simp at hSv; omega
      · rfl
    rw [hout0_basis (L.S 0), if_pos rfl, hlsb]
    rw [hlsb] at hSv; simp at hSv ⊢; omega
  have hout0_Dlo : regValue (StairCodec.reg L.D (B - 1)) out0.basis = u - sigma.toNat := by
    rw [regValue_congr _ _ _ (fun q hq => by
      have hne : q ≠ L.S 0 := fun e => StairCodec.sep_S_rest Lv B hvn (StairCodec.reg_mem Lv.S B 0 (by omega))
        (List.mem_append_left _ (StairCodec.reg_mem_mono L.D (B - 1) B (by omega) hq)) e.symm
      rw [hout0_basis q, if_neg hne])]
    exact hcl.2.1
  have hout0_Dsign : out0.basis (L.D (B - 1)) = sigma := by
    have hne : L.D (B - 1) ≠ L.S 0 := fun e => StairCodec.sep_S_rest Lv B hvn (StairCodec.reg_mem Lv.S B 0 (by omega))
      (List.mem_append_left _ (StairCodec.reg_mem Lv.D B (B - 1) (by omega))) e.symm
    rw [hout0_basis _ , if_neg hne]; exact hcl.2.2.2.2.1
  have hout0_W : StairCodec.cleanOn (decWorkSites L B) out0.basis := by
    intro q hq
    have hqw : q ∈ StairCodec.workSites Lv B := by
      simp only [decWorkSites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      simp only [StairCodec.workSites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rw [hlo_dec_eq, hhi_dec_eq]; dsimp only [Lv, virtLayout]
      rcases hq with (((h | (h | h)) | h) | h) <;> simp only [h, true_or, or_true]
    have hne : q ≠ L.S 0 := fun e => StairCodec.sep_S_rest Lv B hvn (StairCodec.reg_mem Lv.S B 0 (by omega))
      (List.mem_append_right _ hqw) e.symm
    rw [hout0_basis q, if_neg hne]; exact hcl.2.2.2.2.2.2 q hqw
  -- Transfer from `s0` to `s` via `run_agree_on_wires`!
  have hsub := unpackDecOpt_wires_sub L B hB
  have hloc := run_agree_on_wires (unpackDecOpt L B) s0 s m rfl (fun q hq => hag0 q (List.mem_toFinset.mp (hsub hq)))
  have hout_eq : ∀ q ∈ decSites L B, (run (unpackDecOpt L B) m s).basis q = out0.basis q := by
    intro q hq
    by_cases hw : q ∈ wires (unpackDecOpt L B)
    · exact (hloc.2 q hw).symm
    · rw [run_preserves_outside _ m s q hw, run_preserves_outside _ m s0 q hw, hag0 q hq]
  refine ⟨hloc.1.symm.trans hout0_ph, ?_, ?_, ?_, ?_, fun q hq =>
      run_preserves_outside _ m s q (fun hw => hq (List.mem_toFinset.mp (hsub hw)))⟩
  · rw [regValue_congr _ _ _ (fun q hq => hout_eq q (hdec_in q (Or.inl hq)))]; exact hout0_S
  · rw [regValue_congr _ _ _ (fun q hq => hout_eq q (hdec_in q (Or.inr (Or.inl (StairCodec.reg_mem_mono L.D (B - 1) B (by omega) hq)))))]; exact hout0_Dlo
  · rw [hout_eq _ (hdec_in _ (Or.inr (Or.inl (StairCodec.reg_mem L.D B (B - 1) (by omega)))))]; exact hout0_Dsign
  · intro q hq
    rw [hout_eq q (by simp only [decWorkSites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
                      simp only [decSites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
                      rcases hq with (((h | (h | h)) | h) | h) <;> simp only [h, true_or, or_true])]
    exact hout0_W q hq

end ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 28c8f60763b8310a) =====
section
-- ===== recut (n1): moved from Q18A (6 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairPhysicalLayout StairSiteAvoidance StairConcreteAssembly StairPacket
open W4_Q1518_Walk380

open private
  ECDSAAdd.Entrant.StairCodec.xOn
  ECDSAAdd.Entrant.StairCodec.cxTo
  ECDSAAdd.Entrant.StairCodec.eraseEntry
  ECDSAAdd.Entrant.StairCodec.eraseDecoder
  ECDSAAdd.Entrant.StairCodec.packAdder_counts
  ECDSAAdd.Entrant.StairCodec.decoder_pair_cost
  ECDSAAdd.Entrant.StairCodec.eraseDecoder_counts
  ECDSAAdd.Entrant.StairCodec.packFirstStep_counts
  ECDSAAdd.Entrant.StairCodec.packStep_counts_normal
  ECDSAAdd.Entrant.StairCodec.flatMap_uniform_counts
  ECDSAAdd.Entrant.StairCodec.eraseLowHigh_measurements
  from ECDSAAdd.Submission.Entrant.FullLogic

/-- Cut low-orient swapping `S[0..m-1] ↔ D[0..m-1]` (drops top 2 Fredkins `(m, m+1)` which cancel `Eblk15E`!). -/
def lowOrientCut (letter : Wire) (L : W4_ShadowCodec.Layout) (m : Nat) : Program :=
  W4_ShadowCodec.swapRegs letter (W4_ShadowCodec.reg L.S m) (W4_ShadowCodec.reg L.D m)

/-- `G = 0` pack prefix (`+1b` mode, drops `lowOrient` completely when `g = false`, saving `m + 2` Toffolis!). -/
def shadowPackPreG0 (L : W4_ShadowCodec.Layout) (B m : Nat) (f4 sgn : Wire) : Program :=
  W4_ShadowCodec.lowPackSubDec L B m sgn ++ W4_ShadowCodec.routeHiPack L B m f4 sgn

/-- `G = 0` pack prefix (`+0b` mode, drops `lowOrient` completely when `g = false`, saving `m + 2` Toffolis!). -/
def shadowPack0bPreG0 (L : W4_ShadowCodec.Layout) (B m : Nat) (f3 f4 sgn : Wire) : Program :=
  W4_ShadowCodecBridge.adapt0b L B m f3 f4 sgn ++
  W4_ShadowCodec.lowPackSubDec L B m sgn ++
  W4_ShadowCodec.routeHiPack L B m f4 sgn

theorem lowOrientCut_counts (letter : Wire) (L : W4_ShadowCodec.Layout) (m : Nat) :
    toffoliCount (lowOrientCut letter L m) = m ∧
    measurementCount (lowOrientCut letter L m) = 0 ∧
    Challenge.gateSlots (lowOrientCut letter L m) = 3 * m := by
  have hc := W4_ShadowCodec.swapRegs_counts letter (W4_ShadowCodec.reg L.S m) (W4_ShadowCodec.reg L.D m) (by simp [W4_ShadowCodec.reg])
  have hs : ∀ (c : Wire) (xs ys : List Wire), xs.length = ys.length →
      Challenge.gateSlots (W4_ShadowCodec.swapRegs c xs ys) = 3 * xs.length := by
    intro c xs; induction xs with
    | nil => intro ys h; cases ys <;> simp [W4_ShadowCodec.swapRegs, Challenge.gateSlots] at h ⊢
    | cons x xs ih =>
      intro ys h; cases ys with
      | nil => cases h
      | cons y ys =>
        simp only [W4_ShadowCodec.swapRegs, Challenge.gateSlots_append, ih ys (by simpa using h)]
        change 3 + 3 * xs.length = 3 * (xs.length + 1); omega
  have hlen := hs letter (W4_ShadowCodec.reg L.S m) (W4_ShadowCodec.reg L.D m) (by simp [W4_ShadowCodec.reg])
  simp only [W4_ShadowCodec.reg, List.length_map, List.length_range] at hc hlen
  exact ⟨hc.1, hc.2, hlen⟩

theorem shadowPackPreG0_counts (L : W4_ShadowCodec.Layout) (B m : Nat) (f4 sgn : Wire) (hBm : m + 3 ≤ B) :
    toffoliCount (shadowPackPreG0 L B m f4 sgn) = 2 * B - m - 4 ∧
    measurementCount (shadowPackPreG0 L B m f4 sgn) = B - 1 := by
  have hl := W4_ShadowCodec.lowPackSubDec_counts L B m sgn hBm
  have hr := W4_ShadowCodec.routeHiPack_counts L B m f4 sgn
  unfold shadowPackPreG0
  simp only [toffoliCount_append, measurementCount_append, hl.1, hl.2, hr.1, hr.2]
  omega

theorem shadowPack0bPreG0_counts (L : W4_ShadowCodec.Layout) (B m : Nat) (f3 f4 sgn : Wire) (hBm : m + 3 ≤ B) :
    toffoliCount (shadowPack0bPreG0 L B m f3 f4 sgn) = 3 * B - 2 * m - 4 ∧
    measurementCount (shadowPack0bPreG0 L B m f3 f4 sgn) = 2 * B - m - 2 := by
  have ha := W4_ShadowCodecBridge.adapt0b_counts L B m f3 f4 sgn hBm
  have hl := W4_ShadowCodec.lowPackSubDec_counts L B m sgn hBm
  have hr := W4_ShadowCodec.routeHiPack_counts L B m f4 sgn
  unfold shadowPack0bPreG0
  simp only [toffoliCount_append, measurementCount_append, ha.1, ha.2, hl.1, hl.2, hr.1, hr.2]
  omega

end ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src e8d630e523d4c459) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairPhysicalLayout StairSiteAvoidance StairConcreteAssembly StairPacket
open W4_Q1518_Walk380

open private
  ECDSAAdd.Entrant.StairCodec.xOn
  ECDSAAdd.Entrant.StairCodec.cxTo
  ECDSAAdd.Entrant.StairCodec.eraseEntry
  ECDSAAdd.Entrant.StairCodec.eraseDecoder
  ECDSAAdd.Entrant.StairCodec.packAdder_counts
  ECDSAAdd.Entrant.StairCodec.decoder_pair_cost
  ECDSAAdd.Entrant.StairCodec.eraseDecoder_counts
  ECDSAAdd.Entrant.StairCodec.packFirstStep_counts
  ECDSAAdd.Entrant.StairCodec.packStep_counts_normal
  ECDSAAdd.Entrant.StairCodec.flatMap_uniform_counts
  ECDSAAdd.Entrant.StairCodec.eraseLowHigh_measurements
  from ECDSAAdd.Submission.Entrant.FullLogic

/-- Exact `Eblk15E` cancellation: running `Eblk15E_at c (D m) (S m) (D (m+1)) (S (m+1))` followed by
    `lowOrientCut c L m` has the EXACT SAME `run` as `W4_ShadowCodec.lowOrient c L m`! -/
theorem eblk_append_lowOrientCut_run (c : Wire) (L : W4_ShadowCodec.Layout) (m : Nat) (s : State) (ml : List Bool)
    (hnd : (c :: (W4_ShadowCodec.reg L.S (m + 2) ++ W4_ShadowCodec.reg L.D (m + 2))).Nodup) :
    let eblk : Program :=
      [.CX (L.S m) (L.D m), .CCX c (L.D m) (L.S m), .CX (L.S m) (L.D m),
       .CX (L.S (m + 1)) (L.D (m + 1)), .CCX c (L.D (m + 1)) (L.S (m + 1)), .CX (L.S (m + 1)) (L.D (m + 1))]
    run (eblk ++ lowOrientCut c L m) ml s = run (W4_ShadowCodec.lowOrient c L m) ml s := by
  have hS_sp : W4_ShadowCodec.reg L.S (m + 2) = W4_ShadowCodec.reg L.S m ++ [L.S m, L.S (m + 1)] := by
    simp only [W4_ShadowCodec.reg, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.append_assoc]; rfl
  have hD_sp : W4_ShadowCodec.reg L.D (m + 2) = W4_ShadowCodec.reg L.D m ++ [L.D m, L.D (m + 1)] := by
    simp only [W4_ShadowCodec.reg, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.append_assoc]; rfl
  have hswap_app : ∀ (xs1 xs2 ys1 ys2 : List Wire), xs1.length = ys1.length →
      W4_ShadowCodec.swapRegs c (xs1 ++ xs2) (ys1 ++ ys2) =
        W4_ShadowCodec.swapRegs c xs1 ys1 ++ W4_ShadowCodec.swapRegs c xs2 ys2 := by
    intro xs1 xs2; induction xs1 with
    | nil => intro ys1 ys2 h; cases ys1 <;> simp [W4_ShadowCodec.swapRegs] at h ⊢
    | cons x xs1 ih =>
      intro ys1 ys2 h; cases ys1 with
      | nil => cases h
      | cons y ys1 => simp only [List.cons_append, W4_ShadowCodec.swapRegs, ih ys1 ys2 (by simpa using h), List.append_assoc]
  have hlo_eq : W4_ShadowCodec.lowOrient c L m = lowOrientCut c L m ++
      W4_ShadowCodec.swapRegs c [L.S m, L.S (m + 1)] [L.D m, L.D (m + 1)] := by
    unfold W4_ShadowCodec.lowOrient lowOrientCut
    rw [hS_sp, hD_sp, hswap_app _ _ _ _ (by simp [W4_ShadowCodec.reg])]
  have hm0_cut : measurementCount (lowOrientCut c L m) = 0 := (lowOrientCut_counts c L m).2.1
  have hnd_cut : (c :: (W4_ShadowCodec.reg L.S m ++ W4_ShadowCodec.reg L.D m)).Nodup := by
    rw [hS_sp, hD_sp] at hnd
    refine List.nodup_iff_count_le_one.mpr fun q => ?_
    have hq := List.nodup_iff_count_le_one.mp hnd q
    simp only [List.count_cons, List.count_append, List.count_nil] at hq ⊢; omega
  have htop_nd : (c :: ([L.S m, L.S (m + 1)] ++ [L.D m, L.D (m + 1)])).Nodup := by
    rw [hS_sp, hD_sp] at hnd
    refine List.nodup_iff_count_le_one.mpr fun q => ?_
    have hq := List.nodup_iff_count_le_one.mp hnd q
    simp only [List.count_cons, List.count_append, List.count_nil] at hq ⊢; omega
  dsimp only
  have htop_eq : ([.CX (L.S m) (L.D m), .CCX c (L.D m) (L.S m), .CX (L.S m) (L.D m),
       .CX (L.S (m + 1)) (L.D (m + 1)), .CCX c (L.D (m + 1)) (L.S (m + 1)), .CX (L.S (m + 1)) (L.D (m + 1))] : Program) =
      W4_ShadowCodec.swapRegs c [L.S m, L.S (m + 1)] [L.D m, L.D (m + 1)] := rfl
  rw [htop_eq, hlo_eq, run_append, run_append]
  have hm0_top : measurementCount (W4_ShadowCodec.swapRegs c [L.S m, L.S (m + 1)] [L.D m, L.D (m + 1)]) = 0 := rfl
  rw [hm0_top, hm0_cut, List.take_zero, List.drop_zero]
  have hdisj : ∀ q, q ∈ W4_ShadowCodec.reg L.S m ++ W4_ShadowCodec.reg L.D m →
      q ∉ [L.S m, L.S (m + 1)] ++ [L.D m, L.D (m + 1)] := by
    intro q h1' h2'
    rw [hS_sp, hD_sp] at hnd
    have hq := List.nodup_iff_count_le_one.mp hnd q
    have hc1 := List.count_pos_iff.mpr h1'
    have hc2 := List.count_pos_iff.mpr h2'
    simp only [List.count_cons, List.count_append, List.count_nil] at hq hc1 hc2; omega
  have hnotc_lo : c ∉ W4_ShadowCodec.reg L.S m ∧ c ∉ W4_ShadowCodec.reg L.D m := by
    have hq := (List.nodup_cons.mp hnd_cut).1
    exact ⟨fun h => hq (List.mem_append_left _ h), fun h => hq (List.mem_append_right _ h)⟩
  have hnotc_top : c ∉ [L.S m, L.S (m + 1)] ∧ c ∉ [L.D m, L.D (m + 1)] := by
    have hq := (List.nodup_cons.mp htop_nd).1
    exact ⟨fun h => hq (List.mem_append_left _ h), fun h => hq (List.mem_append_right _ h)⟩
  have hlo_run := W4_ShadowCodec.swapRegs_run c (W4_ShadowCodec.reg L.S m) (W4_ShadowCodec.reg L.D m)
  have hA1 := W4_ShadowCodec.swapRegs_run c [L.S m, L.S (m + 1)] [L.D m, L.D (m + 1)] s [] rfl htop_nd
  have hA2 := hlo_run (run (W4_ShadowCodec.swapRegs c [L.S m, L.S (m + 1)] [L.D m, L.D (m + 1)]) [] s) ml (by simp [W4_ShadowCodec.reg]) hnd_cut
  have hB1 := hlo_run s [] (by simp [W4_ShadowCodec.reg]) hnd_cut
  have hB2 := W4_ShadowCodec.swapRegs_run c [L.S m, L.S (m + 1)] [L.D m, L.D (m + 1)] (run (lowOrientCut c L m) [] s) ml rfl htop_nd
  have hc_A : (run (W4_ShadowCodec.swapRegs c [L.S m, L.S (m + 1)] [L.D m, L.D (m + 1)]) [] s).basis c = s.basis c :=
    hA1.2.2.2 c hnotc_top.1 hnotc_top.2
  have hc_B : (run (lowOrientCut c L m) [] s).basis c = s.basis c :=
    hB1.2.2.2 c hnotc_lo.1 hnotc_lo.2
  unfold lowOrientCut at hB2 hc_B ⊢
  apply state_ext' (hA2.1.trans (hA1.1.trans (hB1.1.symm.trans hB2.1.symm)))
  intro q
  by_cases hSlo : q ∈ W4_ShadowCodec.reg L.S m
  · have hndS : (W4_ShadowCodec.reg L.S m).Nodup := (List.nodup_append.mp (List.nodup_cons.mp hnd_cut).2).1
    apply regValue_inj_local _ hndS _ _ _ q hSlo
    have hL : W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.S m)
        (run (W4_ShadowCodec.swapRegs c (W4_ShadowCodec.reg L.S m) (W4_ShadowCodec.reg L.D m)) ml
          (run (W4_ShadowCodec.swapRegs c [L.S m, L.S (m + 1)] [L.D m, L.D (m + 1)]) [] s)).basis =
        if s.basis c then W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.D m) s.basis
        else W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.S m) s.basis := by
      rw [hA2.2.1, hc_A,
        W4_ShadowCodec.regValue_congr (W4_ShadowCodec.reg L.D m) (fun x hx => by
          have hd' := hdisj x (List.mem_append_right _ hx); simp only [List.mem_append, not_or] at hd'
          exact hA1.2.2.2 x hd'.1 hd'.2),
        W4_ShadowCodec.regValue_congr (W4_ShadowCodec.reg L.S m) (fun x hx => by
          have hd' := hdisj x (List.mem_append_left _ hx); simp only [List.mem_append, not_or] at hd'
          exact hA1.2.2.2 x hd'.1 hd'.2)]
    have hR : W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.S m)
        (run (W4_ShadowCodec.swapRegs c [L.S m, L.S (m + 1)] [L.D m, L.D (m + 1)]) ml
          (run (W4_ShadowCodec.swapRegs c (W4_ShadowCodec.reg L.S m) (W4_ShadowCodec.reg L.D m)) [] s)).basis =
        if s.basis c then W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.D m) s.basis
        else W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.S m) s.basis := by
      rw [W4_ShadowCodec.regValue_congr (W4_ShadowCodec.reg L.S m) (fun x hx => by
        have hd' := hdisj x (List.mem_append_left _ hx); simp only [List.mem_append, not_or] at hd'
        exact hB2.2.2.2 x hd'.1 hd'.2), hB1.2.1]
    rw [← shadow_regValue_eq_codec, ← shadow_regValue_eq_codec, hL, hR]
  · by_cases hDlo : q ∈ W4_ShadowCodec.reg L.D m
    · have hndD : (W4_ShadowCodec.reg L.D m).Nodup := (List.nodup_append.mp (List.nodup_cons.mp hnd_cut).2).2.1
      apply regValue_inj_local _ hndD _ _ _ q hDlo
      have hL : W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.D m)
          (run (W4_ShadowCodec.swapRegs c (W4_ShadowCodec.reg L.S m) (W4_ShadowCodec.reg L.D m)) ml
            (run (W4_ShadowCodec.swapRegs c [L.S m, L.S (m + 1)] [L.D m, L.D (m + 1)]) [] s)).basis =
          if s.basis c then W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.S m) s.basis
          else W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.D m) s.basis := by
        rw [hA2.2.2.1, hc_A,
          W4_ShadowCodec.regValue_congr (W4_ShadowCodec.reg L.S m) (fun x hx => by
            have hd' := hdisj x (List.mem_append_left _ hx); simp only [List.mem_append, not_or] at hd'
            exact hA1.2.2.2 x hd'.1 hd'.2),
          W4_ShadowCodec.regValue_congr (W4_ShadowCodec.reg L.D m) (fun x hx => by
            have hd' := hdisj x (List.mem_append_right _ hx); simp only [List.mem_append, not_or] at hd'
            exact hA1.2.2.2 x hd'.1 hd'.2)]
      have hR : W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.D m)
          (run (W4_ShadowCodec.swapRegs c [L.S m, L.S (m + 1)] [L.D m, L.D (m + 1)]) ml
            (run (W4_ShadowCodec.swapRegs c (W4_ShadowCodec.reg L.S m) (W4_ShadowCodec.reg L.D m)) [] s)).basis =
          if s.basis c then W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.S m) s.basis
          else W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.D m) s.basis := by
        rw [W4_ShadowCodec.regValue_congr (W4_ShadowCodec.reg L.D m) (fun x hx => by
          have hd' := hdisj x (List.mem_append_right _ hx); simp only [List.mem_append, not_or] at hd'
          exact hB2.2.2.2 x hd'.1 hd'.2), hB1.2.2.1]
      rw [← shadow_regValue_eq_codec, ← shadow_regValue_eq_codec, hL, hR]
    · rw [hA2.2.2.2 q hSlo hDlo]
      by_cases hStop : q ∈ [L.S m, L.S (m + 1)]
      · have hndSt : ([L.S m, L.S (m + 1)] : List Wire).Nodup := (List.nodup_append.mp (List.nodup_cons.mp htop_nd).2).1
        apply regValue_inj_local _ hndSt _ _ _ q hStop
        have hR : W4_ShadowCodec.regValue [L.S m, L.S (m + 1)]
            (run (W4_ShadowCodec.swapRegs c [L.S m, L.S (m + 1)] [L.D m, L.D (m + 1)]) ml
              (run (W4_ShadowCodec.swapRegs c (W4_ShadowCodec.reg L.S m) (W4_ShadowCodec.reg L.D m)) [] s)).basis =
            if s.basis c then W4_ShadowCodec.regValue [L.D m, L.D (m + 1)] s.basis
            else W4_ShadowCodec.regValue [L.S m, L.S (m + 1)] s.basis := by
          rw [hB2.2.1, hc_B,
            W4_ShadowCodec.regValue_congr [L.D m, L.D (m + 1)] (fun x hx => by
              have hd' : x ∉ W4_ShadowCodec.reg L.S m ∧ x ∉ W4_ShadowCodec.reg L.D m :=
                ⟨fun h => hdisj x (List.mem_append_left _ h) (List.mem_append_right _ hx),
                 fun h => hdisj x (List.mem_append_right _ h) (List.mem_append_right _ hx)⟩
              exact hB1.2.2.2 x hd'.1 hd'.2),
            W4_ShadowCodec.regValue_congr [L.S m, L.S (m + 1)] (fun x hx => by
              have hd' : x ∉ W4_ShadowCodec.reg L.S m ∧ x ∉ W4_ShadowCodec.reg L.D m :=
                ⟨fun h => hdisj x (List.mem_append_left _ h) (List.mem_append_left _ hx),
                 fun h => hdisj x (List.mem_append_right _ h) (List.mem_append_left _ hx)⟩
              exact hB1.2.2.2 x hd'.1 hd'.2)]
        rw [← shadow_regValue_eq_codec, ← shadow_regValue_eq_codec, hA1.2.1, hR]
      · by_cases hDtop : q ∈ [L.D m, L.D (m + 1)]
        · have hndDt : ([L.D m, L.D (m + 1)] : List Wire).Nodup := (List.nodup_append.mp (List.nodup_cons.mp htop_nd).2).2.1
          apply regValue_inj_local _ hndDt _ _ _ q hDtop
          have hR : W4_ShadowCodec.regValue [L.D m, L.D (m + 1)]
              (run (W4_ShadowCodec.swapRegs c [L.S m, L.S (m + 1)] [L.D m, L.D (m + 1)]) ml
                (run (W4_ShadowCodec.swapRegs c (W4_ShadowCodec.reg L.S m) (W4_ShadowCodec.reg L.D m)) [] s)).basis =
              if s.basis c then W4_ShadowCodec.regValue [L.S m, L.S (m + 1)] s.basis
              else W4_ShadowCodec.regValue [L.D m, L.D (m + 1)] s.basis := by
            rw [hB2.2.2.1, hc_B,
              W4_ShadowCodec.regValue_congr [L.S m, L.S (m + 1)] (fun x hx => by
                have hd' : x ∉ W4_ShadowCodec.reg L.S m ∧ x ∉ W4_ShadowCodec.reg L.D m :=
                  ⟨fun h => hdisj x (List.mem_append_left _ h) (List.mem_append_left _ hx),
                   fun h => hdisj x (List.mem_append_right _ h) (List.mem_append_left _ hx)⟩
                exact hB1.2.2.2 x hd'.1 hd'.2),
              W4_ShadowCodec.regValue_congr [L.D m, L.D (m + 1)] (fun x hx => by
                have hd' : x ∉ W4_ShadowCodec.reg L.S m ∧ x ∉ W4_ShadowCodec.reg L.D m :=
                  ⟨fun h => hdisj x (List.mem_append_left _ h) (List.mem_append_right _ hx),
                   fun h => hdisj x (List.mem_append_right _ h) (List.mem_append_right _ hx)⟩
                exact hB1.2.2.2 x hd'.1 hd'.2)]
          rw [← shadow_regValue_eq_codec, ← shadow_regValue_eq_codec, hA1.2.2.1, hR]
        · rw [hB2.2.2.2 q hStop hDtop, hA1.2.2.2 q hStop hDtop, hB1.2.2.2 q hSlo hDlo]

end ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 0b40faf464bd27a9) =====
section
-- ===== recut (n1): moved from Q18A (3 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairPhysicalLayout StairSiteAvoidance StairConcreteAssembly StairPacket
open W4_Q1518_Walk380

open private
  ECDSAAdd.Entrant.StairCodec.xOn
  ECDSAAdd.Entrant.StairCodec.cxTo
  ECDSAAdd.Entrant.StairCodec.eraseEntry
  ECDSAAdd.Entrant.StairCodec.eraseDecoder
  ECDSAAdd.Entrant.StairCodec.packAdder_counts
  ECDSAAdd.Entrant.StairCodec.decoder_pair_cost
  ECDSAAdd.Entrant.StairCodec.eraseDecoder_counts
  ECDSAAdd.Entrant.StairCodec.packFirstStep_counts
  ECDSAAdd.Entrant.StairCodec.packStep_counts_normal
  ECDSAAdd.Entrant.StairCodec.flatMap_uniform_counts
  ECDSAAdd.Entrant.StairCodec.eraseLowHigh_measurements
  from ECDSAAdd.Submission.Entrant.FullLogic

/-- Concrete aligned `StairCodec.Layout` at `t = 380` (`B = 132`, `decSites` fits strictly in `c132List[0..59]`!). -/
def codecLayout380 : StairCodec.Layout where
  S := layout380Aligned.S
  D := layout380Aligned.D
  A := layout380Aligned.A
  C := layout380Aligned.C
  z := cSite132 0
  t := cSite132 1
  lowWork i := cSite132 (2 + i)
  highWork i := cSite132 (31 + i)

/-- Concrete aligned `StairCodec.Layout` at `t = 410` (`B = 102`, `decSites` fits strictly in `c102List[0..43]`!). -/
def codecLayout410 : StairCodec.Layout where
  S := layout410Aligned.S
  D := layout410Aligned.D
  A := layout410Aligned.A
  C := layout410Aligned.C
  z := cSite102 0
  t := cSite102 1
  lowWork i := cSite102 (2 + i)
  highWork i := cSite102 (15 + i)

/-- Concrete aligned `StairCodec.Layout` at `t = 425` (`B = 87`, `decSites` fits strictly in `c87EffList[0..43]`!). -/
def codecLayout425 : StairCodec.Layout where
  S := layout425Q1518.S
  D := layout425Q1518.D
  A := layout425Q1518.A
  C := layout425Q1518.C
  z := cSite87Eff 0
  t := cSite87Eff 1
  lowWork i := cSite87Eff (2 + i)
  highWork i := cSite87Eff (15 + i)

end ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src d4d78186a0e41c68) =====
section
-- ===== recut (n1): moved from Q18A (5 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairPhysicalLayout StairSiteAvoidance StairConcreteAssembly StairPacket
open W4_Q1518_Walk380

open private
  ECDSAAdd.Entrant.StairCodec.xOn
  ECDSAAdd.Entrant.StairCodec.cxTo
  ECDSAAdd.Entrant.StairCodec.eraseEntry
  ECDSAAdd.Entrant.StairCodec.eraseDecoder
  ECDSAAdd.Entrant.StairCodec.packAdder_counts
  ECDSAAdd.Entrant.StairCodec.decoder_pair_cost
  ECDSAAdd.Entrant.StairCodec.eraseDecoder_counts
  ECDSAAdd.Entrant.StairCodec.packFirstStep_counts
  ECDSAAdd.Entrant.StairCodec.packStep_counts_normal
  ECDSAAdd.Entrant.StairCodec.flatMap_uniform_counts
  ECDSAAdd.Entrant.StairCodec.eraseLowHigh_measurements
  from ECDSAAdd.Submission.Entrant.FullLogic

def sites380All : List Wire :=
  [letter380F, flagF380, flagU380, flagN380] ++
    W4_ShadowCodec.reg layout380Aligned.S 132 ++
    W4_ShadowCodec.reg layout380Aligned.D 132 ++
    W4_ShadowCodec.reg layout380Aligned.C 75 ++
    W4_ShadowCodec.reg layout380Aligned.A 8

def sites410All : List Wire :=
  [letter410F, flagF410, flagU410, flagN410] ++
    W4_ShadowCodec.reg layout410Aligned.S 102 ++
    W4_ShadowCodec.reg layout410Aligned.D 102 ++
    W4_ShadowCodec.reg layout410Aligned.C 60 ++
    W4_ShadowCodec.reg layout410Aligned.A 7

theorem sites380_410_425_nodup_and_good :
    sites380All.Nodup ∧ (decSites codecLayout380 132).Nodup ∧
    sites410All.Nodup ∧ (decSites codecLayout410 102).Nodup ∧
    sites425Q1518.Nodup ∧ (decSites codecLayout425 87).Nodup ∧
    sites380All.all (fun q => good1518B (StairPlaceFast.outerPlaceB q)) = true ∧
    (decSites codecLayout380 132).all (fun q => good1518B (StairPlaceFast.outerPlaceB q)) = true ∧
    sites410All.all (fun q => good1518B (StairPlaceFast.outerPlaceB q)) = true ∧
    (decSites codecLayout410 102).all (fun q => good1518B (StairPlaceFast.outerPlaceB q)) = true ∧
    (decSites codecLayout425 87).all (fun q => good1518B (StairPlaceFast.outerPlaceB q)) = true := by
  have hall :
      PeakNodup.nodupMask sites380All 0 = true ∧
      PeakNodup.nodupMask (decSites codecLayout380 132) 0 = true ∧
      PeakNodup.nodupMask sites410All 0 = true ∧
      PeakNodup.nodupMask (decSites codecLayout410 102) 0 = true ∧
      PeakNodup.nodupMask (decSites codecLayout425 87) 0 = true ∧
      sites380All.all (fun q => good1518B (StairPlaceFast.outerPlaceB q)) = true ∧
      (decSites codecLayout380 132).all (fun q => good1518B (StairPlaceFast.outerPlaceB q)) = true ∧
      sites410All.all (fun q => good1518B (StairPlaceFast.outerPlaceB q)) = true ∧
      (decSites codecLayout410 102).all (fun q => good1518B (StairPlaceFast.outerPlaceB q)) = true ∧
      (decSites codecLayout425 87).all (fun q => good1518B (StairPlaceFast.outerPlaceB q)) = true := by
    decide +kernel
  exact ⟨PeakNodup.nodup_of_mask _ hall.1, PeakNodup.nodup_of_mask _ hall.2.1,
         PeakNodup.nodup_of_mask _ hall.2.2.1, PeakNodup.nodup_of_mask _ hall.2.2.2.1,
         sites425Q1518_nodup, PeakNodup.nodup_of_mask _ hall.2.2.2.2.1,
         hall.2.2.2.2.2.1, hall.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.1,
         hall.2.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.2⟩

theorem decSites_disjoint_flags :
    ([flagF380, flagU380, flagN380] ++ decSites codecLayout380 132).Nodup ∧
    ([flagF410, flagU410, flagN410] ++ decSites codecLayout410 102).Nodup ∧
    ([flagF425, flagU425, flagN425] ++ decSites codecLayout425 87).Nodup := by
  have hall :
      PeakNodup.nodupMask ([flagF380, flagU380, flagN380] ++ decSites codecLayout380 132) 0 = true ∧
      PeakNodup.nodupMask ([flagF410, flagU410, flagN410] ++ decSites codecLayout410 102) 0 = true ∧
      PeakNodup.nodupMask ([flagF425, flagU425, flagN425] ++ decSites codecLayout425 87) 0 = true := by
    decide +kernel
  exact ⟨PeakNodup.nodup_of_mask _ hall.1, PeakNodup.nodup_of_mask _ hall.2.1,
         PeakNodup.nodup_of_mask _ hall.2.2⟩

/-- Walk-frame `lowOrientCut` and flag-parking moves at `t = 380` (`walk` frame, before `packW 380 370 ++ exitLoadP 380`). -/
def lowOrientCutWalk380 : Program :=
  W4_ShadowCodec.swapRegs 395 (List.range' 396 73) (List.range' 786 73)

end ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 4f53f7c17a5f8070) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairPhysicalLayout StairSiteAvoidance StairConcreteAssembly StairPacket
open W4_Q1518_Walk380

open private
  ECDSAAdd.Entrant.StairCodec.xOn
  ECDSAAdd.Entrant.StairCodec.cxTo
  ECDSAAdd.Entrant.StairCodec.eraseEntry
  ECDSAAdd.Entrant.StairCodec.eraseDecoder
  ECDSAAdd.Entrant.StairCodec.packAdder_counts
  ECDSAAdd.Entrant.StairCodec.decoder_pair_cost
  ECDSAAdd.Entrant.StairCodec.eraseDecoder_counts
  ECDSAAdd.Entrant.StairCodec.packFirstStep_counts
  ECDSAAdd.Entrant.StairCodec.packStep_counts_normal
  ECDSAAdd.Entrant.StairCodec.flatMap_uniform_counts
  ECDSAAdd.Entrant.StairCodec.eraseLowHigh_measurements
  from ECDSAAdd.Submission.Entrant.FullLogic

/-- `t = 410` `lowOrientCut` & flag-parking inside `phiSeg132'` (before `packW 410 400 ++ exitLoadP 410`). -/
def lowOrientCut410Seg : Program :=
  W4_ShadowCodec.swapRegs 425 (List.range' 426 58) (List.range' 786 58)

end ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 2b49c5d925dd028e) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairPhysicalLayout StairSiteAvoidance StairConcreteAssembly StairPacket
open W4_Q1518_Walk380

open private
  ECDSAAdd.Entrant.StairCodec.xOn
  ECDSAAdd.Entrant.StairCodec.cxTo
  ECDSAAdd.Entrant.StairCodec.eraseEntry
  ECDSAAdd.Entrant.StairCodec.eraseDecoder
  ECDSAAdd.Entrant.StairCodec.packAdder_counts
  ECDSAAdd.Entrant.StairCodec.decoder_pair_cost
  ECDSAAdd.Entrant.StairCodec.eraseDecoder_counts
  ECDSAAdd.Entrant.StairCodec.packFirstStep_counts
  ECDSAAdd.Entrant.StairCodec.packStep_counts_normal
  ECDSAAdd.Entrant.StairCodec.flatMap_uniform_counts
  ECDSAAdd.Entrant.StairCodec.eraseLowHigh_measurements
  from ECDSAAdd.Submission.Entrant.FullLogic

/-- `t = 425` `lowOrientCut` & flag-parking inside `phiSeg102'` (before `packW 425 415 ++ exitLoadP 425`). -/
def lowOrientCut425Seg : Program :=
  W4_ShadowCodec.swapRegs 440 (List.range' 441 51) (List.range' 786 51)

end ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 671fd5200a0aff17) =====
section
-- ===== recut (n1): moved from Q18A (11 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairPhysicalLayout StairSiteAvoidance StairConcreteAssembly StairPacket
open W4_Q1518_Walk380

open private
  ECDSAAdd.Entrant.StairCodec.xOn
  ECDSAAdd.Entrant.StairCodec.cxTo
  ECDSAAdd.Entrant.StairCodec.eraseEntry
  ECDSAAdd.Entrant.StairCodec.eraseDecoder
  ECDSAAdd.Entrant.StairCodec.packAdder_counts
  ECDSAAdd.Entrant.StairCodec.decoder_pair_cost
  ECDSAAdd.Entrant.StairCodec.eraseDecoder_counts
  ECDSAAdd.Entrant.StairCodec.packFirstStep_counts
  ECDSAAdd.Entrant.StairCodec.packStep_counts_normal
  ECDSAAdd.Entrant.StairCodec.flatMap_uniform_counts
  ECDSAAdd.Entrant.StairCodec.eraseLowHigh_measurements
  from ECDSAAdd.Submission.Entrant.FullLogic

/-- `B = 87` relocation under `rowSwapPerm24 87` (matching `forwardSeg87To62Ext24` bit-for-bit!). -/
def relocate87Eff : Program :=
  renameProgram (rowSwapPerm24 87) (StairPhysicalLayout.relocate 87)

def unrelocate87Eff : Program :=
  renameProgram (rowSwapPerm24 87) (StairPhysicalLayout.unrelocate 87)

/-- **COMPLETE `Q = 1,518` SHADOW CODEC CHECKPOINT BODIES (`t = 380 (+1b)`, `t = 410 (+0b)`, `t = 425 (+0b)`):** -/
def pack380BodyG0 : Program :=
  shadowPackPreG0 layout380Aligned 132 73 flagU380 flagN380 ++
  packDec codecLayout380 132 ++
  W4_ShadowCodec.constGeToggle layout380Aligned 132 73 flagF380 flagU380 ++
  relocate132

def unpack380BodyG0 : Program :=
  unrelocate132 ++
  W4_ShadowCodec.constGeToggle layout380Aligned 132 73 flagF380 flagU380 ++
  unpackDecOpt codecLayout380 132 ++
  W4_ShadowCodecBridge.shadowUnpackPostG0 layout380Aligned 132 73 flagU380 flagN380

def pack410BodyG0 : Program :=
  shadowPack0bPreG0 layout410Aligned 102 58 flagF410 flagU410 flagN410 ++
  packDec codecLayout410 102 ++
  W4_ShadowCodecBridge.constGeUncond layout410Aligned 102 58 flagU410 ++
  relocate102

def unpack410BodyG0 : Program :=
  unrelocate102 ++
  W4_ShadowCodecBridge.constGeUncond layout410Aligned 102 58 flagU410 ++
  unpackDecOpt codecLayout410 102 ++
  W4_ShadowCodecBridge.shadowUnpack0bPostG0 layout410Aligned 102 58 flagF410 flagU410 flagN410

def pack425BodyG0 : Program :=
  shadowPack0bPreG0 layout425Q1518 87 51 flagF425 flagU425 flagN425 ++
  packDec codecLayout425 87 ++
  W4_ShadowCodecBridge.constGeUncond layout425Q1518 87 51 flagU425 ++
  relocate87Eff

def unpack425BodyG0 : Program :=
  unrelocate87Eff ++
  W4_ShadowCodecBridge.constGeUncond layout425Q1518 87 51 flagU425 ++
  unpackDecOpt codecLayout425 87 ++
  W4_ShadowCodecBridge.shadowUnpack0bPostG0 layout425Q1518 87 51 flagF425 flagU425 flagN425

/-- Exact verified Toffoli & measurement counts for ALL 6 checkpoint bodies + `lowOrientCut`! -/
theorem checkpoint_bodies_exact_counts :
    -- t = 380 (+1b, B = 132, m = 73): orientCut=73, packG0=324 (324+73=397!), unpackG0=399!
    toffoliCount lowOrientCutWalk380 = 73 ∧ measurementCount lowOrientCutWalk380 = 0 ∧
    toffoliCount pack380BodyG0 = 324 ∧ measurementCount pack380BodyG0 = 421 ∧
    toffoliCount unpack380BodyG0 = 399 ∧ measurementCount unpack380BodyG0 = 324 ∧
    -- t = 410 (+0b, B = 102, m = 58): orientCut=58, packG0=290 (290+58=348!), unpackG0=346!
    toffoliCount lowOrientCut410Seg = 58 ∧ measurementCount lowOrientCut410Seg = 0 ∧
    toffoliCount pack410BodyG0 = 290 ∧ measurementCount pack410BodyG0 = 365 ∧
    toffoliCount unpack410BodyG0 = 346 ∧ measurementCount unpack410BodyG0 = 290 ∧
    -- t = 425 (+0b, B = 87, m = 51): orientCut=51, packG0=246 (246+51=297!), unpackG0=292!
    toffoliCount lowOrientCut425Seg = 51 ∧ measurementCount lowOrientCut425Seg = 0 ∧
    toffoliCount pack425BodyG0 = 246 ∧ measurementCount pack425BodyG0 = 314 ∧
    toffoliCount unpack425BodyG0 = 292 ∧ measurementCount unpack425BodyG0 = 246 := by
  have hlo380 : toffoliCount lowOrientCutWalk380 = 73 ∧ measurementCount lowOrientCutWalk380 = 0 := by
    have := W4_ShadowCodec.swapRegs_counts 395 (List.range' 396 73) (List.range' 786 73) (by simp)
    simpa [lowOrientCutWalk380] using this
  have hlo410 : toffoliCount lowOrientCut410Seg = 58 ∧ measurementCount lowOrientCut410Seg = 0 := by
    have := W4_ShadowCodec.swapRegs_counts 425 (List.range' 426 58) (List.range' 786 58) (by simp)
    simpa [lowOrientCut410Seg] using this
  have hlo425 : toffoliCount lowOrientCut425Seg = 51 ∧ measurementCount lowOrientCut425Seg = 0 := by
    have := W4_ShadowCodec.swapRegs_counts 440 (List.range' 441 51) (List.range' 786 51) (by simp)
    simpa [lowOrientCut425Seg] using this
  have hp380g := shadowPackPreG0_counts layout380Aligned 132 73 flagU380 flagN380 (by decide)
  have hu380g := W4_ShadowCodecBridge.shadowUnpackPostG0_counts layout380Aligned 132 73 flagU380 flagN380 (by decide)
  have hpd380 := packDec_counts codecLayout380 132 (by decide)
  have hud380 := unpackDecOpt_counts codecLayout380 132 (by decide)
  have hcg380 : toffoliCount (W4_ShadowCodec.constGeToggle layout380Aligned 132 73 flagF380 flagU380) = 7 ∧
      measurementCount (W4_ShadowCodec.constGeToggle layout380Aligned 132 73 flagF380 flagU380) = 6 := by decide +kernel
  have hp410g := shadowPack0bPreG0_counts layout410Aligned 102 58 flagF410 flagU410 flagN410 (by decide)
  have hu410g := W4_ShadowCodecBridge.shadowUnpack0bPostG0_counts layout410Aligned 102 58 flagF410 flagU410 flagN410 (by decide)
  have hpd410 := packDec_counts codecLayout410 102 (by decide)
  have hud410 := unpackDecOpt_counts codecLayout410 102 (by decide)
  have hcg410 : toffoliCount (W4_ShadowCodecBridge.constGeUncond layout410Aligned 102 58 flagU410) = 4 ∧
      measurementCount (W4_ShadowCodecBridge.constGeUncond layout410Aligned 102 58 flagU410) = 4 := by decide +kernel
  have hp425g := shadowPack0bPreG0_counts layout425Q1518 87 51 flagF425 flagU425 flagN425 (by decide)
  have hu425g := W4_ShadowCodecBridge.shadowUnpack0bPostG0_counts layout425Q1518 87 51 flagF425 flagU425 flagN425 (by decide)
  have hpd425 := packDec_counts codecLayout425 87 (by decide)
  have hud425 := unpackDecOpt_counts codecLayout425 87 (by decide)
  have hcg425 : toffoliCount (W4_ShadowCodecBridge.constGeUncond layout425Q1518 87 51 flagU425) = 6 ∧
      measurementCount (W4_ShadowCodecBridge.constGeUncond layout425Q1518 87 51 flagU425) = 6 := by decide +kernel
  have hrel := relocate_132_102_verified
  have hmv0 : ∀ a b : Wire, toffoliCount (StairPhysicalLayout.moveWire a b) = 0 ∧
      measurementCount (StairPhysicalLayout.moveWire a b) = 0 := fun a b => by
    simp only [StairPhysicalLayout.moveWire, toffoliCount, measurementCount, List.countP,
      List.foldr, Bool.false_eq_true, ↓reduceIte, and_self]
  have hfm0 : ∀ (l : List Nat) (f : Nat → Program),
      (∀ x ∈ l, toffoliCount (f x) = 0 ∧ measurementCount (f x) = 0) →
      toffoliCount (l.flatMap f) = 0 ∧ measurementCount (l.flatMap f) = 0 := by
    intro l f hf
    induction l with
    | nil => exact ⟨by simp [toffoliCount], by simp [measurementCount]⟩
    | cons x xs ih =>
      have h0 := hf x (List.mem_cons_self)
      have h1 := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
      simp only [List.flatMap_cons, toffoliCount_append, measurementCount_append, h0.1, h0.2, h1.1, h1.2, and_self]
  have hrel87 : toffoliCount relocate87Eff = 0 ∧ measurementCount relocate87Eff = 0 ∧
      toffoliCount unrelocate87Eff = 0 ∧ measurementCount unrelocate87Eff = 0 := by
    have hr0 : toffoliCount (StairPhysicalLayout.relocate 87) = 0 ∧
        measurementCount (StairPhysicalLayout.relocate 87) = 0 := by
      have hfm := hfm0 (List.range (87 - 2)) (fun i => StairPhysicalLayout.moveWire ((physicalLayout 87).D i) ((physicalLayout 87).S i))
        (fun i _ => hmv0 _ _)
      have hlast := hmv0 ((physicalLayout 87).D (87 - 1)) ((physicalLayout 87).S (87 - 2))
      change toffoliCount (_ ++ _) = 0 ∧ measurementCount (_ ++ _) = 0
      rw [toffoliCount_append, measurementCount_append, hfm.1, hfm.2, hlast.1, hlast.2]; exact ⟨rfl, rfl⟩
    have hu0 : toffoliCount (StairPhysicalLayout.unrelocate 87) = 0 ∧
        measurementCount (StairPhysicalLayout.unrelocate 87) = 0 := by
      have hfm := hfm0 (List.range (87 - 2)) (fun i => StairPhysicalLayout.moveWire ((physicalLayout 87).S i) ((physicalLayout 87).D i))
        (fun i _ => hmv0 _ _)
      have hfirst := hmv0 ((physicalLayout 87).S (87 - 2)) ((physicalLayout 87).D (87 - 1))
      change toffoliCount (_ ++ _) = 0 ∧ measurementCount (_ ++ _) = 0
      rw [toffoliCount_append, measurementCount_append, hfm.1, hfm.2, hfirst.1, hfirst.2]; exact ⟨rfl, rfl⟩
    have ha := renameProgram_counts (rowSwapPerm24 87) (StairPhysicalLayout.relocate 87)
    have hb := renameProgram_counts (rowSwapPerm24 87) (StairPhysicalLayout.unrelocate 87)
    exact ⟨ha.1.trans hr0.1, ha.2.trans hr0.2, hb.1.trans hu0.1, hb.2.trans hu0.2⟩
  have hconst : StairCodec.decoderCost (StairCodec.bitWidth 132) = 22 ∧
      W4_ShadowCodec.optCutSavings 132 = 22 ∧ StairCodec.highSaving 132 = 0 ∧
      StairCodec.decoderCost (StairCodec.bitWidth 102) = 15 ∧
      W4_ShadowCodec.optCutSavings 102 = 19 ∧ StairCodec.highSaving 102 = 0 ∧
      StairCodec.decoderCost (StairCodec.bitWidth 87) = 15 ∧
      W4_ShadowCodec.optCutSavings 87 = 17 ∧ StairCodec.highSaving 87 = 5 := by decide +kernel
  have h4 : ∀ (a b c d : Program) (ta ma tb mb tc mc td md T M : Nat),
      toffoliCount a = ta → measurementCount a = ma →
      toffoliCount b = tb → measurementCount b = mb →
      toffoliCount c = tc → measurementCount c = mc →
      toffoliCount d = td → measurementCount d = md →
      ta + tb + tc + td = T → ma + mb + mc + md = M →
      toffoliCount (a ++ b ++ c ++ d) = T ∧ measurementCount (a ++ b ++ c ++ d) = M := by
    intro a b c d ta ma tb mb tc mc td md T M hta hma htb hmb htc hmc htd hmd hT hM
    rw [toffoliCount_append, toffoliCount_append, toffoliCount_append,
        measurementCount_append, measurementCount_append, measurementCount_append,
        hta, hma, htb, hmb, htc, hmc, htd, hmd]
    exact ⟨hT, hM⟩
  have hp380 : toffoliCount pack380BodyG0 = 324 ∧ measurementCount pack380BodyG0 = 421 := by
    unfold pack380BodyG0
    exact h4 _ _ _ _ _ _ _ _ _ _ _ _ 324 421 hp380g.1 hp380g.2 hpd380.1 hpd380.2 hcg380.1 hcg380.2
      hrel.1 hrel.2.1 rfl (by rw [hconst.1])
  have hu380 : toffoliCount unpack380BodyG0 = 399 ∧ measurementCount unpack380BodyG0 = 324 := by
    unfold unpack380BodyG0
    exact h4 _ _ _ _ _ _ _ _ _ _ _ _ 399 324 hrel.2.2.2.1 hrel.2.2.2.2.1 hcg380.1 hcg380.2 hud380.1 hud380.2
      hu380g.1 hu380g.2 (by rw [hconst.1, hconst.2.1, hconst.2.2.1]) rfl
  have hp410 : toffoliCount pack410BodyG0 = 290 ∧ measurementCount pack410BodyG0 = 365 := by
    unfold pack410BodyG0
    exact h4 _ _ _ _ _ _ _ _ _ _ _ _ 290 365 hp410g.1 hp410g.2 hpd410.1 hpd410.2 hcg410.1 hcg410.2
      hrel.2.2.2.2.2.2.2.2.2.1 hrel.2.2.2.2.2.2.2.2.2.2.1
      rfl (by rw [hconst.2.2.2.1])
  have hu410 : toffoliCount unpack410BodyG0 = 346 ∧ measurementCount unpack410BodyG0 = 290 := by
    unfold unpack410BodyG0
    exact h4 _ _ _ _ _ _ _ _ _ _ _ _ 346 290 hrel.2.2.2.2.2.2.2.2.2.2.2.2.1 hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hcg410.1 hcg410.2 hud410.1 hud410.2 hu410g.1 hu410g.2
      (by rw [hconst.2.2.2.1, hconst.2.2.2.2.1, hconst.2.2.2.2.2.1]) rfl
  have hp425 : toffoliCount pack425BodyG0 = 246 ∧ measurementCount pack425BodyG0 = 314 := by
    unfold pack425BodyG0
    exact h4 _ _ _ _ _ _ _ _ _ _ _ _ 246 314 hp425g.1 hp425g.2 hpd425.1 hpd425.2 hcg425.1 hcg425.2
      hrel87.1 hrel87.2.1 rfl (by rw [hconst.2.2.2.2.2.2.1])
  have hu425 : toffoliCount unpack425BodyG0 = 292 ∧ measurementCount unpack425BodyG0 = 246 := by
    unfold unpack425BodyG0
    exact h4 _ _ _ _ _ _ _ _ _ _ _ _ 292 246 hrel87.2.2.1 hrel87.2.2.2 hcg425.1 hcg425.2 hud425.1 hud425.2
      hu425g.1 hu425g.2
      (by rw [hconst.2.2.2.2.2.2.1, hconst.2.2.2.2.2.2.2.1, hconst.2.2.2.2.2.2.2.2]) rfl
  exact ⟨hlo380.1, hlo380.2, hp380.1, hp380.2, hu380.1, hu380.2,
    hlo410.1, hlo410.2, hp410.1, hp410.2, hu410.1, hu410.2,
    hlo425.1, hlo425.2, hp425.1, hp425.2, hu425.1, hu425.2⟩


/-- Complete `GatePhysical` for ALL checkpoint bodies, `lowOrientCut`, and rail/flag moves! -/
theorem checkpoint_bodies_physical :
    GatePhysical lowOrientCutWalk380 ∧ GatePhysical parkFlags380Walk ∧ GatePhysical unparkFlags380Walk ∧
    GatePhysical phaseBMove132Full ∧ GatePhysical phaseBReturn132Full ∧
    GatePhysical moveF3_380_in ∧ GatePhysical moveF3_380_out ∧
    GatePhysical lowOrientCut410Seg ∧ GatePhysical parkFlags410Seg ∧ GatePhysical unparkFlags410Seg ∧
    GatePhysical move132To102Full ∧ GatePhysical move102To132Full ∧
    GatePhysical lowOrientCut425Seg ∧ GatePhysical parkFlags425Seg ∧ GatePhysical unparkFlags425Seg ∧
    GatePhysical move102To87Full ∧ GatePhysical move87To102Full ∧
    GatePhysical relocate87Eff ∧ GatePhysical unrelocate87Eff ∧
    GatePhysical pack380BodyG0 ∧ GatePhysical unpack380BodyG0 ∧
    GatePhysical pack410BodyG0 ∧ GatePhysical unpack410BodyG0 ∧
    GatePhysical pack425BodyG0 ∧ GatePhysical unpack425BodyG0 := by
  have hnd := sites380_410_425_nodup_and_good
  have hmasks :
      PeakNodup.nodupMask ([letter380F, flagU380, flagN380] ++ W4_ShadowCodec.reg layout380Aligned.S 132 ++
        W4_ShadowCodec.reg layout380Aligned.D 132 ++ W4_ShadowCodec.reg layout380Aligned.C 75) 0 = true ∧
      PeakNodup.nodupMask ([flagF380, flagU380] ++ W4_ShadowCodec.reg layout380Aligned.A (W4_ShadowCodec.bitWidth 132) ++
        W4_ShadowCodec.reg layout380Aligned.C (W4_ShadowCodec.bitWidth 132)) 0 = true ∧
      PeakNodup.nodupMask ([letter410F, flagU410, flagN410] ++ W4_ShadowCodec.reg layout410Aligned.S 102 ++
        W4_ShadowCodec.reg layout410Aligned.D 102 ++ W4_ShadowCodec.reg layout410Aligned.C 60) 0 = true ∧
      PeakNodup.nodupMask ([flagF410, flagU410, flagN410] ++ W4_ShadowCodec.reg layout410Aligned.S 102 ++
        W4_ShadowCodec.reg layout410Aligned.D 102 ++ W4_ShadowCodec.reg layout410Aligned.C 2) 0 = true ∧
      PeakNodup.nodupMask ([letter425F, flagU425, flagN425] ++ W4_ShadowCodec.reg layout425Q1518.S 87 ++
        W4_ShadowCodec.reg layout425Q1518.D 87 ++ W4_ShadowCodec.reg layout425Q1518.C 53) 0 = true ∧
      PeakNodup.nodupMask ([flagF425, flagU425, flagN425] ++ W4_ShadowCodec.reg layout425Q1518.S 87 ++
        W4_ShadowCodec.reg layout425Q1518.D 87 ++ W4_ShadowCodec.reg layout425Q1518.C 2) 0 = true := by
    decide +kernel
  have h380_pre := PeakNodup.nodup_of_mask _ hmasks.1
  have h380_cmp := PeakNodup.nodup_of_mask _ hmasks.2.1
  have h410_pre := PeakNodup.nodup_of_mask _ hmasks.2.2.1
  have h410_ad  := PeakNodup.nodup_of_mask _ hmasks.2.2.2.1
  have h425_pre := PeakNodup.nodup_of_mask _ hmasks.2.2.2.2.1
  have h425_ad  := PeakNodup.nodup_of_mask _ hmasks.2.2.2.2.2
  have hP380 := gatePhysical_of_programValid (W4_ShadowCodec.shadowPackPre_valid _ 132 73 _ _ _ (by decide) h380_pre)
  have hU380 := gatePhysical_of_programValid (W4_ShadowCodec.shadowUnpackPost_valid _ 132 73 _ _ _ (by decide) h380_pre)
  have hC380 := gatePhysical_of_programValid (W4_ShadowCodec.constGeToggle_valid _ 132 73 _ _ h380_cmp)
  have hP410 := gatePhysical_of_programValid (W4_ShadowCodec.shadowPackPre_valid _ 102 58 _ _ _ (by decide) h410_pre)
  have hU410 := gatePhysical_of_programValid (W4_ShadowCodec.shadowUnpackPost_valid _ 102 58 _ _ _ (by decide) h410_pre)
  have hA410 := gatePhysical_of_programValid (W4_ShadowCodecBridge.adapt0b_valid _ 102 58 _ _ _ (by decide) h410_ad)
  have hP425 := gatePhysical_of_programValid (W4_ShadowCodec.shadowPackPre_valid _ 87 51 _ _ _ (by decide) h425_pre)
  have hU425 := gatePhysical_of_programValid (W4_ShadowCodec.shadowUnpackPost_valid _ 87 51 _ _ _ (by decide) h425_pre)
  have hA425 := gatePhysical_of_programValid (W4_ShadowCodecBridge.adapt0b_valid _ 87 51 _ _ _ (by decide) h425_ad)
  simp only [W4_ShadowCodec.shadowPackPre, W4_ShadowCodec.shadowUnpackPost, gatePhysical_append] at hP380 hU380 hP410 hU410 hP425 hU425
  have hrel := relocate_132_102_physical
  have hphys_batch :
      physBool (W4_ShadowCodecBridge.constGeUncond layout410Aligned 102 58 flagU410) = true ∧
      physBool (W4_ShadowCodecBridge.constGeUncond layout425Q1518 87 51 flagU425) = true ∧
      physBool (StairPhysicalLayout.relocate 87) = true ∧
      physBool (StairPhysicalLayout.unrelocate 87) = true ∧
      physBool lowOrientCutWalk380 = true ∧ physBool parkFlags380Walk = true ∧ physBool unparkFlags380Walk = true ∧
      physBool phaseBMove132FullB = true ∧ physBool phaseBReturn132FullB = true ∧
      physBool moveF3_380_in = true ∧ physBool moveF3_380_out = true ∧
      physBool lowOrientCut410Seg = true ∧ physBool parkFlags410Seg = true ∧ physBool unparkFlags410Seg = true ∧
      physBool move132To102Full = true ∧ physBool move102To132Full = true ∧
      physBool lowOrientCut425Seg = true ∧ physBool parkFlags425Seg = true ∧ physBool unparkFlags425Seg = true ∧
      physBool move102To87Full = true ∧ physBool move87To102Full = true := by
    decide +kernel
  have hC410 := gatePhysical_of_physBool hphys_batch.1
  have hC425 := gatePhysical_of_physBool hphys_batch.2.1
  have hrel87F : GatePhysical relocate87Eff :=
    gatePhysical_rename _ (rowSwapPerm24 87).injective _ (gatePhysical_of_physBool hphys_batch.2.2.1)
  have hrel87R : GatePhysical unrelocate87Eff :=
    gatePhysical_rename _ (rowSwapPerm24 87).injective _ (gatePhysical_of_physBool hphys_batch.2.2.2.1)
  refine ⟨gatePhysical_of_physBool hphys_batch.2.2.2.2.1,
    gatePhysical_of_physBool hphys_batch.2.2.2.2.2.1,
    gatePhysical_of_physBool hphys_batch.2.2.2.2.2.2.1,
    phaseBMove132Full_eqB ▸ gatePhysical_of_physBool hphys_batch.2.2.2.2.2.2.2.1,
    phaseBReturn132Full_eqB ▸ gatePhysical_of_physBool hphys_batch.2.2.2.2.2.2.2.2.1,
    gatePhysical_of_physBool hphys_batch.2.2.2.2.2.2.2.2.2.1,
    gatePhysical_of_physBool hphys_batch.2.2.2.2.2.2.2.2.2.2.1,
    gatePhysical_of_physBool hphys_batch.2.2.2.2.2.2.2.2.2.2.2.1,
    gatePhysical_of_physBool hphys_batch.2.2.2.2.2.2.2.2.2.2.2.2.1,
    gatePhysical_of_physBool hphys_batch.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    gatePhysical_of_physBool hphys_batch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    gatePhysical_of_physBool hphys_batch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    gatePhysical_of_physBool hphys_batch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    gatePhysical_of_physBool hphys_batch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    gatePhysical_of_physBool hphys_batch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    gatePhysical_of_physBool hphys_batch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    gatePhysical_of_physBool hphys_batch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hrel87F, hrel87R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold pack380BodyG0 shadowPackPreG0; simp only [gatePhysical_append]
    exact ⟨⟨⟨⟨hP380.1.2, hP380.2⟩, packDec_physical _ 132 (by decide) hnd.2.1⟩, hC380⟩, hrel.1⟩
  · unfold unpack380BodyG0 W4_ShadowCodecBridge.shadowUnpackPostG0; simp only [gatePhysical_append]
    exact ⟨⟨⟨hrel.2.1, hC380⟩, unpackDecOpt_physical _ 132 (by decide) hnd.2.1⟩, ⟨hU380.1.1, hU380.1.2⟩⟩
  · unfold pack410BodyG0 shadowPack0bPreG0; simp only [gatePhysical_append]
    exact ⟨⟨⟨⟨⟨hA410, hP410.1.2⟩, hP410.2⟩, packDec_physical _ 102 (by decide) hnd.2.2.2.1⟩, hC410⟩, hrel.2.2.2.1⟩
  · unfold unpack410BodyG0 W4_ShadowCodecBridge.shadowUnpack0bPostG0; simp only [gatePhysical_append]
    exact ⟨⟨⟨hrel.2.2.2.2.1, hC410⟩, unpackDecOpt_physical _ 102 (by decide) hnd.2.2.2.1⟩, ⟨⟨hU410.1.1, hU410.1.2⟩, hA410⟩⟩
  · unfold pack425BodyG0 shadowPack0bPreG0; simp only [gatePhysical_append]
    exact ⟨⟨⟨⟨⟨hA425, hP425.1.2⟩, hP425.2⟩, packDec_physical _ 87 (by decide) hnd.2.2.2.2.2.1⟩, hC425⟩, hrel87F⟩
  · unfold unpack425BodyG0 W4_ShadowCodecBridge.shadowUnpack0bPostG0; simp only [gatePhysical_append]
    exact ⟨⟨⟨hrel87R, hC425⟩, unpackDecOpt_physical _ 87 (by decide) hnd.2.2.2.2.2.1⟩, ⟨⟨hU425.1.1, hU425.1.2⟩, hA425⟩⟩

/-- Complete `PieceOK holes68` (`0 Omit24` hits!) for ALL checkpoint bodies, walk-frame moves, and relocations! -/
theorem checkpoint_bodies_pieceOK :
    PieceOK holes68 StairPlaceFast.outerPlaceB pack380BodyG0 ∧
    PieceOK holes68 StairPlaceFast.outerPlaceB unpack380BodyG0 ∧
    PieceOK holes68 StairPlaceFast.outerPlaceB pack410BodyG0 ∧
    PieceOK holes68 StairPlaceFast.outerPlaceB unpack410BodyG0 ∧
    PieceOK holes68 StairPlaceFast.outerPlaceB pack425BodyG0 ∧
    PieceOK holes68 StairPlaceFast.outerPlaceB unpack425BodyG0 ∧
    PieceOK holes68 StairPlaceFast.outerPlaceB moveF3_380_in ∧
    PieceOK holes68 StairPlaceFast.outerPlaceB moveF3_380_out ∧
    PieceOK holes68 StairPlaceFast.outerPlaceB move132To102Full ∧
    PieceOK holes68 StairPlaceFast.outerPlaceB move102To132Full ∧
    PieceOK holes68 StairPlaceFast.outerPlaceB move102To87Full ∧
    PieceOK holes68 StairPlaceFast.outerPlaceB move87To102Full ∧
    PieceOK holes68 StairPlaceFast.phasePlaceB phaseBMove132Full ∧
    PieceOK holes68 StairPlaceFast.phasePlaceB phaseBReturn132Full ∧
    PieceOK holes68 (fun q => StairPlaceFast.phasePlaceB (Stair44WalkMap.rest q)) lowOrientCutWalk380 ∧
    PieceOK holes68 (fun q => StairPlaceFast.phasePlaceB (Stair44WalkMap.rest q)) parkFlags380Walk ∧
    PieceOK holes68 (fun q => StairPlaceFast.phasePlaceB (Stair44WalkMap.rest q)) unparkFlags380Walk := by
  -- ALL closed `decide +kernel` checks FIRST (ZERO local hypotheses in context, O(1) `outerGoodMask`!):
  have hsr132 : allSites (fun q => ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit q) relocate132 = true ∧
      allSites (fun q => ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit q) unrelocate132 = true := by decide +kernel
  have hsr102 : allSites (fun q => ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit q) relocate102 = true ∧
      allSites (fun q => ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit q) unrelocate102 = true := by decide +kernel
  have hsr87_wires : (List.range 87).all (fun i =>
      ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit (rowSwap24B 87 ((physicalLayout 87).S i)) &&
      ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit (rowSwap24B 87 ((physicalLayout 87).D i))) = true := by decide +kernel
  have hscg : allSites (fun q => ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit q) (W4_ShadowCodec.constGeToggle layout380Aligned 132 73 flagF380 flagU380) = true ∧
      allSites (fun q => ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit q) (W4_ShadowCodecBridge.constGeUncond layout410Aligned 102 58 flagU410) = true ∧
      allSites (fun q => ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit q) (W4_ShadowCodecBridge.constGeUncond layout425Q1518 87 51 flagU425) = true := by decide +kernel
  have hsmv : allSites (fun q => ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit q) moveF3_380_in = true ∧
      allSites (fun q => ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit q) moveF3_380_out = true ∧
      allSites (fun q => ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit q) move132To102Full = true ∧
      allSites (fun q => ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit q) move102To132Full = true ∧
      allSites (fun q => ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit q) move102To87Full = true ∧
      allSites (fun q => ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit q) move87To102Full = true := by decide +kernel
  have hsp1_wires :
      ((List.range 132).flatMap (fun k => [786 + k, StairPlaceFast.phaseHostB (StairPlaceFast.fieldPlaceB (dSite132 k))]) ++
       [922, 923, 924,
        StairPlaceFast.phaseHostB (StairPlaceFast.fieldPlaceB flagF380),
        StairPlaceFast.phaseHostB (StairPlaceFast.fieldPlaceB flagU380),
        StairPlaceFast.phaseHostB (StairPlaceFast.fieldPlaceB flagN380)]).all
        (fun q => ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit
          (StairPlaceFast.fieldPlaceB (StairPlaceFast.phaseHostB q))) = true := by decide +kernel
  have hsp2 :
      (395 :: (List.range' 396 73 ++ List.range' 786 73)).all (fun q =>
        ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit
          (StairPlaceFast.fieldPlaceB (StairPlaceFast.phaseHostB q)) &&
        !(q == 1558 || q == 1046 || q == 1557 || q == 1048 || q == 1042 || q == 530)) = true ∧
      allSites (fun q => ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit
          (StairPlaceFast.fieldPlaceB (StairPlaceFast.phaseHostB q)) &&
        !(q == 1558 || q == 1046 || q == 1557 || q == 1048 || q == 1042 || q == 530)) parkFlags380Walk = true ∧
      allSites (fun q => ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit
          (StairPlaceFast.fieldPlaceB (StairPlaceFast.phaseHostB q)) &&
        !(q == 1558 || q == 1046 || q == 1557 || q == 1048 || q == 1042 || q == 530)) unparkFlags380Walk = true := by decide +kernel
  -- ZERO `decide +kernel` below this line!
  have hfp_invol : ∀ x : Nat, StairPlaceFast.fieldPlaceB (StairPlaceFast.fieldPlaceB x) = x := fun x => by
    unfold StairPlaceFast.fieldPlaceB
    simp only [StairPlaceFast.swB_eq, StairPlaceFast.sw]
    by_cases h1 : x = 784; · subst h1; decide
    by_cases h2 : x = 16; · subst h2; decide
    by_cases h3 : x = 2425; · subst h3; decide
    by_cases h4 : x = 527; · subst h4; decide
    by_cases h5 : x = 2426; · subst h5; decide
    by_cases h6 : x = 1558; · subst h6; decide
    by_cases h7 : x = 1813; · subst h7; decide
    by_cases h8 : x = 1559; · subst h8; decide
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]
  have hph_of_mask : ∀ q : Nat,
      ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit
        (StairPlaceFast.fieldPlaceB (StairPlaceFast.phaseHostB q)) = true →
      good1518B (StairPlaceFast.phasePlaceB q) = true := fun q hq => by
    have h0 := (ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGood_of_mask hq).1
    unfold StairPlaceFast.outerPlaceB at h0
    rw [hfp_invol] at h0
    exact h0
  have hOK_om : ∀ P : Program, allSites (fun q => ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit q) P = true →
      PieceOK holes68 StairPlaceFast.outerPlaceB P := fun P hP =>
    pieceOK_of_good1518 (fun q hq => (ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGood_of_mask (allSites_sound hP q hq)).1)
  have hOK_w : ∀ P : Program,
      allSites (fun q => ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit
          (StairPlaceFast.fieldPlaceB (StairPlaceFast.phaseHostB q)) &&
        !(q == 1558 || q == 1046 || q == 1557 || q == 1048 || q == 1042 || q == 530)) P = true →
      PieceOK holes68 (fun q => StairPlaceFast.phasePlaceB (Stair44WalkMap.rest q)) P := by
    intro P hP; apply pieceOK_of_good1518; intro q hq
    have h0 := Bool.and_eq_true _ _ |>.mp (allSites_sound hP q hq)
    have hnf := (Bool.not_eq_true' _).mp h0.2
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnf
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hnf
    have hfix : Stair44WalkMap.rest q = q := by
      unfold Stair44WalkMap.rest Stair44WalkMap.shared
      simp only [Equiv.trans_apply, show base 1542 = 1558 from rfl, show base (Placement5.H 0) = 1046 by decide,
        show base 1541 = 1557 from rfl, show base (Placement5.H 1) = 1048 by decide,
        show base 1026 = 1042 from rfl, show base 514 = 530 from rfl,
        Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4,
        Equiv.swap_apply_of_ne_of_ne h5 h6]
    rw [hfix]; exact hph_of_mask q h0.1
  have hg := sites380_410_425_nodup_and_good
  have hmv_w : ∀ (a b : Wire) (q : Wire), q ∈ wires (StairPhysicalLayout.moveWire a b) → q = a ∨ q = b := by
    intro a b q hq
    simp only [StairPhysicalLayout.moveWire, wires, Instr.wires, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false] at hq
    rcases hq with (rfl | rfl) | (rfl | rfl) | (rfl | rfl) <;> first | exact Or.inl rfl | exact Or.inr rfl
  have hfm_w : ∀ {α : Type} (l : List α) (f : α → Program) (P : Wire → Prop),
      (∀ x ∈ l, ∀ q ∈ wires (f x), P q) → ∀ q ∈ wires (l.flatMap f), P q := by
    intro α l f P hf
    induction l with
    | nil => intro q hq; simp [wires] at hq
    | cons x xs ih =>
      intro q hq
      rw [List.flatMap_cons, wires_append, Finset.mem_union] at hq
      rcases hq with h1 | h2
      · exact hf x List.mem_cons_self q h1
      · exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) q h2
  have hrel87 : PieceOK holes68 StairPlaceFast.outerPlaceB relocate87Eff ∧
      PieceOK holes68 StairPlaceFast.outerPlaceB unrelocate87Eff := by
    have hs_ok : ∀ i < 87, ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit (rowSwap24B 87 ((physicalLayout 87).S i)) = true :=
      fun i hi => ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hsr87_wires i (List.mem_range.mpr hi))).1
    have hd_ok : ∀ i < 87, ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit (rowSwap24B 87 ((physicalLayout 87).D i)) = true :=
      fun i hi => ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp hsr87_wires i (List.mem_range.mpr hi))).2
    have hok : ∀ P : Program,
        (∀ q ∈ wires P, ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit (rowSwap24B 87 q) = true) →
        PieceOK holes68 StairPlaceFast.outerPlaceB (renameProgram (rowSwapPerm24 87) P) := by
      intro P hP; apply pieceOK_of_good1518; intro w hw
      rw [renameProgram_support, Finset.mem_image] at hw; obtain ⟨q, hq, rfl⟩ := hw
      rw [rowSwapPerm24_eqB]; exact (ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGood_of_mask (hP q hq)).1
    refine ⟨hok _ (fun q hq => ?_), hok _ (fun q hq => ?_)⟩
    · unfold StairPhysicalLayout.relocate at hq
      rw [wires_append, Finset.mem_union] at hq
      rcases hq with h1 | h2
      · exact hfm_w (List.range (87 - 2)) (fun i => StairPhysicalLayout.moveWire ((physicalLayout 87).D i) ((physicalLayout 87).S i))
          (fun q => ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit (rowSwap24B 87 q) = true)
          (fun i hi x hx => by
            have hi' := List.mem_range.mp hi
            rcases hmv_w _ _ x hx with rfl | rfl
            · exact hd_ok i (by omega)
            · exact hs_ok i (by omega)) q h1
      · rcases hmv_w _ _ q h2 with rfl | rfl
        · exact hd_ok 86 (by decide)
        · exact hs_ok 85 (by decide)
    · unfold StairPhysicalLayout.unrelocate at hq
      rw [wires_append, Finset.mem_union] at hq
      rcases hq with h1 | h2
      · rcases hmv_w _ _ q h1 with rfl | rfl
        · exact hs_ok 85 (by decide)
        · exact hd_ok 86 (by decide)
      · exact hfm_w (List.range (87 - 2)) (fun i => StairPhysicalLayout.moveWire ((physicalLayout 87).S i) ((physicalLayout 87).D i))
          (fun q => ECDSAAdd.Entrant.W4_Q1518_ContractsA2.outerGoodMask.testBit (rowSwap24B 87 q) = true)
          (fun i hi x hx => by
            have hi' := List.mem_range.mp hi
            rcases hmv_w _ _ x hx with rfl | rfl
            · exact hs_ok i (by omega)
            · exact hd_ok i (by omega)) q h2
  have hph1_ok : PieceOK holes68 StairPlaceFast.phasePlaceB phaseBMove132FullB ∧
      PieceOK holes68 StairPlaceFast.phasePlaceB phaseBReturn132FullB := by
    have hL := List.all_eq_true.mp hsp1_wires
    have hpair : ∀ k < 132, good1518B (StairPlaceFast.phasePlaceB (786 + k)) = true ∧
        good1518B (StairPlaceFast.phasePlaceB (StairPlaceFast.phaseHostB (StairPlaceFast.fieldPlaceB (dSite132 k)))) = true := by
      intro k hk
      exact ⟨hph_of_mask _ (hL _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, by simp⟩))),
             hph_of_mask _ (hL _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, by simp⟩)))⟩
    have hf1 : good1518B (StairPlaceFast.phasePlaceB 922) = true := hph_of_mask _ (hL _ (List.mem_append_right _ (by simp)))
    have hf2 : good1518B (StairPlaceFast.phasePlaceB 923) = true := hph_of_mask _ (hL _ (List.mem_append_right _ (by simp)))
    have hf3 : good1518B (StairPlaceFast.phasePlaceB 924) = true := hph_of_mask _ (hL _ (List.mem_append_right _ (by simp)))
    have hf4 : good1518B (StairPlaceFast.phasePlaceB (StairPlaceFast.phaseHostB (StairPlaceFast.fieldPlaceB flagF380))) = true :=
      hph_of_mask _ (hL _ (List.mem_append_right _ (by simp)))
    have hf5 : good1518B (StairPlaceFast.phasePlaceB (StairPlaceFast.phaseHostB (StairPlaceFast.fieldPlaceB flagU380))) = true :=
      hph_of_mask _ (hL _ (List.mem_append_right _ (by simp)))
    have hf6 : good1518B (StairPlaceFast.phasePlaceB (StairPlaceFast.phaseHostB (StairPlaceFast.fieldPlaceB flagN380))) = true :=
      hph_of_mask _ (hL _ (List.mem_append_right _ (by simp)))
    refine ⟨pieceOK_of_good1518 (fun q hq => ?_), pieceOK_of_good1518 (fun q hq => ?_)⟩
    · unfold phaseBMove132FullB at hq
      simp only [wires_append, Finset.mem_union] at hq
      rcases hq with ((h1 | h2) | h3) | h4
      · exact hfm_w _ _ (fun q => good1518B (StairPlaceFast.phasePlaceB q) = true) (fun k hk x hx => by
          rcases hmv_w _ _ x hx with rfl | rfl
          · exact (hpair k (List.mem_range.mp hk)).1
          · exact (hpair k (List.mem_range.mp hk)).2) q h1
      · rcases hmv_w _ _ q h2 with rfl | rfl; exact hf1; exact hf4
      · rcases hmv_w _ _ q h3 with rfl | rfl; exact hf2; exact hf5
      · rcases hmv_w _ _ q h4 with rfl | rfl; exact hf3; exact hf6
    · unfold phaseBReturn132FullB at hq
      simp only [wires_append, Finset.mem_union] at hq
      rcases hq with ((h1 | h2) | h3) | h4
      · rcases hmv_w _ _ q h1 with rfl | rfl; exact hf6; exact hf3
      · rcases hmv_w _ _ q h2 with rfl | rfl; exact hf5; exact hf2
      · rcases hmv_w _ _ q h3 with rfl | rfl; exact hf4; exact hf1
      · exact hfm_w _ _ (fun q => good1518B (StairPlaceFast.phasePlaceB q) = true) (fun k hk x hx => by
          rcases hmv_w _ _ x hx with rfl | rfl
          · exact (hpair k (List.mem_range.mp (List.mem_reverse.mp hk))).2
          · exact (hpair k (List.mem_range.mp (List.mem_reverse.mp hk))).1) q h4
  have hlo_ok : PieceOK holes68 (fun q => StairPlaceFast.phasePlaceB (Stair44WalkMap.rest q)) lowOrientCutWalk380 := by
    have hsw_w : ∀ (c : Wire) (xs ys : List Wire) (q : Wire),
        q ∈ wires (W4_ShadowCodec.swapRegs c xs ys) → q = c ∨ q ∈ xs ∨ q ∈ ys := by
      intro c xs ys
      induction xs generalizing ys with
      | nil => intro q hq; simp [W4_ShadowCodec.swapRegs, wires] at hq
      | cons x xs ih =>
        cases ys with
        | nil => intro q hq; simp [W4_ShadowCodec.swapRegs, wires] at hq
        | cons y ys =>
          intro q hq
          unfold W4_ShadowCodec.swapRegs at hq
          rw [wires_append, Finset.mem_union] at hq
          rcases hq with h1 | h2
          · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, Finset.notMem_empty, or_false] at h1
            rcases h1 with (rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl) <;> simp
          · rcases ih ys q h2 with rfl | hx | hy
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (List.mem_cons_of_mem _ hx))
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hy))
    apply pieceOK_of_good1518; intro q hq
    have hm := hsw_w 395 (List.range' 396 73) (List.range' 786 73) q hq
    have hmem : q ∈ 395 :: (List.range' 396 73 ++ List.range' 786 73) := by
      simp only [List.mem_cons, List.mem_append]
      rcases hm with rfl | hx | hy
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hy)
    have h0 := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsp2.1 q hmem)
    have hnf := (Bool.not_eq_true' _).mp h0.2
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnf
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hnf
    have hfix : Stair44WalkMap.rest q = q := by
      unfold Stair44WalkMap.rest Stair44WalkMap.shared
      simp only [Equiv.trans_apply, show base 1542 = 1558 from rfl, show base (Placement5.H 0) = 1046 by decide,
        show base 1541 = 1557 from rfl, show base (Placement5.H 1) = 1048 by decide,
        show base 1026 = 1042 from rfl, show base 514 = 530 from rfl,
        Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4,
        Equiv.swap_apply_of_ne_of_ne h5 h6]
    rw [hfix]; exact hph_of_mask q h0.1
  have hpd380 : PieceOK holes68 StairPlaceFast.outerPlaceB (packDec codecLayout380 132) :=
    pieceOK_of_good1518 fun q hq => List.all_eq_true.mp hg.2.2.2.2.2.2.2.1 q
      (List.mem_toFinset.mp (packDec_wires_sub _ 132 (by decide) hg.2.1 hq))
  have hud380 : PieceOK holes68 StairPlaceFast.outerPlaceB (unpackDecOpt codecLayout380 132) :=
    pieceOK_of_good1518 fun q hq => List.all_eq_true.mp hg.2.2.2.2.2.2.2.1 q
      (List.mem_toFinset.mp (unpackDecOpt_wires_sub _ 132 (by decide) hq))
  have hpd410 : PieceOK holes68 StairPlaceFast.outerPlaceB (packDec codecLayout410 102) :=
    pieceOK_of_good1518 fun q hq => List.all_eq_true.mp hg.2.2.2.2.2.2.2.2.2.1 q
      (List.mem_toFinset.mp (packDec_wires_sub _ 102 (by decide) hg.2.2.2.1 hq))
  have hud410 : PieceOK holes68 StairPlaceFast.outerPlaceB (unpackDecOpt codecLayout410 102) :=
    pieceOK_of_good1518 fun q hq => List.all_eq_true.mp hg.2.2.2.2.2.2.2.2.2.1 q
      (List.mem_toFinset.mp (unpackDecOpt_wires_sub _ 102 (by decide) hq))
  have hpd425 : PieceOK holes68 StairPlaceFast.outerPlaceB (packDec codecLayout425 87) :=
    pieceOK_of_good1518 fun q hq => List.all_eq_true.mp hg.2.2.2.2.2.2.2.2.2.2 q
      (List.mem_toFinset.mp (packDec_wires_sub _ 87 (by decide) hg.2.2.2.2.2.1 hq))
  have hud425 : PieceOK holes68 StairPlaceFast.outerPlaceB (unpackDecOpt codecLayout425 87) :=
    pieceOK_of_good1518 fun q hq => List.all_eq_true.mp hg.2.2.2.2.2.2.2.2.2.2 q
      (List.mem_toFinset.mp (unpackDecOpt_wires_sub _ 87 (by decide) hq))
  have hsub_ok : ∀ (P Q : Program), wires P ⊆ wires Q → PieceOK holes68 StairPlaceFast.outerPlaceB Q →
      PieceOK holes68 StairPlaceFast.outerPlaceB P := fun P Q hsub hQ =>
    ⟨fun x hx => hQ.1 x (hsub hx), fun x hx hh => hQ.2 x (hsub hx) hh⟩
  have hw380 := ECDSAAdd.Entrant.W4_Q1518_Walk380.shadowPack_wires_in_sites layout380Aligned 132 73 letter380F flagF380 flagU380 flagN380 (by decide)
  have hw410 := ECDSAAdd.Entrant.W4_Q1518_Walk380.shadowPack_wires_in_sites layout410Aligned 102 58 letter410F flagF410 flagU410 flagN410 (by decide)
  have h380_sh : PieceOK holes68 StairPlaceFast.outerPlaceB (shadowPackPreG0 layout380Aligned 132 73 flagU380 flagN380) ∧
      PieceOK holes68 StairPlaceFast.outerPlaceB (W4_ShadowCodecBridge.shadowUnpackPostG0 layout380Aligned 132 73 flagU380 flagN380) := by
    refine ⟨pieceOK_of_good1518 fun q hq => List.all_eq_true.mp hg.2.2.2.2.2.2.1 q (List.mem_append_left _ (hw380.1 q (by
        unfold shadowPackPreG0 at hq; unfold W4_ShadowCodec.shadowPackPre
        simp only [wires_append, Finset.mem_union] at hq ⊢
        rcases hq with h | h <;> simp only [h, true_or, or_true]))),
      pieceOK_of_good1518 fun q hq => List.all_eq_true.mp hg.2.2.2.2.2.2.1 q (List.mem_append_left _ (hw380.2.1 q (by
        unfold W4_ShadowCodecBridge.shadowUnpackPostG0 at hq; unfold W4_ShadowCodec.shadowUnpackPost
        simp only [wires_append, Finset.mem_union] at hq ⊢
        exact Or.inl hq)))⟩
  have h410_sh : PieceOK holes68 StairPlaceFast.outerPlaceB (shadowPack0bPreG0 layout410Aligned 102 58 flagF410 flagU410 flagN410) ∧
      PieceOK holes68 StairPlaceFast.outerPlaceB (W4_ShadowCodecBridge.shadowUnpack0bPostG0 layout410Aligned 102 58 flagF410 flagU410 flagN410) := by
    refine ⟨pieceOK_of_good1518 fun q hq => List.all_eq_true.mp hg.2.2.2.2.2.2.2.2.1 q (List.mem_append_left _ (hw410.2.2.1 q (by
        unfold shadowPack0bPreG0 at hq; unfold W4_ShadowCodecBridge.shadowPack0bPre
        simp only [wires_append, Finset.mem_union] at hq ⊢
        rcases hq with (h | h) | h <;> simp only [h, true_or, or_true]))),
      pieceOK_of_good1518 fun q hq => List.all_eq_true.mp hg.2.2.2.2.2.2.2.2.1 q (List.mem_append_left _ (hw410.2.2.2 q (by
        unfold W4_ShadowCodecBridge.shadowUnpack0bPostG0 at hq; unfold W4_ShadowCodecBridge.shadowUnpack0bPost
        simp only [wires_append, Finset.mem_union] at hq ⊢
        exact Or.inl hq)))⟩
  have h425_sh : PieceOK holes68 StairPlaceFast.outerPlaceB (shadowPack0bPreG0 layout425Q1518 87 51 flagF425 flagU425 flagN425) ∧
      PieceOK holes68 StairPlaceFast.outerPlaceB (W4_ShadowCodecBridge.shadowUnpack0bPostG0 layout425Q1518 87 51 flagF425 flagU425 flagN425) := by
    have h1 := shadowCodec_380_410_425_pieceOK
    refine ⟨hsub_ok _ _ (fun q hq => by
        unfold shadowPack0bPreG0 at hq; unfold W4_ShadowCodecBridge.shadowPack0bPre
        simp only [wires_append, Finset.mem_union] at hq ⊢
        rcases hq with (h | h) | h
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h) h1.2.2.2.2.2.2.1,
      hsub_ok _ _ (fun q hq => by
        unfold W4_ShadowCodecBridge.shadowUnpack0bPostG0 at hq; unfold W4_ShadowCodecBridge.shadowUnpack0bPost
        simp only [wires_append, Finset.mem_union] at hq ⊢
        exact Or.inl hq) h1.2.2.2.2.2.2.2.1⟩
  have hOK_app : ∀ {P Q}, PieceOK holes68 StairPlaceFast.outerPlaceB P → PieceOK holes68 StairPlaceFast.outerPlaceB Q →
      PieceOK holes68 StairPlaceFast.outerPlaceB (P ++ Q) := fun hP hQ =>
    ⟨fun x hx => by rw [wires_append, Finset.mem_union] at hx; rcases hx with h | h; exact hP.1 x h; exact hQ.1 x h,
     fun x hx hh => by rw [wires_append, Finset.mem_union] at hx; rcases hx with h | h; exact hP.2 x h hh; exact hQ.2 x h hh⟩
  have hcg380 := hOK_om _ hscg.1
  have hcg410 := hOK_om _ hscg.2.1
  have hcg425 := hOK_om _ hscg.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    hOK_om _ hsmv.1, hOK_om _ hsmv.2.1, hOK_om _ hsmv.2.2.1,
    hOK_om _ hsmv.2.2.2.1, hOK_om _ hsmv.2.2.2.2.1, hOK_om _ hsmv.2.2.2.2.2,
    phaseBMove132Full_eqB ▸ hph1_ok.1,
    phaseBReturn132Full_eqB ▸ hph1_ok.2,
    hlo_ok, hOK_w _ hsp2.2.1, hOK_w _ hsp2.2.2⟩
  · unfold pack380BodyG0; exact hOK_app (hOK_app (hOK_app h380_sh.1 hpd380) hcg380) (hOK_om _ hsr132.1)
  · unfold unpack380BodyG0; exact hOK_app (hOK_app (hOK_app (hOK_om _ hsr132.2) hcg380) hud380) h380_sh.2
  · unfold pack410BodyG0; exact hOK_app (hOK_app (hOK_app h410_sh.1 hpd410) hcg410) (hOK_om _ hsr102.1)
  · unfold unpack410BodyG0; exact hOK_app (hOK_app (hOK_app (hOK_om _ hsr102.2) hcg410) hud410) h410_sh.2
  · unfold pack425BodyG0; exact hOK_app (hOK_app (hOK_app h425_sh.1 hpd425) hcg425) hrel87.1
  · unfold unpack425BodyG0; exact hOK_app (hOK_app (hOK_app hrel87.2 hcg425) hud425) h425_sh.2


end ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 35510500d3161020) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairPhysicalLayout StairSiteAvoidance StairConcreteAssembly StairPacket
open W4_Q1518_Walk380

open private
  ECDSAAdd.Entrant.StairCodec.xOn
  ECDSAAdd.Entrant.StairCodec.cxTo
  ECDSAAdd.Entrant.StairCodec.eraseEntry
  ECDSAAdd.Entrant.StairCodec.eraseDecoder
  ECDSAAdd.Entrant.StairCodec.packAdder_counts
  ECDSAAdd.Entrant.StairCodec.decoder_pair_cost
  ECDSAAdd.Entrant.StairCodec.eraseDecoder_counts
  ECDSAAdd.Entrant.StairCodec.packFirstStep_counts
  ECDSAAdd.Entrant.StairCodec.packStep_counts_normal
  ECDSAAdd.Entrant.StairCodec.flatMap_uniform_counts
  ECDSAAdd.Entrant.StairCodec.eraseLowHigh_measurements
  from ECDSAAdd.Submission.Entrant.FullLogic

/-- Exact `0 T, 0 M` counts for ALL walk/phase/rail/flag moves + fast `gateSlots` upper bounds for `ContractsA3`! -/
theorem checkpoint_moves_counts_and_slots :
    toffoliCount parkFlags380Walk = 0 ∧ measurementCount parkFlags380Walk = 0 ∧
    toffoliCount unparkFlags380Walk = 0 ∧ measurementCount unparkFlags380Walk = 0 ∧
    toffoliCount phaseBMove132Full = 0 ∧ measurementCount phaseBMove132Full = 0 ∧
    toffoliCount phaseBReturn132Full = 0 ∧ measurementCount phaseBReturn132Full = 0 ∧
    toffoliCount moveF3_380_in = 0 ∧ measurementCount moveF3_380_in = 0 ∧
    toffoliCount moveF3_380_out = 0 ∧ measurementCount moveF3_380_out = 0 ∧
    toffoliCount parkFlags410Seg = 0 ∧ measurementCount parkFlags410Seg = 0 ∧
    toffoliCount unparkFlags410Seg = 0 ∧ measurementCount unparkFlags410Seg = 0 ∧
    toffoliCount move132To102Full = 0 ∧ measurementCount move132To102Full = 0 ∧
    toffoliCount move102To132Full = 0 ∧ measurementCount move102To132Full = 0 ∧
    Challenge.gateSlots lowOrientCutWalk380 ≤ 500 ∧
    Challenge.gateSlots parkFlags380Walk ≤ 100 ∧ Challenge.gateSlots unparkFlags380Walk ≤ 100 ∧
    Challenge.gateSlots phaseBMove132Full ≤ 1000 ∧ Challenge.gateSlots phaseBReturn132Full ≤ 1000 ∧
    Challenge.gateSlots moveF3_380_in ≤ 100 ∧ Challenge.gateSlots moveF3_380_out ≤ 100 ∧
    Challenge.gateSlots lowOrientCut410Seg ≤ 500 ∧
    Challenge.gateSlots parkFlags410Seg ≤ 100 ∧ Challenge.gateSlots unparkFlags410Seg ≤ 100 ∧
    Challenge.gateSlots move132To102Full ≤ 1000 ∧ Challenge.gateSlots move102To132Full ≤ 1000 ∧
    Challenge.gateSlots pack380BodyG0 ≤ 12000 ∧ Challenge.gateSlots unpack380BodyG0 ≤ 12000 ∧
    Challenge.gateSlots pack410BodyG0 ≤ 12000 ∧ Challenge.gateSlots unpack410BodyG0 ≤ 12000 := by
  have hsmall :
      toffoliCount parkFlags380Walk = 0 ∧ measurementCount parkFlags380Walk = 0 ∧
      toffoliCount unparkFlags380Walk = 0 ∧ measurementCount unparkFlags380Walk = 0 ∧
      toffoliCount phaseBMove132FullB = 0 ∧ measurementCount phaseBMove132FullB = 0 ∧
      toffoliCount phaseBReturn132FullB = 0 ∧ measurementCount phaseBReturn132FullB = 0 ∧
      toffoliCount moveF3_380_in = 0 ∧ measurementCount moveF3_380_in = 0 ∧
      toffoliCount moveF3_380_out = 0 ∧ measurementCount moveF3_380_out = 0 ∧
      toffoliCount parkFlags410Seg = 0 ∧ measurementCount parkFlags410Seg = 0 ∧
      toffoliCount unparkFlags410Seg = 0 ∧ measurementCount unparkFlags410Seg = 0 ∧
      toffoliCount move132To102Full = 0 ∧ measurementCount move132To102Full = 0 ∧
      toffoliCount move102To132Full = 0 ∧ measurementCount move102To132Full = 0 ∧
      Challenge.gateSlots lowOrientCutWalk380 ≤ 500 ∧
      Challenge.gateSlots parkFlags380Walk ≤ 100 ∧ Challenge.gateSlots unparkFlags380Walk ≤ 100 ∧
      Challenge.gateSlots phaseBMove132FullB ≤ 1000 ∧ Challenge.gateSlots phaseBReturn132FullB ≤ 1000 ∧
      Challenge.gateSlots moveF3_380_in ≤ 100 ∧ Challenge.gateSlots moveF3_380_out ≤ 100 ∧
      Challenge.gateSlots lowOrientCut410Seg ≤ 500 ∧
      Challenge.gateSlots parkFlags410Seg ≤ 100 ∧ Challenge.gateSlots unparkFlags410Seg ≤ 100 ∧
      Challenge.gateSlots move132To102Full ≤ 1000 ∧ Challenge.gateSlots move102To132Full ≤ 1000 := by
    decide +kernel
  rw [← phaseBMove132Full_eqB, ← phaseBReturn132Full_eqB] at hsmall
  have hgs_cxInto : ∀ c xs, Challenge.gateSlots (StairCodec.cxInto c xs) = xs.length := by
    intro c xs; induction xs with
    | nil => rfl
    | cons _ xs ih =>
      unfold StairCodec.cxInto Challenge.gateSlots at ih ⊢
      simp only [List.map_cons, List.sum_cons, List.length_cons, Challenge.instructionSlots] at ih ⊢; omega
  have hgs_delta_le : ∀ d bits x, (StairCodec.decoderDelta d bits x).length ≤ d.sites.length :=
    fun d bits x => List.length_filter_le _ _
  have hgs_xOn : ∀ xs, Challenge.gateSlots (ECDSAAdd.Entrant.StairCodec.xOn xs) = xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ xs ih =>
      unfold ECDSAAdd.Entrant.StairCodec.xOn Challenge.gateSlots at ih ⊢
      simp only [List.map_cons, List.sum_cons, List.length_cons, Challenge.instructionSlots] at ih ⊢; omega
  have hgs_decInit : ∀ d bits, Challenge.gateSlots (StairCodec.decoderInit d bits) ≤ d.sites.length := fun d bits => by
    unfold StairCodec.decoderInit StairCodec.decoderTrue
    rw [hgs_xOn]; exact List.length_filter_le _ _
  have hgs_packStep : ∀ L B j,
      Challenge.gateSlots (StairCodec.packStep L B j) ≤
        StairCodec.bitWidth B + (StairCodec.lowDecoder L B).sites.length + (StairCodec.highDecoder L B).sites.length + 8 := by
    intro L B j; unfold StairCodec.packStep
    simp only [Challenge.gateSlots_append, hgs_cxInto]
    have h1 : ((List.range (StairCodec.bitWidth B)).filter (fun b => (j + 1).testBit b) |>.map L.A).length ≤ StairCodec.bitWidth B := by
      rw [List.length_map]; exact le_trans (List.length_filter_le _ _) (by rw [List.length_range])
    have h2 := hgs_delta_le (StairCodec.lowDecoder L B) (StairCodec.lowBits L B) ((j + 1) % 2 ^ (StairCodec.bitWidth B / 2))
    have h3 := hgs_delta_le (StairCodec.highDecoder L B) (StairCodec.highBits L B) ((j + 1) / 2 ^ (StairCodec.bitWidth B / 2))
    have h4 : Challenge.gateSlots (if j < B - 2 then [.CX (L.S (B - 2 - j)) (L.D j), .measureX (L.S (B - 2 - j)) [] [.CZ (L.D j) L.z]] else []) ≤ 3 := by
      split_ifs <;> simp [Challenge.gateSlots, Challenge.instructionSlots]
    have h5 : Challenge.gateSlots [.CCX (L.D j) L.z L.t] = 1 := rfl
    have h6 : Challenge.gateSlots [.CX L.t (L.D j)] = 1 := rfl
    have h7 : Challenge.gateSlots [.CX L.t L.z, .measureX L.t [] [.CZ (StairCodec.outAt (StairCodec.highDecoder L B) ((j + 1) / 2 ^ (StairCodec.bitWidth B / 2)) L.z)
        (StairCodec.outAt (StairCodec.lowDecoder L B) ((j + 1) % 2 ^ (StairCodec.bitWidth B / 2)) L.z)]] = 3 := rfl
    omega
  have hgs_packFirstStep : ∀ L B,
      Challenge.gateSlots (StairCodec.packFirstStep L B) ≤
        StairCodec.bitWidth B + (StairCodec.lowDecoder L B).sites.length + (StairCodec.highDecoder L B).sites.length + 8 := by
    intro L B; have hs := hgs_packStep L B (B - 2)
    have he : StairCodec.packStep L B (B - 2) = .CCX (L.D (B - 2)) L.z L.t :: (StairCodec.packStep L B (B - 2)).tail := rfl
    unfold StairCodec.packFirstStep
    rw [he] at hs
    simp only [Challenge.gateSlots, List.map_cons, List.sum_cons, Challenge.instructionSlots] at hs ⊢; omega
  have hgs_unpackTail2 : ∀ L B j,
      Challenge.gateSlots (StairCodec.unpackStep L B j).tail.tail ≤
        StairCodec.bitWidth B + (StairCodec.lowDecoder L B).sites.length + (StairCodec.highDecoder L B).sites.length + 5 := by
    intro L B j
    have heq : (StairCodec.unpackStep L B j).tail.tail =
        (if j < B - 2 then [.CCX (L.D j) L.z (L.S (B - 2 - j)), .CX (L.S (B - 2 - j)) (L.D j)] else []) ++
        [.CX L.t (L.D j)] ++
        StairCodec.cxInto L.t (StairCodec.decoderDelta (StairCodec.lowDecoder L B) (StairCodec.lowBits L B) ((j + 1) % 2 ^ (StairCodec.bitWidth B / 2))) ++
        StairCodec.cxInto L.t (StairCodec.decoderDelta (StairCodec.highDecoder L B) (StairCodec.highBits L B) ((j + 1) / 2 ^ (StairCodec.bitWidth B / 2))) ++
        StairCodec.cxInto L.t ((List.range (StairCodec.bitWidth B)).filter (fun b => (j + 1).testBit b) |>.map L.A) ++
        [.measureX L.t [] [.CZ (L.D j) L.z]] := rfl
    rw [heq]; simp only [Challenge.gateSlots_append, hgs_cxInto]
    have h1 : ((List.range (StairCodec.bitWidth B)).filter (fun b => (j + 1).testBit b) |>.map L.A).length ≤ StairCodec.bitWidth B := by
      rw [List.length_map]; exact le_trans (List.length_filter_le _ _) (by rw [List.length_range])
    have h2 := hgs_delta_le (StairCodec.lowDecoder L B) (StairCodec.lowBits L B) ((j + 1) % 2 ^ (StairCodec.bitWidth B / 2))
    have h3 := hgs_delta_le (StairCodec.highDecoder L B) (StairCodec.highBits L B) ((j + 1) / 2 ^ (StairCodec.bitWidth B / 2))
    have h4 : Challenge.gateSlots (if j < B - 2 then [.CCX (L.D j) L.z (L.S (B - 2 - j)), .CX (L.S (B - 2 - j)) (L.D j)] else []) ≤ 2 := by
      split_ifs <;> simp [Challenge.gateSlots, Challenge.instructionSlots]
    have h6 : Challenge.gateSlots [.CX L.t (L.D j)] = 1 := rfl
    have h7 : Challenge.gateSlots [.measureX L.t [] [.CZ (L.D j) L.z]] = 2 := rfl
    omega
  have hgs_unpackStepOpt : ∀ L B j,
      Challenge.gateSlots (unpackStepOpt L B j) ≤
        StairCodec.bitWidth B + (StairCodec.lowDecoder L B).sites.length + (StairCodec.highDecoder L B).sites.length + 9 := by
    intro L B j; unfold unpackStepOpt
    have hfr : Challenge.gateSlots (StairCodec.unpackCutFront L B j (W4_ShadowCodec.findCutKind B j)) ≤ 3 := by
      have hkind_le : W4_ShadowCodec.findCutKind B j ≤ 6 := by
        unfold W4_ShadowCodec.findCutKind; split_ifs <;> omega
      generalize W4_ShadowCodec.findCutKind B j = kind at hkind_le
      interval_cases kind <;> simp [StairCodec.unpackCutFront, Challenge.gateSlots, Challenge.instructionSlots]
    have hht : (StairCodec.unpackStep L B j).tail = .CX L.t L.z :: (StairCodec.unpackStep L B j).tail.tail := rfl
    have ht2 := hgs_unpackTail2 L B j
    rw [Challenge.gateSlots_append, hht]
    have hcons : Challenge.gateSlots (.CX L.t L.z :: (StairCodec.unpackStep L B j).tail.tail) =
        1 + Challenge.gateSlots (StairCodec.unpackStep L B j).tail.tail := rfl
    rw [hcons]; omega
  have hgs_unpackLastStep : ∀ L B,
      Challenge.gateSlots (StairCodec.unpackLastStep L B) ≤
        StairCodec.bitWidth B + (StairCodec.lowDecoder L B).sites.length + (StairCodec.highDecoder L B).sites.length + 8 := by
    intro L B
    have heq : StairCodec.unpackLastStep L B = [.CX L.z L.t, .X L.t, .CX L.t L.z] ++ (StairCodec.unpackStep L B (B - 2)).tail.tail := rfl
    have ht2 := hgs_unpackTail2 L B (B - 2)
    rw [heq, Challenge.gateSlots_append]
    have h2 : Challenge.gateSlots [.CX L.z L.t, .X L.t, .CX L.t L.z] = 3 := rfl
    rw [h2]; omega
  have hpackDec : ∀ L B, (L = codecLayout380 ∧ B = 132) ∨ (L = codecLayout410 ∧ B = 102) →
      Challenge.gateSlots (packDec L B) ≤ 10000 := by
    rintro L B (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have hp :
          StairCodec.bitWidth 132 = 8 ∧
          (StairCodec.lowDecoder codecLayout380 132).sites.length ≤ 29 ∧
          (StairCodec.highDecoder codecLayout380 132).sites.length ≤ 29 ∧
          Challenge.gateSlots (StairCodec.PackA.eraseDecoderA (StairCodec.highDecoder codecLayout380 132) ++
            StairCodec.PackA.eraseDecoderA (StairCodec.lowDecoder codecLayout380 132)) ≤ 220 := by
        decide +kernel
      have hst := gateSlots_flatMap_le (List.range (132 - 2)).reverse (StairCodec.packStep codecLayout380 132) 74 (fun j _ => by
        have := hgs_packStep codecLayout380 132 j; omega)
      have hfs := hgs_packFirstStep codecLayout380 132
      have hdi1 := hgs_decInit (StairCodec.lowDecoder codecLayout380 132) (StairCodec.lowBits codecLayout380 132)
      have hdi2 := hgs_decInit (StairCodec.highDecoder codecLayout380 132) (StairCodec.highBits codecLayout380 132)
      have hxz : Challenge.gateSlots [.X codecLayout380.z] = 1 := rfl
      have hmz : Challenge.gateSlots [.measureX codecLayout380.z [] [.CZ (StairCodec.outAt (StairCodec.highDecoder codecLayout380 132) 0 codecLayout380.z)
          (StairCodec.outAt (StairCodec.lowDecoder codecLayout380 132) 0 codecLayout380.z)]] = 2 := rfl
      simp only [List.length_reverse, List.length_range] at hst
      unfold packDec; simp only [Challenge.gateSlots_append] at hp ⊢; omega
    · have hp :
          StairCodec.bitWidth 102 = 7 ∧
          (StairCodec.lowDecoder codecLayout410 102).sites.length ≤ 13 ∧
          (StairCodec.highDecoder codecLayout410 102).sites.length ≤ 29 ∧
          Challenge.gateSlots (StairCodec.PackA.eraseDecoderA (StairCodec.highDecoder codecLayout410 102) ++
            StairCodec.PackA.eraseDecoderA (StairCodec.lowDecoder codecLayout410 102)) ≤ 220 := by
        decide +kernel
      have hst := gateSlots_flatMap_le (List.range (102 - 2)).reverse (StairCodec.packStep codecLayout410 102) 57 (fun j _ => by
        have := hgs_packStep codecLayout410 102 j; omega)
      have hfs := hgs_packFirstStep codecLayout410 102
      have hdi1 := hgs_decInit (StairCodec.lowDecoder codecLayout410 102) (StairCodec.lowBits codecLayout410 102)
      have hdi2 := hgs_decInit (StairCodec.highDecoder codecLayout410 102) (StairCodec.highBits codecLayout410 102)
      have hxz : Challenge.gateSlots [.X codecLayout410.z] = 1 := rfl
      have hmz : Challenge.gateSlots [.measureX codecLayout410.z [] [.CZ (StairCodec.outAt (StairCodec.highDecoder codecLayout410 102) 0 codecLayout410.z)
          (StairCodec.outAt (StairCodec.lowDecoder codecLayout410 102) 0 codecLayout410.z)]] = 2 := rfl
      simp only [List.length_reverse, List.length_range] at hst
      unfold packDec; simp only [Challenge.gateSlots_append] at hp ⊢; omega
  have hunpackDec : ∀ L B, (L = codecLayout380 ∧ B = 132) ∨ (L = codecLayout410 ∧ B = 102) →
      Challenge.gateSlots (unpackDecOpt L B) ≤ 10150 := by
    rintro L B (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · have hp :
          StairCodec.bitWidth 132 = 8 ∧
          (StairCodec.lowDecoder codecLayout380 132).sites.length ≤ 29 ∧
          (StairCodec.highDecoder codecLayout380 132).sites.length ≤ 29 ∧
          Challenge.gateSlots ((StairCodec.lowDecoder codecLayout380 132).program ++ StairCodec.highProgram codecLayout380 132 ++
            [.CCX (StairCodec.outAt (StairCodec.highDecoder codecLayout380 132) 0 codecLayout380.z)
              (StairCodec.outAt (StairCodec.lowDecoder codecLayout380 132) 0 codecLayout380.z) codecLayout380.z]) ≤ 220 := by
        decide +kernel
      have hst := gateSlots_flatMap_le (List.range (132 - 2)) (unpackStepOpt codecLayout380 132) 75 (fun j _ => by
        have := hgs_unpackStepOpt codecLayout380 132 j; omega)
      have hls := hgs_unpackLastStep codecLayout380 132
      have hdi1 := hgs_decInit (StairCodec.lowDecoder codecLayout380 132) (StairCodec.lowBits codecLayout380 132)
      have hdi2 := hgs_decInit (StairCodec.highDecoder codecLayout380 132) (StairCodec.highBits codecLayout380 132)
      have hxz : Challenge.gateSlots [.X codecLayout380.z] = 1 := rfl
      simp only [List.length_range] at hst
      unfold unpackDecOpt unpackDecOptWithHigh unpackSweepPrefixOptWithHigh unpackCleanupNoX
      simp only [Challenge.gateSlots_append] at hp ⊢; omega
    · have hp :
          StairCodec.bitWidth 102 = 7 ∧
          (StairCodec.lowDecoder codecLayout410 102).sites.length ≤ 13 ∧
          (StairCodec.highDecoder codecLayout410 102).sites.length ≤ 29 ∧
          Challenge.gateSlots ((StairCodec.lowDecoder codecLayout410 102).program ++ StairCodec.highProgram codecLayout410 102 ++
            [.CCX (StairCodec.outAt (StairCodec.highDecoder codecLayout410 102) 0 codecLayout410.z)
              (StairCodec.outAt (StairCodec.lowDecoder codecLayout410 102) 0 codecLayout410.z) codecLayout410.z]) ≤ 220 := by
        decide +kernel
      have hst := gateSlots_flatMap_le (List.range (102 - 2)) (unpackStepOpt codecLayout410 102) 58 (fun j _ => by
        have := hgs_unpackStepOpt codecLayout410 102 j; omega)
      have hls := hgs_unpackLastStep codecLayout410 102
      have hdi1 := hgs_decInit (StairCodec.lowDecoder codecLayout410 102) (StairCodec.lowBits codecLayout410 102)
      have hdi2 := hgs_decInit (StairCodec.highDecoder codecLayout410 102) (StairCodec.highBits codecLayout410 102)
      have hxz : Challenge.gateSlots [.X codecLayout410.z] = 1 := rfl
      simp only [List.length_range] at hst
      unfold unpackDecOpt unpackDecOptWithHigh unpackSweepPrefixOptWithHigh unpackCleanupNoX
      simp only [Challenge.gateSlots_append] at hp ⊢; omega
  have hgs_xOnL : ∀ xs, Challenge.gateSlots (W4_ShadowCodec.xOnL xs) = xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ xs ih =>
      unfold W4_ShadowCodec.xOnL Challenge.gateSlots at ih ⊢
      simp only [List.map_cons, List.sum_cons, List.length_cons, Challenge.instructionSlots] at ih ⊢; omega
  have hgs_cxIntoL : ∀ c xs, Challenge.gateSlots (W4_ShadowCodec.cxIntoL c xs) = xs.length := by
    intro c xs; induction xs with
    | nil => rfl
    | cons _ xs ih =>
      unfold W4_ShadowCodec.cxIntoL Challenge.gateSlots at ih ⊢
      simp only [List.map_cons, List.sum_cons, List.length_cons, Challenge.instructionSlots] at ih ⊢; omega
  have hgs_inc : ∀ ys cs cin, Challenge.gateSlots (W4_ShadowCodec.incChain ys cs cin) ≤ 4 * ys.length := by
    intro ys; induction ys with
    | nil => intros; simp [W4_ShadowCodec.incChain, Challenge.gateSlots]
    | cons y ys ih =>
      intro cs cin
      cases ys with
      | nil => simp [W4_ShadowCodec.incChain, Challenge.gateSlots, Challenge.instructionSlots]
      | cons y' ys' =>
        cases cs with
        | nil => simp [W4_ShadowCodec.incChain, Challenge.gateSlots]
        | cons c cs' =>
          simp only [W4_ShadowCodec.incChain, Challenge.gateSlots_append]
          have h1 := ih cs' c
          have h2 : Challenge.gateSlots [.CCX y cin c] = 1 := rfl
          have h3 : Challenge.gateSlots [.measureX c [] [.CZ y cin], .CX cin y] = 3 := rfl
          simp only [List.length_cons] at h1 ⊢; omega
  have hgs_ladder : ∀ (S D C : Nat → Wire) (j n : Nat) (prev : Wire) (peak : Wire → Program) (kP : Nat),
      (∀ w, Challenge.gateSlots (peak w) ≤ kP) →
      Challenge.gateSlots (W4_ShadowCodec.addLadderWithPeak S D C j n prev peak) ≤ 9 * n + kP := by
    intro S D C j n; induction n generalizing j with
    | zero => intro prev peak kP hkP; simpa [W4_ShadowCodec.addLadderWithPeak] using hkP prev
    | succ n ih =>
      intro prev peak kP hkP
      simp only [W4_ShadowCodec.addLadderWithPeak, Challenge.gateSlots_append]
      have h1 := ih (j + 1) (C j) peak kP hkP
      have h2 : Challenge.gateSlots [.CX prev (S j), .CX prev (D j), .CCX (S j) (D j) (C j), .CX prev (C j)] = 4 := rfl
      have h3 : Challenge.gateSlots [.CX prev (C j), .measureX (C j) [] [.CZ (S j) (D j)], .CX prev (D j), .CX (D j) (S j)] = 5 := rfl
      omega
  have hgs_rhP : ∀ (S D : Nat → Wire) (f4 : Wire) (j n : Nat),
      Challenge.gateSlots (W4_ShadowCodec.routeHiLoopPack S D f4 j n) = 2 * n := by
    intro S D f4 j n; induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      simp only [W4_ShadowCodec.routeHiLoopPack, Challenge.gateSlots_append, ih (j + 1)]
      change 2 + 2 * n = 2 * (n + 1); omega
  have hgs_rhU : ∀ (S D : Nat → Wire) (f4 : Wire) (j n : Nat),
      Challenge.gateSlots (W4_ShadowCodec.routeHiLoopUnpack S D f4 j n) = 3 * n := by
    intro S D f4 j n; induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      simp only [W4_ShadowCodec.routeHiLoopUnpack, Challenge.gateSlots_append, ih (j + 1)]
      change 3 + 3 * n = 3 * (n + 1); omega
  have hgs_and : ∀ (xs anc : List Wire) (cur : Wire) (peak : Wire → Program) (kP : Nat),
      (∀ w, Challenge.gateSlots (peak w) ≤ kP) →
      Challenge.gateSlots (W4_ShadowCodecBridge.andChainWithPeak xs anc cur peak) ≤ 3 * xs.length + kP := by
    intro xs; induction xs with
    | nil => intro _ cur peak kP hkP; simpa [W4_ShadowCodecBridge.andChainWithPeak] using hkP cur
    | cons x xs ih =>
      intro anc cur peak kP hkP; cases anc with
      | nil => simp [W4_ShadowCodecBridge.andChainWithPeak, Challenge.gateSlots]
      | cons a as =>
        simp only [W4_ShadowCodecBridge.andChainWithPeak, Challenge.gateSlots_append, List.length_cons]
        have h1 := ih as a peak kP hkP
        have h2 : Challenge.gateSlots [.CCX cur x a] = 1 := rfl
        have h3 : Challenge.gateSlots [.measureX a [] [.CZ cur x]] = 2 := rfl
        omega
  have hgs_lowP : ∀ (L : W4_ShadowCodec.Layout) (B m : Nat) (sgn : Wire),
      Challenge.gateSlots (W4_ShadowCodec.lowPackSubDec L B m sgn) ≤ 12 * (m + 2) + 6 * (B - m - 2) + 1 := by
    intro L B m sgn; unfold W4_ShadowCodec.lowPackSubDec
    simp only [Challenge.gateSlots_append, hgs_cxIntoL, hgs_xOnL, W4_ShadowCodec.reg_length]
    have h1 := hgs_ladder L.S L.D L.C 0 (m + 2) sgn
      (fun cin => W4_ShadowCodec.decChain (W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 2))
        (W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3)) cin)
      (6 * (B - m - 2)) (fun cin => by
      unfold W4_ShadowCodec.decChain
      simp only [Challenge.gateSlots_append, hgs_xOnL, W4_ShadowCodec.railSegment_length]
      have hi := hgs_inc (W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 2))
        (W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3)) cin
      simp only [W4_ShadowCodec.railSegment_length] at hi; omega)
    have h2 : Challenge.gateSlots [.X (L.S 0)] = 1 := rfl
    omega
  have hgs_lowU : ∀ (L : W4_ShadowCodec.Layout) (B m : Nat) (sgn : Wire),
      Challenge.gateSlots (W4_ShadowCodec.lowUnpackAddInc L B m sgn) ≤ 10 * (m + 2) + 4 * (B - m - 2) + 1 := by
    intro L B m sgn; unfold W4_ShadowCodec.lowUnpackAddInc
    simp only [Challenge.gateSlots_append, hgs_cxIntoL, W4_ShadowCodec.reg_length]
    have h1 := hgs_ladder L.S L.D L.C 0 (m + 2) sgn
      (fun cin => W4_ShadowCodec.incChain (W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 2))
        (W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3)) cin)
      (4 * (B - m - 2)) (fun cin => by
      have hi := hgs_inc (W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 2))
        (W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3)) cin
      simp only [W4_ShadowCodec.railSegment_length] at hi; exact hi)
    have h2 : Challenge.gateSlots [.X (L.S 0)] = 1 := rfl
    omega
  have hgs_adapt : ∀ (L : W4_ShadowCodec.Layout) (B m : Nat) (f3 f4 sgn : Wire),
      Challenge.gateSlots (W4_ShadowCodecBridge.adapt0b L B m f3 f4 sgn) ≤ 5 * (B - m - 2) + 25 := by
    intro L B m f3 f4 sgn; unfold W4_ShadowCodecBridge.adapt0b
    cases hseg : W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 2) with
    | nil => simp [W4_ShadowCodecBridge.norWithPeak, Challenge.gateSlots]
    | cons x xs =>
      have hlen : xs.length + 1 = B - m - 2 := by
        have := congrArg List.length hseg; simp only [W4_ShadowCodec.railSegment_length, List.length_cons] at this; exact this.symm
      unfold W4_ShadowCodecBridge.norWithPeak
      simp only [Challenge.gateSlots_append, hgs_xOnL, List.length_cons]
      have hpk : ∀ w, Challenge.gateSlots (W4_ShadowCodecBridge.adapt0bPeak L m f3 f4 sgn w) ≤ 25 := fun w => by
        unfold W4_ShadowCodecBridge.adapt0bPeak; simp [Challenge.gateSlots, Challenge.instructionSlots]
      have ha := hgs_and xs (W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3)) x _ 25 hpk
      omega
  have hgs_sh380P : Challenge.gateSlots (shadowPackPreG0 layout380Aligned 132 73 flagU380 flagN380) ≤ 1400 := by
    unfold shadowPackPreG0 W4_ShadowCodec.routeHiPack
    simp only [Challenge.gateSlots_append, hgs_rhP]
    have h1 := hgs_lowP layout380Aligned 132 73 flagN380
    have h2 : Challenge.gateSlots [.X flagU380] = 1 := rfl
    have h3 : Challenge.gateSlots [.X flagU380, .CX flagN380 (layout380Aligned.D (132 - 1)), .CX (layout380Aligned.D (132 - 1)) flagN380] = 3 := rfl
    omega
  have hgs_sh380U : Challenge.gateSlots (W4_ShadowCodecBridge.shadowUnpackPostG0 layout380Aligned 132 73 flagU380 flagN380) ≤ 1400 := by
    unfold W4_ShadowCodecBridge.shadowUnpackPostG0 W4_ShadowCodec.routeHiUnpack
    simp only [Challenge.gateSlots_append, hgs_rhU]
    have h1 := hgs_lowU layout380Aligned 132 73 flagN380
    have h2 : Challenge.gateSlots [.CX (layout380Aligned.D (132 - 1)) flagN380, .CX flagN380 (layout380Aligned.D (132 - 1)), .X flagU380] = 3 := rfl
    have h3 : Challenge.gateSlots [.X flagU380] = 1 := rfl
    omega
  have hgs_sh410P : Challenge.gateSlots (shadowPack0bPreG0 layout410Aligned 102 58 flagF410 flagU410 flagN410) ≤ 1400 := by
    unfold shadowPack0bPreG0 W4_ShadowCodec.routeHiPack
    simp only [Challenge.gateSlots_append, hgs_rhP]
    have h0 := hgs_adapt layout410Aligned 102 58 flagF410 flagU410 flagN410
    have h1 := hgs_lowP layout410Aligned 102 58 flagN410
    have h2 : Challenge.gateSlots [.X flagU410] = 1 := rfl
    have h3 : Challenge.gateSlots [.X flagU410, .CX flagN410 (layout410Aligned.D (102 - 1)), .CX (layout410Aligned.D (102 - 1)) flagN410] = 3 := rfl
    omega
  have hgs_sh410U : Challenge.gateSlots (W4_ShadowCodecBridge.shadowUnpack0bPostG0 layout410Aligned 102 58 flagF410 flagU410 flagN410) ≤ 1400 := by
    unfold W4_ShadowCodecBridge.shadowUnpack0bPostG0 W4_ShadowCodec.routeHiUnpack
    simp only [Challenge.gateSlots_append, hgs_rhU]
    have h0 := hgs_adapt layout410Aligned 102 58 flagF410 flagU410 flagN410
    have h1 := hgs_lowU layout410Aligned 102 58 flagN410
    have h2 : Challenge.gateSlots [.CX (layout410Aligned.D (102 - 1)) flagN410, .CX flagN410 (layout410Aligned.D (102 - 1)), .X flagU410] = 3 := rfl
    have h3 : Challenge.gateSlots [.X flagU410] = 1 := rfl
    omega
  have hrest :
      Challenge.gateSlots (W4_ShadowCodec.constGeToggle layout380Aligned 132 73 flagF380 flagU380) ≤ 100 ∧
      Challenge.gateSlots relocate132 ≤ 300 ∧ Challenge.gateSlots unrelocate132 ≤ 300 ∧
      Challenge.gateSlots (W4_ShadowCodecBridge.constGeUncond layout410Aligned 102 58 flagU410) ≤ 100 ∧
      Challenge.gateSlots relocate102 ≤ 300 ∧ Challenge.gateSlots unrelocate102 ≤ 300 := by
    decide +kernel
  have h380p : Challenge.gateSlots pack380BodyG0 ≤ 12000 := by
    unfold pack380BodyG0; simp only [Challenge.gateSlots_append]
    have := hpackDec _ _ (Or.inl ⟨rfl, rfl⟩); omega
  have h380u : Challenge.gateSlots unpack380BodyG0 ≤ 12000 := by
    unfold unpack380BodyG0; simp only [Challenge.gateSlots_append]
    have := hunpackDec _ _ (Or.inl ⟨rfl, rfl⟩); omega
  have h410p : Challenge.gateSlots pack410BodyG0 ≤ 12000 := by
    unfold pack410BodyG0; simp only [Challenge.gateSlots_append]
    have := hpackDec _ _ (Or.inr ⟨rfl, rfl⟩); omega
  have h410u : Challenge.gateSlots unpack410BodyG0 ≤ 12000 := by
    unfold unpack410BodyG0; simp only [Challenge.gateSlots_append]
    have := hunpackDec _ _ (Or.inr ⟨rfl, rfl⟩); omega
  exact ⟨hsmall.1, hsmall.2.1, hsmall.2.2.1, hsmall.2.2.2.1, hsmall.2.2.2.2.1, hsmall.2.2.2.2.2.1,
    hsmall.2.2.2.2.2.2.1, hsmall.2.2.2.2.2.2.2.1, hsmall.2.2.2.2.2.2.2.2.1, hsmall.2.2.2.2.2.2.2.2.2.1,
    hsmall.2.2.2.2.2.2.2.2.2.2.1, hsmall.2.2.2.2.2.2.2.2.2.2.2.1, hsmall.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hsmall.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsmall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsmall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hsmall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsmall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hsmall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsmall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hsmall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsmall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hsmall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsmall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hsmall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsmall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hsmall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsmall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hsmall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsmall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hsmall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsmall.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    h380p, h380u, h410p, h410u⟩

end ECDSAAdd.Entrant.W4_Q1518_ShadowBridge
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src df42b52f0c675dd3) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_LoanDefs
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open BalancedCircuit StairLoan StairPhysicalLayout StairSiteAvoidance StairCertificate
open W4_Q1518_Walk380

open private
  ECDSAAdd.Entrant.FoldLoanTop.lower
  ECDSAAdd.Entrant.FoldLoanTop.small
  ECDSAAdd.Entrant.FoldLoanTop.levels
  ECDSAAdd.Entrant.FoldLoanTop.last
  ECDSAAdd.Entrant.FoldLoanTop.bits
  ECDSAAdd.Entrant.FoldLoanTop.shape
  ECDSAAdd.Entrant.FoldLoanTop.size
  ECDSAAdd.Entrant.FoldLoanTop.fix
  ECDSAAdd.Entrant.FoldLoanTop.tile
  ECDSAAdd.Entrant.FoldLoanTop.distinct
  ECDSAAdd.Entrant.FoldLoanTop.separate
  ECDSAAdd.Entrant.LiteralTop.lowerSize
  ECDSAAdd.Entrant.LiteralTop.fixHost
  ECDSAAdd.Entrant.LiteralTop.lowerClear
  ECDSAAdd.Entrant.LiteralTop.parts_clear
  ECDSAAdd.Entrant.LiteralTop.tiles
  ECDSAAdd.Entrant.LiteralTop.wire
  ECDSAAdd.Entrant.LiteralTop.wire_inj
  ECDSAAdd.Entrant.LiteralTop.levelShape
  ECDSAAdd.Entrant.LiteralTop.highShape
  ECDSAAdd.Entrant.LiteralTop.nodup
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.byteLive_mem
  ECDSAAdd.Entrant.OddFullPass.P1LifeLoan.compareLoan_wires_symm
  ECDSAAdd.Entrant.OddFullPass.P1LifeLoan.shortConstAddLoan_tail_slots_le
  from ECDSAAdd.Submission.Entrant.OddField

theorem piExt24_spares :
    ∀ j : Fin 102,
      piExt24 j.val (w0Ext24 j.val) = Placement5.spare0 ∧
      piExt24 j.val (w1Ext24 j.val) = Placement5.spare1 ∧
      515 ≤ w1Ext24 j.val ∧ w1Ext24 j.val ≤ 718 ∧ (w1Ext24 j.val < 690 ∨ 714 ≤ w1Ext24 j.val) := by
  have hchk : (List.range 102).all (fun j =>
      (piExt24B j (w0Ext24 j) == Placement5.spare0) &&
      (piExt24B j (w1Ext24 j) == Placement5.spare1) &&
      decide (515 ≤ w1Ext24 j) && decide (w1Ext24 j ≤ 718) &&
      (decide (w1Ext24 j < 690) || decide (714 ≤ w1Ext24 j))) = true := by
    decide +kernel
  intro j
  have h := List.all_eq_true.mp hchk j.val (List.mem_range.mpr j.isLt)
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rw [piExt24_eqB, piExt24_eqB]
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

end ECDSAAdd.Entrant.W4_Q1518_LoanDefs
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 3f41fe76fd4086ff) =====
section
-- ===== recut (n1): moved from Q18A (3 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_LoanDefs
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open BalancedCircuit StairLoan StairPhysicalLayout StairSiteAvoidance StairCertificate
open W4_Q1518_Walk380

open private
  ECDSAAdd.Entrant.FoldLoanTop.lower
  ECDSAAdd.Entrant.FoldLoanTop.small
  ECDSAAdd.Entrant.FoldLoanTop.levels
  ECDSAAdd.Entrant.FoldLoanTop.last
  ECDSAAdd.Entrant.FoldLoanTop.bits
  ECDSAAdd.Entrant.FoldLoanTop.shape
  ECDSAAdd.Entrant.FoldLoanTop.size
  ECDSAAdd.Entrant.FoldLoanTop.fix
  ECDSAAdd.Entrant.FoldLoanTop.tile
  ECDSAAdd.Entrant.FoldLoanTop.distinct
  ECDSAAdd.Entrant.FoldLoanTop.separate
  ECDSAAdd.Entrant.LiteralTop.lowerSize
  ECDSAAdd.Entrant.LiteralTop.fixHost
  ECDSAAdd.Entrant.LiteralTop.lowerClear
  ECDSAAdd.Entrant.LiteralTop.parts_clear
  ECDSAAdd.Entrant.LiteralTop.tiles
  ECDSAAdd.Entrant.LiteralTop.wire
  ECDSAAdd.Entrant.LiteralTop.wire_inj
  ECDSAAdd.Entrant.LiteralTop.levelShape
  ECDSAAdd.Entrant.LiteralTop.highShape
  ECDSAAdd.Entrant.LiteralTop.nodup
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.byteLive_mem
  ECDSAAdd.Entrant.OddFullPass.P1LifeLoan.compareLoan_wires_symm
  ECDSAAdd.Entrant.OddFullPass.P1LifeLoan.shortConstAddLoan_tail_slots_le
  from ECDSAAdd.Submission.Entrant.OddField

theorem piExt24_0InvB_H_workRegion_chk :
    (List.range 204).all (fun t =>
      decide (515 ≤ piExt24_0InvB (Placement5.H t)) &&
      decide (piExt24_0InvB (Placement5.H t) ≤ 718)) = true := by
  decide +kernel

/-- `piExt24 j` fixes every wire outside `Placement5.zeroRegion`. -/
theorem piExt24_outside (j q : Nat) (hj : j < 102) (hq : ¬Placement5.zeroRegion q) :
    piExt24 j q = q := by
  have nh (k : Nat) (hk : k < 204) : q ≠ Placement5.H k := fun e => hq (Or.inr (e ▸ Placement5.H_region k hk))
  have hpi0 : Placement5.pi0 q = q := Placement5.pi0_outside q hq
  have hsw24 : swap24H q = q := by
    have hmem : ∀ p ∈ swap24HPairs, q ≠ p.1 ∧ q ≠ p.2 := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have hi' := List.mem_range.mp hi
      exact ⟨nh (30 + i) (by omega), nh (175 + i) (by omega)⟩
    have hfix : ∀ (ps : List (Nat × Nat)), (∀ p ∈ ps, q ≠ p.1 ∧ q ≠ p.2) → swapPerm ps q = q := by
      intro ps hps
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        rcases p with ⟨a, b⟩
        have h1 := hps (a, b) List.mem_cons_self
        have h2 := ih (fun r hr => hps r (List.mem_cons_of_mem _ hr))
        simp only [swapPerm, Equiv.trans_apply, h2, Equiv.swap_apply_of_ne_of_ne h1.1 h1.2]
    exact hfix swap24HPairs hmem
  have hpiExt0 : piExt24_0 q = q := by
    simp only [piExt24_0, Equiv.trans_apply, hpi0, hsw24]
  have hA : ∀ k < 102, piExt24A k q = q := by
    intro k hk
    have hw_in : ∀ m < 204, Placement5.workRegion (piExt24_0.symm (Placement5.H m)) := by
      intro m hm
      have h := List.all_eq_true.mp piExt24_0InvB_H_workRegion_chk m (List.mem_range.mpr hm)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [piExt24_0_symm_eqB]
      exact h
    have hne0 : q ≠ piExt24_0.symm (Placement5.H (2 * k)) := fun e => hq (Or.inl (e ▸ hw_in (2 * k) (by omega)))
    have hne1 : q ≠ piExt24_0.symm (Placement5.H (2 * k + 1)) := fun e => hq (Or.inl (e ▸ hw_in (2 * k + 1) (by omega)))
    simp only [piExt24A, Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne hne0 (nh (2 * k) (by omega)),
      Equiv.swap_apply_of_ne_of_ne hne1 (nh (2 * k + 1) (by omega)),
      Equiv.swap_apply_of_ne_of_ne (nh (2 * k) (by omega)) (nh 202 (by decide)),
      Equiv.swap_apply_of_ne_of_ne (nh (2 * k + 1) (by omega)) (nh 203 (by decide)),
      hpiExt0]
  unfold piExt24
  split_ifs
  · simp only [Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne (nh (2 * j) (by omega)) (nh 0 (by decide)),
      Equiv.swap_apply_of_ne_of_ne (nh (2 * j + 1) (by omega)) (nh 1 (by decide)),
      hA 0 (by decide)]
  · exact hA j hj

/-- `rawPiExt24 k` fixes every wire outside `Placement5.zeroRegion` (W3: `rawPiExt_outside`). -/
theorem rawPiExt24_outside (k q : Nat) (hk : k < 102) (hq : ¬Placement5.zeroRegion q) :
    rawPiExt24 k q = q := by
  have hw_zr : Placement5.zeroRegion (Placement5.W (2 * k + 1)) :=
    Or.inl (Placement5.W_bound (2 * k + 1) (by omega))
  have hsp := piExt24_spares ⟨k, hk⟩
  have hw1_zr : Placement5.zeroRegion (w1Ext24 k) :=
    Or.inl (show 515 ≤ w1Ext24 k ∧ w1Ext24 k ≤ 718 from ⟨hsp.2.2.1, hsp.2.2.2.1⟩)
  have h1 : q ≠ Placement5.W (2 * k + 1) := fun h => hq (h ▸ hw_zr)
  have h2 : q ≠ w1Ext24 k := fun h => hq (h ▸ hw1_zr)
  simp only [rawPiExt24, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  exact piExt24_outside k q hk hq

end ECDSAAdd.Entrant.W4_Q1518_LoanDefs
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 19a490236d5f3306) =====
section
-- ===== recut (n1): moved from Q18A (9 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_LoanDefs
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open BalancedCircuit StairLoan StairPhysicalLayout StairSiteAvoidance StairCertificate
open W4_Q1518_Walk380

open private
  ECDSAAdd.Entrant.FoldLoanTop.lower
  ECDSAAdd.Entrant.FoldLoanTop.small
  ECDSAAdd.Entrant.FoldLoanTop.levels
  ECDSAAdd.Entrant.FoldLoanTop.last
  ECDSAAdd.Entrant.FoldLoanTop.bits
  ECDSAAdd.Entrant.FoldLoanTop.shape
  ECDSAAdd.Entrant.FoldLoanTop.size
  ECDSAAdd.Entrant.FoldLoanTop.fix
  ECDSAAdd.Entrant.FoldLoanTop.tile
  ECDSAAdd.Entrant.FoldLoanTop.distinct
  ECDSAAdd.Entrant.FoldLoanTop.separate
  ECDSAAdd.Entrant.LiteralTop.lowerSize
  ECDSAAdd.Entrant.LiteralTop.fixHost
  ECDSAAdd.Entrant.LiteralTop.lowerClear
  ECDSAAdd.Entrant.LiteralTop.parts_clear
  ECDSAAdd.Entrant.LiteralTop.tiles
  ECDSAAdd.Entrant.LiteralTop.wire
  ECDSAAdd.Entrant.LiteralTop.wire_inj
  ECDSAAdd.Entrant.LiteralTop.levelShape
  ECDSAAdd.Entrant.LiteralTop.highShape
  ECDSAAdd.Entrant.LiteralTop.nodup
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.byteLive_mem
  ECDSAAdd.Entrant.OddFullPass.P1LifeLoan.compareLoan_wires_symm
  ECDSAAdd.Entrant.OddFullPass.P1LifeLoan.shortConstAddLoan_tail_slots_le
  from ECDSAAdd.Submission.Entrant.OddField

/-- Extended `halfWindow`, `cell`, `basePacket`, `packet`, `groups`, `hostedGroup` for `Q = 1,518`. -/
def halfWindowExt24 (divide : Bool) (d j active hole : Nat) : Program :=
  ControlLoan1589.loanWindow (Rolling1588.g j active) (base 2409) (packetCarryExt24 j)
    (renameProgram (Equiv.swap (base 719) (Rolling1588.s j hole)) (half760OddLoan24 d divide))

def cellExt24 (divide : Bool) (d j active hole : Nat) : Program :=
  if divide then
    halfWindowExt24 true d j active hole ++
      SW.selW (Rolling1588.s j active) (base 2409) FrontierSW1591.swapBody
  else
    SW.selW (Rolling1588.s j active) (base 2409) FrontierSW1591.swapBody ++
      halfWindowExt24 false d j active hole

def basePacketExt24 (divide : Bool) (d j : Nat) : Program :=
  Rolling1588.onPacket j (Rolling1588.dp ++ ParityCodec5New.untwist) ++
    (if divide then
      cellExt24 true d j 3 2 ++ cellExt24 true d j 4 2 ++
      Rolling1588.onPacket j Rolling1588.bridge7 ++
      cellExt24 true d j 4 2 ++ cellExt24 true d j 3 2 ++
      Rolling1588.onPacket j Rolling1588.bridge5 ++ cellExt24 true d j 4 2
    else
      cellExt24 false d j 4 2 ++ Rolling1588.onPacket j Rolling1588.bridge5 ++
      cellExt24 false d j 3 2 ++ cellExt24 false d j 4 2 ++
      Rolling1588.onPacket j Rolling1588.bridge7inv ++
      cellExt24 false d j 4 2 ++ cellExt24 false d j 3 2) ++
    Rolling1588.onPacket j (ParityCodec5New.twist ++ Rolling1588.ep)

def packetExt24 (divide : Bool) (d j : Nat) : Program :=
  renameProgram (shifted (piExt24 j)) (basePacketExt24 divide d j)

def groupsExt24 (divide : Bool) (d first count : Nat) : Program :=
  PacketSequence.program divide (packetExt24 divide d) first count

def placedGroupsExt24 (divide : Bool) (d first count : Nat) : Program :=
  renameProgram (OB5.sig 511) (groupsExt24 divide d first count)

/-- Extended hosted group for `Q = 1,518`: rebinds `exclusiveRoles68.drop d` onto `hs`. -/
def hostedGroupExt24 (hs : List Wire) (divide : Bool) (d first count : Nat) : Program :=
  StairLoan.rebindMany (exclusiveRoles68.drop d) hs (placedGroupsExt24 divide d first count)

theorem packetExt24_counts_6_68 (divide : Bool) (d j : Nat) (hlo : 6 ≤ d) (hhi : d ≤ 68) :
    toffoliCount (packetExt24 divide d j) + 35 = toffoliCount (packetExt24 divide 0 j) + 20 * d ∧
    measurementCount (packetExt24 divide d j) + 45 = measurementCount (packetExt24 divide 0 j) + 20 * d := by
  have hh := half760OddLoan24_counts_6_68 d divide hlo hhi
  have hcell : ∀ a h, toffoliCount (cellExt24 divide d j a h) + 7 =
        toffoliCount (cellExt24 divide 0 j a h) + 4 * d ∧
      measurementCount (cellExt24 divide d j a h) + 9 =
        measurementCount (cellExt24 divide 0 j a h) + 4 * d := by
    intro a h
    cases divide <;>
      simp only [cellExt24, halfWindowExt24, ControlLoan1589.loanWindow, Bool.false_eq_true, if_false, if_true,
        toffoliCount_append, measurementCount_append, (renameProgram_counts _ _).1,
        (renameProgram_counts _ _).2] <;> omega
  have c32 := hcell 3 2; have c42 := hcell 4 2
  cases divide <;>
    simp only [packetExt24, basePacketExt24, Bool.false_eq_true, if_false, if_true,
      (renameProgram_counts _ _).1, (renameProgram_counts _ _).2,
      toffoliCount_append, measurementCount_append] <;> omega

theorem hostedGroupExt24_counts_6_68 (hs : List Wire) (divide : Bool) (d first count : Nat)
    (hlo : 6 ≤ d) (hhi : d ≤ 68) :
    toffoliCount (hostedGroupExt24 hs divide d first count) + 35 * count =
      toffoliCount (hostedGroupExt24 hs divide 0 first count) + 20 * d * count ∧
    measurementCount (hostedGroupExt24 hs divide d first count) + 45 * count =
      measurementCount (hostedGroupExt24 hs divide 0 first count) + 20 * d * count := by
  unfold hostedGroupExt24 placedGroupsExt24 groupsExt24
  simp only [(StairLoan.rebindMany_counts _ _ _).1, (StairLoan.rebindMany_counts _ _ _).2,
    (renameProgram_counts _ _).1, (renameProgram_counts _ _).2]
  induction count generalizing first with
  | zero => simp [PacketSequence.program]
  | succ n ih =>
    have hp := packetExt24_counts_6_68 divide d first hlo hhi
    have ht := ih (first + 1)
    have hmul : 20 * d * (n + 1) = 20 * d * n + 20 * d := by rw [Nat.mul_add, Nat.mul_one]
    cases divide <;>
      simp only [PacketSequence.program, Bool.false_eq_true, if_false, if_true,
        toffoliCount_append, measurementCount_append] <;> omega

end ECDSAAdd.Entrant.W4_Q1518_LoanDefs
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 3c74e878c9b7b34f) =====
section
-- ===== recut (n1): moved from Q18A (3 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_LoanDefs
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open BalancedCircuit StairLoan StairPhysicalLayout StairSiteAvoidance StairCertificate
open W4_Q1518_Walk380

open private
  ECDSAAdd.Entrant.FoldLoanTop.lower
  ECDSAAdd.Entrant.FoldLoanTop.small
  ECDSAAdd.Entrant.FoldLoanTop.levels
  ECDSAAdd.Entrant.FoldLoanTop.last
  ECDSAAdd.Entrant.FoldLoanTop.bits
  ECDSAAdd.Entrant.FoldLoanTop.shape
  ECDSAAdd.Entrant.FoldLoanTop.size
  ECDSAAdd.Entrant.FoldLoanTop.fix
  ECDSAAdd.Entrant.FoldLoanTop.tile
  ECDSAAdd.Entrant.FoldLoanTop.distinct
  ECDSAAdd.Entrant.FoldLoanTop.separate
  ECDSAAdd.Entrant.LiteralTop.lowerSize
  ECDSAAdd.Entrant.LiteralTop.fixHost
  ECDSAAdd.Entrant.LiteralTop.lowerClear
  ECDSAAdd.Entrant.LiteralTop.parts_clear
  ECDSAAdd.Entrant.LiteralTop.tiles
  ECDSAAdd.Entrant.LiteralTop.wire
  ECDSAAdd.Entrant.LiteralTop.wire_inj
  ECDSAAdd.Entrant.LiteralTop.levelShape
  ECDSAAdd.Entrant.LiteralTop.highShape
  ECDSAAdd.Entrant.LiteralTop.nodup
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.byteLive_mem
  ECDSAAdd.Entrant.OddFullPass.P1LifeLoan.compareLoan_wires_symm
  ECDSAAdd.Entrant.OddFullPass.P1LifeLoan.shortConstAddLoan_tail_slots_le
  from ECDSAAdd.Submission.Entrant.OddField

theorem hostedGroupExt24_zero_counts (hs : List Wire) (h : StairHostsSchedule.HostPlan)
    (divide : Bool) (first count : Nat) :
    toffoliCount (hostedGroupExt24 hs divide 0 first count) =
      toffoliCount (OddFullPass.P1LifeLoan.hostedGroup h divide 0 first count) ∧
    measurementCount (hostedGroupExt24 hs divide 0 first count) =
      measurementCount (OddFullPass.P1LifeLoan.hostedGroup h divide 0 first count) := by
  unfold hostedGroupExt24 placedGroupsExt24 groupsExt24
    OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.placedGroups OddFullPass.P1LifeLoan.groups
  simp only [(StairLoan.rebindMany_counts _ _ _).1, (StairLoan.rebindMany_counts _ _ _).2,
    (renameProgram_counts _ _).1, (renameProgram_counts _ _).2]
  induction count generalizing first with
  | zero => simp [PacketSequence.program]
  | succ n ih =>
    have hz := half760OddLoan24_zero_eq divide
    have hp : toffoliCount (packetExt24 divide 0 first) =
          toffoliCount (OddFullPass.P1LifeLoan.packet divide 0 first) ∧
        measurementCount (packetExt24 divide 0 first) =
          measurementCount (OddFullPass.P1LifeLoan.packet divide 0 first) := by
      cases divide <;>
        simp only [packetExt24, OddFullPass.P1LifeLoan.packet, basePacketExt24,
          OddFullPass.P1LifeLoan.basePacket, cellExt24, OddFullPass.P1LifeLoan.cell,
          halfWindowExt24, OddFullPass.P1LifeLoan.halfWindow, ControlLoan1589.loanWindow,
          Bool.false_eq_true, if_false, if_true, hz,
          (renameProgram_counts _ _).1, (renameProgram_counts _ _).2,
          toffoliCount_append, measurementCount_append, and_self]
    have ht := ih (first + 1)
    cases divide <;>
      simp only [PacketSequence.program, Bool.false_eq_true, if_false, if_true,
        toffoliCount_append, measurementCount_append] <;> omega

theorem hostedGroupExt24_vs_oddHosted (hs : List Wire) (h : StairHostsSchedule.HostPlan)
    (divide : Bool) (d d0 first count : Nat) (hlo : 6 ≤ d) (hhi : d ≤ 68)
    (hd0 : d0 ∈ FoldLoanTop.depths) :
    toffoliCount (hostedGroupExt24 hs divide d first count) + 20 * d0 * count =
      toffoliCount (OddFullPass.P1LifeLoan.hostedGroup h divide d0 first count) + 20 * d * count ∧
    measurementCount (hostedGroupExt24 hs divide d first count) + 20 * d0 * count =
      measurementCount (OddFullPass.P1LifeLoan.hostedGroup h divide d0 first count) + 20 * d * count := by
  have hb0 : 6 ≤ d0 ∧ d0 ≤ 44 := of_decide_eq_true (List.all_eq_true.mp
    (by decide : FoldLoanTop.depths.all (fun k => decide (6 ≤ k ∧ k ≤ 44)) = true) d0 hd0)
  have hodd : toffoliCount (OddFullPass.P1LifeLoan.hostedGroup h divide d0 first count) + 35 * count =
        toffoliCount (OddFullPass.P1LifeLoan.hostedGroup h divide 0 first count) + 20 * d0 * count ∧
      measurementCount (OddFullPass.P1LifeLoan.hostedGroup h divide d0 first count) + 45 * count =
        measurementCount (OddFullPass.P1LifeLoan.hostedGroup h divide 0 first count) + 20 * d0 * count := by
    unfold OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.placedGroups OddFullPass.P1LifeLoan.groups
    simp only [(StairLoan.rebindMany_counts _ _ _).1, (StairLoan.rebindMany_counts _ _ _).2,
      (renameProgram_counts _ _).1, (renameProgram_counts _ _).2]
    have hsave : FoldLoanTop.saving d0 = 1 := if_pos hd0
    have hsave0 : FoldLoanTop.saving 0 = 0 := rfl
    induction count generalizing first with
    | zero => simp [PacketSequence.program]
    | succ n ih =>
      have hp0 := OddFullPass.P1LifeLoan.packet_counts divide d0 first hb0.2
      have hpz := OddFullPass.P1LifeLoan.packet_counts divide 0 first (by decide)
      have hs0 := StairGroups.packet_counts divide d0 first (by omega)
      have hsz := StairGroups.packet_counts divide 0 first (by decide)
      simp only [if_neg (by omega : ¬d0 < 6), hsave] at hp0
      simp only [if_pos (by decide : 0 < 6), hsave0] at hpz
      have hmul : 20 * d0 * (n + 1) = 20 * d0 * n + 20 * d0 := by rw [Nat.mul_add, Nat.mul_one]
      have ht := ih (first + 1)
      cases divide <;>
        simp only [PacketSequence.program, Bool.false_eq_true, if_false, if_true,
          toffoliCount_append, measurementCount_append] <;> exact ⟨by omega, by omega⟩
  have c1 := hostedGroupExt24_counts_6_68 hs divide d first count hlo hhi
  have cz := hostedGroupExt24_zero_counts hs h divide first count
  exact ⟨by omega, by omega⟩

theorem hostedGroupExt24_physical (hs : List Wire) (divide : Bool) (d first count : Nat)
    (hd : d ≤ 68) (hfc : first + count ≤ 102) :
    GatePhysical (hostedGroupExt24 hs divide d first count) := by
  have hh := half760OddLoan24_physical d divide hd
  have hpk : ∀ j, j < 102 → GatePhysical (packetExt24 divide d j) := by
    intro j hj
    have hbase := StairPhysicalV3.loanBasePacket_physical divide d j hj
    have hcell : ∀ active hole, GatePhysical (StairGroups.cell divide d j active hole) →
        GatePhysical (cellExt24 divide d j active hole) := by
      intro active hole hsc
      have hhw : GatePhysical (StairGroups.halfWindow divide d j active hole) →
          GatePhysical (halfWindowExt24 divide d j active hole) := by
        intro hsh
        simp only [halfWindowExt24, StairGroups.halfWindow, ControlLoan1589.loanWindow, gatePhysical_append] at hsh ⊢
        exact ⟨⟨hsh.1.1, gatePhysical_rename _ (Equiv.injective _) _
          (gatePhysical_rename _ (Equiv.injective _) _ hh)⟩, hsh.2⟩
      cases divide <;>
        simp only [cellExt24, StairGroups.cell, Bool.false_eq_true, if_false, if_true, gatePhysical_append] at hsc ⊢
      · exact ⟨hsc.1, hhw hsc.2⟩
      · exact ⟨hhw hsc.1, hsc.2⟩
    unfold packetExt24
    apply gatePhysical_rename _ (Equiv.injective _)
    cases divide <;>
      simp only [basePacketExt24, StairGroups.basePacket, Bool.false_eq_true, if_false, if_true,
        gatePhysical_append] at hbase ⊢
    · exact ⟨⟨hbase.1.1, ⟨⟨⟨⟨⟨⟨hcell 4 2 hbase.1.2.1.1.1.1.1.1, hbase.1.2.1.1.1.1.1.2⟩,
        hcell 3 2 hbase.1.2.1.1.1.1.2⟩, hcell 4 2 hbase.1.2.1.1.1.2⟩,
        hbase.1.2.1.1.2⟩, hcell 4 2 hbase.1.2.1.2⟩, hcell 3 2 hbase.1.2.2⟩⟩, hbase.2⟩
    · exact ⟨⟨hbase.1.1, ⟨⟨⟨⟨⟨⟨hcell 3 2 hbase.1.2.1.1.1.1.1.1, hcell 4 2 hbase.1.2.1.1.1.1.1.2⟩,
        hbase.1.2.1.1.1.1.2⟩, hcell 4 2 hbase.1.2.1.1.1.2⟩,
        hcell 3 2 hbase.1.2.1.1.2⟩, hbase.1.2.1.2⟩, hcell 4 2 hbase.1.2.2⟩⟩, hbase.2⟩
  unfold hostedGroupExt24 placedGroupsExt24 groupsExt24
  apply StairLoan.rebindMany_physical
  apply gatePhysical_rename _ (OB5.sig_injective 511 (by decide))
  induction count generalizing first with
  | zero => simp [PacketSequence.program, GatePhysical]
  | succ n ih =>
    cases divide <;>
      simp only [PacketSequence.program, Bool.false_eq_true, if_false, if_true, gatePhysical_append]
    · exact ⟨ih (first + 1) (by omega), hpk first (by omega)⟩
    · exact ⟨hpk first (by omega), ih (first + 1) (by omega)⟩

end ECDSAAdd.Entrant.W4_Q1518_LoanDefs
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 0df74d3f52d5f144) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_LoanDefs
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open BalancedCircuit StairLoan StairPhysicalLayout StairSiteAvoidance StairCertificate
open W4_Q1518_Walk380

open private
  ECDSAAdd.Entrant.FoldLoanTop.lower
  ECDSAAdd.Entrant.FoldLoanTop.small
  ECDSAAdd.Entrant.FoldLoanTop.levels
  ECDSAAdd.Entrant.FoldLoanTop.last
  ECDSAAdd.Entrant.FoldLoanTop.bits
  ECDSAAdd.Entrant.FoldLoanTop.shape
  ECDSAAdd.Entrant.FoldLoanTop.size
  ECDSAAdd.Entrant.FoldLoanTop.fix
  ECDSAAdd.Entrant.FoldLoanTop.tile
  ECDSAAdd.Entrant.FoldLoanTop.distinct
  ECDSAAdd.Entrant.FoldLoanTop.separate
  ECDSAAdd.Entrant.LiteralTop.lowerSize
  ECDSAAdd.Entrant.LiteralTop.fixHost
  ECDSAAdd.Entrant.LiteralTop.lowerClear
  ECDSAAdd.Entrant.LiteralTop.parts_clear
  ECDSAAdd.Entrant.LiteralTop.tiles
  ECDSAAdd.Entrant.LiteralTop.wire
  ECDSAAdd.Entrant.LiteralTop.wire_inj
  ECDSAAdd.Entrant.LiteralTop.levelShape
  ECDSAAdd.Entrant.LiteralTop.highShape
  ECDSAAdd.Entrant.LiteralTop.nodup
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.byteLive_mem
  ECDSAAdd.Entrant.OddFullPass.P1LifeLoan.compareLoan_wires_symm
  ECDSAAdd.Entrant.OddFullPass.P1LifeLoan.shortConstAddLoan_tail_slots_le
  from ECDSAAdd.Submission.Entrant.OddField

theorem hostedGroupExt24_slots_le (hs : List Wire) (h : StairHostsSchedule.HostPlan)
    (divide : Bool) (d first count : Nat) (hd : d ≤ 68) :
    Challenge.gateSlots (hostedGroupExt24 hs divide d first count) ≤
      Challenge.gateSlots (OddFullPass.P1LifeLoan.hostedGroup h divide 0 first count) + 30000 * count := by
  have hh := half760OddLoan24_slots_le d divide hd
  unfold hostedGroupExt24 placedGroupsExt24 groupsExt24
    OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.placedGroups OddFullPass.P1LifeLoan.groups
  simp only [rebindMany_gateSlots, Baselines.rename_gateSlots]
  induction count generalizing first with
  | zero => simp [PacketSequence.program]
  | succ n ih =>
    have hp : Challenge.gateSlots (packetExt24 divide d first) ≤
        Challenge.gateSlots (OddFullPass.P1LifeLoan.packet divide 0 first) + 30000 := by
      cases divide <;>
        simp only [packetExt24, OddFullPass.P1LifeLoan.packet, basePacketExt24,
          OddFullPass.P1LifeLoan.basePacket, cellExt24, OddFullPass.P1LifeLoan.cell,
          halfWindowExt24, OddFullPass.P1LifeLoan.halfWindow, ControlLoan1589.loanWindow,
          Bool.false_eq_true, if_false, if_true,
          Challenge.gateSlots_append, Baselines.rename_gateSlots] <;> omega
    have ht := ih (first + 1)
    cases divide <;>
      simp only [PacketSequence.program, Bool.false_eq_true, if_false, if_true,
        Challenge.gateSlots_append] <;> omega

end ECDSAAdd.Entrant.W4_Q1518_LoanDefs
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src e759d95b5430157d) =====
section
-- ===== recut (n1): moved from Q18A (9 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_LoanDefs
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open BalancedCircuit StairLoan StairPhysicalLayout StairSiteAvoidance StairCertificate
open W4_Q1518_Walk380

open private
  ECDSAAdd.Entrant.FoldLoanTop.lower
  ECDSAAdd.Entrant.FoldLoanTop.small
  ECDSAAdd.Entrant.FoldLoanTop.levels
  ECDSAAdd.Entrant.FoldLoanTop.last
  ECDSAAdd.Entrant.FoldLoanTop.bits
  ECDSAAdd.Entrant.FoldLoanTop.shape
  ECDSAAdd.Entrant.FoldLoanTop.size
  ECDSAAdd.Entrant.FoldLoanTop.fix
  ECDSAAdd.Entrant.FoldLoanTop.tile
  ECDSAAdd.Entrant.FoldLoanTop.distinct
  ECDSAAdd.Entrant.FoldLoanTop.separate
  ECDSAAdd.Entrant.LiteralTop.lowerSize
  ECDSAAdd.Entrant.LiteralTop.fixHost
  ECDSAAdd.Entrant.LiteralTop.lowerClear
  ECDSAAdd.Entrant.LiteralTop.parts_clear
  ECDSAAdd.Entrant.LiteralTop.tiles
  ECDSAAdd.Entrant.LiteralTop.wire
  ECDSAAdd.Entrant.LiteralTop.wire_inj
  ECDSAAdd.Entrant.LiteralTop.levelShape
  ECDSAAdd.Entrant.LiteralTop.highShape
  ECDSAAdd.Entrant.LiteralTop.nodup
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.byteLive_mem
  ECDSAAdd.Entrant.OddFullPass.P1LifeLoan.compareLoan_wires_symm
  ECDSAAdd.Entrant.OddFullPass.P1LifeLoan.shortConstAddLoan_tail_slots_le
  from ECDSAAdd.Submission.Entrant.OddField

def rebindPermLocal : List Wire → List Wire → Equiv.Perm Wire
  | r :: rs, h :: hs => (rebindPermLocal rs hs).trans (Equiv.swap r h)
  | _, _ => Equiv.refl Wire

theorem rebindMany_eq_perm (rs hs : List Wire) (P : Program) :
    StairLoan.rebindMany rs hs P = renameProgram (rebindPermLocal rs hs) P := by
  induction rs generalizing hs with
  | nil => simp [StairLoan.rebindMany, rebindPermLocal, renameProgram_id_local]
  | cons r rs ih =>
    cases hs with
    | nil => simp [StairLoan.rebindMany, rebindPermLocal, renameProgram_id_local]
    | cons h hs => simp only [StairLoan.rebindMany, rebindPermLocal, ih, renameProgram_comp]; rfl

theorem rebindPermLocal_fix (rs hs : List Wire) (w : Wire) (h1 : w ∉ rs) (h2 : w ∉ hs) :
    rebindPermLocal rs hs w = w := by
  induction rs generalizing hs with
  | nil => rfl
  | cons r rs ih =>
    cases hs with
    | nil => rfl
    | cons h hs =>
      simp only [List.mem_cons, not_or] at h1 h2
      simp only [rebindPermLocal, Equiv.trans_apply, ih hs h1.2 h2.2, Equiv.swap_apply_of_ne_of_ne h1.1 h2.1]

theorem window760Odd0_dead257 :
    OddFullPass.CompareDecoderOdd.window760Odd0[257]? = some (Instr.CCX 786 784 528) := by
  have hd := OddFullPass.CompareDecoderOdd.cellDecoderOddLoan_dead
  rw [OddFullPass.CompareDecoderOdd.cellDecoderOddLoan_k5, List.append_assoc,
      List.getElem?_append_right (by rw [k5PreOdd_len]; omega), k5PreOdd_len,
      show 1017 - 760 = 257 from rfl,
      rebindMany_eq_perm StairBoundaryLoan.exclusiveHoles OddFullPass.CompareDecoderOdd.rHosts44
        OddFullPass.CompareDecoderOdd.window760Odd0] at hd
  have hlenW : 257 < OddFullPass.CompareDecoderOdd.window760Odd0.length := by decide +kernel
  rw [List.getElem?_append_left (by simp [renameProgram]; omega)] at hd
  simp only [renameProgram, List.getElem?_map] at hd
  obtain ⟨instr, hi, hren⟩ := Option.map_eq_some_iff.mp hd
  have hfix : ∀ w, w = 786 ∨ w = 784 ∨ w = 528 →
      rebindPermLocal StairBoundaryLoan.exclusiveHoles OddFullPass.CompareDecoderOdd.rHosts44 w = w := by
    intro w hw; rcases hw with rfl | rfl | rfl <;> exact rebindPermLocal_fix _ _ _ (by decide +kernel) (by decide +kernel)
  have hinv : instr = Instr.CCX 786 784 528 := by
    cases instr with
    | X _ => cases hren
    | CX _ _ => cases hren
    | measureX _ _ _ => cases hren
    | CCX a b t =>
      simp only [renameInstr, Instr.CCX.injEq] at hren
      have ha : a = 786 := (rebindPermLocal _ _).injective (hren.1.trans (hfix 786 (Or.inl rfl)).symm)
      have hb : b = 784 := (rebindPermLocal _ _).injective (hren.2.1.trans (hfix 784 (Or.inr (Or.inl rfl))).symm)
      have ht : t = 528 := (rebindPermLocal _ _).injective (hren.2.2.trans (hfix 528 (Or.inr (Or.inr rfl))).symm)
      subst ha; subst hb; subst ht; rfl
  rwa [hinv] at hi

theorem cellDecoderOddLoanExt24_dead :
    cellDecoderOddLoanExt24[1017]? = some (Instr.CCX 786 784 528) := by
  have hw257 := window760Odd0_dead257
  have hlenW : 257 < OddFullPass.CompareDecoderOdd.window760Odd0.length := (List.getElem?_eq_some_iff.mp hw257).1
  have hf786 : rebindPermLocal retiredRoles68_24 rHosts68 786 = 786 := rebindPermLocal_fix _ _ 786 (by decide +kernel) (by decide +kernel)
  have hf784 : rebindPermLocal retiredRoles68_24 rHosts68 784 = 784 := rebindPermLocal_fix _ _ 784 (by decide +kernel) (by decide +kernel)
  have hf528 : rebindPermLocal retiredRoles68_24 rHosts68 528 = 528 := rebindPermLocal_fix _ _ 528 (by decide +kernel) (by decide +kernel)
  unfold cellDecoderOddLoanExt24
  rw [List.append_assoc, List.getElem?_append_right (by rw [k5PreOdd_len]; omega), k5PreOdd_len,
      show 1017 - 760 = 257 from rfl, rebindMany_eq_perm,
      List.getElem?_append_left (by simp [renameProgram]; omega), renameProgram, List.getElem?_map, hw257]
  simp only [Option.map_some, renameInstr, hf786, hf784, hf528]

theorem cellDecoderOddLoanExt24_bias_unwritten :
    (cellDecoderOddLoanExt24.take 1017).all (fun i => decide (OddFullPass.CompareDecoderOdd.writeTarget i ≠ 784)) = true := by
  have hlenW : 257 ≤ OddFullPass.CompareDecoderOdd.window760Odd0.length :=
    Nat.le_of_lt (List.getElem?_eq_some_iff.mp window760Odd0_dead257).1
  have hold := OddFullPass.CompareDecoderOdd.cellDecoderOddLoan_bias_unwritten
  rw [OddFullPass.CompareDecoderOdd.cellDecoderOddLoan_k5, List.append_assoc, List.take_append, k5PreOdd_len,
      List.take_of_length_le (by rw [k5PreOdd_len]; omega), show 1017 - 760 = 257 from rfl,
      rebindMany_eq_perm StairBoundaryLoan.exclusiveHoles OddFullPass.CompareDecoderOdd.rHosts44
        OddFullPass.CompareDecoderOdd.window760Odd0,
      List.take_append_of_le_length (by simp [renameProgram]; omega), List.all_append, Bool.and_eq_true] at hold
  have hf784_old : rebindPermLocal StairBoundaryLoan.exclusiveHoles OddFullPass.CompareDecoderOdd.rHosts44 784 = 784 :=
    rebindPermLocal_fix _ _ 784 (by decide +kernel) (by decide +kernel)
  have hf784 : rebindPermLocal retiredRoles68_24 rHosts68 784 = 784 :=
    rebindPermLocal_fix _ _ 784 (by decide +kernel) (by decide +kernel)
  unfold cellDecoderOddLoanExt24
  rw [List.append_assoc, List.take_append, k5PreOdd_len,
      List.take_of_length_le (by rw [k5PreOdd_len]; omega), show 1017 - 760 = 257 from rfl,
      rebindMany_eq_perm retiredRoles68_24 rHosts68 OddFullPass.CompareDecoderOdd.window760Odd0,
      List.take_append_of_le_length (by simp [renameProgram]; omega), List.all_append, hold.1, Bool.true_and]
  apply List.all_eq_true.mpr
  intro i hi
  simp only [renameProgram, ← List.map_take, List.mem_map] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  have hj_old := of_decide_eq_true (List.all_eq_true.mp hold.2 (renameInstr (rebindPermLocal StairBoundaryLoan.exclusiveHoles OddFullPass.CompareDecoderOdd.rHosts44) j)
    (by simp only [renameProgram, ← List.map_take, List.mem_map]; exact ⟨j, hj, rfl⟩))
  rw [writeTarget_rename] at hj_old
  have hjne : OddFullPass.CompareDecoderOdd.writeTarget j ≠ 784 := fun e => hj_old (by rw [e, hf784_old])
  rw [writeTarget_rename, decide_eq_true_eq]
  intro heq; exact hjne ((rebindPermLocal retiredRoles68_24 rHosts68).injective (heq.trans hf784.symm))

theorem cellDecoderOddLoanExt24X_facts :
    toffoliCount cellDecoderOddLoanExt24X = 255 ∧ measurementCount cellDecoderOddLoanExt24X = 513 ∧
    Challenge.gateSlots cellDecoderOddLoanExt24X = 5968 ∧ GatePhysical cellDecoderOddLoanExt24X := by
  obtain ⟨t, m, p⟩ := cellDecoderOddLoanExt24_counts
  obtain ⟨-, -, g0, -⟩ := OddFullPass.CompareDecoderOdd.k5FlatOdd_facts
  have hg : Challenge.gateSlots cellDecoderOddLoanExt24 = 5969 := by
    unfold OddFullPass.CompareDecoderOdd.k5FlatOdd at g0
    simp only [Challenge.gateSlots_append] at g0
    unfold cellDecoderOddLoanExt24; simp only [Challenge.gateSlots_append, rebindMany_gateSlots]; omega
  obtain ⟨h1, h2, h3⟩ := OddFullPass.CompareDecoderOdd.counts_eraseIdx_ccx
    cellDecoderOddLoanExt24 1017 786 784 528 cellDecoderOddLoanExt24_dead
  exact ⟨by unfold cellDecoderOddLoanExt24X; omega, by unfold cellDecoderOddLoanExt24X; omega,
    by unfold cellDecoderOddLoanExt24X; omega, OddFullPass.CompareDecoderOdd.gatePhysical_eraseIdx _ _ p⟩

theorem endPacket760DivOddLoanExt24_counts_eq :
    toffoliCount endPacket760DivOddLoanExt24 = toffoliCount OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan ∧
    measurementCount endPacket760DivOddLoanExt24 = measurementCount OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan ∧
    Challenge.gateSlots endPacket760DivOddLoanExt24 = Challenge.gateSlots OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan := by
  obtain ⟨t1, m1, g1, -⟩ := cellDecoderOddLoanExt24X_facts
  obtain ⟨t0, m0, g0, -⟩ := OddFullPass.CompareDecoderOdd.cellDecoderOddLoanX_facts
  simp only [endPacket760DivOddLoanExt24, OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan,
    k5WrapExt24, CompareDecoder.BoundaryLoan.k5Wrap, ControlLoan1589.loanWindow,
    toffoliCount_append, measurementCount_append, Challenge.gateSlots_append,
    (renameProgram_counts _ _).1, (renameProgram_counts _ _).2, Baselines.rename_gateSlots,
    t1, m1, g1, t0, m0, g0, and_self]

theorem endPacket760DivOddLoanExt24_physical : GatePhysical endPacket760DivOddLoanExt24 := by
  obtain ⟨-, -, -, hp⟩ := cellDecoderOddLoanExt24X_facts
  unfold endPacket760DivOddLoanExt24 k5WrapExt24
  apply gatePhysical_rename _ (Equiv.injective _)
  apply gatePhysical_rename _ (Equiv.injective _)
  exact ControlLoan1589.loanWindow_physical _ _ _ _ (by decide +kernel)
    ((gatePhysical_append _ _).mpr ⟨hp, by
      intro i hi; rw [List.mem_replicate] at hi; rw [hi.2]
      simp [RecordedQuantum.PhysicalInstr, ProperGate]⟩)

end ECDSAAdd.Entrant.W4_Q1518_LoanDefs
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 2f225f3f76271282) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_LoanDefs
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open BalancedCircuit StairLoan StairPhysicalLayout StairSiteAvoidance StairCertificate
open W4_Q1518_Walk380

open private
  ECDSAAdd.Entrant.FoldLoanTop.lower
  ECDSAAdd.Entrant.FoldLoanTop.small
  ECDSAAdd.Entrant.FoldLoanTop.levels
  ECDSAAdd.Entrant.FoldLoanTop.last
  ECDSAAdd.Entrant.FoldLoanTop.bits
  ECDSAAdd.Entrant.FoldLoanTop.shape
  ECDSAAdd.Entrant.FoldLoanTop.size
  ECDSAAdd.Entrant.FoldLoanTop.fix
  ECDSAAdd.Entrant.FoldLoanTop.tile
  ECDSAAdd.Entrant.FoldLoanTop.distinct
  ECDSAAdd.Entrant.FoldLoanTop.separate
  ECDSAAdd.Entrant.LiteralTop.lowerSize
  ECDSAAdd.Entrant.LiteralTop.fixHost
  ECDSAAdd.Entrant.LiteralTop.lowerClear
  ECDSAAdd.Entrant.LiteralTop.parts_clear
  ECDSAAdd.Entrant.LiteralTop.tiles
  ECDSAAdd.Entrant.LiteralTop.wire
  ECDSAAdd.Entrant.LiteralTop.wire_inj
  ECDSAAdd.Entrant.LiteralTop.levelShape
  ECDSAAdd.Entrant.LiteralTop.highShape
  ECDSAAdd.Entrant.LiteralTop.nodup
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.byteLive_mem
  ECDSAAdd.Entrant.OddFullPass.P1LifeLoan.compareLoan_wires_symm
  ECDSAAdd.Entrant.OddFullPass.P1LifeLoan.shortConstAddLoan_tail_slots_le
  from ECDSAAdd.Submission.Entrant.OddField

theorem cellDecoderOddLoanExt24X_run (m : List Bool) (s : State)
    (bc : s.basis DecoderBiasReuse.fixedLayout.bias = false) :
    run cellDecoderOddLoanExt24X m s = run cellDecoderOddLoanExt24 m s := by
  refine OddFullPass.CompareDecoderOdd.run_eraseIdx_dead cellDecoderOddLoanExt24 1017 786 784 528 m s
    cellDecoderOddLoanExt24_dead ?_
  rw [OddFullPass.CompareDecoderOdd.run_basis_of_unwritten 784 _ m s
    (fun i hi => of_decide_eq_true (List.all_eq_true.mp cellDecoderOddLoanExt24_bias_unwritten i hi))]
  rw [← OddFullPass.CompareDecoderOdd.bias_eq_784]; exact bc

end ECDSAAdd.Entrant.W4_Q1518_LoanDefs
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src e1b8d77205b37a14) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_OuterSquare
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance StairSiteEasy Stair44PointMap
open StairSquareContract StairSquareAssembly
open W4_Q1518_Walk380

attribute [local irreducible] wires renameProgram GatePhysical

theorem qubits_le_1518 {P : Program} (h : PieceOK holes68 id P) :
    Challenge.qubits P ≤ 1518 := by
  have hq := StairCertificate.qubits_le_holes holes68 holes68_holeList P (holePlacement_of_ok h)
  have hlen : holes68.length = 68 := by decide +kernel
  rw [hlen] at hq
  omega

end ECDSAAdd.Entrant.W4_Q1518_OuterSquare
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src beb96c68a6a8059c) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_OuterSquare
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance StairSiteEasy Stair44PointMap
open StairSquareContract StairSquareAssembly
open W4_Q1518_Walk380

attribute [local irreducible] wires renameProgram GatePhysical

theorem not_omit24_of_outside {x : Nat} (hx : x < 4964 ∨ 5021 < x) : x ∉ omit24Phys := by
  intro hmem
  have hb := (omit24B_iff x).mpr hmem
  simp only [omit24B, Bool.and_eq_true, decide_eq_true_eq] at hb
  omega

end ECDSAAdd.Entrant.W4_Q1518_OuterSquare
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src e34ba6433e4e4127) =====
section
-- ===== recut (n1): moved from Q18A (4 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_OuterSquare
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance StairSiteEasy Stair44PointMap
open StairSquareContract StairSquareAssembly
open W4_Q1518_Walk380

attribute [local irreducible] wires renameProgram GatePhysical

theorem initial_1518 {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    PieceOK holes68 U
      (encode (FlagTop.stageNew layout (.some hc) (FlagEntry.pkW layout) ++
        AboveFieldPointDevelop.encode (.some hc) ++ AboveFieldPointDevelop.eraseB)) := by
  apply pieceOK_upgrade_omit24 (Stair44OuterSites.initial hc)
  intro x hx h24
  rw [encode, renameProgram_support, Finset.mem_image] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  have hmem : q ∈ stageList := by
    rw [wires_append, wires_append, Finset.mem_union, Finset.mem_union] at hq
    rcases hq with (h | h) | h
    · have m := ControlStageSupportDevelop.stage_support hc h
      rw [stagePorts_eq] at m
      exact List.mem_toFinset.mp m
    · exact aux_stageList ((AboveFieldTagDevelop.encoding_support hc).1 h)
    · exact aux_stageList (AboveFieldPointDevelop.marker_support.1 h)
  rw [U_fast, outer_eqB] at h24
  exact not_omit24_of_outside (uB_outside_omit24 (outerB_outside_omit24 (stageList_outside_omit24 hmem))) h24

theorem finalPart_1518 {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    PieceOK holes68 U
      (encode (AboveFieldPointDevelop.loadB ++ AboveFieldPointDevelop.decode (.some hc) ++
        ControlPointEncodingDevelop.borrowOut (.some hc))) := by
  apply pieceOK_upgrade_omit24 (Stair44OuterSites.finalPart hc)
  intro x hx h24
  rw [encode, renameProgram_support, Finset.mem_image] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  rw [U_fast, outer_eqB] at h24
  rw [wires_append, wires_append, Finset.mem_union, Finset.mem_union] at hq
  rcases hq with (h | h) | h
  · exact not_omit24_of_outside (uB_outside_omit24 (outerB_outside_omit24
      (stageList_outside_omit24 (aux_stageList (AboveFieldPointDevelop.marker_support.2 h))))) h24
  · exact not_omit24_of_outside (uB_outside_omit24 (outerB_outside_omit24
      (stageList_outside_omit24 (aux_stageList ((AboveFieldTagDevelop.encoding_support hc).2 h))))) h24
  · unfold ControlPointEncodingDevelop.borrowOut at h
    rw [renameProgram_support, Finset.mem_image] at h
    obtain ⟨y, hy, rfl⟩ := h
    have hr := OutSpareDevelop.output_support hc hy
    rw [outPorts_eq] at hr
    rw [outSwap_eqB] at h24
    exact not_omit24_of_outside (uB_outside_omit24 (outerB_outside_omit24
      (swB_outside_omit24 (by omega) (by omega) (outList_outside_omit24 (List.mem_toFinset.mp hr))))) h24

theorem entryY_1518 (c : Fp) :
    PieceOK holes68 UG (encodeY (EntryFuseOdd.entryYAllOdd layout c)) := by
  apply pieceOK_upgrade_omit24 (Stair44OuterSites.entryY c)
  intro x hx h24
  rw [encodeY, renameProgram_support, Finset.mem_image] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  have hm := yList_mem (EntryFuse.fusedY_support layout layout_widths c
    (EntryFuseOdd.entryYAllOdd_wires layout layout_widths c hq))
  rw [UG_eq_ugB, duringY_eqB] at h24
  exact not_omit24_of_outside (ugB_outside_omit24 (duringYB_outside_omit24 (yList_outside_omit24 hm))) h24

theorem exitY_1518 (c : Fp) :
    PieceOK holes68 UG (encodeY (EntryFuseOdd.exitYAllOdd layout c)) := by
  apply pieceOK_upgrade_omit24 (Stair44OuterSites.exitY c)
  intro x hx h24
  rw [encodeY, renameProgram_support, Finset.mem_image] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  have hm := yList_mem (ExitFusionResearch.exitY_support layout layout_widths c
    (EntryFuseOdd.exitYAllOdd_wires layout layout_widths c hq))
  rw [UG_eq_ugB, duringY_eqB] at h24
  exact not_omit24_of_outside (ugB_outside_omit24 (duringYB_outside_omit24 (yList_outside_omit24 hm))) h24

end ECDSAAdd.Entrant.W4_Q1518_OuterSquare
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src c09121a35c3d49e6) =====
section
-- ===== recut (n1): moved from Q18A (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_OuterSquare
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance StairSiteEasy Stair44PointMap
open StairSquareContract StairSquareAssembly
open W4_Q1518_Walk380

attribute [local irreducible] wires renameProgram GatePhysical

theorem xSwap24_nodup : (omit24Phys ++ xSwap24Targets).Nodup := by
  rw [List.nodup_append]
  refine ⟨?_, List.nodup_range', ?_⟩
  · rw [omit24Phys_eq_map, List.nodup_map_iff_inj_on List.nodup_range]
    intro a _ b _ hab
    have habN : 4964 + 5 * (a / 2) + (if a % 2 = 1 then 2 else 0) =
        4964 + 5 * (b / 2) + (if b % 2 = 1 then 2 else 0) := hab
    split_ifs at habN <;> omega
  · intro a ha b hb heq
    subst heq
    have ha' := (omit24B_iff a).mpr ha
    simp only [omit24B, Bool.and_eq_true, decide_eq_true_eq] at ha'
    simp only [xSwap24Targets, List.mem_range'_1] at hb
    omega

end ECDSAAdd.Entrant.W4_Q1518_OuterSquare
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 78c582e6e6be04e6) =====
section
-- ===== recut (n1): moved from Q18A (3 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_OuterSquare
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance StairSiteEasy Stair44PointMap
open StairSquareContract StairSquareAssembly
open W4_Q1518_Walk380

attribute [local irreducible] wires renameProgram GatePhysical

theorem swapPermB_fix {ps : List (Wire × Wire)} {q : Wire}
    (h : ∀ p ∈ ps, q ≠ p.1 ∧ q ≠ p.2) : swapPermB ps q = q := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    have ha := h (a, b) List.mem_cons_self
    have ht := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    simp only [swapPermB, ht, StairPlaceFast.swB_eq, ← StairPlaceFast.swap_eq_sw,
      Equiv.swap_apply_of_ne_of_ne ha.1 ha.2]

theorem swapPermB_apply_pair {ps : List (Wire × Wire)}
    (hnd : (ps.map Prod.fst ++ ps.map Prod.snd).Nodup) {a b : Wire} (hab : (a, b) ∈ ps) :
    swapPermB ps a = b ∧ swapPermB ps b = a := by
  induction ps with
  | nil => cases hab
  | cons p ps ih =>
    rcases p with ⟨x, y⟩
    have hx_not_y : x ≠ y := by
      have hm : x ∉ ps.map Prod.fst ++ (y :: ps.map Prod.snd) := (List.nodup_cons.mp hnd).1
      intro hxy; exact hm (by simp [hxy])
    have hx_not_ps : ∀ r ∈ ps, x ≠ r.1 ∧ x ≠ r.2 := by
      have hm : x ∉ ps.map Prod.fst ++ (y :: ps.map Prod.snd) := (List.nodup_cons.mp hnd).1
      intro r hr
      exact ⟨fun e => hm (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, e.symm⟩)),
             fun e => hm (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, hr, e.symm⟩)))⟩
    have hy_not_ps : ∀ r ∈ ps, y ≠ r.1 ∧ y ≠ r.2 := by
      have hnd' : (ps.map Prod.fst ++ (y :: ps.map Prod.snd)).Nodup := (List.nodup_cons.mp hnd).2
      rw [List.nodup_append] at hnd'
      have hy1 := (List.nodup_cons.mp hnd'.2.1).1
      intro r hr
      exact ⟨fun e => hnd'.2.2 r.1 (List.mem_map.mpr ⟨r, hr, rfl⟩) y List.mem_cons_self e.symm,
             fun e => hy1 (List.mem_map.mpr ⟨r, hr, e.symm⟩)⟩
    have hnd_tail : (ps.map Prod.fst ++ ps.map Prod.snd).Nodup := by
      have hnd' : (ps.map Prod.fst ++ (y :: ps.map Prod.snd)).Nodup := (List.nodup_cons.mp hnd).2
      rw [List.nodup_append] at hnd' ⊢
      exact ⟨hnd'.1, (List.nodup_cons.mp hnd'.2.1).2, fun u hu v hv =>
        hnd'.2.2 u hu v (List.mem_cons_of_mem _ hv)⟩
    rcases List.mem_cons.mp hab with hEq | hMem
    · cases hEq
      have hfx := swapPermB_fix hx_not_ps
      have hfy := swapPermB_fix hy_not_ps
      simp only [swapPermB, hfx, hfy, StairPlaceFast.swB_eq, ← StairPlaceFast.swap_eq_sw,
        Equiv.swap_apply_left, Equiv.swap_apply_right, and_self]
    · have hrec := ih hnd_tail hMem
      have hxa : x ≠ a := (hx_not_ps (a, b) hMem).1
      have hxb : x ≠ b := (hx_not_ps (a, b) hMem).2
      have hya : y ≠ a := (hy_not_ps (a, b) hMem).1
      have hyb : y ≠ b := (hy_not_ps (a, b) hMem).2
      simp only [swapPermB, hrec.1, hrec.2, StairPlaceFast.swB_eq, ← StairPlaceFast.swap_eq_sw,
        Equiv.swap_apply_of_ne_of_ne hxb.symm hyb.symm,
        Equiv.swap_apply_of_ne_of_ne hxa.symm hya.symm, and_self]

theorem xSwap24Pairs_nodup_flat :
    (xSwap24Pairs.map Prod.fst ++ xSwap24Pairs.map Prod.snd).Nodup := by
  have hl : omit24Phys.length = xSwap24Targets.length := by
    rw [omit24Phys_eq_map, xSwap24Targets]; simp
  rw [xSwap24Pairs, List.map_fst_zip (le_of_eq hl), List.map_snd_zip (le_of_eq hl.symm)]
  exact xSwap24_nodup

end ECDSAAdd.Entrant.W4_Q1518_OuterSquare
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 8167a1f1b9f48a4b) =====
section
-- ===== recut (n1): moved from Q18A (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_OuterSquare
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance StairSiteEasy Stair44PointMap
open StairSquareContract StairSquareAssembly
open W4_Q1518_Walk380

attribute [local irreducible] wires renameProgram GatePhysical

theorem xSwap24_eqFast_nat (q : Nat) : swapPermB xSwap24Pairs q = xSwap24Fast q := by
  by_cases h1 : omit24B q = true
  · have hb := h1
    simp only [omit24B, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
    obtain ⟨⟨hge, hle⟩, hmod⟩ := hb
    set i : Nat := 2 * ((q - 4964) / 5) + (if (q - 4964) % 5 = 2 then 1 else 0)
    have hi : i < 24 := by
      dsimp only [i]; rcases hmod with h0 | h2 <;> split_ifs <;> omega
    have hq : 4964 + 5 * (i / 2) + (if i % 2 = 1 then 2 else 0) = q := by
      dsimp only [i]; rcases hmod with h0 | h2 <;> split_ifs <;> omega
    have hmem := xSwap24Pairs_mem_iff i hi
    rw [hq] at hmem
    rw [(swapPermB_apply_pair xSwap24Pairs_nodup_flat hmem).1]
    unfold xSwap24Fast; simp only [h1, ite_true]; dsimp only [i]; omega
  · by_cases h2 : 4373 ≤ q ∧ q < 4397
    · set i : Nat := q - 4373
      have hi : i < 24 := by omega
      have hmem := xSwap24Pairs_mem_iff i hi
      rw [show 4373 + i = q by omega] at hmem
      rw [(swapPermB_apply_pair xSwap24Pairs_nodup_flat hmem).2]
      unfold xSwap24Fast; simp only [h1, Bool.false_eq_true, ite_false, h2, and_self, ite_true, i]
    · have hout : ∀ p ∈ xSwap24Pairs, q ≠ p.1 ∧ q ≠ p.2 := by
        intro p hp
        have hz := List.of_mem_zip hp
        refine ⟨fun e => h1 ((omit24B_iff q).mpr (e ▸ hz.1)), fun e => h2 ?_⟩
        have ht := hz.2; rw [← e] at ht
        simp only [xSwap24Targets, List.mem_range'_1] at ht; omega
      rw [swapPermB_fix hout]
      unfold xSwap24Fast; simp [h1, h2]

theorem xSwap24_eqFast (q : Wire) : xSwap24Perm q = xSwap24Fast q := by
  rw [xSwap24Perm, swapPerm_eqB]
  exact xSwap24_eqFast_nat q

end ECDSAAdd.Entrant.W4_Q1518_OuterSquare
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 496489b618fe87dc) =====
section
-- ===== recut (n1): moved from Q18A (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_OuterSquare
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance StairSiteEasy Stair44PointMap
open StairSquareContract StairSquareAssembly
open W4_Q1518_Walk380

attribute [local irreducible] wires renameProgram GatePhysical

/-- All `entryX1518 c` wires map under `UG` strictly into `good1518B` (`PieceOK holes68 UG`). -/
theorem entryX1518_pieceOK (c : Fp) : PieceOK holes68 UG (entryX1518 c) := by
  apply pieceOK_of_good1518
  intro w hw
  rw [entryX1518, switchX, renameProgram_support, Finset.mem_image] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  rw [renameProgram_support, Finset.mem_image] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [UG_eq_ugB, xSwap24_eqFast, duringX_eqB]
  have hsw : ∀ u ∈ wires (FlagEntry.swp (FlagEntry.pkW layout) (E1QubitPlacement.pmapR layout (base 514))),
      good1518B (StairPlaceFast.ugB (xSwap24Fast (duringXB u))) = true := by
    intro u hu
    rcases mem_wires_swp hu with rfl | rfl
    · rw [FlagEntry.pkW, StairHoleSupport.poolWire_eq 724 (by omega)]; exact swp_endpoints_ok.1
    · rw [pmapR_eq_pmBX]; exact swp_endpoints_ok.2.1
  have hpl : ∀ {P : Program}, wires P ⊆ (tSites base (base 2400)).toFinset →
      ∀ u ∈ wires (renameProgram (E1QubitPlacement.pmapR layout) P),
        good1518B (StairPlaceFast.ugB (xSwap24Fast (duringXB u))) = true := by
    intro P hP u hu
    rw [renameProgram_support, Finset.mem_image] at hu
    obtain ⟨y, hy, rfl⟩ := hu
    rw [pmapR_eq_pmBX]
    exact (xList_symbolic y (List.mem_toFinset.mp (hP hy))).1
  unfold FlagEntry.entryXNew at hx
  split_ifs at hx
  · rw [wires_append, Finset.mem_union] at hx
    exact hx.elim (hsw x) (hpl (tailX_tight base (base 2400) c.val) x)
  · rw [wires_append, wires_append, Finset.mem_union, Finset.mem_union] at hx
    rcases hx with h | h | h
    · exact hpl ccx_tight x h
    · exact hsw x h
    · exact hpl (evenTail_tight c.val) x h

/-- All `exitX1518 k` wires map under `UG` strictly into `good1518B` (`PieceOK holes68 UG`). -/
theorem exitX1518_pieceOK (k : Nat) : PieceOK holes68 UG (exitX1518 k) := by
  apply pieceOK_of_good1518
  intro w hw
  rw [exitX1518, switchX, Stair44Outer.phasePlace, Stair44Outer.kernelPlace] at hw
  rw [renameProgram_support, Finset.mem_image] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  rw [renameProgram_support, Finset.mem_image] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  rw [renameProgram_support, Finset.mem_image] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  rw [renameProgram_support, Finset.mem_image] at hv
  obtain ⟨x, hx, rfl⟩ := hv
  rw [UG_eq_ugB, xSwap24_eqFast, duringX_eqB]
  unfold ParityXExitInverse23Kernel.x1N at hx
  rw [renameProgram_support, Finset.mem_image] at hx
  obtain ⟨b, hb, rfl⟩ := hx
  have hpiX : wireFn2 layout (Rolling1588Lifetime.phaseHost (ParityXExitInverse23Kernel.pi b)) = pmBX b :=
    piX_eq_pmBX b
  unfold ParityXExit.programN at hb
  rw [wires_append, Finset.mem_union] at hb
  rcases hb with hb | hb
  · rw [hpiX]
    exact (xList_symbolic b (List.mem_toFinset.mp (exitMerge_tight base (base 2400) k
      (ParityXExit.programAll_wires _ _ k (ParityXExit.prefix_sub _ _ k hb))))).1
  · rw [hpiX]
    rcases mem_wires_swp hb with rfl | rfl
    · exact swp_endpoints_ok.2.1
    · exact swp_endpoints_ok.2.2.1

end ECDSAAdd.Entrant.W4_Q1518_OuterSquare
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 9b892ee089138cc9) =====
section
-- ===== recut (n1): moved from Q18A (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Assembly
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

def firstPack380Tail : Program :=
  phaseBMove132Full ++ renameProgram StairPhysicalLayout.phaseRelabel pack380BodyG0

def firstUnpack380Head : Program :=
  renameProgram StairPhysicalLayout.phaseRelabel unpack380BodyG0 ++ phaseBReturn132Full

end ECDSAAdd.Entrant.W4_Q1518_Assembly
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 411760bb1e0eb931) =====
section
-- ===== recut (n1): moved from Q18A (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Assembly
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

/-- Row `425..450` (`B = 87 -> 62`, pkts `85..89` at `d = 37` with `move12_87_62` + `SignLoan`). -/
def forwardSeg87To62Ext24 : Program :=
  renameProgram rowSwapPerm24C87
    (checkpointPrimitives.unpack 87 ++ checkpointPrimitives.tickForward 425 ++
      checkpointPrimitives.middleForward 426 24 ++
      checkpointPrimitives.orient 450 ++
      renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450)) ++
  move12_87_62 ++
  renameProgram (rowSwapPerm24 62) (checkpointPrimitives.pack 62)

def reverseSeg87To62Ext24 : Program :=
  renameProgram (rowSwapPerm24 62) (checkpointPrimitives.unpack 62) ++
  move12_62_87 ++
  renameProgram rowSwapPerm24C87
    (renameProgram (OB5.sig 450) (Rolling1588.unpackAtTick true 450) ++
      checkpointPrimitives.orientR 450 ++
      checkpointPrimitives.middleReverse 426 24 ++
      checkpointPrimitives.tickReverse 425 ++ checkpointPrimitives.pack 87)

end ECDSAAdd.Entrant.W4_Q1518_Assembly
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 773bbf2f44deb58c) =====
section
-- ===== recut (n1): moved from Q18A (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Assembly
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

def forwardLastExt24 : Program :=
  renameProgram (rowSwapPerm24 12) (StairSchedule.forwardLast checkpointPrimitives)

def reverseLastExt24 : Program :=
  renameProgram (rowSwapPerm24 12) (StairSchedule.reverseLast checkpointPrimitives)

end ECDSAAdd.Entrant.W4_Q1518_Assembly
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 7e920453cc3d8ac4) =====
section
-- ===== recut (n1): moved from Q18A (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Assembly
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

def entryTailSuffixQ1518 : Program :=
  hostedGroupExt24 [] true 68 100 2 ++
    renameProgram (OB5.sig 511) endPacket760DivOddLoanExt24 ++
    HalfFieldOB5.copyN

def entryLowSuffixQ1518 : Program :=
  renameProgram Prefix1590.borrow entryTailSuffixQ1518 ++
    FourScratchWindow.unprefix

end ECDSAAdd.Entrant.W4_Q1518_Assembly
end
end
end
end

-- ===== recut (n1): piece moved from Q18A (src 97124e8d8c5fd2f7) =====
section
-- ===== recut (n1): moved from Q18A (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ===== ECDSAAdd.Submission.Entrant.W4_ShadowCodec =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Assembly
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

def exitHeadPrefixQ1518 : Program :=
  HalfFieldOB5.copyN ++
    renameProgram (OB5.sig 511) endPacket760OddLoanExt24 ++
    hostedGroupExt24 [] false 68 100 2

def exitLowPrefixQ1518 : Program :=
  FourScratchWindow.clearProgram ++
    renameProgram Prefix1590.borrow exitHeadPrefixQ1518

end ECDSAAdd.Entrant.W4_Q1518_Assembly
end
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_ContractsA1 (src d1f37a9a029312e0) =====
section
-- ===== recut (n1): moved from W4_Q1518_ContractsA1 (1 decl(s)) =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_ContractsA1
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge W4_Q1518_Assembly

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

open private
  ECDSAAdd.Entrant.Stair44WalkSites.tick_sites
  ECDSAAdd.Entrant.Stair44WalkSites.packet_sites
  from ECDSAAdd.Submission.Entrant.StairSideA

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

-- (recut) was: open private ... from Mixed20D

-- (recut) dropped: open Shadow20.MergeCut (reverseLowerRel revF_19 revFacts_of) (DEAD or above Mixed20D)
-- (recut) dropped: open WindowPhysical (firstDom restDom) (DEAD or above Mixed20D)
open Stair44WalkSites (tick_sites packet_sites)

attribute [local irreducible] wires renameProgram GatePhysical

theorem pieceOK_phase_of_good1518 {P : Program}
    (h : ∀ q ∈ wires P, good1518B (StairPlaceFast.phasePlaceB q) = true) :
    PieceOK holes68 PP P := by
  apply pieceOK_of_good1518
  intro q hq
  rw [show PP q = StairPlaceFast.phasePlaceB q from StairPlaceFast.phasePlace_eqB q]
  exact h q hq

end ECDSAAdd.Entrant.W4_Q1518_ContractsA1
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_ContractsA1 (src a30f43118a28ec4a) =====
section
-- ===== recut (n1): moved from W4_Q1518_ContractsA1 (1 decl(s)) =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_ContractsA1
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge W4_Q1518_Assembly

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

open private
  ECDSAAdd.Entrant.Stair44WalkSites.tick_sites
  ECDSAAdd.Entrant.Stair44WalkSites.packet_sites
  from ECDSAAdd.Submission.Entrant.StairSideA

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

-- (recut) was: open private ... from Mixed20D

-- (recut) dropped: open Shadow20.MergeCut (reverseLowerRel revF_19 revFacts_of) (DEAD or above Mixed20D)
-- (recut) dropped: open WindowPhysical (firstDom restDom) (DEAD or above Mixed20D)
open Stair44WalkSites (tick_sites packet_sites)

attribute [local irreducible] wires renameProgram GatePhysical

theorem packW_hist_range (d : Bool) (s t : Nat) (h10 : 10 ≤ t ∧ t ≤ 511) (hs : s ≤ 511)
    (hdue : History5.packDue t = true) (q : Nat) (hlo : 1044 ≤ q) (hhi : q ≤ 1300) :
    (q ∈ wires (Shadow20.MixedWindow.packW d s t) → 1044 + (t - 5) ≤ q ∧ q ≤ 1044 + (t - 1)) ∧
    (q ∈ wires (Shadow20.MixedWindow.unpackW d s t) → 1044 + (t - 5) ≤ q ∧ q ≤ 1044 + (t - 1)) := by
  have hc := WindowCovered.pack_cells d t h10.1 hdue
  constructor <;> intro hq <;>
    simp only [Shadow20.MixedWindow.packW, Shadow20.MixedWindow.unpackW, renameProgram_support] at hq <;>
    obtain ⟨x, hx, hxq⟩ := Finset.mem_image.mp hq <;>
    subst hxq
  · obtain ⟨r, hr1, hr2, hr⟩ := hc.1 x hx
    unfold OB5.sig at hlo hhi ⊢
    rcases hr with rfl | rfl <;> simp only [base, Wire] at hlo hhi ⊢ <;> split_ifs at hlo hhi ⊢ <;> omega
  · obtain ⟨r, hr1, hr2, hr⟩ := hc.2 x hx
    unfold OB5.sig at hlo hhi ⊢
    rcases hr with rfl | rfl <;> simp only [base, Wire] at hlo hhi ⊢ <;> split_ifs at hlo hhi ⊢ <;> omega

end ECDSAAdd.Entrant.W4_Q1518_ContractsA1
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_ContractsA3 (src a8cf7a4a56ad2934) =====
section
-- ===== recut (n1): moved from W4_Q1518_ContractsA3 (1 decl(s)) =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_ContractsA3
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairPhysicalLayout StairSiteAvoidance StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge W4_Q1518_Assembly

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

-- (recut) dropped: open Shadow20.MergeCut (reverseLowerRel revFacts_of) (DEAD or above Mixed20D)

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount
  ECDSAAdd.measurementCount Challenge.gateSlots


-- (from dev module Q18H)
theorem packetExt24_vs_oddPacket (d : Bool) (dNew dOld j : Nat)
    (hlo : 6 ≤ dNew) (hhi : dNew ≤ 68) (hd0 : dOld ∈ FoldLoanTop.depths) :
    toffoliCount (packetExt24 d dNew j) + 20 * dOld =
      toffoliCount (OddFullPass.P1LifeLoan.packet d dOld j) + 20 * dNew ∧
    measurementCount (packetExt24 d dNew j) + 20 * dOld =
      measurementCount (OddFullPass.P1LifeLoan.packet d dOld j) + 20 * dNew := by
  have h1 := hostedGroupExt24_vs_oddHosted [] OddFullPass.P1LifeLoan.hostPlan1542 d dNew dOld j 1 hlo hhi hd0
  cases d <;> simpa only [hostedGroupExt24, placedGroupsExt24, groupsExt24,
    OddFullPass.P1LifeLoan.hostedGroup, OddFullPass.P1LifeLoan.placedGroups, OddFullPass.P1LifeLoan.groups,
    PacketSequence.program, Bool.false_eq_true, if_false, if_true, List.append_nil, List.nil_append,
    Nat.mul_one,
    (StairLoan.rebindMany_counts _ _ _).1, (StairLoan.rebindMany_counts _ _ _).2,
    (renameProgram_counts _ _).1, (renameProgram_counts _ _).2] using h1

end ECDSAAdd.Entrant.W4_Q1518_ContractsA3
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_ContractsA3 (src 6be2e5d323baad07) =====
section
-- ===== recut (n1): moved from W4_Q1518_ContractsA3 (1 decl(s)) =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_ContractsA3
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairPhysicalLayout StairSiteAvoidance StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge W4_Q1518_Assembly

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

-- (recut) dropped: open Shadow20.MergeCut (reverseLowerRel revFacts_of) (DEAD or above Mixed20D)

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount
  ECDSAAdd.measurementCount Challenge.gateSlots


-- (from dev module Q18H)
theorem hostedGroupExt24_vs_odd (hs : List Wire) (d : Bool) (dNew dOld start len : Nat)
    (hlo : 6 ≤ dNew) (hhi : dNew ≤ 68) (hd0 : dOld ∈ FoldLoanTop.depths) :
    toffoliCount (hostedGroupExt24 hs d dNew start len) + 20 * dOld * len =
      toffoliCount (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 d dOld start len) +
        20 * dNew * len ∧
    measurementCount (hostedGroupExt24 hs d dNew start len) + 20 * dOld * len =
      measurementCount (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 d dOld start len) +
        20 * dNew * len := by
  unfold hostedGroupExt24 placedGroupsExt24 groupsExt24
    OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.placedGroups OddFullPass.P1LifeLoan.groups
  simp (config := { implicitDefEqProofs := false }) only [(StairLoan.rebindMany_counts _ _ _).1, (StairLoan.rebindMany_counts _ _ _).2,
    (renameProgram_counts _ _).1, (renameProgram_counts _ _).2]
  induction len generalizing start with
  | zero => simp [PacketSequence.program]
  | succ n ih =>
    have hp := packetExt24_vs_oddPacket d dNew dOld start hlo hhi hd0
    have ht := ih (start + 1)
    cases d <;> simp (config := { implicitDefEqProofs := false }) only [PacketSequence.program, Bool.false_eq_true, if_false, if_true,
      toffoliCount_append, measurementCount_append, Nat.mul_succ] <;> omega

end ECDSAAdd.Entrant.W4_Q1518_ContractsA3
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_ContractsA3 (src 523633ad3a0a6750) =====
section
-- ===== recut (n1): moved from W4_Q1518_ContractsA3 (1 decl(s)) =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_ContractsA3
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairPhysicalLayout StairSiteAvoidance StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge W4_Q1518_Assembly

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

-- (recut) dropped: open Shadow20.MergeCut (reverseLowerRel revFacts_of) (DEAD or above Mixed20D)

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount
  ECDSAAdd.measurementCount Challenge.gateSlots


-- (from dev module Q18H)
theorem seg87_counts :
    toffoliCount forwardSeg87To62Ext24 =
      toffoliCount (StairSchedule.forwardSegment checkpointPrimitives 87 62 425 450) ∧
    measurementCount forwardSeg87To62Ext24 =
      measurementCount (StairSchedule.forwardSegment checkpointPrimitives 87 62 425 450) ∧
    Challenge.gateSlots forwardSeg87To62Ext24 =
      Challenge.gateSlots (StairSchedule.forwardSegment checkpointPrimitives 87 62 425 450) + 24 ∧
    toffoliCount reverseSeg87To62Ext24 =
      toffoliCount (StairSchedule.reverseSegment checkpointPrimitives 87 62 425 450) ∧
    measurementCount reverseSeg87To62Ext24 =
      measurementCount (StairSchedule.reverseSegment checkpointPrimitives 87 62 425 450) ∧
    Challenge.gateSlots reverseSeg87To62Ext24 =
      Challenge.gateSlots (StairSchedule.reverseSegment checkpointPrimitives 87 62 425 450) + 24 := by
  obtain ⟨-, hft, hfm, hfs, hrt, hrm, hrs⟩ := move12_counts
  have ha : 425 + 1 = 426 := rfl
  have hb : 450 - 425 - 1 = 24 := rfl
  simp (config := { implicitDefEqProofs := false }) only [forwardSeg87To62Ext24, reverseSeg87To62Ext24, StairSchedule.forwardSegment,
    StairSchedule.reverseSegment, ha, hb, toffoliCount_append, measurementCount_append, Challenge.gateSlots_append,
    (renameProgram_counts _ _).1, (renameProgram_counts _ _).2, Baselines.rename_gateSlots,
    hft, hfm, hfs, hrt, hrm, hrs]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

end ECDSAAdd.Entrant.W4_Q1518_ContractsA3
end
end
end

-- ===== recut (n1): piece moved from Wave3Initial (src 328ff26cbaa42049) =====
section
-- ===== recut (n1): moved from Wave3Initial (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

-- ==== room: Wave3Initial lines 12154..18758 ====
section
set_option linter.constructorNameAsVariable false


section
section
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace ECDSAAdd.Entrant.W3_ContractsB2
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
-- (recut) dropped namespace(s) from the next open (DEAD or above Mixed20D): StockArchiveBanks
open StairPacket
-- (recut) dropped namespace(s) from the next open (DEAD or above Mixed20D): W3_Walk395 W3_OuterSquare W3_Assembly
open W3_Roles W3_ContractsA W3_ContractsB1

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

-- (recut) dropped: open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedChain425 (chunk1_checked) (DEAD or above Mixed20D)
-- (recut) dropped: open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedChain425 (chunk2_checked) (DEAD or above Mixed20D)
-- (recut) dropped: open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedChain425 (chunk3_checked) (DEAD or above Mixed20D)
-- (recut) dropped: open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedChain425 (chunk4_checked) (DEAD or above Mixed20D)
-- (recut) dropped: open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedChain425 (step15E_next_checked) (DEAD or above Mixed20D)
-- (recut) dropped from open private (now above Mixed20D): step15E_last_checked chunk7_checked watch15E_congrPlus from MainW3

attribute [local irreducible] run measurementCount wires renameProgram
  StairPhysicalLayout.phaseRelabel
  ReducedWindowArchives.load0 ReducedWindowArchives.load1
  ReducedWindowArchives.restore0 ReducedWindowArchives.restore1

theorem s395_exit_from_prefix_b2_finite_15 :
    StairWireCheck.allSites (fun w => (List.map (fun k => OB5.sig 395 (History5.historyMap base 380 k)) (List.finRange 10)).contains w) (Shadow20.MixedWindow.packW true 395 385) = true := by
  decide +kernel

end ECDSAAdd.Entrant.W3_ContractsB2
end
end
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_LoanProofs1 (src 25b0d8297c94f1af) =====
section
-- ===== recut (n1): moved from W4_Q1518_LoanProofs1 (1 decl(s)) =====
section
section
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_LoanProofs1
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
-- (recut) dropped namespace(s) from the next open (DEAD or above Mixed20D): StockArchiveBanks
open StairPacket StairLoan
open W4_Q1518_Walk380 W4_Q1518_LoanDefs

open private
  ECDSAAdd.Entrant.StairLoanForwardB.loan_comparator_window_eq
  ECDSAAdd.Entrant.StairLoanForwardB.cmp_q6_geometry
  ECDSAAdd.Entrant.StairLoanForwardB.cmp_head_drop
  ECDSAAdd.Entrant.StairLoanForwardB.cmp_q6_comparator_nodup
  ECDSAAdd.Entrant.StairLoanForwardB.cmp_q6_spine_member
  ECDSAAdd.Entrant.StairLoanForwardB.cmp_q6_clean
  from ECDSAAdd.Submission.Entrant.FullLogic
open private
  ECDSAAdd.Entrant.OddFullPass.P1LifeLoan.swapRY
  ECDSAAdd.Entrant.OddFullPass.P1LifeLoan.swapRY_invol
  ECDSAAdd.Entrant.OddFullPass.P1LifeLoan.rename_compareLoan_eq
  ECDSAAdd.Entrant.OddFullPass.P1LifeLoan.compareLoan_wires_symm
  from ECDSAAdd.Submission.Entrant.OddField
-- n1: open private block dropped (all names public on late450)

open StairLoanForwardB (loan_comparator_window_eq cmp_q6_geometry cmp_head_drop
  cmp_q6_comparator_nodup cmp_q6_spine_member cmp_q6_clean)
open OddFullPass.P1LifeLoan (swapRY swapRY_invol rename_compareLoan_eq compareLoan_wires_symm)
-- (recut) dropped: open OddFullPassBridge (basePacketWith packet_with_cut_frame mem_L760_r_iff mem_L760_y_iff mem_L760_carry_iff mem_q6Carry255_drop1_iff mem_mappedWires_read) (DEAD or above Mixed20D)

attribute [local irreducible] run measurementCount wires renameProgram toffoliCount

theorem basePacketExt24_readSites_support (divide : Bool) (d : Nat) (hd : d = 0 ∨ (6 ≤ d ∧ d ≤ 68))
    (k : Nat) (hk : k < 102) :
    wires (basePacketExt24 divide d k) ⊆ FrontierReplay1591.readSites (5 * k) := by
  have hchk_w1 : (List.range 102).all (fun j => Nat.ble 512 (w1Ext24 j) && Nat.ble (w1Ext24 j) 764) = true := by
    decide +kernel
  have hmem_ids : ∀ x : Nat, 512 ≤ x ∧ x < 765 → x ∈ Q6EndpointCell.ids := fun x hx => by
    unfold Q6EndpointCell.ids
    simp only [List.mem_append, List.mem_range'_1]
    exact Or.inl (Or.inr ⟨hx.1, by omega⟩)
  have h719_id : (719 : Nat) ∈ Q6EndpointCell.ids := hmem_ids 719 ⟨by omega, by omega⟩
  have hpc_in : packetCarryExt24 k ∈ FrontierReplay1591.readSites (5 * k) := by
    have h0 := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hchk_w1 k (List.mem_range.mpr hk))
    exact RouteA.Rolling1588.route_id_read k (w1Ext24 k) (hmem_ids _ ⟨Nat.ble_eq.mp h0.1, by have := Nat.ble_eq.mp h0.2; omega⟩)
  have h719 : base 719 ∈ FrontierReplay1591.readSites (5 * k) :=
    RouteA.Rolling1588.route_id_read k 719 h719_id
  have hbody : wires (half760OddLoan24 d divide) ⊆ FrontierReplay1591.readSites (5 * k) :=
    Finset.Subset.trans (RouteA.Rolling1588.body_ids_support _ (half760OddLoan24_support d divide hd))
      (RouteA.Rolling1588.route_fieldIds_read k)
  have hhw : ∀ a h, a < 5 → h < 5 →
      wires (halfWindowExt24 divide d k a h) ⊆ FrontierReplay1591.readSites (5 * k) := by
    intro a h ha hh
    have hsw : wires (renameProgram (Equiv.swap (base 719) (Rolling1588.s k h)) (half760OddLoan24 d divide)) ⊆
        FrontierReplay1591.readSites (5 * k) :=
      RouteA.Rolling1588.route_rename_swap_support _ _ _ _ hbody h719
        (RouteA.Rolling1588.route_history_read k h hh).2
    have hlw := ControlLoan1589.loanWindow_support (Rolling1588.g k a) (base 2409) (packetCarryExt24 k)
      (renameProgram (Equiv.swap (base 719) (Rolling1588.s k h)) (half760OddLoan24 d divide))
    refine Finset.Subset.trans hlw (Finset.union_subset ?_ ?_)
    · intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact (RouteA.Rolling1588.route_history_read k a ha).1
      · exact RouteA.Rolling1588.route_flag_read k
    · intro q hq
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
      by_cases h1 : u = packetCarryExt24 k
      · subst h1; rw [Equiv.swap_apply_left]; exact (RouteA.Rolling1588.route_history_read k a ha).1
      · by_cases h2 : u = Rolling1588.g k a
        · subst h2; rw [Equiv.swap_apply_right]; exact hpc_in
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hsw hu
  have hsubL : ∀ {P Q : Program} {S : Finset Wire}, wires (P ++ Q) ⊆ S → wires P ⊆ S := fun h =>
    Finset.Subset.trans (by rw [wires_append]; exact Finset.subset_union_left) h
  have hsubR : ∀ {P Q : Program} {S : Finset Wire}, wires (P ++ Q) ⊆ S → wires Q ⊆ S := fun h =>
    Finset.Subset.trans (by rw [wires_append]; exact Finset.subset_union_right) h
  have hsub2 : ∀ {P Q : Program} {S : Finset Wire}, wires P ⊆ S → wires Q ⊆ S → wires (P ++ Q) ⊆ S :=
    fun hP hQ => by rw [wires_append]; exact Finset.union_subset hP hQ
  have hswBody : ∀ a, a < 5 →
      wires (SW.selW (Rolling1588.s k a) (base 2409) FrontierSW1591.swapBody) ⊆
        FrontierReplay1591.readSites (5 * k) := by
    intro a ha
    have hc := RouteA.Rolling1588.cell_read_support divide k a 2 hk ha (by decide)
    cases divide
    · exact hsubL hc
    · exact hsubR hc
  have hcell : ∀ a h, a < 5 → h < 5 →
      wires (cellExt24 divide d k a h) ⊆ FrontierReplay1591.readSites (5 * k) := by
    intro a h ha hh
    cases divide
    · exact hsub2 (hswBody a ha) (hhw a h ha hh)
    · exact hsub2 (hhw a h ha hh) (hswBody a ha)
  have hbp := RouteA.Rolling1588.basePacket_readSites_support divide k hk
  have hc3 := hcell 3 2 (by decide) (by decide)
  have hc4 := hcell 4 2 (by decide) (by decide)
  cases divide
  · have hdef : RouteA.Rolling1588.basePacket false k =
        (Rolling1588.onPacket k (Rolling1588.dp ++ ParityCodec5New.untwist) ++
          ((((((RouteA.Rolling1588.cell false k 4 2 ++ Rolling1588.onPacket k Rolling1588.bridge5) ++
            RouteA.Rolling1588.cell false k 3 2) ++ RouteA.Rolling1588.cell false k 4 2) ++
            Rolling1588.onPacket k Rolling1588.bridge7inv) ++
            RouteA.Rolling1588.cell false k 4 2) ++ RouteA.Rolling1588.cell false k 3 2)) ++
        Rolling1588.onPacket k (ParityCodec5New.twist ++ Rolling1588.ep) := rfl
    rw [hdef] at hbp
    have hL1 := hsubL hbp
    have hon_open := hsubL hL1
    have hmid := hsubR hL1
    have hon_close := hsubR hbp
    have hbr5 : wires (Rolling1588.onPacket k Rolling1588.bridge5) ⊆ FrontierReplay1591.readSites (5 * k) :=
      hsubR (hsubL (hsubL (hsubL (hsubL (hsubL hmid)))))
    have hbr7i : wires (Rolling1588.onPacket k Rolling1588.bridge7inv) ⊆ FrontierReplay1591.readSites (5 * k) :=
      hsubR (hsubL (hsubL hmid))
    have hdef2 : basePacketExt24 false d k =
        (Rolling1588.onPacket k (Rolling1588.dp ++ ParityCodec5New.untwist) ++
          ((((((cellExt24 false d k 4 2 ++ Rolling1588.onPacket k Rolling1588.bridge5) ++
            cellExt24 false d k 3 2) ++ cellExt24 false d k 4 2) ++
            Rolling1588.onPacket k Rolling1588.bridge7inv) ++
            cellExt24 false d k 4 2) ++ cellExt24 false d k 3 2)) ++
        Rolling1588.onPacket k (ParityCodec5New.twist ++ Rolling1588.ep) := rfl
    rw [hdef2]
    exact hsub2 (hsub2 hon_open (hsub2 (hsub2 (hsub2 (hsub2 (hsub2 (hsub2 hc4 hbr5) hc3) hc4) hbr7i) hc4) hc3)) hon_close
  · have hdef : RouteA.Rolling1588.basePacket true k =
        (Rolling1588.onPacket k (Rolling1588.dp ++ ParityCodec5New.untwist) ++
          ((((((RouteA.Rolling1588.cell true k 3 2 ++ RouteA.Rolling1588.cell true k 4 2) ++
            Rolling1588.onPacket k Rolling1588.bridge7) ++
            RouteA.Rolling1588.cell true k 4 2) ++ RouteA.Rolling1588.cell true k 3 2) ++
            Rolling1588.onPacket k Rolling1588.bridge5) ++
            (if k = 84 then RouteA.Rolling1588.cellWith true (P1Life.dend (base 760) base (base 2409)) k 4 2
             else RouteA.Rolling1588.cell true k 4 2))) ++
        Rolling1588.onPacket k (ParityCodec5New.twist ++ Rolling1588.ep) := rfl
    rw [hdef] at hbp
    have hL1 := hsubL hbp
    have hon_open := hsubL hL1
    have hmid := hsubR hL1
    have hon_close := hsubR hbp
    have hbr7 : wires (Rolling1588.onPacket k Rolling1588.bridge7) ⊆ FrontierReplay1591.readSites (5 * k) :=
      hsubR (hsubL (hsubL (hsubL (hsubL hmid))))
    have hbr5 : wires (Rolling1588.onPacket k Rolling1588.bridge5) ⊆ FrontierReplay1591.readSites (5 * k) :=
      hsubR (hsubL hmid)
    have hdef2 : basePacketExt24 true d k =
        (Rolling1588.onPacket k (Rolling1588.dp ++ ParityCodec5New.untwist) ++
          ((((((cellExt24 true d k 3 2 ++ cellExt24 true d k 4 2) ++
            Rolling1588.onPacket k Rolling1588.bridge7) ++
            cellExt24 true d k 4 2) ++ cellExt24 true d k 3 2) ++
            Rolling1588.onPacket k Rolling1588.bridge5) ++ cellExt24 true d k 4 2)) ++
        Rolling1588.onPacket k (ParityCodec5New.twist ++ Rolling1588.ep) := rfl
    rw [hdef2]
    exact hsub2 (hsub2 hon_open (hsub2 (hsub2 (hsub2 (hsub2 (hsub2 (hsub2 hc3 hc4) hbr7) hc4) hc3) hbr5) hc4)) hon_close


end ECDSAAdd.Entrant.W4_Q1518_LoanProofs1
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_ShadowSpec (src b44cb877405280a4) =====
section
-- ===== recut (n1): moved from W4_Q1518_ShadowSpec (3 decl(s)) =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_ShadowSpec
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed
open W4_ShadowCodec W4_ShadowCodecBridge W4_Q1518_Walk380 W4_Q1518_ShadowBridge

/-- Oriented (`g = false`) shadow state on layout `L` (exact state after `lowOrientCut` + `phaseBMove`!). -/
structure OrientedShadow (L : W4_ShadowCodec.Layout) (B m : Nat) (f3 f4 sgn : Wire)
    (u v : Nat) (σ : Bool) (b : BasisState) : Prop where
  hsgn : b sgn = σ
  hf3 : b f3 = decide (2 ^ (m + 1) ≤ u + v)
  hf4 : b f4 = (decide (2 ^ (m + 1) ≤ u + v) && decide (2 ^ m ≤ u - σ.toNat))
  hSlo : W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.S (m + 2)) b = (u + v) % 2 ^ (m + 2)
  hDlo : W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.D (m + 2)) b = (if σ then 2 ^ (B + 1) - u else u) % 2 ^ (m + 2)
  hShi : ∀ q ∈ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 2), b q = false
  hDhi : W4_ShadowCodec.regValue (W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 2)) b = (u + v) / 2 ^ (m + 2)
  hC0 : ∀ q ∈ W4_ShadowCodec.reg L.C (m + 2), b q = false

/-- Codec-midpoint state (without any `letter` wire — exact input/output of `packDec` / `unpackDecOpt`!). -/
structure CodecMidG0 (L : W4_ShadowCodec.Layout) (B m : Nat) (sgn : Wire)
    (u v : Nat) (σ : Bool) (b : BasisState) : Prop where
  hsgn0 : b sgn = false
  hS : W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.S B) b = v - 1
  hDlo : W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.D (B - 1)) b = u - σ.toNat
  hDsign : b (L.D (B - 1)) = σ
  hC0 : ∀ q ∈ W4_ShadowCodec.reg L.C (m + 2), b q = false

theorem reg_split_at_ss (f : Nat → Wire) (n k : Nat) (hk : k ≤ n) :
    W4_ShadowCodec.reg f n = W4_ShadowCodec.reg f k ++ W4_ShadowCodec.railSegment f k (n - k) := by
  rw [W4_ShadowCodec.reg_eq_railSegment, W4_ShadowCodec.reg_eq_railSegment]
  have h := W4_ShadowCodec.railSegment_append f 0 k (n - k)
  rw [Nat.zero_add, show k + (n - k) = n by omega] at h
  exact h

end ECDSAAdd.Entrant.W4_Q1518_ShadowSpec
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_ShadowSpec (src ea408b6dde274b48) =====
section
-- ===== recut (n1): moved from W4_Q1518_ShadowSpec (8 decl(s)) =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_ShadowSpec
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed
open W4_ShadowCodec W4_ShadowCodecBridge W4_Q1518_Walk380 W4_Q1518_ShadowBridge

theorem reg_split_m2_ss (f : Nat → Wire) (B m : Nat) (hBm : m + 3 ≤ B) :
    W4_ShadowCodec.reg f B = W4_ShadowCodec.reg f (m + 2) ++ W4_ShadowCodec.railSegment f (m + 2) (B - m - 2) := by
  simpa [Nat.sub_sub] using reg_split_at_ss f B (m + 2) (by omega)

theorem railSegment_split_top_ss (f : Nat → Wire) (B m : Nat) (hBm : m + 3 ≤ B) :
    W4_ShadowCodec.railSegment f (m + 2) (B - m - 2) =
      W4_ShadowCodec.railSegment f (m + 2) (B - m - 3) ++ [f (B - 1)] := by
  have h1 : B - m - 2 = (B - m - 3) + 1 := by omega
  have h2 : m + 2 + (B - m - 3) = B - 1 := by omega
  rw [h1, W4_ShadowCodec.railSegment_append]
  congr 1
  simp [W4_ShadowCodec.railSegment, h2]

theorem reg_B1_split_m_ss (f : Nat → Wire) (B m : Nat) (hBm : m + 3 ≤ B) :
    W4_ShadowCodec.reg f (B - 1) = W4_ShadowCodec.reg f (m + 2) ++ W4_ShadowCodec.railSegment f (m + 2) (B - m - 3) := by
  have h := reg_split_at_ss f (B - 1) (m + 2) (by omega)
  rwa [show B - 1 - (m + 2) = B - m - 3 by omega] at h

theorem reg_B_split_top_ss (f : Nat → Wire) (B : Nat) (hB : 1 ≤ B) :
    W4_ShadowCodec.reg f B = W4_ShadowCodec.reg f (B - 1) ++ [f (B - 1)] := by
  have h := reg_split_at_ss f B (B - 1) (by omega)
  rw [show B - (B - 1) = 1 by omega] at h; simpa [W4_ShadowCodec.railSegment] using h

theorem regValue_lsb_ss (f : Nat → Wire) (n : Nat) (hn : 1 ≤ n) (b : BasisState) :
    (b (f 0)).toNat = W4_ShadowCodec.regValue (W4_ShadowCodec.reg f n) b % 2 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [W4_ShadowCodec.reg_eq_railSegment, W4_ShadowCodec.railSegment_succ, W4_ShadowCodec.regValue_cons]
    cases b (f 0) <;> simp

theorem regValue_bit_ss (f : Nat → Wire) (n k : Nat) (hk : k < n) (b : BasisState) :
    (b (f k)).toNat = (W4_ShadowCodec.regValue (W4_ShadowCodec.reg f n) b / 2 ^ k) % 2 := by
  have hs := reg_split_at_ss f n k (by omega)
  have hs2 : W4_ShadowCodec.railSegment f k (n - k) =
      f k :: W4_ShadowCodec.railSegment f (k + 1) (n - k - 1) := by
    conv_lhs => rw [show n - k = (n - k - 1) + 1 by omega, W4_ShadowCodec.railSegment_succ]
  rw [hs, hs2, W4_ShadowCodec.regValue_append, W4_ShadowCodec.reg_length, W4_ShadowCodec.regValue_cons]
  have hlt : W4_ShadowCodec.regValue (W4_ShadowCodec.reg f k) b < 2 ^ k := by
    simpa [W4_ShadowCodec.reg_length] using W4_ShadowCodec.regValue_lt (W4_ShadowCodec.reg f k) b
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlt, Nat.zero_add]
  cases b (f k) <;> simp

theorem all_false_of_regValue_zero_ss (ws : List Wire) (b : BasisState)
    (h0 : W4_ShadowCodec.regValue ws b = 0) : ∀ q ∈ ws, b q = false := by
  induction ws with
  | nil => intro _ h; cases h
  | cons w ws ih =>
    simp only [W4_ShadowCodec.regValue] at h0
    intro q hq; rcases List.mem_cons.mp hq with rfl | hq
    · cases hb : b q <;> simp [hb] at h0 ⊢
    · exact ih (by omega) q hq

theorem regValue_zero_of_all_false_ss (ws : List Wire) (b : BasisState)
    (h : ∀ q ∈ ws, b q = false) : W4_ShadowCodec.regValue ws b = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [W4_ShadowCodec.regValue, h w List.mem_cons_self, Bool.toNat_false,
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

end ECDSAAdd.Entrant.W4_Q1518_ShadowSpec
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_ShadowSpec (src 2fe286fe1c31a52f) =====
section
-- ===== recut (n1): moved from W4_Q1518_ShadowSpec (3 decl(s)) =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_ShadowSpec
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed
open W4_ShadowCodec W4_ShadowCodecBridge W4_Q1518_Walk380 W4_Q1518_ShadowBridge

theorem railSegment_sub_reg_ss (f : Nat → Wire) (B j n : Nat) (h : j + n ≤ B) :
    ∀ q ∈ W4_ShadowCodec.railSegment f j n, q ∈ W4_ShadowCodec.reg f B := by
  intro q hq
  simp only [W4_ShadowCodec.railSegment, List.mem_map, List.mem_range'] at hq
  obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := hq
  simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]
  exact ⟨i, by omega, rfl⟩

/-- **CORE ARBITRARY-PARITY PACK LEMMA:** `shadowPackPreG0` (`lowPackSubDec ++ routeHiPack`) on ANY
    oriented shadow state (`SkywalkAny`) with clean split flag `f4` produces exact `CodecMidG0`! -/
theorem shadowPackPreG0_to_codecMid_any (L : W4_ShadowCodec.Layout) (B m : Nat) (f4 sgn : Wire)
    (u v : Nat) (σ : Bool) (h : SkywalkAny B m u v σ) (s : State) (mt : List Bool)
    (hn : ([f4, sgn] ++ W4_ShadowCodec.reg L.S B ++ W4_ShadowCodec.reg L.D B ++ W4_ShadowCodec.reg L.C (m + 2)).Nodup)
    (hsgn : s.basis sgn = σ)
    (hSlo : W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.S (m + 2)) s.basis = (u + v) % 2 ^ (m + 2))
    (hDlo : W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.D (m + 2)) s.basis = (if σ then 2 ^ (B + 1) - u else u) % 2 ^ (m + 2))
    (hShi : ∀ q ∈ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 2), s.basis q = false)
    (hDhi : W4_ShadowCodec.regValue (W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 2)) s.basis = (u + v) / 2 ^ (m + 2))
    (hC0 : ∀ q ∈ W4_ShadowCodec.reg L.C (m + 2), s.basis q = false)
    (hflag : (s.basis f4 = true → v / 2 ^ (m + 2) = 0) ∧ (s.basis f4 = false → (u - σ.toNat) / 2 ^ (m + 2) = 0)) :
    let out := run (shadowPackPreG0 L B m f4 sgn) mt s
    out.phase = s.phase ∧
    CodecMidG0 L B m sgn u v σ out.basis ∧
    out.basis f4 = s.basis f4 ∧
    (∀ q, q ≠ sgn → q ∉ W4_ShadowCodec.reg L.S B → q ∉ W4_ShadowCodec.reg L.D B → out.basis q = s.basis q) := by
  have hBm := h.hBm
  have hnd_lp : (sgn :: (W4_ShadowCodec.reg L.S B ++ W4_ShadowCodec.reg L.D B ++ W4_ShadowCodec.reg L.C (m + 2))).Nodup := by
    apply nodup_of_subcount_ss _ _ hn; intro q; simp only [List.count_cons, List.count_append, List.count_nil]; omega
  have hS_hi0_sub : ∀ q ∈ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3), s.basis q = false := fun q hq =>
    hShi q (by rw [railSegment_split_top_ss L.S B m hBm]; exact List.mem_append_left _ hq)
  -- `S[0] ^^ D[0] = v % 2 = 1` holds for EVERY `u` (odd, even, or zero)!
  have hv_odd_bit : (s.basis (L.S 0) ^^ s.basis (L.D 0)) = true := by
    have h1 := regValue_lsb_ss L.S (m + 2) (by omega) s.basis
    have h2 := regValue_lsb_ss L.D (m + 2) (by omega) s.basis
    rw [hSlo] at h1; rw [hDlo] at h2
    have hdvd : 2 ∣ 2 ^ (m + 2) := ⟨2 ^ (m + 1), by rw [show m + 2 = (m + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]⟩
    rw [Nat.mod_mod_of_dvd _ hdvd] at h1 h2
    have hD_mod2 : (if σ then 2 ^ (B + 1) - u else u) % 2 = u % 2 := by
      cases σ
      · simp
      · simp only [↓reduceIte]
        have h2e : 2 ^ (B + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
        have hlt : u < 2 ^ (B + 1) := lt_of_lt_of_le h.hu_lt (Nat.pow_le_pow_right (by decide) (by omega))
        omega
    rw [hD_mod2] at h2
    have hv := h.hv_odd
    cases hsb : s.basis (L.S 0) <;> cases hdb : s.basis (L.D 0) <;> simp [hsb] at h1 <;> simp [hdb] at h2 <;> simp_all <;> omega
  set m1 := mt.take (measurementCount (lowPackSubDec L B m sgn))
  set m2 := mt.drop (measurementCount (lowPackSubDec L B m sgn))
  set s1 := run (lowPackSubDec L B m sgn) m1 s
  have hlp := lowPackSubDec_run L B m sgn s m1 hBm hnd_lp hS_hi0_sub hC0 hv_odd_bit
  have hflip := signed_low_flip_any B m u σ hBm h.hu_lt h.hzero
  have hsub := shadow_sub_lo_hi_any m u v σ h.hzero
  have hv_pos : 1 ≤ v := by have := h.hv_odd; omega
  have hv_m_pos : 1 ≤ v % 2 ^ (m + 2) := by
    have hdvd : 2 ∣ 2 ^ (m + 2) := ⟨2 ^ (m + 1), by rw [show m + 2 = (m + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]⟩
    have : (v % 2 ^ (m + 2)) % 2 = 1 := by rw [Nat.mod_mod_of_dvd v hdvd]; exact h.hv_odd
    omega
  have hv_sub_mod : (v - 1) % 2 ^ (m + 2) = v % 2 ^ (m + 2) - 1 := by
    have hv_eq : v - 1 = (v % 2 ^ (m + 2) - 1) + 2 ^ (m + 2) * (v / 2 ^ (m + 2)) := by
      have := Nat.div_add_mod v (2 ^ (m + 2)); omega
    rw [hv_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt v (Nat.two_pow_pos (m + 2)); omega)]
  have hv_sub_div : (v - 1) / 2 ^ (m + 2) = v / 2 ^ (m + 2) := by
    have hv_eq : v - 1 = (v % 2 ^ (m + 2) - 1) + 2 ^ (m + 2) * (v / 2 ^ (m + 2)) := by
      have := Nat.div_add_mod v (2 ^ (m + 2)); omega
    rw [hv_eq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (m + 2)),
        Nat.div_eq_of_lt (by have := Nat.mod_lt v (Nat.two_pow_pos (m + 2)); omega)]; omega
  have hSlo1 : W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.S (m + 2)) s1.basis = (v - 1) % 2 ^ (m + 2) := by
    have h1 := hlp.2.2.1; dsimp only at h1 hflip hsub
    rw [hSlo, hDlo, hsgn, hflip, hsub.1] at h1
    change W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.S (m + 2)) s1.basis + 1 = v % 2 ^ (m + 2) at h1
    omega
  have hDlo1 : W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.D (m + 2)) s1.basis = (u - σ.toNat) % 2 ^ (m + 2) := by
    have h1 := hlp.2.2.2.1; dsimp only at h1 hflip; rw [hDlo, hsgn, hflip] at h1; exact h1
  have hDhi1 : W4_ShadowCodec.regValue (W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 2)) s1.basis =
      (u - σ.toNat) / 2 ^ (m + 2) + v / 2 ^ (m + 2) := by
    have h1 := hlp.2.2.2.2.1; dsimp only at h1 hflip hsub
    rw [hSlo, hDlo, hDhi, hsgn, hflip, hsub.2.1] at h1
    have hlt_hi : (u - σ.toNat) / 2 ^ (m + 2) + v / 2 ^ (m + 2) < 2 ^ (B - m - 3) := by
      have hpow : 2 ^ (m + 2) * 2 ^ (B - m - 3) = 2 ^ (B - 1) := by rw [← Nat.pow_add]; congr 1; omega
      have hxu : u - σ.toNat < 2 ^ (B - 1) := by have := h.hu_lt; omega
      have hvu : v < 2 ^ (B - 1) := h.hv_lt
      rcases hflag with ⟨hfT, hfF⟩
      by_cases hfb : s.basis f4 = true
      · rw [hfT hfb, Nat.add_zero]
        exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [Nat.mul_comm, hpow]; exact hxu)
      · have hff : s.basis f4 = false := by cases hb : s.basis f4 <;> simp_all
        rw [hfF hff, Nat.zero_add]
        exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [Nat.mul_comm, hpow]; exact hvu)
    have h2lt : 2 ^ (B - m - 3) < 2 ^ (B - m - 2) := Nat.pow_lt_pow_right (by decide) (by omega)
    have hsimp : ∀ X K b : Nat, X + b + K - b = X + K := fun X K b => by omega
    rw [hsimp, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1
    exact h1
  have hDB1_s1 : s1.basis (L.D (B - 1)) = false ∧
      W4_ShadowCodec.regValue (W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3)) s1.basis =
        (u - σ.toNat) / 2 ^ (m + 2) + v / 2 ^ (m + 2) := by
    have hsp := railSegment_split_top_ss L.D B m hBm
    rw [hsp, W4_ShadowCodec.regValue_append, W4_ShadowCodec.railSegment_length, W4_ShadowCodec.regValue,
        W4_ShadowCodec.regValue, Nat.mul_zero, Nat.add_zero] at hDhi1
    have hlt_hi : (u - σ.toNat) / 2 ^ (m + 2) + v / 2 ^ (m + 2) < 2 ^ (B - m - 3) := by
      have hpow : 2 ^ (m + 2) * 2 ^ (B - m - 3) = 2 ^ (B - 1) := by rw [← Nat.pow_add]; congr 1; omega
      by_cases hfb : s.basis f4 = true
      · rw [hflag.1 hfb, Nat.add_zero]
        exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [Nat.mul_comm, hpow]; have := h.hu_lt; omega)
      · have hff : s.basis f4 = false := by cases hb : s.basis f4 <;> simp_all
        rw [hflag.2 hff, Nat.zero_add]
        exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [Nat.mul_comm, hpow]; exact h.hv_lt)
    cases hdb : s1.basis (L.D (B - 1))
    · simp [hdb] at hDhi1; exact ⟨rfl, hDhi1⟩
    · simp [hdb] at hDhi1; omega
  have hnot_in_S_D : ∀ q, q ∈ ([f4, sgn] ++ W4_ShadowCodec.reg L.C (m + 2)) →
      q ∉ W4_ShadowCodec.reg L.S (m + 2) ∧ q ∉ W4_ShadowCodec.reg L.D B := by
    intro q hq
    have hcnt := List.nodup_iff_count_le_one.mp hn q
    simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
    have hq_pos := List.count_pos_iff.mpr hq
    simp only [List.count_cons, List.count_append, List.count_nil] at hq_pos
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have hS : 1 ≤ (W4_ShadowCodec.reg L.S B).count q :=
        List.count_pos_iff.mpr (by rw [reg_split_m2_ss L.S B m hBm]; exact List.mem_append_left _ hm)
      omega
    · have hD := List.count_pos_iff.mpr hm; omega
  have hs1_f4 : s1.basis f4 = s.basis f4 :=
    hlp.2.2.2.2.2 f4 (hnot_in_S_D f4 (by simp)).1 (hnot_in_S_D f4 (by simp)).2
  have hs1_sgn : s1.basis sgn = σ := by
    rw [hlp.2.2.2.2.2 sgn (hnot_in_S_D sgn (by simp)).1 (hnot_in_S_D sgn (by simp)).2, hsgn]
  have hs1_Shi : ∀ q ∈ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 2), s1.basis q = false := by
    intro q hq
    have hcnt := List.nodup_iff_count_le_one.mp hn q
    simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
    have hSsplit := reg_split_m2_ss L.S B m hBm
    have hqS : q ∉ W4_ShadowCodec.reg L.S (m + 2) := fun hm => by
      rw [hSsplit, List.count_append] at hcnt
      have := List.count_pos_iff.mpr hm; have := List.count_pos_iff.mpr hq; omega
    have hqD : q ∉ W4_ShadowCodec.reg L.D B := fun hm => by
      have : 1 ≤ (W4_ShadowCodec.reg L.S B).count q := List.count_pos_iff.mpr (by rw [hSsplit]; exact List.mem_append_right _ hq)
      have := List.count_pos_iff.mpr hm; omega
    rw [hlp.2.2.2.2.2 q hqS hqD, hShi q hq]
  -- Now run `routeHiPack L B m f4 sgn` on `s1`!
  unfold shadowPackPreG0
  rw [run_append]
  change let out := run (routeHiPack L B m f4 sgn) m2 s1; _
  unfold routeHiPack
  have hmeas0_loop : measurementCount (routeHiLoopPack L.S L.D f4 (m + 2) (B - m - 3)) = 0 :=
    (routeHiLoopPack_counts L.S L.D f4 (m + 2) (B - m - 3)).2
  set s2 := run [.X f4] [] s1
  have hs2_f4 : s2.basis f4 = !s.basis f4 := by simp [s2, run, writeBit, Function.update, hs1_f4]
  have hs2_oth : ∀ q, q ≠ f4 → s2.basis q = s1.basis q := fun q hq => by simp [s2, run, writeBit, Function.update, hq]
  have hnd_loop : (f4 :: (W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3) ++
      W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3))).Nodup := by
    apply nodup_of_subcount_ss _ _ hn; intro q; simp only [List.count_cons, List.count_append, List.count_nil]
    have h1 : (W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3)).count q ≤ (W4_ShadowCodec.reg L.S B).count q := by
      rw [reg_split_m2_ss L.S B m hBm, railSegment_split_top_ss L.S B m hBm, List.count_append, List.count_append]; omega
    have h2 : (W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3)).count q ≤ (W4_ShadowCodec.reg L.D B).count q := by
      rw [reg_split_m2_ss L.D B m hBm, railSegment_split_top_ss L.D B m hBm, List.count_append, List.count_append]; omega
    omega
  have hf4_not_S : ∀ q ∈ W4_ShadowCodec.reg L.S B, q ≠ f4 := fun q hq heq => by
    subst heq; have hcnt := List.nodup_iff_count_le_one.mp hn q
    simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
    have := List.count_pos_iff.mpr hq; simp at hcnt; omega
  have hf4_not_D : ∀ q ∈ W4_ShadowCodec.reg L.D B, q ≠ f4 := fun q hq heq => by
    subst heq; have hcnt := List.nodup_iff_count_le_one.mp hn q
    simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
    have := List.count_pos_iff.mpr hq; simp at hcnt; omega
  have hS0_s2 : ∀ q ∈ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3), s2.basis q = false := fun q hq => by
    rw [hs2_oth q (hf4_not_S q (railSegment_sub_reg_ss L.S B (m + 2) (B - m - 3) (by omega) q hq))]
    exact hs1_Shi q (by rw [railSegment_split_top_ss L.S B m hBm]; exact List.mem_append_left _ hq)
  set s3 := run (routeHiLoopPack L.S L.D f4 (m + 2) (B - m - 3)) [] s2
  have hloop := routeHiLoopPack_run L.S L.D f4 (m + 2) (B - m - 3) s2 [] hnd_loop hS0_s2
  have hDhi_s2 : W4_ShadowCodec.regValue (W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3)) s2.basis =
      (u - σ.toNat) / 2 ^ (m + 2) + v / 2 ^ (m + 2) := by
    rw [W4_ShadowCodec.regValue_congr _ (fun q hq => hs2_oth q (hf4_not_D q (railSegment_sub_reg_ss L.D B (m + 2) (B - m - 3) (by omega) q hq)))]
    exact hDB1_s1.2
  have hrun_rh : run ([.X f4] ++ routeHiLoopPack L.S L.D f4 (m + 2) (B - m - 3) ++
      [.X f4, .CX sgn (L.D (B - 1)), .CX (L.D (B - 1)) sgn]) m2 s1 =
      run [.X f4, .CX sgn (L.D (B - 1)), .CX (L.D (B - 1)) sgn] m2 s3 := by
    rw [List.append_assoc, run_append_meas0_ss [.X f4] _ m2 s1 rfl,
      run_append_meas0_ss (routeHiLoopPack L.S L.D f4 (m + 2) (B - m - 3)) _ m2 s2 hmeas0_loop]
  dsimp only; rw [hrun_rh]
  set out := run [.X f4, .CX sgn (L.D (B - 1)), .CX (L.D (B - 1)) sgn] m2 s3
  have hf4_ne_sgn : f4 ≠ sgn := fun e => by
    subst e; have hcnt := List.nodup_iff_count_le_one.mp hn f4
    simp only [List.count_cons, List.count_append, List.count_nil] at hcnt; simp at hcnt; omega
  have hf4_ne_DB : f4 ≠ L.D (B - 1) := Ne.symm (hf4_not_D _ (by simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨B - 1, by omega, rfl⟩))
  have hsgn_ne_DB : sgn ≠ L.D (B - 1) := fun e => by
    have hcnt := List.nodup_iff_count_le_one.mp hn sgn
    simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
    have : 1 ≤ (W4_ShadowCodec.reg L.D B).count sgn := List.count_pos_iff.mpr (by rw [e]; simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨B - 1, by omega, rfl⟩)
    simp at hcnt; omega
  have hout_ph : out.phase = s.phase := by
    have h1 : out.phase = s3.phase := rfl
    exact h1.trans (hloop.1.trans hlp.1)
  have hout_f4 : out.basis f4 = s.basis f4 := by
    have hs3_f4 : s3.basis f4 = !s.basis f4 := by
      have hf4_nS : f4 ∉ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3) := fun hm => hf4_not_S f4 (railSegment_sub_reg_ss L.S B (m + 2) (B - m - 3) (by omega) f4 hm) rfl
      have hf4_nD : f4 ∉ W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3) := fun hm => hf4_not_D f4 (railSegment_sub_reg_ss L.D B (m + 2) (B - m - 3) (by omega) f4 hm) rfl
      rw [hloop.2.2.2 f4 hf4_nS hf4_nD, hs2_f4]
    simp [out, run, writeBit, Function.update, hf4_ne_sgn, hf4_ne_DB, hs3_f4]
  have hs3_sgn : s3.basis sgn = σ := by
    have h1 : sgn ∉ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3) := fun hm => (hnot_in_S_D sgn (by simp)).2 (by
      have hcnt := List.nodup_iff_count_le_one.mp hn sgn; simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
      have : 1 ≤ (W4_ShadowCodec.reg L.S B).count sgn := List.count_pos_iff.mpr (railSegment_sub_reg_ss L.S B (m + 2) (B - m - 3) (by omega) sgn hm)
      simp at hcnt; omega)
    have h2 : sgn ∉ W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3) := fun hm => (hnot_in_S_D sgn (by simp)).2 (railSegment_sub_reg_ss L.D B (m + 2) (B - m - 3) (by omega) sgn hm)
    rw [hloop.2.2.2 sgn h1 h2, hs2_oth sgn hf4_ne_sgn.symm, hs1_sgn]
  have hs3_DB : s3.basis (L.D (B - 1)) = false := by
    have h1 : L.D (B - 1) ∉ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3) := fun hm => by
      have hcnt := List.nodup_iff_count_le_one.mp hn (L.D (B - 1)); simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
      have hS := List.count_pos_iff.mpr (railSegment_sub_reg_ss L.S B (m + 2) (B - m - 3) (by omega) _ hm)
      have hD : 1 ≤ (W4_ShadowCodec.reg L.D B).count (L.D (B - 1)) := List.count_pos_iff.mpr (by simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨B - 1, by omega, rfl⟩)
      omega
    have h2 : L.D (B - 1) ∉ W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3) := fun hm => by
      have hndD : (W4_ShadowCodec.reg L.D B).Nodup := by apply nodup_of_subcount_ss _ _ hn; intro q; simp only [List.count_cons, List.count_append, List.count_nil]; omega
      rw [reg_split_m2_ss L.D B m hBm, railSegment_split_top_ss L.D B m hBm] at hndD
      have hcnt := List.nodup_iff_count_le_one.mp hndD (L.D (B - 1))
      have := List.count_pos_iff.mpr hm; simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at hcnt; omega
    rw [hloop.2.2.2 _ h1 h2, hs2_oth _ hf4_ne_DB.symm, hDB1_s1.1]
  have hout_sgn : out.basis sgn = false := by
    cases hσ : σ <;>
      simp [out, run, writeBit, Function.update, hf4_ne_sgn, Ne.symm hf4_ne_sgn, hf4_ne_DB, Ne.symm hf4_ne_DB, hsgn_ne_DB, Ne.symm hsgn_ne_DB,
        hs3_sgn, hs3_DB, hσ]
  have hout_DB : out.basis (L.D (B - 1)) = σ := by
    cases hσ : σ <;>
      simp [out, run, writeBit, Function.update, hf4_ne_sgn, Ne.symm hf4_ne_sgn, hf4_ne_DB, Ne.symm hf4_ne_DB, hsgn_ne_DB, Ne.symm hsgn_ne_DB,
        hs3_sgn, hs3_DB, hσ]
  have hout_oth3 : ∀ q, q ≠ f4 → q ≠ sgn → q ≠ L.D (B - 1) → out.basis q = s3.basis q := fun q h1 h2 h3 => by
    simp [out, run, writeBit, Function.update, h1, h2, h3]
  have hout_S : W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.S B) out.basis = v - 1 := by
    rw [reg_split_m2_ss L.S B m hBm, railSegment_split_top_ss L.S B m hBm,
        W4_ShadowCodec.regValue_append, W4_ShadowCodec.regValue_append,
        W4_ShadowCodec.reg_length, W4_ShadowCodec.railSegment_length,
        W4_ShadowCodec.regValue, W4_ShadowCodec.regValue, Nat.mul_zero, Nat.add_zero]
    have hnot_3S : ∀ q ∈ W4_ShadowCodec.reg L.S B, q ≠ f4 ∧ q ≠ sgn ∧ q ≠ L.D (B - 1) := fun q hq => by
      have hcnt := List.nodup_iff_count_le_one.mp hn q; simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
      have hqS := List.count_pos_iff.mpr hq
      refine ⟨hf4_not_S q hq, fun e => by subst e; simp at hcnt; omega, fun e => by
        have : 1 ≤ (W4_ShadowCodec.reg L.D B).count q := List.count_pos_iff.mpr (by rw [e]; simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨B - 1, by omega, rfl⟩)
        omega⟩
    have hSlo_out : W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.S (m + 2)) out.basis = (v - 1) % 2 ^ (m + 2) := by
      rw [W4_ShadowCodec.regValue_congr _ (fun q hq => by
        have hqB : q ∈ W4_ShadowCodec.reg L.S B := by rw [reg_split_m2_ss L.S B m hBm]; exact List.mem_append_left _ hq
        have h3 := hnot_3S q hqB
        have hcnt := List.nodup_iff_count_le_one.mp hn q; simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
        have hnS : q ∉ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3) := fun hm => by
          rw [reg_split_m2_ss L.S B m hBm, railSegment_split_top_ss L.S B m hBm, List.count_append, List.count_append] at hcnt
          have := List.count_pos_iff.mpr hq; have := List.count_pos_iff.mpr hm; omega
        have hnD : q ∉ W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3) := fun hm => by
          have := List.count_pos_iff.mpr hqB; have := List.count_pos_iff.mpr (railSegment_sub_reg_ss L.D B (m + 2) (B - m - 3) (by omega) q hm); omega
        rw [hout_oth3 q h3.1 h3.2.1 h3.2.2, hloop.2.2.2 q hnS hnD, hs2_oth q h3.1])]
      exact hSlo1
    have hShi_out : W4_ShadowCodec.regValue (W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3)) out.basis = v / 2 ^ (m + 2) := by
      rw [W4_ShadowCodec.regValue_congr _ (fun q hq => by
        have h3 := hnot_3S q (railSegment_sub_reg_ss L.S B (m + 2) (B - m - 3) (by omega) q hq)
        exact hout_oth3 q h3.1 h3.2.1 h3.2.2), hloop.2.1, hs2_f4, hDhi_s2]
      cases hfb : s.basis f4
      · simp [hflag.2 hfb]
      · simp [hflag.1 hfb]
    have hSB_out : out.basis (L.S (B - 1)) = false := by
      have hqB : L.S (B - 1) ∈ W4_ShadowCodec.reg L.S B := by simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨B - 1, by omega, rfl⟩
      have h3 := hnot_3S _ hqB
      have hcnt := List.nodup_iff_count_le_one.mp hn (L.S (B - 1)); simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
      have hnS : L.S (B - 1) ∉ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3) := fun hm => by
        rw [reg_split_m2_ss L.S B m hBm, railSegment_split_top_ss L.S B m hBm, List.count_append, List.count_append, List.count_cons] at hcnt
        have := List.count_pos_iff.mpr hm; simp at hcnt; omega
      have hnD : L.S (B - 1) ∉ W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3) := fun hm => by
        have := List.count_pos_iff.mpr hqB; have := List.count_pos_iff.mpr (railSegment_sub_reg_ss L.D B (m + 2) (B - m - 3) (by omega) _ hm); omega
      rw [hout_oth3 _ h3.1 h3.2.1 h3.2.2, hloop.2.2.2 _ hnS hnD, hs2_oth _ h3.1]
      exact hs1_Shi _ (by rw [railSegment_split_top_ss L.S B m hBm]; exact List.mem_append_right _ List.mem_cons_self)
    rw [hSlo_out, hShi_out, hSB_out, Bool.toNat_false, Nat.mul_zero, Nat.add_zero, ← hv_sub_div]
    simp only [Nat.add_zero]
    rw [Nat.mod_add_div]
  have hout_Dlo : W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.D (B - 1)) out.basis = u - σ.toNat := by
    rw [reg_B1_split_m_ss L.D B m hBm, W4_ShadowCodec.regValue_append, W4_ShadowCodec.reg_length]
    have hnot_3D : ∀ q ∈ W4_ShadowCodec.reg L.D (B - 1), q ≠ f4 ∧ q ≠ sgn ∧ q ≠ L.D (B - 1) := fun q hq => by
      have hqB : q ∈ W4_ShadowCodec.reg L.D B := by rw [reg_B_split_top_ss L.D B (by omega)]; exact List.mem_append_left _ hq
      have hcnt := List.nodup_iff_count_le_one.mp hn q; simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
      have hqD := List.count_pos_iff.mpr hqB
      refine ⟨hf4_not_D q hqB, fun e => by subst e; simp at hcnt; omega, fun e => by
        have hndD : (W4_ShadowCodec.reg L.D B).Nodup := by apply nodup_of_subcount_ss _ _ hn; intro x; simp only [List.count_cons, List.count_append, List.count_nil]; omega
        rw [reg_B_split_top_ss L.D B (by omega)] at hndD
        have h1 := List.nodup_iff_count_le_one.mp hndD q
        have := List.count_pos_iff.mpr hq; subst e; simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at h1; omega⟩
    have hDlo_out : W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.D (m + 2)) out.basis = (u - σ.toNat) % 2 ^ (m + 2) := by
      rw [W4_ShadowCodec.regValue_congr _ (fun q hq => by
        have hqB1 : q ∈ W4_ShadowCodec.reg L.D (B - 1) := by rw [reg_B1_split_m_ss L.D B m hBm]; exact List.mem_append_left _ hq
        have hqB : q ∈ W4_ShadowCodec.reg L.D B := by rw [reg_B_split_top_ss L.D B (by omega)]; exact List.mem_append_left _ hqB1
        have h3 := hnot_3D q hqB1
        have hcnt := List.nodup_iff_count_le_one.mp hn q; simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
        have hnS : q ∉ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3) := fun hm => by
          have := List.count_pos_iff.mpr hqB; have := List.count_pos_iff.mpr (railSegment_sub_reg_ss L.S B (m + 2) (B - m - 3) (by omega) q hm); omega
        have hnD : q ∉ W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3) := fun hm => by
          rw [reg_split_m2_ss L.D B m hBm, railSegment_split_top_ss L.D B m hBm, List.count_append, List.count_append] at hcnt
          have := List.count_pos_iff.mpr hq; have := List.count_pos_iff.mpr hm; omega
        rw [hout_oth3 q h3.1 h3.2.1 h3.2.2, hloop.2.2.2 q hnS hnD, hs2_oth q h3.1])]
      exact hDlo1
    have hDhi_out : W4_ShadowCodec.regValue (W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3)) out.basis = (u - σ.toNat) / 2 ^ (m + 2) := by
      rw [W4_ShadowCodec.regValue_congr _ (fun q hq => by
        have h3 := hnot_3D q (by rw [reg_B1_split_m_ss L.D B m hBm]; exact List.mem_append_right _ hq)
        exact hout_oth3 q h3.1 h3.2.1 h3.2.2), hloop.2.2.1, hs2_f4, hDhi_s2]
      cases hfb : s.basis f4
      · simp [hflag.2 hfb]
      · simp [hflag.1 hfb]
    rw [hDlo_out, hDhi_out, Nat.mod_add_div]
  have hout_oth : ∀ q, q ≠ sgn → q ∉ W4_ShadowCodec.reg L.S B → q ∉ W4_ShadowCodec.reg L.D B → out.basis q = s.basis q := by
    intro q hqs hqS hqD
    by_cases hqf4 : q = f4
    · subst hqf4; exact hout_f4
    · have hqDB : q ≠ L.D (B - 1) := fun e => hqD (by rw [e]; simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨B - 1, by omega, rfl⟩)
      have hnS : q ∉ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3) := fun hm => hqS (railSegment_sub_reg_ss L.S B (m + 2) (B - m - 3) (by omega) q hm)
      have hnD : q ∉ W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3) := fun hm => hqD (railSegment_sub_reg_ss L.D B (m + 2) (B - m - 3) (by omega) q hm)
      have hnSlo : q ∉ W4_ShadowCodec.reg L.S (m + 2) := fun hm => hqS (by rw [reg_split_m2_ss L.S B m hBm]; exact List.mem_append_left _ hm)
      rw [hout_oth3 q hqf4 hqs hqDB, hloop.2.2.2 q hnS hnD, hs2_oth q hqf4, hlp.2.2.2.2.2 q hnSlo hqD]
  have hout_C0 : ∀ q ∈ W4_ShadowCodec.reg L.C (m + 2), out.basis q = false := fun q hq => by
    have hcnt := List.nodup_iff_count_le_one.mp hn q; simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
    have hqC := List.count_pos_iff.mpr hq
    have hqs : q ≠ sgn := fun e => by subst e; simp at hcnt; omega
    have hqS : q ∉ W4_ShadowCodec.reg L.S B := fun hm => by have := List.count_pos_iff.mpr hm; omega
    have hqD : q ∉ W4_ShadowCodec.reg L.D B := fun hm => by have := List.count_pos_iff.mpr hm; omega
    rw [hout_oth q hqs hqS hqD, hC0 q hq]
  exact ⟨hout_ph, ⟨hout_sgn, hout_S, hout_Dlo, hout_DB, hout_C0⟩, hout_f4, hout_oth⟩

/-- **EXACT INVERSE FOR `shadowUnpackPostG0` (ARBITRARY PARITY `SkywalkAny`)!** -/
theorem shadowUnpackPostG0_from_codecMid_any (L : W4_ShadowCodec.Layout) (B m : Nat) (f4 sgn : Wire)
    (u v : Nat) (σ : Bool) (h : SkywalkAny B m u v σ) (s : State) (mt : List Bool)
    (hn : ([f4, sgn] ++ W4_ShadowCodec.reg L.S B ++ W4_ShadowCodec.reg L.D B ++ W4_ShadowCodec.reg L.C (m + 2)).Nodup)
    (hmid : CodecMidG0 L B m sgn u v σ s.basis)
    (hflag : (s.basis f4 = true → v / 2 ^ (m + 2) = 0) ∧ (s.basis f4 = false → (u - σ.toNat) / 2 ^ (m + 2) = 0)) :
    let out := run (shadowUnpackPostG0 L B m f4 sgn) mt s
    out.phase = s.phase ∧
    out.basis sgn = σ ∧
    out.basis f4 = s.basis f4 ∧
    W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.S (m + 2)) out.basis = (u + v) % 2 ^ (m + 2) ∧
    W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.D (m + 2)) out.basis = (if σ then 2 ^ (B + 1) - u else u) % 2 ^ (m + 2) ∧
    (∀ q ∈ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 2), out.basis q = false) ∧
    W4_ShadowCodec.regValue (W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 2)) out.basis = (u + v) / 2 ^ (m + 2) ∧
    (∀ q ∈ W4_ShadowCodec.reg L.C (m + 2), out.basis q = false) ∧
    (∀ q, q ≠ sgn → q ∉ W4_ShadowCodec.reg L.S B → q ∉ W4_ShadowCodec.reg L.D B → out.basis q = s.basis q) := by
  have hBm := h.hBm
  have hv_pos : 1 ≤ v := by have := h.hv_odd; omega
  have hv_m_pos : 1 ≤ v % 2 ^ (m + 2) := by
    have hdvd : 2 ∣ 2 ^ (m + 2) := ⟨2 ^ (m + 1), by rw [show m + 2 = (m + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]⟩
    have : (v % 2 ^ (m + 2)) % 2 = 1 := by rw [Nat.mod_mod_of_dvd v hdvd]; exact h.hv_odd
    omega
  have hv_sub_mod : (v - 1) % 2 ^ (m + 2) = v % 2 ^ (m + 2) - 1 := by
    have hv_eq : v - 1 = (v % 2 ^ (m + 2) - 1) + 2 ^ (m + 2) * (v / 2 ^ (m + 2)) := by
      have := Nat.div_add_mod v (2 ^ (m + 2)); omega
    rw [hv_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt v (Nat.two_pow_pos (m + 2)); omega)]
  have hv_sub_div : (v - 1) / 2 ^ (m + 2) = v / 2 ^ (m + 2) := by
    have hv_eq : v - 1 = (v % 2 ^ (m + 2) - 1) + 2 ^ (m + 2) * (v / 2 ^ (m + 2)) := by
      have := Nat.div_add_mod v (2 ^ (m + 2)); omega
    rw [hv_eq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (m + 2)),
        Nat.div_eq_of_lt (by have := Nat.mod_lt v (Nat.two_pow_pos (m + 2)); omega)]; omega
  -- Decompose `s` on S and D rails
  have hS_parts : W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.S (m + 2)) s.basis = (v - 1) % 2 ^ (m + 2) ∧
      W4_ShadowCodec.regValue (W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3)) s.basis = v / 2 ^ (m + 2) ∧
      s.basis (L.S (B - 1)) = false := by
    have hS := hmid.hS
    rw [reg_split_m2_ss L.S B m hBm, railSegment_split_top_ss L.S B m hBm,
        W4_ShadowCodec.regValue_append, W4_ShadowCodec.regValue_append,
        W4_ShadowCodec.reg_length, W4_ShadowCodec.railSegment_length,
        W4_ShadowCodec.regValue, W4_ShadowCodec.regValue, Nat.mul_zero, Nat.add_zero] at hS
    have hlt_lo := W4_ShadowCodec.regValue_lt (W4_ShadowCodec.reg L.S (m + 2)) s.basis
    rw [W4_ShadowCodec.reg_length] at hlt_lo
    have hlt_hi := W4_ShadowCodec.regValue_lt (W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3)) s.basis
    rw [W4_ShadowCodec.railSegment_length] at hlt_hi
    have hv_lt : v - 1 < 2 ^ (B - 1) := by have := h.hv_lt; omega
    have hpow : 2 ^ (m + 2) * 2 ^ (B - m - 3) = 2 ^ (B - 1) := by rw [← Nat.pow_add]; congr 1; omega
    have hSB : s.basis (L.S (B - 1)) = false := by
      cases hb : s.basis (L.S (B - 1))
      · rfl
      · simp [hb] at hS
        have : 2 ^ (B - 1) ≤ W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.S (m + 2)) s.basis +
            2 ^ (m + 2) * (W4_ShadowCodec.regValue (W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3)) s.basis + 2 ^ (B - m - 3)) := by
          rw [Nat.mul_add, hpow]; omega
        omega
    rw [hSB, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hS
    have hlo : W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.S (m + 2)) s.basis = (v - 1) % 2 ^ (m + 2) := by
      rw [← hS, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_lo]
    have hhi : W4_ShadowCodec.regValue (W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3)) s.basis = v / 2 ^ (m + 2) := by
      rw [← hv_sub_div, ← hS, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (m + 2)), Nat.div_eq_of_lt hlt_lo]; omega
    exact ⟨hlo, hhi, hSB⟩
  have hD_parts : W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.D (m + 2)) s.basis = (u - σ.toNat) % 2 ^ (m + 2) ∧
      W4_ShadowCodec.regValue (W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3)) s.basis = (u - σ.toNat) / 2 ^ (m + 2) := by
    have hD := hmid.hDlo
    rw [reg_B1_split_m_ss L.D B m hBm, W4_ShadowCodec.regValue_append, W4_ShadowCodec.reg_length] at hD
    have hlt_lo := W4_ShadowCodec.regValue_lt (W4_ShadowCodec.reg L.D (m + 2)) s.basis
    rw [W4_ShadowCodec.reg_length] at hlt_lo
    exact ⟨by rw [← hD, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_lo],
           by rw [← hD, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (m + 2)), Nat.div_eq_of_lt hlt_lo]; omega⟩
  have hf4_ne_sgn : f4 ≠ sgn := fun e => by
    subst e; have hcnt := List.nodup_iff_count_le_one.mp hn f4
    simp only [List.count_cons, List.count_append, List.count_nil] at hcnt; simp at hcnt; omega
  have hf4_not_S : ∀ q ∈ W4_ShadowCodec.reg L.S B, q ≠ f4 := fun q hq heq => by
    subst heq; have hcnt := List.nodup_iff_count_le_one.mp hn q
    simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
    have := List.count_pos_iff.mpr hq; simp at hcnt; omega
  have hf4_not_D : ∀ q ∈ W4_ShadowCodec.reg L.D B, q ≠ f4 := fun q hq heq => by
    subst heq; have hcnt := List.nodup_iff_count_le_one.mp hn q
    simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
    have := List.count_pos_iff.mpr hq; simp at hcnt; omega
  have hf4_ne_DB : f4 ≠ L.D (B - 1) := Ne.symm (hf4_not_D _ (by simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨B - 1, by omega, rfl⟩))
  have hsgn_ne_DB : sgn ≠ L.D (B - 1) := fun e => by
    have hcnt := List.nodup_iff_count_le_one.mp hn sgn
    simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
    have : 1 ≤ (W4_ShadowCodec.reg L.D B).count sgn := List.count_pos_iff.mpr (by rw [e]; simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨B - 1, by omega, rfl⟩)
    simp at hcnt; omega
  have hnd_loop : (f4 :: (W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3) ++
      W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3))).Nodup := by
    apply nodup_of_subcount_ss _ _ hn; intro q; simp only [List.count_cons, List.count_append, List.count_nil]
    have h1 : (W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3)).count q ≤ (W4_ShadowCodec.reg L.S B).count q := by
      rw [reg_split_m2_ss L.S B m hBm, railSegment_split_top_ss L.S B m hBm, List.count_append, List.count_append]; omega
    have h2 : (W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3)).count q ≤ (W4_ShadowCodec.reg L.D B).count q := by
      rw [reg_split_m2_ss L.D B m hBm, railSegment_split_top_ss L.D B m hBm, List.count_append, List.count_append]; omega
    omega
  have hnd_lu : (sgn :: (W4_ShadowCodec.reg L.S B ++ W4_ShadowCodec.reg L.D B ++ W4_ShadowCodec.reg L.C (m + 2))).Nodup := by
    apply nodup_of_subcount_ss _ _ hn; intro q; simp only [List.count_cons, List.count_append, List.count_nil]; omega
  unfold shadowUnpackPostG0
  rw [run_append]
  set m1 := mt.take (measurementCount (routeHiUnpack L B m f4 sgn))
  set m2 := mt.drop (measurementCount (routeHiUnpack L B m f4 sgn))
  -- Step 1: `routeHiUnpack`
  have hrh_eq : run (routeHiUnpack L B m f4 sgn) m1 s =
      run [.X f4] [] (run (routeHiLoopUnpack L.S L.D f4 (m + 2) (B - m - 3)) m1
        (run [.CX (L.D (B - 1)) sgn, .CX sgn (L.D (B - 1)), .X f4] [] s)) := by
    unfold routeHiUnpack
    rw [List.append_assoc, run_append_meas0_ss [.CX (L.D (B - 1)) sgn, .CX sgn (L.D (B - 1)), .X f4] _ m1 s rfl,
        run_append]
    have hdrop : m1.take (measurementCount (routeHiLoopUnpack L.S L.D f4 (m + 2) (B - m - 3))) = m1 := by
      have hm1_eq : measurementCount (routeHiUnpack L B m f4 sgn) =
          measurementCount (routeHiLoopUnpack L.S L.D f4 (m + 2) (B - m - 3)) := by
        unfold routeHiUnpack; simp [measurementCount_append, measurementCount]
      simp [m1, ← hm1_eq]
    rw [run_zero_meas_ss [.X f4] rfl, hdrop]
  set s0 := run [.CX (L.D (B - 1)) sgn, .CX sgn (L.D (B - 1)), .X f4] [] s
  have hs0_f4 : s0.basis f4 = !s.basis f4 := by
    simp [s0, run, writeBit, Function.update, hf4_ne_sgn, hf4_ne_DB]
  have hs0_sgn : s0.basis sgn = σ := by
    simp only [s0, run, writeBit, Function.update, hf4_ne_sgn.symm, hsgn_ne_DB, ↓reduceIte, hmid.hsgn0, hmid.hDsign]
    cases σ <;> rfl
  have hs0_DB : s0.basis (L.D (B - 1)) = false := by
    simp only [s0, run, writeBit, Function.update, hf4_ne_DB.symm, hsgn_ne_DB.symm, ↓reduceIte, hmid.hsgn0, hmid.hDsign]
    cases σ <;> rfl
  have hs0_oth : ∀ q, q ≠ f4 → q ≠ sgn → q ≠ L.D (B - 1) → s0.basis q = s.basis q := fun q h1 h2 h3 => by
    simp [s0, run, writeBit, Function.update, h1, h2, h3]
  have hdisj_s0 : if s0.basis f4 then (∀ q ∈ W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3), s0.basis q = false)
      else (∀ q ∈ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3), s0.basis q = false) := by
    rw [hs0_f4]
    cases hfb : s.basis f4
    · simp only [Bool.not_false, ↓reduceIte]
      apply all_false_of_regValue_zero_ss
      rw [W4_ShadowCodec.regValue_congr _ (fun q hq => by
        have hqB : q ∈ W4_ShadowCodec.reg L.D B := railSegment_sub_reg_ss L.D B (m + 2) (B - m - 3) (by omega) q hq
        have hcnt := List.nodup_iff_count_le_one.mp hn q; simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
        have hqs : q ≠ sgn := fun e => by subst e; have := List.count_pos_iff.mpr hqB; simp at hcnt; omega
        have hqDB : q ≠ L.D (B - 1) := fun e => by
          have hndD : (W4_ShadowCodec.reg L.D B).Nodup := by apply nodup_of_subcount_ss _ _ hn; intro x; simp only [List.count_cons, List.count_append, List.count_nil]; omega
          rw [reg_split_m2_ss L.D B m hBm, railSegment_split_top_ss L.D B m hBm] at hndD
          have h1 := List.nodup_iff_count_le_one.mp hndD q; have := List.count_pos_iff.mpr hq; subst e
          simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at h1; omega
        exact hs0_oth q (hf4_not_D q hqB) hqs hqDB), hD_parts.2, hflag.2 hfb]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      apply all_false_of_regValue_zero_ss
      rw [W4_ShadowCodec.regValue_congr _ (fun q hq => by
        have hqB : q ∈ W4_ShadowCodec.reg L.S B := railSegment_sub_reg_ss L.S B (m + 2) (B - m - 3) (by omega) q hq
        have hcnt := List.nodup_iff_count_le_one.mp hn q; simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
        have hqs : q ≠ sgn := fun e => by subst e; have := List.count_pos_iff.mpr hqB; simp at hcnt; omega
        have hqDB : q ≠ L.D (B - 1) := fun e => by
          have h1 := List.count_pos_iff.mpr hqB
          have h2 : 1 ≤ (W4_ShadowCodec.reg L.D B).count q := List.count_pos_iff.mpr (by rw [e]; simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨B - 1, by omega, rfl⟩)
          omega
        exact hs0_oth q (hf4_not_S q hqB) hqs hqDB), hS_parts.2.1, hflag.1 hfb]
  set s1 := run (routeHiLoopUnpack L.S L.D f4 (m + 2) (B - m - 3)) m1 s0
  have hlu1 := routeHiLoopUnpack_run L.S L.D f4 (m + 2) (B - m - 3) s0 m1 hnd_loop hdisj_s0
  set s2 := run [.X f4] [] s1
  have hs2_eq : run (routeHiUnpack L B m f4 sgn) m1 s = s2 := hrh_eq
  dsimp only; rw [hs2_eq]
  have hs2_f4 : s2.basis f4 = s.basis f4 := by
    have hnS : f4 ∉ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3) := fun hm => hf4_not_S f4 (railSegment_sub_reg_ss L.S B (m + 2) (B - m - 3) (by omega) f4 hm) rfl
    have hnD : f4 ∉ W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3) := fun hm => hf4_not_D f4 (railSegment_sub_reg_ss L.D B (m + 2) (B - m - 3) (by omega) f4 hm) rfl
    have h1 : s1.basis f4 = s0.basis f4 := hlu1.2.2.2 f4 hnS hnD
    -- `Function.update` reduces to `dite (f4 = f4)` (`if h : True`), which does not close.
    simp only [s2, run, writeBit]
    rw [Function.update_self, h1, hs0_f4, Bool.not_not]
  have hs2_oth : ∀ q, q ≠ f4 → s2.basis q = s1.basis q := fun q hq => by simp [s2, run, writeBit, Function.update, hq]
  have hs2_sgn : s2.basis sgn = σ := by
    have hcnt := List.nodup_iff_count_le_one.mp hn sgn; simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
    have hnS : sgn ∉ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3) := fun hm => by
      have := List.count_pos_iff.mpr (railSegment_sub_reg_ss L.S B (m + 2) (B - m - 3) (by omega) sgn hm); simp at hcnt; omega
    have hnD : sgn ∉ W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3) := fun hm => by
      have := List.count_pos_iff.mpr (railSegment_sub_reg_ss L.D B (m + 2) (B - m - 3) (by omega) sgn hm); simp at hcnt; omega
    rw [hs2_oth sgn hf4_ne_sgn.symm, hlu1.2.2.2 sgn hnS hnD, hs0_sgn]
  have hs2_Shi_sub : ∀ q ∈ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3), s2.basis q = false := fun q hq => by
    rw [hs2_oth q (hf4_not_S q (railSegment_sub_reg_ss L.S B (m + 2) (B - m - 3) (by omega) q hq)), hlu1.2.1 q hq]
  have hs2_SB : s2.basis (L.S (B - 1)) = false := by
    have hqB : L.S (B - 1) ∈ W4_ShadowCodec.reg L.S B := by simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨B - 1, by omega, rfl⟩
    have hcnt := List.nodup_iff_count_le_one.mp hn (L.S (B - 1)); simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
    have hqs : L.S (B - 1) ≠ sgn := fun e => by subst e; have := List.count_pos_iff.mpr hqB; simp at hcnt; omega
    have hqDB : L.S (B - 1) ≠ L.D (B - 1) := fun e => by
      have := List.count_pos_iff.mpr hqB
      have : 1 ≤ (W4_ShadowCodec.reg L.D B).count (L.S (B - 1)) := List.count_pos_iff.mpr (by rw [e]; simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨B - 1, by omega, rfl⟩)
      omega
    have hnS : L.S (B - 1) ∉ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3) := fun hm => by
      rw [reg_split_m2_ss L.S B m hBm, railSegment_split_top_ss L.S B m hBm, List.count_append, List.count_append, List.count_cons] at hcnt
      have := List.count_pos_iff.mpr hm; simp at hcnt; omega
    have hnD : L.S (B - 1) ∉ W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3) := fun hm => by
      have := List.count_pos_iff.mpr hqB; have := List.count_pos_iff.mpr (railSegment_sub_reg_ss L.D B (m + 2) (B - m - 3) (by omega) _ hm); omega
    rw [hs2_oth _ (hf4_not_S _ hqB), hlu1.2.2.2 _ hnS hnD, hs0_oth _ (hf4_not_S _ hqB) hqs hqDB, hS_parts.2.2]
  have hs2_Slo : W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.S (m + 2)) s2.basis = (v - 1) % 2 ^ (m + 2) := by
    rw [W4_ShadowCodec.regValue_congr _ (fun q hq => by
      have hqB : q ∈ W4_ShadowCodec.reg L.S B := by rw [reg_split_m2_ss L.S B m hBm]; exact List.mem_append_left _ hq
      have hcnt := List.nodup_iff_count_le_one.mp hn q; simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
      have hqs : q ≠ sgn := fun e => by subst e; have := List.count_pos_iff.mpr hqB; simp at hcnt; omega
      have hqDB : q ≠ L.D (B - 1) := fun e => by
        have := List.count_pos_iff.mpr hqB
        have : 1 ≤ (W4_ShadowCodec.reg L.D B).count q := List.count_pos_iff.mpr (by rw [e]; simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨B - 1, by omega, rfl⟩)
        omega
      have hnS : q ∉ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3) := fun hm => by
        rw [reg_split_m2_ss L.S B m hBm, railSegment_split_top_ss L.S B m hBm, List.count_append, List.count_append] at hcnt
        have := List.count_pos_iff.mpr hq; have := List.count_pos_iff.mpr hm; omega
      have hnD : q ∉ W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3) := fun hm => by
        have := List.count_pos_iff.mpr hqB; have := List.count_pos_iff.mpr (railSegment_sub_reg_ss L.D B (m + 2) (B - m - 3) (by omega) q hm); omega
      rw [hs2_oth q (hf4_not_S q hqB), hlu1.2.2.2 q hnS hnD, hs0_oth q (hf4_not_S q hqB) hqs hqDB])]
    exact hS_parts.1
  have hs2_S0 : s2.basis (L.S 0) = false := by
    have h1 := regValue_lsb_ss L.S (m + 2) (by omega) s2.basis
    rw [hs2_Slo] at h1
    have hdvd : 2 ∣ 2 ^ (m + 2) := ⟨2 ^ (m + 1), by rw [show m + 2 = (m + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]⟩
    rw [Nat.mod_mod_of_dvd _ hdvd] at h1
    have hv := h.hv_odd
    cases hb : s2.basis (L.S 0) <;> simp [hb] at h1 ⊢; omega
  have hs2_Dlo : W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.D (m + 2)) s2.basis = (u - σ.toNat) % 2 ^ (m + 2) := by
    rw [W4_ShadowCodec.regValue_congr _ (fun q hq => by
      have hqB : q ∈ W4_ShadowCodec.reg L.D B := by rw [reg_split_m2_ss L.D B m hBm]; exact List.mem_append_left _ hq
      have hcnt := List.nodup_iff_count_le_one.mp hn q; simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
      have hqs : q ≠ sgn := fun e => by subst e; have := List.count_pos_iff.mpr hqB; simp at hcnt; omega
      have hqDB : q ≠ L.D (B - 1) := fun e => by
        have hndD : (W4_ShadowCodec.reg L.D B).Nodup := by apply nodup_of_subcount_ss _ _ hn; intro x; simp only [List.count_cons, List.count_append, List.count_nil]; omega
        rw [reg_split_m2_ss L.D B m hBm, railSegment_split_top_ss L.D B m hBm] at hndD
        have h1 := List.nodup_iff_count_le_one.mp hndD q; have := List.count_pos_iff.mpr hq; subst e
        simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at h1; omega
      have hnS : q ∉ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3) := fun hm => by
        have := List.count_pos_iff.mpr hqB; have := List.count_pos_iff.mpr (railSegment_sub_reg_ss L.S B (m + 2) (B - m - 3) (by omega) q hm); omega
      have hnD : q ∉ W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3) := fun hm => by
        rw [reg_split_m2_ss L.D B m hBm, railSegment_split_top_ss L.D B m hBm, List.count_append, List.count_append] at hcnt
        have := List.count_pos_iff.mpr hq; have := List.count_pos_iff.mpr hm; omega
      rw [hs2_oth q (hf4_not_D q hqB), hlu1.2.2.2 q hnS hnD, hs0_oth q (hf4_not_D q hqB) hqs hqDB])]
    exact hD_parts.1
  have hs2_Dhi : W4_ShadowCodec.regValue (W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 2)) s2.basis =
      (u - σ.toNat) / 2 ^ (m + 2) + v / 2 ^ (m + 2) := by
    rw [railSegment_split_top_ss L.D B m hBm, W4_ShadowCodec.regValue_append, W4_ShadowCodec.railSegment_length,
        W4_ShadowCodec.regValue, W4_ShadowCodec.regValue, Nat.mul_zero, Nat.add_zero]
    have hs2_DB : s2.basis (L.D (B - 1)) = false := by
      have hqB : L.D (B - 1) ∈ W4_ShadowCodec.reg L.D B := by simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨B - 1, by omega, rfl⟩
      have hcnt := List.nodup_iff_count_le_one.mp hn (L.D (B - 1)); simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
      have hnS : L.D (B - 1) ∉ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3) := fun hm => by
        have := List.count_pos_iff.mpr hqB; have := List.count_pos_iff.mpr (railSegment_sub_reg_ss L.S B (m + 2) (B - m - 3) (by omega) _ hm); omega
      have hnD : L.D (B - 1) ∉ W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3) := fun hm => by
        rw [reg_split_m2_ss L.D B m hBm, railSegment_split_top_ss L.D B m hBm, List.count_append, List.count_append, List.count_cons] at hcnt
        have := List.count_pos_iff.mpr hm; simp at hcnt; omega
      rw [hs2_oth _ hf4_ne_DB.symm, hlu1.2.2.2 _ hnS hnD, hs0_DB]
    rw [hs2_DB, Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
    rw [W4_ShadowCodec.regValue_congr _ (fun q hq => hs2_oth q (hf4_not_D q (railSegment_sub_reg_ss L.D B (m + 2) (B - m - 3) (by omega) q hq))),
        hlu1.2.2.1, hs0_f4]
    cases hfb : s.basis f4
    · simp only [Bool.not_false, ↓reduceIte, hflag.2 hfb, Nat.zero_add]
      rw [W4_ShadowCodec.regValue_congr _ (fun q hq => by
        have hqB := railSegment_sub_reg_ss L.S B (m + 2) (B - m - 3) (by omega) q hq
        have hcnt := List.nodup_iff_count_le_one.mp hn q; simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
        have hqs : q ≠ sgn := fun e => by subst e; have := List.count_pos_iff.mpr hqB; simp at hcnt; omega
        have hqDB : q ≠ L.D (B - 1) := fun e => by
          have := List.count_pos_iff.mpr hqB
          have : 1 ≤ (W4_ShadowCodec.reg L.D B).count q := List.count_pos_iff.mpr (by rw [e]; simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨B - 1, by omega, rfl⟩)
          omega
        exact hs0_oth q (hf4_not_S q hqB) hqs hqDB), hS_parts.2.1]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hflag.1 hfb, Nat.add_zero]
      rw [W4_ShadowCodec.regValue_congr _ (fun q hq => by
        have hqB := railSegment_sub_reg_ss L.D B (m + 2) (B - m - 3) (by omega) q hq
        have hcnt := List.nodup_iff_count_le_one.mp hn q; simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
        have hqs : q ≠ sgn := fun e => by subst e; have := List.count_pos_iff.mpr hqB; simp at hcnt; omega
        have hqDB : q ≠ L.D (B - 1) := fun e => by
          have hndD : (W4_ShadowCodec.reg L.D B).Nodup := by apply nodup_of_subcount_ss _ _ hn; intro x; simp only [List.count_cons, List.count_append, List.count_nil]; omega
          rw [reg_split_m2_ss L.D B m hBm, railSegment_split_top_ss L.D B m hBm] at hndD
          have h1 := List.nodup_iff_count_le_one.mp hndD q; have := List.count_pos_iff.mpr hq; subst e
          simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte] at h1; omega
        exact hs0_oth q (hf4_not_D q hqB) hqs hqDB), hD_parts.2]
  have hs2_C0 : ∀ q ∈ W4_ShadowCodec.reg L.C (m + 2), s2.basis q = false := fun q hq => by
    have hcnt := List.nodup_iff_count_le_one.mp hn q; simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
    have hqC := List.count_pos_iff.mpr hq
    have hqf4 : q ≠ f4 := fun e => by subst e; simp at hcnt; omega
    have hqs : q ≠ sgn := fun e => by subst e; simp at hcnt; omega
    have hqDB : q ≠ L.D (B - 1) := fun e => by
      have : 1 ≤ (W4_ShadowCodec.reg L.D B).count q := List.count_pos_iff.mpr (by rw [e]; simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨B - 1, by omega, rfl⟩)
      omega
    have hnS : q ∉ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3) := fun hm => by have := List.count_pos_iff.mpr (railSegment_sub_reg_ss L.S B (m + 2) (B - m - 3) (by omega) q hm); omega
    have hnD : q ∉ W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3) := fun hm => by have := List.count_pos_iff.mpr (railSegment_sub_reg_ss L.D B (m + 2) (B - m - 3) (by omega) q hm); omega
    rw [hs2_oth q hqf4, hlu1.2.2.2 q hnS hnD, hs0_oth q hqf4 hqs hqDB, hmid.hC0 q hq]
  -- Step 2: `lowUnpackAddInc` on `s2`!
  have hlu2 := lowUnpackAddInc_run L B m sgn s2 m2 hBm hnd_lu hs2_S0 hs2_Shi_sub hs2_C0
  have hflip := signed_low_flip_any B m u σ hBm h.hu_lt h.hzero
  have hsub := shadow_sub_lo_hi_any m u v σ h.hzero
  set out := run (lowUnpackAddInc L B m sgn) m2 s2
  have hv_add : (v - 1) % 2 ^ (m + 2) + 1 = v % 2 ^ (m + 2) := by omega
  have hout_Slo : W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.S (m + 2)) out.basis = (u + v) % 2 ^ (m + 2) := by
    have h1 := hlu2.2.1
    rw [hs2_Dlo, hs2_Slo, hs2_sgn, hv_add] at h1
    have hsum_eq : u + v = ((u - σ.toNat) % 2 ^ (m + 2) + v % 2 ^ (m + 2) + σ.toNat) +
        2 ^ (m + 2) * ((u - σ.toNat) / 2 ^ (m + 2) + v / 2 ^ (m + 2)) := by
      have hu_ge : σ.toNat ≤ u := by cases σ; simp; by_contra h0; exact Bool.false_ne_true (h.hzero (by simp at h0; omega)).symm
      have hx := Nat.div_add_mod (u - σ.toNat) (2 ^ (m + 2))
      have hv := Nat.div_add_mod v (2 ^ (m + 2))
      rw [Nat.mul_add]; omega
    rw [h1]; conv_rhs => rw [hsum_eq, Nat.add_mul_mod_self_left]
  have hout_Dlo : W4_ShadowCodec.regValue (W4_ShadowCodec.reg L.D (m + 2)) out.basis =
      (if σ then 2 ^ (B + 1) - u else u) % 2 ^ (m + 2) := by
    have h1 := hlu2.2.2.1; dsimp only at h1 hflip; rw [hs2_Dlo, hs2_sgn] at h1; rw [h1, ← hflip]
    cases σ
    · simp
    · simp only [↓reduceIte]
      have hlt := Nat.mod_lt (2 ^ (B + 1) - u) (Nat.two_pow_pos (m + 2)); omega
  have hout_Dhi : W4_ShadowCodec.regValue (W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 2)) out.basis =
      (u + v) / 2 ^ (m + 2) := by
    have h1 := hlu2.2.2.2.1; dsimp only at h1 hsub; rw [hs2_Dhi, hs2_Dlo, hs2_Slo, hs2_sgn, hv_add, hsub.2.2] at h1
    rw [h1, ← hsub.2.1]
    have hlt : (u + v) / 2 ^ (m + 2) < 2 ^ (B - m - 2) :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by
        rw [Nat.mul_comm, ← Nat.pow_add, show m + 2 + (B - m - 2) = B by omega]; exact h.hsum)
    exact Nat.mod_eq_of_lt hlt
  have hout_oth : ∀ q, q ≠ sgn → q ∉ W4_ShadowCodec.reg L.S B → q ∉ W4_ShadowCodec.reg L.D B → out.basis q = s.basis q := by
    intro q hqs hqS hqD
    have hnSlo : q ∉ W4_ShadowCodec.reg L.S (m + 2) := fun hm => hqS (by rw [reg_split_m2_ss L.S B m hBm]; exact List.mem_append_left _ hm)
    rw [hlu2.2.2.2.2 q hnSlo hqD]
    by_cases hqf4 : q = f4
    · subst hqf4; exact hs2_f4
    · have hqDB : q ≠ L.D (B - 1) := fun e => hqD (by rw [e]; simp only [W4_ShadowCodec.reg, List.mem_map, List.mem_range]; exact ⟨B - 1, by omega, rfl⟩)
      have hnS : q ∉ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 3) := fun hm => hqS (railSegment_sub_reg_ss L.S B (m + 2) (B - m - 3) (by omega) q hm)
      have hnD : q ∉ W4_ShadowCodec.railSegment L.D (m + 2) (B - m - 3) := fun hm => hqD (railSegment_sub_reg_ss L.D B (m + 2) (B - m - 3) (by omega) q hm)
      rw [hs2_oth q hqf4, hlu1.2.2.2 q hnS hnD, hs0_oth q hqf4 hqs hqDB]
  have hout_sgn : out.basis sgn = σ := by
    have hcnt := List.nodup_iff_count_le_one.mp hn sgn; simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
    have hnS : sgn ∉ W4_ShadowCodec.reg L.S (m + 2) := fun hm => by
      have : 1 ≤ (W4_ShadowCodec.reg L.S B).count sgn := List.count_pos_iff.mpr (by rw [reg_split_m2_ss L.S B m hBm]; exact List.mem_append_left _ hm)
      simp at hcnt; omega
    have hnD : sgn ∉ W4_ShadowCodec.reg L.D B := fun hm => by have := List.count_pos_iff.mpr hm; simp at hcnt; omega
    rw [hlu2.2.2.2.2 sgn hnS hnD, hs2_sgn]
  have hout_f4 : out.basis f4 = s.basis f4 :=
    hout_oth f4 hf4_ne_sgn (fun hm => hf4_not_S f4 hm rfl) (fun hm => hf4_not_D f4 hm rfl)
  have hout_Shi : ∀ q ∈ W4_ShadowCodec.railSegment L.S (m + 2) (B - m - 2), out.basis q = false := fun q hq => by
    have hcnt := List.nodup_iff_count_le_one.mp hn q; simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
    have hnSlo : q ∉ W4_ShadowCodec.reg L.S (m + 2) := fun hm => by
      rw [reg_split_m2_ss L.S B m hBm, List.count_append] at hcnt
      have := List.count_pos_iff.mpr hm; have := List.count_pos_iff.mpr hq; omega
    have hnD : q ∉ W4_ShadowCodec.reg L.D B := fun hm => by
      have : 1 ≤ (W4_ShadowCodec.reg L.S B).count q := List.count_pos_iff.mpr (by rw [reg_split_m2_ss L.S B m hBm]; exact List.mem_append_right _ hq)
      have := List.count_pos_iff.mpr hm; omega
    rw [hlu2.2.2.2.2 q hnSlo hnD]
    rw [railSegment_split_top_ss L.S B m hBm, List.mem_append] at hq
    rcases hq with hq1 | hq2
    · exact hs2_Shi_sub q hq1
    · rcases List.mem_singleton.mp hq2 with rfl; exact hs2_SB
  have hout_C0 : ∀ q ∈ W4_ShadowCodec.reg L.C (m + 2), out.basis q = false := fun q hq => by
    have hcnt := List.nodup_iff_count_le_one.mp hn q; simp only [List.count_cons, List.count_append, List.count_nil] at hcnt
    have hqC := List.count_pos_iff.mpr hq
    have hqs : q ≠ sgn := fun e => by subst e; simp at hcnt; omega
    have hqS : q ∉ W4_ShadowCodec.reg L.S B := fun hm => by have := List.count_pos_iff.mpr hm; omega
    have hqD : q ∉ W4_ShadowCodec.reg L.D B := fun hm => by have := List.count_pos_iff.mpr hm; omega
    rw [hout_oth q hqs hqS hqD, hmid.hC0 q hq]
  exact ⟨hlu2.1.trans hlu1.1, hout_sgn, hout_f4, hout_Slo, hout_Dlo, hout_Shi, hout_Dhi, hout_C0, hout_oth⟩

end ECDSAAdd.Entrant.W4_Q1518_ShadowSpec
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_ShadowSpec (src 5af09c81aa82ef9e) =====
section
-- ===== recut (n1): moved from W4_Q1518_ShadowSpec (2 decl(s)) =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_ShadowSpec
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed
open W4_ShadowCodec W4_ShadowCodecBridge W4_Q1518_Walk380 W4_Q1518_ShadowBridge

/-- Rest-state predicate after `pack380BodyG0` (`B = 132, m = 73, +1b`):
    `S[0..129] = compactF 132 (u - σ) v`, `S[130] = signHost = σ`, `S[131] = 0`,
    `A[0..7] = bitLen (u - σ)`, `flagF380 = decide (2^74 ≤ u + v)`,
    and ALL of `D[0..131]`, `C[0..74]`, `flagU380`, `flagN380` are CLEAN `false`! -/
structure RestState380 (u v : Nat) (σ : Bool) (b : BasisState) : Prop where
  hS : regValue (StairCodec.reg layout380Aligned.S 130) b = StairCodec.compactF 132 (u - σ.toNat) v
  hSign : b (layout380Aligned.S 130) = σ
  hS131 : b (layout380Aligned.S 131) = false
  hA : regValue (StairCodec.reg layout380Aligned.A 8) b = W4_ShadowCodec.bitLen (u - σ.toNat)
  hF3 : b flagF380 = decide (2 ^ 74 ≤ u + v)
  hF4 : b flagU380 = false
  hFN : b flagN380 = false
  hD0 : ∀ q ∈ W4_ShadowCodec.reg layout380Aligned.D 132, b q = false
  hC0 : ∀ q ∈ W4_ShadowCodec.reg layout380Aligned.C 75, b q = false

/-- Rest-state predicate after `pack410BodyG0` (`B = 102, m = 58, +0b`):
    `S[0..99] = compactF 102 (u - σ) v`, `S[100] = signHost = σ`, `S[101] = 0`,
    `A[0..6] = bitLen (u - σ)`, and ALL THREE FLAGS `flagF410, flagU410, flagN410`,
    ALL of `D[0..101]`, and ALL of `C[0..59]` are CLEAN `false`! -/
structure RestState410 (u v : Nat) (σ : Bool) (b : BasisState) : Prop where
  hS : regValue (StairCodec.reg layout410Aligned.S 100) b = StairCodec.compactF 102 (u - σ.toNat) v
  hSign : b (layout410Aligned.S 100) = σ
  hS101 : b (layout410Aligned.S 101) = false
  hA : regValue (StairCodec.reg layout410Aligned.A 7) b = W4_ShadowCodec.bitLen (u - σ.toNat)
  hF3 : b flagF410 = false
  hF4 : b flagU410 = false
  hFN : b flagN410 = false
  hD0 : ∀ q ∈ W4_ShadowCodec.reg layout410Aligned.D 102, b q = false
  hC0 : ∀ q ∈ W4_ShadowCodec.reg layout410Aligned.C 60, b q = false

end ECDSAAdd.Entrant.W4_Q1518_ShadowSpec
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_ShadowSpec (src f37796df62fe9fd8) =====
section
-- ===== recut (n1): moved from W4_Q1518_ShadowSpec (4 decl(s)) =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_ShadowSpec
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed
open W4_ShadowCodec W4_ShadowCodecBridge W4_Q1518_Walk380 W4_Q1518_ShadowBridge

theorem decWork_in_C_A_410 :
    (decWorkSites codecLayout410 102).all (fun q =>
      (W4_ShadowCodec.reg layout410Aligned.A 7).contains q ||
      (W4_ShadowCodec.reg layout410Aligned.C 60).contains q) = true ∧
    (decSites codecLayout410 102).all (fun q => sites410All.contains q) = true := by
  -- n1 RSS relief: membership through bit masks in the kernel decides.
  have hc : ∀ (l : List Wire) (q : Wire), l.contains q = (StairLoan.maskOf l).testBit q := fun l q => by
    rw [StairLoan.testBit_maskOf, List.contains_eq_mem]
  simp only [hc]
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem relocate132_eq_pairs :
    relocate132 = ((List.range 130 |>.map fun i => (dSite132 i, layout380Aligned.S i)) ++
      [(dSite132 131, layout380Aligned.S 130)]).flatMap (fun p => StairPhysicalLayout.moveWire p.1 p.2) ∧
    unrelocate132 = ([(layout380Aligned.S 130, dSite132 131)] ++
      (List.range 130 |>.map fun i => (layout380Aligned.S i, dSite132 i))).flatMap (fun p => StairPhysicalLayout.moveWire p.1 p.2) := by
  constructor <;> simp [relocate132, unrelocate132, List.flatMap_append, List.flatMap_map]

theorem mem_S_decSites {L : StairCodec.Layout} {B : Nat} {q : Wire}
    (hq : q ∈ W4_ShadowCodec.reg L.S B) : q ∈ decSites L B := by
  rw [decSites, ← shadow_reg_eq_codec_reg]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ hq))))

theorem mem_D_decSites {L : StairCodec.Layout} {B : Nat} {q : Wire}
    (hq : q ∈ W4_ShadowCodec.reg L.D B) : q ∈ decSites L B := by
  rw [decSites, ← shadow_reg_eq_codec_reg]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ hq))))

end ECDSAAdd.Entrant.W4_Q1518_ShadowSpec
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_ShadowSpec (src 8880eb5bfb02ee6e) =====
section
-- ===== recut (n1): moved from W4_Q1518_ShadowSpec (1 decl(s)) =====
section
section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_ShadowSpec
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed
open W4_ShadowCodec W4_ShadowCodecBridge W4_Q1518_Walk380 W4_Q1518_ShadowBridge

theorem relocate102_eq_pairs :
    relocate102 = ((List.range 100 |>.map fun i => (dSite102 i, layout410Aligned.S i)) ++
      [(dSite102 101, layout410Aligned.S 100)]).flatMap (fun p => StairPhysicalLayout.moveWire p.1 p.2) ∧
    unrelocate102 = ([(layout410Aligned.S 100, dSite102 101)] ++
      (List.range 100 |>.map fun i => (layout410Aligned.S i, dSite102 i))).flatMap (fun p => StairPhysicalLayout.moveWire p.1 p.2) := by
  constructor <;> simp [relocate102, unrelocate102, List.flatMap_append, List.flatMap_map]

end ECDSAAdd.Entrant.W4_Q1518_ShadowSpec
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_ContractsA2 (src c9201669abee037a) =====
section
-- ===== recut (n1): moved from W4_Q1518_ContractsA2 (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_ContractsA2
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge W4_Q1518_Assembly

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

-- (recut) was: open private ... from Mixed20D

open private ECDSAAdd.Entrant.Stair44WalkSites.tick_sites
  ECDSAAdd.Entrant.Stair44WalkSites.packet_sites
  from ECDSAAdd.Submission.Entrant.StairSideA

-- n1: `half760OddLoan_in_jp` is public on late450 (room layout made it public)

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount
  ECDSAAdd.measurementCount Challenge.gateSlots GatePhysical

theorem pieceOK_phase_of_good1518 {P : Program}
    (h : ∀ q ∈ wires P, good1518B (StairPlaceFast.phasePlaceB q) = true) :
    PieceOK holes68 PP P := by
  apply pieceOK_of_good1518
  intro q hq
  rw [show PP q = StairPlaceFast.phasePlaceB q from StairPlaceFast.phasePlace_eqB q]
  exact h q hq

theorem pieceOK_outer_of_good1518 {P : Program}
    (h : ∀ q ∈ wires P, good1518B (StairPlaceFast.outerPlaceB q) = true) :
    PieceOK holes68 TP P := by
  apply pieceOK_of_good1518
  intro q hq
  rw [show TP q = StairPlaceFast.outerPlaceB q from StairPlaceFast.outerPlace_eqB q]
  exact h q hq

end ECDSAAdd.Entrant.W4_Q1518_ContractsA2
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_ContractsA2 (src e73eda74e8033fbe) =====
section
-- ===== recut (n1): moved from W4_Q1518_ContractsA2 (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_ContractsA2
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge W4_Q1518_Assembly

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

-- (recut) was: open private ... from Mixed20D

open private ECDSAAdd.Entrant.Stair44WalkSites.tick_sites
  ECDSAAdd.Entrant.Stair44WalkSites.packet_sites
  from ECDSAAdd.Submission.Entrant.StairSideA

-- n1: `half760OddLoan_in_jp` is public on late450 (room layout made it public)

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount
  ECDSAAdd.measurementCount Challenge.gateSlots GatePhysical

theorem tailOK_pieceOK {P : Program} (h : TailOK P) : PieceOK holes68 TP P :=
  pieceOK_outer_of_good1518 (fun q hq => (h q hq).1)

end ECDSAAdd.Entrant.W4_Q1518_ContractsA2
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_ContractsA2 (src daf6536d7fced883) =====
section
-- ===== recut (n1): moved from W4_Q1518_ContractsA2 (4 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_ContractsA2
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge W4_Q1518_Assembly

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

-- (recut) was: open private ... from Mixed20D

open private ECDSAAdd.Entrant.Stair44WalkSites.tick_sites
  ECDSAAdd.Entrant.Stair44WalkSites.packet_sites
  from ECDSAAdd.Submission.Entrant.StairSideA

-- n1: `half760OddLoan_in_jp` is public on late450 (room layout made it public)

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount
  ECDSAAdd.measurementCount Challenge.gateSlots GatePhysical

def piExtSpecial (j : Nat) : List Wire :=
  [Placement5.H (2 * j), Placement5.H (2 * j + 1),
   piExt24_0InvB (Placement5.H (2 * j)), piExt24_0InvB (Placement5.H (2 * j + 1)),
   Placement5.H 202, Placement5.H 203,
   Placement5.H 0, Placement5.H 1,
   piExt24_0InvB (Placement5.H 0), piExt24_0InvB (Placement5.H 1)].map base

def shPi0B_A (w : Wire) : Wire := if w < 16 then w else piExt24_0B (w - 16) + 16
def shPiExtB_A (j : Nat) (w : Wire) : Wire := if w < 16 then w else piExt24B j (w - 16) + 16

theorem shiftedPiExt_eqB_A (j : Nat) (w : Wire) :
    shifted (piExt24 j) w = shPiExtB_A j w := by
  change shiftedFn (piExt24 j) w = shPiExtB_A j w
  unfold shiftedFn shPiExtB_A
  split_ifs
  · rfl
  · rw [piExt24_eqB]

end ECDSAAdd.Entrant.W4_Q1518_ContractsA2
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_ContractsA2 (src c230a86b817f1bc4) =====
section
-- ===== recut (n1): moved from W4_Q1518_ContractsA2 (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_ContractsA2
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge W4_Q1518_Assembly

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

-- (recut) was: open private ... from Mixed20D

open private ECDSAAdd.Entrant.Stair44WalkSites.tick_sites
  ECDSAAdd.Entrant.Stair44WalkSites.packet_sites
  from ECDSAAdd.Submission.Entrant.StairSideA

-- n1: `half760OddLoan_in_jp` is public on late450 (room layout made it public)

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount
  ECDSAAdd.measurementCount Challenge.gateSlots GatePhysical

theorem shPiExtB_eq_pi0_of_not_special (j : Nat) (w : Wire)
    (hns : w ∉ piExtSpecial j) :
    shPiExtB_A j w = shPi0B_A w := by
  unfold shPiExtB_A shPi0B_A
  split_ifs with hlt
  · rfl
  · refine congrArg (· + 16) ?_
    set u := w - 16
    have hu_base : base u = w := by unfold base; simp only [Wire] at hlt ⊢; omega
    have hne : ∀ x ∈ [Placement5.H (2 * j), Placement5.H (2 * j + 1),
        piExt24_0InvB (Placement5.H (2 * j)), piExt24_0InvB (Placement5.H (2 * j + 1)),
        Placement5.H 202, Placement5.H 203, Placement5.H 0, Placement5.H 1,
        piExt24_0InvB (Placement5.H 0), piExt24_0InvB (Placement5.H 1)], u ≠ x := by
      intro x hx heq
      apply hns
      exact List.mem_map.mpr ⟨x, hx, heq ▸ hu_base⟩
    have h1 : u ≠ Placement5.H (2 * j) := hne _ (by simp)
    have h2 : u ≠ Placement5.H (2 * j + 1) := hne _ (by simp)
    have h3 : u ≠ piExt24_0InvB (Placement5.H (2 * j)) := hne _ (by simp)
    have h4 : u ≠ piExt24_0InvB (Placement5.H (2 * j + 1)) := hne _ (by simp)
    have h5 : u ≠ Placement5.H 202 := hne _ (by simp)
    have h6 : u ≠ Placement5.H 203 := hne _ (by simp)
    have h7 : u ≠ Placement5.H 0 := hne _ (by simp)
    have h8 : u ≠ Placement5.H 1 := hne _ (by simp)
    have h9 : u ≠ piExt24_0InvB (Placement5.H 0) := hne _ (by simp)
    have h10 : u ≠ piExt24_0InvB (Placement5.H 1) := hne _ (by simp)
    unfold piExt24B
    split_ifs
    · unfold piExt24AB
      dsimp only
      simp only [Nat.mul_zero, Nat.zero_add]
      rw [swB_id_of_ne h1 h7, swB_id_of_ne h2 h8,
          swB_id_of_ne h9 h7, swB_id_of_ne h10 h8, swB_id_of_ne h7 h5, swB_id_of_ne h8 h6]
    · unfold piExt24AB
      dsimp only
      rw [swB_id_of_ne h3 h1, swB_id_of_ne h4 h2, swB_id_of_ne h1 h5, swB_id_of_ne h2 h6]


end ECDSAAdd.Entrant.W4_Q1518_ContractsA2
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_ContractsA2 (src 6ddf9fe3e4f74758) =====
section
-- ===== recut (n1): moved from W4_Q1518_ContractsA2 (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_ContractsA2
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge W4_Q1518_Assembly

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

-- (recut) was: open private ... from Mixed20D

open private ECDSAAdd.Entrant.Stair44WalkSites.tick_sites
  ECDSAAdd.Entrant.Stair44WalkSites.packet_sites
  from ECDSAAdd.Submission.Entrant.StairSideA

-- n1: `half760OddLoan_in_jp` is public on late450 (room layout made it public)

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount
  ECDSAAdd.measurementCount Challenge.gateSlots GatePhysical

theorem pcExtMask_eq : pcExtMask = StairLoan.maskOf ((List.range' 1 101).map packetCarryExt24) := by
  decide +kernel

end ECDSAAdd.Entrant.W4_Q1518_ContractsA2
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_ContractsA2 (src 47695a9e058806da) =====
section
-- ===== recut (n1): moved from W4_Q1518_ContractsA2 (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_ContractsA2
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge W4_Q1518_Assembly

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

-- (recut) was: open private ... from Mixed20D

open private ECDSAAdd.Entrant.Stair44WalkSites.tick_sites
  ECDSAAdd.Entrant.Stair44WalkSites.packet_sites
  from ECDSAAdd.Submission.Entrant.StairSideA

-- n1: `half760OddLoan_in_jp` is public on late450 (room layout made it public)

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount
  ECDSAAdd.measurementCount Challenge.gateSlots GatePhysical

theorem swapPermB_fix_m0 : ∀ (ps : List (Wire × Wire)) (q : Nat),
    q ∉ ps.map Prod.fst → q ∉ ps.map Prod.snd → swapPermB ps q = q
  | [], _, _, _ => rfl
  | (a, b) :: ps, q, h1, h2 => by
    simp only [List.map_cons, List.mem_cons, not_or] at h1 h2
    simp only [swapPermB, swapPermB_fix_m0 ps q h1.2 h2.2, StairPlaceFast.swB_eq, StairPlaceFast.sw,
      if_neg h1.1, if_neg h2.1]

end ECDSAAdd.Entrant.W4_Q1518_ContractsA2
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_ContractsA2 (src 540123f5fa526117) =====
section
-- ===== recut (n1): moved from W4_Q1518_ContractsA2 (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W4_Q1518_ContractsA2
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge W4_Q1518_Assembly

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

-- (recut) was: open private ... from Mixed20D

open private ECDSAAdd.Entrant.Stair44WalkSites.tick_sites
  ECDSAAdd.Entrant.Stair44WalkSites.packet_sites
  from ECDSAAdd.Submission.Entrant.StairSideA

-- n1: `half760OddLoan_in_jp` is public on late450 (room layout made it public)

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount
  ECDSAAdd.measurementCount Challenge.gateSlots GatePhysical

/-- Structural `TailOK` of the two `Q = 1,518` end-packets (`retiredRoles68_24`, `rHosts68`, depth-67 correction loan)
    and `HalfFieldOB5.copyN` (the W3 proof with the Q1518 tables). -/
theorem endPackets24_tailOK :
    TailOK (renameProgram (OB5.sig 511) endPacket760DivOddLoanExt24) ∧
    TailOK (renameProgram (OB5.sig 511) endPacket760OddLoanExt24) ∧ TailOK HalfFieldOB5.copyN := by
  -- structural O(1) support proofs (ZERO `rebindMany` / `Equiv.swap` reduction in `decide +kernel`!):
  let sw760B (w : Wire) : Wire := StairPlaceFast.swB (base 760) (base 717) w
  let sw719B (w : Wire) : Wire := StairPlaceFast.swB (base 719) (base 510) w
  let shPi0B (q : Wire) : Wire := if q < 16 then q else piExt24_0B (q - 16) + 16
  have hsw_eq : ∀ (a b w : Wire), Equiv.swap a b w = StairPlaceFast.swB a b w := swap_eq_swB
  have hshPi0 : ∀ q, shifted piExt24_0 q = shPi0B q := fun q => by
    change shiftedFn piExt24_0 q = shPi0B q
    unfold shiftedFn; dsimp only [shPi0B]
    split_ifs
    · rfl
    · rw [piExt24_0_eqB]
  let checkPost (z : Wire) : Bool :=
    outerGoodMask.testBit (OB5.sig 511 (sw760B (shPi0B z)))
  let checkD (z : Wire) : Bool := checkPost (sw719B z)
  have hbase_lw : checkPost (base 510) = true ∧ checkPost (base 2409) = true ∧ checkD (base 512) = true := by
    decide +kernel
  have hlw_ok : ∀ (P : Program), (∀ z ∈ wires P, checkD z = true) →
      TailOK (renameProgram (OB5.sig 511)
        (renameProgram (Equiv.swap (base 760) (base 717))
          (renameProgram (shifted piExt24_0) (ControlLoan1589.loanWindow (base 510) (base 2409) (base 719) P)))) := by
    intro P hP q hq
    rw [renameProgram_support, Finset.mem_image] at hq; obtain ⟨u, hu, rfl⟩ := hq
    rw [renameProgram_support, Finset.mem_image] at hu; obtain ⟨v, hv, rfl⟩ := hu
    rw [renameProgram_support, Finset.mem_image] at hv; obtain ⟨z, hz, rfl⟩ := hv
    have hchk : checkPost z = true := by
      rcases Finset.mem_union.mp (ControlLoan1589.loanWindow_support _ _ _ _ hz) with h | h
      · rcases Finset.mem_insert.mp h with rfl | h'
        · exact hbase_lw.1
        · rw [Finset.mem_singleton.mp h']; exact hbase_lw.2.1
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
        rw [hsw_eq]
        exact hP a ha
    rw [hsw_eq, hshPi0]
    exact outerGood_caller hchk
  have hendD : TailOK (renameProgram (OB5.sig 511) endPacket760DivOddLoanExt24) := by
    let r62Mask : Nat := retM
    let h62Mask : Nat :=
      1310933508604055428641197707643589661559269721378233732876564475853065112306613877358097875744485641588039103328666200205854406947605972246290645447846477025653186480197730250253414751219226044535742248244017496790658998614265967979888616177493593959668381847040958230953237585549978083179231918718623793487200926385832645934491073414771634330593839154876877270768783736900605114601307431271992626545923797426199634835736611494047880796024048858973492573725692635633991689065993654811475107343802914627058764075061586087743457768873694256610678666909075458963778601326242840529159760361072791506002745399992992383422224899306135619163824967762575360
    have hr62M_eq : r62Mask = StairLoan.maskOf retiredRoles68_24 := retM_eq
    have hh62M_eq : h62Mask = StairLoan.maskOf rHosts68 := by decide +kernel
    let mD : Nat :=
      9948084948989955582843722883607641090480252720987142242163750049706807209497689279030096490812000717558694094086267427007447291831728654312374261440889254100819549154333648363966929267473674994022207489270952353556210920451540313447365215472154712642536795696779621190444054408793793967555301180281506302108320820479346018453949835299482502643028244835467585133051560501747380627832178492541306456932077088510318257227095203025103620639653280397034533777586876795310607207432725187213819574697390672110946866880565876477159373139481741023724100097840698206575286024143458451185177595764694521802434327805134624858847003846333527081403088763977297701931418157540549216339096204165225658319638687549301783207149529542578590680350720
    let mDPre : Nat :=
      9948084948989955582843722883607641090480252720987142242163750049706807209497689280341029999416056146199891801729857088566717013209962387188938737293954366407433426512431524108452570855512778322688407695125359301162183166742185761293842241125341192840267045950194372409670098944536042211572797970940504916374288800367962195947543794967864349683986475788705170683029643680979299346455971979742232842764723023001391671998729533618942775516530551165818270678191991396618038479425351733137617000897013187063977862858163089333871896007379414683191360914125215244115681586049817004607570793680863321568292005591417901634369014108475674462409384597862095627362668521545962844562122728817744837426593202157050346407359262769690611380387840
    have hmD_eq : mD = StairLoan.maskOf (half760Env.filter (fun z => mD.testBit z)) := by decide +kernel
    have hmDPre_eq : mDPre = StairLoan.maskOf (half760Env.filter (fun z => mDPre.testBit z)) := by decide +kernel
    have hmD_ok : half760Env.all (fun z =>
        !(mD.testBit z) || (!(h62Mask.testBit z) && (r62Mask.testBit z || checkD z))) = true ∧
        half760Env.all (fun z => !(mDPre.testBit z) || checkD z) = true := by decide +kernel
    have hD_chk :
        allSites (fun z => mDPre.testBit z) (OddFullPass.CompareDecoderOdd.k5PreOdd ++ OddFullPass.CompareDecoderOdd.k5SufOdd) = true ∧
        allSites (fun z => mD.testBit z) OddFullPass.CompareDecoderOdd.window760Odd0 = true ∧
        rHosts68.all checkD = true := by
      decide +kernel
    have hmD_sound : ∀ z : Wire, mD.testBit z = true →
        (!(h62Mask.testBit z) && (r62Mask.testBit z || checkD z)) = true := by
      intro z hz
      have hmem : z ∈ half760Env := (List.mem_filter.mp (StairLoan.mem_of_maskOf (hmD_eq ▸ hz))).1
      have h0 := List.all_eq_true.mp hmD_ok.1 z hmem
      rw [hz] at h0; simpa using h0
    have hD_pre : ∀ z ∈ wires (OddFullPass.CompareDecoderOdd.k5PreOdd ++ OddFullPass.CompareDecoderOdd.k5SufOdd),
        checkD z = true := by
      intro z hz
      have hb := allSites_sound hD_chk.1 z hz
      have hmem : z ∈ half760Env := (List.mem_filter.mp (StairLoan.mem_of_maskOf (hmDPre_eq ▸ hb))).1
      have h0 := List.all_eq_true.mp hmD_ok.2 z hmem
      rw [hb] at h0; simpa using h0
    apply hlw_ok
    intro z hz
    rw [wires_append, Finset.mem_union] at hz
    rcases hz with hz | hpad
    · have hz' : z ∈ wires cellDecoderOddLoanExt24 := by
        rw [LaneI.mem_wires_iff] at hz ⊢
        obtain ⟨ins, hins, hzi⟩ := hz
        exact ⟨ins, (List.eraseIdx_sublist _ _).subset hins, hzi⟩
      unfold cellDecoderOddLoanExt24 at hz'
      simp only [wires_append, Finset.mem_union] at hz'
      rcases hz' with (hpre | hwin) | hsuf
      · exact hD_pre z (by rw [wires_append, Finset.mem_union]; exact Or.inl hpre)
      · have hhf : ∀ h ∈ rHosts68, h ∉ wires OddFullPass.CompareDecoderOdd.window760Odd0 := by
          intro h hh hmem
          have h0 := (Bool.and_eq_true _ _).mp (hmD_sound h (allSites_sound hD_chk.2.1 h hmem))
          have hb : h62Mask.testBit h = true := hh62M_eq.symm ▸ (StairLoan.testBit_maskOf _ _).trans (decide_eq_true hh)
          rw [hb] at h0; exact Bool.false_ne_true h0.1
        have hrf := StairLoan.rebindMany_roles_free retiredRoles68_24 rHosts68
          OddFullPass.CompareDecoderOdd.window760Odd0 rHosts68_length.symm rHosts68_nodup hhf
        have hsub := StairLoanSupport.rebindMany_support_loose retiredRoles68_24 rHosts68
          OddFullPass.CompareDecoderOdd.window760Odd0 hwin
        simp only [Finset.mem_union, List.mem_toFinset] at hsub
        rcases hsub with (horig | hrole) | hhost
        · have h0 := (Bool.and_eq_true _ _).mp (hmD_sound z (allSites_sound hD_chk.2.1 z horig))
          rcases (Bool.or_eq_true _ _).mp h0.2 with hr | hok
          · exact absurd hwin (hrf z (StairLoan.mem_of_maskOf (hr62M_eq ▸ hr)))
          · exact hok
        · exact absurd hwin (hrf z hrole)
        · exact List.all_eq_true.mp hD_chk.2.2 z hhost
      · exact hD_pre z (by rw [wires_append, Finset.mem_union]; exact Or.inr hsuf)
    · have hc := (InverseEndpointWires.pad_facts 507 (base 512)).2.2.2.1 hpad
      rw [Finset.mem_singleton.mp hc]; exact hbase_lw.2.2
  have hendM : TailOK (renameProgram (OB5.sig 511) endPacket760OddLoanExt24) := by
    let L := Q6EndpointCell.ports base (base 2409)
    let y0 := L.y.getD 0 0
    let checkM (z : Wire) : Bool := checkD (StairPlaceFast.swB (InverseTailC.last L) L.lower z)
    let r61Mask : Nat :=
      12320783580498067459569208628118608645791224020746954355818116601681724885346859517827598781396775389854488961944495127274380850252522949945866264015412453185037076667400626418968889867510100313405796321772808382168526457878416696803328
    have hr61M_eq : r61Mask = StairLoan.maskOf (retiredRoles68_24.take 67) := by decide +kernel
    let corrBase : List Wire :=
      L.ymsb :: L.parity :: L.one :: L.r ++ (L.carry.take 255).filter (fun w => !(r61Mask.testBit w))
    let corrBaseM : Nat :=
      62781242384605915295659323688603520176084600672948022316426733918026643613066959860939777875573266492424404367540887924459747873988188278909438911330928077725176223342897563824804137570288916355157321544797379359722238712845197583748937087167346906390414639121082361667803726933424325039344089279338125909469618521831514824550357990843714485829506475018435237276647022544514123347617429736858764869084952830984105813633682216782668657962156472568823969088998206010227434794917142129933524338978368301980368325241856431921859915106426362331905274263867803259785225987783179372195155755493006527145467965541165532542153800487190388871045735523188110888307606422529012991080621913508843733253713362419712
    have hcorrBaseM_eq : corrBaseM = StairLoan.maskOf corrBase := by decide +kernel
    let endMGoodMask : Nat :=
      9948084948989955582843722883607641090480252720987142242163750049706807209497689280341029999416056146199891801729857088566717013209962387188938737293954366407433426512431524108452570854927473451147833828236941164909565162967457065907820151031213540066906665740450405167985597106027653632307588842447187371905580280244597131357513223482938195807282732737328617621251675034290213616560817286520601794306472071173960340467642599521265767176886245327228634348740350594680697374129915366381369858380649824302350672098049164535149946343334222182239349987510297634095662242854961200226004918471490367521537655350427082521614582272393627364456957413180221287296452768106997318289504253213621436193517603526985533231598961825876285084139520
    have hendM_eq : endMGoodMask = StairLoan.maskOf (half760Env.filter (fun z => endMGoodMask.testBit z)) := by
      decide +kernel
    have hendM_mask_ok :
        half760Env.all (fun z => !(endMGoodMask.testBit z) || checkM z) = true := by
      decide +kernel
    have hendM_of_mask : ∀ z : Wire, endMGoodMask.testBit z = true → checkM z = true := by
      intro z hz
      have hmem : z ∈ half760Env := (List.mem_filter.mp (StairLoan.mem_of_maskOf (hendM_eq ▸ hz))).1
      have ht := List.all_eq_true.mp hendM_mask_ok z hmem
      rw [hz] at ht; exact by simpa using ht
    have hM_chk :
        checkD L.sign = true ∧
        (L.sign :: L.parity :: L.ymsb :: L.r0 :: (L.ylow.headD L.ymsb) :: y0 ::
          (L.ylow.getD 0 0) :: (L.low.getD 0 0) :: (L.y ++ L.r)).all (fun z => endMGoodMask.testBit z) = true ∧
        allSites (fun z => endMGoodMask.testBit z) (OddFullPass.InverseTailCOdd.prepOddClean L) = true ∧
        corrBase.all (fun z => checkM (StairPlaceFast.swB (base 713) y0 z)) = true ∧
        allSites (fun z => corrBaseM.testBit z) (signComplement L.ymsb L.r) = true := by
      decide +kernel
    have hdec_raw_ok : ∀ u, u ∈ wires (OddFullPass.InverseTailCOdd.decisionOddLoan44 L) ∨
        u ∈ wires (OddFullPass.InverseTailCOdd.rawOddLoan44 L) ∨
        u ∈ wires ([.CX L.r0 L.parity, .CX (L.ylow.headD L.ymsb) L.parity, .CX L.sign L.parity,
          .CX L.r0 y0, .CX L.sign y0, .CX L.parity y0] : Program) →
        endMGoodMask.testBit u = true := by
      have hmemL : ∀ z ∈ L.sign :: L.parity :: L.ymsb :: L.r0 :: (L.ylow.headD L.ymsb) :: y0 ::
          (L.ylow.getD 0 0) :: (L.low.getD 0 0) :: (L.y ++ L.r), endMGoodMask.testBit z = true :=
        List.all_eq_true.mp hM_chk.2.1
      have hyl_sub : ∀ z ∈ L.ylow, z ∈ L.y := fun z hz => by
        unfold BalancedCleanup.Layout.y; exact List.mem_append_left _ hz
      have hlo_sub : ∀ z ∈ L.low, z ∈ L.r := fun z hz => by
        have h : L.low.all (fun w => L.r.contains w) = true := by decide +kernel
        exact List.contains_iff_mem.mp (List.all_eq_true.mp h z hz)
      have hr1_mem : L.r.getD 1 0 ∈ L.r := by
        have hlt : 1 < L.r.length := by decide +kernel
        rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
      have hr0_mem : L.r.getD 0 0 ∈ L.r := by
        have hlt : 0 < L.r.length := by decide +kernel
        rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
      intro u hu
      rcases hu with hd | hr | hfin
      · unfold OddFullPass.InverseTailCOdd.decisionOddLoan44 at hd
        simp only [wires_append, wires_reverse, Finset.mem_union] at hd
        rcases hd with (((h1 | h2) | h3) | h4) | h5
        · exact allSites_sound hM_chk.2.2.1 u h1
        · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at h2
          rcases h2 with rfl | rfl | rfl <;> exact hmemL _ (by simp only [List.mem_cons, List.mem_append, true_or, or_true])
        · have hs := List.mem_toFinset.mp (compareSelected_wires_q18 _ _ _ _ _ _ h3)
          simp only [List.mem_cons, List.mem_append] at hs
          rcases hs with rfl | rfl | rfl | hy | hl
          · exact hmemL _ (by simp only [List.mem_cons, List.mem_append, true_or, or_true])
          · exact hmemL _ (by simp only [List.mem_cons, List.mem_append, true_or, or_true])
          · exact hmemL _ (by simp only [List.mem_cons, List.mem_append, true_or, or_true])
          · exact hmemL _ (by simp only [List.mem_cons, List.mem_append, hyl_sub u (List.mem_of_mem_drop hy), true_or, or_true])
          · exact hmemL _ (by simp only [List.mem_cons, List.mem_append, hlo_sub u (List.mem_of_mem_drop hl), true_or, or_true])
        · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc] at h4
          rcases h4 with rfl | rfl | rfl | rfl | rfl <;> exact hmemL _ (by simp only [List.mem_cons, List.mem_append, true_or, or_true])
        · exact allSites_sound hM_chk.2.2.1 u h5
      · unfold OddFullPass.InverseTailCOdd.rawOddLoan44 at hr
        simp only [wires_append, Finset.mem_union] at hr
        rcases hr with ((h1 | h2) | h3) | h4
        · exact allSites_sound hM_chk.2.2.1 u (by unfold OddFullPass.InverseTailCOdd.prepOddClean; rw [wires_append, Finset.mem_union]; exact Or.inl h1)
        · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc] at h2
          rcases h2 with rfl | rfl | rfl | rfl | rfl
          · exact hmemL _ (by simp only [List.mem_cons, List.mem_append, true_or, or_true])
          · exact hmemL _ (by simp only [y0, List.mem_cons, List.mem_append, true_or, or_true])
          · exact hmemL _ (by simp only [List.mem_cons, List.mem_append, hr1_mem, true_or, or_true])
          · exact hmemL _ (by simp only [List.mem_cons, List.mem_append, true_or, or_true])
          · exact hmemL _ (by simp only [List.mem_cons, List.mem_append, hr1_mem, true_or, or_true])
        · have hs := List.mem_toFinset.mp (rawAddClean_wires_q18 _ _ _ h3)
          simp only [List.mem_cons, List.mem_append] at hs
          rcases hs with rfl | hy | hrl
          · exact hmemL _ (by simp only [List.mem_cons, List.mem_append, true_or, or_true])
          · exact hmemL _ (by simp only [List.mem_cons, List.mem_append, hy, true_or, or_true])
          · exact hmemL _ (by simp only [List.mem_cons, List.mem_append, List.mem_of_mem_drop hrl, true_or, or_true])
        · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc] at h4
          rcases h4 with rfl | rfl | rfl | rfl | rfl
          · exact hmemL _ (by simp only [List.mem_cons, List.mem_append, true_or, or_true])
          · exact hmemL _ (by simp only [y0, List.mem_cons, List.mem_append, true_or, or_true])
          · exact hmemL _ (by simp only [List.mem_cons, List.mem_append, hr0_mem, true_or, or_true])
          · exact hmemL _ (by simp only [List.mem_cons, List.mem_append, true_or, or_true])
          · exact hmemL _ (by simp only [List.mem_cons, List.mem_append, hr0_mem, true_or, or_true])
      · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc] at hfin
        rcases hfin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact hmemL _ (by simp only [List.mem_cons, List.mem_append, true_or, or_true])
    have hsub67_ok : ∀ z ∈ wires (StairLoan.mappedSubLoan 67 (retiredRoles68_24.take 67)
        (mappedConstant (some L.parity) 256 p) L.r (L.carry.take 255) L.one), z ∈ corrBase := by
      have hlen_c : (mappedConstant (some L.parity) 256 p).length = L.r.length ∧
          (L.carry.take 255).length + 1 = L.r.length ∧
          67 + 1 ≤ (L.carry.take 255).length ∧
          67 ≤ (retiredRoles68_24.take 67).length := by decide +kernel
      have hnd1 : (L.one :: (L.r ++ L.carry.take 255)).Nodup :=
        PeakNodup.nodup_of_mask _ (by decide +kernel)
      have hnd2 : ((retiredRoles68_24.take 67).take 67 ++ (L.carry.take 255).take 67).Nodup :=
        PeakNodup.nodup_of_mask _ (by decide +kernel)
      have hpar_not : L.parity ∉ L.one :: (L.r ++ L.carry.take 255) := by decide +kernel
      have haway : ∀ w ∈ mappedWires (mappedConstant (some L.parity) 256 p),
          w ∉ L.one :: (L.r ++ L.carry.take 255) := fun w hw => by
        have := (Option.mem_some_iff.mp (mappedConstant_wires (some L.parity) 256 p w hw)).symm
        subst this; exact hpar_not
      have hrole_chk :
          ((retiredRoles68_24.take 67).take 67).all (fun r =>
            !(L.r.contains r) && decide (r ≠ L.parity) && decide (r ≠ L.one) &&
            !(((L.carry.take 255).take 68).contains r)) = true ∧
          ((L.carry.take 255).take 67).all (fun c => corrBaseM.testBit c) = true := by
        decide +kernel
      have hsub67 := StairLoanSupport.mappedSubLoan_support_lift 67 (retiredRoles68_24.take 67)
        (mappedConstant (some L.parity) 256 p) L.r (L.carry.take 255) L.one
        hlen_c.1 hlen_c.2.1 hlen_c.2.2.1 hlen_c.2.2.2 hnd1 haway hnd2
        (fun r hr hmem => by
          have h0 := List.all_eq_true.mp hrole_chk.1 r hr
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h0
          simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with ((hm1 | hm2) | hm3) | hm4
          · have hmp : r ∈ mappedWires (mappedConstant (some L.parity) 256 p) := by
              have htk : mappedWires ((mappedConstant (some L.parity) 256 p).take 68) ⊆
                  mappedWires (mappedConstant (some L.parity) 256 p) := by
                intro a ha
                rw [mappedWires, List.mem_flatMap] at ha ⊢
                obtain ⟨b, hb, hba⟩ := ha
                exact ⟨b, List.mem_of_mem_take hb, hba⟩
              exact htk hm1
            have heq := (Option.mem_some_iff.mp (mappedConstant_wires (some L.parity) 256 p r hmp)).symm
            exact h0.1.1.2 heq
          · exact Bool.false_ne_true (h0.1.1.1.symm.trans (List.contains_iff_mem.mpr (List.mem_of_mem_take hm2)))
          · exact Bool.false_ne_true (h0.2.symm.trans (List.contains_iff_mem.mpr hm3))
          · exact h0.1.2 hm4)
        (fun r hr hmem => by
          have h0 := List.all_eq_true.mp hrole_chk.1 r hr
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h0
          exact Bool.false_ne_true (h0.1.1.1.symm.trans (List.contains_iff_mem.mpr hmem)))
      intro z hz
      rcases Finset.mem_union.mp (hsub67 hz) with h1 | h2
      · obtain ⟨hm_sub, hnot_r⟩ := Finset.mem_sdiff.mp h1
        have hmw := List.mem_toFinset.mp (mappedSub_wires_subset _ _ _ _ hm_sub)
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_assoc] at hmw
        simp only [corrBase, List.mem_cons, List.mem_append, List.mem_filter]
        rcases hmw with hbit | hr | hc | rfl
        · have heq := (Option.mem_some_iff.mp (mappedConstant_wires (some L.parity) 256 p z hbit)).symm
          exact Or.inl (Or.inr (Or.inl heq))
        · exact Or.inl (Or.inr (Or.inr (Or.inr hr)))
        · refine Or.inr ⟨hc, ?_⟩
          have hnr : z ∉ retiredRoles68_24.take 67 := fun hm =>
            hnot_r (List.mem_toFinset.mpr (by simpa only [List.take_take, Nat.min_self] using hm))
          rw [hr61M_eq, StairLoan.testBit_maskOf, decide_eq_false hnr]; rfl
        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact StairLoan.mem_of_maskOf (hcorrBaseM_eq ▸ List.all_eq_true.mp hrole_chk.2 z (List.mem_toFinset.mp h2))
    apply hlw_ok
    intro z hz
    unfold paddedOddLoan68 halfOddLoan68 tailBorrowedOddLoan68 at hz
    simp only [wires_append, Finset.mem_union] at hz
    rcases hz with (((hx1 | hbor) | hx2) | hpad)
    · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at hx1
      rw [hx1]; exact hM_chk.1
    · rw [renameProgram_support, Finset.mem_image] at hbor
      obtain ⟨u, hu, rfl⟩ := hbor
      unfold InverseTailC.borrowSwap
      rw [hsw_eq]
      change checkM u = true
      unfold tailProgramOddLoan68 at hu
      simp only [wires_append, Finset.mem_union] at hu
      rcases hu with ((hdec | hraw) | hcor) | hfin
      · exact hendM_of_mask u (hdec_raw_ok u (Or.inl hdec))
      · exact hendM_of_mask u (hdec_raw_ok u (Or.inr (Or.inl hraw)))
      · unfold correctionOddLoan67 at hcor
        simp only [wires_append, Finset.mem_union] at hcor
        rcases hcor with (hpre | hmid) | hsuf
        · exact hendM_of_mask u (hdec_raw_ok u (Or.inr (Or.inr (by simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at hpre ⊢; tauto))))
        · rw [renameProgram_support, Finset.mem_image] at hmid
          obtain ⟨v, hv, rfl⟩ := hmid
          rw [hsw_eq]
          have hv_mem : v ∈ corrBase := by
            unfold correctionLoan67 at hv
            simp only [wires_append, Finset.mem_union] at hv
            rcases hv with (hs1 | h61) | hs2
            · exact StairLoan.mem_of_maskOf (hcorrBaseM_eq ▸ allSites_sound hM_chk.2.2.2.2 v hs1)
            · exact hsub67_ok v h61
            · exact StairLoan.mem_of_maskOf (hcorrBaseM_eq ▸ allSites_sound hM_chk.2.2.2.2 v hs2)
          exact List.all_eq_true.mp hM_chk.2.2.2.1 v hv_mem
        · exact hendM_of_mask u (hdec_raw_ok u (Or.inr (Or.inr (by simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at hsuf ⊢; tauto))))
      · exact hendM_of_mask u (hdec_raw_ok u (Or.inr (Or.inr (by simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at hfin ⊢; tauto))))
    · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at hx2
      rw [hx2]; exact hM_chk.1
    · have hc := (InverseEndpointWires.pad_facts 256 (base 512)).2.2.2.1 hpad
      rw [Finset.mem_singleton.mp hc]; exact hbase_lw.2.2
  have hcopy : TailOK HalfFieldOB5.copyN :=
    tailOK_of_allSites (by decide +kernel)
  exact ⟨hendD, hendM, hcopy⟩

end ECDSAAdd.Entrant.W4_Q1518_ContractsA2
end
end
end

-- ===== recut (n1): piece W4_Q1518_Row87 (src 891628ac59a2894d) =====
section
/-!
# `W4_Q1518_Row87`: the row-87 codec swap `rowSwapPerm24C87` against the plain `rowSwapPerm24 87`

`rowSwapPerm24 87` sends `bSite 16..20` to `1617, 1615, 1612, 1610, 1607`.  Those five wires are also the stock
row-87 codec work wires `lowWork 8..12`, so a stock codec program renamed by the plain swap puts `lowWork 8..12`
on five `Omit24` holes.  `rowSwapPerm24C87` (in `W4_Q1518_Walk380`) is the plain swap after the five
`codecSpare87` swaps: the stock `lowWork 8..12` go to the idle payload letters `1581, 1579, 1578, 1576, 1574`.

This file gives the two facts that carry a statement about `renameProgram (rowSwapPerm24 87) P` over to
`renameProgram rowSwapPerm24C87 P`:

* `renameProgram_rowSwapPerm24C87`: the codec swap is the plain swap applied to `renameProgram codecSparePerm87 P`;
* `codecSpare87_run`: `renameProgram codecSparePerm87 P` runs as `P` when the ten spare wires are clean before
  and after `P`;

and `rowSwapPerm24C87_eq_plain`: the two swaps agree outside the ten spare wires.
-/

section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_Row87

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairPhysicalLayout StairSiteAvoidance StairConcreteAssembly StairPacket
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs W4_Q1518_ShadowBridge W4_Q1518_Assembly

/-- The five `lowWork` wires are five of the `rowTargets24 87` (positions `2..6`, the homes of `bSite 16..20`). -/
theorem spareLow87_targets :
    spareLow87 = ((W4_Q1518_Roles.rowTargets24 87).drop 2).take 5 := by
  decide +kernel

/-- `swapPermB` fixes every wire that occurs in none of its pairs. -/
theorem swapPermB_fix_of_not_mem : ∀ (ps : List (Nat × Nat)) (q : Nat),
    q ∉ ps.map Prod.fst → q ∉ ps.map Prod.snd → swapPermB ps q = q
  | [], _, _, _ => rfl
  | (a, b) :: ps, q, h1, h2 => by
    simp only [List.map_cons, List.mem_cons, not_or] at h1 h2
    simp only [swapPermB, swapPermB_fix_of_not_mem ps q h1.2 h2.2, StairPlaceFast.swB_eq, StairPlaceFast.sw,
      if_neg h1.1, if_neg h2.1]

/-- `rowSwapPerm24C87` is the plain row-87 swap after the five spare swaps. -/
theorem rowSwapPerm24C87_apply (q : Wire) :
    rowSwapPerm24C87 q = rowSwapPerm24 87 (codecSparePerm87 q) :=
  swapPerm_append (rowSwapPairs24 87) codecSpare87 q

/-- A program under the codec swap is the spare-swapped program under the plain row-87 swap. -/
theorem renameProgram_rowSwapPerm24C87 (P : Program) :
    renameProgram rowSwapPerm24C87 P =
      renameProgram (rowSwapPerm24 87) (renameProgram codecSparePerm87 P) := by
  have hfun : (rowSwapPerm24C87 : Wire → Wire) =
      (rowSwapPerm24 87 : Wire → Wire) ∘ (codecSparePerm87 : Wire → Wire) :=
    funext rowSwapPerm24C87_apply
  rw [renameProgram_comp, hfun]

/-- Outside the ten spare wires the spare swap is the identity. -/
theorem codecSparePerm87_fix (q : Wire) (hq : q ∉ spareLow87 ++ spareLetters87) :
    codecSparePerm87 q = q := by
  rw [codecSparePerm87, swapPerm_eqB]
  exact swapPermB_fix_of_not_mem codecSpare87 q
    (fun h => hq (List.mem_append_left _ h)) (fun h => hq (List.mem_append_right _ h))

/-- Outside the ten spare wires the codec swap is the plain row-87 swap. -/
theorem rowSwapPerm24C87_eq_plain (q : Wire) (hq : q ∉ spareLow87 ++ spareLetters87) :
    rowSwapPerm24C87 q = rowSwapPerm24 87 q := by
  rw [rowSwapPerm24C87_apply, codecSparePerm87_fix q hq]

/-- A program that touches none of the ten spare wires is unchanged by the spare swap. -/
theorem renameProgram_codecSparePerm87_of_avoid (P : Program)
    (h : ∀ q ∈ wires P, q ∉ spareLow87 ++ spareLetters87) :
    renameProgram codecSparePerm87 P = P := by
  have hc : renameProgram codecSparePerm87 P = renameProgram (fun q => q) P :=
    renameProgram_congr_support _ _ P (fun q hq => codecSparePerm87_fix q (h q hq))
  rw [hc, StairField2V3Win.renameProgram_id']

end ECDSAAdd.Entrant.W4_Q1518_Row87
end
end

-- ===== recut (n1): piece moved from W4_Q1518_LoanProofs2 (src fd7627758148921a) =====
section
-- ===== recut (n1): moved from W4_Q1518_LoanProofs2 (1 decl(s)) =====
section
section
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_LoanProofs2
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
-- (recut) dropped namespace(s) from the next open (DEAD or above Mixed20D): StockArchiveBanks
open StairPacket StairLoan
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)
open private
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.frontFastOdd_spec
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.odd_upperStages_correct
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.oddRbit
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.odd_bits_spec
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.window760Odd0_correct
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.loanWindow_div_eq
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.run_rename_eq_of_outside
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.rawOddLoan44_correct
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.correctionOddLoan43_run_eq
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.run_cx2_clear
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.correctionLoan43_run_eq
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.loanWindow_eq
  from ECDSAAdd.Submission.Entrant.OddField

-- (recut) dropped: open WindowFieldCosts (placedPrefix_run) (DEAD or above Mixed20D)
open OddFullPass.CompareDecoderOdd (frontFastOdd_spec odd_upperStages_correct oddRbit
  odd_bits_spec window760Odd0_correct loanWindow_div_eq run_rename_eq_of_outside)
open OddFullPass.InverseTailCOdd (rawOddLoan44_correct correctionOddLoan43_run_eq
  run_cx2_clear correctionLoan43_run_eq loanWindow_eq)

attribute [local irreducible] run measurementCount wires renameProgram toffoliCount

theorem cellDecoderOddLoanExt24X_correct (Y : Fp) (sigma : Bool) (s : State) (m : List Bool)
    (ys : regValue DecoderBiasReuse.fixedLayout.y s.basis = P1Life.oddWord Y)
    (rs : regValue DecoderBiasReuse.fixedLayout.r s.basis = P1Life.oddWord ((if sigma then 1 else 3) * Y))
    (sig : s.basis DecoderBiasReuse.fixedLayout.sigma = sigma)
    (hc : s.basis DecoderBiasReuse.fixedLayout.h = false)
    (bc : s.basis DecoderBiasReuse.fixedLayout.bias = false)
    (cc : ∀ q ∈ DecoderBiasReuse.fixedLayout.carry, s.basis q = false) :
    (run cellDecoderOddLoanExt24X m s).phase = s.phase ∧
    (∀ q, q ∉ DecoderBiasReuse.fixedLayout.r → (run cellDecoderOddLoanExt24X m s).basis q = s.basis q) ∧
    regValue DecoderBiasReuse.fixedLayout.r (run cellDecoderOddLoanExt24X m s).basis = P1Life.oddWord Y := by
  rw [cellDecoderOddLoanExt24X_run m s bc]
  exact cellDecoderOddLoanExt24_correct Y sigma s m ys rs sig hc bc cc

end ECDSAAdd.Entrant.W4_Q1518_LoanProofs2
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_LoanProofs2 (src 72bbf7b709282e8a) =====
section
-- ===== recut (n1): moved from W4_Q1518_LoanProofs2 (2 decl(s)) =====
section
section
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_LoanProofs2
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
-- (recut) dropped namespace(s) from the next open (DEAD or above Mixed20D): StockArchiveBanks
open StairPacket StairLoan
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)
open private
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.frontFastOdd_spec
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.odd_upperStages_correct
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.oddRbit
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.odd_bits_spec
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.window760Odd0_correct
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.loanWindow_div_eq
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.run_rename_eq_of_outside
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.rawOddLoan44_correct
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.correctionOddLoan43_run_eq
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.run_cx2_clear
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.correctionLoan43_run_eq
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.loanWindow_eq
  from ECDSAAdd.Submission.Entrant.OddField

-- (recut) dropped: open WindowFieldCosts (placedPrefix_run) (DEAD or above Mixed20D)
open OddFullPass.CompareDecoderOdd (frontFastOdd_spec odd_upperStages_correct oddRbit
  odd_bits_spec window760Odd0_correct loanWindow_div_eq run_rename_eq_of_outside)
open OddFullPass.InverseTailCOdd (rawOddLoan44_correct correctionOddLoan43_run_eq
  run_cx2_clear correctionLoan43_run_eq loanWindow_eq)

attribute [local irreducible] run measurementCount wires renameProgram toffoliCount

theorem rowSwap24_segment_run (B : Nat) (P : Program) (s : State) (m : List Bool)
    (hIn : ∀ q ∈ rowOmit24 ++ W4_Q1518_Roles.rowTargets24 B, s.basis q = false)
    (hOut : ∀ q ∈ rowOmit24 ++ W4_Q1518_Roles.rowTargets24 B, (run P m s).basis q = false) :
    run (renameProgram (rowSwapPerm24 B) P) m s = run P m s :=
  swapPerm_run (rowSwapPairs24 B) P s m
    (fun p hp => let hm := List.of_mem_zip hp; ⟨hIn p.1 (List.mem_append_left _ hm.1), hIn p.2 (List.mem_append_right _ hm.2)⟩)
    (fun p hp => let hm := List.of_mem_zip hp; ⟨hOut p.1 (List.mem_append_left _ hm.1), hOut p.2 (List.mem_append_right _ hm.2)⟩)

theorem rowSwapPairs24_nodup (B : Nat) (hB : B ∈ ([87, 62, 47, 32, 22, 12] : List Nat)) :
    ((rowSwapPairs24 B).map Prod.fst ++ (rowSwapPairs24 B).map Prod.snd).Nodup := by
  have hrow := rowSites_swapped_good1518 B hB
  have hlen : rowOmit24.length = (W4_Q1518_Roles.rowTargets24 B).length := by
    rw [hrow.1]; decide +kernel
  have h1 : (rowSwapPairs24 B).map Prod.fst = rowOmit24 := List.map_fst_zip (le_of_eq hlen)
  have h2 : (rowSwapPairs24 B).map Prod.snd = W4_Q1518_Roles.rowTargets24 B := List.map_snd_zip (le_of_eq hlen.symm)
  rw [h1, h2]
  exact hrow.2.1

end ECDSAAdd.Entrant.W4_Q1518_LoanProofs2
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_LoanProofs2 (src 1e4b23109fe5e3f5) =====
section
-- ===== recut (n1): moved from W4_Q1518_LoanProofs2 (1 decl(s)) =====
section
section
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_LoanProofs2
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
-- (recut) dropped namespace(s) from the next open (DEAD or above Mixed20D): StockArchiveBanks
open StairPacket StairLoan
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)
open private
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.frontFastOdd_spec
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.odd_upperStages_correct
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.oddRbit
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.odd_bits_spec
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.window760Odd0_correct
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.loanWindow_div_eq
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.run_rename_eq_of_outside
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.rawOddLoan44_correct
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.correctionOddLoan43_run_eq
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.run_cx2_clear
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.correctionLoan43_run_eq
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.loanWindow_eq
  from ECDSAAdd.Submission.Entrant.OddField

-- (recut) dropped: open WindowFieldCosts (placedPrefix_run) (DEAD or above Mixed20D)
open OddFullPass.CompareDecoderOdd (frontFastOdd_spec odd_upperStages_correct oddRbit
  odd_bits_spec window760Odd0_correct loanWindow_div_eq run_rename_eq_of_outside)
open OddFullPass.InverseTailCOdd (rawOddLoan44_correct correctionOddLoan43_run_eq
  run_cx2_clear correctionLoan43_run_eq loanWindow_eq)

attribute [local irreducible] run measurementCount wires renameProgram toffoliCount

theorem forwardSeg87To62Ext24_eq :
    W4_Q1518_Assembly.forwardSeg87To62Ext24 = renameProgram (rowSwapPerm24 87) (renameProgram W4_Q1518_Row87.codecSparePerm87 preSeg87) ++
      move12_87_62 ++ renameProgram (rowSwapPerm24 62) (checkpointPrimitives.pack 62) := by
  unfold W4_Q1518_Assembly.forwardSeg87To62Ext24
  rw [W4_Q1518_Row87.renameProgram_rowSwapPerm24C87]
  all_goals rfl

end ECDSAAdd.Entrant.W4_Q1518_LoanProofs2
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_LoanProofs2 (src a0386f200a3f1772) =====
section
-- ===== recut (n1): moved from W4_Q1518_LoanProofs2 (1 decl(s)) =====
section
section
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_LoanProofs2
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
-- (recut) dropped namespace(s) from the next open (DEAD or above Mixed20D): StockArchiveBanks
open StairPacket StairLoan
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)
open private
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.frontFastOdd_spec
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.odd_upperStages_correct
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.oddRbit
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.odd_bits_spec
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.window760Odd0_correct
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.loanWindow_div_eq
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.run_rename_eq_of_outside
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.rawOddLoan44_correct
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.correctionOddLoan43_run_eq
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.run_cx2_clear
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.correctionLoan43_run_eq
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.loanWindow_eq
  from ECDSAAdd.Submission.Entrant.OddField

-- (recut) dropped: open WindowFieldCosts (placedPrefix_run) (DEAD or above Mixed20D)
open OddFullPass.CompareDecoderOdd (frontFastOdd_spec odd_upperStages_correct oddRbit
  odd_bits_spec window760Odd0_correct loanWindow_div_eq run_rename_eq_of_outside)
open OddFullPass.InverseTailCOdd (rawOddLoan44_correct correctionOddLoan43_run_eq
  run_cx2_clear correctionLoan43_run_eq loanWindow_eq)

attribute [local irreducible] run measurementCount wires renameProgram toffoliCount

theorem seg87_fix_targets62 :
    ((W4_Q1518_Roles.rowTargets24 62).take 12).all (fun w => rowSwap24B 87 w == w) = true := by
  decide +kernel

end ECDSAAdd.Entrant.W4_Q1518_LoanProofs2
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_LoanProofs2 (src b4ba7abdcede0842) =====
section
-- ===== recut (n1): moved from W4_Q1518_LoanProofs2 (1 decl(s)) =====
section
section
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_LoanProofs2
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
-- (recut) dropped namespace(s) from the next open (DEAD or above Mixed20D): StockArchiveBanks
open StairPacket StairLoan
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)
open private
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.frontFastOdd_spec
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.odd_upperStages_correct
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.oddRbit
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.odd_bits_spec
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.window760Odd0_correct
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.loanWindow_div_eq
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.run_rename_eq_of_outside
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.rawOddLoan44_correct
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.correctionOddLoan43_run_eq
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.run_cx2_clear
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.correctionLoan43_run_eq
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.loanWindow_eq
  from ECDSAAdd.Submission.Entrant.OddField

-- (recut) dropped: open WindowFieldCosts (placedPrefix_run) (DEAD or above Mixed20D)
open OddFullPass.CompareDecoderOdd (frontFastOdd_spec odd_upperStages_correct oddRbit
  odd_bits_spec window760Odd0_correct loanWindow_div_eq run_rename_eq_of_outside)
open OddFullPass.InverseTailCOdd (rawOddLoan44_correct correctionOddLoan43_run_eq
  run_cx2_clear correctionLoan43_run_eq loanWindow_eq)

attribute [local irreducible] run measurementCount wires renameProgram toffoliCount

theorem seg62_fix_targets87 :
    ((W4_Q1518_Roles.rowTargets24 87).take 12).all (fun w => rowSwap24B 62 w == w) = true := by
  decide +kernel

end ECDSAAdd.Entrant.W4_Q1518_LoanProofs2
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_LoanProofs2 (src aea66e02a3c745b7) =====
section
-- ===== recut (n1): moved from W4_Q1518_LoanProofs2 (1 decl(s)) =====
section
section
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace ECDSAAdd.Entrant.W4_Q1518_LoanProofs2
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
-- (recut) dropped namespace(s) from the next open (DEAD or above Mixed20D): StockArchiveBanks
open StairPacket StairLoan
open W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)
open private
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.frontFastOdd_spec
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.odd_upperStages_correct
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.oddRbit
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.odd_bits_spec
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.window760Odd0_correct
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.loanWindow_div_eq
  ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.run_rename_eq_of_outside
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.rawOddLoan44_correct
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.correctionOddLoan43_run_eq
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.run_cx2_clear
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.correctionLoan43_run_eq
  ECDSAAdd.Entrant.OddFullPass.InverseTailCOdd.loanWindow_eq
  from ECDSAAdd.Submission.Entrant.OddField

-- (recut) dropped: open WindowFieldCosts (placedPrefix_run) (DEAD or above Mixed20D)
open OddFullPass.CompareDecoderOdd (frontFastOdd_spec odd_upperStages_correct oddRbit
  odd_bits_spec window760Odd0_correct loanWindow_div_eq run_rename_eq_of_outside)
open OddFullPass.InverseTailCOdd (rawOddLoan44_correct correctionOddLoan43_run_eq
  run_cx2_clear correctionLoan43_run_eq loanWindow_eq)

attribute [local irreducible] run measurementCount wires renameProgram toffoliCount

theorem rowSwapPerm24_def (B : Nat) : rowSwapPerm24 B = swapPerm (rowSwapPairs24 B) := rfl

end ECDSAAdd.Entrant.W4_Q1518_LoanProofs2
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_Late450 (src f9755190ac578b32) =====
section
-- ===== recut (n1): moved from W4_Q1518_Late450 (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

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

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

def partialPacket85Ext24 (divide : Bool) : Program :=
  let j := 85
  let d := 37
  if divide then
    Rolling1588.onPacket j ParityCodec5New.untwist ++
      (cellExt24 true d j 3 2 ++ cellExt24 true d j 4 2 ++
        Rolling1588.onPacket j Rolling1588.bridge7 ++ cellExt24 true d j 4 2 ++
        cellExt24 true d j 3 2 ++ Rolling1588.onPacket j Rolling1588.bridge5 ++ cellExt24 true d j 4 2) ++
      Rolling1588.onPacket j (ParityCodec5New.twist ++ Rolling1588.ep)
  else
    Rolling1588.onPacket j (Rolling1588.dp ++ ParityCodec5New.untwist) ++
      (cellExt24 false d j 4 2 ++ Rolling1588.onPacket j Rolling1588.bridge5 ++ cellExt24 false d j 3 2 ++
        cellExt24 false d j 4 2 ++ Rolling1588.onPacket j Rolling1588.bridge7inv ++
        cellExt24 false d j 4 2 ++ cellExt24 false d j 3 2) ++
      Rolling1588.onPacket j ParityCodec5New.twist

end ECDSAAdd.Entrant.W4_Q1518_Late450
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_Late450 (src 16e405e5adab71e6) =====
section
-- ===== recut (n1): moved from W4_Q1518_Late450 (1 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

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

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

def lowOrientCutWalk380_66 : Program :=
  W4_ShadowCodec.swapRegs 395 (List.range' 396 66) (List.range' 786 66)

end ECDSAAdd.Entrant.W4_Q1518_Late450
end
end
end

-- ===== recut (n1): piece moved from W4_Q1518_Late450 (src d905e2f70c5bc8ed) =====
section
-- ===== recut (n1): moved from W4_Q1518_Late450 (2 decl(s)) =====
section
set_option linter.constructorNameAsVariable false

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

-- (recut) dropped: open private ... from MainM0 (at/above host Mixed20D)

def lowOrientCut410Seg_51 : Program :=
  W4_ShadowCodec.swapRegs 425 (List.range' 426 51) (List.range' 786 51)

/-- Breakthrough B (`t = 425`, `-32 T` 2-pass): `MainM0`'s `leaveX` / `unleaveX` already drop the 8 trailing
    Fredkins `(440, 484..491, 829..836)` matching the tail of `lowOrientCut425Seg`! -/
def lowOrientCut425Seg_43 : Program :=
  W4_ShadowCodec.swapRegs 440 (List.range' 441 43) (List.range' 786 43)

end ECDSAAdd.Entrant.W4_Q1518_Late450
end
end
end
