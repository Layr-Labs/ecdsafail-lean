import ECDSAAdd.Framework.Syntax
import ECDSAAdd.Submission.Entrant.Stair44Stock
import ECDSAAdd.Framework.Semantics
import ECDSAAdd.Framework.WireRenamePool
import ECDSAAdd.Framework.RecordedPaths
import ECDSAAdd.Submission.Entrant.CRTa

set_option linter.constructorNameAsVariable false
set_option linter.unnecessarySeqFocus false
section
namespace ECDSAAdd.Entrant.StairPacket.DeadJoin
open Arithmetic Partial GateMirror HighBankJoin Challenge DI7Affine
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Chain top (15-tick): `1557` is clean in front of the innermost store-chain link. The pull through the
after part leaves `1557`, the barrel and the adjust never write it, and the rest of `before5` erases it. -/
theorem link7_checked : ∀ j : Fin 26, j.val ≤ 24 →
    let s := start j
    pull (linkPre7 s) (false, [1557]) = some (false, [1557]) ∧
    pull (before5Core s) (false, [1557]) = some (false, []) ∧
    (List.range (Shadow7.wpP s + 15)).all (fun i => decide (Shadow7.bankW s i ≠ 1557)) = true ∧
    (List.range (Shadow7.wpP s - 1)).all (fun i => decide (Shadow7.poolW s i ≠ 1557)) = true := by
  decide +kernel

theorem link7_zero (j : Fin 26) (hi : j.val ≤ 24) (s : State) :
    (run (GateMirror.forward (before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ linkPre7 (start j)))) [] s).basis
      1557 = false := by
  obtain ⟨pA, pB, bank, pool⟩ := link7_checked j hi
  let st := start j
  have bankT (i : Nat) (h : i < Shadow7.wpP st + 15) : Shadow7.bankW st i ≠ 1557 :=
    of_decide_eq_true (List.all_eq_true.mp bank i (List.mem_range.mpr h))
  have barrelSafe : AllAT (fun _ => True) (· ≠ 1557) (Shadow7.leaveBarrel st) := by
    have stage (xs : List Wire) (d n : Nat) (bound : n + d ≤ Shadow7.wpP st + 15) :
        AllAT (fun _ => True) (· ≠ 1557) (stageG 1613 (Shadow7.bankW st) xs d n) :=
      allAT_stageG _ _ _ _ _ ⟨trivial, by decide⟩ (fun _ _ => trivial)
        (fun i used => ⟨⟨trivial, bankT i (by omega)⟩, ⟨trivial, bankT (i + d) (by omega)⟩⟩)
    unfold Shadow7.leaveBarrel
    exact allAT_append (allAT_append (allAT_append (stage _ _ _ (by omega))
      (stage _ _ _ (by omega))) (stage _ _ _ (by omega))) (stage _ _ _ (by omega))
  have adjustSafe : AllAT (fun _ => True) (· ≠ 1557) (Shadow7.leaveAdjust st) := by
    unfold Shadow7.leaveAdjust Shadow7.leaveAdjustCore
    refine allAT_append (allAT_cons ⟨fun _ _ => trivial, ?_⟩ allAT_nil) ?_
    · simp only [target, Shadow7.e0P, Wire]; omega
    · apply allAT_adjustG
      · intro w hw
        obtain ⟨i, index, rfl⟩ := List.mem_map.mp hw
        rw [List.mem_range] at index
        exact ⟨trivial, bankT i (by omega)⟩
      · intro w hw
        obtain ⟨i, index, rfl⟩ := List.mem_map.mp hw
        exact ⟨trivial, of_decide_eq_true (List.all_eq_true.mp pool i index)⟩
      · trivial
      · trivial
  have e1 := pull_sound _ _ _ pA
    (run (GateMirror.forward (Shadow7.leaveBarrel st)) [] (run (GateMirror.forward (before5 st)) [] s))
  have e2 := pull_sound _ _ _ pB s
  have k1 := keeps_targets (Shadow7.leaveBarrel st) 1557 (fun g hg => (barrelSafe g hg).2)
    (run (GateMirror.forward (before5 st)) [] s)
  have k2 := keeps_targets (Shadow7.leaveAdjust st) 1557 (fun g hg => (adjustSafe g hg).2)
    (run (GateMirror.forward (before5Core st)) [] s)
  have r : ∀ t : State, eval (false, [1557]) t.basis = t.basis 1557 := fun t => by simp [eval, parity]
  let X := run (GateMirror.forward (Shadow7.leaveBarrel st)) [] (run (GateMirror.forward (before5 st)) [] s)
  have v : (run (GateMirror.forward (before5 st ++ (Shadow7.leaveBarrel st ++ linkPre7 st))) [] s).basis 1557 =
      eval (false, [1557]) (run (GateMirror.forward (before5Core st)) [] s).basis :=
    calc (run (GateMirror.forward (before5 st ++ (Shadow7.leaveBarrel st ++ linkPre7 st))) [] s).basis 1557
        = (run (GateMirror.forward (linkPre7 st)) [] X).basis 1557 := by
          rw [forward_app, run_append, run_take, List.drop_nil, forward_app, run_append, run_take, List.drop_nil]
      _ = eval (false, [1557]) X.basis := (r _).symm.trans e1.symm
      _ = (run (GateMirror.forward (before5 st)) [] s).basis 1557 := (r X).trans k1
      _ = (run (GateMirror.forward (before5Core st)) [] s).basis 1557 := by
          rw [before5_core, forward_app, run_append, run_take, List.drop_nil]; exact k2
      _ = eval (false, [1557]) (run (GateMirror.forward (before5Core st)) [] s).basis := (r _).symm
  rw [v, ← e2]
  rfl

end ECDSAAdd.Entrant.StairPacket.DeadJoin
-- ==== end SelectorReceiver semantics ====

namespace ECDSAAdd.Entrant.StairPacket.DeadJoin
open Arithmetic Partial GateMirror HighBankJoin Challenge
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

theorem raw_crt_all_valid57L (j : Fin 26) (hi : j.val ≤ 24) (s : State)
    (original : RawValid s (referenceOps (start j)))
    (zero : (run (GateMirror.forward (LeaveJ7.entryOps (start j) ++ postEntry (start j))) [] s).basis
      (Shadow7.a0P (start j) - 1 + 16) = false)
    (scanEq : ∀ m, run (GateMirror.forward (DeadScan.fix0M (start j) (Shadow7.sbP (start j)))) m s =
      run (GateMirror.forward (Shadow7.fix0P (start j) (Shadow7.sbP (start j)))) [] s)
    (rel : FlagLeave.Rel (Shadow7.e0P (start j) + 3) (Shadow7.e0P (start j) + 4) (Shadow7.e0P (start j) + 6) false s)
    (zero6 : s.basis (Shadow7.e0P (start j) + 6) = false)
    (keptRel : KeptParity.relation (fun q => (run (GateMirror.forward (CRTBarrel.beforeReference (start j) ++
      (Shadow7.leaveBarrel (start j) ++ keptHead (start j)))) [] s).basis (KeptParity.port (start j) q)))
    (zero7 : s.basis (Shadow7.e0P (start j) + 7) = false) :
    RawValid s (before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ after7L (start j))) ∧
    run (GateMirror.forward (before5 (start j))) [] s =
      run (GateMirror.forward (CRTBarrel.beforeReference (start j))) [] s ∧
    (∀ m, run (GateMirror.forward (before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ after7L (start j)))) m s =
      run (GateMirror.forward (referenceOps (start j))) m s) := by
  obtain ⟨v0, same0, beforeEq⟩ := raw_all_valid j hi s original zero scanEq rel
  -- Step 1: FlagCut5 (row0Old -> row0New inside beforeAll)
  have shape0 : allOps (start j) =
      beforePre5Cut (start j) ++ (row0Old (start j) ++ (beforePost5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ afterAll (start j)))) := by
    rw [all_split j hi, beforeAll_split5 j hi]
    simp only [List.append_assoc]
  rw [shape0] at v0
  have hy6 : (run (GateMirror.forward (beforePre5Cut (start j))) [] s).basis (Shadow7.e0P (start j) + 6) = false :=
    (keeps_of_targets57 _ _ (fun g hg => of_decide_eq_true (List.all_eq_true.mp (pre5Cut_targets j hi) g hg)) [] s).trans zero6
  obtain ⟨hxy, htx, hty⟩ := row0_distinct57 j hi
  have eqRow0 : run (GateMirror.forward (row0New (start j))) [] (run (GateMirror.forward (beforePre5Cut (start j))) [] s) =
      run (GateMirror.forward (row0Old (start j))) [] (run (GateMirror.forward (beforePre5Cut (start j))) [] s) :=
    swap_make57 _ _ _ _ hxy htx hty hy6
  have vRow0 : RawValid (run (GateMirror.forward (beforePre5Cut (start j))) [] s) (row0New (start j)) :=
    ⟨fun x hx => List.all_eq_true.mp (row0New_proper j hi) x hx, ⟨trivial, trivial, trivial⟩, ⟨hy6, trivial, trivial⟩⟩
  obtain ⟨v5, same5⟩ := raw_swap_mid v0 vRow0 eqRow0
  have before5Eq : run (GateMirror.forward (before5 (start j))) [] s =
      run (GateMirror.forward (beforeAll (start j))) [] s := by
    rw [before5, beforeAll_split5 j hi]
    simp only [forward_app, run_append, run_take, List.drop_nil, eqRow0]
  -- Step 2: FlagCut7 part A (.make 1558 top 1559 -> .cx top 1559)
  let pre7 := before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ (afterPre7HeadCut (start j) ++ afterPre7Tail (start j)))
  have shape5 : beforePre5Cut (start j) ++ (row0New (start j) ++ (beforePost5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ afterAll (start j)))) =
      pre7 ++ ([.make 1558 (topW7 (start j)) 1559] ++ (chainMid7 (start j) ++ ([.pop 1558 (topW7 (start j)) 1559] ++ afterPost7 (start j)))) := by
    rw [afterAll_split7 j hi]
    simp only [pre7, before5, List.append_assoc]
  rw [shape5] at v5
  have h1558A : (run (GateMirror.forward pre7) [] s).basis 1558 = true := by
    have sp : pre7 = (before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ afterPre7HeadCut (start j))) ++ afterPre7Tail (start j) := by
      simp only [pre7, List.append_assoc]
    rw [sp, forward_app, run_append, run_take, List.drop_nil]
    exact afterPre7Tail_1558 j hi _
  have vCxA : RawValid (run (GateMirror.forward pre7) [] s) [.cx (topW7 (start j)) 1559] :=
    ⟨fun x hx => by rw [List.mem_singleton.mp hx]; exact top_cx_proper j hi, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  obtain ⟨v7a, same7a⟩ := raw_swap_mid v5 vCxA (make_cx_1558 _ _ h1558A)
  -- Step 3: FlagCut7 part B (.pop 1558 top 1559 -> .cx top 1559)
  let pre7b := pre7 ++ ([.cx (topW7 (start j)) 1559] ++ chainMid7 (start j))
  have shape7a : pre7 ++ ([.cx (topW7 (start j)) 1559] ++ (chainMid7 (start j) ++ ([.pop 1558 (topW7 (start j)) 1559] ++ afterPost7 (start j)))) =
      pre7b ++ ([.pop 1558 (topW7 (start j)) 1559] ++ afterPost7 (start j)) := by
    simp only [pre7b, List.append_assoc]
  rw [shape7a] at v7a
  have h1558B : (run (GateMirror.forward pre7b) [] s).basis 1558 = true := by
    simp only [pre7b, forward_app, run_append, run_take, List.drop_nil]
    rw [keeps_of_targets57 _ 1558 (chainMid7_targets (start j))]
    rw [keeps_of_targets57 [.cx (topW7 (start j)) 1559] 1558 (fun g hg => by
      rw [List.mem_singleton.mp hg]; simp [target])]
    exact h1558A
  have valB : ValueOK (run (GateMirror.forward pre7b) [] s) (.pop 1558 (topW7 (start j)) 1559) :=
    v7a.parts.2.parts.1.prepared.1
  have vCxB : RawValid (run (GateMirror.forward pre7b) [] s) [.cx (topW7 (start j)) 1559] :=
    ⟨fun x hx => by rw [List.mem_singleton.mp hx]; exact top_cx_proper j hi, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  obtain ⟨v7, same7b⟩ := raw_swap_mid v7a vCxB (pop_cx_1558 _ _ h1558B valB)
  -- Keep the input equality for the adjustment and barrel splice.
  have shape7 : pre7b ++ ([.cx (topW7 (start j)) 1559] ++ afterPost7 (start j)) =
      before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ after7 (start j)) := by
    simp only [pre7b, pre7, after7, List.append_assoc]
  rw [shape7] at v7
  have bEq : run (GateMirror.forward (before5 (start j))) [] s =
      run (GateMirror.forward (CRTBarrel.beforeReference (start j))) [] s :=
    before5Eq.trans beforeEq
  -- Step 3b: KeptParity (GordoAR a2ce2c3a): the kept pass inside after7 -> the parity pass
  have shapeK : before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ after7 (start j)) =
      (before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ keptHead (start j))) ++
        (Shadow7.moveKept (start j) ++ afterRest7 (start j)) := by
    rw [after7_kept j hi]
    simp only [List.append_assoc]
  rw [shapeK] at v7
  have keptIn : run (GateMirror.forward (before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ keptHead (start j)))) [] s =
      run (GateMirror.forward (CRTBarrel.beforeReference (start j) ++ (Shadow7.leaveBarrel (start j) ++ keptHead (start j)))) [] s := by
    simp only [forward_app, run_append, run_take, List.drop_nil, bEq]
  have relK : KeptParity.relation (fun q => (run (GateMirror.forward (before5 (start j) ++
      (Shadow7.leaveBarrel (start j) ++ keptHead (start j)))) [] s).basis (KeptParity.port (start j) q)) := by
    rw [keptIn]
    exact keptRel
  obtain ⟨keptF, keptV⟩ := KeptParity.placed_pair j hi _ relK
  obtain ⟨v7K, same7K⟩ := raw_swap_mid v7 keptV (keptF [])
  have shapeK2 : (before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ keptHead (start j))) ++
      (KeptParity.placed (start j) ++ afterRest7 (start j)) =
      before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ after7K (start j)) := by
    simp only [after7K, List.append_assoc]
  rw [shapeK2] at v7K
  -- Step 3c: selector receiver (spariev 59c20890 Core150): pop 1560 (sig s+1048) 1565 -> cx q 1565
  have shapeS : before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ after7K (start j)) =
      (before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ (keptHead (start j) ++ (KeptParity.placed (start j) ++
        selPre (start j))))) ++ (Gate.pop 1560 (OB5.sig (start j+14) (start j+1048)) 1565 :: (selPost (start j) ++ selTail (start j))) := by
    rw [after7K_sel j hi]; simp only [List.append_assoc, selectorPop]
  rw [shapeS] at v7K
  obtain ⟨v7S, same7S⟩ := DI7Affine.raw_replace_pop _ _ 1560 (OB5.sig (start j+14) (start j+1048)) 1565 false
    (selectorSources (start j)) s v7K (fun q hq => of_decide_eq_true (List.all_eq_true.mp (sel_away j hi) q hq))
    (sel_rel j hi s zero7)
  have shapeS2 : (before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ (keptHead (start j) ++ (KeptParity.placed (start j) ++
      selPre (start j))))) ++ (DI7Affine.clear false (selectorSources (start j)) 1565 ++ (selPost (start j) ++ selTail (start j))) =
      before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ after7S0 (start j)) := by
    rw [after7S0_sel, ← clear_receiver]; simp only [List.append_assoc]
  rw [shapeS2] at v7S
  -- Step 3d: chain top (store-chain innermost link computes straight into the clean wire 1557)
  let preL := before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ linkPre7 (start j))
  have shapeL : before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ after7S0 (start j)) =
      preL ++ (linkOld7 (start j) ++ linkPost7 (start j)) := by
    rw [after7S0_link j hi]; simp only [preL, List.append_assoc]
  have shapeN : preL ++ (linkNew7 (start j) ++ linkPost7 (start j)) =
      before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ after7L (start j)) := by
    rw [after7L_link]; simp only [preL, List.append_assoc]
  have vOld := v7S
  rw [shapeL] at vOld
  obtain ⟨dx, dy, dt⟩ := link7_distinct j hi
  obtain ⟨vL, eqL⟩ := DI7Affine.rawReplaceLink preL (linkPost7 (start j)) _ _ _ 1557 s vOld
    (link7_zero j hi s) dx dy dt
  have vNew : RawValid s (before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ after7L (start j))) := by
    rw [← shapeN]; exact vL
  have h0 : ∀ m, run (GateMirror.forward (before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ after7L (start j)))) m s =
      run (GateMirror.forward (before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ after7S0 (start j)))) m s := by
    intro m
    rw [vNew.default_run m, v7S.default_run m, ← shapeN, shapeL]
    simp only [forward_app, run_append, run_take, List.drop_nil, List.take_nil]
    exact congrArg (run (GateMirror.forward (linkPost7 (start j))) []) eqL
  refine ⟨vNew, bEq, fun m => ?_⟩
  refine (h0 m).trans ?_
  have h1 := same7S m
  rw [shapeS2, ← shapeS, ← shapeK2] at h1
  have hK := same7K m
  rw [← shapeK, ← shape7] at hK
  have h2 := (same7b m)
  rw [← shape7a] at h2
  have h3 := (same7a m)
  rw [← shape5] at h3
  have h4 := (same5 m)
  rw [← shape0] at h4
  exact h1.trans (hK.trans (h2.trans (h3.trans (h4.trans (same0 m)))))

/-- Step 3e (low chain top): the innermost low link of `afterPost7` acts straight on `1556`, which is
clean right after the old link. The fact comes from the end of the leave: `1556` is clean there, and
`low7_checked` shows that nothing after the link changes it. -/
theorem low7_step (j : Fin 26) (hi : j.val ≤ 24) (s : State)
    (vL : RawValid s (before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ after7L (start j))))
    (wholeL : ∀ m, run (GateMirror.forward (before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ after7L (start j)))) m s =
      run (GateMirror.forward (referenceOps (start j))) m s)
    (endClean : (run (GateMirror.forward (referenceOps (start j))) [] s).basis 1556 = false) :
    RawValid s (before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ after7S (start j))) ∧
    (∀ m, run (GateMirror.forward (before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ after7S (start j)))) m s =
      run (GateMirror.forward (referenceOps (start j))) m s) := by
  let preW := before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ lowPreAll7 (start j))
  have shapeW : before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ after7L (start j)) =
      preW ++ (lowOld7 (start j) ++ lowEnd7 (start j)) := by
    rw [after7L_low j hi]; simp only [preW, List.append_assoc]
  have shapeW2 : preW ++ (lowNew7 (start j) ++ lowEnd7 (start j)) =
      before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ after7S (start j)) := by
    rw [after7S_low]; simp only [preW, List.append_assoc]
  have vOld := vL
  rw [shapeW] at vOld
  have r : ∀ t : State, DI7Affine.eval (false, [1556]) t.basis = t.basis 1556 := fun t => by
    simp [DI7Affine.eval, DI7Affine.parity]
  have hu : (run (GateMirror.forward (preW ++ lowOld7 (start j))) [] s).basis 1556 = false := by
    have e := DI7Affine.pull_sound _ _ _ (low7_checked j hi) (run (GateMirror.forward (preW ++ lowOld7 (start j))) [] s)
    rw [r, r] at e
    have endEq := wholeL []
    have assoc : preW ++ (lowOld7 (start j) ++ lowEnd7 (start j)) =
        (preW ++ lowOld7 (start j)) ++ lowEnd7 (start j) := (List.append_assoc _ _ _).symm
    rw [shapeW, assoc, forward_app, run_append, run_take, List.drop_nil] at endEq
    rw [e, endEq]
    exact endClean
  obtain ⟨d1, d2, d3, d4, d5⟩ := low7_dist j hi
  obtain ⟨vW, eqW⟩ := DI7Affine.rawReplaceLinkLow preW (lowEnd7 (start j)) _ _ _ 1556 s vOld hu d1 d2 d3 d4 d5
  have vS : RawValid s (before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ after7S (start j))) := by
    rw [← shapeW2]; exact vW
  refine ⟨vS, fun m => ?_⟩
  refine Eq.trans ?_ (wholeL m)
  rw [vS.default_run m, vL.default_run m, ← shapeW2, shapeW]
  simp only [forward_app, run_append, run_take, List.drop_nil, List.take_nil]
  exact congrArg (run (GateMirror.forward (lowEnd7 (start j))) []) eqW

theorem raw_crt_all_valid57 (j : Fin 26) (hi : j.val ≤ 24) (s : State)
    (original : RawValid s (referenceOps (start j)))
    (zero : (run (GateMirror.forward (LeaveJ7.entryOps (start j) ++ postEntry (start j))) [] s).basis
      (Shadow7.a0P (start j) - 1 + 16) = false)
    (scanEq : ∀ m, run (GateMirror.forward (DeadScan.fix0M (start j) (Shadow7.sbP (start j)))) m s =
      run (GateMirror.forward (Shadow7.fix0P (start j) (Shadow7.sbP (start j)))) [] s)
    (rel : FlagLeave.Rel (Shadow7.e0P (start j) + 3) (Shadow7.e0P (start j) + 4) (Shadow7.e0P (start j) + 6) false s)
    (zero6 : s.basis (Shadow7.e0P (start j) + 6) = false)
    (keptRel : KeptParity.relation (fun q => (run (GateMirror.forward (CRTBarrel.beforeReference (start j) ++
      (Shadow7.leaveBarrel (start j) ++ keptHead (start j)))) [] s).basis (KeptParity.port (start j) q)))
    (zero7 : s.basis (Shadow7.e0P (start j) + 7) = false)
    (endClean : (run (GateMirror.forward (referenceOps (start j))) [] s).basis 1556 = false) :
    RawValid s (before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ after7S (start j))) ∧
    run (GateMirror.forward (before5 (start j))) [] s =
      run (GateMirror.forward (CRTBarrel.beforeReference (start j))) [] s ∧
    (∀ m, run (GateMirror.forward (before5 (start j) ++ (Shadow7.leaveBarrel (start j) ++ after7S (start j)))) m s =
      run (GateMirror.forward (referenceOps (start j))) m s) := by
  obtain ⟨vL, bEq, wholeL⟩ := raw_crt_all_valid57L j hi s original zero scanEq rel zero6 keptRel zero7
  obtain ⟨vS, wholeS⟩ := low7_step j hi s vL wholeL endClean
  exact ⟨vS, bEq, wholeS⟩

end ECDSAAdd.Entrant.StairPacket.DeadJoin
end
-- ==== end FlagCut57Semantic ====

-- ==== begin ScanRowGordo (margin 16, credited to GordoAR e2530dcd) ====
section
namespace ECDSAAdd.Entrant.StairPacket.ScanRowGordo
open Arithmetic GateMirror Partial Challenge MeasuredCodec5
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

private theorem pre5_prefix (s : Nat) :
    DeadJoin.beforePre5 s = (firstRows s (Shadow7.sbP s) ++ cell s (Shadow7.sbP s)) ++
      ((DeadScan.fix0M s (Shadow7.sbP s)).drop 50 ++ leaveFix1 s (Shadow7.sbP s) ++
        Shadow7.fix2P s (Shadow7.sbP s) ++ leaveFix3 s (Shadow7.sbP s) ++
        leaveFix4 s (Shadow7.sbP s) ++ (Shadow7.fix5P s (Shadow7.sbP s)).take 27) := rfl

private theorem prefix_cut_noop : ∀ j : Fin 26, j.val ≤ 24 →
    let s := start j; let h := Shadow7.sbP s
    FlagLeave.cut (Shadow7.e0P s + 3) (Shadow7.e0P s + 4) 1559 2 (firstRows s h ++ cell s h) =
      firstRows s h ++ cell s h ∧
    FlagLeave.removed (Shadow7.e0P s + 3) (Shadow7.e0P s + 4) 1559 2 (firstRows s h ++ cell s h) = [] := by
  decide +kernel

theorem before5_split (j : Fin 26) (hi : j.val ≤ 24) :
    DeadJoin.before5 (start j) =
      firstRows (start j) (Shadow7.sbP (start j)) ++
        (cell (start j) (Shadow7.sbP (start j)) ++ before5Tail (start j)) := by
  obtain ⟨hc, hr⟩ := prefix_cut_noop j hi
  unfold DeadJoin.before5 DeadJoin.beforePre5Cut before5Tail
  rw [pre5_prefix, FlagLeave.cut_append, hc, hr]
  simp only [List.length_nil, Nat.sub_zero, List.append_assoc]

private theorem fwd_app (a b : List Gate) :
    GateMirror.forward (a ++ b) = GateMirror.forward a ++ GateMirror.forward b := List.map_append

private theorem inv_app (a b : List Gate) :
    inverse (a ++ b) = inverse b ++ inverse a := DeadJoin.inverse_append a b

theorem before5Row_counts (j : Fin 26) (hi : j.val ≤ 24) :
    toffoliCount (GateMirror.forward (before5Row (start j))) + 1 =
      toffoliCount (GateMirror.forward (DeadJoin.before5 (start j))) ∧
    toffoliCount (inverse (before5Row (start j))) =
      toffoliCount (inverse (DeadJoin.before5 (start j))) ∧
    measurementCount (GateMirror.forward (before5Row (start j))) =
      measurementCount (GateMirror.forward (DeadJoin.before5 (start j))) + 1 ∧
    measurementCount (inverse (before5Row (start j))) =
      measurementCount (inverse (DeadJoin.before5 (start j))) ∧
    gateSlots (GateMirror.forward (before5Row (start j))) =
      gateSlots (GateMirror.forward (DeadJoin.before5 (start j))) + 5 ∧
    gateSlots (inverse (before5Row (start j))) =
      gateSlots (inverse (DeadJoin.before5 (start j))) + 4 := by
  let s := start j; let h := Shadow7.sbP s
  have cells :
      toffoliCount (GateMirror.forward (shortCell s h)) + 1 = toffoliCount (GateMirror.forward (cell s h)) ∧
      toffoliCount (inverse (shortCell s h)) = toffoliCount (inverse (cell s h)) ∧
      measurementCount (GateMirror.forward (shortCell s h)) = measurementCount (GateMirror.forward (cell s h)) + 1 ∧
      measurementCount (inverse (shortCell s h)) = measurementCount (inverse (cell s h)) ∧
      gateSlots (GateMirror.forward (shortCell s h)) = gateSlots (GateMirror.forward (cell s h)) + 5 ∧
      gateSlots (inverse (shortCell s h)) = gateSlots (inverse (cell s h)) + 4 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,b,c,d,e,f⟩ := cells
  rw [before5_split j hi, before5Row]
  simp only [s, h, fwd_app, inv_app, toffoliCount_append,
    measurementCount_append, gateSlots_append] at a b c d e f ⊢
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem before5Row_allW {P : Wire → Prop} (j : Fin 26) (hi : j.val ≤ 24)
    (covered : AllW P (DeadJoin.before5 (start j))) :
    AllW P (before5Row (start j)) := by
  let s := start j; let b := Shadow7.sbP s
  rw [before5_split j hi, allW_append_iff, allW_append_iff] at covered
  have hz : P (b+1579) :=
    covered.1 (.cx (s+b+47) (b+1579)) (List.mem_cons_self ..) _ (by simp [Gate.wires])
  have onCell := covered.2.1 (.ccx (s+30) (b+801) (s+b+46)) (by simp [cell, s, b])
  have hc := onCell (s+30) (by simp [Gate.wires])
  have hy := onCell (b+801) (by simp [Gate.wires])
  have hx := onCell (s+b+46) (by simp [Gate.wires])
  have sub : AllW P (shortCell s b) := by
    intro gate hg q hq
    simp only [shortCell, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq <;> aesop
  rw [before5Row, allW_append_iff, allW_append_iff]
  exact ⟨covered.1, sub, covered.2.2⟩

theorem before5Row_proper (j : Fin 26) (hi : j.val ≤ 24)
    (old : ∀ g ∈ DeadJoin.before5 (start j), proper g = true) :
    ∀ g ∈ before5Row (start j), proper g = true := by
  have physical : ∀ i : Fin 26, (shortCell (start i) (Shadow7.sbP (start i))).all proper = true := by decide +kernel
  have keep := List.all_eq_true.mpr old
  rw [before5_split j hi] at keep
  simp only [List.all_append, Bool.and_eq_true] at keep
  apply List.all_eq_true.mp
  simp only [before5Row, List.all_append, Bool.and_eq_true]
  exact ⟨keep.1, physical j, keep.2.2⟩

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

private abbrev sites : Finset Wire := Finset.range 4
private theorem old_sites : wires (GateMirror.forward oldRow) ⊆ sites := by decide
private theorem new_sites : wires (GateMirror.forward newRow) ⊆ sites := by decide
private theorem return_sites : wires (GateMirror.forward oldRow ++ GateMirror.inverse newRow) ⊆ sites := by decide

private theorem run_rename_eq_of_eq (f : Wire → Wire) (S : Finset Wire)
    (hf : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    (p q : Program) (hp : wires p ⊆ S) (hq : wires q ⊆ S)
    (mp mq : List Bool) (t s : State) (hph : t.phase = s.phase)
    (hb : ∀ a ∈ S, t.basis a = s.basis (f a))
    (heq : run p mp t = run q mq t) :
    run (renameProgram f p) mp s = run (renameProgram f q) mq s := by
  have rp := run_rename_pool f S hf p hp mp t s hph hb
  have rq := run_rename_pool f S hf q hq mq t s hph hb
  have hph_eq : (run (renameProgram f p) mp s).phase = (run (renameProgram f q) mq s).phase := by
    rw [rp.1, rq.1, heq]
  have hb_eq : (run (renameProgram f p) mp s).basis = (run (renameProgram f q) mq s).basis := by
    funext w
    by_cases hw : w ∈ S.image f
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
      rw [rp.2 a ha, rq.2 a ha, heq]
    · rw [run_rename_pool_outside f S p hp mp s w hw, run_rename_pool_outside f S q hq mq s w hw]
  cases h1 : run (renameProgram f p) mp s
  cases h2 : run (renameProgram f q) mq s
  rw [h1, h2] at hph_eq hb_eq
  simp only at hph_eq hb_eq
  rw [hph_eq, hb_eq]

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

private theorem split_scan (s h : Nat) :
    Shadow7.fix0P s h = firstRows s h ++ (cell s h ++ (suffix s h ++ lastTwo h)) := rfl

private theorem lastTwo_zero (h : Nat) (t : State)
    (clean : (run (GateMirror.forward (lastTwo h)) [] t).basis (h+801) = false) :
    t.basis (h+801) = t.basis (h+1579) := by
  simp [lastTwo, GateMirror.forward, front, run, writeBit] at clean
  cases hb : t.basis (h+801) <;> cases hn : t.basis (h+1579) <;> simp_all

private theorem geometry : ∀ i : Fin 26, i.val ≤ 24 →
    let s := start i; let h := Shadow7.sbP s
    (suffix s h).all (fun g => decide (target g ≠ h+801)) = true ∧
    (suffix s h).all (fun g => decide (target g ≠ h+1579)) = true ∧
    (cell s h).all (fun g => decide (target g ≠ h+1579)) = true := by decide +kernel

private theorem ports_injective : ∀ j : Fin 26, j.val ≤ 24 →
    ∀ a ∈ sites, ∀ b ∈ sites,
      port (start j) (Shadow7.sbP (start j)) a = port (start j) (Shadow7.sbP (start j)) b → a = b := by
  have finite : ∀ (j : Fin 26) (a b : Fin 4),
      port (start j) (Shadow7.sbP (start j)) a.val = port (start j) (Shadow7.sbP (start j)) b.val → a = b := by
    decide +kernel
  intro j _ a ha b hb eq
  exact congrArg Fin.val (finite j ⟨a, Finset.mem_range.mp ha⟩ ⟨b, Finset.mem_range.mp hb⟩ eq)

private theorem firstRows_pure : ∀ j : Fin 26, j.val ≤ 24 →
    (firstRows (start j) (Shadow7.sbP (start j))).all (fun g => match g with | .make _ _ _ | .pop _ _ _ => false | _ => true) = true := by
  decide +kernel

private theorem pure_list_roundtrip (gs : List Gate)
    (hp : gs.all (fun g => match g with | .make _ _ _ | .pop _ _ _ => false | _ => true) = true)
    (phys : ∀ g ∈ gs, proper g = true) :
    (∀ m s, run (GateMirror.forward gs) m s = run (GateMirror.forward gs) [] s) ∧
    (∀ m s, run (inverse gs) m (run (GateMirror.forward gs) [] s) = s) ∧
    (∀ m s, run (GateMirror.forward gs) [] (run (inverse gs) m s) = s) := by
  induction gs with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons g tl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hp
    obtain ⟨fih, rih, rih2⟩ := ih hp.2 (fun x hx => phys x (List.mem_cons_of_mem g hx))
    have pg := phys g (List.mem_cons_self ..)
    have hstep : (∀ m s, run (GateMirror.forward [g]) m s = run (GateMirror.forward [g]) [] s) ∧
        (∀ m s, run (inverse [g]) m (run (GateMirror.forward [g]) [] s) = s) ∧
        (∀ m s, run (GateMirror.forward [g]) [] (run (inverse [g]) m s) = s) := by
      cases g with
      | x a => refine ⟨fun _ _ => rfl, fun _ s => ?_, fun _ s => ?_⟩ <;>
          (obtain ⟨ph, f⟩ := s; simp [GateMirror.forward, inverse, front, back, run, writeBit])
      | cx a b =>
        simp only [proper, decide_eq_true_eq] at pg
        refine ⟨fun _ _ => rfl, fun _ s => ?_, fun _ s => ?_⟩ <;>
          (obtain ⟨ph, f⟩ := s; simp [GateMirror.forward, inverse, front, back, run, writeBit, pg, Ne.symm pg])
      | ccx a b c =>
        simp only [proper, decide_eq_true_eq] at pg
        refine ⟨fun _ _ => rfl, fun _ s => ?_, fun _ s => ?_⟩ <;>
          (obtain ⟨ph, f⟩ := s; simp [GateMirror.forward, inverse, front, back, run, writeBit, pg.1, pg.2, Ne.symm pg.1, Ne.symm pg.2])
      | make _ _ _ => simp at hp
      | pop _ _ _ => simp at hp
    have fcons : GateMirror.forward (g :: tl) = GateMirror.forward [g] ++ GateMirror.forward tl := rfl
    have icons : inverse (g :: tl) = inverse tl ++ inverse [g] := DeadJoin.inverse_append [g] tl
    refine ⟨fun m s => ?_, fun m s => ?_, fun m s => ?_⟩
    · rw [fcons, run_append, run_append, List.take_nil, List.drop_nil, hstep.1, fih]
    · rw [fcons, icons, run_append, run_append, List.take_nil, List.drop_nil, rih, hstep.2.1]
    · rw [fcons, icons, run_append, run_append, List.take_nil, List.drop_nil, hstep.2.2, rih2]

section
attribute [local irreducible] run

theorem companion_eq_sign (j : Fin 26) (hj : j.val ≤ 24) (t : State) (u v : Nat) (G sg : Bool)
    (ready : Shadow7.onRails j 15 (SkywalkRails.encode G sg u v) t.basis)
    (fresh : t.basis (Shadow7.e0P (start j) + 5) = false)
    (small : u < 2^15 * 2^(Shadow7.sbP (start j))) :
    let s := start j; let h := Shadow7.sbP s
    let before := run (GateMirror.forward (firstRows s h)) [] t
    (run (GateMirror.forward (cell s h)) [] before).basis (h+801) = before.basis (h+1579) := by
  let s := start j; let h := Shadow7.sbP s
  have scan := ((LeaveJ7.inputScan_result j (Nat.zero_le _) hj t [] u v G sg ready fresh).2.2.1
    15 (by decide)).2
  have pos : Shadow7.b0P (start j) - 1 + 15 = h + 801 := by
    simp only [Shadow7.b0P, h, s]; omega
  have clean : (run (GateMirror.forward (Shadow7.fix0P s h)) [] t).basis (h+801) = false := by
    rw [← pos, scan]
    apply Nat.testBit_lt_two_pow
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (lt_of_le_of_lt (Nat.sub_le _ _) small)
  let before := run (GateMirror.forward (firstRows s h)) [] t
  let after := run (GateMirror.forward (cell s h)) [] before
  let tailState := run (GateMirror.forward (suffix s h)) [] after
  rw [split_scan, fwd_app, fwd_app, fwd_app, run_append, run_append, run_append] at clean
  simp only [List.take_nil, List.drop_nil] at clean
  have tailEq := lastTwo_zero h tailState clean
  obtain ⟨clearB, clearN, cellN⟩ := geometry j hj
  have keeps (gs : List Gate) (q : Wire) (a : State)
      (safe : gs.all (fun g => decide (target g ≠ q)) = true) :
      (run (GateMirror.forward gs) [] a).basis q = a.basis q :=
    DeadJoin.keeps_of_targets57 gs q
      (fun g hg => of_decide_eq_true ((List.all_eq_true.mp safe) g hg)) [] a
  exact (keeps _ _ after clearB).symm.trans
    (tailEq.trans ((keeps _ _ after clearN).trans (keeps _ _ before cellN)))

theorem cell_pair (j : Fin 26) (hj : j.val ≤ 24) (t : State) (u v : Nat) (G sg : Bool)
    (ready : Shadow7.onRails j 15 (SkywalkRails.encode G sg u v) t.basis)
    (fresh : t.basis (Shadow7.e0P (start j) + 5) = false)
    (small : u < 2^15 * 2^(Shadow7.sbP (start j))) :
    let s := start j; let h := Shadow7.sbP s
    let before := run (GateMirror.forward (firstRows s h)) [] t
    (∀ m, run (GateMirror.forward (shortCell s h)) m before = run (GateMirror.forward (cell s h)) [] before) ∧
    (∀ n, run (inverse (shortCell s h)) n (run (GateMirror.forward (cell s h)) [] before) = before) := by
  let s := start j; let h := Shadow7.sbP s
  let before := run (GateMirror.forward (firstRows s h)) [] t
  have sign := companion_eq_sign j hj t u v G sg ready fresh small
  have oldP : renameProgram (port s h) (GateMirror.forward oldRow) = GateMirror.forward (cell s h) := by
    simp only [oldRow, cell, port, GateMirror.forward, front, renameProgram, renameInstr, List.map_cons, List.map_nil, List.append_nil, List.cons_append]
  have newP : renameProgram (port s h) (GateMirror.forward newRow) = GateMirror.forward (shortCell s h) := by
    simp only [newRow, shortCell, port, GateMirror.forward, front, GateMirror.erase, renameProgram, renameInstr, renameCorrection, List.map_cons, List.map_nil, List.append_nil, List.cons_append]
  have invP : renameProgram (port s h) (inverse newRow) = inverse (shortCell s h) := by
    simp only [newRow, shortCell, port, inverse, GateMirror.forward, back, front, GateMirror.erase, renameProgram, renameInstr, renameCorrection, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.append_nil]
  obtain ⟨fwd, rev⟩ := placed_pair (port s h) (ports_injective j hj) before (by rw [oldP]; exact sign)
  rw [oldP, newP] at fwd; rw [oldP, invP] at rev
  exact ⟨fwd, rev⟩

theorem before5Row_pair (j : Fin 26) (hi : j.val ≤ 24) (s : State) (u v : Nat) (G sg : Bool)
    (ready : Shadow7.onRails j 15 (SkywalkRails.encode G sg u v) s.basis)
    (fresh : s.basis (Shadow7.e0P (start j) + 5) = false)
    (small : u < 2^15 * 2^(Shadow7.sbP (start j)))
    (phys : ∀ g ∈ DeadJoin.before5 (start j), proper g = true)
    (tail : List Gate)
    (orig_det : ∀ m, run (GateMirror.forward (DeadJoin.referenceOps (start j))) m s =
      run (GateMirror.forward (DeadJoin.referenceOps (start j))) [] s)
    (fwd5 : ∀ m, run (GateMirror.forward (firstRows (start j) (Shadow7.sbP (start j)) ++
        (cell (start j) (Shadow7.sbP (start j)) ++ tail)) ++ CRTBarrel.barrel (start j) false ++
        GateMirror.forward (DeadJoin.after7S (start j))) m s =
      run (GateMirror.forward (DeadJoin.referenceOps (start j))) m s)
    (rev5 : ∀ m n, run (inverse (DeadJoin.after7S (start j)) ++ CRTBarrel.barrel (start j) true ++
        inverse (firstRows (start j) (Shadow7.sbP (start j)) ++
        (cell (start j) (Shadow7.sbP (start j)) ++ tail))) n
      (run (GateMirror.forward (firstRows (start j) (Shadow7.sbP (start j)) ++
        (cell (start j) (Shadow7.sbP (start j)) ++ tail)) ++ CRTBarrel.barrel (start j) false ++
        GateMirror.forward (DeadJoin.after7S (start j))) m s) = s) :
    (∀ m, run (GateMirror.forward (firstRows (start j) (Shadow7.sbP (start j)) ++
        (shortCell (start j) (Shadow7.sbP (start j)) ++ tail)) ++ CRTBarrel.barrel (start j) false ++
        GateMirror.forward (DeadJoin.after7S (start j))) m s =
      run (GateMirror.forward (DeadJoin.referenceOps (start j))) m s) ∧
    (∀ m n, run (inverse (DeadJoin.after7S (start j)) ++ CRTBarrel.barrel (start j) true ++
        inverse (firstRows (start j) (Shadow7.sbP (start j)) ++
        (shortCell (start j) (Shadow7.sbP (start j)) ++ tail))) n
      (run (GateMirror.forward (firstRows (start j) (Shadow7.sbP (start j)) ++
        (shortCell (start j) (Shadow7.sbP (start j)) ++ tail)) ++ CRTBarrel.barrel (start j) false ++
        GateMirror.forward (DeadJoin.after7S (start j))) m s) = s) := by
  let st := start j; let h := Shadow7.sbP st
  have sp := before5_split j hi
  have pFR : ∀ g ∈ firstRows st h, proper g = true := fun g hg => phys g (by rw [sp]; exact List.mem_append_left _ hg)
  have pC : ∀ g ∈ cell st h, proper g = true := fun g hg => phys g (by rw [sp]; exact List.mem_append_right _ (List.mem_append_left _ hg))
  obtain ⟨fFR, rFR, rFR2⟩ := pure_list_roundtrip (firstRows st h) (firstRows_pure j hi) pFR
  obtain ⟨fC, rC, rC2⟩ := pure_list_roundtrip (cell st h) rfl pC
  obtain ⟨cFwd, cRev⟩ := cell_pair j hi s u v G sg ready fresh small
  have hmcF : measurementCount (GateMirror.forward (firstRows st h)) = 0 := by
    have := firstRows_pure j hi
    revert this; generalize firstRows st h = l; intro hl
    induction l with
    | nil => rfl
    | cons g tl ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hl
      have h1 : measurementCount (GateMirror.forward [g]) = 0 := by cases g <;> simp_all [GateMirror.forward, front, measurementCount]
      change measurementCount (GateMirror.forward [g] ++ GateMirror.forward tl) = 0
      rw [measurementCount_append, h1, ih hl.2]
  have hmcC : measurementCount (GateMirror.forward (cell st h)) = 0 := rfl
  have hFwd : ∀ m, run (GateMirror.forward (firstRows st h ++ (shortCell st h ++ tail)) ++ CRTBarrel.barrel st false ++
      GateMirror.forward (DeadJoin.after7S st)) m s =
      run (GateMirror.forward (DeadJoin.referenceOps st)) m s := by
    intro m
    let m' := m.drop (measurementCount (GateMirror.forward (shortCell st h)))
    have h5m := fwd5 m'
    rw [fwd_app, fwd_app]
    simp only [List.append_assoc]
    rw [run_append, run_append, fFR, hmcF, List.drop_zero, cFwd]
    rw [fwd_app, fwd_app] at h5m
    simp only [List.append_assoc] at h5m
    rw [run_append, run_append, fFR, hmcF, List.drop_zero, fC, hmcC, List.drop_zero] at h5m
    exact h5m.trans ((orig_det m').trans (orig_det m).symm)
  refine ⟨hFwd, fun m n => ?_⟩
  rw [hFwd m, orig_det m, ← orig_det [], ← fwd5 []]
  let endS := run (GateMirror.forward (firstRows st h ++ (cell st h ++ tail)) ++ CRTBarrel.barrel st false ++
    GateMirror.forward (DeadJoin.after7S st)) [] s
  have hrev := rev5 [] n
  change run (inverse (DeadJoin.after7S st) ++ CRTBarrel.barrel st true ++ inverse (firstRows st h ++ (cell st h ++ tail))) n endS = s at hrev
  let midP := inverse (DeadJoin.after7S st) ++ CRTBarrel.barrel st true ++ inverse tail
  have hInv5 : inverse (DeadJoin.after7S st) ++ CRTBarrel.barrel st true ++ inverse (firstRows st h ++ (cell st h ++ tail)) =
      midP ++ (inverse (cell st h) ++ inverse (firstRows st h)) := by
    rw [inv_app, inv_app]; simp only [midP, st, h, List.append_assoc]
  have hInvR : inverse (DeadJoin.after7S st) ++ CRTBarrel.barrel st true ++ inverse (firstRows st h ++ (shortCell st h ++ tail)) =
      midP ++ (inverse (shortCell st h) ++ inverse (firstRows st h)) := by
    rw [inv_app, inv_app]; simp only [midP, st, h, List.append_assoc]
  rw [hInv5, run_append, run_append] at hrev
  have hMid : run midP (n.take (measurementCount midP)) endS =
      run (GateMirror.forward (cell st h)) [] (run (GateMirror.forward (firstRows st h)) [] s) := by
    have h1 := congrArg (run (GateMirror.forward (firstRows st h)) []) hrev
    rw [rFR2] at h1
    have h2 := congrArg (run (GateMirror.forward (cell st h)) []) h1
    rw [rC2] at h2
    exact h2
  rw [hInvR, run_append, run_append, hMid, cRev, rFR]

end

end ECDSAAdd.Entrant.StairPacket.ScanRowGordo
end
-- ==== end ScanRowGordo ====

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
namespace ECDSAAdd.Entrant.StairPacket.TruncatedAdjust
open Arithmetic Partial GateMirror HighBankAdjust Challenge
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unnecessarySeqFocus false

theorem addG_mem (ys cs : List Wire) (y_top c_top cin : Wire)
    (hlen : cs.length + 1 = ys.length) :
    ∀ g ∈ addG ys cs cin, g ∈ addG (ys ++ [y_top]) (cs ++ [c_top]) cin := by
  induction ys generalizing cs cin with
  | nil => simp at hlen
  | cons y ys ih =>
    cases ys with
    | nil =>
      cases cs with
      | nil =>
        intro g hg
        simp only [addG, List.mem_singleton] at hg
        subst hg
        simp [addG]
      | cons _ _ => simp at hlen
    | cons y' ys =>
      cases cs with
      | nil => simp at hlen
      | cons c cs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        intro g hg
        simp only [List.cons_append, addG, List.mem_cons, List.mem_append] at hg ⊢
        rcases hg with rfl | hmid | htail
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (ih cs c (by simp [hlen]) g hmid))
        · exact Or.inr (Or.inr htail)

theorem adjustG_mem (ys cs : List Wire) (y_top c_top cin neg : Wire)
    (hlen : cs.length + 1 = ys.length) :
    ∀ g ∈ adjustG ys cs cin neg, g ∈ adjustG (ys ++ [y_top]) (cs ++ [c_top]) cin neg := by
  have hcxs : ∀ x ∈ cxsG neg ys, x ∈ cxsG neg (ys ++ [y_top]) := by
    intro x hx
    simp only [cxsG, List.map_append]
    exact List.mem_append_left _ hx
  intro g hg
  simp only [adjustG, List.mem_append] at hg ⊢
  rcases hg with h1 | h2 | h3
  · exact Or.inl (hcxs g h1)
  · exact Or.inr (Or.inl (addG_mem ys cs y_top c_top cin hlen g h2))
  · exact Or.inr (Or.inr (hcxs g h3))

private theorem regValue_snoc (r : List Wire) (q : Wire) (b : BasisState) :
    regValue (r ++ [q]) b = regValue r b + 2^r.length * (if b q then 1 else 0) := by
  induction r with
  | nil => simp [regValue]
  | cons a r ih =>
    change (if b a then 1 else 0) + 2 * regValue (r ++ [q]) b =
      ((if b a then 1 else 0) + 2 * regValue r b) + 2^(r.length + 1) * (if b q then 1 else 0)
    rw [ih, Nat.pow_succ]
    ring

private theorem adjusted_short (V n : Nat) (c ng : Bool)
    (small : V + 1 < 2^n) (pos : c = true → 1 ≤ V) :
    HighBankAdjust.adjusted V n c ng = HighBankAdjust.adjusted V (n + 1) c ng ∧
    HighBankAdjust.adjusted V (n + 1) c ng < 2^n := by
  have p2 : 2^(n + 1) = 2 * 2^n := by rw [Nat.pow_succ]; ring
  unfold HighBankAdjust.adjusted
  cases ng <;> cases hc : c
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, by omega⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_true]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨rfl, by omega⟩
  · simp only [↓reduceIte, Bool.toNat_false, Nat.sub_zero]
    have e1 : (V + 2^n) % 2^n = V := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have e2 : (V + 2^(n + 1)) % 2^(n + 1) = V := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact ⟨e1.trans e2.symm, by rw [e2]; omega⟩
  · simp only [↓reduceIte, Bool.toNat_true]
    have hv : 1 ≤ V := pos hc
    have e1 : (V + 2^n - 1) % 2^n = V - 1 := by
      rw [show V + 2^n - 1 = (V - 1) + 2^n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have e2 : (V + 2^(n + 1) - 1) % 2^(n + 1) = V - 1 := by
      rw [show V + 2^(n + 1) - 1 = (V - 1) + 2^(n + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact ⟨e1.trans e2.symm, by rw [e2]; omega⟩

theorem adjust_eq (ys' cs' : List Wire) (y_top c_top cin neg : Wire)
    (nd_full : (cin :: ((ys' ++ [y_top]) ++ (cs' ++ [c_top]))).Nodup)
    (nd_short : (cin :: (ys' ++ cs')).Nodup)
    (neg_out : neg ∉ ys' ++ [y_top])
    (hlen : cs'.length + 1 = ys'.length)
    (s : State) (m : List Bool)
    (clean : ∀ q ∈ cs' ++ [c_top], s.basis q = false)
    (small : regValue (ys' ++ [y_top]) s.basis + 1 < 2 ^ ys'.length)
    (pos_if_cin : s.basis cin = true → 1 ≤ regValue (ys' ++ [y_top]) s.basis) :
    run (HighBankAdjust.adjust ys' cs' cin neg) m s =
      run (HighBankAdjust.adjust (ys' ++ [y_top]) (cs' ++ [c_top]) cin neg) [] s := by
  let ys := ys' ++ [y_top]
  let cs := cs' ++ [c_top]
  have hlen_full : cs.length + 1 = ys.length := by simp [ys, cs, hlen]
  have neg_out' : neg ∉ ys' := fun h => neg_out (List.mem_append_left _ h)
  have clean' : ∀ q ∈ cs', s.basis q = false := fun q h => clean q (List.mem_append_left _ h)
  have h_short := HighBankAdjust.correct ys' cs' cin neg nd_short neg_out' hlen s m clean'
  have h_full := HighBankAdjust.correct ys cs cin neg nd_full neg_out hlen_full s [] clean
  let r1 := run (HighBankAdjust.adjust ys' cs' cin neg) m s
  let r2 := run (HighBankAdjust.adjust ys cs cin neg) [] s
  have hin := regValue_snoc ys' y_top s.basis
  have ytop_in : s.basis y_top = false := by
    cases hy : s.basis y_top
    · rfl
    · simp only [hy, ↓reduceIte, Nat.mul_one] at hin
      change regValue (ys' ++ [y_top]) s.basis + 1 < 2 ^ ys'.length at small
      omega
  have val_in : regValue ys' s.basis = regValue ys s.basis := by
    change regValue ys' s.basis = regValue (ys' ++ [y_top]) s.basis
    rw [hin, ytop_in]
    simp
  have hadj := adjusted_short (regValue ys s.basis) ys'.length (s.basis cin) (s.basis neg) small pos_if_cin
  have r2_len : ys.length = ys'.length + 1 := by simp [ys]
  have r2_val_lt : regValue ys r2.basis < 2 ^ ys'.length := by
    have e := h_full.2.2
    change regValue ys r2.basis = HighBankAdjust.adjusted (regValue ys s.basis) ys.length (s.basis cin) (s.basis neg) at e
    rw [e, r2_len]
    exact hadj.2
  have hout := regValue_snoc ys' y_top r2.basis
  have ytop_out : r2.basis y_top = false := by
    cases hy : r2.basis y_top
    · rfl
    · simp only [hy, ↓reduceIte, Nat.mul_one] at hout
      change regValue ys r2.basis < 2 ^ ys'.length at r2_val_lt
      change regValue ys r2.basis = regValue ys' r2.basis + 2 ^ ys'.length at hout
      omega
  have val_out : regValue ys' r1.basis = regValue ys' r2.basis := by
    have e1 : regValue ys' r1.basis = HighBankAdjust.adjusted (regValue ys' s.basis) ys'.length (s.basis cin) (s.basis neg) := h_short.2.2
    have e2 : regValue ys r2.basis = HighBankAdjust.adjusted (regValue ys s.basis) ys.length (s.basis cin) (s.basis neg) := h_full.2.2
    have e3 : regValue ys r2.basis = regValue ys' r2.basis := by
      change regValue (ys' ++ [y_top]) r2.basis = regValue ys' r2.basis
      rw [hout, ytop_out]
      simp
    rw [e1, val_in, hadj.1, ← r2_len, ← e2, e3]
  have bits_eq : ∀ q ∈ ys', r1.basis q = r2.basis q := (regValue_eq_iff ys' r1.basis r2.basis).mp val_out
  apply State.extensionality
  · exact h_short.1.trans h_full.1.symm
  · funext q
    by_cases hq : q ∈ ys'
    · exact bits_eq q hq
    · by_cases htop : q = y_top
      · subst htop
        exact (h_short.2.1 q hq).trans (ytop_in.trans ytop_out.symm)
      · have hq_full : q ∉ ys := by
          simp only [ys, List.mem_append, List.mem_singleton]
          rintro (h1 | h2)
          · exact hq h1
          · exact htop h2
        exact (h_short.2.1 q hq).trans (h_full.2.1 q hq_full).symm

theorem adjustG_ready (ys cs : List Wire) (cin neg : Wire)
    (nd : cs.Nodup) (disj : ∀ y ∈ ys, y ∉ cs)
    (s : State) (clean : ∀ q ∈ cs, s.basis q = false) :
    Ready s (adjustG ys cs cin neg) := by
  let Z : Wire → Prop := fun q => q ∈ cs
  have hyZ : ∀ y ∈ ys, ¬ Z y := disj
  have s1 : Safe (cxsG neg ys) Z Z :=
    safe_frame' (noMake_cxsG neg ys) (allAT_cxsG neg ys trivial hyZ)
  have s2 : Safe (addG ys cs cin) Z Z :=
    safe_addG ys cs cin Z (fun _ h => h) nd hyZ
  have hsafe : Safe (adjustG ys cs cin neg) Z Z :=
    safe_append s1 (safe_append s2 s1)
  exact (hsafe s clean).1

theorem adjustG_pair (ys' cs' : List Wire) (y_top c_top cin neg : Wire)
    (phys : Proper (adjustG ys' cs' cin neg))
    (nd_full : (cin :: ((ys' ++ [y_top]) ++ (cs' ++ [c_top]))).Nodup)
    (nd_short : (cin :: (ys' ++ cs')).Nodup)
    (neg_out : neg ∉ ys' ++ [y_top])
    (hlen : cs'.length + 1 = ys'.length)
    (s : State)
    (clean : ∀ q ∈ cs' ++ [c_top], s.basis q = false)
    (small : regValue (ys' ++ [y_top]) s.basis + 1 < 2 ^ ys'.length)
    (pos_if_cin : s.basis cin = true → 1 ≤ regValue (ys' ++ [y_top]) s.basis) :
    (∀ m, run (GateMirror.forward (adjustG ys' cs' cin neg)) m s =
      run (GateMirror.forward (adjustG (ys' ++ [y_top]) (cs' ++ [c_top]) cin neg)) [] s) ∧
    (∀ n, run (GateMirror.inverse (adjustG ys' cs' cin neg)) n
      (run (GateMirror.forward (adjustG (ys' ++ [y_top]) (cs' ++ [c_top]) cin neg)) [] s) = s) := by
  have same : ∀ m, run (GateMirror.forward (adjustG ys' cs' cin neg)) m s =
      run (GateMirror.forward (adjustG (ys' ++ [y_top]) (cs' ++ [c_top]) cin neg)) [] s := by
    intro m
    rw [forward_adjustG, forward_adjustG]
    exact adjust_eq ys' cs' y_top c_top cin neg nd_full nd_short neg_out hlen s m clean small pos_if_cin
  have sep := List.nodup_append'.mp (List.nodup_cons.mp nd_short).2
  have disj : ∀ y ∈ ys', y ∉ cs' := fun y hy hc => List.disjoint_left.mp sep.2.2 hy hc
  have clean' : ∀ q ∈ cs', s.basis q = false := fun q h => clean q (List.mem_append_left _ h)
  have rdy : Ready s (adjustG ys' cs' cin neg) := adjustG_ready ys' cs' cin neg sep.2.1 disj s clean'
  have quiet : ∀ m, (run (GateMirror.forward (adjustG ys' cs' cin neg)) m s).phase = s.phase := fun m =>
    (congrArg State.phase (same m)).trans (no_phase _ s)
  have prep : Prepared s (adjustG ys' cs' cin neg) := all_prepared _ s phys quiet
  refine ⟨same, ?_⟩
  intro n
  rw [← same []]
  exact invert (adjustG ys' cs' cin neg) s phys prep rdy [] n

end ECDSAAdd.Entrant.StairPacket.TruncatedAdjust

namespace ECDSAAdd.Entrant.StairPacket.CRTBarrel.LeaveAdjustTrim
open Arithmetic Partial GateMirror HighBankAdjust Challenge CRTBarrel
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unnecessarySeqFocus false

theorem leaveAdjustCoreTrim_mem (j : Fin 26) (hi : j.val ≤ 24) (g : Gate)
    (hg : g ∈ leaveAdjustCoreTrim (start j)) : g ∈ Shadow7.leaveAdjustCore (start j) := by
  by_cases ht : trimAdjust (start j) = true
  · have hw : 16 ≤ Shadow7.wpP (start j) := (Shadow7.window_geom j (Nat.zero_le _) hi).1
    have haw : adjustWidth (start j) = Shadow7.wpP (start j) - 1 := by simp [adjustWidth, ht]
    have hys : (List.range (Shadow7.wpP (start j))).map (Shadow7.bankW (start j)) =
        (List.range (Shadow7.wpP (start j) - 1)).map (Shadow7.bankW (start j)) ++
          [Shadow7.bankW (start j) (Shadow7.wpP (start j) - 1)] := by
      conv_lhs => rw [show Shadow7.wpP (start j) = (Shadow7.wpP (start j) - 1) + 1 by omega]
      simp [List.range_succ]
    have hcs : (List.range (Shadow7.wpP (start j) - 1)).map (Shadow7.poolW (start j)) =
        (List.range (Shadow7.wpP (start j) - 1 - 1)).map (Shadow7.poolW (start j)) ++
          [Shadow7.poolW (start j) (Shadow7.wpP (start j) - 1 - 1)] := by
      conv_lhs => rw [show Shadow7.wpP (start j) - 1 = (Shadow7.wpP (start j) - 1 - 1) + 1 by omega]
      simp [List.range_succ]
    unfold leaveAdjustCoreTrim at hg
    rw [haw] at hg
    unfold Shadow7.leaveAdjustCore
    rw [hys, hcs]
    exact TruncatedAdjust.adjustG_mem _ _ _ _ _ _ (by simp; omega) g hg
  · have hf : trimAdjust (start j) = false := Bool.eq_false_iff.mpr ht
    have haw : adjustWidth (start j) = Shadow7.wpP (start j) := by simp [adjustWidth, hf]
    simpa only [leaveAdjustCoreTrim, Shadow7.leaveAdjustCore, haw] using hg

private theorem adjust_trim_mask : ∀ j : Fin 26, j.val ≤ 24 →
    let s := start j
    let w := Shadow7.wpP s
    let ys' := (List.range (w - 1)).map (Shadow7.bankW s)
    let y_top := Shadow7.bankW s (w - 1)
    let cs' := (List.range (w - 2)).map (Shadow7.poolW s)
    let c_top := Shadow7.poolW s (w - 2)
    let cin := Shadow7.e0P s + 3
    StairLoan.nodupMask (cin :: ((ys' ++ [y_top]) ++ (cs' ++ [c_top]))) 0 = true ∧
    (1596 : Wire) ∉ ys' ++ [y_top] := by decide +kernel

theorem adjust_trim_geom : ∀ j : Fin 26, j.val ≤ 24 →
    let s := start j
    let w := Shadow7.wpP s
    let ys' := (List.range (w - 1)).map (Shadow7.bankW s)
    let y_top := Shadow7.bankW s (w - 1)
    let cs' := (List.range (w - 2)).map (Shadow7.poolW s)
    let c_top := Shadow7.poolW s (w - 2)
    let cin := Shadow7.e0P s + 3
    (cin :: ((ys' ++ [y_top]) ++ (cs' ++ [c_top]))).Nodup ∧
    (cin :: (ys' ++ cs')).Nodup ∧
    (1596 : Wire) ∉ ys' ++ [y_top] := by
  intro j hj
  have h := adjust_trim_mask j hj
  have full := StairLoan.nodup_of_mask _ h.1
  refine ⟨full, full.sublist ?_, h.2⟩
  apply List.Sublist.cons₂
  exact List.Sublist.append (List.sublist_append_left _ _) (List.sublist_append_left _ _)

theorem trimAdjust_iff : ∀ j : Fin 26, j.val ≤ 24 →
    (trimAdjust (start j) = true ↔ (j.val ≤ 7 ∨ 20 ≤ j.val)) := by decide +kernel

theorem run_snoc_cx (gs : List Gate) (c t : Wire) (s : State) :
    run (GateMirror.forward (gs ++ [.cx c t])) [] s =
      State.mk (run (GateMirror.forward gs) [] s).phase
        (writeBit (run (GateMirror.forward gs) [] s).basis t
          ((run (GateMirror.forward gs) [] s).basis t ^^ (run (GateMirror.forward gs) [] s).basis c)) := by
  simp only [forward_app, run_append, run_take, List.drop_nil]
  rfl

theorem run_append_nil (a b : List Gate) (s : State) :
    run (GateMirror.forward (a ++ b)) [] s =
      run (GateMirror.forward b) [] (run (GateMirror.forward a) [] s) := by
  rw [forward_app, run_append, run_take, List.drop_nil]

theorem adjust_pair (j : Fin 26) (hi : j.val ≤ 24) (u' : State)
    (phys_old : Proper (Shadow7.leaveAdjustCore (start j)))
    (default_old : ∀ m, run (GateMirror.forward (Shadow7.leaveAdjustCore (start j))) m u' =
      run (GateMirror.forward (Shadow7.leaveAdjustCore (start j))) [] u')
    (undo_old : ∀ n, run (GateMirror.inverse (Shadow7.leaveAdjustCore (start j))) n
      (run (GateMirror.forward (Shadow7.leaveAdjustCore (start j))) [] u') = u')
    (preClean : trimAdjust (start j) = true →
      (∀ q ∈ (List.range (Shadow7.wpP (start j) - 1)).map (Shadow7.poolW (start j)), u'.basis q = false) ∧
      regValue ((List.range (Shadow7.wpP (start j))).map (Shadow7.bankW (start j))) u'.basis + 1 <
        2 ^ (Shadow7.wpP (start j) - 1) ∧
      (u'.basis (Shadow7.e0P (start j) + 3) = true →
        1 ≤ regValue ((List.range (Shadow7.wpP (start j))).map (Shadow7.bankW (start j))) u'.basis)) :
    (∀ m, run (GateMirror.forward (leaveAdjustCoreTrim (start j))) m u' =
      run (GateMirror.forward (Shadow7.leaveAdjustCore (start j))) [] u') ∧
    (∀ n, run (GateMirror.inverse (leaveAdjustCoreTrim (start j))) n
      (run (GateMirror.forward (Shadow7.leaveAdjustCore (start j))) [] u') = u') := by
  let t := run (GateMirror.forward (Shadow7.leaveAdjustCore (start j))) [] u'
  have adjPair : (∀ m, run (GateMirror.forward (leaveAdjustCoreTrim (start j))) m u' = t) ∧
      (∀ n, run (GateMirror.inverse (leaveAdjustCoreTrim (start j))) n t = u') := by
    by_cases ht : trimAdjust (start j) = true
    · obtain ⟨hclean, hsmall, hpos⟩ := preClean ht
      have hw : 16 ≤ Shadow7.wpP (start j) := (Shadow7.window_geom j (Nat.zero_le _) hi).1
      have haw : adjustWidth (start j) = Shadow7.wpP (start j) - 1 := by simp [adjustWidth, ht]
      have hys : (List.range (Shadow7.wpP (start j))).map (Shadow7.bankW (start j)) =
          (List.range (Shadow7.wpP (start j) - 1)).map (Shadow7.bankW (start j)) ++
            [Shadow7.bankW (start j) (Shadow7.wpP (start j) - 1)] := by
        conv_lhs => rw [show Shadow7.wpP (start j) = (Shadow7.wpP (start j) - 1) + 1 by omega]
        simp [List.range_succ]
      have hcs : (List.range (Shadow7.wpP (start j) - 1)).map (Shadow7.poolW (start j)) =
          (List.range (Shadow7.wpP (start j) - 2)).map (Shadow7.poolW (start j)) ++
            [Shadow7.poolW (start j) (Shadow7.wpP (start j) - 2)] := by
        conv_lhs => rw [show Shadow7.wpP (start j) - 1 = (Shadow7.wpP (start j) - 2) + 1 by omega]
        simp [List.range_succ]
      have hsub : Shadow7.wpP (start j) - 1 - 1 = Shadow7.wpP (start j) - 2 := by omega
      have hphys : Proper (leaveAdjustCoreTrim (start j)) :=
        fun g hg => phys_old g (leaveAdjustCoreTrim_mem j hi g hg)
      obtain ⟨nd_full, nd_short, neg_out⟩ := adjust_trim_geom j hi
      rw [hys] at hsmall hpos
      rw [hcs] at hclean
      have hpair := TruncatedAdjust.adjustG_pair
        ((List.range (Shadow7.wpP (start j) - 1)).map (Shadow7.bankW (start j)))
        ((List.range (Shadow7.wpP (start j) - 2)).map (Shadow7.poolW (start j)))
        (Shadow7.bankW (start j) (Shadow7.wpP (start j) - 1))
        (Shadow7.poolW (start j) (Shadow7.wpP (start j) - 2))
        (Shadow7.e0P (start j) + 3) 1596
        (by simpa only [leaveAdjustCoreTrim, haw, hsub] using hphys)
        nd_full nd_short neg_out (by simp; omega) u' hclean
        (by simpa using hsmall) hpos
      have heq_new : leaveAdjustCoreTrim (start j) =
          adjustG ((List.range (Shadow7.wpP (start j) - 1)).map (Shadow7.bankW (start j)))
            ((List.range (Shadow7.wpP (start j) - 2)).map (Shadow7.poolW (start j)))
            (Shadow7.e0P (start j) + 3) 1596 := by
        simp only [leaveAdjustCoreTrim, haw, hsub]
      have heq_old : Shadow7.leaveAdjustCore (start j) =
          adjustG (((List.range (Shadow7.wpP (start j) - 1)).map (Shadow7.bankW (start j))) ++
              [Shadow7.bankW (start j) (Shadow7.wpP (start j) - 1)])
            (((List.range (Shadow7.wpP (start j) - 2)).map (Shadow7.poolW (start j))) ++
              [Shadow7.poolW (start j) (Shadow7.wpP (start j) - 2)])
            (Shadow7.e0P (start j) + 3) 1596 := by
        simp only [Shadow7.leaveAdjustCore, hys, hcs]
      simpa only [t, heq_new, heq_old] using hpair
    · have hf : trimAdjust (start j) = false := Bool.eq_false_iff.mpr ht
      have heq : leaveAdjustCoreTrim (start j) = Shadow7.leaveAdjustCore (start j) := by
        simp [leaveAdjustCoreTrim, Shadow7.leaveAdjustCore, adjustWidth, hf]
      rw [heq]
      exact ⟨default_old, undo_old⟩
  exact adjPair

theorem adjust_barrel_pair (j : Fin 26) (hi : j.val ≤ 24) (u' : State)
    (phys_old : Proper (Shadow7.leaveAdjustCore (start j)))
    (default_old : ∀ m, run (GateMirror.forward (Shadow7.leaveAdjustCore (start j))) m u' =
      run (GateMirror.forward (Shadow7.leaveAdjustCore (start j))) [] u')
    (undo_old : ∀ n, run (GateMirror.inverse (Shadow7.leaveAdjustCore (start j))) n
      (run (GateMirror.forward (Shadow7.leaveAdjustCore (start j))) [] u') = u')
    (barrelSame : ∀ m, run (CRTBarrel.barrel (start j) false) m
      (run (GateMirror.forward (Shadow7.leaveAdjustCore (start j))) [] u') =
      run (GateMirror.forward (Shadow7.leaveBarrel (start j))) []
        (run (GateMirror.forward (Shadow7.leaveAdjustCore (start j))) [] u'))
    (barrelBack : ∀ n, run (CRTBarrel.barrel (start j) true) n
      (run (GateMirror.forward (Shadow7.leaveBarrel (start j))) []
        (run (GateMirror.forward (Shadow7.leaveAdjustCore (start j))) [] u')) =
      run (GateMirror.forward (Shadow7.leaveAdjustCore (start j))) [] u')
    (preClean : trimAdjust (start j) = true →
      (∀ q ∈ (List.range (Shadow7.wpP (start j) - 1)).map (Shadow7.poolW (start j)), u'.basis q = false) ∧
      regValue ((List.range (Shadow7.wpP (start j))).map (Shadow7.bankW (start j))) u'.basis + 1 <
        2 ^ (Shadow7.wpP (start j) - 1) ∧
      (u'.basis (Shadow7.e0P (start j) + 3) = true →
        1 ≤ regValue ((List.range (Shadow7.wpP (start j))).map (Shadow7.bankW (start j))) u'.basis)) :
    (∀ m, run (GateMirror.forward (leaveAdjustCoreTrim (start j)) ++ CRTBarrel.barrel (start j) false) m u' =
      run (GateMirror.forward (Shadow7.leaveAdjustCore (start j) ++ Shadow7.leaveBarrel (start j))) [] u') ∧
    (∀ n, run (CRTBarrel.barrel (start j) true ++ GateMirror.inverse (leaveAdjustCoreTrim (start j))) n
      (run (GateMirror.forward (Shadow7.leaveAdjustCore (start j) ++ Shadow7.leaveBarrel (start j))) [] u') = u') := by
  let t := run (GateMirror.forward (Shadow7.leaveAdjustCore (start j))) [] u'
  have adjPair := adjust_pair j hi u' phys_old default_old undo_old preClean
  refine ⟨?_, ?_⟩
  · intro m
    simp only [forward_app, run_append, run_take, List.drop_nil, adjPair.1]
    exact barrelSame _
  · intro n
    simp only [forward_app, run_append, run_take, List.drop_nil]
    have hb := barrelBack n
    change run (GateMirror.inverse (leaveAdjustCoreTrim (start j))) _
      (run (CRTBarrel.barrel (start j) true) _ (run (GateMirror.forward (Shadow7.leaveBarrel (start j))) [] t)) = u'
    rw [hb]
    exact adjPair.2 _

end ECDSAAdd.Entrant.StairPacket.CRTBarrel.LeaveAdjustTrim

namespace ECDSAAdd.Entrant.StairPacket.CRTBarrel.LeaveAdjustTrim
open Arithmetic Partial GateMirror
set_option maxRecDepth 50000
theorem postPrefix_split (s : Nat) :
    DeadJoin.beforePost5 s = postPrefix s ++ Shadow7.leaveAdjustCore s := by
  simp only [DeadJoin.beforePost5, postPrefix, Shadow7.leaveAdjust, List.append_assoc]

private theorem adjust_resources (n : Nat) (hn : 1 ≤ n)
    (ys cs : List Wire) (hy : ys.length = n) (hc : cs.length = n-1) (cin neg : Wire) :
    Counts (adjustG ys cs cin neg) 0 (n-1) (n-1) (5*n-2) := by
  have ripple := counts_addG cs ys cin (by omega)
  have flip := counts_cxsG neg ys
  exact (flip.app (ripple.app flip)).congr rfl (by omega) (by omega) (by omega)

private theorem sizedAdjust (s n : Nat) (hn : 1 ≤ n) :
    Counts (adjustG ((List.range n).map (Shadow7.bankW s))
      ((List.range (n-1)).map (Shadow7.poolW s)) (Shadow7.e0P s+3) 1596)
      0 (n-1) (n-1) (5*n-2) :=
  adjust_resources _ hn _ _ (by simp) (by simp) _ _

private theorem adjustment_deltas (j : Fin 26) (hi : j.val ≤ 24) :
    let s := start j
    let delta := if trimAdjust s then 1 else 0
    let old := Shadow7.leaveAdjustCore s
    let newRow := leaveAdjustCoreTrim s
    toffoliCount (GateMirror.forward newRow) + delta = toffoliCount (GateMirror.forward old) ∧
    toffoliCount (inverse newRow) + delta = toffoliCount (inverse old) ∧
    measurementCount (GateMirror.forward newRow) + delta = measurementCount (GateMirror.forward old) ∧
    measurementCount (inverse newRow) + delta = measurementCount (inverse old) ∧
    Challenge.gateSlots (GateMirror.forward newRow) + 6*delta = Challenge.gateSlots (GateMirror.forward old) ∧
    Challenge.gateSlots (inverse newRow) + 6*delta = Challenge.gateSlots (inverse old) := by
  dsimp only
  have width := (Shadow7.window_geom j (Nat.zero_le _) hi).1
  have short : 1 ≤ adjustWidth (start j) := by
    unfold adjustWidth
    split <;> omega
  have fullCost := (sizedAdjust (start j) _ (show 1 ≤ Shadow7.wpP (start j) by omega)).programs
  have trimCost := (sizedAdjust (start j) _ short).programs
  obtain ⟨ft,bt,fm,bm,fs,bs⟩ := fullCost
  obtain ⟨ft',bt',fm',bm',fs',bs'⟩ := trimCost
  unfold Shadow7.leaveAdjustCore leaveAdjustCoreTrim
  rw [ft,bt,fm,bm,fs,bs,ft',bt',fm',bm',fs',bs']
  by_cases cut : trimAdjust (start j) = true
  · simp only [adjustWidth,cut,if_true]
    repeat' apply And.intro <;> omega
  · simp [adjustWidth,cut]

set_option maxHeartbeats 6000000 in
theorem trimmed_counts : ∀ j : Fin 26, j.val ≤ 24 →
    let s := start j
    let price := if trimAdjust s then 1 else 0
    let old := Shadow7.leaveAdjustCore s
    let newRow := leaveAdjustCoreTrim s
    toffoliCount (GateMirror.forward newRow) + price = toffoliCount (GateMirror.forward old) ∧
    toffoliCount (inverse newRow) + price = toffoliCount (inverse old) ∧
    measurementCount (GateMirror.forward newRow) + price = measurementCount (GateMirror.forward old) ∧
    measurementCount (inverse newRow) + price = measurementCount (inverse old) ∧
    Challenge.gateSlots (GateMirror.forward newRow) ≤ Challenge.gateSlots (GateMirror.forward old) ∧
    Challenge.gateSlots (inverse newRow) ≤ Challenge.gateSlots (inverse old) := by
  intro j hi
  dsimp only
  obtain ⟨a,b,c,d,e,f⟩ := adjustment_deltas j hi
  exact ⟨a,b,c,d,by omega,by omega⟩
end ECDSAAdd.Entrant.StairPacket.CRTBarrel.LeaveAdjustTrim

namespace ECDSAAdd.Entrant.StairPacket.CRTBarrel.LeaveAdjustTrim
open Arithmetic Partial GateMirror DeadJoin ScanRowGordo
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel.LeaveAdjustTrim.splitTail
theorem splitRows (s : Nat) : before5Row s = rowPrefix s ++ Shadow7.leaveAdjustCore s := by
  simp only [before5Row,rowPrefix,before5Tail,tailPrefix,postPrefix_split,List.append_assoc]

theorem row_mem (j : Fin 26) (hi : j.val ≤ 24) {g : Gate} (h : g ∈ rowBefore (start j)) :
    g ∈ before5Row (start j) := by
  rw [splitRows]
  rcases List.mem_append.mp h with p | c
  · exact List.mem_append_left _ p
  · exact List.mem_append_right _ (leaveAdjustCoreTrim_mem j hi _ c)

theorem exact_adjust_cost : ∀ j : Fin 26, j.val ≤ 24 →
    let s := start j
    let d := if trimAdjust s then 6 else 0
    Challenge.gateSlots (GateMirror.forward (leaveAdjustCoreTrim s)) + d =
      Challenge.gateSlots (GateMirror.forward (Shadow7.leaveAdjustCore s)) ∧
    Challenge.gateSlots (inverse (leaveAdjustCoreTrim s)) + d =
      Challenge.gateSlots (inverse (Shadow7.leaveAdjustCore s)) := by
  intro j hi
  dsimp only
  obtain ⟨_,_,_,_,a,b⟩ := adjustment_deltas j hi
  by_cases trim : trimAdjust (start j) = true <;> simpa [trim] using And.intro a b

theorem row_before_deltas (j : Fin 26) (hi : j.val ≤ 24) :
    toffoliCount (GateMirror.forward (rowBefore (start j))) + (if trimAdjust (start j) then 1 else 0) =
      toffoliCount (GateMirror.forward (before5Row (start j))) ∧
    toffoliCount (inverse (rowBefore (start j))) + (if trimAdjust (start j) then 1 else 0) =
      toffoliCount (inverse (before5Row (start j))) ∧
    measurementCount (GateMirror.forward (rowBefore (start j))) + (if trimAdjust (start j) then 1 else 0) =
      measurementCount (GateMirror.forward (before5Row (start j))) ∧
    measurementCount (inverse (rowBefore (start j))) + (if trimAdjust (start j) then 1 else 0) =
      measurementCount (inverse (before5Row (start j))) ∧
    Challenge.gateSlots (GateMirror.forward (rowBefore (start j))) + (if trimAdjust (start j) then 6 else 0) =
      Challenge.gateSlots (GateMirror.forward (before5Row (start j))) ∧
    Challenge.gateSlots (inverse (rowBefore (start j))) + (if trimAdjust (start j) then 6 else 0) =
      Challenge.gateSlots (inverse (before5Row (start j))) := by
  obtain ⟨t1,t2,m1,m2,_,_⟩ := trimmed_counts j hi
  obtain ⟨s1,s2⟩ := exact_adjust_cost j hi
  rw [splitRows]
  simp only [rowBefore, forward_app, DeadJoin.inverse_append, toffoliCount_append,
    measurementCount_append, Challenge.gateSlots_append]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · clear * - j t1
    omega
  · clear * - j t2
    omega
  · clear * - j m1
    omega
  · clear * - j m2
    omega
  · clear * - j s1
    omega
  · clear * - j s2
    omega
theorem row_allW {P : Wire → Prop} (j : Fin 26) (hi : j.val ≤ 24)
    (covered : AllW P (DeadJoin.before5 (start j))) : AllW P (rowBefore (start j)) :=
  fun g hg => before5Row_allW j hi covered g (row_mem j hi hg)

theorem row_proper (j : Fin 26) (hi : j.val ≤ 24) (physical : Proper (DeadJoin.before5 (start j))) :
    Proper (rowBefore (start j)) :=
  fun g hg => before5Row_proper j hi physical g (row_mem j hi hg)
end ECDSAAdd.Entrant.StairPacket.CRTBarrel.LeaveAdjustTrim
end
section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
namespace ECDSAAdd.Entrant.StairPacket.CRTBarrel.LeaveAdjustTrim
open Arithmetic Partial GateMirror ScanRowGordo
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel.LeaveAdjustTrim.before_full
end ECDSAAdd.Entrant.StairPacket.CRTBarrel.LeaveAdjustTrim
end

section
namespace ECDSAAdd.Entrant.StairPacket.Clean1556
open Arithmetic Partial GateMirror Challenge MeasuredCodec5
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem local_counts :
    toffoliCount (GateMirror.forward newMidLocal) + 1 = toffoliCount (GateMirror.forward oldMidLocal) ∧
    toffoliCount (inverse newMidLocal) + 2 = toffoliCount (inverse oldMidLocal) ∧
    measurementCount (GateMirror.forward newMidLocal) = measurementCount (GateMirror.forward oldMidLocal) ∧
    measurementCount (inverse newMidLocal) = measurementCount (inverse oldMidLocal) + 1 ∧
    gateSlots (GateMirror.forward newMidLocal) = gateSlots (GateMirror.forward oldMidLocal) + 1 ∧
    gateSlots (inverse newMidLocal) = gateSlots (inverse oldMidLocal) + 2 := by decide

theorem mid_counts (s h : Nat) :
    toffoliCount (GateMirror.forward (newMid s h)) + 1 = toffoliCount (GateMirror.forward (oldMid s h)) ∧
    toffoliCount (inverse (newMid s h)) + 2 = toffoliCount (inverse (oldMid s h)) ∧
    measurementCount (GateMirror.forward (newMid s h)) = measurementCount (GateMirror.forward (oldMid s h)) ∧
    measurementCount (inverse (newMid s h)) = measurementCount (inverse (oldMid s h)) + 1 ∧
    gateSlots (GateMirror.forward (newMid s h)) = gateSlots (GateMirror.forward (oldMid s h)) + 1 ∧
    gateSlots (inverse (newMid s h)) = gateSlots (inverse (oldMid s h)) + 2 := by
  have nf : GateMirror.forward (newMid s h) = renameProgram (port s h) (GateMirror.forward newMidLocal) := rfl
  have nr : inverse (newMid s h) = renameProgram (port s h) (inverse newMidLocal) := rfl
  have ofw : GateMirror.forward (oldMid s h) = renameProgram (port s h) (GateMirror.forward oldMidLocal) := rfl
  have obw : inverse (oldMid s h) = renameProgram (port s h) (inverse oldMidLocal) := rfl
  rw [nf, nr, ofw, obw]
  simp only [renameProgram_counts, Baselines.rename_gateSlots]
  exact local_counts

theorem fix2P_split (s h : Nat) :
    Shadow7.fix2P s h = (Shadow7.fix2P s h).take 29 ++ (oldMid s h ++ (Shadow7.fix2P s h).drop 35) := rfl

theorem preMid_oldMid_cut_noop : ∀ j : Fin 26, j.val ≤ 24 →
    let s := start j; let h := Shadow7.sbP s
    FlagLeave.cut (Shadow7.e0P s + 3) (Shadow7.e0P s + 4) 1559 2 (preMid s ++ oldMid s h) =
      preMid s ++ oldMid s h ∧
    FlagLeave.removed (Shadow7.e0P s + 3) (Shadow7.e0P s + 4) 1559 2 (preMid s ++ oldMid s h) = [] := by
  decide +kernel

theorem before5_split_mid (j : Fin 26) (hi : j.val ≤ 24) :
    DeadJoin.before5 (start j) =
      preMid (start j) ++ (oldMid (start j) (Shadow7.sbP (start j)) ++
        (postMidCut (start j) ++ (DeadJoin.row0New (start j) ++ DeadJoin.beforePost5 (start j)))) := by
  obtain ⟨hc, hr⟩ := preMid_oldMid_cut_noop j hi
  have hpre : DeadJoin.beforePre5 (start j) =
      (preMid (start j) ++ oldMid (start j) (Shadow7.sbP (start j))) ++ postMidRaw (start j) := by
    simp only [DeadJoin.beforePre5, preMid, postMidRaw]
    conv_lhs => rw [fix2P_split]
    simp only [List.append_assoc]
  unfold DeadJoin.before5 DeadJoin.beforePre5Cut postMidCut
  rw [hpre, FlagLeave.cut_append, hc, hr]
  simp only [List.length_nil, Nat.sub_zero, List.append_assoc]

theorem newMid_proper : ∀ j : Fin 26, j.val ≤ 24 →
    (newMid (start j) (Shadow7.sbP (start j))).all proper = true := by decide +kernel

theorem preMid_targets : ∀ j : Fin 26, j.val ≤ 24 →
    (preMid (start j)).all (fun g => decide (target g ≠ 1556)) = true ∧
    (preMid (start j)).all (fun g => decide (target g ≠ 1571)) = true := by decide +kernel

private theorem ports_inj : ∀ j : Fin 26, j.val ≤ 24 → ∀ a b : Fin 6,
    port (start j) (Shadow7.sbP (start j)) a.val = port (start j) (Shadow7.sbP (start j)) b.val → a = b := by
  decide +kernel

private theorem local_sim_eq : ∀ (x : Fin 16) (ph : Bool),
    sim (GateMirror.forward newMidLocal) [] ph x.val = sim (GateMirror.forward oldMidLocal) [] ph x.val := by
  decide +kernel

theorem mid_valid (j : Fin 26) (hi : j.val ≤ 24) (u : State)
    (h4 : u.basis 1556 = false) (h5 : u.basis 1571 = false) :
    DeadJoin.RawValid u (newMid (start j) (Shadow7.sbP (start j))) := by
  have hne (a b : Fin 6) (hab : a ≠ b) :
      port (start j) (Shadow7.sbP (start j)) a.val ≠ port (start j) (Shadow7.sbP (start j)) b.val :=
    fun heq => hab (ports_inj j hi a b heq)
  have h04 : (1570 : Wire) ≠ 1556 := by decide
  have h05 : (1570 : Wire) ≠ 1571 := by decide
  have h45 : (1556 : Wire) ≠ 1571 := by decide
  have h14 := hne ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide)
  have h15 := hne ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide)
  have h24 := hne ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide)
  have h25 := hne ⟨2, by decide⟩ ⟨5, by decide⟩ (by decide)
  have h34 := hne ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)
  have h35 := hne ⟨3, by decide⟩ ⟨5, by decide⟩ (by decide)
  dsimp only [port] at h14 h15 h24 h25 h34 h35
  refine ⟨fun g hg => List.all_eq_true.mp (newMid_proper j hi) g hg, ?_, ?_⟩
  · simp only [newMid, Prepared, ValueOK, transition, front, run, writeBit,
      Function.update_of_ne h45, Function.update_of_ne h45.symm,
      Function.update_of_ne h15, Function.update_of_ne h25, Function.update_of_ne h35,
      Function.update_of_ne h24, Function.update_of_ne h34, Function.update_of_ne h14,
      Function.update_self, h5, Bool.false_xor]
    refine ⟨trivial, trivial, trivial, trivial, ?_, trivial, trivial, trivial⟩
    cases u.basis (Shadow7.sbP (start j) + 1578) <;>
      cases u.basis (Shadow7.sbP (start j) + 1577) <;>
      cases u.basis (OB5.sig (start j + 14) (start j + 1044)) <;> rfl
  · simp only [newMid, Ready, Fresh, transition, front, run, writeBit,
      Function.update_of_ne h45, Function.update_of_ne h45.symm,
      Function.update_self, h4, h5]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

private def pack4 (a b c d : Bool) : Nat :=
  a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat

private theorem pack4_spec (a b c d : Bool) :
    pack4 a b c d < 16 ∧
    (pack4 a b c d).testBit 0 = a ∧ (pack4 a b c d).testBit 1 = b ∧
    (pack4 a b c d).testBit 2 = c ∧ (pack4 a b c d).testBit 3 = d ∧
    (pack4 a b c d).testBit 4 = false ∧ (pack4 a b c d).testBit 5 = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem rename_eq (f : Wire → Wire) (S : Finset Wire)
    (hf : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    (p q : Program) (hp : wires p ⊆ S) (hq : wires q ⊆ S)
    (mp mq : List Bool) (t s : State) (hph : t.phase = s.phase)
    (hb : ∀ a ∈ S, t.basis a = s.basis (f a))
    (heq : run p mp t = run q mq t) :
    run (renameProgram f p) mp s = run (renameProgram f q) mq s := by
  have rp := run_rename_pool f S hf p hp mp t s hph hb
  have rq := run_rename_pool f S hf q hq mq t s hph hb
  have hph_eq : (run (renameProgram f p) mp s).phase = (run (renameProgram f q) mq s).phase := by
    rw [rp.1, rq.1, heq]
  have hb_eq : (run (renameProgram f p) mp s).basis = (run (renameProgram f q) mq s).basis := by
    funext w
    by_cases hw : w ∈ S.image f
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
      rw [rp.2 a ha, rq.2 a ha, heq]
    · rw [run_rename_pool_outside f S p hp mp s w hw, run_rename_pool_outside f S q hq mq s w hw]
  cases h1 : run (renameProgram f p) mp s
  cases h2 : run (renameProgram f q) mq s
  rw [h1, h2] at hph_eq hb_eq
  simp only at hph_eq hb_eq
  rw [hph_eq, hb_eq]

theorem mid_eq (j : Fin 26) (hi : j.val ≤ 24) (u : State)
    (h4 : u.basis 1556 = false) (h5 : u.basis 1571 = false) :
    run (GateMirror.forward (newMid (start j) (Shadow7.sbP (start j)))) [] u =
    run (GateMirror.forward (oldMid (start j) (Shadow7.sbP (start j)))) [] u := by
  let f := port (start j) (Shadow7.sbP (start j))
  have inj : ∀ a ∈ Finset.range 6, ∀ b ∈ Finset.range 6, f a = f b → a = b := fun a ha b hb eq =>
    congrArg Fin.val (ports_inj j hi ⟨a, Finset.mem_range.mp ha⟩ ⟨b, Finset.mem_range.mp hb⟩ eq)
  let x := pack4 (u.basis (f 0)) (u.basis (f 1)) (u.basis (f 2)) (u.basis (f 3))
  obtain ⟨hlt, hb0, hb1, hb2, hb3, hb4, hb5⟩ := pack4_spec (u.basis (f 0)) (u.basis (f 1)) (u.basis (f 2)) (u.basis (f 3))
  let t : State := ⟨u.phase, bitsOf x⟩
  have hreads : ∀ a ∈ Finset.range 6, t.basis a = u.basis (f a) := by
    intro a ha
    have ha' : a < 6 := Finset.mem_range.mp ha
    change x.testBit a = u.basis (f a)
    interval_cases a
    · exact hb0
    · exact hb1
    · exact hb2
    · exact hb3
    · exact hb4.trans h4.symm
    · exact hb5.trans h5.symm
  have hloc : run (GateMirror.forward newMidLocal) [] t = run (GateMirror.forward oldMidLocal) [] t := by
    simpa only [t, run_sim] using congrArg (fun y : Bool × Nat => State.mk y.1 (bitsOf y.2))
      (local_sim_eq ⟨x, hlt⟩ u.phase)
  have hnew : renameProgram f (GateMirror.forward newMidLocal) = GateMirror.forward (newMid (start j) (Shadow7.sbP (start j))) := rfl
  have hold : renameProgram f (GateMirror.forward oldMidLocal) = GateMirror.forward (oldMid (start j) (Shadow7.sbP (start j))) := rfl
  rw [← hnew, ← hold]
  exact rename_eq f (Finset.range 6) inj _ _ (by decide) (by decide) [] [] t u rfl hreads hloc


/-- The fusion preserves the full forward state and keeps the reverse tape valid.
The suffix is arbitrary and can include another carry-chain rewrite. -/
theorem splice_before5 (j : Fin 26) (hi : j.val ≤ 24) (s : State) (c : List Gate)
    (raw : DeadJoin.RawValid s (DeadJoin.before5 (start j) ++ c))
    (zero1556 : s.basis 1556 = false) (zero1571 : s.basis 1571 = false) :
    let after := postMidCut (start j) ++ (DeadJoin.row0New (start j) ++ (DeadJoin.beforePost5 (start j) ++ c))
    let clean := preMid (start j) ++ (newMid (start j) (Shadow7.sbP (start j)) ++ after)
    DeadJoin.RawValid s clean ∧
      (∀ m, run (GateMirror.forward clean) m s =
        run (GateMirror.forward (DeadJoin.before5 (start j) ++ c)) m s) ∧
      (∀ m n, run (GateMirror.inverse clean) n
        (run (GateMirror.forward (DeadJoin.before5 (start j) ++ c)) m s) = s) := by
  have sp := before5_split_mid j hi
  simp only [sp, List.append_assoc] at raw ⊢
  have zero4 : (run (GateMirror.forward (preMid (start j))) [] s).basis 1556 = false :=
    (DeadJoin.keeps_of_targets57 _ _ (fun g hg => of_decide_eq_true
      (List.all_eq_true.mp (preMid_targets j hi).1 g hg)) [] s).trans zero1556
  have zero5 : (run (GateMirror.forward (preMid (start j))) [] s).basis 1571 = false :=
    (DeadJoin.keeps_of_targets57 _ _ (fun g hg => of_decide_eq_true
      (List.all_eq_true.mp (preMid_targets j hi).2 g hg)) [] s).trans zero1571
  obtain ⟨good, same⟩ := DeadJoin.raw_swap_mid raw
    (mid_valid j hi _ zero4 zero5) (mid_eq j hi _ zero4 zero5)
  refine ⟨good, same, fun m n => ?_⟩
  rw [← same m]
  exact good.undo_run m n

theorem before5Clean_split (s : Nat) :
    before5Clean s =
      (ScanRowGordo.firstRows s (Shadow7.sbP s) ++
        (ScanRowGordo.cell s (Shadow7.sbP s) ++ rawTailClean s)) ++ Shadow7.leaveAdjustCore s := by
  have hfix0 : DeadScan.fix0M s (Shadow7.sbP s) =
      (ScanRowGordo.firstRows s (Shadow7.sbP s) ++ ScanRowGordo.cell s (Shadow7.sbP s)) ++
        (DeadScan.fix0M s (Shadow7.sbP s)).drop 50 := rfl
  simp only [before5Clean, preMid, rawTailClean, CRTBarrel.LeaveAdjustTrim.postPrefix_split]
  conv_lhs => rw [hfix0]
  simp only [List.append_assoc]

theorem clean_raw (j : Fin 26) (hi : j.val ≤ 24) (s : State) (suffix : List Gate)
    (raw : DeadJoin.RawValid s (DeadJoin.before5 (start j) ++ suffix))
    (zero1556 : s.basis 1556 = false) (zero1571 : s.basis 1571 = false) :
    DeadJoin.RawValid s (before5Clean (start j) ++ suffix) ∧
    (∀ m, run (GateMirror.forward (before5Clean (start j) ++ suffix)) m s =
      run (GateMirror.forward (DeadJoin.before5 (start j) ++ suffix)) m s) := by
  obtain ⟨valid, same, _⟩ := splice_before5 j hi s suffix raw zero1556 zero1571
  exact ⟨by simpa only [before5Clean, List.append_assoc] using valid,
    fun m => by simpa only [before5Clean, List.append_assoc] using same m⟩

theorem clean_prefix (j : Fin 26) (hi : j.val ≤ 24) (s : State)
    (raw : DeadJoin.RawValid s (DeadJoin.before5 (start j)))
    (zero1556 : s.basis 1556 = false) (zero1571 : s.basis 1571 = false) :
    DeadJoin.RawValid s (before5Clean (start j)) ∧
    run (GateMirror.forward (before5Clean (start j))) [] s =
      run (GateMirror.forward (DeadJoin.before5 (start j))) [] s := by
  obtain ⟨valid, same⟩ := clean_raw j hi s [] (by simpa only [List.append_nil] using raw) zero1556 zero1571
  exact ⟨by simpa only [List.append_nil] using valid, by simpa only [List.append_nil] using same []⟩

theorem tailShort_cut_noop : ∀ j : Fin 26, j.val ≤ 24 →
    let s := start j; let h := Shadow7.sbP s
    let p := (DeadScan.fix0M s h).drop 50 ++ leaveFix1 s h ++ (Shadow7.fix2P s h).take 29 ++ oldMid s h
    FlagLeave.cut (Shadow7.e0P s + 3) (Shadow7.e0P s + 4) 1559 2 p = p ∧
    FlagLeave.removed (Shadow7.e0P s + 3) (Shadow7.e0P s + 4) 1559 2 p = [] := by
  decide +kernel

theorem tailShort_split_mid (j : Fin 26) (hi : j.val ≤ 24) :
    CRTBarrel.LeaveAdjustTrim.tailPrefix (start j) =
      ((DeadScan.fix0M (start j) (Shadow7.sbP (start j))).drop 50 ++ leaveFix1 (start j) (Shadow7.sbP (start j)) ++
        (Shadow7.fix2P (start j) (Shadow7.sbP (start j))).take 29) ++
      (oldMid (start j) (Shadow7.sbP (start j)) ++
        (postMidCut (start j) ++ (DeadJoin.row0New (start j) ++ CRTBarrel.LeaveAdjustTrim.postPrefix (start j)))) := by
  obtain ⟨hc, hr⟩ := tailShort_cut_noop j hi
  unfold CRTBarrel.LeaveAdjustTrim.tailPrefix postMidCut
  dsimp only
  have h1 : (DeadScan.fix0M (start j) (Shadow7.sbP (start j))).drop 50 ++ leaveFix1 (start j) (Shadow7.sbP (start j)) ++
      Shadow7.fix2P (start j) (Shadow7.sbP (start j)) ++ leaveFix3 (start j) (Shadow7.sbP (start j)) ++
      leaveFix4 (start j) (Shadow7.sbP (start j)) ++ (Shadow7.fix5P (start j) (Shadow7.sbP (start j))).take 27 =
      (((DeadScan.fix0M (start j) (Shadow7.sbP (start j))).drop 50 ++ leaveFix1 (start j) (Shadow7.sbP (start j)) ++
        (Shadow7.fix2P (start j) (Shadow7.sbP (start j))).take 29) ++ oldMid (start j) (Shadow7.sbP (start j))) ++
        postMidRaw (start j) := by
    simp only [postMidRaw]
    conv_lhs => rw [fix2P_split]
    simp only [List.append_assoc]
  rw [h1, FlagLeave.cut_append, hc, hr]
  simp only [List.length_nil, Nat.sub_zero, List.append_assoc]

private theorem fwd_app (a b : List Gate) :
    GateMirror.forward (a ++ b) = GateMirror.forward a ++ GateMirror.forward b := List.map_append

private def rowHead (s : Nat) : List Gate :=
  let h := Shadow7.sbP s
  ScanRowGordo.firstRows s h ++
    (ScanRowGordo.shortCell s h ++
      ((DeadScan.fix0M s h).drop 50 ++ leaveFix1 s h ++ (Shadow7.fix2P s h).take 29))

private def rowEnd (s : Nat) : List Gate :=
  postMidCut s ++ (DeadJoin.row0New s ++
    (CRTBarrel.LeaveAdjustTrim.postPrefix s ++ CRTBarrel.leaveAdjustCoreTrim s))

private theorem oldRowSplit (j : Fin 26) (hi : j.val ≤ 24) :
    CRTBarrel.LeaveAdjustTrim.rowBefore (start j) =
      rowHead (start j) ++ (oldMid (start j) (Shadow7.sbP (start j)) ++ rowEnd (start j)) := by
  unfold CRTBarrel.LeaveAdjustTrim.rowBefore CRTBarrel.LeaveAdjustTrim.rowPrefix
  dsimp only
  rw [tailShort_split_mid j hi]
  simp only [rowHead, rowEnd, List.append_assoc]

private theorem newRowSplit (s : Nat) :
    before5RowClean s = rowHead s ++ (newMid s (Shadow7.sbP s) ++ rowEnd s) := by
  simp only [before5RowClean, rawTailClean, rowHead, rowEnd, List.append_assoc]

theorem before5RowClean_counts (j : Fin 26) (hi : j.val ≤ 24) :
    toffoliCount (GateMirror.forward (before5RowClean (start j))) + 1 =
      toffoliCount (GateMirror.forward (CRTBarrel.LeaveAdjustTrim.rowBefore (start j))) ∧
    toffoliCount (inverse (before5RowClean (start j))) + 2 =
      toffoliCount (inverse (CRTBarrel.LeaveAdjustTrim.rowBefore (start j))) ∧
    measurementCount (GateMirror.forward (before5RowClean (start j))) =
      measurementCount (GateMirror.forward (CRTBarrel.LeaveAdjustTrim.rowBefore (start j))) ∧
    measurementCount (inverse (before5RowClean (start j))) =
      measurementCount (inverse (CRTBarrel.LeaveAdjustTrim.rowBefore (start j))) + 1 ∧
    gateSlots (GateMirror.forward (before5RowClean (start j))) =
      gateSlots (GateMirror.forward (CRTBarrel.LeaveAdjustTrim.rowBefore (start j))) + 1 ∧
    gateSlots (inverse (before5RowClean (start j))) =
      gateSlots (inverse (CRTBarrel.LeaveAdjustTrim.rowBefore (start j))) + 2 := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := mid_counts (start j) (Shadow7.sbP (start j))
  rw [oldRowSplit j hi, newRowSplit]
  simp only [fwd_app, DeadJoin.inverse_append, toffoliCount_append, measurementCount_append, gateSlots_append]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem before5RowClean_proper (j : Fin 26) (hi : j.val ≤ 24)
    (old : ∀ g ∈ CRTBarrel.LeaveAdjustTrim.rowBefore (start j), proper g = true) :
    ∀ g ∈ before5RowClean (start j), proper g = true := by
  have keep := List.all_eq_true.mpr old
  rw [oldRowSplit j hi] at keep
  simp only [List.all_append, Bool.and_eq_true] at keep
  apply List.all_eq_true.mp
  rw [newRowSplit]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨keep.1, newMid_proper j hi, keep.2.2⟩

theorem before5RowClean_allW {P : Wire → Prop} (j : Fin 26) (hi : j.val ≤ 24)
    (covered : AllW P (CRTBarrel.LeaveAdjustTrim.rowBefore (start j))) :
    AllW P (before5RowClean (start j)) := by
  rw [oldRowSplit j hi, allW_append_iff, allW_append_iff] at covered
  rw [newRowSplit, allW_append_iff, allW_append_iff]
  refine ⟨covered.1, ?_, covered.2.2⟩
  have hold := covered.2.1
  let s := start j; let h := Shadow7.sbP s
  have p1570 : P 1570 := hold (.cx 1570 1556) (by simp [oldMid]) 1570 (by simp [Gate.wires])
  have p1556 : P 1556 := hold (.cx 1570 1556) (by simp [oldMid]) 1556 (by simp [Gate.wires])
  have p1578 : P (h + 1578) := hold (.ccx (h + 1578) 1570 1556) (by simp [oldMid, s, h]) (h + 1578) (by simp [Gate.wires])
  have p1577 : P (h + 1577) := hold (.make (h + 1577) (OB5.sig (s + 14) (s + 1044)) 1571) (by simp [oldMid, s, h]) (h + 1577) (by simp [Gate.wires])
  have psig : P (OB5.sig (s + 14) (s + 1044)) := hold (.make (h + 1577) (OB5.sig (s + 14) (s + 1044)) 1571) (by simp [oldMid, s, h]) (OB5.sig (s + 14) (s + 1044)) (by simp [Gate.wires])
  have p1571 : P 1571 := hold (.make (h + 1577) (OB5.sig (s + 14) (s + 1044)) 1571) (by simp [oldMid, s, h]) 1571 (by simp [Gate.wires])
  intro g hg q hq
  simp only [newMid, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false] at hq
  · rcases hq with rfl | rfl | rfl <;> assumption
  · rcases hq with rfl | rfl <;> assumption
  · rcases hq with rfl | rfl | rfl <;> assumption
  · rcases hq with rfl | rfl <;> assumption
  · rcases hq with rfl | rfl | rfl <;> assumption
  · rcases hq with rfl | rfl <;> assumption
  · rcases hq with rfl; assumption

end ECDSAAdd.Entrant.StairPacket.Clean1556
end



-- ==== begin SplitLeafSquare (folded into CRT to keep 18 modules; credited to dadon 568bda28) ====

/-! # Split 65-bit Karatsuba leaves for the concrete square -/

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic
namespace ECDSAAdd.Entrant.SplitLeafSquare
open Arithmetic.CuccaroStreamedSquareWideLayout ControlledPointLayout
  StairSquareContract StairSquareAssembly StairSquareHolesCore StairSquareDirectFold
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ## Common wire definitions and allowed-site table -/

-- assemble.py: dropped ECDSAAdd.Entrant.SplitLeafSquare.hs
/-! ## Clean-sum diagonal leaf wrappers (`makeC` / `clearC`) -/

section CleanDiag
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount Challenge.gateSlots GatePhysical












end CleanDiag

/-! ## Split-65 Karatsuba core (`R` + `R8` + three clean-sum diagonal leaves) -/

/-- Configuration of one 128- or 129-bit split Karatsuba leaf with `R8.z` reusing `R.S.take 62`. -/
structure SplitCfg where
  n : Nat
  src : List Wire
  dst : List Wire
  workT : List Wire
  zReal4 : List Wire
  zpad : Wire
  zdst0 : Wire
  zdst1 : Wire
  carry : List Wire
  T1 : List Wire
  T2 : List Wire
  T5 : List Wire

namespace SplitCfg
variable (c : SplitCfg)

def bank : List Wire := K0.inputBank.take c.n
def S : List Wire := ((LowZero18LowK.ktmp K0).take 66).take (c.n - 63)
def T : List Wire := (E0.take 132).take (2 * (c.n - 63))

def R : KRegs :=
  { h := 64, bank := c.bank, dst := c.dst, S := c.S, T := c.T,
    z := c.zReal4 ++ List.range' 20000 58, pad := K0.leafPad, carry := c.carry, cin := K0.core.cin }

def R8 : KRegs :=
  { h := 64, bank := c.bank, dst := c.dst, S := List.range' 20100 (c.n - 63), T := c.T,
    z := c.S.take 62, pad := K0.leafPad, carry := c.carry, cin := K0.core.cin }

def qCarry : List Wire := c.carry.take 100
def qZ30 : List Wire := (c.carry.drop 100).take 30
def qZ31 : List Wire := (c.carry.drop 100).take 31
def qS33 : List Wire := (c.carry.drop 131).take 33
def qS34 : List Wire := (c.carry.drop 131).take 34

def Q1 : KRegs :=
  { h := 32, bank := c.R.lo, dst := c.R.dlo, S := c.qS33, T := c.T1,
    z := c.qZ30, pad := K0.leafPad, carry := c.qCarry, cin := K0.core.cin }

def Q2 : KRegs :=
  if c.n = 128 then
    { h := 32, bank := c.R.hi, dst := c.R.dhi, S := c.qS33, T := c.T2,
      z := c.qZ30, pad := K0.leafPad, carry := c.qCarry, cin := K0.core.cin }
  else
    { h := 33, bank := c.R.hi ++ [c.zpad], dst := c.R.dhi ++ [c.zdst0, c.zdst1], S := c.qS34, T := c.T2,
      z := c.qZ31, pad := K0.leafPad, carry := c.qCarry, cin := K0.core.cin }

def Q5 : KRegs :=
  if c.n = 128 then
    { h := 33, bank := c.S ++ [c.zpad], dst := c.T ++ [c.zdst0, c.zdst1], S := c.qS34, T := c.T5,
      z := c.qZ31, pad := K0.leafPad, carry := c.qCarry, cin := K0.core.cin }
  else
    { h := 33, bank := c.S, dst := c.T, S := c.qS34, T := c.T5,
      z := c.qZ31, pad := K0.leafPad, carry := c.qCarry, cin := K0.core.cin }




def make : Program :=
  LowZero18Diagonal.makeC c.Q1 ++ LowZero18Diagonal.makeC c.Q2 ++ c.R.smk ++
    LowZero18Diagonal.makeC c.Q5 ++ c.R.m6h ++ c.R.m7k ++ c.R.scl1591 ++ c.R8.m8z

def clear : Program :=
  c.R8.c8z ++ c.R.smkT ++ c.R.c7t ++ c.R.c6h ++
    LowZero18Diagonal.clearC c.Q5 ++ c.R.scl1591 ++
    LowZero18Diagonal.clearC c.Q2 ++ LowZero18Diagonal.clearC c.Q1

end SplitCfg

/-! ### Concrete configurations for Branches A, B, and C -/





/-! ### Fast `K4DQ.LBF` / `E0F` / literal mirrors for kernel evaluation -/
















/-! ### Generic support, physicality, correctness, and counts for any valid `SplitCfg` -/

section SplitCore
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount Challenge.gateSlots GatePhysical























end SplitCore

/-! ### Slot bounds for the concrete split Karatsuba kernels -/

section SplitSlots
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires






end SplitSlots

/-! ## Direct-fold renaming helper (moves `workT` onto `K0.core.pad.take workT.length`) -/

section FoldMove
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount Challenge.gateSlots GatePhysical directFoldQTq



end FoldMove

/-! ## Branch A body (`keepA` = 33 carries, avoids `workTA` and `hs`) -/

section BodyA
open ReorderedBPrefixResearch InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop ControlledBorrowResearch
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount Challenge.gateSlots GatePhysical directFoldQTq






























end BodyA

/-! ## Branch B body (`keepB` = 19 carries, `efSwapB` = 20 swaps, avoids `workTB`, `hs`, `normFlag`) -/

section BodyB
open ControlLoan1589BFFold ReorderedBPrefixResearch InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop ControlledBorrowResearch
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount Challenge.gateSlots GatePhysical LocalRebuild.improved directFoldQTq ControlLoan1589BFFold.eAddLo ControlLoan1589BFFold.eSubK ParkCarryDevelop.program ParkCarry10Develop.rebuild



































end BodyB

/-! ## Branch C body (`keepC` = 27 carries, avoids `workTC` and `hs`) -/

section BodyC
open InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop ControlledBorrowResearch
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount Challenge.gateSlots GatePhysical directFoldQTq





























end BodyC

/-! ## Branch wrappers (`brC`, `brB`, `brA`) and top-level assembly -/

section Branches
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount Challenge.gateSlots GatePhysical LocalRebuild.improved directFoldQTq












/-! ### Zero-bit proofs for parked hosts and swap hosts after `make` -/





/-! ### Branch equivalences (`brC`, `brB`, `brA`) and `coreOK` -/














/-! ### Exact Toffoli, measurement, and gate-slot counts -/









/-! ### Physicality, wire support, and hole avoidance -/






















end Branches

end ECDSAAdd.Entrant.SplitLeafSquare
end

-- ==== end SplitLeafSquare ====

-- ==== begin MixedBase (V3-fold: 36 declarations moved verbatim from MainP1 / OddField) ====
-- MixedBase (VAST3 split of MainP1): declarations the Mixed20* modules need, moved verbatim

section
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Entrant.StairPacket.FredCut
open ECDSAAdd ECDSAAdd.Arithmetic
theorem range_split2 (k : Nat) : List.range (k+2) = List.range k ++ [k, k+1] := by
  rw [List.range_succ, List.range_succ, List.append_assoc]; rfl

end ECDSAAdd.Entrant.StairPacket.FredCut
end

section
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Entrant.StairPacket.FredCut
open ECDSAAdd ECDSAAdd.Arithmetic
/-- The leave's low close ends with the two controlled swaps of its last two rows. -/
theorem lowClose_split (s : Nat) (hL : 2 ≤ Shadow7.lowsP s) :
    ∃ V, Shadow7.leaveLowClose s = V ++
      (Partial.cswapG (s+30) (Shadow7.b0P s - 1 + (Shadow7.lowsP s - 2)) (Shadow7.a0P s - 1 + (Shadow7.lowsP s - 2)) ++
       Partial.cswapG (s+30) (Shadow7.b0P s - 1 + (Shadow7.lowsP s - 1)) (Shadow7.a0P s - 1 + (Shadow7.lowsP s - 1))) := by
  have hr : List.range (Shadow7.lowsP s) = List.range (Shadow7.lowsP s - 2) ++ [Shadow7.lowsP s - 2, Shadow7.lowsP s - 1] := by
    have e := range_split2 (Shadow7.lowsP s - 2)
    rwa [show Shadow7.lowsP s - 2 + 2 = Shadow7.lowsP s by omega, show Shadow7.lowsP s - 2 + 1 = Shadow7.lowsP s - 1 by omega] at e
  refine ⟨Partial.xsG ((List.range 15).map (s+16+·)) ++
      (List.range (Shadow7.lowsP s)).map (fun i => GateMirror.Gate.cx (Shadow7.e0P s + 5) (Shadow7.b0P s - 1 + i)) ++
      (List.range (Shadow7.lowsP s - 2)).flatMap
        (fun i => Partial.cswapG (s+30) (Shadow7.b0P s - 1 + i) (Shadow7.a0P s - 1 + i)), ?_⟩
  unfold Shadow7.leaveLowClose
  simp only []
  rw [hr, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

end ECDSAAdd.Entrant.StairPacket.FredCut
end

section
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Entrant.StairPacket.FredCut
open ECDSAAdd ECDSAAdd.Arithmetic
theorem suffix_after (s : Nat) :
    (Shadow7.leaveLowClose s ++ Shadow7.leaveClose s) <:+ CRTBarrel.afterPart s := by
  unfold CRTBarrel.afterPart DeadJoin.after7S DeadJoin.afterPost7S DeadJoin.lowEnd7
  simp only [List.append_assoc, List.cons_append]
  repeat (first
    | (with_reducible exact List.suffix_refl _)
    | refine List.IsSuffix.trans ?_ (List.suffix_append _ _)
    | refine List.IsSuffix.trans ?_ (List.suffix_cons _ _))

end ECDSAAdd.Entrant.StairPacket.FredCut
end

section
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Entrant.StairPacket.FredCut
open ECDSAAdd ECDSAAdd.Arithmetic
/-- The window leave (CRT barrel leave) as prefix ++ (two controlled swaps ++ leaveClose). -/
theorem leave_shape (k : Fin 26) (hk : k.val ≤ 24) (hL : 2 ≤ Shadow7.lowsP (start k)) :
    ∃ X, CRTBarrel.params.leave k = X ++ (GateMirror.forward
      (Partial.cswapG (start k + 30) (Shadow7.b0P (start k) - 1 + (Shadow7.lowsP (start k) - 2))
          (Shadow7.a0P (start k) - 1 + (Shadow7.lowsP (start k) - 2)) ++
        Partial.cswapG (start k + 30) (Shadow7.b0P (start k) - 1 + (Shadow7.lowsP (start k) - 1))
          (Shadow7.a0P (start k) - 1 + (Shadow7.lowsP (start k) - 1))) ++
      GateMirror.forward (Shadow7.leaveClose (start k))) := by
  obtain ⟨Z, hZ⟩ := suffix_after (start k)
  obtain ⟨V, hV⟩ := lowClose_split (start k) hL
  refine ⟨GateMirror.forward (CRTBarrel.before (start k)) ++ CRTBarrel.barrel (start k) false ++
    GateMirror.forward Z ++ GateMirror.forward V, ?_⟩
  show CRTBarrel.leave k = _
  unfold CRTBarrel.leave
  simp only [if_pos hk]
  rw [← hZ, hV]
  simp only [GateMirror.forward, List.map_append, List.append_assoc]


end ECDSAAdd.Entrant.StairPacket.FredCut
end

section
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Entrant.StairPacket.FredCut
open ECDSAAdd ECDSAAdd.Arithmetic
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
/-- Ends of the reverse walk use the inverse window pieces. -/
theorem inv_app (a b : List GateMirror.Gate) : GateMirror.inverse (a ++ b) = GateMirror.inverse b ++ GateMirror.inverse a := by
  simp only [GateMirror.inverse, List.map_append, List.reverse_append]

end ECDSAAdd.Entrant.StairPacket.FredCut
end

section
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Entrant.StairPacket.FredCut
open ECDSAAdd ECDSAAdd.Arithmetic
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
/-- The reverse leave: inverse leaveClose, then the swapped block, then the rest. -/
def Dblk (s : Nat) : Program := GateMirror.inverse
  (Partial.cswapG (s+30) (Shadow7.b0P s - 1 + (Shadow7.lowsP s - 2)) (Shadow7.a0P s - 1 + (Shadow7.lowsP s - 2)) ++
   Partial.cswapG (s+30) (Shadow7.b0P s - 1 + (Shadow7.lowsP s - 1)) (Shadow7.a0P s - 1 + (Shadow7.lowsP s - 1)))

end ECDSAAdd.Entrant.StairPacket.FredCut
end

section
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Entrant.StairPacket.FredCut
open ECDSAAdd ECDSAAdd.Arithmetic
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
theorem unleave_shape (k : Fin 26) (hk : k.val ≤ 24) (hL : 2 ≤ Shadow7.lowsP (start k)) :
    ∃ R, CRTBarrel.params.leaveInv k = GateMirror.inverse (Shadow7.leaveClose (start k)) ++ (Dblk (start k) ++ R) := by
  obtain ⟨Z, hZ⟩ := suffix_after (start k)
  obtain ⟨V, hV⟩ := lowClose_split (start k) hL
  refine ⟨GateMirror.inverse V ++ GateMirror.inverse Z ++ CRTBarrel.barrel (start k) true ++
    GateMirror.inverse (CRTBarrel.before (start k)), ?_⟩
  show CRTBarrel.unleave k = _
  unfold CRTBarrel.unleave
  simp only [if_pos hk]
  rw [← hZ, hV]
  simp only [Dblk, inv_app, List.append_assoc]

end ECDSAAdd.Entrant.StairPacket.FredCut
end




-- MixedBase (VAST3 split of MainP1): declarations the Mixed20* modules need, moved verbatim

section
namespace ECDSAAdd.Entrant.StairPacket.CRTWindow
open Arithmetic MappedCompressed WindowFold Baselines Challenge GateMirror Partial WindowParams
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem split_ops (s : Nat) :
    Shadow7.leaveMoveOps s = CRTBarrel.beforeReference s ++ (Shadow7.leaveBarrel s ++ CRTBarrel.afterReference s) := by
  simp only [Shadow7.leaveMoveOps, CRTBarrel.beforeReference, CRTBarrel.afterReference, List.append_assoc]

end ECDSAAdd.Entrant.StairPacket.CRTWindow
end

section
namespace ECDSAAdd.Entrant.StairPacket.CRTWindow
open Arithmetic MappedCompressed WindowFold Baselines Challenge GateMirror Partial WindowParams
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem forward_append (a b : List Gate) :
    GateMirror.forward (a ++ b) = GateMirror.forward a ++ GateMirror.forward b := by
  simp only [GateMirror.forward, List.map_append]

end ECDSAAdd.Entrant.StairPacket.CRTWindow
end

section
namespace ECDSAAdd.Entrant.StairPacket.CRTWindow
open Arithmetic MappedCompressed WindowFold Baselines Challenge GateMirror Partial WindowParams
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem inverse_append (a b : List Gate) : inverse (a ++ b) = inverse b ++ inverse a := by
  simp only [inverse, List.map_append, List.reverse_append]

end ECDSAAdd.Entrant.StairPacket.CRTWindow
end

section
namespace ECDSAAdd.Entrant.StairPacket.CRTWindow
open Arithmetic MappedCompressed WindowFold Baselines Challenge GateMirror Partial WindowParams
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem parts_counts (j : Fin 26) (h0 : 0 ≤ j.val) (h1 : j.val ≤ 24) :
    toffoliCount (GateMirror.forward (CRTBarrel.before (start j))) +
      toffoliCount (GateMirror.forward (CRTBarrel.afterPart (start j))) =
      CRTBarrel.adjustWidth (start j) + Shadow7.liveW (start j) + 3*Shadow7.lowsP (start j) + 94 ∧
    toffoliCount (inverse (CRTBarrel.afterPart (start j))) + toffoliCount (inverse (CRTBarrel.before (start j))) =
      CRTBarrel.adjustWidth (start j) + Shadow7.liveW (start j) + 2*Shadow7.lowsP (start j) + 124 ∧
    measurementCount (GateMirror.forward (CRTBarrel.before (start j))) +
      measurementCount (GateMirror.forward (CRTBarrel.afterPart (start j))) =
      CRTBarrel.adjustWidth (start j) + Shadow7.liveW (start j) + Shadow7.lowsP (start j) + 86 ∧
    measurementCount (inverse (CRTBarrel.afterPart (start j))) +
      measurementCount (inverse (CRTBarrel.before (start j))) =
      CRTBarrel.adjustWidth (start j) + Shadow7.liveW (start j) + 2*Shadow7.lowsP (start j) + 56 ∧
    gateSlots (GateMirror.forward (CRTBarrel.before (start j))) +
      gateSlots (GateMirror.forward (CRTBarrel.afterPart (start j))) =
      6 * CRTBarrel.adjustWidth (start j) + 5*Shadow7.liveW (start j) + 10*Shadow7.lowsP (start j) + 641 + 3*Shadow7.wpP (start j + 15) ∧
    gateSlots (inverse (CRTBarrel.afterPart (start j))) + gateSlots (inverse (CRTBarrel.before (start j))) =
      6 * CRTBarrel.adjustWidth (start j) + 5*Shadow7.liveW (start j) + 11*Shadow7.lowsP (start j) + 611 + 3*Shadow7.wpP (start j + 15) := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := ScanRowGordo.before5Row_counts j (by omega)
  obtain ⟨a1,a2,a3,a4,a5,a6⟩ := CRTBarrel.LeaveAdjustTrim.row_before_deltas j h1
  obtain ⟨cl1, cl2, cl3, cl4, cl5, cl6⟩ := Clean1556.before5RowClean_counts j h1
  have widths : ∀ k : Fin 26, k.val ≤ 24 →
      CRTBarrel.adjustWidth (start k) + (if CRTBarrel.trimAdjust (start k) then 1 else 0) = Shadow7.wpP (start k) ∧
      6 * CRTBarrel.adjustWidth (start k) + (if CRTBarrel.trimAdjust (start k) then 6 else 0) = 6 * Shadow7.wpP (start k) := by
    decide +kernel
  obtain ⟨aw,awS⟩ := widths j h1
  dsimp only [CRTBarrel.before, CRTBarrel.afterPart] at *
  obtain ⟨t1, t2, m1, m2, s1, s2⟩ := Shadow7.leaveMove_counts j (by omega) (by omega)
  obtain ⟨b1, b2, c1, c2, d1, d2⟩ := (Shadow7.counts_leaveBarrel (start j)).programs
  rw [Shadow7.leaveMoveP, split_ops, forward_append, forward_append] at t1 m1 s1
  rw [Shadow7.leaveMoveInvP, split_ops, inverse_append, inverse_append] at t2 m2 s2
  simp only [toffoliCount_append, measurementCount_append, gateSlots_append] at t1 t2 m1 m2 s1 s2
  obtain ⟨f1,f2,g1,g2,h1,h2⟩ := DeadJoin.all_local_deltas57 j (by omega)
  obtain ⟨k1,k2,k3,k4,k5,k6⟩ := DeadJoin.after7K_counts j (by omega)
  obtain ⟨q1,q2,q3,q4,q5,q6⟩ := DeadJoin.after7S_counts j (by omega)
  have afterEq : DeadJoin.afterReference (start j) = CRTBarrel.afterReference (start j) := by rfl
  rw [afterEq] at f1 f2 g1 g2 h1 h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear * - j t1 b1 f1 r1 k1 q1 a1 cl1 aw
    omega
  · clear * - j t2 b2 f2 r2 k2 q2 a2 cl2 aw
    omega
  · clear * - j m1 c1 g1 r3 k3 q3 a3 cl3 aw
    omega
  · clear * - j m2 c2 g2 r4 k4 q4 a4 cl4 aw
    omega
  · clear * - j s1 d1 h1 r5 k5 q5 a5 cl5 awS
    omega
  · clear * - j s2 d2 h2 r6 k6 q6 a6 cl6 awS
    omega

end ECDSAAdd.Entrant.StairPacket.CRTWindow
end

section
namespace ECDSAAdd.Entrant.StairPacket.CRTWindow
open Arithmetic MappedCompressed WindowFold Baselines Challenge GateMirror Partial WindowParams
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
/-- The rebuilt leave and its mirror: the Shadow7 counts with the barrel stage replaced by the CRT barrel. -/
theorem leave_metrics (j : Fin 26) (h0 : 0 ≤ j.val) (h1 : j.val ≤ 24) :
    toffoliCount (CRTBarrel.leave j) =
      CRTBarrel.adjustWidth (start j) + Shadow7.liveW (start j) + 3*Shadow7.lowsP (start j) + 94 + CRTBarrel.barrelT (start j) false ∧
    toffoliCount (CRTBarrel.unleave j) =
      CRTBarrel.adjustWidth (start j) + Shadow7.liveW (start j) + 2*Shadow7.lowsP (start j) + 124 + CRTBarrel.barrelT (start j) true ∧
    measurementCount (CRTBarrel.leave j) =
      CRTBarrel.adjustWidth (start j) + Shadow7.liveW (start j) + Shadow7.lowsP (start j) + 86 + CRTBarrel.barrelM (start j) false ∧
    measurementCount (CRTBarrel.unleave j) =
      CRTBarrel.adjustWidth (start j) + Shadow7.liveW (start j) + 2*Shadow7.lowsP (start j) + 56 + CRTBarrel.barrelM (start j) true ∧
    gateSlots (CRTBarrel.leave j) = 6 * CRTBarrel.adjustWidth (start j) + 5*Shadow7.liveW (start j) + 10*Shadow7.lowsP (start j) + 641 +
      3*Shadow7.wpP (start j + 15) + CRTBarrel.barrelSlots (start j) false ∧
    gateSlots (CRTBarrel.unleave j) = 6 * CRTBarrel.adjustWidth (start j) + 5*Shadow7.liveW (start j) + 11*Shadow7.lowsP (start j) + 611 +
      3*Shadow7.wpP (start j + 15) + CRTBarrel.barrelSlots (start j) true := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := parts_counts j h0 h1
  obtain ⟨f1, f2, f3⟩ := CRTBarrel.barrel_metrics j h0 h1 false
  obtain ⟨g1, g2, g3⟩ := CRTBarrel.barrel_metrics j h0 h1 true
  simp only [CRTBarrel.leave, CRTBarrel.unleave, h1, ↓reduceIte, toffoliCount_append,
    measurementCount_append, gateSlots_append]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end ECDSAAdd.Entrant.StairPacket.CRTWindow
end

section
namespace ECDSAAdd.Entrant.StairPacket.CRTWindow
open Arithmetic MappedCompressed WindowFold Baselines Challenge GateMirror Partial WindowParams
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem barrel_box (j : Fin 26) (h0 : 0 ≤ j.val) (h1 : j.val ≤ 24) (mir : Bool) :
    ∀ q ∈ wires (CRTBarrel.barrel (start j) mir), leaveBox (start j) q := by
  obtain ⟨w1, w2⟩ := start_win7 j (Nat.zero_le _) (by omega)
  intro q hq
  rcases CRTBarrel.barrel_wires j h0 h1 mir q hq with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩ | ht
  · have bc := Shadow7.bank_cases w1 (by omega) hi
    have r := Shadow7.rail_win w1 (by omega)
    unfold leaveBox; ((try unfold Wire at *); omega)
  · have pc := Shadow7.pool_cases (i := 17+k) w1 (by omega)
    unfold leaveBox; ((try unfold Wire at *); omega)
  · have t : ∀ q ∈ tagsP, 1556 ≤ q ∧ q ≤ 1576 := by decide
    have := t q ht; unfold leaveBox; ((try unfold Wire at *); omega)

end ECDSAAdd.Entrant.StairPacket.CRTWindow
end

section
namespace ECDSAAdd.Entrant.StairPacket.CRTWindow
open Arithmetic MappedCompressed WindowFold Baselines Challenge GateMirror Partial WindowParams
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem parts_box (j : Fin 26) (h0 : 0 ≤ j.val) (h1 : j.val ≤ 24) :
    AllW (leaveBox (start j)) (CRTBarrel.before (start j)) ∧ AllW (leaveBox (start j)) (CRTBarrel.afterPart (start j)) := by
  have a := Shadow7.allW_leaveMove (start j) (Shadow7.leaveOps_box j (by omega) (by omega))
  rw [split_ops, allW_append_iff, allW_append_iff] at a
  exact ⟨Clean1556.before5RowClean_allW j h1 (CRTBarrel.LeaveAdjustTrim.row_allW j h1 (DeadJoin.before5_allW j h1 (show AllW _ (DeadJoin.beforeAll (start j)) from FlagLeave.cut_allW (Shadow7.e0P (start j)+3) (Shadow7.e0P (start j)+4) 1559 2 (DeadJoin.beforeScan (start j)) (DeadJoin.before_scan_allW _ a.1)))),
    DeadJoin.after7S_allW j h1 (show AllW _ (DeadJoin.afterAll (start j)) from FlagLeave.cut_allW (Shadow7.e0P (start j)+3) (Shadow7.e0P (start j)+4) 1559 1 (DeadJoin.afterShort (start j)) (DeadJoin.after_short_allW j h1 a.2.2))⟩

end ECDSAAdd.Entrant.StairPacket.CRTWindow
end

section
namespace ECDSAAdd.Entrant.StairPacket.CRTWindow
open Arithmetic MappedCompressed WindowFold Baselines Challenge GateMirror Partial WindowParams
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem leave_eq (j : Fin 26) (h0 : 0 ≤ j.val) (h1 : j.val ≤ 24) :
    CRTBarrel.leave j = GateMirror.forward (CRTBarrel.before (start j)) ++ CRTBarrel.barrel (start j) false ++
      GateMirror.forward (CRTBarrel.afterPart (start j)) ∧
    CRTBarrel.unleave j = inverse (CRTBarrel.afterPart (start j)) ++ CRTBarrel.barrel (start j) true ++
      inverse (CRTBarrel.before (start j)) := by
  simp only [CRTBarrel.leave, CRTBarrel.unleave, h1, ↓reduceIte, and_self]

end ECDSAAdd.Entrant.StairPacket.CRTWindow
end

section
namespace ECDSAAdd.Entrant.StairPacket.CRTWindow
open Arithmetic MappedCompressed WindowFold Baselines Challenge GateMirror Partial WindowParams
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
/-- `WindowCovered.leaveBox_dom` through block 22 (start 405), as `WindowCovered7.leaveBox_dom405`. -/
theorem cov_of_box {P : Program} {s : Nat} (lo : 45 ≤ s) (hi : s ≤ 405) (h : ∀ q ∈ wires P, leaveBox s q) :
    WindowCovered.CoveredW P := by
  intro q hq
  have b := h q hq
  rw [WindowCovered.dom_iff]; unfold leaveBox at b; omega

end ECDSAAdd.Entrant.StairPacket.CRTWindow
end

section
namespace ECDSAAdd.Entrant.StairPacket.CRTWindow
open Arithmetic MappedCompressed WindowFold Baselines Challenge GateMirror Partial WindowParams
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem leave_cov (j : Fin 26) (h0 : 0 ≤ j.val) (h1 : j.val ≤ 24) :
    WindowCovered.CoveredW (CRTBarrel.leave j) ∧ WindowCovered.CoveredW (CRTBarrel.unleave j) := by
  obtain ⟨pb, pa⟩ := parts_box j h0 h1
  obtain ⟨bf, bi⟩ := allW_programs pb
  obtain ⟨af, ai⟩ := allW_programs pa
  obtain ⟨w1, w2⟩ := start_win7 j (Nat.zero_le _) (by omega)
  have cbf := cov_of_box w1 (by omega) bf
  have caf := cov_of_box w1 (by omega) af
  have cbi := cov_of_box w1 (by omega) bi
  have cai := cov_of_box w1 (by omega) ai
  have cb0 := cov_of_box w1 (by omega) (barrel_box j h0 h1 false)
  have cb1 := cov_of_box w1 (by omega) (barrel_box j h0 h1 true)
  rw [(leave_eq j h0 h1).1, (leave_eq j h0 h1).2]
  exact ⟨WindowCovered.appW (WindowCovered.appW cbf cb0) caf, WindowCovered.appW (WindowCovered.appW cai cb1) cbi⟩

end ECDSAAdd.Entrant.StairPacket.CRTWindow
end

section
namespace ECDSAAdd.Entrant.StairPacket.LeaveJ7
open Arithmetic Partial GateMirror HighBankJoin HighBankReassemble SkywalkNat IntegerHigh Shadow HighBankSum LeaveSelector
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
attribute [local irreducible] run SkywalkNat.step
theorem dest_forward (gs : List Gate) : (GateMirror.forward gs).map LeaveReadoutFrame.destination = gs.map target := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [GateMirror.forward, List.map_cons] at ih ⊢
    rw [ih]; cases g <;> rfl

end ECDSAAdd.Entrant.StairPacket.LeaveJ7
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
namespace ECDSAAdd.Entrant.StairPacket.CRTBarrel.LeaveSplice
open GateMirror Partial
structure Valid (s : State) (gs : List Gate) : Prop where
  physical : ∀ g ∈ gs, proper g = true
  prepared : Prepared s gs
  ready : Ready s gs

end ECDSAAdd.Entrant.StairPacket.CRTBarrel.LeaveSplice
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
namespace ECDSAAdd.Entrant.StairPacket.CRTBarrel.LeaveSplice
open GateMirror Partial
theorem Valid.tail {s : State} {g : Gate} {gs : List Gate} (v : Valid s (g::gs)) :
    Valid (transition g s) gs :=
  ⟨fun x hx => v.physical x (List.mem_cons_of_mem _ hx),v.prepared.2,v.ready.2⟩

end ECDSAAdd.Entrant.StairPacket.CRTBarrel.LeaveSplice
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
namespace ECDSAAdd.Entrant.StairPacket.CRTBarrel.LeaveSplice
open GateMirror Partial
theorem Valid.default_run {s : State} {gs : List Gate} (v : Valid s gs) (m : List Bool) :
    run (GateMirror.forward gs) m s = run (GateMirror.forward gs) [] s := by
  induction gs generalizing s m with
  | nil => rfl
  | cons g gs ih =>
    change run ([front g] ++ GateMirror.forward gs) m s = run ([front g] ++ GateMirror.forward gs) [] s
    simp only [run_append,run_take,List.drop_nil]
    rw [head_default g s v.prepared.1 (v.physical _ (List.mem_cons_self ..))]
    exact ih v.tail _

end ECDSAAdd.Entrant.StairPacket.CRTBarrel.LeaveSplice
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
namespace ECDSAAdd.Entrant.StairPacket.CRTBarrel.LeaveSplice
open GateMirror Partial
theorem Valid.parts {s : State} {a b : List Gate} (ok : Valid s (a++b)) :
    Valid s a ∧ Valid (run (GateMirror.forward a) [] s) b := by
  induction a generalizing s with
  | nil => exact ⟨⟨by simp,trivial,trivial⟩,ok⟩
  | cons g gs ih =>
    obtain ⟨left,right⟩ := ih ok.tail
    refine ⟨⟨fun x hx => ok.physical x (List.mem_append_left _ hx),⟨ok.prepared.1,left.prepared⟩,⟨ok.ready.1,left.ready⟩⟩,?_⟩
    change Valid (run ([front g]++GateMirror.forward gs) [] s) b
    simpa only [run_append,run_take,List.drop_nil] using right

end ECDSAAdd.Entrant.StairPacket.CRTBarrel.LeaveSplice
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
namespace ECDSAAdd.Entrant.StairPacket.CRTBarrel.LeaveSplice
open GateMirror Partial
theorem Valid.undo_run {s : State} {a : List Gate} (v : Valid s a) (m n : List Bool) :
    run (GateMirror.inverse a) n (run (GateMirror.forward a) m s) = s := invert a s v.physical v.prepared v.ready m n

end ECDSAAdd.Entrant.StairPacket.CRTBarrel.LeaveSplice
end

section
section
namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket SkywalkRails EnterProof Partial
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024
attribute [local irreducible] run Shadow7.onRails Shadow7.unrouted
namespace NativeJ7
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
theorem backward_sub : wires EnterProof17.backward ⊆ Finset.range 13 := by decide +kernel
end NativeJ7
end ECDSAAdd.Entrant.StairPacket
end
end

section
section
namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket SkywalkRails EnterProof Partial
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024
attribute [local irreducible] run Shadow7.onRails Shadow7.unrouted
namespace NativeJ7
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
theorem enterInvCover (j : Fin 26) : wires (Shadow7.enterInvP j) ⊆ (EnterJ7.ports j).toFinset := by
  rw [EnterJ7.emittedInv j,renameProgram_support]
  intro q hq
  obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hq
  have lt:w<(EnterJ7.ports j).length:=Finset.mem_range.mp (backward_sub hw)
  rw [List.mem_toFinset,EnterJ7.map,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt,Option.getD_some]
  exact List.getElem_mem lt

end NativeJ7
end ECDSAAdd.Entrant.StairPacket
end
end

section
section
namespace ECDSAAdd.Entrant.StairPacket.WindowCovered7
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.MappedCompressed ECDSAAdd.Entrant.StairPacket.Partial ECDSAAdd.Entrant.StairPacket.WindowFold ECDSAAdd.Entrant.StairPacket.GateMirror ECDSAAdd.Entrant.StairPacket.WindowCovered
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] Shadow7.enterP Shadow7.enterInvP Shadow7.leaveP Shadow7.leaveMoveP Shadow7.leaveMoveInvP Shadow7.archiveLoadP Shadow7.archiveRestoreP Shadow7.portalP Shadow7.portalInvP Shadow7.parkP Shadow7.parkInvP Shadow7.exitLoadP Shadow7.exitRestoreP
/-- Routed ports of block `j` (dadon's `PartialSites.portsPass` decides, generic). -/
theorem ports_dom {j : Fin 26} (h0 : 0 ≤ j.val) (h1 : j.val ≤ 24) {a q : Nat} (ha : a < 15)
    (hq : q∈(IntegerPacket.ports (Shadow7.shape j) a).wires) : domainW (net j a q) = true := by
  have hj := j.isLt
  simp only [IntegerPacket.ports,Shadow7.shape,Shadow7.smallBits,Shadow7.sbP,start,SkywalkIntegerLayout.wires,SkywalkIntegerLayout.ah,
    SkywalkIntegerLayout.bh,List.mem_append,List.mem_cons,List.mem_range'_1,List.not_mem_nil,or_false] at hq
  rw [dom_iff]
  unfold net OB5.sig start
  split
  all_goals
    repeat' first | cases_type And | cases_type Or
    all_goals try simp only [Wire] at *
    all_goals omega

end ECDSAAdd.Entrant.StairPacket.WindowCovered7
end
end

section
section
namespace ECDSAAdd.Entrant.StairPacket.WindowPhysicalW7
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.MappedCompressed ECDSAAdd.Entrant.StairPacket.Partial ECDSAAdd.Entrant.StairPacket.WindowFold ECDSAAdd.Entrant.StairPacket.GateMirror ECDSAAdd.Entrant.StairArchiveGates ECDSAAdd.Entrant.StairPacket.WindowPhysicalW
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] ReducedWindowArchives.load0 ReducedWindowArchives.load1 ReducedWindowArchives.restore0 ReducedWindowArchives.restore1
/-- Every gate of the leave is proper (no control on its target): par-c1's segment lemmas, without the state
hypotheses of `leave_ready`. -/
theorem leave_proper (j : Fin 26) (h0 : 0 ≤ j.val) (h1 : j.val ≤ 24) : ∀ g ∈ Shadow7.leaveOps (start j), proper g = true := by
  obtain ⟨w1,w2⟩ := start_win7 j h0 h1
  rw [Shadow7.leaveOps_split, Shadow7.leaveMidOps_eq]
  exact proper_append (proper_append (Shadow7.head_ok j h0 h1).2
    (proper_append (proper_append (Shadow7.lowRest_ok w1 w2).2 (Shadow7.storeMapped_ok w1 w2).2) (Shadow7.lowClose_ok w1 w2).2)) (Shadow7.close_ok w1 w2).2

end ECDSAAdd.Entrant.StairPacket.WindowPhysicalW7
end
end

section
section
namespace ECDSAAdd.Entrant.StairPacket.WindowPhysicalW7
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.MappedCompressed ECDSAAdd.Entrant.StairPacket.Partial ECDSAAdd.Entrant.StairPacket.WindowFold ECDSAAdd.Entrant.StairPacket.GateMirror ECDSAAdd.Entrant.StairArchiveGates ECDSAAdd.Entrant.StairPacket.WindowPhysicalW
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local irreducible] ReducedWindowArchives.load0 ReducedWindowArchives.load1 ReducedWindowArchives.restore0 ReducedWindowArchives.restore1
/-- The move leave (`leaveMoveOps`): every gate is proper. -/
theorem leaveMove_proper (j : Fin 26) (h0 : 0 ≤ j.val) (h1 : j.val ≤ 24) :
    ∀ g ∈ Shadow7.leaveMoveOps (start j), proper g = true := by
  obtain ⟨w1, w2⟩ := start_win7 j h0 h1
  exact Shadow7.leaveMove_proper_of w1 w2 (leave_proper j h0 h1)

end ECDSAAdd.Entrant.StairPacket.WindowPhysicalW7
end
end

section
section
namespace ECDSAAdd.Entrant.StairPacket.TickCut.Tail
open ECDSAAdd Arithmetic IntegerPacket TickCut.Receiver TickCut.Hosted TickCut.Static
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
theorem back_physical (p : IntegerPacket.Shape) (i n : Nat) (bound : i+n≤p.length) (hm : 1≤p.mid) :
    GatePhysical (backHigh p i n) := by
  induction n generalizing i with
  | zero => simp [backHigh,GatePhysical]
  | succ n ih =>
    have h := ih (i+1) (by omega)
    have hv := IntegerPacket.ok p ⟨i,by omega⟩
    have hn : 0<(IntegerPacket.ports p i).half.length := by simp [SkywalkIntegerLayout.half]
    have point : GatePhysical (receiverSelected p i) := by
      unfold receiverSelected
      split
      · exact ECDSAAdd.Entrant.W.ReverseCarry.receiverUntick_physical _ _ hv hn le_rfl
      · exact receiverHigh_physical p i (by omega) hm
    exact (gatePhysical_append _ _).mpr ⟨h,point⟩

end ECDSAAdd.Entrant.StairPacket.TickCut.Tail
end
end

section
section
namespace ECDSAAdd.Entrant.StairPacket.TickCut.Tail
open ECDSAAdd Arithmetic IntegerPacket TickCut.Receiver TickCut.Hosted TickCut.Static
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
theorem tail_physical (j : Fin 26) : GatePhysical (unroutedHigh j 1 14) := by
  have hm : 1≤(Shadow7.shape j).mid := by simp [Shadow7.shape]
  exact gatePhysical_rename _ (netInjective j) _ (back_physical (Shadow7.shape j) 1 14 (by simp [Shadow7.shape]) hm)

end ECDSAAdd.Entrant.StairPacket.TickCut.Tail
end
end

section
section
namespace ECDSAAdd.Entrant.StairPacket.TickCut.Tail
open ECDSAAdd Arithmetic IntegerPacket TickCut.Receiver TickCut.Hosted TickCut.Static
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
theorem tail_covered (j : Fin 26) (h0 : 0≤j.val) (h1 : j.val≤24) :
    WindowCovered.CoveredW (unroutedHigh j 1 14) := by
  have hm : 1≤(Shadow7.shape j).mid := by simp [Shadow7.shape]
  have all (a n : Nat) (bound : a+n≤15) :
      WindowCovered.CoveredW (renameProgram (windowNet j) (backHigh (Shadow7.shape j) a n)) := by
    induction n generalizing a with
    | zero => intro q hq; simp [backHigh,renameProgram,wires] at hq
    | succ n ih =>
      have ha : a<15 := by omega
      have hv := IntegerPacket.ok (Shadow7.shape j) ⟨a,ha⟩
      have hn : 0<(IntegerPacket.ports (Shadow7.shape j) a).half.length := by simp [SkywalkIntegerLayout.half]
      have sub : wires (receiverSelected (Shadow7.shape j) a) ⊆
          (IntegerPacket.ports (Shadow7.shape j) a).wires.toFinset := by
        unfold receiverSelected
        split
        · exact ECDSAAdd.Entrant.W.ReverseCarry.receiverUntick_support _ _ hv hn le_rfl
        · exact receiverHigh_support (Shadow7.shape j) a ha hm
      have point : WindowCovered.CoveredW (renameProgram (windowNet j)
          (receiverSelected (Shadow7.shape j) a)) := by
        intro q hq
        rw [renameProgram_support] at hq
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
        have mem := List.mem_toFinset.mp (sub hw)
        have dom := WindowCovered7.ports_dom h0 h1 ha mem
        rwa [Shadow7.stable ha mem] at dom
      have tail := ih (a+1) (by omega)
      simpa only [backHigh,renameProgram,List.map_append] using WindowCovered.appW tail point
  exact all 1 14 (by decide)

end ECDSAAdd.Entrant.StairPacket.TickCut.Tail
end
end

section
section
namespace ECDSAAdd.Entrant.StairPacket.TickCut.Tail
open ECDSAAdd Arithmetic IntegerPacket TickCut.Receiver TickCut.Hosted TickCut.Static
theorem selected14_eq (j : Fin 26) : selected j 1 14 = unroutedHigh j 1 14 := by
  rw [selected, if_pos (show (1:Nat)=1 ∧ (14:Nat)=14 from ⟨rfl,rfl⟩)]

end ECDSAAdd.Entrant.StairPacket.TickCut.Tail
end
end

section
section
namespace ECDSAAdd.Entrant.StairPacket.TickCut.Tail
open ECDSAAdd Arithmetic IntegerPacket TickCut.Receiver TickCut.Hosted TickCut.Static
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.TickCut.Tail.selected14_phys
end ECDSAAdd.Entrant.StairPacket.TickCut.Tail
end
end

section
section
namespace ECDSAAdd.Entrant.StairPacket.TickCut.Tail
open ECDSAAdd Arithmetic IntegerPacket TickCut.Receiver TickCut.Hosted TickCut.Static
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.TickCut.Tail.selected14_cov
end ECDSAAdd.Entrant.StairPacket.TickCut.Tail
end
end

section
section
namespace ECDSAAdd.Entrant.StairPacket.CRTWindow
open Arithmetic MappedCompressed WindowFold Baselines Challenge GateMirror Partial WindowParams
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem parts_proper (j : Fin 26) (h0 : 0 ≤ j.val) (h1 : j.val ≤ 24) :
    (∀ g ∈ CRTBarrel.before (start j), proper g = true) ∧ (∀ g ∈ CRTBarrel.afterPart (start j), proper g = true) := by
  have p := WindowPhysicalW7.leaveMove_proper j (by omega) (by omega)
  rw [split_ops] at p
  exact ⟨Clean1556.before5RowClean_proper j h1 (CRTBarrel.LeaveAdjustTrim.row_proper j h1 (DeadJoin.before5_proper j h1 (show Proper (DeadJoin.beforeAll (start j)) from FlagLeave.cut_proper (Shadow7.e0P (start j)+3) (Shadow7.e0P (start j)+4) 1559 2 (DeadJoin.beforeScan (start j)) (DeadJoin.before_scan_proper _ (fun g hg => p g (List.mem_append_left _ hg)))))),
    DeadJoin.after7S_proper j h1 (show Proper (DeadJoin.afterAll (start j)) from FlagLeave.cut_proper (Shadow7.e0P (start j)+3) (Shadow7.e0P (start j)+4) 1559 1 (DeadJoin.afterShort (start j)) (DeadJoin.after_short_proper j h1 (fun g hg => p g (List.mem_append_right _ (List.mem_append_right _ hg)))))⟩

end ECDSAAdd.Entrant.StairPacket.CRTWindow
end
end

section
section
namespace ECDSAAdd.Entrant.StairPacket.CRTWindow
open Arithmetic MappedCompressed WindowFold Baselines Challenge GateMirror Partial WindowParams
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem leave_phys (j : Fin 26) (h0 : 0 ≤ j.val) (h1 : j.val ≤ 24) :
    GatePhysical (CRTBarrel.leave j) ∧ GatePhysical (CRTBarrel.unleave j) := by
  obtain ⟨pb, pa⟩ := parts_proper j h0 h1
  have b := physical_of_proper _ pb
  have a := physical_of_proper _ pa
  rw [(leave_eq j h0 h1).1, (leave_eq j h0 h1).2]
  exact ⟨WindowPhysicalW.appP (WindowPhysicalW.appP b.1 (CRTBarrel.barrel_phys j h0 h1 false)) a.1,
    WindowPhysicalW.appP (WindowPhysicalW.appP a.2 (CRTBarrel.barrel_phys j h0 h1 true)) b.2⟩

end ECDSAAdd.Entrant.StairPacket.CRTWindow
end
end
-- ==== end MixedBase ====

section

/-! 21-tag CRT barrel shifter for 20-tick shadow blocks (shifts `0..20` on widths `84, 94, 104, 113, 123`). -/

set_option autoImplicit false

section

open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Challenge

namespace ECDSAAdd.Entrant.StairPacket.CRTBarrel20

structure R8Step where
  tags : List Nat
  pre : List (Nat × Nat)
  src : Nat
  dst : Nat

structure Count where
  t : Nat
  m : Nat
  slots : Nat
  deriving DecidableEq, Repr

def count (p : Program) : Count := ⟨toffoliCount p, measurementCount p, gateSlots p⟩
def cadd (a b : Count) : Count := ⟨a.t + b.t, a.m + b.m, a.slots + b.slots⟩
def cscale (k : Nat) (a : Count) : Count := ⟨k * a.t, k * a.m, k * a.slots⟩
def czero : Count := ⟨0, 0, 0⟩
def csumBy {α : Type} (f : α → Count) : List α → Count
  | [] => czero
  | x :: xs => cadd (f x) (csumBy f xs)

def Fits (P : Wire → Prop) (p : Program) : Prop :=
  ∀ i ∈ p, RecordedQuantum.PhysicalInstr (.gate i) ∧ ∀ q ∈ i.wires, P q

def fieldDegree (p : Nat) : Nat := Nat.log2 p
def selected (n mask : Nat) : List Nat := (List.range n).filter (fun i => mask.testBit i)
def elimStep (n i : Nat) (row : Nat × Nat) : List (Nat × Nat) :=
  (if row.1 < n then [(row.1, i)] else []) ++ (selected n row.2).map (fun j => (i, j))

def schedule20 : Nat → List (Nat × Nat)
  | 84 => [(257,2), (21,1), (31,1), (11,1), (13,1), (19,1), (25,1), (73,1), (2047,1), (8191,1), (109,1), (115,1), (117,1)]
  | 94 => [(257,1), (21,1), (31,1), (11,1), (13,1), (19,1), (25,1), (73,1), (2047,1), (8191,1), (91,1), (97,1), (103,1), (109,1), (115,1), (117,1)]
  | 104 => [(257,2), (21,1), (31,1), (11,1), (13,1), (19,1), (25,1), (73,1), (8191,1), (67,1), (87,1), (91,1), (97,1), (103,1), (109,1), (115,1), (117,1)]
  | 113 => [(257,2), (21,1), (31,1), (11,1), (13,1), (19,1), (25,1), (73,1), (2047,1), (8191,1), (61,1), (87,1), (91,1), (97,1), (103,1), (109,1), (115,1), (117,1)]
  | 123 => [(257,2), (21,1), (31,1), (11,1), (13,1), (19,1), (25,1), (73,1), (2047,1), (8191,1), (55,1), (59,1), (61,1), (87,1), (91,1), (97,1), (103,1), (109,1), (115,1), (117,1)]
  | _ => []

def pivots20 : Nat → List (Nat × Nat)
  | 84 => [
      (84,307027626395105756250112), (84,921082879185317268750337), (84,1535138131975528781250561),
      (84,4605414395926584414371847), (84,5219469648716625483137025), (84,15658408946149479486849043),
      (84,9854990086665559479484437), (84,6467654431339076291592319), (84,19243795625878435610820609),
      (84,15782605410283546028736771), (84,12477253279421527258038533), (84,4488531217773135755216655),
      (84,5636360827143328658161937), (84,16359148201030912999363379), (84,14320404153479497920091477),
      (84,1400698297665923122692095), (18,3679018800776039898546177), (19,7358037601552079243444226),
      (84,14716075203084640678051844), (84,6552284796665441182285832), (84,6662746015408493588447253),
      (84,13319367699029770067640362), (84,13642782826699741438672980), (84,14281717871072521346351272),
      (84,6038417373002721830044051), (84,11560011471352540875326246), (84,12848410204950145710098399),
      (28,15175770763901808937864749), (84,10687240142307049715733111), (84,5105553161201973691233945),
      (31,10138513086308591011448817), (32,16884374789537179537412066), (84,13499763147106420368314406),
      (84,3650488019479867856676797), (84,4622154900715375360980739), (36,5397580909099373237426437),
      (37,10423537585185473386623498), (84,3957118947624526475540504), (84,7392275591455554238775083),
      (84,12276385441814112559661437), (84,18589972666942868676836817), (84,4777206350746782205279138),
      (84,9168728176400445105370948), (84,18335464104440929579167368), (46,12467701219520366838631603),
      (84,11939343834385950402320742), (84,16036567373558931897640729), (51,12720064283814760921639211),
      (52,10023741823372680528548438), (53,16719764802824452783776940), (51,6712728193259744747387157),
      (84,10271852959650996003029607), (84,8806612334336156912561637), (84,17605225320970982821682122),
      (58,3183971150954508586038161), (84,6306446549717198523295522), (58,16361376900577164272737015),
      (84,4115933028864247860515532), (84,1401732531998593882943787), (84,7540310951934154686985311),
      (84,14562711117254840002799806), (84,7697301036425717341831681), (63,18972486016449045260670847),
      (64,2803260489694741149003518), (65,5603348139408804255129084), (84,12374448541076194680514693),
      (69,11177316564052136152043151), (68,18509151071522484336008478), (84,6872937680269400553269677),
      (84,9351989386982972029432952), (84,7157357253541151936240707), (84,1214463327796784740956635),
      (73,10456323196557866151490283), (84,15094690886220329399707094), (84,1301068891416896356949137),
      (84,2602137782833792713898274), (77,13774658576756187619406369), (84,5454971038222015778792487),
      (79,11765404873705086313831981), (84,8527341854295700539449975), (81,7707264255970309618817731),
      (82,15414528511940619237635462), (84,4489753397857746465972944), (84,7317005376890445844684643)
    ]
  | 94 => [
      (94,314397470290195105628885248), (94,943192410870585316886655745), (94,1571987351450975528144426241),
      (94,4715962054352926584425742087), (94,5344756994933316795017716737), (94,16034270984799950383502515219),
      (94,10091568272086057220166811925), (94,6622932408614480203102122879), (94,19705704082769002263813526529),
      (94,3583576915659334157612800002), (94,12776733761083475897024299269), (94,12245573140325561317057589770),
      (94,1318548251071074005111104789), (94,2634944872262124045995723306), (94,6363011009189250557041639745),
      (94,12636289374152683786511123074), (94,3078181882799077883732071059), (94,5627232045538153499256759590),
      (94,11252307758927758623055170124), (20,11892483399400822222678795053), (21,17904717353998205682533025370),
      (94,10236183616783149798513880985), (25,14828469577761078930836010737), (94,1535901127459542359471610643),
      (94,12321285162705610739681722583), (94,18362463963983230575535980974), (28,7145837473300571672599049219),
      (28,17715591629157593532687768581), (94,5083536407370153404659272713), (94,15076522106415105102106727451),
      (94,3472984834226394613408945195), (94,6945939581813205006539204694), (94,13891834909800049572339601580),
      (94,11823428715610651638125032819), (94,17766531852093450488729561830), (94,2418165884433075999493576140),
      (41,1649334669373459822228996019), (94,3298562497222725135523774310), (41,8474336134276006465791917593),
      (94,16948560720636112780049120306), (41,7022760450657737523298367665), (94,13827914236969689414175945058),
      (94,1369667326057962065646119957), (94,1892702011734518235839908697), (94,927663053555055936388498881),
      (94,3385062049422495062116014321), (94,8327628158260842550835094161), (94,14531989274446797506608588723),
      (94,12733808005690117836290051942), (94,12159719877098227040434101964), (94,18436536360470524229559467416),
      (94,1216753103965406829827488560), (53,18477223847937620720786098749), (94,1762896991047905200479429146),
      (94,15197095320894939104548261385), (56,11621457232443777767121946209), (57,19756338139462382216567983298),
      (94,10990862993507708732534360404), (94,10814754033278670638197047695), (62,6148913767403760340587971217),
      (63,11903490472172907542255371554), (62,14453501925100007005824224376), (63,12898756421391206116523776240),
      (94,7857298350825096186857533228), (94,14590448216335406092945683929), (94,13397046414395004092031101874),
      (94,12377760556680419808814319887), (94,18326831393968871238158291486), (94,1056576396270325009549960252),
      (94,2113109110650683474881693816), (94,14969349815240535838446368953), (74,11726752236534177039378139595),
      (75,19502734894567745935816496022), (94,9500897199897367664694023774), (75,7827920322021675536778093943),
      (94,19306030898047621435394547435), (78,10552475280351999105009324623), (79,15224735374098441904247809182),
      (80,7238095011596003654137039164), (80,9885799190805307835083962086), (94,10481961362174891693909072682),
      (94,16307915656302151967874514737), (94,2427928595534717893981246251), (94,2984829016091591970264724861),
      (86,6593073576105861806455028177), (87,13186147152211723612910056354), (94,15840983729848167553393855934),
      (94,5994711644524694402630884220), (89,5829912733096133667738069101), (90,11659825466192267335476138202),
      (94,13172399663377607398507219417), (93,9977059157067206525673294513), (93,14580763256644872343818763879),
      (94,5373208664084648666333583307)
    ]
  | 104 => [
      (104,321943009581771420525996867584), (104,965829028745314261577990602753), (104,1609715047908857102629984337921),
      (104,4829145143726571307888023633927), (104,5473031162890114148769573634049), (104,16419093488670342445911758340115),
      (104,10333765910620801827777326153749), (104,6781882786434689010052478730367), (104,20178640980783979530509815709697),
      (104,16549318207524347426407208386819), (104,13083375371417758873739529027845), (104,4706524248395123257612105942799),
      (104,5910132629426748944004931453201), (104,17153780158609524701529496556339), (104,15016036944089712536957848196437),
      (104,1468764349448289332018351669247), (18,3857807627398318584750406893569), (19,7715492567715412216117608316930),
      (104,15430983325058353819607271211012), (104,6870571422961535292230455001096), (104,6986405741222969313144821055509),
      (104,13966389668243042613113830113322), (104,14305533564233574114986231595092), (104,14975514228647944946720396804264),
      (104,6331705153016533320803395240339), (104,12121578827164933018977191723814), (104,13472555552383768639531732895711),
      (28,15912994725289331492465589161517), (104,11206412686910451591267587920503), (104,5353589971823445121731338516121),
      (31,10631026550636245989684948322289), (32,17704478183120804653462483800034), (104,14155461317884228373766189060134),
      (104,3827852489910225482957331523517), (104,4846683751261975577815568332547), (36,5659757866097572751132240435461),
      (37,10929914602364789807613199102474), (104,4149318355024803973073936955416), (104,7751400861511157344175741042475),
      (104,12872727982193579218893841596797), (104,19493046985014537884997964430801), (104,5009319037176235809233821301666),
      (104,9614095824414356691954016319300), (104,19226102039434291685245668552328), (104,13073306145393725757360637824179),
      (104,4676324100636748809263447528917), (104,16815608881761051674344812111641), (104,9856311528947452814782952230450),
      (104,19712508806629865592822432504932), (104,2973022072720016548688693770440), (104,5946044145440033097377387540880),
      (104,11503654380408787767775807202080), (104,19521267815690681190970499384896), (55,5131849569374805402338857341571),
      (104,15088815296413149974357731912070), (104,16551862799134859799637993295119), (104,12267994900183757046501603351441),
      (104,18270542562024315510345666017058), (104,2386086720076980582645271653956), (104,4679714207541290626754099600520),
      (61,3198830189795648941543846193007), (104,785703631803803925235662835873), (104,8493955043844682625546927327475),
      (104,14771083252427049043137963907349), (66,16222497035821015022121936059097), (67,6141122015398488885640635282866),
      (104,15028720053364455837398413268517), (104,13894858100470954491002612984906), (104,17288655100179525857866298149161),
      (104,8189350099806395410253496685138), (104,15969825185810024367606086968484), (72,6696466908410417421945876686021),
      (73,13392811129739609890509101549962), (104,15304905225927833521043139779164), (104,3625714212365045051915915283171),
      (104,9370567809740068756455503257381), (104,18676655143039352036619703205450), (104,345479667904537436465993710740),
      (104,684537521855281962755948214568), (104,1369075043710563925511896429136), (104,1212028746883192424419112988227),
      (104,2036350147712694813993256508550), (104,4072700295425389627986513017100), (104,7764115058750882131304095773208),
      (104,16214861762132196260480084462195), (104,6123265575692695670552235578598), (104,17156797311312899874703674938217),
      (89,15018202738566655637801774134715), (104,9471022663528775249936585783327), (104,11190272623004811636265378305772),
      (104,12344916596799195505973654513757), (104,18108943944757309470583564652730), (93,16275862667010337319595671810789),
      (94,6247975379284914558134752110026), (104,16797864883851663368200265412190), (104,14030675007686374870980158008921),
      (104,14434106062919283675870756560050), (104,11780603759193537240773934898345), (104,16602410972238227021035400191135),
      (104,13198869017092759520753879770529), (104,5754865784682212383113573373917), (104,11509731569364424766227146747834),
      (104,3091965473465960227654294406123), (104,6183930946931920455308588812246)
    ]
  | 113 => [
      (113,164834820905903869672381322690560), (113,494504462717711609017143968071681), (113,824174104529519348361906613452801),
      (113,2472522313588558045085717910978567), (113,2802191955400365784430310112624641), (113,8406575866198367235167624361672723),
      (113,5290888146238367807798220572131349), (113,3472323986653234903787617003962495), (113,10331464182163060040627828307591169),
      (113,8473250922253542746176183568630019), (113,6698688190165203149807136926859525), (113,2409740415178632976583313900439311),
      (113,3025987906267415324782464136708369), (113,8782735441208179963090014759490355), (113,7688210915371928257929503651992917),
      (113,752007346917450407018312677425151), (18,1975197505228012981316678682148865), (19,3950332194670438786501439077744642),
      (113,7900663462431021179538361053872132), (113,3517732568557192165080324400742408), (113,3577039739505092091324864831750165),
      (113,7150791510140699488088806453280810), (113,7324433184887928809278729283174484), (113,7667463285068425522534196051443880),
      (113,3241833038343757274594370273870227), (113,6206248359509234089695740135080742), (113,6897948442822276233778706757126111),
      (28,8147453299346885027880926536601133), (113,5737683295699003911579724754129527), (113,2741038065573572466977343509444249),
      (31,5443085593927656993676013144721393), (32,9064692829757296654920333192761314), (113,7247596194754987489255318041890854),
      (113,1959860474833383833863800309573565), (113,2481502080644872681336341772351235), (36,2897796027440587093419175598151941),
      (37,5596116276410229170269506136814090), (113,2124450997774026393065755254831128), (113,3968717241095262662869950444699435),
      (113,6590836726883409445487826916573565), (113,9980440056327336753622636162350545), (113,2564771347032654388273618747194274),
      (113,4922417062099392010901843078674244), (113,9843764244191238188818137986887304), (46,6693532746440291138370187767925939),
      (113,6409898628569938262016011050588518), (113,8609591747462323122182254955783961), (51,6829049439827157575160289482975531),
      (52,5381489268520433991442213422125654), (53,8976367066274000519816746136020140), (51,3603866210967248888192296165374229),
      (113,5514651450685802133766320761356903), (113,4728011286936065814559314206502373), (113,9451723826913021267322631323868106),
      (58,1709363572437636516048925541512081), (113,3385767301872014707872017892206370), (58,8783972506315309964573903659342583),
      (113,2209716452810275679802687924425420), (113,752569236870617295754866481066283), (113,4048196620663663553550838516806751),
      (113,7818281964888438233393123889506494), (113,4132433535604313197401248621216257), (63,10185790812022652868634483363944319),
      (64,1505003124414157162260023516081918), (65,3008279635930400187356477294403068), (113,6643510003780872731304958031964293),
      (113,6000759775634276651144295019220623), (113,9937031706380743948820076502261022), (70,7058358962360654974194988666500275),
      (70,1171168086118727831571916668921833), (113,6907966861959645891717965264929117), (73,652851219080938731775832111184347),
      (74,1304949760191006758168348922999734), (113,3910471290327742942943515172672730), (113,9775864086479948651094723249578969),
      (113,236506873080147351284308396756447), (113,473013739964549877043642273143742), (113,3824699836708426652033362484659825),
      (113,7614990830211312894897868484381922), (113,6666883013637164786179116500523460), (81,4166776423954483077219579548281917),
      (82,8208570421542714161885343514908794), (113,8892130628162730248714302483104636), (84,5766024836165056007643243021320779),
      (113,2651554964848781427310341035411165), (113,507818270339374014348963772583921), (87,8881839584101832985013128507315333),
      (113,5184851075143100850828440240273128), (113,2788652444060958240737361795125343), (113,6936694738244021480794338789104107),
      (113,1873855175564710689859163448748605), (93,9748818261577613168219182136642961), (93,6476379526843280704262734996669129),
      (113,2900329575561631342777163853339769), (113,6083592604166672373513793832906993), (97,3841781429271906378367502973930033),
      (98,7559333099721446275388329033733218), (113,1207543572803954773455767893720230), (113,2415087145607909546911535787440460),
      (113,5560520426874706313595643412140141), (113,8038114593994358722751304628805850), (113,4620848175431955848027796831713565),
      (113,9241696350863911696055593663427130), (105,4107067663073440200451201166564713), (106,8214135326146880400902402333129426),
      (113,3350785386203480493108314832081360), (113,5221304642611164450377950547086189), (113,9773255700811963795831812053155351),
      (113,7999864710130984064145190353519161), (113,7078812770567832337055548093151845), (111,3648105002147619079269705064336093),
      (112,7296210004295238158539410128672186), (113,1679278461682261868535774652058116)
    ]
  | 123 => [
      (123,168790856607647979067709693422010368), (123,506372569822943937203129080266031105), (123,843954283038239895338548467110051841),
      (123,2531862849114719686015645399400775687), (123,2869444562330015644151064615801061377), (123,8608333686987146292628067065706315795),
      (123,5417869461748144621047198937155436565), (123,3555659762332954175774154661498650751), (123,10579419322535002609005636870275923969),
      (123,8676608944387658190768112934073598211), (123,6859456706729176206735200908728336645), (123,2467574185142903944642135906737456911),
      (123,3098611616017768239455321579333943569), (123,8993521091797132035825246892982473523), (123,7872727977340829780739984213026346325),
      (123,770055523243541767384189930594861055), (18,2022602245353546222026789813046476801), (19,4045140167342551341915568950951280642),
      (123,8090279385529409736943439108286447620), (123,3602158150202637453756939866488176648), (123,3662888693253245338319069287259897877),
      (123,7322410506384137698373071239205486634), (123,7500219581325232903164239351131668564), (123,7851482403910055355351949556752842920),
      (123,3319637031264009870716408925412065683), (123,6355198320137458962891420894400742182), (123,7063499205449982007971024236374329311),
      (28,8342992178531268011576106174607330861), (123,5875387694795810491739146582324875895), (123,2806822979147353534336091554775119513),
      (31,5573719648181932506594499238479087601), (32,9282245457671445679950962846739894242), (123,7421538503429073578687021718828453926),
      (123,2006897126229378641809411854644963261), (123,2541058130580296569372208519526725379), (36,2967343132099132135931674214972053765),
      (37,5730423067044125838835095350239408650), (123,2175437821720577191951007476877211672), (123,4063966454881574640263047096758796075),
      (123,6749016808328677668551916592400925053), (123,10219970617679209591587871447960681937), (123,2626325859361470055822267440952048546),
      (123,5040555071589790799544889036041221956), (123,10080014586051832456232711999230045832), (46,6854177532354849631601331432240532659),
      (123,6563736195655646220082712271368395110), (123,8816221949401463580131421276143806233), (51,6992946626383042855077624312852588843),
      (52,5510645010964989853937300117225624150), (53,9191799875864578962567565875905078444), (51,3690359000030500120503650361447086357),
      (123,5647003085502280849912539014109086311), (123,4841483557822469455196902135186304485), (123,9678565198758916436400955582699232202),
      (58,1750388298176090859592692763617899409), (123,3467025717116951933731892752300336930), (58,8994787846466919693612662124727638775),
      (123,2262749647677746947490298600213402316), (123,770630898555565781715259044247531819), (123,4145353339559604308403389972661793887),
      (123,8005920732045786410129221525758011582), (123,4231611940458754467810050686977917441), (63,10430249791511188716722560348628981631),
      (64,1541123199400077972222029580648591102), (65,3080478347192691867988563749830155772), (123,6802954243871616772819061054109264005),
      (68,6144778010249517689523379269124001423), (69,10175520467333918601095000677199453470), (70,2572559760224286059876269706812996156),
      (123,5947939811261528402757977799415130470), (123,6299225699417951355050078947476077409), (123,6611264597593856833818054178926661821),
      (123,9864289507360035214046127917204578682), (123,6054375163738727489529672309693796937), (123,4347347929197083946494223687850341423),
      (123,8693600301138294823132095356629575774), (123,2364544571350399376130554861236529247), (123,4725379044727723661443573544200458430),
      (80,9113786763678350837179436319933499683), (80,3866959126796873333011713993056533017), (123,5431662599817801360431689970425420909),
      (123,7640722627651462786898240847290189259), (83,462556993542955184872652803720793693), (123,6916872907640624322071150903860124017),
      (123,6193710553336102612473746860315081919), (123,10557931906588968939574288624634755454), (123,1971094564195089649280527287886148348),
      (123,10085215920388906556831186880464353025), (123,8160376604702817102978220200469403907), (92,7233355247545265218594703687643612423),
      (91,5223356020128704188041058974103207183), (123,6959947297375407974407866050745518104), (123,1118011151590969471569101463037941537),
      (123,4308430690235580103285741683936465243), (123,8322401357845345255356617173702550198), (123,2852967009303591139133342945427080556),
      (123,5702242620059317674249527491120106200), (98,9537532815211564317670837164907381127), (123,2501783902953784360935602157624022841),
      (100,5435041055356841436231569519634312443), (101,8914411611910381506845297175768390134), (102,5238679721630817811388729693752636396),
      (103,10428884484308908130464225456931694552), (123,3781986300561227195075021147794275420), (123,3238382121778575979218634848972515247),
      (106,10095698153719774866034324789517330241), (123,8233581740273282440834950052126714307), (109,7158383527309339468104956636005299399),
      (110,5842938581489840246448143262723402126), (123,4853612753227974165641469898060887056), (123,5678965634524251499228207527047417851),
      (123,6829260639458406217714614883252516909), (123,6513920801572889618571266817498181722), (123,9870925113156604038995991866830545076),
      (123,634197786905042404999757242131136872), (116,3913577332620487300700047954834332449), (123,6725246440552868320140053974143513746),
      (119,4676773177102048747457699276864209991), (120,9353546354204097494915398553728419982), (123,97900767419372769177498263532015900),
      (123,195801534838745538354996527064031800), (123,5517795093121105609941773405371631801), (123,3951545068757061787953863145549269207)
    ]
  | _ => []

def products20 : Nat → Bool → List (Nat × Nat × Nat)
  | 11, false => [(1,363286,7), (2,957754,5), (4,1915508,1), (3,726572,2), (5,1618274,4), (6,1288014,3)]
  | 11, true => [(1,1717352,7), (2,1519196,5), (4,759598,1), (3,858676,2), (5,1155910,4), (6,1882482,3)]
  | 13, false => [(1,1155910,7), (2,1882482,3), (4,1519196,6), (3,858676,2), (5,429338,4), (6,759598,5)]
  | 13, true => [(1,1618274,7), (2,1288014,3), (4,957754,6), (3,726572,2), (5,1453144,4), (6,1915508,5)]
  | 19, false => [(11,683540,5), (3,1845688,1), (5,341770,10), (4,922844,8), (7,85442,9), (9,1594224,6), (1,293576,2), (14,1274022,15), (8,1509998,4)]
  | 19, true => [(11,1779830,5), (3,662932,1), (5,1462508,10), (4,1325864,8), (7,1655730,9), (9,331466,6), (1,987998,2), (14,484622,15), (8,554576,4)]
  | 25, false => [(14,1655730,9), (12,662932,8), (2,1325864,1), (9,331466,6), (8,987998,4), (13,1779830,10), (10,1462508,5), (7,484622,15), (1,554576,2)]
  | 25, true => [(14,85442,9), (12,1845688,8), (2,922844,1), (9,1594224,6), (8,293576,4), (13,683540,10), (10,341770,5), (7,1274022,15), (1,1509998,2)]
  | 37, false => [(8,1185240,4), (13,1128498,24), (5,1585886,9), (27,376132,13), (16,715900,2), (3,1022530,19), (20,255632,10), (4,1823822,8), (31,1918176,29), (24,1176392,6), (22,1344886,21), (1,1532902,1), (2,1550492,18)]
  | 37, true => [(8,543550,4), (13,1870582,24), (5,793738,9), (27,1943054,13), (16,1527958,2), (3,1700282,19), (20,509674,10), (4,776800,8), (31,179622,29), (24,1019348,6), (22,77048,21), (1,453138,1), (2,1436976,18)]
  | 41, false => [(2,1087100,8), (31,509674,25), (20,718488,7), (24,1980240,14), (16,776800,21), (8,1436976,26), (13,1870582,17), (12,1360328,19), (9,1943054,16), (3,1629506,31), (22,1728740,1), (18,1788956,3), (5,616390,4)]
  | 41, true => [(2,592620,8), (31,255632,25), (20,1003832,7), (24,818386,14), (16,1823822,21), (8,1550492,26), (13,1128498,17), (12,208362,19), (9,376132,16), (3,1777460,31), (22,416724,1), (18,1236642,3), (5,430254,4)]
  | 47, false => [(9,1359064,2), (13,2024116,27), (5,1444074,3), (24,584286,17), (6,959974,6), (30,1547012,1), (23,206812,8), (26,1951080,26), (12,177202,9), (8,1168572,31), (16,1654498,14), (25,354404,22), (10,790996,5)]
  | 47, true => [(9,1911688,2), (13,490648,27), (5,1076468,3), (24,1511532,17), (6,356614,6), (30,1698140,1), (23,312020,8), (26,245324,26), (12,870268,9), (8,755766,31), (16,1874010,14), (25,1483710,22), (10,538234,5)]
  | 55, false => [(16,390768,17), (20,1470676,25), (24,534076,21), (3,195384,18), (27,1252950,7), (2,1848610,1), (8,462152,4), (5,497082,27), (10,1661856,5), (17,711940,2), (13,39154,31), (14,1279652,13), (4,1783914,8)]
  | 55, true => [(16,1024598,17), (20,946082,25), (24,268138,21), (3,2049196,18), (27,1624110,7), (2,801214,1), (8,1107706,4), (5,647968,27), (10,1744434,5), (17,1790918,2), (13,1639898,31), (14,118260,13), (4,1892164,8)]
  | 59, false => [(5,1372560,4), (24,409974,16), (22,1024598,19), (18,1277202,8), (17,2001240,10), (8,946082,15), (14,1125134,25), (20,118260,30), (9,1624110,26), (10,1744434,2), (2,236520,13), (15,914506,6), (1,383646,31)]
  | 59, true => [(5,994164,4), (24,156618,16), (22,390768,19), (18,2018842,8), (17,1146268,10), (8,1470676,15), (14,1346540,25), (20,1279652,30), (9,1252950,26), (10,1661856,2), (2,1688402,13), (15,1028998,6), (1,1810584,31)]
  | 61, false => [(1,134558,2), (16,981296,16), (3,1698140,18), (24,490648,30), (31,1355296,5), (2,1828034,11), (8,624040,17), (5,538234,25), (20,312020,15), (13,111570,24), (22,2041366,13), (4,670692,22), (27,2004420,21)]
  | 61, true => [(1,1066834,2), (16,2060634,16), (3,1547012,18), (24,2024116,30), (31,1388342,5), (2,515158,11), (8,103406,17), (5,790996,25), (20,206812,15), (13,885306,24), (22,326538,13), (4,1857158,22), (27,620976,21)]
  | 67, false => [(25,2032294,42), (56,1534264,9), (33,551838,35), (23,1235176,13), (32,1215520,14), (55,21704,3), (29,86818,34), (30,1350750,16), (3,1429372,50), (19,821612,62), (6,1145158,22), (21,1962026,40), (28,1815708,23), (48,772656,18), (44,1081004,5)]
  | 67, true => [(25,1628740,42), (56,100986,9), (33,1658942,35), (23,2028460,13), (32,1783166,14), (55,378578,3), (29,94644,34), (30,1065748,16), (3,1127072,50), (19,481372,62), (6,719888,22), (21,894028,40), (28,201972,23), (48,876418,18), (44,936822,5)]
  | 87, false => [(41,896918,11), (32,1729696,9), (9,1559350,2), (7,1577912,63), (24,1167320,14), (31,646240,49), (37,2043098,43), (38,606630,23), (3,1469820,60), (11,692468,48), (30,191198,17), (21,555562,33), (52,1648692,22), (16,864848,18), (36,1317476,4)]
  | 87, true => [(41,1736044,11), (32,84374,9), (9,1783034,2), (7,487942,63), (24,457954,14), (31,102116,49), (37,1494334,43), (38,1663140,23), (3,1027482,60), (11,770644,48), (30,2020816,17), (21,1382276,33), (52,722214,22), (16,168748,18), (36,628234,4)]
  | 91, false => [(1,704702,44), (24,882584,9), (25,505638,37), (55,316040,1), (8,538696,14), (63,846528,15), (61,1288962,59), (30,832990,46), (35,2039516,21), (11,1947956,25), (14,653838,40), (5,1327930,49), (44,1844332,3), (32,696224,18), (12,1489868,17)]
  | 91, true => [(1,1653624,44), (24,48938,9), (25,1672274,37), (55,54732,1), (8,1813814,14), (63,1800442,15), (61,974398,59), (30,1034892,46), (35,70834,21), (11,1519754,25), (14,1366160,40), (5,256026,49), (44,849754,3), (32,887054,18), (12,97876,17)]
  | 97, false => [(25,447014,20), (8,1408520,9), (17,1289262,29), (55,1514312,24), (56,841208,14), (15,1822384,22), (45,378578,56), (62,1783166,57), (19,2028460,1), (3,1314748,13), (14,171662,63), (13,1478962,50), (4,1752836,40), (40,403944,18), (44,1873644,58)]
  | 97, true => [(25,1826900,20), (8,193164,9), (17,1643224,29), (55,1578290,24), (56,1876744,14), (15,308794,22), (45,21704,56), (62,1215520,57), (19,1235176,1), (3,237998,13), (14,843172,63), (13,1014794,50), (4,386328,40), (40,907854,18), (44,540502,58)]
  | 103, false => [(17,164142,23), (24,1842072,9), (9,2005686,30), (15,1365424,26), (8,784008,14), (7,2040632,20), (37,384666,1), (62,1252734,44), (27,1491940,45), (59,1280516,33), (46,323694,42), (21,1538666,11), (36,1094308,46), (40,966504,18), (12,1969612,60)]
  | 103, true => [(17,1791582,23), (24,188334,9), (9,1673712,30), (15,471358,26), (8,1873204,14), (7,1811466,20), (37,651482,1), (62,631062,44), (27,20940,45), (59,1415098,33), (46,1567628,42), (21,162870,11), (36,846878,46), (40,611138,18), (12,376668,60)]
  | 109, false => [(41,795286,24), (56,1451064,9), (17,1705646,17), (15,218928,16), (24,963800,14), (23,910312,30), (21,1024106,39), (22,212438,19), (3,826812,52), (51,54732,56), (54,1813814,21), (5,1800442,45), (28,1774108,48), (40,195752,18), (52,1699508,34)]
  | 109, true => [(41,1636068,24), (56,174056,9), (17,1724684,17), (15,1651874,16), (24,1707538,14), (23,211632,30), (21,331982,39), (22,1085874,19), (3,1409404,52), (51,316040,56), (54,538696,21), (5,846528,45), (28,348112,48), (40,744934,18), (52,922166,34)]
  | 115, false => [(57,806790,55), (8,347400,9), (49,590478,62), (7,1885432,11), (16,1201360,14), (23,954408,5), (37,651482,26), (22,631062,41), (51,20940,51), (27,1670052,63), (14,2013390,47), (21,508778,16), (4,1222276,29), (56,753336,18), (60,1693756,15)]
  | 115, true => [(57,1823574,55), (8,241626,9), (49,1604748,62), (7,1914220,11), (16,1768866,14), (23,510158,5), (37,384666,26), (22,1252734,41), (51,1491940,51), (27,211104,63), (14,675590,47), (21,620454,16), (4,483252,29), (56,984806,18), (60,547154,15)]
  | 117, false => [(25,1305446,13), (48,674992,9), (41,1681366,4), (39,1951768,37), (8,1831816,14), (47,408464,43), (45,1334802,42), (46,1111726,59), (3,305340,17), (19,1736044,29), (22,84374,61), (5,1783034,32), (12,1444428,26), (24,337496,18), (20,1256468,8)]
  | 117, true => [(25,1684978,13), (48,216212,9), (41,1767782,4), (39,394478,37), (8,291830,14), (47,161560,43), (45,1187466,42), (46,1924034,59), (3,1000776,17), (19,896918,29), (22,1729696,61), (5,1559350,32), (12,824346,26), (24,432424,18), (20,658738,8)]
  | _, _ => []

def eraseMasks20 : Nat → Bool → List Nat
  | 11, false => [6286535496253689744, 8740294775772435184, 7106578047554856936]
  | 11, true => [3306664050020808936, 7380523699265968952, 6832456473899414640]
  | 13, false => [6887238567363863832, 4407302102528772728, 2868407302305215400]
  | 13, true => [4086913057514466792, 8315443280214808984, 6663993620008738512]
  | 19, false => [15708399374979989322589728, 6137417077740377906166368, 13559611765969500375315904, 7856709018760480490519440]
  | 19, true => [16336307599823951298573712, 9165726439874457696292528, 18326730446011049528429920, 17235088838382178435078848]
  | 21, false => [5065138418545569243182128, 10201389039733906385561712, 6955481312308722906785216, 12772873387331961212820112]
  | 21, true => [6725622185313079605376400, 12318153048361044241050160, 2270376973213991119970784, 3327401988835754959884992]
  | 25, false => [8652907187916169282749744, 18444198688402591924362080, 17616733282506757888354256, 13433528094520111512275600]
  | 25, true => [8386203691543949371964816, 16691850451999419700931120, 12751976892749107918587232, 4795047351482774303241792]
  | 31, false => [743515175706264116778784, 861961832363087465506928, 1064544168978137148692176, 371757587853132058389392]
  | 31, true => [188175415753972119666064, 568658321875080730609328, 1011140793955320828092896, 736173364563230992219712]
  | 37, false => [31611976626554878451695449641056, 22657897352472997885530655662304, 34666332174889870568503627665792, 28808697200333147699604601775872, 15786201219942748506395868056096]
  | 37, true => [17489702065332038324705322772000, 33713031363809694836138317269088, 32941928582062815665887132530368, 25279385228935310464075505396096, 8725063958183919446520281256704]
  | 41, false => [15492231978092928927939150746720, 32290490658673563518911284522176, 25324626044724756393394550397344, 14955116861224702053620633642752, 28642543228849755072497303833120]
  | 41, true => [8198874216854697059506498217504, 17664121200528035399659692574816, 35287351731949250932119159051456, 22638508958457058425116902198144, 4753049483023004500511705338624]
  | 47, false => [4468866481730572223591102192704, 7025562216223311496366054416608, 12141152591549472613104901807520, 21083341913221432807977082267392, 1600587993475165802205731835424]
  | 47, true => [39293249871429952710912677422624, 3848092493835362242973158828640, 31559039293735002127331827676864, 19321407418989220528392105020288, 39909227498129338703539401462528]
  | 55, false => [36759960104316443646229868846144, 5114659223371425638400298493152, 26492308227216509734231221687680, 12380181958126129507558887959328, 18380000018324269825268561694240]
  | 55, true => [12046562202857510064128685696544, 34906696786634060937254668544608, 40021275404533390807268258756288, 38210082209242430105167125866880, 26305710652946168429407209730304]
  | 59, false => [6477276897885912077530994022464, 19195341548093727659176916167872, 39657096965339112407134604679584, 34925015063061452111998291946272, 22887202786315022769629409562144]
  | 59, true => [18975023625235365884022012438048, 22938000089036084796079414651488, 6619682383368809036858110923968, 5734500305315932042648825285504, 10120717519359779759736279494912]
  | 61, false => [40503805796930611104437027278944, 39175141825289211470821610628320, 4106731230730402243891175710112, 31062965758438686639365854572320, 20251903521818257733638703204896]
  | 61, true => [20369680549495502255983804474912, 1481806574352427869632354666592, 23212050936621188334739505575616, 26059104300124145295909805001600, 30487675889066058492651016777984]
  | 67, false => [72322406613806880369993162774917177472, 36851238646781163905601673714725331328, 73722921962423461159528669662575411968, 62375571642563261661781270627101345280, 39680556546266141132852757883133959168, 79361113170522504666879482461375313984]
  | 67, true => [42491422808792068042506936013562386496, 42683710927936577990029171111641163968, 1647151826173011453601385711232242048, 4644300756317572762107621701608317696, 10617824436579720372282009410479932928, 21235324275377615154993391427868855296]
  | 73, false => [6708616229847915152594463391240704192, 14746141006291548698767419701240836480, 29513046208623655497434503354337289024, 53667805497726965499399089620963984896, 23593922742469910743647864382797978624, 45879381605986946170809005095922051136]
  | 73, true => [23282274731900442517406795733575997504, 45256090734658928100940359525678588096, 6770822804232612433993874797059133824, 35473897012432586792445350064922405632, 69618561037706321471001274961837639168, 54166210897246107653079339171216264192]
  | 87, false => [44231012707078745642228041812244721792, 47580577952768866951693540968063340992, 51620724157953357677915333112572498688, 16841623438818680224402864213254387264, 74528550928435186395910130204117113856, 63986185686072320974210772712470231104]
  | 87, true => [2807875681487768400238162534612670528, 9498559180007867819831151752381147328, 16399561144124683918887639657183664512, 34128674802587946933541314226848965376, 64162299700538360325716052964685663744, 44604009923425918352861659645755821056]
  | 91, false => [60966064045822286576151279688646156416, 73621354812929641310690052328883532160, 63501350882802861608770473130104808256, 68239272463720609095781393831101642304, 15231212508072320312127267202380143616, 30483194282806942521649034375343257664]
  | 91, true => [64531220846924929647723428834712033344, 23369706560504006393548554000277383360, 46760506747747998242003833721522901376, 72895611436010063772532521569597369088, 37395501719933653063990207819664739840, 74790683993134645914148056777813429248]
  | 97, false => [80402261976229795642582324272399929536, 75754381962965135346076687305896665472, 65109263727109803952261473359493415680, 43797943533378422245868483903977592320, 2504201708544000972880647028808956992, 83390818556917323410395087874414487616]
  | 97, true => [74050198283406284973960605541381642304, 61721341036852641613099387878713729216, 39700998891285285211595809606547296640, 79381553112471497036751852607113569024, 72384055608367681475514990573499532800, 36350262770375330546864507276909184000]
  | 103, false => [56926863337597143316923808587365511296, 82998080701543248647673990918760862144, 30852743072636095572239042158668366592, 63035033589008364458539280834134447616, 42349477622375406632170923066182151232, 28473818758212580636685783011251861568]
  | 103, true => [60330454193770436967592472462871697472, 73966121894015890528353399684203096256, 4203807143630244365243773188068956544, 8428058957379211811227911366721839872, 18164576802356700789839182130814993920, 72046131299159607534678288367757657088]
  | 109, false => [10016150252225309056169900354415640768, 18703077500039935914569576193681822144, 36788472944179889888132151785329615680, 66229974296193722573585556126768731648, 46059804349071844860551244363182455872, 5008234850088132132359591621396146240]
  | 109, true => [35716967145639053242078850327536670784, 70083937028850226877223071086088429760, 68671364939178730264888670726697212288, 81819753973003349011626934687999830784, 78568916136562965019787333526679668224, 61047846582216574680983977829371839488]
  | 115, false => [36151136825799376982415857576217960576, 58935773410431738144801994780976128384, 32780185901956781075114042821441049344, 64230819289555645037501680225061611072, 79206773345722911329496700559679368256, 59956475149865979422347208087958337600]
  | 115, true => [56299901942095323708846822129251326016, 83653288262819570054728404144071715008, 82214896160019424928396015383813968256, 78009527925157877817051351940891714304, 41511325963084585142094737693838298624, 28160173265873821076078402028398937088]
  | 117, false => [44890557021463559409028033337709314240, 4710197792901206717655159373194363328, 51631024418205400299553102079444472576, 16841784361044685349234716715928696384, 75198159130623839781965789156580604992, 22434893877410300198681842451823863872]
  | 117, true => [4074440117197517875602674798580668480, 9478108228961651908160942740056187072, 16399556002762611656636529749481707904, 34128345151141004769873815997432374016, 65534408635863188359870520572070481408, 44582900517423618559449378899690226688]
  | 257, false => [0, 5709077884439019562983799758531600717661077760, 11440543626367714088625133986720686846379098880, 22881174365021380219906522971377784141828458240, 1512995364689253980630658066051280499544689020672, 3031699807261617732546105412336446310105957932800, 6063422002380719927475600220663250868604903964416, 12126844091873725786711447092672767722612115275520]
  | 257, true => [0, 5709077884439019562983799758531600717661077760, 17149447286234829566296423749379466665899655680, 40007885344622726652920392259354123600390128640, 1541517408021482812163806834101530706126938834944, 3083034816044294872605808187727707701954958856192, 6166069632089924165504259826156020080535541915648, 12332139264181177559004304568185016025725402103808]
  | 2047, false => [1236339822994073560944192049893825799668569876385435399660505088, 415597983953478698891521729387738308013014073598862364531235840, 419618863193495016930016226570348740020453224888900452043731968, 427660621673527630204482366402265971784228765698571604196353024, 443744138633546157186608561860261585053323741528427065885377536, 475911172457942498332000499218287482273409036319084311249781760, 540245044234555327596575487221344833235242358078466230034039808, 668511641563441988449925475014839291524184502279322725163336704, 103497368774948070118249591155569244186294187606798399901008896, 1440922190157639801549580616225588152325652871009507631504557056]
  | 2047, true => [11269005276315808098497906372056441436760843465511041620247552, 12890092901385858533444015504820163807412355309617225528773632, 35402970479163067922459570968778059546355755699541412446476288, 67610859371127770653519063409433509489035006742707171936972800, 132001602258515990554053261955739884833907797885677412087783424, 260783037606015540383193718692429633424707337488847346474729472, 518344340464070904734706858612156368253055627435255970059091968, 1031861578942168928518367869415305214327364897576245931765596160, 415000004364355865704894309661887350349945480292588994576646144, 828386781298760925126732863236005304372980458916694119200063488]
  | 8191, false => [341043330500400741992594262306458894612841607103490191861429628764147425280, 568994643677088925880101684727350215681867992526229155712146291727076978688, 1024897270030465243456691096388400786589317301462910763324348803182384697344, 1936702522736806653108721303153374407300655962476819807569921683336028327936, 3760313024780730167003314880694668768360166691856069237468153978530274938880, 170500854660085066466995053689867314589087131937581651651413362395190792192, 1808481675598705158669151031758630400905859798967471389991340996165373952, 342837794610751240591704107953923755898677502775216859814534829688246243328, 572583571897789923084449861608066866842218818470361119698247394401119637504, 1032075126471867288069941368916353087368670402110495921761172173852896137216, 1951058235620022018040924383532914382132030400131510090620154745991844597760, 3789024453916331477982890412674726567721107824353012722163764314629359013888]
  | 8191, true => [171467458163825151851837992687467990555248592392524233895732009973848215552, 286368189782796269374024443985737103388378440165084092233696299996206346240, 516169653020712799688323059520905015986947889561402518690848802588034359296, 975772579391259285932640487583546316347078204539156861180202374267735687168, 1894978000878543580411202224192233459973354450435939565394596607017330245632, 3618544216106950443015497117387068792301393863855084495932528210204350939136, 169617770016790188091856808304553638109603773045373865378023484504546869248, 284546061535106714330705895389605088322444228467380930334556429704628011008, 512525450432088698451571551628974145422162751144512450015720383263255560192, 968484174345645014015555183824299172672157178393757212041643112273558896640, 1880401622146448852344363391730413546579090050749025157769709038909360439296, 3704236517748043682911745843068271669446748594917731919786399788258744598528]
  | _, _ => []

def revCore21_20 : Program := [
  .CX 24 20, .CX 42 20, .CX 25 20, .CX 27 20, .CX 39 20, .CX 30 20,
  .CX 31 20, .CX 33 20, .CX 36 20, .CX 37 20, .CX 2 1, .CX 2 0,
  .CX 2 3, .CCX 20 1 2, .CX 2 3, .CX 2 0, .CX 2 1, .CX 23 20,
  .CX 41 20, .CX 24 20, .CX 42 20, .CX 29 20, .CX 30 20, .CX 35 20,
  .CX 36 20, .CX 1 0, .CX 2 0, .CX 3 0, .CCX 20 0 3, .CX 3 0,
  .CX 2 0, .CX 1 0, .CX 24 20, .CX 42 20, .CX 25 20, .CX 27 20,
  .CX 39 20, .CX 30 20, .CX 31 20, .CX 33 20, .CX 36 20, .CX 37 20,
  .CX 3 2, .CX 3 1, .CCX 20 2 3, .CX 3 1, .CX 3 2, .CX 23 20,
  .CX 41 20, .CX 24 20, .CX 42 20, .CX 26 20, .CX 38 20, .CX 27 20,
  .CX 39 20, .CX 29 20, .CX 30 20, .CX 32 20, .CX 33 20, .CX 35 20,
  .CX 36 20, .CX 0 1, .CX 0 2, .CCX 20 3 0, .CX 0 2, .CX 0 1,
  .CX 24 20, .CX 42 20, .CX 25 20, .CX 27 20, .CX 39 20, .CX 30 20,
  .CX 31 20, .CX 33 20, .CX 36 20, .CX 37 20, .CX 0 3, .CCX 20 1 0,
  .CX 0 3, .CX 23 20, .CX 41 20, .CX 25 20, .CX 27 20, .CX 39 20,
  .CX 29 20, .CX 31 20, .CX 33 20, .CX 35 20, .CX 37 20, .CX 2 0,
  .CX 3 0, .CCX 20 0 2, .CX 3 0, .CX 2 0, .CX 24 20, .CX 42 20,
  .CX 25 20, .CX 27 20, .CX 39 20, .CX 30 20, .CX 31 20, .CX 33 20,
  .CX 36 20, .CX 37 20, .CX 2 1, .CCX 20 1 0, .CX 2 1, .CX 23 20,
  .CX 41 20, .CX 25 20, .CX 26 20, .CX 38 20, .CX 29 20, .CX 31 20,
  .CX 32 20, .CX 35 20, .CX 37 20
]

def revCore31_20 : Program := [
  .CX 25 20, .CX 40 20, .CX 30 20, .CX 35 20, .CX 0 1, .CX 0 2,
  .CCX 20 3 0, .CX 0 2, .CX 0 1, .CX 23 20, .CX 38 20, .CX 24 20,
  .CX 39 20, .CX 25 20, .CX 40 20, .CX 28 20, .CX 29 20, .CX 30 20,
  .CX 33 20, .CX 34 20, .CX 35 20, .CX 3 1, .CCX 20 1 3, .CX 3 1,
  .CX 23 20, .CX 38 20, .CX 26 20, .CX 41 20, .CX 28 20, .CX 31 20,
  .CX 33 20, .CX 36 20, .CX 2 1, .CCX 20 1 2, .CX 2 1, .CX 23 20,
  .CX 38 20, .CX 24 20, .CX 39 20, .CX 28 20, .CX 29 20, .CX 33 20,
  .CX 34 20, .CX 1 2, .CX 1 3, .CCX 20 0 1, .CX 1 3, .CX 1 2,
  .CX 23 20, .CX 38 20, .CX 24 20, .CX 39 20, .CX 25 20, .CX 40 20,
  .CX 28 20, .CX 29 20, .CX 30 20, .CX 33 20, .CX 34 20, .CX 35 20,
  .CX 2 0, .CCX 20 0 2, .CX 2 0, .CX 23 20, .CX 38 20, .CX 26 20,
  .CX 41 20, .CX 28 20, .CX 31 20, .CX 33 20, .CX 36 20, .CX 0 2,
  .CX 0 3, .CCX 20 1 0, .CX 0 3, .CX 0 2, .CX 24 20, .CX 39 20,
  .CX 26 20, .CX 41 20, .CX 29 20, .CX 31 20, .CX 34 20, .CX 36 20,
  .CX 3 2, .CCX 20 2 3, .CX 3 2, .CX 23 20, .CX 38 20, .CX 25 20,
  .CX 40 20, .CX 26 20, .CX 41 20, .CX 28 20, .CX 30 20, .CX 31 20,
  .CX 33 20, .CX 35 20, .CX 36 20
]

def orderNineSix20 : Program := [
  .CX 0 1, .CX 0 2, .CX 5 2, .CX 24 20, .CX 42 20, .CX 25 20,
  .CX 28 20, .CX 29 20, .CX 38 20, .CX 33 20, .CX 34 20, .CX 37 20,
  .CCX 20 2 0, .CX 5 2, .CX 0 2, .CX 0 1, .CX 5 2, .CX 5 3,
  .CCX 20 3 5, .CX 5 3, .CX 4 2, .CX 0 2, .CX 25 20, .CX 30 20,
  .CX 39 20, .CX 34 20, .CCX 20 2 1, .CX 0 2, .CX 4 2, .CX 3 2,
  .CX 1 2, .CX 24 20, .CX 42 20, .CX 25 20, .CX 26 20, .CX 27 20,
  .CX 33 20, .CX 34 20, .CX 35 20, .CX 36 20, .CCX 20 2 4, .CX 1 2,
  .CX 3 2, .CX 5 2, .CX 3 4, .CX 3 5, .CX 5 0, .CX 25 20,
  .CX 30 20, .CX 39 20, .CX 34 20, .CCX 20 0 3, .CX 5 0, .CX 3 5,
  .CX 3 4, .CX 2 4, .CX 2 3, .CX 2 0, .CX 25 20, .CX 30 20,
  .CX 39 20, .CX 34 20, .CCX 20 0 2, .CX 2 0, .CX 26 20, .CX 27 20,
  .CX 28 20, .CX 29 20, .CX 38 20, .CX 35 20, .CX 36 20, .CX 37 20,
  .CCX 20 4 2, .CX 2 3, .CX 2 4, .CX 0 1, .CX 0 2, .CX 0 3,
  .CX 23 20, .CX 41 20, .CX 26 20, .CX 29 20, .CX 38 20, .CX 32 20,
  .CX 35 20, .CCX 20 3 0, .CX 0 3, .CX 0 2, .CX 0 1, .CX 4 1,
  .CX 4 5, .CCX 20 5 4, .CX 4 5, .CX 4 1, .CX 1 2, .CX 2 0,
  .CX 3 0, .CX 4 0, .CX 25 20, .CX 30 20, .CX 39 20, .CX 34 20,
  .CCX 20 0 1, .CX 4 0, .CX 3 0, .CX 2 0, .CX 1 3, .CX 24 20,
  .CX 42 20, .CX 26 20, .CX 27 20, .CX 30 20, .CX 39 20, .CX 33 20,
  .CX 35 20, .CX 36 20, .CCX 20 3 1, .CX 1 3, .CX 1 2, .CX 0 4,
  .CX 25 20, .CX 30 20, .CX 39 20, .CX 34 20, .CCX 20 4 0, .CX 0 4,
  .CX 3 1, .CX 5 1, .CX 25 20, .CX 30 20, .CX 39 20, .CX 34 20,
  .CCX 20 1 2, .CX 5 1, .CX 3 1, .CX 23 20, .CX 41 20, .CX 24 20,
  .CX 42 20, .CX 27 20, .CX 29 20, .CX 38 20, .CX 30 20, .CX 39 20,
  .CX 32 20, .CX 33 20, .CX 36 20
]

def primaryShift8_20 : Program := [
  .CX 23 20, .CX 39 20, .CX 25 20, .CX 41 20, .CX 27 20, .CX 29 20,
  .CX 31 20, .CX 33 20, .CX 35 20, .CX 37 20, .CCX 20 0 1, .CCX 20 2 3,
  .CCX 20 4 5, .CCX 20 6 7, .CX 24 20, .CX 40 20, .CX 25 20, .CX 41 20,
  .CX 28 20, .CX 29 20, .CX 32 20, .CX 33 20, .CX 36 20, .CX 37 20,
  .CX 1 0, .CCX 20 0 2, .CX 1 0, .CX 5 4, .CCX 20 4 6, .CX 5 4,
  .CX 23 20, .CX 39 20, .CX 25 20, .CX 41 20, .CX 27 20, .CX 29 20,
  .CX 31 20, .CX 33 20, .CX 35 20, .CX 37 20, .CX 2 3, .CCX 20 1 2,
  .CX 2 3, .CX 6 7, .CCX 20 5 6, .CX 6 7, .CX 23 20, .CX 39 20,
  .CX 26 20, .CX 42 20, .CX 28 20, .CX 29 20, .CX 31 20, .CX 34 20,
  .CX 36 20, .CX 37 20, .CX 1 0, .CX 2 0, .CX 3 0, .CCX 20 0 4,
  .CX 3 0, .CX 2 0, .CX 1 0, .CX 23 20, .CX 39 20, .CX 27 20,
  .CX 31 20, .CX 35 20, .CX 3 1, .CX 4 5, .CCX 20 1 4, .CX 4 5,
  .CX 3 1, .CX 24 20, .CX 40 20, .CX 28 20, .CX 32 20, .CX 36 20,
  .CX 3 2, .CX 4 6, .CCX 20 2 4, .CX 4 6, .CX 3 2, .CX 25 20,
  .CX 41 20, .CX 29 20, .CX 33 20, .CX 37 20, .CX 4 5, .CX 4 6,
  .CX 4 7, .CCX 20 3 4, .CX 4 7, .CX 4 6, .CX 4 5, .CX 26 20,
  .CX 42 20, .CX 27 20, .CX 28 20, .CX 29 20, .CX 34 20, .CX 35 20,
  .CX 36 20, .CX 37 20
]

def order11_2047_20 : Program := [
  .CX 9 8, .CX 8 9, .CX 8 7, .CX 8 6, .CX 8 4, .CX 8 2,
  .CX 8 1, .CX 8 0, .CX 7 8, .CX 7 1, .CX 8 7, .CX 6 9,
  .CX 6 8, .CX 6 7, .CX 6 4, .CX 6 3, .CX 6 2, .CX 7 6,
  .CX 5 3, .CX 5 0, .CX 4 9, .CX 4 3, .CX 9 4, .CX 3 8,
  .CX 3 5, .CX 5 3, .CX 2 8, .CX 2 7, .CX 7 2, .CX 1 9,
  .CX 1 8, .CX 1 6, .CX 6 1, .CX 0 9, .CX 0 8, .CX 0 6,
  .CX 0 4, .CX 0 3, .CX 0 1, .CX 1 0, .CX 24 20, .CX 25 20,
  .CX 26 20, .CX 30 20, .CX 31 20, .CX 32 20, .CX 35 20, .CX 36 20,
  .CX 37 20, .CX 41 20, .CX 42 20, .CCX 20 7 2, .CCX 20 8 3, .CCX 20 9 4,
  .CX 23 20, .CX 26 20, .CX 27 20, .CX 30 20, .CX 34 20, .CX 37 20,
  .CX 38 20, .CX 41 20, .CCX 20 5 0, .CCX 20 6 1, .CX 9 8, .CX 9 6,
  .CX 9 4, .CX 9 3, .CX 9 1, .CX 8 3, .CX 8 2, .CX 8 1,
  .CX 7 8, .CX 7 6, .CX 7 4, .CX 7 2, .CX 7 1, .CX 6 9,
  .CX 6 8, .CX 6 7, .CX 6 4, .CX 6 3, .CX 6 2, .CX 6 1,
  .CX 7 6, .CX 5 9, .CX 5 8, .CX 5 7, .CX 5 4, .CX 7 5,
  .CX 4 5, .CX 4 2, .CX 5 4, .CX 3 9, .CX 3 8, .CX 3 7,
  .CX 3 2, .CX 3 1, .CX 7 3, .CX 2 9, .CX 2 8, .CX 2 6,
  .CX 2 1, .CX 6 2, .CX 1 9, .CX 1 8, .CX 1 7, .CX 1 6,
  .CX 1 2, .CX 2 1, .CX 0 8, .CX 0 6, .CX 0 3, .CX 0 2,
  .CX 2 0, .CX 24 20, .CX 26 20, .CX 28 20, .CX 30 20, .CX 31 20,
  .CX 35 20, .CX 37 20, .CX 39 20, .CX 41 20, .CX 42 20, .CCX 20 8 3,
  .CCX 20 9 4, .CX 23 20, .CX 26 20, .CX 27 20, .CX 30 20, .CX 34 20,
  .CX 37 20, .CX 38 20, .CX 41 20, .CCX 20 5 0, .CCX 20 6 1, .CCX 20 7 2,
  .CX 23 20, .CX 25 20, .CX 26 20, .CX 27 20, .CX 28 20, .CX 30 20,
  .CX 32 20, .CX 34 20, .CX 36 20, .CX 37 20, .CX 38 20, .CX 39 20,
  .CX 41 20, .CX 9 4, .CX 9 0, .CX 8 9, .CX 8 5, .CX 8 3,
  .CX 7 2, .CX 7 1, .CX 7 0, .CX 6 5, .CX 5 9, .CX 5 0,
  .CX 9 5, .CX 4 8, .CX 4 7, .CX 4 3, .CX 4 0, .CX 7 4,
  .CX 3 9, .CX 3 8, .CX 3 7, .CX 3 5, .CX 3 4, .CX 3 2,
  .CX 3 1, .CX 3 0, .CX 4 3, .CX 2 4, .CX 2 1, .CX 2 0,
  .CX 4 2, .CX 1 8, .CX 1 7, .CX 1 5, .CX 1 4, .CX 1 3,
  .CX 1 2, .CX 1 0, .CX 0 9, .CCX 20 0 1, .CX 7 0, .CX 6 0,
  .CX 5 0, .CX 4 7, .CX 4 1, .CX 1 4, .CX 1 0, .CX 4 1,
  .CX 0 7, .CX 7 0, .CCX 20 0 1, .CX 9 8, .CX 9 0, .CX 8 9,
  .CX 9 8, .CX 3 9, .CX 3 8, .CX 3 7, .CX 3 6, .CX 3 5,
  .CX 3 4, .CX 3 2, .CX 3 1, .CX 2 9, .CX 2 8, .CX 2 7,
  .CX 2 6, .CX 2 5, .CX 2 4, .CX 2 3, .CX 2 1, .CX 1 3,
  .CX 1 0, .CX 3 1, .CX 0 8, .CX 8 0, .CCX 20 0 1, .CX 9 8,
  .CX 9 7, .CX 9 5, .CX 9 4, .CX 9 3, .CX 9 1, .CX 9 0,
  .CX 8 9, .CX 8 3, .CX 7 8, .CX 7 5, .CX 6 9, .CX 9 6,
  .CX 5 6, .CX 6 5, .CX 4 9, .CX 4 5, .CX 4 2, .CX 4 1,
  .CX 4 0, .CX 5 4, .CX 3 9, .CX 3 8, .CX 3 5, .CX 3 2,
  .CX 3 1, .CX 5 3, .CX 2 9, .CX 2 8, .CX 2 6, .CX 2 5,
  .CX 5 2, .CX 1 9, .CX 1 8, .CX 1 5, .CX 1 4, .CX 1 3,
  .CX 1 2, .CX 2 1, .CX 0 9, .CX 0 4, .CX 4 0, .CX 23 20,
  .CX 24 20, .CX 29 20, .CX 30 20, .CX 32 20, .CX 34 20, .CX 35 20,
  .CX 40 20, .CX 41 20, .CCX 20 5 0, .CCX 20 6 1, .CCX 20 7 2, .CX 23 20,
  .CX 26 20, .CX 27 20, .CX 30 20, .CX 34 20, .CX 37 20, .CX 38 20,
  .CX 41 20, .CCX 20 8 3, .CCX 20 9 4, .CX 9 7, .CX 9 5, .CX 8 6,
  .CX 8 5, .CX 8 4, .CX 8 1, .CX 8 0, .CX 7 9, .CX 7 8,
  .CX 7 5, .CX 7 3, .CX 6 9, .CX 9 6, .CX 5 9, .CX 5 8,
  .CX 5 1, .CX 5 0, .CX 8 5, .CX 4 7, .CX 4 6, .CX 4 3,
  .CX 4 1, .CX 4 0, .CX 6 4, .CX 3 9, .CX 3 8, .CX 3 7,
  .CX 3 4, .CX 3 1, .CX 2 8, .CX 2 3, .CX 3 2, .CX 1 8,
  .CX 1 5, .CX 1 0, .CX 5 1, .CX 0 9, .CX 0 8, .CX 24 20,
  .CX 26 20, .CX 28 20, .CX 30 20, .CX 31 20, .CX 35 20, .CX 37 20,
  .CX 39 20, .CX 41 20, .CX 42 20, .CCX 20 5 0, .CCX 20 6 1, .CCX 20 7 2,
  .CCX 20 8 3, .CCX 20 9 4, .CX 9 6, .CX 9 4, .CX 9 1, .CX 8 7,
  .CX 8 3, .CX 8 2, .CX 7 8, .CX 7 2, .CX 8 7, .CX 6 9,
  .CX 6 1, .CX 9 6, .CX 5 9, .CX 5 8, .CX 5 7, .CX 5 6,
  .CX 5 0, .CX 4 5, .CX 4 3, .CX 4 2, .CX 4 1, .CX 4 0,
  .CX 5 4, .CX 3 6, .CX 3 5, .CX 3 4, .CX 3 2, .CX 3 1,
  .CX 3 0, .CX 4 3, .CX 2 7, .CX 2 6, .CX 2 5, .CX 2 4,
  .CX 2 3, .CX 2 1, .CX 2 0, .CX 3 2, .CX 1 8, .CX 1 7,
  .CX 1 6, .CX 1 5, .CX 1 4, .CX 1 3, .CX 1 2, .CX 1 0,
  .CX 2 1, .CX 0 9, .CX 0 8, .CX 0 7, .CX 0 6, .CX 0 5,
  .CX 0 4, .CX 0 3, .CX 0 2, .CX 0 1, .CX 1 0, .CX 23 20,
  .CX 26 20, .CX 28 20, .CX 29 20, .CX 31 20, .CX 32 20, .CX 34 20,
  .CX 37 20, .CX 39 20, .CX 40 20, .CX 42 20
]

def order13_8191_20 : Program := [
  .CX 11 10, .CX 11 9, .CX 11 8, .CX 11 7, .CX 11 6, .CX 11 0,
  .CX 10 11, .CX 10 6, .CX 10 5, .CX 10 3, .CX 10 1, .CX 11 10,
  .CX 9 10, .CX 9 5, .CX 9 2, .CX 10 9, .CX 8 9, .CX 8 7,
  .CX 8 4, .CX 8 3, .CX 9 8, .CX 7 9, .CX 7 4, .CX 9 7,
  .CX 6 11, .CX 6 5, .CX 11 6, .CX 5 10, .CX 10 5, .CX 4 8,
  .CX 8 4, .CX 3 6, .CX 6 3, .CX 2 4, .CX 4 2, .CX 1 2,
  .CX 2 1, .CX 22 20, .CX 24 20, .CX 25 20, .CX 27 20, .CX 29 20,
  .CX 31 20, .CX 33 20, .CX 35 20, .CX 37 20, .CX 38 20, .CX 40 20,
  .CX 42 20, .CCX 20 0 1, .CCX 20 2 3, .CCX 20 4 5, .CCX 20 6 7, .CCX 20 8 9,
  .CCX 20 10 11, .CX 11 8, .CX 11 6, .CX 11 4, .CX 11 2, .CX 10 11,
  .CX 10 9, .CX 10 8, .CX 11 10, .CX 9 11, .CX 9 10, .CX 9 8,
  .CX 10 9, .CX 8 9, .CX 8 7, .CX 8 6, .CX 9 8, .CX 7 9,
  .CX 7 8, .CX 7 6, .CX 8 7, .CX 6 7, .CX 6 5, .CX 6 4,
  .CX 7 6, .CX 5 7, .CX 5 6, .CX 5 4, .CX 6 5, .CX 4 5,
  .CX 4 3, .CX 4 2, .CX 5 4, .CX 3 5, .CX 3 4, .CX 3 2,
  .CX 4 3, .CX 2 3, .CX 2 1, .CX 2 0, .CX 3 2, .CX 1 3,
  .CX 1 2, .CX 1 0, .CX 2 1, .CX 23 20, .CX 24 20, .CX 25 20,
  .CX 28 20, .CX 29 20, .CX 32 20, .CX 33 20, .CX 36 20, .CX 37 20,
  .CX 38 20, .CX 41 20, .CX 42 20, .CCX 20 0 1, .CCX 20 2 3, .CCX 20 4 5,
  .CCX 20 6 7, .CCX 20 8 9, .CCX 20 10 11, .CX 11 8, .CX 11 7, .CX 11 5,
  .CX 11 3, .CX 11 1, .CX 10 11, .CX 10 9, .CX 10 8, .CX 10 7,
  .CX 10 6, .CX 9 11, .CX 9 10, .CX 9 8, .CX 10 9, .CX 8 9,
  .CX 8 7, .CX 8 6, .CX 8 5, .CX 8 4, .CX 7 9, .CX 7 8,
  .CX 7 6, .CX 8 7, .CX 6 7, .CX 6 5, .CX 6 4, .CX 6 3,
  .CX 6 2, .CX 5 7, .CX 5 6, .CX 5 4, .CX 6 5, .CX 4 5,
  .CX 4 3, .CX 4 2, .CX 4 1, .CX 4 0, .CX 3 5, .CX 3 4,
  .CX 3 2, .CX 4 3, .CX 2 3, .CX 2 1, .CX 1 3, .CX 1 2,
  .CX 1 0, .CX 2 1, .CX 23 20, .CX 25 20, .CX 26 20, .CX 28 20,
  .CX 31 20, .CX 33 20, .CX 34 20, .CX 36 20, .CX 38 20, .CX 39 20,
  .CX 41 20, .CCX 20 0 1, .CCX 20 2 3, .CCX 20 4 5, .CCX 20 6 7, .CCX 20 8 9,
  .CCX 20 10 11, .CX 11 10, .CX 11 7, .CX 11 6, .CX 10 11, .CX 10 7,
  .CX 10 6, .CX 10 3, .CX 10 2, .CX 9 10, .CX 9 7, .CX 9 4,
  .CX 9 2, .CX 9 1, .CX 8 9, .CX 8 5, .CX 8 1, .CX 7 11,
  .CX 7 10, .CX 7 6, .CX 10 7, .CX 6 7, .CX 6 3, .CX 6 2,
  .CX 6 1, .CX 6 0, .CX 5 9, .CX 5 8, .CX 5 4, .CX 8 5,
  .CX 4 5, .CX 4 2, .CX 5 4, .CX 3 7, .CX 3 6, .CX 3 2,
  .CX 6 3, .CX 2 4, .CX 4 2, .CX 1 2, .CX 1 0, .CX 2 1,
  .CX 22 20, .CX 25 20, .CX 28 20, .CX 29 20, .CX 30 20, .CX 31 20,
  .CX 34 20, .CX 35 20, .CX 38 20, .CX 41 20, .CX 42 20, .CCX 20 0 1,
  .CCX 20 2 3, .CCX 20 4 5, .CCX 20 6 7, .CCX 20 8 9, .CCX 20 10 11, .CX 11 9,
  .CX 11 8, .CX 11 5, .CX 11 2, .CX 11 0, .CX 10 9, .CX 10 8,
  .CX 10 6, .CX 10 3, .CX 10 2, .CX 10 1, .CX 10 0, .CX 9 10,
  .CX 9 8, .CX 9 6, .CX 9 3, .CX 9 2, .CX 10 9, .CX 8 11,
  .CX 8 6, .CX 11 8, .CX 7 8, .CX 7 6, .CX 7 1, .CX 7 0,
  .CX 8 7, .CX 6 10, .CX 10 6, .CX 5 11, .CX 5 9, .CX 5 8,
  .CX 5 7, .CX 5 6, .CX 5 3, .CX 5 1, .CX 4 11, .CX 4 9,
  .CX 4 8, .CX 4 7, .CX 4 6, .CX 4 5, .CX 4 3, .CX 4 1,
  .CX 5 4, .CX 3 6, .CX 3 2, .CX 6 3, .CX 2 11, .CX 2 9,
  .CX 2 8, .CX 2 7, .CX 2 5, .CX 2 3, .CX 2 1, .CX 3 2,
  .CX 1 8, .CX 1 0, .CX 8 1, .CX 0 11, .CX 0 9, .CX 0 7,
  .CX 0 5, .CX 0 3, .CX 0 1, .CX 1 0, .CX 22 20, .CX 23 20,
  .CX 24 20, .CX 26 20, .CX 27 20, .CX 28 20, .CX 29 20, .CX 34 20,
  .CX 35 20, .CX 36 20, .CX 37 20, .CX 39 20, .CX 40 20, .CX 41 20,
  .CX 42 20, .CCX 20 0 1, .CCX 20 2 3, .CCX 20 4 5, .CCX 20 6 7, .CCX 20 8 9,
  .CCX 20 10 11, .CX 11 9, .CX 11 7, .CX 11 5, .CX 11 3, .CX 11 2,
  .CX 10 11, .CX 10 6, .CX 10 4, .CX 10 3, .CX 10 2, .CX 11 10,
  .CX 9 10, .CX 9 5, .CX 9 4, .CX 10 9, .CX 8 10, .CX 8 5,
  .CX 8 4, .CX 10 8, .CX 7 9, .CX 7 6, .CX 9 7, .CX 6 11,
  .CX 6 4, .CX 6 3, .CX 6 2, .CX 11 6, .CX 5 10, .CX 5 4,
  .CX 10 5, .CX 4 11, .CX 4 3, .CX 4 2, .CX 11 4, .CX 3 11,
  .CX 3 2, .CX 11 3, .CX 1 11, .CX 1 10, .CX 1 9, .CX 1 8,
  .CX 1 7, .CX 1 6, .CX 1 5, .CX 1 4, .CX 1 3, .CX 1 2,
  .CX 1 0, .CX 0 1, .CX 1 0, .CX 22 20, .CX 23 20, .CX 24 20,
  .CX 30 20, .CX 31 20, .CX 32 20, .CX 33 20, .CX 34 20, .CX 35 20,
  .CX 36 20, .CX 37 20
]

def pascalR8Steps20 (mir : Bool) : List R8Step :=
  if mir then [
    ⟨[8, 9, 10, 11, 12, 13, 14, 15], [(1,0), (2,0), (3,0), (4,0), (5,0), (6,0), (7,0)], 0, 8⟩,
    ⟨[7, 8, 9, 10, 11, 12, 13, 14], [(3,1), (5,1), (7,1), (8,9)], 1, 8⟩,
    ⟨[6, 7, 8, 9, 10, 11, 12, 13], [(3,2), (6,2), (7,2), (8,10)], 2, 8⟩,
    ⟨[5, 6, 7, 8, 9, 10, 11, 12], [(7,3), (8,9), (8,10), (8,11)], 3, 8⟩,
    ⟨[4, 5, 6, 7, 8, 9, 10, 11, 20], [(5,4), (6,4), (7,4), (8,12)], 4, 8⟩,
    ⟨[3, 4, 5, 6, 7, 8, 9, 10, 19, 20], [(7,5), (8,9), (8,12), (8,13)], 5, 8⟩,
    ⟨[2, 3, 4, 5, 6, 7, 8, 9, 18, 19, 20], [(7,6), (8,10), (8,12), (8,14)], 6, 8⟩,
    ⟨[1, 2, 3, 4, 5, 6, 7, 8, 17, 18, 19, 20], [(8,9), (8,10), (8,11), (8,12), (8,13), (8,14), (8,15)], 7, 8⟩
  ]
  else [
    ⟨[1, 2, 3, 4, 5, 6, 7, 8, 17, 18, 19, 20], [(1,0), (2,0), (3,0), (4,0), (5,0), (6,0), (7,0)], 0, 8⟩,
    ⟨[2, 3, 4, 5, 6, 7, 8, 9, 18, 19, 20], [(3,1), (5,1), (7,1), (8,9)], 1, 8⟩,
    ⟨[3, 4, 5, 6, 7, 8, 9, 10, 19, 20], [(3,2), (6,2), (7,2), (8,10)], 2, 8⟩,
    ⟨[4, 5, 6, 7, 8, 9, 10, 11, 20], [(7,3), (8,9), (8,10), (8,11)], 3, 8⟩,
    ⟨[5, 6, 7, 8, 9, 10, 11, 12], [(5,4), (6,4), (7,4), (8,12)], 4, 8⟩,
    ⟨[6, 7, 8, 9, 10, 11, 12, 13], [(7,5), (8,9), (8,12), (8,13)], 5, 8⟩,
    ⟨[7, 8, 9, 10, 11, 12, 13, 14], [(7,6), (8,10), (8,12), (8,14)], 6, 8⟩,
    ⟨[8, 9, 10, 11, 12, 13, 14, 15], [(8,9), (8,10), (8,11), (8,12), (8,13), (8,14), (8,15)], 7, 8⟩
  ]

def basisNetwork20 (n : Nat) : List (Nat × Nat) :=
  ((pivots20 n).zipIdx.flatMap (fun (row,i) => elimStep n i row)).reverse

def bilinearOp20 (d : Nat) (triple : Nat × Nat × Nat) : Program :=
  let (xm, tm, om) := triple
  let left := (selected d xm).map (fun i => Instr.CX i 20)
  let right := (selected 21 tm).map (fun k => Instr.CX (22 + k) 21)
  let compute := match selected d om with
    | [] => []
    | j0 :: rest =>
      let fan := rest.map (fun j => Instr.CX (12 + j0) (12 + j))
      fan ++ [Instr.CCX 20 21 (12 + j0)] ++ fan.reverse
  left ++ right ++ compute ++ right.reverse ++ left.reverse

def bilinearErase20 (d : Nat) (mask i : Nat) : Instr :=
  let pairs := (List.range 21).flatMap fun k => (List.range d).filterMap fun j =>
    if mask.testBit (k * d + j) then some (Correction.CZ (22 + k) (12 + j)) else none
  Instr.measureX i [] (.Z (12 + i) :: pairs)

def bilinearCore20 (p : Nat) (mirror : Bool) : Program :=
  let d := fieldDegree p
  let copy := (List.range d).map (fun i => Instr.CX i (12 + i))
  let ops := (products20 p mirror).flatMap (bilinearOp20 d)
  let erase := (List.range d).map (fun i => bilinearErase20 d ((eraseMasks20 p mirror).getD i 0) i)
  let move := (List.range d).flatMap (fun i => [Instr.CX (12 + i) i, Instr.CX i (12 + i)])
  copy ++ ops ++ erase ++ move

def fieldCore20 (p : Nat) (mirror : Bool) : Program :=
  if p == 21 then (if mirror then revCore21_20.reverse else revCore21_20)
  else if p == 31 then (if mirror then revCore31_20.reverse else revCore31_20)
  else if p == 73 then (if mirror then orderNineSix20.reverse else orderNineSix20)
  else if p == 257 then (if mirror then primaryShift8_20.reverse else primaryShift8_20)
  else if p == 2047 then (if mirror then order11_2047_20.reverse else order11_2047_20)
  else if p == 8191 then (if mirror then order13_8191_20.reverse else order13_8191_20)
  else bilinearCore20 p mirror

def fieldPlace20 (n offset q : Nat) : Wire :=
  if q < 12 then offset + q else if q < 22 then n + 21 + (q - 12) else n + (q - 22)

def r8Step20 (n off : Nat) (st : R8Step) : Program :=
  let toggle := st.tags.map (fun k => Instr.CX (n + k) (n + 29))
  let pre := st.pre.map (fun p => Instr.CX (off + p.1) (off + p.2))
  toggle ++ pre ++ [Instr.CCX (n + 29) (off + st.src) (off + st.dst)] ++ pre.reverse ++ toggle.reverse

def pascalR8_20 (n off : Nat) (mir : Bool) : Program :=
  (pascalR8Steps20 mir).flatMap (r8Step20 n off)

def primary20 (n offset p m : Nat) (mirror : Bool) : Program :=
  let d := fieldDegree p
  let scalar := (List.range m).flatMap fun j =>
    renameProgram (fieldPlace20 n (offset + d * j)) (fieldCore20 p mirror)
  let shift := if d == 8 && m == 2 then pascalR8_20 n offset mirror else []
  scalar ++ shift

def components20 (n : Nat) (mirror : Bool) : Nat → List (Nat × Nat) → Program
  | _, [] => []
  | offset, (p,m) :: tail => primary20 n offset p m mirror ++
      components20 n mirror (offset + fieldDegree p * m) tail

def logical20 (n : Nat) (mirror : Bool) : Program :=
  let basis := (basisNetwork20 n).map (fun (i,j) => Instr.CX i j)
  basis ++ components20 n mirror 0 (schedule20 n) ++ basis.reverse

def UsedField20 (p : Nat) : Prop :=
  p = 11 ∨ p = 13 ∨ p = 19 ∨ p = 21 ∨ p = 25 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 47 ∨ p = 55 ∨ p = 59 ∨ p = 61 ∨ p = 67 ∨ p = 73 ∨ p = 87 ∨ p = 91 ∨ p = 97 ∨ p = 103 ∨ p = 109 ∨ p = 115 ∨ p = 117 ∨ p = 257 ∨ p = 2047 ∨ p = 8191

def UsedWidth20 (n : Nat) : Prop :=
  n = 84 ∨ n = 94 ∨ n = 104 ∨ n = 113 ∨ n = 123

def measuredField20 : Nat → Nat × Nat × Nat × Nat
  | 11 => (6,3,272,272)
  | 13 => (6,3,274,274)
  | 19 => (9,4,420,421)
  | 21 => (7,0,117,117)
  | 25 => (9,4,421,420)
  | 31 => (7,0,99,99)
  | 37 => (13,5,666,660)
  | 41 => (13,5,664,674)
  | 47 => (13,5,667,670)
  | 55 => (13,5,647,663)
  | 59 => (13,5,661,675)
  | 61 => (13,5,664,671)
  | 67 => (15,6,882,804)
  | 73 => (13,0,147,147)
  | 87 => (15,6,849,849)
  | 91 => (15,6,839,861)
  | 97 => (15,6,844,874)
  | 103 => (15,6,864,904)
  | 109 => (15,6,865,795)
  | 115 => (15,6,888,896)
  | 117 => (15,6,853,853)
  | 257 => (12,0,104,104)
  | 2047 => (23,0,412,412)
  | 8191 => (30,0,386,386)
  | _ => (0,0,0,0)

def measuredCosts20 : Nat → Nat × Nat × Nat × Nat
  | 84 => (187,32,12224,12162)
  | 94 => (212,50,16601,16631)
  | 104 => (239,62,19764,19716)
  | 113 => (260,61,22042,22079)
  | 123 => (286,71,25664,25731)
  | _ => (0,0,0,0)

/-! ## Exact resource counts (symbolic, < 0.2s total) -/

theorem count_append (a b : Program) : count (a ++ b) = cadd (count a) (count b) := by
  simp only [count, cadd, toffoliCount_append, measurementCount_append, gateSlots_append]

private theorem count_reverse_cxs (p : Program) (h : ∀ i ∈ p, match i with | .CX _ _ => True | _ => False) :
    count p.reverse = count p := by
  induction p with
  | nil => rfl
  | cons i tail ih =>
    have hi := h i (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases i with
    | CX c t =>
      rw [List.reverse_cons, count_append, ht]
      simp only [count, cadd, toffoliCount, measurementCount, gateSlots, instructionSlots,
        List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
      congr 1; omega
    | _ => exact hi.elim

theorem count_rename (f : Wire → Wire) (p : Program) : count (renameProgram f p) = count p := by
  have hs : gateSlots (renameProgram f p) = gateSlots p := by
    induction p with
    | nil => rfl
    | cons i tail ih =>
      simp only [renameProgram, List.map_cons, gateSlots, List.sum_cons] at ih ⊢
      have h1 : instructionSlots (renameInstr f i) = instructionSlots i := by
        cases i <;> simp [renameInstr, instructionSlots]
      rw [h1, ih]
  simp only [count, (renameProgram_counts f p).1, (renameProgram_counts f p).2, hs]

theorem count_map_cx {α : Type} (f g : α → Wire) (xs : List α) :
    count (xs.map (fun x => Instr.CX (f x) (g x))) = ⟨0, 0, xs.length⟩ := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    simp only [List.map_cons, count, toffoliCount, measurementCount, gateSlots, instructionSlots,
      List.sum_cons, List.length_cons] at ih ⊢
    obtain ⟨h1, h2, h3⟩ := Count.mk.inj ih
    rw [h1, h2, h3]
    congr 1; omega

theorem count_map_cx_rev {α : Type} (f g : α → Wire) (xs : List α) :
    count (xs.map (fun x => Instr.CX (f x) (g x))).reverse = ⟨0, 0, xs.length⟩ := by
  rw [count_reverse_cxs _ (fun i hi => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi; trivial), count_map_cx]

private theorem count_flatMap {α : Type} (f : α → Program) (g : α → Count)
    (h : ∀ x, count (f x) = g x) (xs : List α) :
    count (xs.flatMap f) = csumBy g xs := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    simp only [List.flatMap_cons, csumBy, count_append, h, ih]

private def popCount (n mask : Nat) : Nat := (selected n mask).length

private def bilinearOpPrice (d : Nat) (triple : Nat × Nat × Nat) : Count :=
  let (xm, tm, om) := triple
  let lx := popCount d xm
  let lt := popCount 21 tm
  let lo := popCount d om
  match selected d om with
  | [] => ⟨0, 0, 2 * lx + 2 * lt⟩
  | _ :: _ => ⟨1, 0, 2 * lx + 2 * lt + 2 * (lo - 1) + 1⟩

private theorem bilinearOp20_count (d : Nat) (triple : Nat × Nat × Nat) :
    count (bilinearOp20 d triple) = bilinearOpPrice d triple := by
  obtain ⟨xm, tm, om⟩ := triple
  unfold bilinearOp20 bilinearOpPrice popCount
  rw [count_append, count_append, count_append, count_append,
    count_map_cx, count_map_cx, count_map_cx_rev, count_map_cx_rev]
  cases h : selected d om with
  | nil =>
    simp only [h, count, cadd, toffoliCount, measurementCount, gateSlots, List.map_nil, List.sum_nil]
    congr 1; omega
  | cons j0 rest =>
    rw [count_append, count_append, count_map_cx, count_map_cx_rev]
    have hccx : count [Instr.CCX 20 21 (12 + j0)] = ⟨1, 0, 1⟩ := rfl
    rw [hccx]
    simp only [h, cadd, List.length_cons, Nat.add_sub_cancel]
    congr 1; omega

private def eraseMaskCount (d mask : Nat) : Nat :=
  ((List.range 21).map fun k => ((List.range d).filter fun j => mask.testBit (k * d + j)).length).sum

private theorem filterMap_some_len {α β : Type} (p : α → Bool) (f : α → β) (xs : List α) :
    (xs.filterMap (fun x => if p x then some (f x) else none)).length = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp [hp, ih]

private theorem count_measureX (i : Wire) (c2 : List Correction) :
    count [Instr.measureX i [] c2] = ⟨0, 1, 1 + c2.length⟩ := by
  simp [count, toffoliCount, measurementCount, gateSlots, instructionSlots]

private theorem bilinearErase20_count (d : Nat) (masks : List Nat) (xs : List Nat) :
    count (xs.map (fun i => bilinearErase20 d (masks.getD i 0) i)) =
      csumBy (fun i => ⟨0, 1, 2 + eraseMaskCount d (masks.getD i 0)⟩) xs := by
  induction xs with
  | nil => rfl
  | cons i tail ih =>
    have h1 : count [bilinearErase20 d (masks.getD i 0) i] = ⟨0, 1, 2 + eraseMaskCount d (masks.getD i 0)⟩ := by
      unfold bilinearErase20
      rw [count_measureX]
      have hmap : ((List.range 21).flatMap fun k => (List.range d).filterMap fun j =>
          if ((masks.getD i 0)).testBit (k * d + j) then some (Correction.CZ (22 + k) (12 + j)) else none).length =
          eraseMaskCount d (masks.getD i 0) := by
        unfold eraseMaskCount
        rw [List.length_flatMap]
        congr 1
        apply List.map_congr_left
        intro k _
        exact filterMap_some_len _ _ _
      simp only [List.length_cons, hmap]
      exact congrArg (Count.mk 0 1) (by omega)
    change count ([bilinearErase20 d (masks.getD i 0) i] ++ tail.map (fun i => bilinearErase20 d (masks.getD i 0) i)) = _
    rw [count_append, h1, ih]
    rfl

private theorem bilinearCore20_count (p : Nat) (mir : Bool) :
    count (bilinearCore20 p mir) =
      cadd (⟨0, 0, fieldDegree p⟩)
        (cadd (csumBy (bilinearOpPrice (fieldDegree p)) (products20 p mir))
          (cadd (csumBy (fun i => ⟨0, 1, 2 + eraseMaskCount (fieldDegree p) ((eraseMasks20 p mir).getD i 0)⟩)
              (List.range (fieldDegree p)))
            (csumBy (fun _ => ⟨0, 0, 2⟩) (List.range (fieldDegree p))))) := by
  unfold bilinearCore20
  have hmv : count ((List.range (fieldDegree p)).flatMap fun i => [Instr.CX (12 + i) i, Instr.CX i (12 + i)]) =
      csumBy (fun _ => ⟨0, 0, 2⟩) (List.range (fieldDegree p)) :=
    count_flatMap (fun i => [Instr.CX (12 + i) i, Instr.CX i (12 + i)]) (fun _ => ⟨0, 0, 2⟩) (fun _ => rfl) _
  rw [count_append, count_append, count_append, count_map_cx, List.length_range,
    count_flatMap _ _ (bilinearOp20_count _), bilinearErase20_count, hmv]
  simp only [cadd]
  congr 1 <;> omega

def fieldPrice20 (p : Nat) (mir : Bool) : Count :=
  let x := measuredField20 p
  ⟨x.1, x.2.1, if mir then x.2.2.2 else x.2.2.1⟩

def r8StepPrice20 (st : R8Step) : Count :=
  ⟨1, 0, 2 * st.tags.length + 2 * st.pre.length + 1⟩

def r8Price20 (mir : Bool) : Count := csumBy r8StepPrice20 (pascalR8Steps20 mir)

def partsPrice20 (mir : Bool) (parts : List (Nat × Nat)) : Count :=
  csumBy (fun (p,m) =>
    cadd (cscale m (fieldPrice20 p mir))
      (if fieldDegree p == 8 && m == 2 then r8Price20 mir else czero)) parts

def listedPrice20 (n : Nat) (mir : Bool) : Count :=
  let z := measuredCosts20 n
  ⟨z.1, z.2.1, if mir then z.2.2.2 else z.2.2.1⟩

private theorem field20_count_rev (p : Nat) (hp : p = 21 ∨ p = 31 ∨ p = 73 ∨ p = 257 ∨ p = 2047 ∨ p = 8191) (mir : Bool) :
    count (fieldCore20 p mir) = fieldPrice20 p mir := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> cases mir <;> decide +kernel

theorem field20_count (p : Nat) (hp : UsedField20 p) (mir : Bool) :
    count (fieldCore20 p mir) = fieldPrice20 p mir := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact field20_count_rev _ (by decide) mir
    | (change count (bilinearCore20 _ mir) = _; rw [bilinearCore20_count]; cases mir <;> decide +kernel)

private theorem r8Step20_count (n off : Nat) (st : R8Step) :
    count (r8Step20 n off st) = r8StepPrice20 st := by
  unfold r8Step20 r8StepPrice20
  have hccx : count [Instr.CCX (n + 29) (off + st.src) (off + st.dst)] = ⟨1, 0, 1⟩ := rfl
  rw [count_append, count_append, count_append, count_append,
    count_map_cx, count_map_cx, count_map_cx_rev, count_map_cx_rev, hccx]
  simp only [cadd]
  congr 1; omega

private theorem pascalR8_20_count (n off : Nat) (mir : Bool) :
    count (pascalR8_20 n off mir) = r8Price20 mir :=
  count_flatMap _ _ (r8Step20_count n off) _

private theorem primary20_count (n off p m : Nat) (mir : Bool)
    (hf : count (fieldCore20 p mir) = fieldPrice20 p mir) :
    count (primary20 n off p m mir) =
      cadd (cscale m (fieldPrice20 p mir))
        (if fieldDegree p == 8 && m == 2 then r8Price20 mir else czero) := by
  have hsc : ∀ (k : Nat) (o : Nat),
      count ((List.range k).flatMap fun j =>
        renameProgram (fieldPlace20 n (o + fieldDegree p * j)) (fieldCore20 p mir)) =
      cscale k (fieldPrice20 p mir) := by
    intro k; induction k with
    | zero => intro _; simp [cscale, count, toffoliCount, measurementCount, gateSlots]
    | succ k ih =>
      intro o
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, count_append, ih, count_rename, hf]
      simp only [cscale, cadd, Nat.succ_mul]
  unfold primary20
  rw [count_append, hsc]
  split_ifs with h
  · rw [pascalR8_20_count]
  · rfl

private theorem components20_count (n : Nat) (mir : Bool) (off : Nat) (parts : List (Nat × Nat))
    (h : ∀ pair ∈ parts, count (fieldCore20 pair.1 mir) = fieldPrice20 pair.1 mir) :
    count (components20 n mir off parts) = partsPrice20 mir parts := by
  induction parts generalizing off with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨p, m⟩ := pair
    simp only [components20, partsPrice20, csumBy, count_append]
    rw [primary20_count n off p m mir (h (p, m) (List.mem_cons_self ..)),
      ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.schedule20_fields
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.elimStep_len
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.map_zipIdx_fst
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.basis20_len
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.logical20_metrics
/-! ## Physical soundness & wire-range bounds (`Fits (· < n + 31)`) -/

def fieldScope20 (d q : Nat) : Prop := q < d ∨ (12 ≤ q ∧ q < 43)

theorem fits_append {P : Wire → Prop} {a b : Program} (ha : Fits P a) (hb : Fits P b) :
    Fits P (a ++ b) := fun i hi => (List.mem_append.mp hi).elim (ha i) (hb i)

theorem fits_reverse {P : Wire → Prop} {a : Program} (ha : Fits P a) :
    Fits P a.reverse := fun i hi => ha i (List.mem_reverse.mp hi)

private theorem fits_nil {P : Wire → Prop} : Fits P [] := fun _ h => (List.not_mem_nil h).elim

private theorem fits_flatMap {α : Type} {P : Wire → Prop} {f : α → Program} {xs : List α}
    (h : ∀ x ∈ xs, Fits P (f x)) : Fits P (xs.flatMap f) := by
  intro i hi
  obtain ⟨x, hx, hix⟩ := List.mem_flatMap.mp hi
  exact h x hx i hix

theorem support {S : Wire → Prop} {p : Program} (h : Fits S p) : ∀ q ∈ wires p, S q := by
  induction p with
  | nil => simp [wires]
  | cons i p ih =>
    intro q hq
    rcases Finset.mem_union.mp hq with a | a
    · exact (h i (by simp)).2 q a
    · exact ih (fun j hj => h j (List.mem_cons_of_mem i hj)) q a

theorem fits_rename {P Q : Wire → Prop} {f : Wire → Wire} {pr : Program}
    (hf : Fits P pr) (hmap : ∀ q, P q → Q (f q))
    (hinj : ∀ a, P a → ∀ b, P b → f a = f b → a = b) :
    Fits Q (renameProgram f pr) := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  obtain ⟨hp, hq⟩ := hf j hj
  constructor
  · cases j with
    | X t => trivial
    | measureX t c1 c2 => trivial
    | CX c t =>
      intro heq
      exact hp (hinj c (hq c (by simp [Instr.wires])) t (hq t (by simp [Instr.wires])) heq)
    | CCX a b t =>
      have sa := hq a (by simp [Instr.wires])
      have sb := hq b (by simp [Instr.wires])
      have st := hq t (by simp [Instr.wires])
      exact ⟨fun h => hp.1 (hinj a sa t st h), fun h => hp.2 (hinj b sb t st h)⟩
  · intro q hqm
    rw [renameInstr_support, Finset.mem_image] at hqm
    obtain ⟨w, hw, rfl⟩ := hqm
    exact hmap w (hq w hw)

private theorem mem_selected {n mask q : Nat} (h : q ∈ selected n mask) : q < n ∧ mask.testBit q = true := by
  simp only [selected, List.mem_filter, List.mem_range] at h
  exact h

private theorem correctionWires_forall {P : Wire → Prop} {cs : List Correction}
    (h : ∀ c ∈ cs, match c with | .Z t => P t | .CZ a b => P a ∧ P b) :
    ∀ q ∈ correctionWires cs, P q := by
  induction cs with
  | nil => intro _ hq; simp [correctionWires] at hq
  | cons c tail ih =>
    intro q hq
    have hc := h c (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases c with
    | Z t =>
      simp only [correctionWires, Finset.mem_union, Finset.mem_singleton] at hq
      rcases hq with rfl | hq
      · exact hc
      · exact ht q hq
    | CZ a b =>
      simp only [correctionWires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with (rfl | rfl) | hq
      · exact hc.1
      · exact hc.2
      · exact ht q hq

private theorem bilinearCore20_fits (p : Nat) (hd : fieldDegree p ≤ 8) (mir : Bool) :
    Fits (fieldScope20 (fieldDegree p)) (bilinearCore20 p mir) := by
  set d := fieldDegree p
  have hcopy : Fits (fieldScope20 d) ((List.range d).map (fun i => Instr.CX i (12 + i))) := by
    intro g hg; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hi
    refine ⟨by simp [RecordedQuantum.PhysicalInstr, ProperGate], fun q hq => ?_⟩
    simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> (unfold fieldScope20; unfold Wire at *; omega)
  have hop : ∀ triple, Fits (fieldScope20 d) (bilinearOp20 d triple) := by
    intro ⟨xm, tm, om⟩
    have hl : Fits (fieldScope20 d) ((selected d xm).map (fun i => Instr.CX i 20)) := by
      intro g hg; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; have := (mem_selected hi).1
      refine ⟨by simp [RecordedQuantum.PhysicalInstr, ProperGate]; unfold Wire at *; omega, fun q hq => ?_⟩
      simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> (unfold fieldScope20; unfold Wire at *; omega)
    have hr : Fits (fieldScope20 d) ((selected 21 tm).map (fun k => Instr.CX (22 + k) 21)) := by
      intro g hg; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg; have := (mem_selected hk).1
      refine ⟨by simp [RecordedQuantum.PhysicalInstr, ProperGate]; unfold Wire at *; omega, fun q hq => ?_⟩
      simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> (unfold fieldScope20; unfold Wire at *; omega)
    have hc : Fits (fieldScope20 d) (match selected d om with
      | [] => []
      | j0 :: rest =>
        let fan := rest.map (fun j => Instr.CX (12 + j0) (12 + j))
        fan ++ [Instr.CCX 20 21 (12 + j0)] ++ fan.reverse) := by
      have hnd : (selected d om).Nodup := (List.nodup_range).filter _
      cases hs : selected d om with
      | nil => exact fits_nil
      | cons j0 rest =>
        rw [hs, List.nodup_cons] at hnd
        have hj0 : j0 < d := (mem_selected (hs ▸ List.mem_cons_self ..)).1
        have hfan : Fits (fieldScope20 d) (rest.map (fun j => Instr.CX (12 + j0) (12 + j))) := by
          intro g hg; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
          have hjd : j < d := (mem_selected (hs ▸ List.mem_cons_of_mem _ hj)).1
          have hne : j0 ≠ j := fun e => hnd.1 (e ▸ hj)
          refine ⟨by simp [RecordedQuantum.PhysicalInstr, ProperGate]; omega, fun q hq => ?_⟩
          simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> (unfold fieldScope20; unfold Wire at *; omega)
        have hccx : Fits (fieldScope20 d) [Instr.CCX 20 21 (12 + j0)] := by
          intro g hg; simp only [List.mem_singleton] at hg; subst hg
          refine ⟨by simp [RecordedQuantum.PhysicalInstr, ProperGate]; unfold Wire at *; omega, fun q hq => ?_⟩
          simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> (unfold fieldScope20; unfold Wire at *; omega)
        exact fits_append (fits_append hfan hccx) (fits_reverse hfan)
    exact fits_append (fits_append (fits_append (fits_append hl hr) hc) (fits_reverse hr)) (fits_reverse hl)
  have herase : Fits (fieldScope20 d) ((List.range d).map (fun i => bilinearErase20 d ((eraseMasks20 p mir).getD i 0) i)) := by
    intro g hg; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hi
    unfold bilinearErase20
    refine ⟨trivial, fun q hq => ?_⟩
    simp only [Instr.wires, correctionWires, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | hq
    · exact Or.inl hi
    · unfold fieldScope20; unfold Wire at *; omega
    · refine correctionWires_forall (fun c hc => ?_) q hq
      simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range] at hc
      obtain ⟨k, hk, j, hj, hite⟩ := hc
      split_ifs at hite with hbit
      · simp only [Option.some.injEq] at hite; subst hite
        exact ⟨by unfold fieldScope20; unfold Wire at *; omega, by unfold fieldScope20; unfold Wire at *; omega⟩
  have hmove : Fits (fieldScope20 d) ((List.range d).flatMap (fun i => [Instr.CX (12 + i) i, Instr.CX i (12 + i)])) := by
    apply fits_flatMap; intro i hi; rw [List.mem_range] at hi
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · refine ⟨by simp [RecordedQuantum.PhysicalInstr, ProperGate], fun q hq => ?_⟩
      simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> (unfold fieldScope20; unfold Wire at *; omega)
    · refine ⟨by simp [RecordedQuantum.PhysicalInstr, ProperGate], fun q hq => ?_⟩
      simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> (unfold fieldScope20; unfold Wire at *; omega)
  exact fits_append (fits_append (fits_append hcopy (fits_flatMap (fun t _ => hop t))) herase) hmove

private def revCoreGood (d : Nat) (pr : Program) : Bool :=
  pr.all fun i =>
    let okW := fun w => w < d || (12 <= w && w < 43)
    match i with
    | .X t => okW t
    | .CX c t => okW c && okW t && c != t
    | .CCX a b t => okW a && okW b && okW t && a != t && b != t
    | _ => false

private theorem revCores_good :
    revCoreGood 4 revCore21_20 = true ∧
    revCoreGood 4 revCore31_20 = true ∧
    revCoreGood 6 orderNineSix20 = true ∧
    revCoreGood 8 primaryShift8_20 = true ∧
    revCoreGood 10 order11_2047_20 = true ∧
    revCoreGood 12 order13_8191_20 = true := by decide +kernel

private theorem fits_of_revCoreGood {d : Nat} {pr : Program} (h : revCoreGood d pr = true) :
    Fits (fieldScope20 d) pr := by
  have hall := List.all_eq_true.mp h
  intro i hi
  have hg := hall i hi
  have toS : ∀ w, (decide (w < d) || (decide (12 ≤ w) && decide (w < 43))) = true → fieldScope20 d w := by
    intro w hw; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hw; exact hw
  cases i with
  | X t =>
    refine ⟨trivial, fun q hq => ?_⟩
    simp only [Instr.wires, Finset.mem_singleton] at hq; subst hq; exact toS _ hg
  | CX c t =>
    simp only [Bool.and_eq_true, bne_iff_ne] at hg
    refine ⟨hg.2, fun q hq => ?_⟩
    simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact toS _ hg.1.1
    · exact toS _ hg.1.2
  | CCX a b t =>
    simp only [Bool.and_eq_true, bne_iff_ne] at hg
    refine ⟨⟨hg.1.2, hg.2⟩, fun q hq => ?_⟩
    simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact toS _ hg.1.1.1.1
    · exact toS _ hg.1.1.1.2
    · exact toS _ hg.1.1.2
  | measureX _ _ _ => simp at hg

private theorem used_degree20 (p : Nat) (hp : UsedField20 p) : 0 < fieldDegree p ∧ fieldDegree p ≤ 12 := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem fits_core20 (p : Nat) (hp : UsedField20 p) (mir : Bool) :
    Fits (fieldScope20 (fieldDegree p)) (fieldCore20 p mir) := by
  have hd := (used_degree20 p hp).2
  unfold fieldCore20
  by_cases h21 : p = 21
  · subst h21; cases mir
    · exact fits_of_revCoreGood revCores_good.1
    · exact fits_reverse (fits_of_revCoreGood revCores_good.1)
  · by_cases h31 : p = 31
    · subst h31; cases mir
      · exact fits_of_revCoreGood revCores_good.2.1
      · exact fits_reverse (fits_of_revCoreGood revCores_good.2.1)
    · by_cases h73 : p = 73
      · subst h73; cases mir
        · exact fits_of_revCoreGood revCores_good.2.2.1
        · exact fits_reverse (fits_of_revCoreGood revCores_good.2.2.1)
      · by_cases h257 : p = 257
        · subst h257; cases mir
          · exact fits_of_revCoreGood revCores_good.2.2.2.1
          · exact fits_reverse (fits_of_revCoreGood revCores_good.2.2.2.1)
        · by_cases h2047 : p = 2047
          · subst h2047; cases mir
            · exact fits_of_revCoreGood revCores_good.2.2.2.2.1
            · exact fits_reverse (fits_of_revCoreGood revCores_good.2.2.2.2.1)
          · by_cases h8191 : p = 8191
            · subst h8191; cases mir
              · exact fits_of_revCoreGood revCores_good.2.2.2.2.2
              · exact fits_reverse (fits_of_revCoreGood revCores_good.2.2.2.2.2)
            · simp only [beq_iff_eq, h21, h31, h73, h257, h2047, h8191, ↓reduceIte]
              have hd8 : fieldDegree p ≤ 8 := by
                rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h2047 | exact absurd rfl h8191 | decide
              exact bilinearCore20_fits p hd8 mir

private theorem fieldPlace20_maps {n off d : Nat} (sd : d ≤ 12) (endp : off + d ≤ n) :
    (∀ q, fieldScope20 d q → fieldPlace20 n off q < n + 31) ∧
    (∀ a, fieldScope20 d a → ∀ b, fieldScope20 d b → fieldPlace20 n off a = fieldPlace20 n off b → a = b) := by
  constructor
  · intro q hq; unfold fieldScope20 at hq; unfold fieldPlace20; unfold Wire at *; split_ifs <;> omega
  · intro a ha b hb heq
    unfold fieldScope20 at ha hb
    unfold fieldPlace20 at heq
    unfold Wire at *
    by_cases ha12 : a < 12 <;> by_cases ha22 : a < 22 <;>
      by_cases hb12 : b < 12 <;> by_cases hb22 : b < 22 <;>
      simp only [ha12, ha22, hb12, hb22, ↓reduceIte] at heq <;> omega

private def r8Step20Good (st : R8Step) : Bool :=
  st.tags.all (· < 21) &&
  st.pre.all (fun p => p.1 < 16 && p.2 < 16 && p.1 != p.2) &&
  st.src < 16 && st.dst < 16 && st.src != st.dst

private theorem pascalR8Steps20_good : ∀ mir : Bool, (pascalR8Steps20 mir).all r8Step20Good = true := by
  decide +kernel

private theorem pascalR8_20_fits (n off : Nat) (mir : Bool) (endp : off + 16 ≤ n) :
    Fits (· < n + 31) (pascalR8_20 n off mir) := by
  apply fits_flatMap
  intro st hst
  have h := List.all_eq_true.mp (pascalR8Steps20_good mir) st hst
  unfold r8Step20Good at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨ht, hpre⟩, hsrc⟩, hdst⟩, hne⟩ := h
  have htog : Fits (· < n + 31) (st.tags.map (fun k => Instr.CX (n + k) (n + 29))) := by
    intro i hi; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi; have := ht k hk
    refine ⟨by change n + k ≠ n + 29; omega, fun q hq => ?_⟩
    simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> (unfold Wire at *; omega)
  have hpr : Fits (· < n + 31) (st.pre.map (fun p => Instr.CX (off + p.1) (off + p.2))) := by
    intro i hi; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi; have := hpre p hp
    refine ⟨by change off + p.1 ≠ off + p.2; omega, fun q hq => ?_⟩
    simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> (unfold Wire at *; omega)
  have hccx : Fits (· < n + 31) [Instr.CCX (n + 29) (off + st.src) (off + st.dst)] := by
    intro i hi; simp only [List.mem_singleton] at hi; subst hi
    refine ⟨⟨by change n + 29 ≠ off + st.dst; omega, by change off + st.src ≠ off + st.dst; omega⟩, fun q hq => ?_⟩
    simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> (unfold Wire at *; omega)
  exact fits_append (fits_append (fits_append (fits_append htog hpr) hccx) (fits_reverse hpr)) (fits_reverse htog)

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.pivots20Good
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.pivots20_good_checked
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.basis20_pairs
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.schedule20_extent
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.logical20_fits
end ECDSAAdd.Entrant.StairPacket.CRTBarrel20

end
end

section

/-! Semantic soundness, basis/prototype certificates, and generic physical barrel theorem
    for the 21-tag CRT barrel shifter (`CRTBarrel20`). -/

set_option autoImplicit false

section

open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Challenge

namespace ECDSAAdd.Entrant.StairPacket.CRTBarrel20

/-! ## Linear evaluation & CNOT reversal -/

def rowValue (x : Nat → Bool) (row : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => rowValue x row n ^^ (row.testBit n && x n)

theorem rowValue_xor (x : Nat → Bool) (a b n : Nat) :
    rowValue x (a ^^^ b) n = (rowValue x a n ^^ rowValue x b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rowValue, ih, Nat.testBit_xor]
    cases rowValue x a n <;> cases rowValue x b n <;> cases a.testBit n <;>
      cases b.testBit n <;> cases x n <;> rfl

theorem rowValue_zero (x : Nat → Bool) (n : Nat) : rowValue x 0 n = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rowValue, ih]

theorem rowValue_congr (x : Nat → Bool) (d a b : Nat) (eq : ∀ i < d, a.testBit i = b.testBit i) :
    rowValue x a d = rowValue x b d := by
  induction d with
  | zero => rfl
  | succ w ih => rw [rowValue, rowValue, eq w (by omega), ih (fun i hi => eq i (by omega))]

def cnotProgram (ops : List (Wire × Wire)) : Program :=
  ops.map fun (a, b) => .CX a b

theorem inverse_cnot (a b : Wire) (hab : a ≠ b) (s : State) (m n : List Bool) :
    run [.CX a b] n (run [.CX a b] m s) = s := by
  cases s with
  | mk ph bits =>
    change State.mk ph _ = State.mk ph bits
    congr 1
    funext q
    by_cases e : q = b
    · subst q; simp [run, writeBit, Function.update_of_ne hab]
    · simp [run, writeBit, Function.update_of_ne e]

theorem reverse_cnots (ops : List (Wire × Wire)) (apart : ∀ p ∈ ops, p.1 ≠ p.2)
    (s : State) (m n : List Bool) :
    run (cnotProgram ops.reverse) n (run (cnotProgram ops) m s) = s := by
  induction ops generalizing s m n with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨a, b⟩ := p
    have sep := apart (a, b) (by simp)
    have rest : ∀ p ∈ tail, p.1 ≠ p.2 := fun p hp => apart p (List.mem_cons_of_mem _ hp)
    change run (cnotProgram (((a, b) :: tail).reverse)) n
      (run (cnotProgram tail) m (run [.CX a b] m s)) = s
    rw [List.reverse_cons, cnotProgram, List.map_append, run_append, run_take]
    change run [.CX a b] _ (run (cnotProgram tail.reverse) n
      (run (cnotProgram tail) m (run [.CX a b] m s))) = s
    rw [ih rest]
    exact inverse_cnot a b sep s m _

/-! ## Field core bit-slice verification (21 tags in 32 slots, 39 local wires) -/

namespace Field20
open CodecBitSliceVerify

def rowWord (cols : Cols) (row : Nat) : Nat := packBits (cols.map (·.testBit row))

theorem run_columns (P : Program) (input output : Cols) (mask row : Nat)
    (hm : mask.testBit row = true) (hb : ∀ i ∈ P, target i < input.length)
    (checked : eval mask P input = (true, output)) (phase : Bool) (tape : List Bool) :
    run P tape ⟨phase, MeasuredCodec5.bitsOf (rowWord input row)⟩ =
      ⟨phase, MeasuredCodec5.bitsOf (rowWord output row)⟩ := by
  have initial : Rel input (rowWord input row) row := fun q => pack_rows input row q
  have proof := eval_sound mask row hm P input _ hb initial (congrArg Prod.fst checked)
  rw [MeasuredCodec5.run_sim, MeasuredCodec5.sim_safe P _ proof.1]
  apply congrArg (State.mk phase)
  funext q
  change (MeasuredCodec5.bitRun P _).testBit q = (rowWord output row).testBit q
  rw [proof.2 q, checked]
  exact (pack_rows output row q).symm

def tagColumn (d k : Nat) : Nat := CertificateBits.mask d <<< ((k + 1) * 2 ^ d)

def inputColumn20 (d q : Nat) : Nat :=
  if q < d then CertificateBits.input (d + 5) q
  else if 22 ≤ q ∧ q < 43 then tagColumn d (q - 22) else 0

def inputCols20 (d : Nat) : Cols := (List.range 43).map (inputColumn20 d)

def rowMask20 (p : Nat) (mir : Bool) (i : Nat) : Nat := (eraseMasks20 p (!mir)).getD i 0

def outputColumn20 (p : Nat) (mir : Bool) (q : Nat) : Nat :=
  let d := fieldDegree p
  if q < d then
    let extra := (List.range 21).flatMap fun k =>
      (selected d ((rowMask20 p mir q) >>> (k * d))).map fun j =>
        tagColumn d k &&& inputColumn20 d j
    extra.foldl Nat.xor (inputColumn20 d q)
  else inputColumn20 d q

def outputCols20 (p : Nat) (mir : Bool) : Cols := (List.range 43).map (outputColumn20 p mir)

def fieldTest20 (p : Nat) (mir : Bool) : Bool :=
  let P := fieldCore20 p mir
  let d := fieldDegree p
  (P.all (fun i => decide (target i < 43))) &&
    (eval (CertificateBits.mask (d + 5)) P (inputCols20 d) == (true, outputCols20 p mir))

theorem run_field_of_test20 (p : Nat) (mir : Bool) (tested : fieldTest20 p mir = true)
    (row : Nat) (small : row < 2 ^ (fieldDegree p + 5)) (phase : Bool) (m : List Bool) :
    run (fieldCore20 p mir) m ⟨phase, MeasuredCodec5.bitsOf (rowWord (inputCols20 (fieldDegree p)) row)⟩ =
      ⟨phase, MeasuredCodec5.bitsOf (rowWord (outputCols20 p mir) row)⟩ := by
  simp only [fieldTest20, Bool.and_eq_true] at tested
  obtain ⟨bound, check⟩ := tested
  apply run_columns _ _ _ (CertificateBits.mask (fieldDegree p + 5)) row
  · exact CertificateBits.mask_bit _ _ small
  · intro i hi
    simpa [inputCols20] using (of_decide_eq_true (List.all_eq_true.mp bound i hi))
  · exact beq_iff_eq.mp check

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
/-- replay relief (helper-m0): `fieldTest20` from the packed-word check (`CRTBarrel.Field.m0checkK`). -/
theorem m0_ft20 (p : Nat) (mir : Bool)
    (h : CRTBarrel.Field.m0checkK (2 ^ (fieldDegree p + 5)) 43 (fieldCore20 p mir) (inputCols20 (fieldDegree p))
      (outputCols20 p mir) = true) :
    fieldTest20 p mir = true := by
  obtain ⟨h1, h2⟩ := CRTBarrel.Field.m0_test_ofK _ _ _ _ _ h
  simp only [fieldTest20, Bool.and_eq_true, beq_iff_eq]
  exact ⟨h1, h2⟩

private theorem ft20_257_f : fieldTest20 257 false = true := m0_ft20 257 false (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem ft20_257_t : fieldTest20 257 true = true := m0_ft20 257 true (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem ft20_2047_f : fieldTest20 2047 false = true := m0_ft20 2047 false (by decide +kernel)


set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem ft20_8191_f : fieldTest20 8191 false = true := m0_ft20 8191 false (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem ft20_2047_t : fieldTest20 2047 true = true := m0_ft20 2047 true (by decide +kernel)


set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem ft20_8191_t : fieldTest20 8191 true = true := m0_ft20 8191 true (by decide +kernel)


private theorem ft20_11 : ∀ mir : Bool, fieldTest20 11 mir = true := by
  intro mir
  cases mir
  · exact m0_ft20 11 false (by decide +kernel)
  · exact m0_ft20 11 true (by decide +kernel)

private theorem ft20_13 : ∀ mir : Bool, fieldTest20 13 mir = true := by
  intro mir
  cases mir
  · exact m0_ft20 13 false (by decide +kernel)
  · exact m0_ft20 13 true (by decide +kernel)

private theorem ft20_19 : ∀ mir : Bool, fieldTest20 19 mir = true := by
  intro mir
  cases mir
  · exact m0_ft20 19 false (by decide +kernel)
  · exact m0_ft20 19 true (by decide +kernel)

private theorem ft20_21 : ∀ mir : Bool, fieldTest20 21 mir = true := by
  intro mir
  cases mir
  · exact m0_ft20 21 false (by decide +kernel)
  · exact m0_ft20 21 true (by decide +kernel)

private theorem ft20_25 : ∀ mir : Bool, fieldTest20 25 mir = true := by
  intro mir
  cases mir
  · exact m0_ft20 25 false (by decide +kernel)
  · exact m0_ft20 25 true (by decide +kernel)

private theorem ft20_31 : ∀ mir : Bool, fieldTest20 31 mir = true := by
  intro mir
  cases mir
  · exact m0_ft20 31 false (by decide +kernel)
  · exact m0_ft20 31 true (by decide +kernel)

private theorem ft20_37_f : fieldTest20 37 false = true := m0_ft20 37 false (by decide +kernel)

private theorem ft20_37_t : fieldTest20 37 true = true := m0_ft20 37 true (by decide +kernel)

private theorem ft20_41_f : fieldTest20 41 false = true := m0_ft20 41 false (by decide +kernel)

private theorem ft20_41_t : fieldTest20 41 true = true := m0_ft20 41 true (by decide +kernel)

private theorem ft20_47_f : fieldTest20 47 false = true := m0_ft20 47 false (by decide +kernel)

private theorem ft20_47_t : fieldTest20 47 true = true := m0_ft20 47 true (by decide +kernel)

private theorem ft20_55_f : fieldTest20 55 false = true := m0_ft20 55 false (by decide +kernel)

private theorem ft20_55_t : fieldTest20 55 true = true := m0_ft20 55 true (by decide +kernel)

private theorem ft20_59_f : fieldTest20 59 false = true := m0_ft20 59 false (by decide +kernel)

private theorem ft20_59_t : fieldTest20 59 true = true := m0_ft20 59 true (by decide +kernel)

private theorem ft20_61_f : fieldTest20 61 false = true := m0_ft20 61 false (by decide +kernel)

private theorem ft20_61_t : fieldTest20 61 true = true := m0_ft20 61 true (by decide +kernel)

private theorem ft20_67_f : fieldTest20 67 false = true := m0_ft20 67 false (by decide +kernel)

private theorem ft20_67_t : fieldTest20 67 true = true := m0_ft20 67 true (by decide +kernel)

private theorem ft20_73_f : fieldTest20 73 false = true := m0_ft20 73 false (by decide +kernel)

private theorem ft20_73_t : fieldTest20 73 true = true := m0_ft20 73 true (by decide +kernel)

private theorem ft20_87_f : fieldTest20 87 false = true := m0_ft20 87 false (by decide +kernel)

private theorem ft20_87_t : fieldTest20 87 true = true := m0_ft20 87 true (by decide +kernel)

private theorem ft20_91_f : fieldTest20 91 false = true := m0_ft20 91 false (by decide +kernel)

private theorem ft20_91_t : fieldTest20 91 true = true := m0_ft20 91 true (by decide +kernel)

private theorem ft20_97_f : fieldTest20 97 false = true := m0_ft20 97 false (by decide +kernel)

private theorem ft20_97_t : fieldTest20 97 true = true := m0_ft20 97 true (by decide +kernel)

private theorem ft20_103_f : fieldTest20 103 false = true := m0_ft20 103 false (by decide +kernel)

private theorem ft20_103_t : fieldTest20 103 true = true := m0_ft20 103 true (by decide +kernel)

private theorem ft20_109_f : fieldTest20 109 false = true := m0_ft20 109 false (by decide +kernel)

private theorem ft20_109_t : fieldTest20 109 true = true := m0_ft20 109 true (by decide +kernel)

private theorem ft20_115_f : fieldTest20 115 false = true := m0_ft20 115 false (by decide +kernel)

private theorem ft20_115_t : fieldTest20 115 true = true := m0_ft20 115 true (by decide +kernel)

private theorem ft20_117_f : fieldTest20 117 false = true := m0_ft20 117 false (by decide +kernel)

private theorem ft20_117_t : fieldTest20 117 true = true := m0_ft20 117 true (by decide +kernel)

theorem field_tested20 (p : Nat) (hp : UsedField20 p) (mir : Bool) : fieldTest20 p mir = true := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ft20_11 mir
  · exact ft20_13 mir
  · exact ft20_19 mir
  · exact ft20_21 mir
  · exact ft20_25 mir
  · exact ft20_31 mir
  · cases mir; exact ft20_37_f; exact ft20_37_t
  · cases mir; exact ft20_41_f; exact ft20_41_t
  · cases mir; exact ft20_47_f; exact ft20_47_t
  · cases mir; exact ft20_55_f; exact ft20_55_t
  · cases mir; exact ft20_59_f; exact ft20_59_t
  · cases mir; exact ft20_61_f; exact ft20_61_t
  · cases mir; exact ft20_67_f; exact ft20_67_t
  · cases mir; exact ft20_73_f; exact ft20_73_t
  · cases mir; exact ft20_87_f; exact ft20_87_t
  · cases mir; exact ft20_91_f; exact ft20_91_t
  · cases mir; exact ft20_97_f; exact ft20_97_t
  · cases mir; exact ft20_103_f; exact ft20_103_t
  · cases mir; exact ft20_109_f; exact ft20_109_t
  · cases mir; exact ft20_115_f; exact ft20_115_t
  · cases mir; exact ft20_117_f; exact ft20_117_t
  · cases mir; exact ft20_257_f; exact ft20_257_t
  · cases mir; exact ft20_2047_f; exact ft20_2047_t
  · cases mir; exact ft20_8191_f; exact ft20_8191_t

theorem run_field20 (p : Nat) (hp : UsedField20 p) (mir : Bool) (row : Nat)
    (small : row < 2 ^ (fieldDegree p + 5)) (phase : Bool) (m : List Bool) :
    run (fieldCore20 p mir) m ⟨phase, MeasuredCodec5.bitsOf (rowWord (inputCols20 (fieldDegree p)) row)⟩ =
      ⟨phase, MeasuredCodec5.bitsOf (rowWord (outputCols20 p mir) row)⟩ :=
  run_field_of_test20 p mir (field_tested20 p hp mir) row small phase m

def accumulate20 {α : Type} (p : Nat) (mir : Bool) (q : Nat) (combine : α → α → α)
    (source : Nat → α) (term : Nat → Nat → α) : α :=
  let d := fieldDegree p
  ((List.range 21).flatMap fun k =>
    (selected d (rowMask20 p mir q >>> (k * d))).map (term k)).foldl combine (source q)

private theorem map_fold {α β} (f : α → β) (op : α → α → α) (op' : β → β → β)
    (pres : ∀ a b, f (op a b) = op' (f a) (f b)) (xs : List α) (a : α) :
    f (xs.foldl op a) = (xs.map f).foldl op' (f a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons]; rw [ih, pres]

theorem map_accumulate20 {α β} (p : Nat) (mir : Bool) (q : Nat) (f : α → β)
    (op : α → α → α) (op' : β → β → β) (pres : ∀ a b, f (op a b) = op' (f a) (f b))
    (src : Nat → α) (term : Nat → Nat → α) :
    f (accumulate20 p mir q op src term) =
      accumulate20 p mir q op' (fun j => f (src j)) (fun k j => f (term k j)) := by
  unfold accumulate20
  rw [map_fold _ _ _ pres]
  simp only [List.map_flatMap, List.map_map, Function.comp_def]

def scalarRow20 (p : Nat) (mir : Bool) (hot : Nat → Bool) (data : Nat → Nat) (q : Nat) : Nat :=
  accumulate20 p mir q Nat.xor data (fun k j => if hot k then data j else 0)

theorem accumulate20_congr {α} (p : Nat) (mir : Bool) (q : Nat) (op : α → α → α)
    (src src' : Nat → α) (a b : Nat → Nat → α) (hs : src q = src' q)
    (ht : ∀ k, ∀ j < fieldDegree p, a k j = b k j) :
    accumulate20 p mir q op src a = accumulate20 p mir q op src' b := by
  have same k : (selected (fieldDegree p) (rowMask20 p mir q >>> (k * fieldDegree p))).map (a k) =
      (selected (fieldDegree p) (rowMask20 p mir q >>> (k * fieldDegree p))).map (b k) := by
    apply List.map_congr_left
    intro j hj
    exact ht k j (List.mem_range.mp (List.mem_filter.mp hj).1)
  unfold accumulate20
  simp only [same, hs]

theorem output_bit20 (p : Nat) (mir : Bool) (q : Nat) (hq : q < fieldDegree p) (row dim : Nat)
    (x : Nat → Bool) (hot : Nat → Bool) (data : Nat → Nat)
    (ht : ∀ k, (tagColumn (fieldDegree p) k).testBit row = hot k)
    (hd : ∀ j < fieldDegree p, (inputColumn20 (fieldDegree p) j).testBit row = rowValue x (data j) dim) :
    (outputColumn20 p mir q).testBit row = rowValue x (scalarRow20 p mir hot data q) dim := by
  simp only [outputColumn20, if_pos hq]
  change ((accumulate20 p mir q Nat.xor (inputColumn20 (fieldDegree p))
    (fun k j => tagColumn (fieldDegree p) k &&& inputColumn20 (fieldDegree p) j))).testBit row = _
  rw [map_accumulate20 p mir q (fun a : Nat => a.testBit row) Nat.xor Bool.xor (fun _ _ => Nat.testBit_xor ..)]
  unfold scalarRow20
  rw [map_accumulate20 p mir q (fun a => rowValue x a dim) Nat.xor Bool.xor (fun a b => rowValue_xor x a b dim)]
  apply accumulate20_congr
  · exact hd q hq
  · intro k j hj
    rw [Nat.testBit_and, ht, hd j hj]
    cases hot k <;> simp [rowValue_zero]

def packedRow (d slot v : Nat) : Nat := v + slot * 2 ^ d

theorem packedRow_lt {d slot v : Nat} (sv : v < 2 ^ d) (ss : slot < 32) : packedRow d slot v < 2 ^ (d + 5) := by
  have h := Nat.mul_le_mul_right (2 ^ d) (show slot + 1 ≤ 32 by omega)
  simp only [Nat.succ_mul] at h
  unfold packedRow
  rw [Nat.pow_add, show 2 ^ 5 = 32 by decide]
  omega

theorem data_bit20 {d q slot v : Nat} (sq : q < d) (sv : v < 2 ^ d) (ss : slot < 32) :
    (inputColumn20 d q).testBit (packedRow d slot v) = v.testBit q := by
  rw [inputColumn20, if_pos sq, CertificateBits.input_bit _ _ _ (packedRow_lt sv ss)]
  have low : packedRow d slot v % 2 ^ d = v := by simp [packedRow, Nat.mod_eq_of_lt sv]
  have bit := congrArg (fun a : Nat => a.testBit q) low
  simpa only [Nat.testBit_mod_two_pow, sq, decide_true, Bool.true_and] using bit

theorem tag_bit {d slot v : Nat} (sv : v < 2 ^ d) (k : Nat) :
    (tagColumn d k).testBit (packedRow d slot v) = decide (slot = k + 1) := by
  let b := 2 ^ d
  change ((2 ^ b - 1) <<< ((k + 1) * b)).testBit (v + slot * b) = _
  rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  change v < b at sv
  rcases lt_trichotomy slot (k + 1) with low | eq | high
  · have h := Nat.mul_le_mul_right b (show slot + 1 ≤ k + 1 by omega)
    rw [Nat.succ_mul] at h
    simp [show ¬v + slot * b ≥ (k + 1) * b by omega, show slot ≠ k + 1 by omega]
  · subst slot
    simp [sv]
  · have h := Nat.mul_le_mul_right b (show k + 1 + 1 ≤ slot by omega)
    rw [Nat.succ_mul] at h
    simp [show ¬v + slot * b - (k + 1) * b < b by omega, show slot ≠ k + 1 by omega]

end Field20

/-! ## Binary matrix rows & frame semantics -/

namespace Matrix20

abbrev Rows := Array Nat

def read (rows : Rows) (q : Nat) : Nat := (rows[q]?).getD 0

def basis (rows : Rows) (word : Nat → Bool) (dim : Nat) (outside : BasisState) (q : Wire) : Bool :=
  if q < rows.size then rowValue word (read rows q) dim else outside q

def applyPair (rows : Rows) (op : Wire × Wire) : Rows :=
  rows.setIfInBounds op.2 (read rows op.2 ^^^ read rows op.1)

def applyOps (ops : List (Wire × Wire)) (rows : Rows) : Rows := ops.foldl applyPair rows

@[simp] theorem applyPair_size (rows : Rows) (op : Wire × Wire) : (applyPair rows op).size = rows.size := by
  simp [applyPair]

@[simp] theorem applyOps_size (ops : List (Wire × Wire)) (rows : Rows) : (applyOps ops rows).size = rows.size := by
  induction ops generalizing rows with
  | nil => rfl
  | cons op tail ih => exact (ih (applyPair rows op)).trans (applyPair_size rows op)

theorem apply_read (r : Rows) (a b q : Nat) (hb : b < r.size) :
    read (applyPair r (a, b)) q = if q = b then read r b ^^^ read r a else read r q := by
  by_cases e : q = b
  · subst e; simp [read, applyPair, hb]
  · simp [read, applyPair, e, Ne.symm e]

theorem run_ops (ops : List (Wire × Wire)) (rows : Rows) (x : Nat → Bool) (dim : Nat)
    (outside : BasisState) (ph : Bool) (m : List Bool)
    (within : ∀ op ∈ ops, op.1 < rows.size ∧ op.2 < rows.size) :
    run (cnotProgram ops) m ⟨ph, basis rows x dim outside⟩ =
      ⟨ph, basis (applyOps ops rows) x dim outside⟩ := by
  induction ops generalizing rows with
  | nil => rfl
  | cons op tail ih =>
    obtain ⟨a, b⟩ := op
    obtain ⟨ha, hb⟩ := within (a, b) (by simp)
    change a < rows.size at ha
    change b < rows.size at hb
    have step : writeBit (basis rows x dim outside) b
        (basis rows x dim outside b ^^ basis rows x dim outside a) =
        basis (applyPair rows (a, b)) x dim outside := by
      funext q
      by_cases e : q = b
      · subst q
        simp [basis, read, applyPair, writeBit, ha, hb, rowValue_xor]
      · simp [basis, read, applyPair, writeBit, Function.update_of_ne e, Ne.symm e]
    change run (cnotProgram tail) m ⟨ph, _⟩ = _
    rw [step]
    apply ih
    intro op ho
    simpa only [applyPair_size] using within op (List.mem_cons_of_mem _ ho)

theorem apply_map (ops : List (Wire × Wire)) (f : Nat → Nat) (zero : f 0 = 0)
    (linear : ∀ a b, f (a ^^^ b) = f a ^^^ f b) (rows : Rows) :
    applyOps ops (rows.map f) = (applyOps ops rows).map f := by
  have mapRead (r : Rows) (i : Nat) : read (r.map f) i = f (read r i) := by
    unfold read
    rw [Array.getElem?_map]
    cases r[i]? <;> simp [zero]
  have step (r : Rows) (p : Wire × Wire) : applyPair (r.map f) p = (applyPair r p).map f := by
    unfold applyPair
    rw [mapRead, mapRead, ← linear]
    apply Array.ext_getElem?; intro i
    simp only [Array.getElem?_map, Array.getElem?_setIfInBounds, Array.size_map]
    split <;> (try split) <;> rfl
  induction ops generalizing rows with
  | nil => rfl
  | cons op tail ih =>
    change applyOps tail (applyPair (rows.map f) op) = (applyOps tail (applyPair rows op)).map f
    rw [step, ih]

def units (n : Nat) : Rows := Array.ofFn (fun i : Fin n => 2 ^ i.val)

theorem value_unit (x : Nat → Bool) (i dim : Nat) :
    rowValue x (2 ^ i) dim = if i < dim then x i else false := by
  induction dim with
  | zero => simp [rowValue]
  | succ n ih =>
    simp only [rowValue, ih, Nat.testBit_two_pow]
    by_cases e : i = n
    · subst i; simp
    · by_cases h : i < n
      · simp [e, h, show i < n + 1 by omega]
      · simp [e, h, show ¬i < n + 1 by omega]

end Matrix20

open Field20 Matrix20 CodecBitSliceVerify

def flags20 (n slot q : Nat) : Bool := decide (n ≤ q ∧ q < n + 21 ∧ slot = q - n + 1)

def frame20 (rows : Rows) (x : Nat → Bool) (dim slot : Nat) (ph : Bool) : State :=
  ⟨ph, Matrix20.basis rows x dim (flags20 rows.size slot)⟩

def scalarRows20 (rows : Rows) (p : Nat) (mir : Bool) (slot off : Nat) : Rows :=
  Array.ofFn fun q : Fin rows.size =>
    if off ≤ q.val ∧ q.val < off + fieldDegree p then
      scalarRow20 p mir (fun k => decide (slot = k + 1)) (fun j => read rows (off + j)) (q.val - off)
    else read rows q.val

@[simp] theorem scalarRows20_size (r : Rows) (p : Nat) (mir : Bool) (s o : Nat) :
    (scalarRows20 r p mir s o).size = r.size := by simp [scalarRows20]

theorem scalar20_read {r : Rows} {q : Nat} (hq : q < r.size) (p : Nat) (mir : Bool) (slot off : Nat) :
    read (scalarRows20 r p mir slot off) q =
      if off ≤ q ∧ q < off + fieldDegree p then
        scalarRow20 p mir (fun k => decide (slot = k + 1)) (fun j => read r (off + j)) (q - off)
      else read r q := by
  simp [scalarRows20, Matrix20.read, hq]

instance (d q : Nat) : Decidable (fieldScope20 d q) := by unfold fieldScope20; infer_instance

def fieldPool20 (d : Nat) : Finset Wire := (Finset.range 43).filter (fieldScope20 d)

theorem fieldPool20_iff {d q : Nat} (sd : d ≤ 12) : q ∈ fieldPool20 d ↔ fieldScope20 d q := by
  simp only [fieldPool20, Finset.mem_filter, Finset.mem_range]
  unfold fieldScope20; omega

private theorem pack_lt (bs : List Bool) : packBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp [packBits, Nat.bit, Nat.pow_succ] <;> omega

def fieldWord (d : Nat) (getBit : Nat → Bool) : Nat := packBits ((List.range d).map getBit)

theorem fieldWord_small (d : Nat) (v : Nat → Bool) : fieldWord d v < 2 ^ d := by
  simpa [fieldWord] using pack_lt ((List.range d).map v)

theorem fieldWord_bit (d : Nat) (v : Nat → Bool) (q : Nat) (hq : q < d) :
    (fieldWord d v).testBit q = v q := by
  simp [fieldWord, pack_testBit, List.getElem?_map, List.getElem?_range hq]

private theorem column_bit20 (f : Nat → Nat) (row q : Nat) (hq : q < 43) :
    (rowWord ((List.range 43).map f) row).testBit q = (f q).testBit row := by
  rw [rowWord, pack_rows, List.getElem?_map, List.getElem?_range hq]
  rfl

private theorem used_degree20' (p : Nat) (hp : UsedField20 p) : 0 < fieldDegree p ∧ fieldDegree p ≤ 12 := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem fieldPlace20_maps' {n off d : Nat} (sd : d ≤ 12) (endp : off + d ≤ n) :
    (∀ q, fieldScope20 d q → fieldPlace20 n off q < n + 31) ∧
    (∀ a, fieldScope20 d a → ∀ b, fieldScope20 d b → fieldPlace20 n off a = fieldPlace20 n off b → a = b) := by
  constructor
  · intro q hq; unfold fieldScope20 at hq; unfold fieldPlace20; unfold Wire at *; split_ifs <;> omega
  · intro a ha b hb heq
    unfold fieldScope20 at ha hb; unfold fieldPlace20 at heq; unfold Wire at *
    by_cases ha12 : a < 12 <;> by_cases ha22 : a < 22 <;>
      by_cases hb12 : b < 12 <;> by_cases hb22 : b < 22 <;>
      simp only [ha12, ha22, hb12, hb22, ↓reduceIte] at heq <;> omega

theorem frame_field20 (r : Rows) (p : Nat) (hp : UsedField20 p) (mir : Bool) (off slot dim : Nat)
    (small : slot < 32) (endp : off + fieldDegree p ≤ r.size) (x : Nat → Bool) (ph : Bool) (m : List Bool) :
    run (renameProgram (fieldPlace20 r.size off) (fieldCore20 p mir)) m (frame20 r x dim slot ph) =
      frame20 (scalarRows20 r p mir slot off) x dim slot ph := by
  let d := fieldDegree p
  let f := fieldPlace20 r.size off
  let data := fun j => read r (off + j)
  let v := fieldWord d (fun j => rowValue x (data j) dim)
  let row := packedRow d slot v
  have sd := (used_degree20' p hp).2
  have sv : v < 2 ^ d := fieldWord_small _ _
  have val (j : Nat) (hj : j < d) : (inputColumn20 d j).testBit row = rowValue x (data j) dim :=
    (data_bit20 hj sv small).trans (fieldWord_bit _ _ _ hj)
  have tags (k : Nat) : (tagColumn d k).testBit row = decide (slot = k + 1) := tag_bit sv k
  have live := support (fits_core20 p hp mir)
  have sub : wires (fieldCore20 p mir) ⊆ fieldPool20 d := fun _ h => (fieldPool20_iff sd).mpr (live _ h)
  have maps := fieldPlace20_maps' sd endp
  have inj : ∀ a ∈ fieldPool20 d, ∀ b ∈ fieldPool20 d, f a = f b → a = b :=
    fun a ha b hb => maps.2 a ((fieldPool20_iff sd).mp ha) b ((fieldPool20_iff sd).mp hb)
  have point (q : Nat) (hq : fieldScope20 d q) :
      (inputColumn20 d q).testBit row = (frame20 r x dim slot ph).basis (f q) := by
    by_cases left : q < d
    · have lt : q < 12 := by omega
      have inside : off + q < r.size := by omega
      simpa [frame20, Matrix20.basis, f, fieldPlace20, lt, inside, data] using val q left
    · obtain hq := hq.resolve_left left
      by_cases mid : q < 22
      · simp [frame20, Matrix20.basis, f, fieldPlace20, inputColumn20, left, flags20,
          show ¬q < 12 by omega, mid, show ¬22 ≤ q by omega,
          show ¬r.size + 21 + (q - 12) < r.size by omega,
          show ¬r.size + 21 + (q - 12) < r.size + 21 by omega]
      · have inside : r.size + (q - 22) < r.size + 21 := by omega
        simp [frame20, Matrix20.basis, f, fieldPlace20, inputColumn20, left, flags20,
          show ¬q < 12 by omega, mid, show 22 ≤ q by omega, hq.2, inside, tags]
  have rel := run_rename_pool f (fieldPool20 d) inj (fieldCore20 p mir) sub m
    ⟨ph, MeasuredCodec5.bitsOf (rowWord (inputCols20 d) row)⟩ (frame20 r x dim slot ph) rfl (by
      intro q hq
      have bound := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
      exact (column_bit20 (inputColumn20 d) row q bound).trans (point q ((fieldPool20_iff sd).mp hq)))
  rw [run_field20 p hp mir row (packedRow_lt sv small)] at rel
  refine State.extensionality _ _ rel.1 ?_
  funext q
  by_cases inPool : q ∈ (fieldPool20 d).image f
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp inPool
    rw [rel.2 a ha]
    have shape := (fieldPool20_iff sd).mp ha
    have sa := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    change (rowWord (outputCols20 p mir) row).testBit a = _
    rw [show (rowWord (outputCols20 p mir) row).testBit a = (outputColumn20 p mir a).testBit row from
      column_bit20 _ _ _ sa]
    by_cases left : a < d
    · have a8 : a < 12 := by omega
      have inside : off + a < r.size := by omega
      have inSlice : off ≤ off + a ∧ off + a < off + fieldDegree p := ⟨by omega, Nat.add_lt_add_left left _⟩
      rw [output_bit20 p mir a left row dim x _ data tags val]
      simp [frame20, Matrix20.basis, f, fieldPlace20, a8, inside, scalar20_read inside, inSlice, data]
    · rw [outputColumn20, if_neg left, point a shape]
      have edge : r.size ≤ f a := by
        obtain ⟨a8, _⟩ := shape.resolve_left left
        unfold f fieldPlace20; unfold Wire at *
        simp only [show ¬a < 12 by omega, if_false]
        split <;> omega
      simp only [frame20, Matrix20.basis, scalarRows20_size, if_neg (Nat.not_lt_of_ge edge)]
  · rw [run_rename_pool_outside f (fieldPool20 d) (fieldCore20 p mir) sub m _ q inPool]
    by_cases inside : q < r.size
    · have outsideSlice : ¬(off ≤ q ∧ q < off + fieldDegree p) := by
        rintro ⟨lower, upper⟩
        apply inPool
        have sq : q - off < d := (Nat.sub_lt_iff_lt_add lower).mpr (Nat.add_comm off d ▸ upper)
        refine Finset.mem_image.mpr ⟨q - off, (fieldPool20_iff sd).mpr (Or.inl sq), ?_⟩
        simpa only [f, fieldPlace20, if_pos (Nat.lt_of_lt_of_le sq sd)] using Nat.add_sub_of_le lower
      simp [frame20, Matrix20.basis, inside, scalar20_read inside, outsideSlice]
    · simp [frame20, Matrix20.basis, inside]

/-! ## Pascal `(X+1)^8` step semantics (only multiplicity `m = 2` component) -/

def controlled (c : Wire) (pairs : List (Wire × Wire)) : Program :=
  pairs.map (fun (a, b) => Instr.CCX c a b)

theorem run_controlled (c : Wire) (pairs : List (Wire × Wire)) (m : List Bool) (s : State)
    (apart : ∀ p ∈ pairs, p.2 ≠ c) :
    run (controlled c pairs) m s = if s.basis c then run (cnotProgram pairs) m s else s := by
  induction pairs generalizing s with
  | nil => simp [controlled, cnotProgram, run]
  | cons p tail ih =>
    obtain ⟨a, b⟩ := p
    have ne : b ≠ c := apart (a, b) (by simp)
    have rest : ∀ p ∈ tail, p.2 ≠ c := fun p hp => apart p (List.mem_cons_of_mem _ hp)
    cases s with
    | mk ph bits =>
      cases bit : bits c <;>
        simp only [controlled, cnotProgram, List.map_cons, run, bit, Bool.false_and, Bool.xor_false,
          Bool.true_and, Bool.false_eq_true, if_false, if_true]
      · simpa [writeBit, Function.update_eq_self, controlled, cnotProgram, bit] using ih ⟨ph, bits⟩ rest
      · have unchanged : writeBit bits b (bits b ^^ bits a) c = true := by
          simp [writeBit, Function.update_of_ne ne.symm, bit]
        simpa [controlled, cnotProgram, unchanged] using ih ⟨ph, writeBit bits b (bits b ^^ bits a)⟩ rest

def xorAt (bits : BasisState) : List Wire → Bool
  | [] => false
  | w :: ws => bits w ^^ xorAt bits ws

private theorem xorAt_congr (xs : List Wire) (u v : BasisState) (h : ∀ q ∈ xs, u q = v q) :
    xorAt u xs = xorAt v xs := by
  induction xs with
  | nil => rfl
  | cons q xs ih => rw [xorAt, xorAt, h q (by simp), ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

def toggles (xs : List Wire) (t : Wire) : Program := xs.map (fun q => Instr.CX q t)

theorem run_toggles (xs : List Wire) (t : Wire) (sep : t ∉ xs) (m : List Bool) (ph : Bool) (bits : BasisState) :
    run (toggles xs t) m ⟨ph, bits⟩ = ⟨ph, writeBit bits t (bits t ^^ xorAt bits xs)⟩ := by
  induction xs generalizing bits with
  | nil => simp [toggles, xorAt, run, writeBit, Function.update_eq_self]
  | cons q xs ih =>
    have hn : t ∉ xs := fun h => sep (List.mem_cons_of_mem _ h)
    change run (toggles xs t) m ⟨ph, writeBit bits t (bits t ^^ bits q)⟩ = _
    rw [ih hn]
    have same : xorAt (writeBit bits t (bits t ^^ bits q)) xs = xorAt bits xs := by
      apply xorAt_congr
      intro j hj
      have ne : j ≠ t := fun eq => hn (eq ▸ hj)
      simp [writeBit, Function.update_of_ne ne]
    rw [same]
    simp [xorAt, writeBit, Function.update_idem]

def r8Enabled20 (n slot : Nat) (tags : List Nat) : Bool :=
  xorAt (flags20 n slot) (tags.map (n + ·))

def r8Ops (off : Nat) (st : R8Step) : List (Wire × Wire) :=
  let pre := st.pre.map (fun p => (off + p.1, off + p.2))
  pre ++ [(off + st.src, off + st.dst)] ++ pre.reverse

def r8StepRows20 (rows : Rows) (slot off : Nat) (st : R8Step) : Rows :=
  if r8Enabled20 rows.size slot st.tags then applyOps (r8Ops off st) rows else rows

@[simp] theorem r8StepRows20_size (rows : Rows) (s o : Nat) (st : R8Step) :
    (r8StepRows20 rows s o st).size = rows.size := by
  unfold r8StepRows20; split <;> simp

private def r8Step20Good' (st : R8Step) : Bool :=
  st.tags.all (· < 21) &&
  st.pre.all (fun p => p.1 < 16 && p.2 < 16 && p.1 != p.2) &&
  st.src < 16 && st.dst < 16 && st.src != st.dst

private theorem pascalR8Steps20_good' : ∀ mir : Bool, (pascalR8Steps20 mir).all r8Step20Good' = true := by
  decide +kernel

theorem r8Ops_bounds20 (rows : Rows) (off : Nat) (st : R8Step)
    (hg : r8Step20Good' st = true) (endp : off + 16 ≤ rows.size) :
    ∀ p ∈ r8Ops off st, p.1 < rows.size ∧ p.2 < rows.size ∧ p.1 ≠ p.2 := by
  unfold r8Step20Good' at hg
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at hg
  obtain ⟨⟨⟨⟨_, hpre⟩, hsrc⟩, hdst⟩, hne⟩ := hg
  intro p hp
  unfold r8Ops at hp
  rcases List.mem_append.mp hp with hp1 | hp2
  · rcases List.mem_append.mp hp1 with hpA | hpB
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpA
      obtain ⟨⟨h1, h2⟩, h3⟩ := hpre q hq
      unfold Wire at *; dsimp only; omega
    · simp only [List.mem_singleton] at hpB; subst hpB
      unfold Wire at *; dsimp only; omega
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp2)
    obtain ⟨⟨h1, h2⟩, h3⟩ := hpre q hq
    unfold Wire at *; dsimp only; omega

def withR8Tag20 (r : Rows) (x : Nat → Bool) (dim slot : Nat) (tags : List Nat) (ph : Bool) : State :=
  ⟨ph, Matrix20.basis r x dim (writeBit (flags20 r.size slot) (r.size + 29) (r8Enabled20 r.size slot tags))⟩

private theorem toggle_r8_frame20 (r : Rows) (x : Nat → Bool) (dim slot : Nat) (tags : List Nat)
    (htags : ∀ k ∈ tags, k < 21) (ph : Bool) (tape : List Bool) :
    run (toggles (tags.map (r.size + ·)) (r.size + 29)) tape (frame20 r x dim slot ph) =
      withR8Tag20 r x dim slot tags ph := by
  have external (q : Wire) (hq : r.size ≤ q) : (frame20 r x dim slot ph).basis q = flags20 r.size slot q := by
    simp only [frame20, Matrix20.basis, if_neg (Nat.not_lt_of_ge hq)]
  have parity := xorAt_congr (tags.map (r.size + ·)) (frame20 r x dim slot ph).basis (flags20 r.size slot)
    (fun q hq => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq; exact external _ (by omega))
  have sep : r.size + 29 ∉ tags.map (r.size + ·) := by
    intro hq; obtain ⟨k, hk, he⟩ := List.mem_map.mp hq; have := htags k hk; unfold Wire at *; omega
  change run _ _ ⟨ph, (frame20 r x dim slot ph).basis⟩ = _
  rw [run_toggles _ _ sep, parity, external _ (by omega)]
  apply congrArg (State.mk ph)
  funext q
  by_cases eq : q = r.size + 29
  · subst q; simp [Matrix20.basis, flags20, writeBit, r8Enabled20]
  · by_cases inside : q < r.size <;> simp [frame20, Matrix20.basis, inside, writeBit, Function.update_of_ne eq]

private theorem tag_r8_restore20 (r : Rows) (x : Nat → Bool) (dim slot : Nat) (tags : List Nat)
    (htags : ∀ k ∈ tags, k < 21) (ph : Bool) (tape : List Bool) :
    run (toggles (tags.map (r.size + ·)) (r.size + 29)).reverse tape (withR8Tag20 r x dim slot tags ph) =
      frame20 r x dim slot ph := by
  let ops := (tags.map (r.size + ·)).map (fun a => (a, r.size + 29))
  have same : cnotProgram ops = toggles (tags.map (r.size + ·)) (r.size + 29) := by
    simp [cnotProgram, ops, toggles, List.map_map, Function.comp_def]
  have inv := reverse_cnots ops (by
    intro pair hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have := htags k hk; change r.size + k ≠ r.size + 29; unfold Wire at *; omega) (frame20 r x dim slot ph) [] tape
  have rev : cnotProgram ops.reverse = (cnotProgram ops).reverse := List.map_reverse
  rw [rev, same, toggle_r8_frame20 r x dim slot tags htags] at inv
  exact inv

theorem frame_r8Step20 (r : Rows) (off : Nat) (st : R8Step)
    (hg : r8Step20Good' st = true) (endp : off + 16 ≤ r.size)
    (x : Nat → Bool) (dim slot : Nat) (ph : Bool) (tape : List Bool) :
    run (r8Step20 r.size off st) tape (frame20 r x dim slot ph) =
      frame20 (r8StepRows20 r slot off st) x dim slot ph := by
  have hg' := hg
  unfold r8Step20Good' at hg'
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at hg'
  obtain ⟨⟨⟨⟨htags, hpre⟩, hsrc⟩, hdst⟩, hne⟩ := hg'
  let prePairs : List (Wire × Wire) := st.pre.map (fun p => (off + p.1, off + p.2))
  have hpreB : ∀ p ∈ prePairs, p.1 < r.size ∧ p.2 < r.size := by
    intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨h1, h2⟩, _⟩ := hpre q hq; unfold Wire at *; dsimp only; omega
  have hpreA : ∀ p ∈ prePairs, p.1 ≠ p.2 := by
    intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨_, _⟩, h3⟩ := hpre q hq; unfold Wire at *; dsimp only; omega
  have hpreRevB : ∀ p ∈ prePairs.reverse, p.1 < r.size ∧ p.2 < r.size :=
    fun p hp => hpreB p (List.mem_reverse.mp hp)
  have shape : r8Step20 r.size off st =
      toggles (st.tags.map (r.size + ·)) (r.size + 29) ++ cnotProgram prePairs ++
      controlled (r.size + 29) [(off + st.src, off + st.dst)] ++ cnotProgram prePairs.reverse ++
      (toggles (st.tags.map (r.size + ·)) (r.size + 29)).reverse := by
    simp [r8Step20, toggles, cnotProgram, controlled, prePairs, List.map_reverse, List.map_map, Function.comp_def]
  rw [shape, run_append, run_take, run_append, run_take, run_append, run_take, run_append, run_take]
  rw [toggle_r8_frame20 r x dim slot st.tags htags]
  have sepC : ∀ p ∈ ([(off + st.src, off + st.dst)] : List (Wire × Wire)), p.2 ≠ r.size + 29 := by
    intro p hp; simp only [List.mem_singleton] at hp; subst hp; unfold Wire at *; dsimp only; omega
  have hpreRun : ∀ t, run (cnotProgram prePairs) t (withR8Tag20 r x dim slot st.tags ph) =
      withR8Tag20 (applyOps prePairs r) x dim slot st.tags ph := fun t => by
    simpa only [withR8Tag20, applyOps_size] using run_ops prePairs r x dim _ ph t hpreB
  cases yes : r8Enabled20 r.size slot st.tags with
  | false =>
    rw [run_controlled _ _ _ _ sepC]
    have bit : ∀ t, (run (cnotProgram prePairs) t (withR8Tag20 r x dim slot st.tags ph)).basis (r.size + 29) = false := fun t => by
      rw [hpreRun]; simp [withR8Tag20, Matrix20.basis, writeBit, yes]
    rw [bit]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [reverse_cnots prePairs hpreA]
    simpa [r8StepRows20, yes] using tag_r8_restore20 r x dim slot st.tags htags ph _
  | true =>
    rw [hpreRun, run_controlled _ _ _ _ sepC]
    have bit : (withR8Tag20 (applyOps prePairs r) x dim slot st.tags ph).basis (r.size + 29) = true := by
      simp [withR8Tag20, Matrix20.basis, writeBit, yes]
    rw [bit]; simp only [↓reduceIte]
    have hmidB : ∀ p ∈ ([(off + st.src, off + st.dst)] : List (Wire × Wire)),
        p.1 < (applyOps prePairs r).size ∧ p.2 < (applyOps prePairs r).size := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; rw [applyOps_size]; unfold Wire at *; dsimp only; omega
    have h2 : ∀ t, run (cnotProgram [(off + st.src, off + st.dst)]) t (withR8Tag20 (applyOps prePairs r) x dim slot st.tags ph) =
        withR8Tag20 (applyOps [(off + st.src, off + st.dst)] (applyOps prePairs r)) x dim slot st.tags ph := fun t => by
      simpa only [withR8Tag20, applyOps_size] using run_ops [(off + st.src, off + st.dst)] (applyOps prePairs r) x dim _ ph t hmidB
    rw [h2]
    have hrevB : ∀ p ∈ prePairs.reverse,
        p.1 < (applyOps [(off + st.src, off + st.dst)] (applyOps prePairs r)).size ∧
        p.2 < (applyOps [(off + st.src, off + st.dst)] (applyOps prePairs r)).size := by
      intro p hp; rw [applyOps_size, applyOps_size]; exact hpreRevB p hp
    have h3 : ∀ t, run (cnotProgram prePairs.reverse) t (withR8Tag20 (applyOps [(off + st.src, off + st.dst)] (applyOps prePairs r)) x dim slot st.tags ph) =
        withR8Tag20 (applyOps prePairs.reverse (applyOps [(off + st.src, off + st.dst)] (applyOps prePairs r))) x dim slot st.tags ph := fun t => by
      simpa only [withR8Tag20, applyOps_size] using
        run_ops prePairs.reverse (applyOps [(off + st.src, off + st.dst)] (applyOps prePairs r)) x dim _ ph t hrevB
    rw [h3]
    have hcomb : applyOps prePairs.reverse (applyOps [(off + st.src, off + st.dst)] (applyOps prePairs r)) = applyOps (r8Ops off st) r := by
      simp [r8Ops, applyOps, prePairs, List.foldl_append]
    rw [hcomb]
    simpa only [r8StepRows20, yes, if_true, applyOps_size] using
      tag_r8_restore20 (applyOps (r8Ops off st) r) x dim slot st.tags htags ph _

/-! ## Primary & component row semantics -/

private theorem run_parts20 {α} (xs : List α) (g : α → Program) (next : Rows → α → Rows)
    (n : Nat) (x : Nat → Bool) (dim slot : Nat) (ph : Bool) (m : List Bool) (r : Rows) (size : r.size = n)
    (keep : ∀ r a, (next r a).size = r.size)
    (step : ∀ a ∈ xs, ∀ r : Rows, r.size = n → ∀ m,
      run (g a) m (frame20 r x dim slot ph) = frame20 (next r a) x dim slot ph) :
    run (xs.flatMap g) m (frame20 r x dim slot ph) = frame20 (xs.foldl next r) x dim slot ph := by
  induction xs generalizing r m with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons, run_append, run_take, step a (by simp) r size]
    exact ih _ _ ((keep r a).trans size) (fun y hy => step y (List.mem_cons_of_mem _ hy))

private theorem fold_size {α} (xs : List α) (f : Rows → α → Rows) (r : Rows)
    (h : ∀ r a, (f r a).size = r.size) : (xs.foldl f r).size = r.size := by
  induction xs generalizing r with
  | nil => rfl
  | cons a xs ih => exact (ih (f r a)).trans (h r a)

def scalars20 (r : Rows) (p m off slot : Nat) (mir : Bool) : Rows :=
  (List.range m).foldl (fun a j => scalarRows20 a p mir slot (off + fieldDegree p * j)) r

@[simp] theorem scalars20_size (r : Rows) (p m off slot : Nat) (mir : Bool) :
    (scalars20 r p m off slot mir).size = r.size := fold_size _ _ _ (fun _ _ => scalarRows20_size ..)

def r8Rows20 (r : Rows) (off slot : Nat) (mir : Bool) : Rows :=
  (pascalR8Steps20 mir).foldl (fun a st => r8StepRows20 a slot off st) r

@[simp] theorem r8Rows20_size (r : Rows) (off slot : Nat) (mir : Bool) :
    (r8Rows20 r off slot mir).size = r.size := fold_size _ _ _ (fun _ _ => r8StepRows20_size ..)

def primaryRows20 (r : Rows) (off p m slot : Nat) (mir : Bool) : Rows :=
  let d := fieldDegree p
  if d == 8 && m == 2 then r8Rows20 (scalars20 r p m off slot mir) off slot mir
  else scalars20 r p m off slot mir

@[simp] theorem primaryRows20_size (r : Rows) (off p m slot : Nat) (mir : Bool) :
    (primaryRows20 r off p m slot mir).size = r.size := by
  unfold primaryRows20; dsimp only; split <;> simp

theorem frame_primary20 (r : Rows) (p : Nat) (hp : UsedField20 p) (mir : Bool) (off m slot dim : Nat)
    (small : slot < 32) (endp : off + fieldDegree p * m ≤ r.size) (x : Nat → Bool) (ph : Bool) (tape : List Bool) :
    run (primary20 r.size off p m mir) tape (frame20 r x dim slot ph) =
      frame20 (primaryRows20 r off p m slot mir) x dim slot ph := by
  let d := fieldDegree p
  change off + d * m ≤ r.size at endp
  have scalar := run_parts20 (List.range m)
    (fun j => renameProgram (fieldPlace20 r.size (off + d * j)) (fieldCore20 p mir))
    (fun a j => scalarRows20 a p mir slot (off + d * j)) r.size x dim slot ph tape r rfl
    (fun _ _ => scalarRows20_size ..) (by
      intro j hj a size tape
      have limit := Nat.mul_le_mul_left d (show j + 1 ≤ m from List.mem_range.mp hj)
      rw [Nat.mul_succ] at limit
      rw [← size]
      exact frame_field20 a p hp mir _ _ _ small (by change off + d * j + d ≤ a.size; rw [size]; omega) x ph tape)
  unfold primary20 primaryRows20; dsimp only
  rw [run_append, run_take, scalar]
  by_cases h82 : (fieldDegree p == 8 && m == 2) = true
  · have h82' := h82; simp only [Bool.and_eq_true, beq_iff_eq] at h82'
    have h16 : d * m = 16 := by change fieldDegree p * m = 16; rw [h82'.1, h82'.2]
    rw [if_pos h82, if_pos h82]
    unfold pascalR8_20 r8Rows20
    apply run_parts20 (pascalR8Steps20 mir) (r8Step20 r.size off) (fun a st => r8StepRows20 a slot off st) r.size _ _ _ _ _ _
      (scalars20_size ..) (fun _ _ => r8StepRows20_size ..)
    intro st hst a size tape
    rw [← size]
    exact frame_r8Step20 a off st (List.all_eq_true.mp (pascalR8Steps20_good' mir) st hst)
      (by rw [size]; omega) x dim slot ph tape
  · rw [if_neg h82, if_neg h82]; rfl

def extent20 (parts : List (Nat × Nat)) : Nat :=
  parts.foldr (fun x r => fieldDegree x.1 * x.2 + r) 0

def componentRows20 (mir : Bool) (slot : Nat) : Nat → List (Nat × Nat) → Rows → Rows
  | _, [], r => r
  | off, (p, m) :: ps, r => componentRows20 mir slot (off + fieldDegree p * m) ps (primaryRows20 r off p m slot mir)

@[simp] theorem componentRows20_size (mir : Bool) (slot off : Nat) (parts : List (Nat × Nat)) (r : Rows) :
    (componentRows20 mir slot off parts r).size = r.size := by
  induction parts generalizing off r with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨p, m⟩ := pair
    exact (ih _ _).trans (primaryRows20_size ..)

theorem frame_components20 (r : Rows) (mir : Bool) (off slot dim : Nat) (parts : List (Nat × Nat))
    (small : slot < 32) (endp : off + extent20 parts ≤ r.size) (fields : ∀ pair ∈ parts, UsedField20 pair.1)
    (x : Nat → Bool) (ph : Bool) (tape : List Bool) :
    run (components20 r.size mir off parts) tape (frame20 r x dim slot ph) =
      frame20 (componentRows20 mir slot off parts r) x dim slot ph := by
  induction parts generalizing off r tape with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨p, m⟩ := pair
    change off + (fieldDegree p * m + extent20 tail) ≤ r.size at endp
    rw [components20, run_append, run_take,
      frame_primary20 r p (fields (p, m) (by simp)) mir off m slot dim small (by omega)]
    let new := primaryRows20 r off p m slot mir
    have eq : new.size = r.size := primaryRows20_size ..
    rw [← eq]
    exact ih new _ (by omega) (fun a ha => fields a (List.mem_cons_of_mem _ ha)) _

/-! ## Primary-component coordinate tables (`encoded20`, `basisWord20`, `prototype20`) -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.encoded20
def clipShift (dim k a : Nat) : Nat := (a >>> k) &&& (2 ^ dim - 1)

theorem clip_zero (dim k : Nat) : clipShift dim k 0 = 0 := by simp [clipShift]

theorem clip_xor (dim k a b : Nat) : clipShift dim k (a ^^^ b) = clipShift dim k a ^^^ clipShift dim k b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [clipShift, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor]
  cases (2 ^ dim - 1).testBit i <;> simp

def plain20 (n dim k : Nat) : Rows := (units n).map (clipShift dim k)
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.coded20
@[simp] theorem plain20_size (n dim k : Nat) : (plain20 n dim k).size = n := by simp [plain20, units]

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.encode_of_receipt20
def entryShift (mir : Bool) (slot : Nat) : Nat := if mir then slot - 1 else 0
def exitShift (mir : Bool) (slot : Nat) : Nat := if mir then 0 else slot - 1

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.CoordinatesOK20
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.ActionOK20
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.schedule20_extent'
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.schedule20_fields'
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.logical20_action
theorem plain20_bits (n dim k v q : Nat) (small : v < 2 ^ dim) (hq : q < n) :
    rowValue v.testBit (Matrix20.read (plain20 n dim k) q) dim = (v <<< k).testBit q := by
  have rd : Matrix20.read (plain20 n dim k) q = clipShift dim k (2 ^ q) := by
    simp [Matrix20.read, plain20, units, hq]
  rw [rd]
  by_cases fits : k ≤ q
  · have equal := rowValue_congr v.testBit dim (clipShift dim k (2 ^ q)) (2 ^ (q - k)) (by
      intro i hi
      simp only [clipShift, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
        Nat.testBit_two_pow, hi, decide_true, Bool.and_true]
      exact decide_eq_decide.mpr (by omega))
    rw [equal, value_unit, Nat.testBit_shiftLeft]
    by_cases bound : q - k < dim
    · simp [fits, bound]
    · have high := Nat.testBit_lt_two_pow (lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : dim ≤ q - k)))
      simp [fits, bound, high]
  · have equal := rowValue_congr v.testBit dim (clipShift dim k (2 ^ q)) 0 (by
      intro i _
      simp [clipShift, Nat.testBit_shiftRight, show q ≠ k + i by omega])
    rw [equal, rowValue_zero, Nat.testBit_shiftLeft]
    simp [fits]

/-! ## Packed basis & prototype certificates (5 widths, 24 primaries, 22 slots) -/

namespace Packed20

def width : Nat := 144

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.basisWord20
def digit (w a i : Nat) : Nat := (a / 2 ^ (w * i)) % 2 ^ w

def mark (w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, bits => (if bits.testBit 0 then 1 else 0) + 2 ^ w * mark w n (bits >>> 1)

def unitDigits (w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, start => 2 ^ start + 2 ^ w * unitDigits w n (start + 1)

def identityWord (w n : Nat) : Nat := unitDigits w n 0

def step (n : Nat) (bits : Nat) (v : (Nat × Nat) × Nat) : Nat :=
  let i := v.2
  let y := bits ^^^ (digit width bits i * mark width n v.1.2)
  if v.1.1 < n then y ^^^ (digit width y v.1.1 <<< (width * i)) else y

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.encoding20
def sweep (r : Rows) (i mask : Nat) : Rows :=
  Array.ofFn fun q : Fin r.size => if mask.testBit q.val then read r q.val ^^^ read r i else read r q.val

@[simp] theorem sweep_size (r : Rows) (i mask : Nat) : (sweep r i mask).size = r.size := by simp [sweep]

def pivotBack (n : Nat) (r : Rows) (v : (Nat × Nat) × Nat) : Rows :=
  let s := sweep r v.2 v.1.2
  if v.1.1 < n then applyPair s (v.1.1, v.2) else s

@[simp] theorem pivotBack_size (n : Nat) (r : Rows) (v : (Nat × Nat) × Nat) :
    (pivotBack n r v).size = r.size := by
  unfold pivotBack; split <;> simp

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.fastBasis20
theorem backward_row (n i donor mask : Nat) (r : Rows) (size : r.size = n)
    (clean : mask.testBit i = false) :
    applyOps (elimStep n i (donor, mask)).reverse r = pivotBack n r ((donor, mask), i) := by
  let xs := (selected n mask).reverse
  have hnd : xs.Nodup := List.nodup_reverse.mpr (List.nodup_range.filter _)
  have hxs : ∀ j ∈ xs, j < n ∧ mask.testBit j = true ∧ j ≠ i := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := List.mem_filter.mp (List.mem_reverse.mp hj)
    refine ⟨List.mem_range.mp hj1, hj2, ?_⟩
    rintro rfl; rw [clean] at hj2; cases hj2
  have fast : ∀ (ys : List Nat) (a : Rows), a.size = n → ys.Nodup → (∀ j ∈ ys, j < n ∧ j ≠ i) →
      applyOps (ys.map (fun j => (i, j))) a =
        Array.ofFn fun q : Fin a.size => if q.val ∈ ys then read a q.val ^^^ read a i else read a q.val := by
    intro ys; induction ys with
    | nil =>
      intro a _ _ _
      apply Array.ext (by simp)
      intro q _ _
      simp [applyOps, Matrix20.read]
    | cons j ys ih =>
      intro a sz nd good
      obtain ⟨nj, ndy⟩ := List.nodup_cons.mp nd
      obtain ⟨hjlt, hjne⟩ := good j (List.mem_cons_self ..)
      have gy : ∀ k ∈ ys, k < n ∧ k ≠ i := fun k hk => good k (List.mem_cons_of_mem _ hk)
      change applyOps (ys.map (fun k => (i, k))) (applyPair a (i, j)) = _
      rw [ih (applyPair a (i, j)) ((applyPair_size ..).trans sz) ndy gy]
      apply Array.ext (by simp)
      intro q _ h2
      have hqa : q < a.size := by simpa using h2
      have hja : j < a.size := sz ▸ hjlt
      simp only [Array.getElem_ofFn, List.mem_cons, apply_read _ _ _ _ hja]
      by_cases eq : q = j
      · subst eq; simp [nj]
      · simp [eq, hjne.symm]
  have hsw : applyOps (xs.map (fun j => (i, j))) r = sweep r i mask := by
    rw [fast xs r size hnd (fun j hj => ⟨(hxs j hj).1, (hxs j hj).2.2⟩)]
    apply Array.ext (by simp)
    intro q h1 h2
    have hqn : q < n := size ▸ (by simpa using h2)
    have hmem : q ∈ xs ↔ mask.testBit q = true := by
      simp [xs, selected, List.mem_reverse, List.mem_filter, List.mem_range, hqn]
    simp [sweep, hmem]
  unfold elimStep pivotBack
  dsimp only
  rw [List.reverse_append, ← List.map_reverse]
  change applyOps (xs.map (fun j => (i, j)) ++ _) r = _
  rw [show ∀ ys zs (a : Rows), applyOps (ys ++ zs) a = applyOps zs (applyOps ys a) from fun _ _ _ => List.foldl_append, hsw]
  split <;> rfl

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.pivotTest20
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.good_pivots20
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.fast_basis20_correct
theorem digit_bound (w a i : Nat) : digit w a i < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem digit_zero (w lo hi : Nat) (h : lo < 2 ^ w) : digit w (lo + 2 ^ w * hi) 0 = lo := by
  simp [digit, Nat.mod_eq_of_lt h]

theorem digit_succ (w lo hi i : Nat) (h : lo < 2 ^ w) : digit w (lo + 2 ^ w * hi) (i + 1) = digit w hi i := by
  simp only [digit, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (w * i)) (2 ^ w)]
  rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h, Nat.zero_add]

theorem digit_xor (w a b i : Nat) : digit w (a ^^^ b) i = digit w a i ^^^ digit w b i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [digit, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_xor]
  cases decide (j < w) <;> simp

theorem digit_mark_mul (w n mask v q : Nat) (sv : v < 2 ^ w) (hq : q < n) :
    digit w (v * mark w n mask) q = if mask.testBit q then v else 0 := by
  induction n generalizing mask q with
  | zero => omega
  | succ n ih =>
    have eq : v * mark w (n + 1) mask = (if mask.testBit 0 then v else 0) + 2 ^ w * (v * mark w n (mask >>> 1)) := by
      rw [mark, Nat.mul_add, Nat.mul_left_comm v (2 ^ w)]
      cases mask.testBit 0 <;> simp
    have low : (if mask.testBit 0 then v else 0) < 2 ^ w := by split <;> first | exact sv | exact Nat.two_pow_pos _
    rw [eq]
    cases q with
    | zero => exact digit_zero _ _ _ low
    | succ q => rw [digit_succ _ _ _ _ low, ih _ _ (by omega), Nat.testBit_shiftRight, Nat.one_add]

theorem digit_single (w v i q : Nat) (sv : v < 2 ^ w) :
    digit w (v <<< (w * i)) q = if q = i then v else 0 := by
  induction i generalizing q with
  | zero =>
    simp only [Nat.mul_zero, Nat.shiftLeft_zero]
    cases q with
    | zero => simp [digit, Nat.mod_eq_of_lt sv]
    | succ q => simpa [digit] using digit_succ w v 0 q sv
  | succ i ih =>
    have e : v <<< (w * (i + 1)) = 0 + 2 ^ w * (v <<< (w * i)) := by
      rw [Nat.mul_succ, Nat.shiftLeft_eq, Nat.pow_add, Nat.shiftLeft_eq, Nat.zero_add]; ac_rfl
    rw [e]
    cases q with
    | zero => simpa using digit_zero w 0 _ (Nat.two_pow_pos w)
    | succ q => simpa only [Nat.succ.injEq, ih] using digit_succ w 0 (v <<< (w * i)) q (Nat.two_pow_pos w)

theorem digit_units (w n start q : Nat) (bound : start + n ≤ w) (hq : q < n) :
    digit w (unitDigits w n start) q = 2 ^ (start + q) := by
  induction n generalizing start q with
  | zero => omega
  | succ n ih =>
    have low : 2 ^ start < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [unitDigits]
    cases q with
    | zero => simpa using digit_zero w (2 ^ start) _ low
    | succ q => rw [digit_succ _ _ _ _ low, ih _ _ (by omega) (by omega), show start + 1 + q = start + (q + 1) by omega]

def Matches (x : Nat) (r : Rows) : Prop := ∀ q < r.size, Matrix20.read r q = digit width x q

theorem matches_step (n : Nat) (x : Nat) (r : Rows) (v : (Nat × Nat) × Nat) (size : r.size = n)
    (hi : v.2 < n) (agree : Matches x r) : Matches (step n x v) (pivotBack n r v) := by
  let i := v.2
  let mask := v.1.2
  let y := x ^^^ (digit width x i * mark width n mask)
  have mid : Matches y (sweep r i mask) := by
    intro q hq
    have sq : q < r.size := by simpa only [sweep_size] using hq
    have si : i < r.size := size ▸ hi
    change Matrix20.read (sweep r i mask) q = digit width (x ^^^ (digit width x i * mark width n mask)) q
    rw [digit_xor, digit_mark_mul _ _ _ _ _ (digit_bound ..) (size ▸ sq)]
    have readRow : Matrix20.read (sweep r i mask) q =
        if mask.testBit q then Matrix20.read r q ^^^ Matrix20.read r i else Matrix20.read r q := by
      simp [sweep, Matrix20.read, sq]
    rw [readRow, agree q sq, agree i si]
    cases mask.testBit q <;> simp
  change Matches (if v.1.1 < n then y ^^^ (digit width y v.1.1 <<< (width * i)) else y)
    (if v.1.1 < n then applyPair (sweep r i mask) (v.1.1, i) else sweep r i mask)
  split
  · rename_i inside
    intro q hq
    have sz : (sweep r i mask).size = n := (sweep_size ..).trans size
    have sq : q < (sweep r i mask).size := by simpa only [applyPair_size] using hq
    rw [apply_read _ _ _ _ (sz ▸ hi), digit_xor, digit_single _ _ _ _ (digit_bound ..),
      mid q sq, mid i (sz ▸ hi), mid v.1.1 (sz ▸ inside)]
    by_cases hit : q = i <;> simp [hit]
  · exact mid

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.encoding20_matches
def spreadFour (x : Nat) : Nat :=
  let pairs := (x ||| (x <<< (2 * (width - 1)))) &&& (3 ||| (3 <<< (2 * width)))
  (pairs ||| (pairs <<< (width - 1))) &&& (1 ||| (1 <<< width) ||| (1 <<< (2 * width)) ||| (1 <<< (3 * width)))

private theorem four_checked : ∀ a : Fin 16, spreadFour a.val = mark width 4 a.val := by decide +kernel

private theorem mark_congr (n a b : Nat) (eq : ∀ i < n, a.testBit i = b.testBit i) : mark width n a = mark width n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [mark, eq 0 (Nat.zero_lt_succ _)]
    rw [ih (a >>> 1) (b >>> 1) (fun i hi => by simp only [Nat.testBit_shiftRight]; exact eq _ (by omega))]

theorem four (a : Nat) : mark width 4 a = spreadFour (a % 16) := by
  rw [four_checked ⟨a % 16, Nat.mod_lt _ (by decide)⟩]
  apply mark_congr
  intro i hi
  change a.testBit i = (a % 2 ^ 4).testBit i
  rw [Nat.testBit_mod_two_pow]; simp [hi]

private theorem mark_add (n m bits : Nat) :
    mark width (n + m) bits = mark width n bits + 2 ^ (width * n) * mark width m (bits >>> n) := by
  induction n generalizing bits with
  | zero => simp [mark]
  | succ n ih =>
    rw [Nat.succ_add, mark, ih, mark, ← Nat.shiftRight_add, Nat.one_add, Nat.mul_succ, Nat.pow_add]
    ring

def spreadChunks (r : Nat) : Nat → Nat → Nat
  | 0, a => mark width r a
  | c + 1, a => spreadFour (a % 16) + (spreadChunks r c (a >>> 4) <<< (4 * width))

private theorem spreadChunks_eq (r c bits : Nat) : mark width (4 * c + r) bits = spreadChunks r c bits := by
  induction c generalizing bits with
  | zero => simp [spreadChunks]
  | succ c ih =>
    rw [show 4 * (c + 1) + r = 4 + (4 * c + r) by omega, mark_add, four, ih, spreadChunks, Nat.shiftLeft_eq]
    simp [Nat.mul_comm]

def capture (w value i : Nat) : Nat := (value >>> (w * i)) &&& (2 ^ w - 1)

theorem capture_eq (w value i : Nat) : capture w value i = digit w value i := by
  simp only [capture, digit, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

def quickStep (n : Nat) (bits : Nat) (v : (Nat × Nat) × Nat) : Nat :=
  let i := v.2
  let marks := spreadChunks (n % 4) (n / 4) v.1.2
  let mid := bits ^^^ (capture width bits i * marks)
  if v.1.1 < n then mid ^^^ (capture width mid v.1.1 <<< (width * i)) else mid

theorem quickStep_eq (n : Nat) : quickStep n = step n := by
  funext bits v
  unfold quickStep step
  simp only [capture_eq, ← spreadChunks_eq, Nat.div_add_mod]

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.quickEncoding20
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.quickEncoding20_eq
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.packed_id_84
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.packed_id_94
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.packed_id_104
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.packed_id_113
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.packed_id_123
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.packed_identity20
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.recorded20
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.coordinates_checked20
/-! ## Fast scalar & packed word actions -/

def fastScalar20 (p : Nat) (mir : Bool) (slot : Nat) (data : Nat → Nat) (q : Nat) : Nat :=
  if 1 ≤ slot ∧ slot ≤ 21 then
    let d := fieldDegree p
    (selected d (rowMask20 p mir q >>> ((slot - 1) * d))).foldl (fun a j => a ^^^ data j) (data q)
  else data q

private theorem zeros (n a : Nat) : (List.replicate n 0).foldl Nat.xor a = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldl_cons, show Nat.xor a 0 = a from Nat.xor_zero a, ih]

theorem scalar_fast20 (p : Nat) (mir : Bool) (slot : Nat) (data : Nat → Nat) (q : Nat) :
    scalarRow20 p mir (fun k => decide (slot = k + 1)) data q = fastScalar20 p mir slot data q := by
  let js := fun k => selected (fieldDegree p) (rowMask20 p mir q >>> (k * fieldDegree p))
  have all (ks : List Nat) (nd : ks.Nodup) (a : Nat) :
      (ks.flatMap (fun k => (js k).map fun j => if decide (slot = k + 1) then data j else 0)).foldl Nat.xor a =
      if 1 ≤ slot ∧ slot - 1 ∈ ks then (js (slot - 1)).foldl (fun v j => v ^^^ data j) a else a := by
    induction ks generalizing a with
    | nil => simp
    | cons k ks ih =>
      rw [List.flatMap_cons, List.foldl_append, ih (List.nodup_cons.mp nd).2]
      by_cases eq : slot = k + 1
      · subst slot; simp [List.nodup_cons.mp nd, List.foldl_map]; rfl
      · have no : 1 ≤ slot → slot - 1 ≠ k := by omega
        by_cases low : 1 ≤ slot <;> simp [eq, low, no, zeros]
  unfold scalarRow20 accumulate20 fastScalar20
  change _ = if 1 ≤ slot ∧ slot ≤ 21 then (js (slot - 1)).foldl _ (data q) else data q
  rw [all (List.range 21) List.nodup_range]
  simp only [List.mem_range]
  by_cases valid : 1 ≤ slot ∧ slot ≤ 21
  · rw [if_pos valid, if_pos (by omega)]
  · rw [if_neg valid, if_neg (by omega)]

def pack (w : Nat) : List Nat → Nat
  | [] => 0
  | a :: xs => a + 2 ^ w * pack w xs

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.codedWord20
def put (x q value : Nat) : Nat := x ^^^ ((digit width x q ^^^ value) <<< (width * q))

def replace (x : Nat) (indices : List Nat) (value : Nat → Nat) : Nat :=
  indices.foldl (fun acc q => put acc q (value q)) x

def scalarWord20 (x p : Nat) (mir : Bool) (slot off : Nat) : Nat :=
  let d := fieldDegree p
  let localData := fun j => digit width x (off + j)
  replace x ((List.range d).map (off + ·)) (fun q => fastScalar20 p mir slot localData (q - off))

def cxWord (x : Nat) (op : Wire × Wire) : Nat := x ^^^ (digit width x op.1 <<< (width * op.2))

def r8StepWord20 (n x slot off : Nat) (st : R8Step) : Nat :=
  if r8Enabled20 n slot st.tags then (r8Ops off st).foldl cxWord x else x

def primaryWord20 (n x off p m slot : Nat) (mir : Bool) : Nat :=
  let d := fieldDegree p
  let scalar := (List.range m).foldl (fun a j => scalarWord20 a p mir slot (off + d * j)) x
  if d == 8 && m == 2 then (pascalR8Steps20 mir).foldl (fun a st => r8StepWord20 n a slot off st) scalar
  else scalar

def componentWord20 (n : Nat) (mir : Bool) (slot : Nat) : Nat → List (Nat × Nat) → Nat → Nat
  | _, [], x => x
  | off, (p, m) :: ps, x => componentWord20 n mir slot (off + fieldDegree p * m) ps (primaryWord20 n x off p m slot mir)

def prototype20 : Nat → Rows
  | 11 => #[19891781826937379155528292012389348046057, 26751016939674406450538047878730502544698, 9945890913468689577764146006194674023028, 14335269661968236889415737841593606611112, 3583817415492059222353934460398401652778, 2778256082484571133056277085397870717472]
  | 13 => #[15776240759295162778522438492584655346873, 31552481518590325557044876985169310693746, 7888120379647581389261219246292327673436, 14303366242839227460136622698029229148328, 2945749032911870636771631589110852397090, 736437258227967659192907897277713099272]
  | 19 => #[40006995905761713665020287229952780727697, 10445392358955229623541529622652388974258, 20890784717910459247083059245304777948516, 41781569435820918494166118490609555897032]
  | 21 => #[6913673486647638622747928531947036677201, 13827346973295277245495857063894073354402, 23506489854601971317342957008619924702484, 3456836743323819311373964265973518338600]
  | 25 => #[9167965271024970566755654085954890144497, 18335930542049941133511308171909780288994, 36671861084099882267022616343819560577988, 26362054118452546945033801918610610605432]
  | 31 => #[23885626787740712790203327282952504133169, 25290663657607813542568228887832063199826, 28100737397342015047298032097591181333140, 33720884876810418056757638517109417599768, 723806872355779175460706887362197094944, 3406149987556607884520973587586809858562, 851537496889151971130243396896702464640, 11580909957692466807371310197795153519112]
  | 37 => #[27932194474876813705862654941247809506593, 12308245983873504088413360131229287946818, 8936042180094617128646825586564267571620, 17872084360189234257293651173128535143240, 35744168720378468514587302346257070286480]
  | 41 => #[36094934679621090185235730441252256902817, 28633726393362057047159511131238182739266, 13711309820843990771007072511210034412164, 19912769411375303377136920048129646992296, 39825538822750606754273840096259293984592]
  | 47 => #[30658970243285579744134829468376532194721, 37488565857482452575888569478124830015202, 2147662105671554075591347169113162475620, 29442814043761456597689682242727298581864, 15329485121642789872067414734188266097360]
  | 55 => #[26577339978445334316881955795361126411489, 27966559955322353983857018769224893216034, 36162927218825386740466089659602859951780, 28769711471770650157620229567939388837192, 35066741472162728820096952773313728738928]
  | 59 => #[29302661214131106759681126940329769575777, 41564138030242591077700874207736609271714, 39572133094605058832089798664206887477060, 21280070249030678600253205989750735084520, 14651330607065553379840563470164884787888]
  | 61 => #[12960823162984049230176067084423683502689, 25921646325968098460352134168847367005378, 21198763180058997619339976184866689137636, 30815457268108921413459970064887262578088, 6480411581492024615088033542211841751344]
  | 67 => #[5612898168739760699118325677947147851841, 16508956679978163768089428834160722520258, 33017913359956327536178857668321445040516, 22479683754032531749045765585376559014664, 1403224542184940174779581419486786962960, 2806449084369880349559162838973573925920]
  | 73 => #[5540409574916258348366490672861666378305, 11080819149832516696732981345723332756610, 22161638299665033393465962691446665513220, 6137069067599547708959805053015999680584, 12274138135199095417919610106031999361168, 24548276270398190835839220212063998722336]
  | 87 => #[27362919031636673446739759945993092909377, 38359814407180529648487051612759219067842, 16712370790895707898330997585915954495172, 33424741581791415796661995171831908990344, 6840729757909168361684939986498273227344, 13681459515818336723369879972996546454688]
  | 91 => #[27372219399588054867180962274776991481665, 38305291753722314268414382140296848687554, 33054440541564505213516814529327366308740, 6197333074470603536525635454041888143432, 39510162074307106209279202882143996170192, 35464181182734089095246456013021661274016]
  | 97 => #[38200792174768201734171875260307186560961, 32845441383656280145031800769348042055554, 22134739801432436966751651787429753044740, 713336636984750610191353823593175023112, 1426673273969501220382707647186350046224, 40878467570324162528741912505786758813664]
  | 103 => #[38258357778774199124717167290533158753217, 5681976867193784513574609413500699653186, 27577712907874688609168381682885250644804, 11599282849869253895024813614504170223240, 23198565699738507790049627229008340446480, 40907250372327161224014558520899744909792]
  | 109 => #[38238675932949108488738639650430836089281, 32921208900018093654165329549595341112194, 16718705178551462680998185954322089879236, 6162425061542662956099276761555451669576, 12324850123085325912198553523110903339152, 19119337966474554244369319825215418044640]
  | 115 => #[16494610391059644869125081907946136850113, 27408010022837731364564513908734468641602, 11259877079795339405817078066202606216836, 22519754159590678811634156132405212433672, 17741038247179463671969115915000199926992, 30025376678469884096218515829606233958240]
  | 117 => #[16443077378215551972977953031434699092673, 32886154756431103945955906062869398185346, 38489061122212814880900440187688792750532, 33421979278545506438488930624111254434696, 39554728637608372533982710439920260797904, 29999610172047837648144951391350515079520]
  | 257 => #[43556142965880123323311949751266331066367, 14518714321960041107770649917088777022122, 26133685779528073993987169850759798639820, 2903742864392008221554129983417755404424, 38431890852247167638216426251117350940912, 11102546246204737317706967583656123605152, 22034284088621709445910751050640614539456, 170808403787765189503184116671632670848, 338958311018522360492699998064329424640, 225972207345681573661799998709552949760, 271166648814817888394159998451463539712, 180777765876545258929439998967642359808, 319019586840962221640188233472310046720, 212679724560641481093458822314873364480, 255215669472769777312150586777848037376, 170143779648513184874767057851898691584]
  | 2047 => #[8170766438152402225770292478986942417921, 13617944063587337042950487464978237363202, 24512299314457206677310877436960827253764, 2744866850316822622719707629659675968520, 2766144887916177836849317766323704464400, 2808700963114888265108538039651761456160, 2893813113512309121626978586307875439680, 3064037414307150834663859679620103406720, 3404486015896834260737621866244559340800, 4085383219076201112885146239493471208960]
  | 8191 => #[2041943462202169131504308229091230756865, 3403239103670281885840513715152051261442, 6125830386606507394512924687273692270596, 11571012952478958411857746631516974288904, 22461378084223860446547390520003538325520, 685965381833541192614728545710335332384, 691282942933026008061354348390260412480, 701918065131995638954605953750110572672, 723188309529934900741109164469810893056, 765728798325813424314115585909211533824, 850809775917570471460128428788012815360, 1020971731101084565752154114545615378432]
  | _ => #[]

def prototypeWord20 (p m dim k : Nat) : Nat :=
  pack width (((prototype20 p).toList.take (fieldDegree p * m)).map (clipShift dim k))

def prototypeTest20 (p m slot : Nat) (mir : Bool) : Bool :=
  let dim := 135 - (slot - 1)
  primaryWord20 (fieldDegree p * m) (prototypeWord20 p m dim (entryShift mir slot)) 0 p m slot mir ==
    prototypeWord20 p m dim (exitShift mir slot)

def UsedPrimary20 (p m : Nat) : Prop :=
  p = 11 ∧ m = 1 ∨ p = 13 ∧ m = 1 ∨ p = 19 ∧ m = 1 ∨ p = 21 ∧ m = 1 ∨ p = 25 ∧ m = 1 ∨ p = 31 ∧ m = 1 ∨ p = 37 ∧ m = 1 ∨ p = 41 ∧ m = 1 ∨ p = 47 ∧ m = 1 ∨ p = 55 ∧ m = 1 ∨ p = 59 ∧ m = 1 ∨ p = 61 ∧ m = 1 ∨ p = 67 ∧ m = 1 ∨ p = 73 ∧ m = 1 ∨ p = 87 ∧ m = 1 ∨ p = 91 ∧ m = 1 ∨ p = 97 ∧ m = 1 ∨ p = 103 ∧ m = 1 ∨ p = 109 ∧ m = 1 ∨ p = 115 ∧ m = 1 ∨ p = 117 ∧ m = 1 ∨ p = 257 ∧ m = 1 ∨ p = 257 ∧ m = 2 ∨ p = 2047 ∧ m = 1 ∨ p = 8191 ∧ m = 1

set_option synthInstance.maxSize 1024 in
instance (p m : Nat) : Decidable (UsedPrimary20 p m) := by unfold UsedPrimary20; infer_instance

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.tableOK20
private theorem pt20_11_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 11 1 s.val b = true := by decide +kernel
private theorem pt20_13_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 13 1 s.val b = true := by decide +kernel
private theorem pt20_19_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 19 1 s.val b = true := by decide +kernel
private theorem pt20_21_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 21 1 s.val b = true := by decide +kernel
private theorem pt20_25_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 25 1 s.val b = true := by decide +kernel
private theorem pt20_31_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 31 1 s.val b = true := by decide +kernel
private theorem pt20_37_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 37 1 s.val b = true := by decide +kernel
private theorem pt20_41_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 41 1 s.val b = true := by decide +kernel
private theorem pt20_47_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 47 1 s.val b = true := by decide +kernel
private theorem pt20_55_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 55 1 s.val b = true := by decide +kernel
private theorem pt20_59_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 59 1 s.val b = true := by decide +kernel
private theorem pt20_61_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 61 1 s.val b = true := by decide +kernel
private theorem pt20_67_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 67 1 s.val b = true := by decide +kernel
private theorem pt20_73_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 73 1 s.val b = true := by decide +kernel
private theorem pt20_87_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 87 1 s.val b = true := by decide +kernel
private theorem pt20_91_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 91 1 s.val b = true := by decide +kernel
private theorem pt20_97_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 97 1 s.val b = true := by decide +kernel
private theorem pt20_103_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 103 1 s.val b = true := by decide +kernel
private theorem pt20_109_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 109 1 s.val b = true := by decide +kernel
private theorem pt20_115_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 115 1 s.val b = true := by decide +kernel
private theorem pt20_117_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 117 1 s.val b = true := by decide +kernel
private theorem pt20_257_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 257 1 s.val b = true := by decide +kernel
private theorem pt20_257_2 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 257 2 s.val b = true := by decide +kernel
private theorem pt20_2047_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 2047 1 s.val b = true := by decide +kernel
private theorem pt20_8191_1 : ∀ s : Fin 22, ∀ b : Bool, prototypeTest20 8191 1 s.val b = true := by decide +kernel

theorem prototype_checked20 (p m : Nat) (hm : UsedPrimary20 p m) (slot : Fin 22) (mir : Bool) :
    prototypeTest20 p m slot.val mir = true := by
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact pt20_11_1 slot mir
  · exact pt20_13_1 slot mir
  · exact pt20_19_1 slot mir
  · exact pt20_21_1 slot mir
  · exact pt20_25_1 slot mir
  · exact pt20_31_1 slot mir
  · exact pt20_37_1 slot mir
  · exact pt20_41_1 slot mir
  · exact pt20_47_1 slot mir
  · exact pt20_55_1 slot mir
  · exact pt20_59_1 slot mir
  · exact pt20_61_1 slot mir
  · exact pt20_67_1 slot mir
  · exact pt20_73_1 slot mir
  · exact pt20_87_1 slot mir
  · exact pt20_91_1 slot mir
  · exact pt20_97_1 slot mir
  · exact pt20_103_1 slot mir
  · exact pt20_109_1 slot mir
  · exact pt20_115_1 slot mir
  · exact pt20_117_1 slot mir
  · exact pt20_257_1 slot mir
  · exact pt20_257_2 slot mir
  · exact pt20_2047_1 slot mir
  · exact pt20_8191_1 slot mir

theorem prototype_size20 (p m : Nat) (hm : UsedPrimary20 p m) : fieldDegree p * m ≤ (prototype20 p).size := by
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide


-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.table_checked20
theorem digit_pack (xs : List Nat) (q : Nat) (hq : q < xs.length)
    (bound : ∀ v ∈ xs, v < 2 ^ width) : digit width (pack width xs) q = (xs[q]?).getD 0 := by
  induction xs generalizing q with
  | nil => simp at hq
  | cons a xs ih =>
    rw [pack]
    have low := bound a (List.mem_cons_self ..)
    cases q with
    | zero => exact digit_zero _ _ _ low
    | succ q => rw [digit_succ _ _ _ _ low]; exact ih _ (by simpa using hq) (fun v hv => bound v (List.mem_cons_of_mem _ hv))

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.coded20_matches
theorem digit_put (x i q v : Nat) (hv : v < 2 ^ width) : digit width (put x i v) q =
    if q = i then v else digit width x q := by
  rw [put, digit_xor, digit_single _ _ _ _ (Nat.xor_lt_two_pow (digit_bound ..) hv)]
  by_cases e : q = i <;> simp [e]

private theorem digit_replace (x q : Nat) (xs : List Nat) (v : Nat → Nat) (bound : ∀ j ∈ xs, v j < 2 ^ width) :
    digit width (replace x xs v) q = if q ∈ xs then v q else digit width x q := by
  induction xs generalizing x with
  | nil => simp [replace]
  | cons a xs ih =>
    change digit width (replace (put x a (v a)) xs v) q = _
    rw [ih _ (fun j hj => bound j (List.mem_cons_of_mem _ hj)), digit_put _ _ _ _ (bound a (List.mem_cons_self ..))]
    by_cases ha : q = a <;> by_cases hx : q ∈ xs <;> simp [ha, hx]

private theorem fast_bound20 (p : Nat) (mir : Bool) (slot : Nat) (v : Nat → Nat) (q : Nat)
    (h : ∀ j, v j < 2 ^ width) : fastScalar20 p mir slot v q < 2 ^ width := by
  have fold (xs : List Nat) (a : Nat) (ha : a < 2 ^ width) : xs.foldl (fun w j => w ^^^ v j) a < 2 ^ width := by
    induction xs generalizing a with
    | nil => exact ha
    | cons j xs ih => exact ih _ (Nat.xor_lt_two_pow ha (h j))
  unfold fastScalar20
  split
  · exact fold _ _ (h q)
  · exact h q

theorem digit_scalar20 (p : Nat) (mir : Bool) (slot off x q : Nat) :
    digit width (scalarWord20 x p mir slot off) q = if off ≤ q ∧ q < off + fieldDegree p then
      fastScalar20 p mir slot (fun j => digit width x (off + j)) (q - off) else digit width x q := by
  unfold scalarWord20
  rw [digit_replace _ _ _ _ (fun j _ => fast_bound20 _ _ _ _ _ (fun _ => digit_bound ..))]
  have within : q ∈ (List.range (fieldDegree p)).map (off + ·) ↔ off ≤ q ∧ q < off + fieldDegree p := by
    constructor
    · rintro hit; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hit
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (List.mem_range.mp hj) _⟩
    · rintro ⟨lo, hi⟩
      exact List.mem_map.mpr ⟨q - off, List.mem_range.mpr ((Nat.sub_lt_iff_lt_add lo).mpr (Nat.add_comm off _ ▸ hi)), Nat.add_sub_of_le lo⟩
  simp only [within]

theorem digit_cx (x a b q : Nat) : digit width (cxWord x (a, b)) q =
    if q = b then digit width x q ^^^ digit width x a else digit width x q := by
  rw [cxWord, digit_xor, digit_single _ _ _ _ (digit_bound ..)]
  by_cases eq : q = b <;> simp [eq]

private theorem scalar20_matches (p : Nat) (mir : Bool) (slot off x : Nat) (r : Rows)
    (endp : off + fieldDegree p ≤ r.size) (h : Matches x r) :
    Matches (scalarWord20 x p mir slot off) (scalarRows20 r p mir slot off) := by
  intro q hq
  have sq : q < r.size := by simpa only [scalarRows20_size] using hq
  let d := fieldDegree p
  let data := fun j => digit width x (off + j)
  rw [scalar20_read sq, digit_scalar20]
  split
  · rename_i live
    have jBound : q - off < d := (Nat.sub_lt_iff_lt_add live.1).mpr (Nat.add_comm off d ▸ live.2)
    change scalarRow20 p mir _ _ _ = fastScalar20 p mir slot data (q - off)
    rw [← scalar_fast20]
    apply accumulate20_congr
    · exact h _ (lt_of_lt_of_le (Nat.add_lt_add_left jBound _) endp)
    · intro k j hj; dsimp only
      rw [show Matrix20.read r (off + j) = data j from h _ (lt_of_lt_of_le (Nat.add_lt_add_left hj _) endp)]
  · exact h q sq

private theorem cx_matches (x : Nat) (r : Rows) (p : Wire × Wire) (ha : p.1 < r.size) (hb : p.2 < r.size)
    (h : Matches x r) : Matches (cxWord x p) (applyPair r p) := by
  obtain ⟨a, b⟩ := p
  intro q hq
  have sq : q < r.size := by simpa only [applyPair_size] using hq
  rw [apply_read _ _ _ _ hb, cxWord, digit_xor, digit_single _ _ _ _ (digit_bound ..)]
  by_cases eq : q = b <;> simp [eq, h q sq, h a ha, h b hb]

private theorem fold_matches {α} (xs : List α) (f : Nat → α → Nat) (g : Rows → α → Rows) (n x : Nat) (r : Rows)
    (size : r.size = n) (h : Matches x r) (keep : ∀ r a, (g r a).size = r.size)
    (step : ∀ a ∈ xs, ∀ x r, r.size = n → Matches x r → Matches (f x a) (g r a)) :
    Matches (xs.foldl f x) (xs.foldl g r) := by
  induction xs generalizing x r with
  | nil => exact h
  | cons a xs ih =>
    exact ih _ _ ((keep r a).trans size) (step a (List.mem_cons_self ..) x r size h)
      (fun b hb => step b (List.mem_cons_of_mem _ hb))

private theorem r8Step20_matches (n x slot off : Nat) (st : R8Step) (hg : r8Step20Good' st = true)
    (r : Rows) (size : r.size = n) (endp : off + 16 ≤ n) (agree : Matches x r) :
    Matches (r8StepWord20 n x slot off st) (r8StepRows20 r slot off st) := by
  unfold r8StepWord20 r8StepRows20
  rw [size]
  split
  · apply fold_matches _ _ applyPair n _ _ size agree (fun _ _ => applyPair_size ..)
    intro p hp z a sz matcha
    obtain ⟨ha, hb, _⟩ := r8Ops_bounds20 a off st hg (sz ▸ endp) p hp
    exact cx_matches z a p ha hb matcha
  · exact agree

private theorem primary20_matches (n x off p m slot : Nat) (mir : Bool) (r : Rows) (size : r.size = n)
    (endp : off + fieldDegree p * m ≤ n) (agree : Matches x r) :
    Matches (primaryWord20 n x off p m slot mir) (primaryRows20 r off p m slot mir) := by
  let d := fieldDegree p
  have scalar := fold_matches (List.range m) (fun a j => scalarWord20 a p mir slot (off + d * j))
    (fun a j => scalarRows20 a p mir slot (off + d * j)) n _ _ size agree (fun _ _ => scalarRows20_size ..) (by
      intro j hj z a sz matcha
      have kj := Nat.mul_le_mul_left (fieldDegree p) (show j + 1 ≤ m from List.mem_range.mp hj)
      rw [Nat.mul_succ] at kj
      exact scalar20_matches p mir slot _ _ a (by dsimp [d]; rw [sz]; omega) matcha)
  unfold primaryWord20 primaryRows20; dsimp only
  by_cases h82 : (fieldDegree p == 8 && m == 2) = true
  · have h82' := h82; simp only [Bool.and_eq_true, beq_iff_eq] at h82'
    have h16 : fieldDegree p * m = 16 := by rw [h82'.1, h82'.2]
    rw [if_pos h82, if_pos h82]
    unfold r8Rows20
    apply fold_matches (pascalR8Steps20 mir) (fun a st => r8StepWord20 n a slot off st)
      (fun a st => r8StepRows20 a slot off st) n _ (scalars20 r p m off slot mir) ((scalars20_size ..).trans size) scalar
      (fun _ _ => r8StepRows20_size ..)
    exact fun st hst z a sz ma => r8Step20_matches n z slot off st (List.all_eq_true.mp (pascalR8Steps20_good' mir) st hst) a sz (by omega) ma
  · rw [if_neg h82, if_neg h82]; exact scalar

private theorem components20_match (n x off slot : Nat) (mir : Bool) (ps : List (Nat × Nat)) (r : Rows)
    (size : r.size = n) (endp : off + extent20 ps ≤ n) (agree : Matches x r) :
    Matches (componentWord20 n mir slot off ps x) (componentRows20 mir slot off ps r) := by
  induction ps generalizing x r off with
  | nil => exact agree
  | cons pair tail ih =>
    obtain ⟨p, m⟩ := pair
    change off + (fieldDegree p * m + extent20 tail) ≤ n at endp
    exact ih _ _ _ ((primaryRows20_size ..).trans size) (by omega)
      (primary20_matches n x off p m slot mir r size (by omega) agree)

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.action_of_digits20
structure Slice (f : Nat → Nat) (off len original bank block : Nat) : Prop where
  same : ∀ i < len, digit width bank (off + i) = f (digit width block i)
  exterior : ∀ q, (q < off ∨ off + len ≤ q) → digit width bank q = digit width original q

private theorem scalar20_linear (p : Nat) (mir : Bool) (slot i : Nat) (hi : i < fieldDegree p) (f : Nat → Nat)
    (fz : f 0 = 0) (fx : ∀ a b, f (a ^^^ b) = f a ^^^ f b) (u v : Nat → Nat)
    (rel : ∀ j < fieldDegree p, u j = f (v j)) :
    fastScalar20 p mir slot u i = f (fastScalar20 p mir slot v i) := by
  rw [← scalar_fast20, ← scalar_fast20]
  unfold scalarRow20
  rw [map_accumulate20 p mir i f Nat.xor Nat.xor fx]
  apply accumulate20_congr
  · exact rel i hi
  · intro k j hj
    by_cases hot : slot = k + 1
    · simpa [hot] using rel j hj
    · simpa [hot] using fz.symm

theorem slice_scalar20 (p : Nat) (mir : Bool) (slot off len j original bank block : Nat) (f : Nat → Nat)
    (fz : f 0 = 0) (fx : ∀ a b, f (a ^^^ b) = f a ^^^ f b) (endp : j + fieldDegree p ≤ len)
    (h : Slice f off len original bank block) :
    Slice f off len original (scalarWord20 bank p mir slot (off + j)) (scalarWord20 block p mir slot j) := by
  constructor
  · intro t ht
    rw [digit_scalar20, digit_scalar20]
    by_cases inside : j ≤ t ∧ t < j + fieldDegree p
    · have outer : off + j ≤ off + t ∧ off + t < off + j + fieldDegree p := by omega
      rw [if_pos outer, if_pos inside, show off + t - (off + j) = t - j by omega]
      apply scalar20_linear _ _ _ _ ((Nat.sub_lt_iff_lt_add inside.1).mpr (Nat.add_comm j _ ▸ inside.2)) f fz fx
      intro z hz; rw [Nat.add_assoc]; exact h.same _ (by omega)
    · rw [if_neg inside, if_neg (show ¬(off + j ≤ off + t ∧ off + t < off + j + fieldDegree p) by omega)]
      exact h.same t ht
  · intro q exterior
    rw [digit_scalar20, if_neg (by omega)]
    exact h.exterior q exterior

private theorem slice_cx (f : Nat → Nat) (fx : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (off len original bank block a b : Nat) (ha : a < len) (hb : b < len)
    (h : Slice f off len original bank block) :
    Slice f off len original (cxWord bank (off + a, off + b)) (cxWord block (a, b)) := by
  constructor
  · intro q hq
    rw [digit_cx, digit_cx]
    by_cases eq : q = b <;> simp [eq, h.same _ hq, h.same a ha, h.same b hb, fx]
  · intro q external
    rw [digit_cx, if_neg (by omega)]
    exact h.exterior q external

private theorem parity_map20 (xs : List Nat) (n s : Nat) :
    xorAt (flags20 n s) (xs.map (n + ·)) = xorAt (fun k => decide (k < 21 ∧ s = k + 1)) xs := by
  induction xs with
  | nil => rfl
  | cons k xs ih => simp [xorAt, ih, flags20]

theorem r8Enabled20_same (n m slot : Nat) (tags : List Nat) : r8Enabled20 n slot tags = r8Enabled20 m slot tags := by
  simp only [r8Enabled20, parity_map20]

private theorem shift_r8Ops (off : Nat) (st : R8Step) :
    r8Ops off st = (r8Ops 0 st).map (fun (a, b) => (off + a, off + b)) := by
  simp [r8Ops, List.map_append, List.map_reverse]

private theorem slice_r8Step20 (f : Nat → Nat) (fx : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (n off original bank block slot : Nat) (st : R8Step) (hg : r8Step20Good' st = true)
    (prev : Slice f off 16 original bank block) :
    Slice f off 16 original (r8StepWord20 n bank slot off st) (r8StepWord20 16 block slot 0 st) := by
  unfold r8StepWord20
  rw [r8Enabled20_same n 16]
  split
  · have bounds : ∀ p ∈ r8Ops 0 st, p.1 < 16 ∧ p.2 < 16 := by
      intro p hp
      obtain ⟨h1, h2, _⟩ := r8Ops_bounds20 (units 16) 0 st hg (by simp [units]) p hp
      simpa [units] using And.intro h1 h2
    rw [shift_r8Ops, List.foldl_map]
    have run (xs : List (Nat × Nat)) (z t : Nat) (hz : Slice f off 16 original z t)
        (loc : ∀ e ∈ xs, e.1 < 16 ∧ e.2 < 16) :
        Slice f off 16 original (xs.foldl (fun acc e => cxWord acc (off + e.1, off + e.2)) z) (xs.foldl cxWord t) := by
      induction xs generalizing z t with
      | nil => exact hz
      | cons e xs ih =>
        obtain ⟨a, b⟩ := e
        obtain ⟨ha, hb⟩ := loc (a, b) (List.mem_cons_self ..)
        exact ih _ _ (slice_cx f fx off 16 original z t a b ha hb hz)
          (fun w hw => loc w (List.mem_cons_of_mem _ hw))
    exact run (r8Ops 0 st) bank block prev bounds
  · exact prev

theorem primary20_slice (f : Nat → Nat) (fz : f 0 = 0) (fx : ∀ a b, f (a ^^^ b) = f a ^^^ f b)
    (n off p m slot original bank block : Nat) (mir : Bool) (prev : Slice f off (fieldDegree p * m) original bank block) :
    Slice f off (fieldDegree p * m) original (primaryWord20 n bank off p m slot mir)
      (primaryWord20 (fieldDegree p * m) block 0 p m slot mir) := by
  let d := fieldDegree p
  have fold {α} (xs : List α) (g u : Nat → α → Nat) (b l : Nat) (rel : Slice f off (d * m) original b l)
      (one : ∀ a ∈ xs, ∀ b l, Slice f off (d * m) original b l → Slice f off (d * m) original (g b a) (u l a)) :
      Slice f off (d * m) original (xs.foldl g b) (xs.foldl u l) := by
    induction xs generalizing b l with
    | nil => exact rel
    | cons a xs ih => exact ih _ _ (one a (List.mem_cons_self ..) b l rel) (fun z hz => one z (List.mem_cons_of_mem _ hz))
  have sc : Slice f off (d * m) original
      ((List.range m).foldl (fun a j => scalarWord20 a p mir slot (off + d * j)) bank)
      ((List.range m).foldl (fun a j => scalarWord20 a p mir slot (0 + d * j)) block) := by
    apply fold _ _ _ _ _ prev
    intro j hj b l carry
    have h := Nat.mul_le_mul_left d (show j + 1 ≤ m from List.mem_range.mp hj)
    rw [Nat.mul_succ] at h
    simpa only [Nat.zero_add] using slice_scalar20 p mir slot off (d * m) (d * j) original b l f fz fx h carry
  unfold primaryWord20; dsimp only
  by_cases h82 : (fieldDegree p == 8 && m == 2) = true
  · have h82' := h82; simp only [Bool.and_eq_true, beq_iff_eq] at h82'
    have h16 : d * m = 16 := by change fieldDegree p * m = 16; rw [h82'.1, h82'.2]
    rw [if_pos h82, if_pos h82]
    apply fold (pascalR8Steps20 mir) (fun a st => r8StepWord20 n a slot off st)
      (fun a st => r8StepWord20 (d * m) a slot 0 st) _ _ sc
    intro st hst b l carry
    rw [h16] at carry ⊢
    exact slice_r8Step20 f fx n off original b l slot st (List.all_eq_true.mp (pascalR8Steps20_good' mir) st hst) carry
  · rw [if_neg h82, if_neg h82]; exact sc

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.prototype20_digit
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.clip_factor
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.shift_le_slot20
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.digits_source20
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.template_action20
end Packed20

/-! ## Generic physical barrel theorem (decoupled from any caller layout) -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.barrel20_result
end ECDSAAdd.Entrant.StairPacket.CRTBarrel20

end
end

section

/-!
20-tick shadow blocks (`s ∈ {165, 185, ..., 325}`, margin 21, cutoff `sbP20 s = (492 - s) / 2`):
- `IntegerPacket` routing, counts, physicality, domain coverage, and semantic roundtrip.
- 20-tick shadow envelope (`SmallIfFar`, `EndSmall20`), algebraic reduction, archive suffix row membership
  into the shared 63,145-row 10-tick archive table, and high-bank restoration laws.
- Physical wire geometry and `CRTBarrel20` instantiation for all 9 blocks.
-/

namespace ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.MappedCompressed ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket ECDSAAdd.Entrant.StairPacket.Partial ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Baselines ECDSAAdd.Challenge

set_option maxHeartbeats 2500000
set_option maxRecDepth 25000

/-! ### Section 1: 20-tick integer-packet blocks and routing -/

/-- Start tick of the `j`-th 20-tick block (`165, 185, ..., 345`). -/
def start20 (j : Fin 10) : Nat := 165 + 20 * j.val

/-- Narrowed shadow cutoff for a 20-tick block at start tick `s`. -/
def sbP20 (s : Nat) : Nat := (492 - s) / 2

def smallBits20 (j : Fin 10) : Nat := sbP20 (start20 j)

def shape20 (j : Fin 10) : IntegerPacket.Shape where
  start := start20 j
  length := 20
  mid := smallBits20 j + 20
  rangeEnd := by have h := j.isLt; simp [start20]; omega
  extent := by have h := j.isLt; simp [start20, smallBits20, sbP20]; omega
  midBound := by simp [smallBits20, sbP20, start20]; omega

def net20 (j : Fin 10) (a : Nat) : Wire → Wire := OB5.sig (start20 j + a)

def windowNet20 (j : Fin 10) : Wire → Wire := OB5.sig (start20 j + 19)

def mappedBasis20 (j : Fin 10) (s : BasisState) : BasisState := fun q => s (windowNet20 j q)

def routed20 (j : Fin 10) (a : Nat) : Nat → Program
  | 0 => []
  | n + 1 =>
    renameProgram (net20 j a) (skywalkIntegerTick (IntegerPacket.ports (shape20 j) a)) ++
      routed20 j (a + 1) n

def unrouted20 (j : Fin 10) (a : Nat) : Nat → Program
  | 0 => []
  | n + 1 =>
    unrouted20 j (a + 1) n ++
      renameProgram (net20 j a) (ECDSAAdd.Entrant.W.ReverseCarry.receiverUntick
        (IntegerPacket.ports (shape20 j) a) (IntegerPacket.ports (shape20 j) a).half.length)

def onRails20 (j : Fin 10) (i : Nat) (z : SkywalkRails.State) (b : BasisState) : Prop :=
  ready (shape20 j) i z (mappedBasis20 j b)

def physicalCells20 (j : Fin 10) (s : State) : List (Bool × Bool) :=
  readCells (shape20 j) 0 20 (mappedBasis20 j s.basis)

theorem net20_injective (j : Fin 10) : Function.Injective (windowNet20 j) := by
  apply OB5.sig_injective
  have h := j.isLt
  simp only [start20]; omega

theorem net20_invol (j : Fin 10) (q : Wire) : windowNet20 j (windowNet20 j q) = q := by
  apply OB5.sig_invol
  have h := j.isLt
  simp only [start20]; omega

theorem stable20 {j : Fin 10} {a q : Nat} (ha : a < 20)
    (hq : q ∈ (IntegerPacket.ports (shape20 j) a).wires) : net20 j a q = windowNet20 j q := by
  have hj := j.isLt
  simp only [IntegerPacket.ports, shape20, smallBits20, sbP20, start20, SkywalkIntegerLayout.wires,
    SkywalkIntegerLayout.ah, SkywalkIntegerLayout.bh, List.mem_append, List.mem_cons,
    List.mem_range'_1, List.not_mem_nil, or_false] at hq
  unfold windowNet20 net20 OB5.sig start20
  split <;> split
  all_goals try rfl
  all_goals
    repeat' first | cases_type And | cases_type Or
    all_goals try simp only [Wire] at *
    all_goals omega

theorem fixed_route20 (j : Fin 10) (a n : Nat) (bound : a + n ≤ 20) :
    routed20 j a n = renameProgram (windowNet20 j) (IntegerPacket.seq (shape20 j) a n) ∧
    unrouted20 j a n = renameProgram (windowNet20 j) (IntegerPacket.backR (shape20 j) a n) := by
  induction n generalizing a with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have ha : a < 20 := by omega
    have h := skywalkIntegerTick_wires_subset _ (IntegerPacket.ok (shape20 j) ⟨a, ha⟩)
    have hn : 0 < (IntegerPacket.ports (shape20 j) a).half.length := by simp [SkywalkIntegerLayout.half]
    have u := ECDSAAdd.Entrant.W.ReverseCarry.receiverUntick_support (IntegerPacket.ports (shape20 j) a) _
      (IntegerPacket.ok (shape20 j) ⟨a, ha⟩) hn le_rfl
    obtain ⟨f, r⟩ := ih (a + 1) (by omega)
    have app (g : Wire → Wire) (P Q : Program) :
        renameProgram g (P ++ Q) = renameProgram g P ++ renameProgram g Q := List.map_append
    simp only [routed20, unrouted20, IntegerPacket.seq, IntegerPacket.backR, app, f, r]
    constructor
    · exact congrArg (fun P => P ++ _) (renameProgram_congr_support _ _ _ (fun q hq =>
        stable20 ha (List.mem_toFinset.mp (h.1 hq))))
    · exact congrArg (fun P => _ ++ P) (renameProgram_congr_support _ _ _ (fun q hq =>
        stable20 ha (List.mem_toFinset.mp (u hq))))

theorem routed20_counts (j : Fin 10) (a n : Nat) (bound : a + n ≤ 20) :
    toffoliCount (routed20 j a n) = n * (2 * (smallBits20 j + 21)) ∧
    measurementCount (routed20 j a n) = n * (smallBits20 j + 21) ∧
    toffoliCount (unrouted20 j a n) = n * (2 * (smallBits20 j + 21) - 1) ∧
    measurementCount (unrouted20 j a n) = n * (smallBits20 j + 21) := by
  obtain ⟨f, r⟩ := fixed_route20 j a n bound
  have hs := IntegerPacket.metrics (shape20 j) a n bound
  have hr := IntegerPacket.metricsR (shape20 j) a n bound
  have mid : (shape20 j).mid + 1 = smallBits20 j + 21 := rfl
  rw [mid] at hs hr
  rw [f, r, (renameProgram_counts _ _).1, (renameProgram_counts _ _).2,
    (renameProgram_counts _ _).1, (renameProgram_counts _ _).2]
  exact ⟨hs.1, hs.2.1, hr.1, hr.2⟩

private theorem integer_tick_phys (L : SkywalkIntegerLayout) (hv : L.Valid) :
    GatePhysical (skywalkIntegerTick L) := by
  have enough : 1 ≤ L.half.length := by simp [SkywalkIntegerLayout.half]
  have narrow := narrowTicks_physical L 1 hv (by decide) enough
  simp only [narrowSkywalkTick, gatePhysical_append] at narrow
  obtain ⟨⟨⟨⟨route, half⟩, _⟩, prev⟩, _⟩ := narrow
  have nd := L.record_nodup hv
  have fresh := (List.nodup_cons.mp nd).1
  have sx : L.ext ≠ L.history := fun e => fresh (e ▸ by simp [SkywalkIntegerLayout.half])
  have sy : L.bSign ≠ L.history := fun e => fresh (e ▸ by simp [SkywalkIntegerLayout.b, SkywalkIntegerLayout.bh])
  have toggle : GatePhysical (skywalkSignToggle L.ext L.bSign L.history) := by
    simp [skywalkSignToggle, GatePhysical, RecordedQuantum.PhysicalInstr, ProperGate, sx, sy]
  have arithmetic := signedWords_physical L.history L.half L.b L.carry nd
  simp only [skywalkIntegerTick, signedRecord, gatePhysical_append]
  exact ⟨⟨⟨route, half⟩, ⟨⟨toggle, arithmetic.1⟩, toggle⟩⟩, prev⟩

theorem routed20_phys (j : Fin 10) (a n : Nat) (bound : a + n ≤ 20) :
    GatePhysical (routed20 j a n) ∧ GatePhysical (unrouted20 j a n) := by
  induction n generalizing a with
  | zero => simp [routed20, unrouted20, GatePhysical]
  | succ n ih =>
    have ha : a < 20 := by omega
    have valid := IntegerPacket.ok (shape20 j) ⟨a, ha⟩
    have tick := integer_tick_phys (IntegerPacket.ports (shape20 j) a) valid
    have hn : 0 < (IntegerPacket.ports (shape20 j) a).half.length := by simp [SkywalkIntegerLayout.half]
    have untick := ECDSAAdd.Entrant.W.ReverseCarry.receiverUntick_physical (IntegerPacket.ports (shape20 j) a) _
      valid hn le_rfl
    have hj := j.isLt
    have inj := OB5.sig_injective (start20 j + a) (by simp only [start20]; omega)
    have tail := ih (a + 1) (by omega)
    exact ⟨(gatePhysical_append _ _).2 ⟨gatePhysical_rename _ inj _ tick, tail.1⟩,
      (gatePhysical_append _ _).2 ⟨tail.2, gatePhysical_rename _ inj _ untick⟩⟩

theorem ports20_dom {j : Fin 10} {a q : Nat} (ha : a < 20)
    (hq : q ∈ (IntegerPacket.ports (shape20 j) a).wires) : WindowCovered.domainW (net20 j a q) = true := by
  have hj := j.isLt
  simp only [IntegerPacket.ports, shape20, smallBits20, sbP20, start20, SkywalkIntegerLayout.wires,
    SkywalkIntegerLayout.ah, SkywalkIntegerLayout.bh, List.mem_append, List.mem_cons,
    List.mem_range'_1, List.not_mem_nil, or_false] at hq
  rw [WindowCovered.dom_iff]
  unfold net20 OB5.sig start20
  split
  all_goals
    repeat' first | cases_type And | cases_type Or
    all_goals try simp only [Wire] at *
    all_goals omega

theorem routed20_cov (j : Fin 10) (a n : Nat) (bound : a + n ≤ 20) :
    WindowCovered.CoveredW (routed20 j a n) ∧ WindowCovered.CoveredW (unrouted20 j a n) := by
  induction n generalizing a with
  | zero => constructor <;> intro q h <;> simp [routed20, unrouted20, wires] at h
  | succ n ih =>
    have ha : a < 20 := by omega
    have step := skywalkIntegerTick_wires_subset _ (IntegerPacket.ok (shape20 j) ⟨a, ha⟩)
    have hn : 0 < (IntegerPacket.ports (shape20 j) a).half.length := by simp [SkywalkIntegerLayout.half]
    have ustep := ECDSAAdd.Entrant.W.ReverseCarry.receiverUntick_support (IntegerPacket.ports (shape20 j) a) _
      (IntegerPacket.ok (shape20 j) ⟨a, ha⟩) hn le_rfl
    have sub := ih (a + 1) (by omega)
    have ok (P : Program) (hp : wires P ⊆ (IntegerPacket.ports (shape20 j) a).wires.toFinset) :
        WindowCovered.CoveredW (renameProgram (net20 j a) P) := by
      intro q hq
      rw [renameProgram_support] at hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      exact ports20_dom ha (List.mem_toFinset.mp (hp hx))
    exact ⟨WindowCovered.appW (ok _ step.1) sub.1, WindowCovered.appW sub.2 (ok _ ustep)⟩

theorem pull_routed20 (j : Fin 10) (i n : Nat) (bound : i + n ≤ 20) (m : List Bool) (s : State) :
    pullState (windowNet20 j) (run (routed20 j i n) m s) =
      run (IntegerPacket.seq (shape20 j) i n) m (pullState (windowNet20 j) s) := by
  rw [(fixed_route20 j i n bound).1, run_rename _ (net20_injective j)]

theorem route20_frame (j : Fin 10) (i n : Nat) (bound : i + n ≤ 20) (z : SkywalkRails.State)
    (odd : (z.a + z.b) % 2 = 1) :
    Triple (onRails20 j i z) (routed20 j i n) (onRails20 j (i + n) (SkywalkTrace.next^[n] z)) := by
  intro s m hready
  have h := IntegerPacket.semantic (shape20 j) i n bound z odd (pullState (windowNet20 j) s) m hready
  rw [← pull_routed20 j i n bound m s] at h
  exact h

theorem route20_records (j : Fin 10) (i n : Nat) (bound : i + n ≤ 20) (z : SkywalkRails.State)
    (odd : (z.a + z.b) % 2 = 1) (s : State) (m : List Bool) (h : onRails20 j i z s.basis) :
    readCells (shape20 j) i n (mappedBasis20 j (run (routed20 j i n) m s).basis) = SkywalkTrace.trace n z ∧
    ∀ d < i, cell (shape20 j) d (mappedBasis20 j (run (routed20 j i n) m s).basis) =
      cell (shape20 j) d (mappedBasis20 j s.basis) := by
  have hh := IntegerPacket.records (shape20 j) i n bound z odd (pullState (windowNet20 j) s) m h
  rw [← pull_routed20 j i n bound m s] at hh
  exact hh

theorem route20_undo (j : Fin 10) (i n : Nat) (bound : i + n ≤ 20) (z : SkywalkRails.State)
    (odd : (z.a + z.b) % 2 = 1) :
    Restores (onRails20 j i z) (routed20 j i n) (unrouted20 j i n) := by
  intro s m t hready
  have forward := pull_routed20 j i n bound m s
  let actual := run (routed20 j i n) m s
  have bk : pullState (windowNet20 j) (run (unrouted20 j i n) t actual) =
      run (IntegerPacket.backR (shape20 j) i n) t (pullState (windowNet20 j) actual) := by
    rw [(fixed_route20 j i n bound).2, run_rename _ (net20_injective j)]
  have fin := IntegerPacket.roundtripR (shape20 j) i n bound z odd (pullState (windowNet20 j) s) m t hready
  change pullState (windowNet20 j) actual = _ at forward
  rw [forward, fin] at bk
  apply congrArg₂ State.mk (congrArg State.phase bk)
  funext q
  have h := congrArg (fun x : State => x.basis (windowNet20 j q)) bk
  change (run (unrouted20 j i n) t actual).basis (windowNet20 j (windowNet20 j q)) =
    s.basis (windowNet20 j (windowNet20 j q)) at h
  rwa [net20_invol j q] at h

end ECDSAAdd.Entrant.StairPacket.Shadow20
end

section

/-! ### Section 2 (margin 21): fine limb `limb b k = 2^(b+k)`; the corner `far ∧ farKey20 = 0` is isolated. -/

namespace ECDSAAdd.Entrant.StairPacket.Shadow20

section ShadowMath
set_option exponentiation.threshold 1024
open SkywalkNat IntegerHigh Shadow HighBankSum

def EndSmall20 (b : Nat) (z : SkywalkNat.State) : Prop :=
  min (step^[20] z).u (step^[20] z).v < 2 ^ b

def Small20 (b : Nat) (z : SkywalkNat.State) : Prop :=
  Shadow7.SmallIfFar b 20 z ∧ EndSmall20 b z

theorem inputs20 (x p t : Nat) (hx : x < 2 ^ 256) (hp : p < 2 ^ 256) (ht : t ≤ 492) :
    Small20 (sbP20 t) (step^[t] (init x p)) := by
  have hb : sbP20 t = (492 - t) / 2 := rfl
  refine ⟨?_, ?_⟩
  · intro hfar
    have pos : 0 < limb (sbP20 t) 20 := by unfold limb; exact Nat.two_pow_pos _
    have hf := (Nat.le_div_iff_mul_le pos).mp hfar
    have he : limb (sbP20 t) 20 = 2 ^ (sbP20 t + 20) := rfl
    rw [he] at hf
    obtain ⟨a, c, hac, hu, hv⟩ := Shadow7.Envelope.budget x p hx hp t
    have hbig : 2 ^ (sbP20 t + 20) ≤ (step^[t] (init x p)).u ∨
        2 ^ (sbP20 t + 20) ≤ (step^[t] (init x p)).v := by omega
    rcases hbig with h | h
    · have ex : sbP20 t + 20 < 256 - a := (Nat.pow_lt_pow_iff_right (by decide)).mp (lt_of_le_of_lt h hu)
      exact lt_of_le_of_lt (min_le_right _ _)
        (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))
    · have ex : sbP20 t + 20 < 256 - c := (Nat.pow_lt_pow_iff_right (by decide)).mp (lt_of_le_of_lt h hv)
      exact lt_of_le_of_lt (min_le_left _ _)
        (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega)))
  · have h := Shadow7.Envelope.min_lt x p hx hp (20 + t)
    rw [Function.iterate_add_apply] at h
    have e : 256 - (20 + t + 1) / 2 ≤ sbP20 t := by omega
    exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) e)

theorem scale20 (b : Nat) : limb b 20 = 2 ^ 20 * 2 ^ b := by
  rw [limb, show b + 20 = 20 + b by omega, pow_add]

/-- The exact guard of a 20-tick block fits one fine limb. -/
theorem guard_tight20 (b s : Nat) (hs : s < 2 ^ b) : guard 20 s + s ≤ limb b 20 :=
  guard_limb b 20 s hs

theorem rail20 (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2 ^ b) (hfar : far b 20 z) :
    let r := reduced b 20 z
    let D := 2 ^ b * (high b 20 z - 1)
    (2 ^ b ≤ z.u → r.v = z.v ∧ z.u = r.u + 2 ^ 20 * D ∧ guard 20 r.v ≤ r.u) ∧
    (z.u < 2 ^ b → r.u = z.u ∧ z.v = r.v + 2 ^ 20 * D ∧ guard 20 r.u ≤ r.v) := by
  dsimp only
  have hr := (represented b 20 z small hfar).2.1
  have amount : gap b 20 z = 2 ^ 20 * (2 ^ b * (high b 20 z - 1)) := by rw [gap, scale20]; ring
  have base : 2 ^ b ≤ limb b 20 := Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · intro h
    have sh : z.v < 2 ^ b := by omega
    rw [reduced, if_pos hfar, if_pos h] at hr ⊢
    dsimp only at hr ⊢
    exact ⟨rfl, by omega, by have t := guard_tight20 b z.v sh; omega⟩
  · intro h
    rw [reduced, if_pos hfar, if_neg (Nat.not_le.mpr h)] at hr ⊢
    dsimp only at hr ⊢
    exact ⟨rfl, by omega, by have t := guard_tight20 b z.u h; omega⟩

theorem shadow_odd20 (b : Nat) (z : SkywalkNat.State) (small : Shadow7.SmallIfFar b 20 z)
    (odd : z.v % 2 = 1) : (reduced b 20 z).v % 2 = 1 := by
  by_cases f : far b 20 z
  · have h := rail20 b z (small f) f
    by_cases hu : 2 ^ b ≤ z.u
    · rw [(h.1 hu).1]; exact odd
    · have hv := (h.2 (Nat.lt_of_not_ge hu)).2.1
      change z.v = (reduced b 20 z).v + 1048576 * _ at hv
      omega
  · simpa [reduced, f] using odd

theorem true_records20 (b : Nat) (z : SkywalkNat.State) (small : Shadow7.SmallIfFar b 20 z)
    (odd : z.v % 2 = 1) (G S : Bool) :
    let T := reduced b 20 z
    SkywalkTrace.trace 20 (SkywalkRails.encode G S T.u T.v) =
      SkywalkTrace.trace 20 (SkywalkRails.encode G S z.u z.v) := by
  by_cases f : far b 20 z
  · have h := (represented b 20 z (small f) f).1
    have o := shadow_odd20 b z small odd
    exact (IntegerHigh.trace_eq h G S G S (by omega) odd (by omega) o).symm
  · simp [reduced, f]

/-- Every 20-tick block's 10-tick suffix plus its 3 shadow flags lands in the 63,145-row archive table. -/
theorem interrupted_row20 (b : Nat) (z : SkywalkNat.State) (small : Shadow7.SmallIfFar b 20 z)
    (odd : z.v % 2 = 1) (G S cross : Bool) (cells : List (Bool × Bool))
    (records : let T := reduced b 20 z
      cells = SkywalkTrace.trace 20 (SkywalkRails.encode G S T.u T.v)) :
    let hfar := decide (far b 20 z)
    let u := hfar && StairArchiveTrace.afterFlags (decide (z.v < z.u)) (cells.take 10)
    ∃ row < 63145, ∀ q < 23,
      (StairArchiveRaw.rawCol q).testBit row =
        StairArchiveRaw.rawBit (StairArchiveRaw.read (cells.drop 10)) hfar u (hfar && cross) q := by
  rw [records.trans (true_records20 b z small odd G S)]
  by_cases f : far b 20 z
  · simpa only [f, decide_true, Bool.true_and] using
      StairArchiveTrace.far_suffix 10 (represented b 20 z (small f) f).1 G S cross (by omega) odd
  · simpa only [f, decide_false, Bool.false_and] using
      StairArchiveTrace.near_suffix 10 z G S (by omega) odd

/-- Far endpoint law at unit `2^b` (margin 21): crossing digit and shifted high correction. -/
theorem far_result20 (b w : Nat) (z : SkywalkNat.State) (small : Small20 b z)
    (hfar : far b 20 z) (odd : z.v % 2 = 1) (enough : high b 20 z + 1 < 2 ^ w) :
    let r := reduced b 20 z
    let S := total (step^[20] r)
    let F := total (step^[20] z)
    let t := if 2 ^ b ≤ z.u then 0 else wait 20 z.u
    let d := S / 2 ^ b / 2 ^ t
    let neg := cross17 d && (!(decide (2 ^ b ≤ z.u)) && negative (oddBits (letters 20 r)))
    d + 1 = (cross17 d).toNat + 2 * (!neg).toNat ∧
      F / 2 ^ b = 2 ^ t * HighBankAdjust.adjusted (high b 20 z) w (cross17 d) neg +
        S / 2 ^ b % 2 ^ t := by
  let r := reduced b 20 z
  let H := high b 20 z
  let V := 2 ^ b
  let D := V * (H - 1)
  have hsm : min z.u z.v < 2 ^ b := small.1 hfar
  have sides := rail20 b z hsm hfar
  have bounds := (represented b 20 z hsm hfar).2
  rw [scale20] at bounds
  have hH : 2 ≤ H := hfar
  dsimp only
  by_cases h : 2 ^ b ≤ z.u
  · obtain ⟨eqV, eqU, guarded⟩ := sides.1 h
    have shape : z = ⟨r.u + 2 ^ 20 * D, r.v⟩ := SkywalkNat.State.ext eqU eqV.symm
    have short : r.v < V := by dsimp [r]; omega
    have rodd : r.v % 2 = 1 := eqV ▸ odd
    have dcap := left_digit17 20 r.u r.v V guarded rodd short bounds.1 bounds.2
    change total (step^[20] r) / V = 1 ∨ total (step^[20] r) / V = 2 at dcap
    have room : H - 1 + total (step^[20] r) / V < 2 ^ w := by change H + 1 < 2 ^ w at enough; omega
    have outcome := HighBankSum.left17 20 r.u r.v H w b guarded rodd short bounds.1 bounds.2 hH room
    rw [← shape] at outcome
    simpa only [if_pos h, decide_eq_true h, Bool.not_true, Bool.false_and, Bool.and_false,
      Bool.not_false, Bool.toNat_true, Nat.mul_one, pow_zero, Nat.div_one, one_mul, Nat.mod_one,
      Nat.add_zero] using outcome
  · obtain ⟨eqU, eqV, guarded⟩ := sides.2 (Nat.lt_of_not_ge h)
    have shape : z = ⟨r.u, r.v + 2 ^ 20 * D⟩ := SkywalkNat.State.ext eqU.symm eqV
    have short : r.u < V := by dsimp [r]; omega
    have rodd : r.v % 2 = 1 := by change z.v = r.v + 1048576 * D at eqV; omega
    have dcap := (right_digit17 20 r.v r.u V guarded rodd short
      (by simpa only [Nat.add_comm r.v r.u] using bounds.1)
      (by simpa only [Nat.add_comm r.v r.u] using bounds.2)).1
    change total (step^[20] r) / (2 ^ (wait 20 r.u) * V) = 0 ∨
      total (step^[20] r) / (2 ^ (wait 20 r.u) * V) = 1 ∨
      total (step^[20] r) / (2 ^ (wait 20 r.u) * V) = 2 at dcap
    rw [Nat.mul_comm (2 ^ _) V, ← Nat.div_div_eq_div_mul] at dcap
    have room : H - 1 + total (step^[20] r) / V / 2 ^ (wait 20 r.u) < 2 ^ w := by
      change H + 1 < 2 ^ w at enough; omega
    have outcome := HighBankSum.right17 20 r.v r.u H w b (by decide) guarded rodd short
      (by simpa only [Nat.add_comm r.v r.u] using bounds.1)
      (by simpa only [Nat.add_comm r.v r.u] using bounds.2) hH room
    rw [← shape] at outcome
    have waits : wait 20 z.u = wait 20 r.u := congrArg (wait 20) eqU.symm
    simpa only [if_neg h, decide_eq_false h, Bool.not_false, Bool.true_and, waits] using outcome

theorem near_result20 (b : Nat) (z : SkywalkNat.State) (close : ¬ far b 20 z) :
    reduced b 20 z = z ∧ total (step^[20] z) / 2 ^ b < 2 ^ 21 := by
  refine ⟨by simp [reduced, close], ?_⟩
  have lt : (z.u + z.v) / limb b 20 < 2 := Nat.lt_of_not_ge close
  have lim := (Nat.div_lt_iff_lt_mul (by unfold limb; positivity)).mp lt
  rw [scale20] at lim
  have noninc := iter_sum_nonincrease 20 z
  apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
  dsimp only [total]
  omega

/-- Margin-21 row bound: the reduced end total is below `2^(b+21)`. -/
theorem inputTight21 (b : Nat) (z : SkywalkNat.State) (small : Shadow7.SmallIfFar b 20 z) :
    let a := step^[20] (reduced b 20 z)
    (a.u + a.v) / 2 ^ b < 2 ^ 21 := by
  have upper : (reduced b 20 z).u + (reduced b 20 z).v < 2 * limb b 20 := by
    by_cases f : far b 20 z
    · exact (represented b 20 z (small f) f).2.2
    · have low : (z.u + z.v) / limb b 20 < 2 := Nat.lt_of_not_ge f
      simpa only [reduced, if_neg f] using (Nat.div_lt_iff_lt_mul (by unfold limb; positivity)).mp low
  dsimp only
  have noninc := iter_sum_nonincrease 20 (reduced b 20 z)
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mpr
  rw [scale20] at upper
  have e20 : (2:Nat) ^ 20 = 1048576 := by norm_num
  have e21 : (2:Nat) ^ 21 = 2097152 := by norm_num
  rw [e20] at upper
  rw [e21]
  omega

/-- Companion row (margin-21 form of `inputRow20`): after the block `a.u < 2^20*2^b`; and if `a.u ≥ 2^b`
while `min a.u a.v < 2^b`, then `a.u+a.v < 2^20*2^b`. -/
theorem inputRow19 (b : Nat) (z : SkywalkNat.State) (small : Shadow7.SmallIfFar b 20 z) :
    let a := step^[20] (reduced b 20 z)
    a.u < 2 ^ 20 * 2 ^ b ∧ (min a.u a.v < 2 ^ b → 2 ^ b ≤ a.u → a.u + a.v < 2 ^ 20 * 2 ^ b) := by
  have hb := Nat.two_pow_pos b
  have hS : (reduced b 20 z).u + (reduced b 20 z).v < 2 ^ 21 * 2 ^ b := by
    by_cases f : far b 20 z
    · have upper := (represented b 20 z (small f) f).2.2
      rw [scale20] at upper
      omega
    · simp only [reduced, if_neg f]
      have upper := (Nat.div_lt_iff_lt_mul (by unfold limb; positivity)).mp (Nat.lt_of_not_ge f)
      rw [scale20] at upper
      omega
  dsimp only
  rw [show (20 : Nat) = 18 + 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_succ_apply']
  have hc0 := iter_sum_nonincrease 18 (reduced b 20 z)
  generalize step^[18] (reduced b 20 z) = c at hc0 ⊢
  have h1 := LeaveShadowRails.step_u_half' c
  have h2 := step_sum_nonincrease c
  generalize step c = d at h1 h2 ⊢
  have h3 := LeaveShadowRails.step_u_half' d
  refine ⟨by omega, fun hmin hlong => ?_⟩
  unfold step at hmin hlong ⊢
  split_ifs at hmin hlong ⊢ <;> (try dsimp only at hmin hlong ⊢) <;> omega

/-! ### The farKey-0 corner (20-tick copy of the 15-tick margin-16 block) -/

/-- The farKey the leave reads: 0 when u is long at the start, else the number of even ticks of the short u. -/
def farKey20 (b : Nat) (z : SkywalkNat.State) : Nat := if 2 ^ b ≤ z.u then 0 else wait 20 z.u

theorem farKey20_le (b : Nat) (z : SkywalkNat.State) : farKey20 b z ≤ 20 := by
  unfold farKey20; split
  · omega
  · exact wait_le 20 z.u

/-- End states of a far block: the reduced walk plus the shifted gap on the rail that ends long. -/
theorem gapShape20 (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2 ^ b) (f : far b 20 z) :
    (farKey20 b z = 20 → (step^[20] z).u = (step^[20] (reduced b 20 z)).u ∧
        (step^[20] z).v = (step^[20] (reduced b 20 z)).v + 2 ^ 20 * (2 ^ b * (high b 20 z - 1))) ∧
    (farKey20 b z < 20 → (step^[20] z).u = (step^[20] (reduced b 20 z)).u +
        2 ^ (farKey20 b z) * (2 ^ b * (high b 20 z - 1)) ∧
        (step^[20] z).v = (step^[20] (reduced b 20 z)).v) := by
  have side := rail20 b z small f
  by_cases long : 2 ^ b ≤ z.u
  · obtain ⟨rv, fullU, valid⟩ := side.1 long
    have shape : z = ⟨(reduced b 20 z).u + 2 ^ 20 * (2 ^ b * (high b 20 z - 1)), (reduced b 20 z).v⟩ :=
      SkywalkNat.State.ext fullU rv.symm
    have result := long_u 20 (reduced b 20 z).u (reduced b 20 z).v (2 ^ b * (high b 20 z - 1)) valid
    rw [← shape, show (⟨(reduced b 20 z).u, (reduced b 20 z).v⟩ : SkywalkNat.State) = reduced b 20 z
      from rfl] at result
    have k0 : farKey20 b z = 0 := by rw [farKey20, if_pos long]
    rw [k0, pow_zero, one_mul]
    exact ⟨fun h => absurd h (by decide), fun _ => ⟨by rw [result], by rw [result]⟩⟩
  · obtain ⟨ru, fullV, valid⟩ := side.2 (Nat.lt_of_not_ge long)
    have shape : z = ⟨(reduced b 20 z).u, (reduced b 20 z).v + 2 ^ 20 * (2 ^ b * (high b 20 z - 1))⟩ :=
      SkywalkNat.State.ext ru.symm fullV
    have result := long_v 20 (reduced b 20 z).v (reduced b 20 z).u (2 ^ b * (high b 20 z - 1)) valid
    rw [← shape, show (⟨(reduced b 20 z).u, (reduced b 20 z).v⟩ : SkywalkNat.State) = reduced b 20 z
      from rfl] at result
    have result' : step^[20] z = (if wait 20 (reduced b 20 z).u = 20 then
        (⟨(step^[20] (reduced b 20 z)).u,
          (step^[20] (reduced b 20 z)).v + 2 ^ (wait 20 (reduced b 20 z).u) * (2 ^ b * (high b 20 z - 1))⟩ :
          SkywalkNat.State)
      else ⟨(step^[20] (reduced b 20 z)).u + 2 ^ (wait 20 (reduced b 20 z).u) * (2 ^ b * (high b 20 z - 1)),
          (step^[20] (reduced b 20 z)).v⟩) := result
    have kw : farKey20 b z = wait 20 (reduced b 20 z).u := by rw [farKey20, if_neg long, ru]
    rw [kw]
    constructor
    · intro h
      rw [result']
      simp only [h, ite_true, and_self]
    · intro h
      have hc : (wait 20 (reduced b 20 z).u = 20) = False := eq_false (Nat.ne_of_lt h)
      rw [result']
      simp only [hc, ite_false, and_self]

/-- Unit `2^b`: both rails keep their low `b` bits. -/
theorem limbGaps21 (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2 ^ b) :
    let F := step^[20] z
    let r := step^[20] (reduced b 20 z)
    ∃ a c : Nat, F.u = r.u + 2 ^ b * a ∧ F.v = r.v + 2 ^ b * c := by
  by_cases f : far b 20 z
  · obtain ⟨last, early⟩ := gapShape20 b z small f
    try dsimp only at last early ⊢
    by_cases h : farKey20 b z = 20
    · obtain ⟨hu, hv⟩ := last h
      exact ⟨0, 2 ^ 20 * (high b 20 z - 1), by rw [hu]; simp, by rw [hv]; ring⟩
    · have lt : farKey20 b z < 20 := by have le := farKey20_le b z; omega
      obtain ⟨hu, hv⟩ := early lt
      exact ⟨2 ^ (farKey20 b z) * (high b 20 z - 1), 0, by rw [hu]; ring, by rw [hv]; simp⟩
  · refine ⟨0, 0, ?_, ?_⟩ <;> simp [reduced, f]

/-- For farKey ≥ 1 the gap is a multiple of `2^(b+1)`, as at margin 22. -/
theorem evenGap20 (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2 ^ b) (f : far b 20 z)
    (k1 : 1 ≤ farKey20 b z) :
    let F := step^[20] z
    let r := step^[20] (reduced b 20 z)
    ∃ a c : Nat, F.u = r.u + 2 ^ (b + 1) * a ∧ F.v = r.v + 2 ^ (b + 1) * c := by
  obtain ⟨last, early⟩ := gapShape20 b z small f
  try dsimp only at last early ⊢
  by_cases h : farKey20 b z = 20
  · obtain ⟨hu, hv⟩ := last h
    refine ⟨0, 2 ^ 19 * (high b 20 z - 1), by rw [hu]; simp, ?_⟩
    rw [hv]
    ring
  · have le := farKey20_le b z
    obtain ⟨hu, hv⟩ := early (by omega)
    obtain ⟨m, hm⟩ : ∃ m, farKey20 b z = m + 1 := ⟨farKey20 b z - 1, by omega⟩
    refine ⟨2 ^ m * (high b 20 z - 1), 0, ?_, by rw [hv]; simp⟩
    rw [hu, hm]
    ring

/-- At farKey 0 the gap `2^b (H-1)` sits on the u rail, unshifted. -/
theorem key0Shape20 (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2 ^ b) (f : far b 20 z)
    (k0 : farKey20 b z = 0) :
    let F := step^[20] z
    let r := step^[20] (reduced b 20 z)
    F.u = r.u + 2 ^ b * (high b 20 z - 1) ∧ F.v = r.v := by
  obtain ⟨_, early⟩ := gapShape20 b z small f
  try dsimp only at early ⊢
  have h := early (by omega)
  rw [k0, pow_zero, one_mul] at h
  exact h

/-- At farKey 0 the true u rail is long whatever the reduced one is. -/
theorem key0Latch20 (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2 ^ b) (f : far b 20 z)
    (k0 : farKey20 b z = 0) (e : Nat) (he : e ≤ (step^[20] (reduced b 20 z)).u) :
    2 ^ b ≤ (step^[20] z).u - e := by
  obtain ⟨hu, _⟩ := key0Shape20 b z small f k0
  try dsimp only at hu
  have hH : 2 ≤ high b 20 z := f
  have big : 2 ^ b ≤ 2 ^ b * (high b 20 z - 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- At farKey 0 bit `b` of `u - e` and of the total flip together with `(H-1) mod 2`. -/
theorem key0Bits20 (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2 ^ b) (f : far b 20 z)
    (k0 : farKey20 b z = 0) (e : Nat) (he : e ≤ (step^[20] (reduced b 20 z)).u) :
    let F := step^[20] z
    let r := step^[20] (reduced b 20 z)
    let g := high b 20 z - 1
    (F.u - e) / 2 ^ b % 2 = ((r.u - e) / 2 ^ b + g) % 2 ∧
      (F.u + F.v) / 2 ^ b % 2 = ((r.u + r.v) / 2 ^ b + g) % 2 := by
  obtain ⟨hu, hv⟩ := key0Shape20 b z small f k0
  try dsimp only at hu hv ⊢
  constructor
  · rw [hu, show (step^[20] (reduced b 20 z)).u + 2 ^ b * (high b 20 z - 1) - e =
      ((step^[20] (reduced b 20 z)).u - e) + 2 ^ b * (high b 20 z - 1) by omega]
    exact LeaveShadowRails.bit_add _ _ _
  · rw [hu, hv, show (step^[20] (reduced b 20 z)).u + 2 ^ b * (high b 20 z - 1) + (step^[20] (reduced b 20 z)).v =
      ((step^[20] (reduced b 20 z)).u + (step^[20] (reduced b 20 z)).v) + 2 ^ b * (high b 20 z - 1) by omega]
    exact LeaveShadowRails.bit_add _ _ _

/-- Reduced sum of a far block: one limb at the start, so at least `2^b` after the 20 ticks. -/
theorem endSum20 (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2 ^ b) (f : far b 20 z) :
    2 ^ b ≤ (step^[20] (reduced b 20 z)).u + (step^[20] (reduced b 20 z)).v := by
  have lo := (represented b 20 z small f).2.1
  rw [scale20] at lo
  exact LeaveShadowRails.sumLower 20 (2 ^ b) (reduced b 20 z) lo

/-- At farKey 0 the reduced u rail ends positive. -/
theorem key0Positive20 (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2 ^ b) (f : far b 20 z)
    (k0 : farKey20 b z = 0) : 0 < (step^[20] (reduced b 20 z)).u := by
  obtain ⟨hu, hv⟩ := key0Shape20 b z small f k0
  try dsimp only at hu hv
  have hH : 2 ≤ high b 20 z := f
  have big : 2 ^ b ≤ 2 ^ b * (high b 20 z - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have mi := LeaveShadowRails.min_iter 20 z
  have sum := endSum20 b z small f
  omega

/-- For `1 ≤ farKey < 20` the reduced u rail ends above `2^b` (the first tick halves the short word;
`sumLower` over the other 19 ticks). -/
theorem midKeyLong20 (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2 ^ b) (f : far b 20 z)
    (k1 : 1 ≤ farKey20 b z) (k20 : farKey20 b z < 20) : 2 ^ b + 1 ≤ (step^[20] (reduced b 20 z)).u := by
  have short : z.u < 2 ^ b := by
    by_contra h
    have : farKey20 b z = 0 := by rw [farKey20, if_pos (Nat.le_of_not_gt h)]
    omega
  have kw : farKey20 b z = wait 20 z.u := by rw [farKey20, if_neg (Nat.not_le.mpr short)]
  have even : z.u % 2 = 0 := by
    by_contra odd
    have : wait 20 z.u = 0 := by
      show (if z.u % 2 = 0 then wait 19 (z.u / 2) + 1 else 0) = 0
      rw [if_neg odd]
    omega
  have side := (rail20 b z small f).2 short
  obtain ⟨ru, fullV, valid⟩ := side
  have lo := (represented b 20 z small f).2.1
  rw [scale20] at lo
  let r0 := reduced b 20 z
  have r0u : r0.u = z.u := ru
  have stepR : step r0 = ⟨z.u / 2, r0.v⟩ := by
    by_cases zero : z.u = 0
    · have : wait 20 z.u = 20 := by rw [zero]; decide
      omega
    · have e : r0 = ⟨z.u, r0.v⟩ := SkywalkNat.State.ext r0u rfl
      rw [e]; simp [step, zero, even]
  have stepZ : step z = ⟨z.u / 2, z.v⟩ := by
    by_cases zero : z.u = 0
    · have : wait 20 z.u = 20 := by rw [zero]; decide
      omega
    · have e : z = ⟨z.u, z.v⟩ := rfl
      rw [e]; simp [step, zero, even]
  have sum19 : 2 ^ b + 1 + z.u / 2 ≤ (step^[20] r0).u + (step^[20] r0).v := by
    have h := LeaveShadowRails.sumLower 19 (2 ^ b + 1 + z.u / 2) (step r0) (by
      rw [stepR]
      change 2 ^ 19 * (2 ^ b + 1 + z.u / 2) ≤ z.u / 2 + r0.v
      have tot : 2 ^ 20 * 2 ^ b ≤ z.u + r0.v := by rw [← r0u]; exact lo
      have e20 : (2:Nat) ^ 20 = 1048576 := by norm_num
      have e19 : (2:Nat) ^ 19 = 524288 := by norm_num
      have pos := Nat.two_pow_pos b
      rw [e20] at tot
      rw [e19]
      omega)
    rw [Function.iterate_succ_apply]
    exact h
  obtain ⟨_, early⟩ := gapShape20 b z small f
  try dsimp only at early
  obtain ⟨hu, hv⟩ := early k20
  have mi : min (step^[20] z).u (step^[20] z).v ≤ z.u / 2 := by
    have m := LeaveShadowRails.min_iter 19 (step z)
    rw [stepZ] at m
    rw [Function.iterate_succ_apply, stepZ]
    exact le_trans m (Nat.min_le_left _ _)
  have hH : 2 ≤ high b 20 z := f
  have gbig : 2 ^ b ≤ 2 ^ (farKey20 b z) * (2 ^ b * (high b 20 z - 1)) := by
    have one : 1 ≤ 2 ^ (farKey20 b z) := Nat.one_le_two_pow
    have g : 2 ^ b ≤ 2 ^ b * (high b 20 z - 1) := Nat.le_mul_of_pos_right _ (by omega)
    calc 2 ^ b ≤ 2 ^ b * (high b 20 z - 1) := g
      _ = 1 * (2 ^ b * (high b 20 z - 1)) := (Nat.one_mul _).symm
      _ ≤ 2 ^ (farKey20 b z) * (2 ^ b * (high b 20 z - 1)) := Nat.mul_le_mul_right _ one
  change 2 ^ b + 1 + z.u / 2 ≤ (step^[20] (reduced b 20 z)).u + (step^[20] (reduced b 20 z)).v at sum19
  omega

/-- Margin-21 form of `afterThreshold20`: the sign test always agrees; the latch agrees except in far blocks
with farKey 0. -/
theorem afterThreshold21 (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2 ^ b) (e : Nat) (en : e ≤ 1) :
    let F := step^[20] z
    let r := step^[20] (reduced b 20 z)
    (0 < F.u ↔ 0 < r.u) ∧ (¬(far b 20 z ∧ farKey20 b z = 0) → (2 ^ b ≤ F.u - e ↔ 2 ^ b ≤ r.u - e)) := by
  dsimp only
  by_cases f : far b 20 z
  · obtain ⟨last, early⟩ := gapShape20 b z small f
    try dsimp only at last early
    have le := farKey20_le b z
    by_cases h20 : farKey20 b z = 20
    · obtain ⟨hu, _⟩ := last h20
      rw [hu]
      exact ⟨Iff.rfl, fun _ => Iff.rfl⟩
    · obtain ⟨hu, _⟩ := early (by omega)
      by_cases h0 : farKey20 b z = 0
      · have pos := key0Positive20 b z small f h0
        exact ⟨⟨fun _ => pos, fun _ => by omega⟩, fun n => absurd ⟨f, h0⟩ n⟩
      · have long := midKeyLong20 b z small f (by omega) (by omega)
        exact ⟨⟨fun _ => by omega, fun _ => by omega⟩, fun _ => ⟨fun _ => by omega, fun _ => by omega⟩⟩
  · have same : reduced b 20 z = z := by simp [reduced, f]
    rw [same]
    exact ⟨Iff.rfl, fun _ => Iff.rfl⟩

/-- Margin-21 form of `retainedLow20`: the sign and the low `b` bits of the total and of `u - e` are those of
the reduced walk. -/
theorem retainedLow21 (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2 ^ b) (sg : Bool) :
    let F := step^[20] z
    let r := step^[20] (reduced b 20 z)
    let e := PortalValues.negative sg r.u
    PortalValues.negative sg F.u = e ∧ (F.u + F.v) % 2 ^ b = (r.u + r.v) % 2 ^ b ∧
      (F.u - e.toNat) % 2 ^ b = (r.u - e.toNat) % 2 ^ b := by
  obtain ⟨a, c, ahu, chv⟩ := limbGaps21 b z small
  have at21 := afterThreshold21 b z small 0 (by decide)
  try dsimp only at at21 ahu chv
  exact LeaveShadowRails.retained_of_gaps (2 ^ b) _ _ sg at21.1 a c ahu chv

/-- Outside far blocks with farKey 0 the margin-22 statement (mod `2^(b+1)`) still holds. -/
theorem retainedLow22 (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2 ^ b) (sg : Bool)
    (plain : ¬(far b 20 z ∧ farKey20 b z = 0)) :
    let F := step^[20] z
    let r := step^[20] (reduced b 20 z)
    let e := PortalValues.negative sg r.u
    PortalValues.negative sg F.u = e ∧ (F.u + F.v) % 2 ^ (b + 1) = (r.u + r.v) % 2 ^ (b + 1) ∧
      (F.u - e.toNat) % 2 ^ (b + 1) = (r.u - e.toNat) % 2 ^ (b + 1) := by
  have at21 := afterThreshold21 b z small 0 (by decide)
  try dsimp only at at21
  have same := at21.1
  by_cases f : far b 20 z
  · have k1 : 1 ≤ farKey20 b z := by
      by_contra h
      exact plain ⟨f, by omega⟩
    obtain ⟨a, c, ahu, chv⟩ := evenGap20 b z small f k1
    try dsimp only at ahu chv
    exact LeaveShadowRails.retained_of_gaps (2 ^ (b + 1)) _ _ sg same a c ahu chv
  · have eq : reduced b 20 z = z := by simp [reduced, f]
    rw [eq] at same ⊢
    exact LeaveShadowRails.retained_of_gaps (2 ^ (b + 1)) _ _ sg same 0 0 (by simp) (by simp)

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.key0Borrow20
/-- Key 0: the short word of the far block ends in v, below `2^b`, on both walks. -/
theorem key0ShortV20 (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2 ^ b) (f : far b 20 z)
    (k0 : farKey20 b z = 0) : (step^[20] (reduced b 20 z)).v < 2 ^ b := by
  obtain ⟨hu, hv⟩ := key0Shape20 b z small f k0
  try dsimp only at hu hv
  have hH : 2 ≤ high b 20 z := f
  have big : 2 ^ b ≤ 2 ^ b * (high b 20 z - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have mi := LeaveShadowRails.min_iter 20 z
  omega

/-- Latch, erase side: when the reduced u rail of a farKey-0 far block ends below the cutoff, the reduced total
is below `2^(b+1)`. -/
theorem key0EraseBound20 (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2 ^ b) (f : far b 20 z)
    (k0 : farKey20 b z = 0) (e : Nat) (en : e ≤ 1) (low : ¬ 2 ^ b ≤ (step^[20] (reduced b 20 z)).u - e) :
    (step^[20] (reduced b 20 z)).u + (step^[20] (reduced b 20 z)).v < 2 * 2 ^ b := by
  have sv := key0ShortV20 b z small f k0
  omega

/-- The latch the margin-21 leave computes: reduced latch OR (far and farKey 0) is the TRUE latch. -/
theorem latch21 (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2 ^ b) (e : Nat) (en : e ≤ 1)
    (he : e ≤ (step^[20] (reduced b 20 z)).u) :
    (2 ^ b ≤ (step^[20] (reduced b 20 z)).u - e ∨ (far b 20 z ∧ farKey20 b z = 0)) ↔
      2 ^ b ≤ (step^[20] z).u - e := by
  have at21 := afterThreshold21 b z small e en
  try dsimp only at at21
  by_cases k : far b 20 z ∧ farKey20 b z = 0
  · have t := key0Latch20 b z small k.1 k.2 e he
    exact ⟨fun _ => t, fun _ => Or.inr k⟩
  · have same := at21.2 k
    exact ⟨fun h => h.elim same.mpr (fun hk => absurd hk k), fun h => Or.inl (same.mp h)⟩

/-- Sign, TRUE latch from the margin-21 latch, and the retained low `b` bits. -/
theorem truth21 (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2 ^ b) (sg : Bool) :
    let F := step^[20] z
    let r := step^[20] (reduced b 20 z)
    let e := (PortalValues.negative sg r.u).toNat
    PortalValues.negative sg F.u = PortalValues.negative sg r.u ∧
      (decide (2 ^ b ≤ r.u - e) || decide (far b 20 z ∧ farKey20 b z = 0)) = decide (2 ^ b ≤ F.u - e) ∧
      (F.u - e) % 2 ^ b = (r.u - e) % 2 ^ b ∧ (F.u + F.v) % 2 ^ b = (r.u + r.v) % 2 ^ b := by
  have low := retainedLow21 b z small sg
  try dsimp only at low ⊢
  have e1 : (PortalValues.negative sg (step^[20] (reduced b 20 z)).u).toNat ≤ 1 := by
    cases PortalValues.negative sg (step^[20] (reduced b 20 z)).u <;> decide
  have eu : (PortalValues.negative sg (step^[20] (reduced b 20 z)).u).toNat ≤ (step^[20] (reduced b 20 z)).u := by
    by_cases p : 0 < (step^[20] (reduced b 20 z)).u
    · omega
    · have n0 : PortalValues.negative sg (step^[20] (reduced b 20 z)).u = false := by
        simp only [PortalValues.negative, decide_eq_false p, Bool.and_false]
      rw [n0]; exact Nat.zero_le _
  have lt := latch21 b z small _ e1 eu
  refine ⟨low.1, ?_, low.2.2, low.2.1⟩
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  exact lt

/-- The restore runs on TRUE values (true latch, true borrow): `upper_restore` on the 20-tick end state. -/
theorem restored21 (b k : Nat) (z : SkywalkNat.State) (endSmall : EndSmall20 b z) (sg : Bool) :
    let F := step^[20] z
    let e := (PortalValues.negative sg F.u).toNat
    ((if 2 ^ b ≤ F.u - e then ((F.u + F.v) / 2 ^ (b + 1)) % 2 ^ k else 0) + 2 ^ k -
        LeaveCompanion.upperBorrow (2 ^ b) F.u F.v e) % 2 ^ k = ((F.u - e) / 2 ^ (b + 1)) % 2 ^ k := by
  dsimp only
  have le : (PortalValues.negative sg (step^[20] z).u).toNat ≤ 1 := by
    cases PortalValues.negative sg (step^[20] z).u <;> decide
  have eu : (PortalValues.negative sg (step^[20] z).u).toNat ≤ (step^[20] z).u := by
    by_cases p : 0 < (step^[20] z).u
    · omega
    · have n0 : PortalValues.negative sg (step^[20] z).u = false := by
        simp only [PortalValues.negative, decide_eq_false p, Bool.and_false]
      rw [n0]; exact Nat.zero_le _
  have out := LeaveCompanion.upper_restore (2 ^ b) (step^[20] z).u (step^[20] z).v
    (PortalValues.negative sg (step^[20] z).u).toNat (2 ^ k) (Nat.two_pow_pos _) le eu endSmall (Nat.two_pow_pos _)
  have two : 2 * 2 ^ b = 2 ^ (b + 1) := (Nat.mul_comm _ _).trans (pow_succ 2 b).symm
  simpa only [two] using out

/-! ### `SmallIfFar` forms (near blocks supply no `min` bound; the near case is the identity reduction) -/

theorem limbGaps21_shadow7 (b : Nat) (z : SkywalkNat.State) (small : Shadow7.SmallIfFar b 20 z) :
    let F := step^[20] z
    let r := step^[20] (reduced b 20 z)
    ∃ a c : Nat, F.u = r.u + 2 ^ b * a ∧ F.v = r.v + 2 ^ b * c := by
  by_cases f : far b 20 z
  · exact limbGaps21 b z (small f)
  · refine ⟨0, 0, ?_, ?_⟩ <;> simp [reduced, f]

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.afterThreshold21_shadow7
theorem retainedLow21_shadow7 (b : Nat) (z : SkywalkNat.State) (small : Shadow7.SmallIfFar b 20 z) (sg : Bool) :
    let F := step^[20] z
    let r := step^[20] (reduced b 20 z)
    let e := PortalValues.negative sg r.u
    PortalValues.negative sg F.u = e ∧ (F.u + F.v) % 2 ^ b = (r.u + r.v) % 2 ^ b ∧
      (F.u - e.toNat) % 2 ^ b = (r.u - e.toNat) % 2 ^ b := by
  by_cases f : far b 20 z
  · exact retainedLow21 b z (small f) sg
  · simp [reduced, f]

theorem retainedLow22_shadow7 (b : Nat) (z : SkywalkNat.State) (small : Shadow7.SmallIfFar b 20 z) (sg : Bool)
    (plain : ¬(far b 20 z ∧ farKey20 b z = 0)) :
    let F := step^[20] z
    let r := step^[20] (reduced b 20 z)
    let e := PortalValues.negative sg r.u
    PortalValues.negative sg F.u = e ∧ (F.u + F.v) % 2 ^ (b + 1) = (r.u + r.v) % 2 ^ (b + 1) ∧
      (F.u - e.toNat) % 2 ^ (b + 1) = (r.u - e.toNat) % 2 ^ (b + 1) := by
  by_cases f : far b 20 z
  · exact retainedLow22 b z (small f) sg plain
  · simp [reduced, f]

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.latch21_shadow7
theorem truth21_shadow7 (b : Nat) (z : SkywalkNat.State) (small : Shadow7.SmallIfFar b 20 z) (sg : Bool) :
    let F := step^[20] z
    let r := step^[20] (reduced b 20 z)
    let e := (PortalValues.negative sg r.u).toNat
    PortalValues.negative sg F.u = PortalValues.negative sg r.u ∧
      (decide (2 ^ b ≤ r.u - e) || decide (far b 20 z ∧ farKey20 b z = 0)) = decide (2 ^ b ≤ F.u - e) ∧
      (F.u - e) % 2 ^ b = (r.u - e) % 2 ^ b ∧ (F.u + F.v) % 2 ^ b = (r.u + r.v) % 2 ^ b := by
  by_cases f : far b 20 z
  · exact truth21 b z (small f) sg
  · simp [reduced, f]

/-! ### Trace history at 20 ticks -/

theorem orient20m (b : Nat) (z : SkywalkNat.State) (small : min z.u z.v < 2 ^ b) (hfar : far b 20 z) :
    decide (2 ^ b ≤ z.u) = decide (z.v < z.u) := by
  have hr := rail20 b z small hfar
  by_cases lhs : 2 ^ b ≤ z.u
  · have hv : z.v < 2 ^ b := by omega
    simp [lhs, show z.v < z.u by omega]
  · obtain ⟨_, _, guarded⟩ := hr.2 (by omega)
    have g : (reduced b 20 z).u < guard 20 (reduced b 20 z).u := guard_gt 19 _
    simp [lhs, show ¬ z.v < z.u by omega]

theorem orient20 (b : Nat) (z : SkywalkNat.State) (small : Small20 b z) (hfar : far b 20 z) :
    decide (2 ^ b ≤ z.u) = decide (z.v < z.u) :=
  orient20m b z (small.1 hfar) hfar

theorem certifiedChain20m (b : Nat) (z : SkywalkNat.State) (g s : Bool)
    (small : min z.u z.v < 2 ^ b) (odd : z.v % 2 = 1) (hfar : far b 20 z) :
    StairArchiveTrace.chain (decide (2 ^ b ≤ z.u))
      (SkywalkTrace.trace 20 (SkywalkRails.encode g s z.u z.v)) := by
  rw [orient20m b z small hfar]
  exact StairArchiveTrace.signed (represented b 20 z small hfar).1 g s (by omega) odd

theorem certifiedChain20 (b : Nat) (z : SkywalkNat.State) (g s : Bool)
    (small : Small20 b z) (odd : z.v % 2 = 1) (hfar : far b 20 z) :
    StairArchiveTrace.chain (decide (2 ^ b ≤ z.u))
      (SkywalkTrace.trace 20 (SkywalkRails.encode g s z.u z.v)) :=
  certifiedChain20m b z g s (small.1 hfar) odd hfar

private theorem raw_before_first20m (xs : List Nat) (i : Nat) (hi : i < xs.length) (early : i ≤ xs.idxOf 2) :
    decide (xs[i] = 2) = decide (i = xs.idxOf 2) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    by_cases hit : x = 2
    · subst x
      simp at early
      subst i; simp
    · cases i with
      | zero => simp [hit]
      | succ i =>
        simp [hit] at early ⊢
        have hh := ih i (by simpa using hi) early
        simpa using hh

private theorem letters_len20 (n : Nat) (z : SkywalkNat.State) : (letters n z).length = n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp [letters, ih]

/-- 20-tick copy of `raw_exchange`: only the prefix through the selected swap is one-hot. -/
theorem raw_exchange20m (B small : Nat) (ready : guard 20 small ≤ B)
    (v : BasisState) (sw : Nat → Wire)
    (records : ∀ i : Fin 20, v (sw i) =
      decide ((letters 20 ⟨small, B⟩)[i.val]'(by rw [letters_len20]; exact i.isLt) = 2)) :
    ∀ i < 20, i ≤ wait 20 small → v (sw i) = decide (i = wait 20 small) := by
  intro i hi early
  have h := first_exchange 20 B small ready
  rw [← h] at early ⊢
  exact (records ⟨i, hi⟩).trans (raw_before_first20m _ _ (by simpa only [letters_len20] using hi) early)

theorem firstSwap20m (b : Nat) (z : SkywalkNat.State) (g s : Bool)
    (small : min z.u z.v < 2 ^ b) (odd : z.v % 2 = 1) (hfar : far b 20 z)
    (side : decide (2 ^ b ≤ z.u) = false) :
    let xs := SkywalkTrace.trace 20 (SkywalkRails.encode g s z.u z.v)
    ∀ i (hi : i < xs.length), i ≤ wait 20 z.u → xs[i].2 = decide (i = wait 20 z.u) := by
  let xs := SkywalkTrace.trace 20 (SkywalkRails.encode g s z.u z.v)
  let r := reduced b 20 z
  have h := (rail20 b z small hfar).2 (Nat.lt_of_not_ge (of_decide_eq_false side))
  have eq : r = ⟨z.u, r.v⟩ := SkywalkNat.State.ext h.1 rfl
  have guard : IntegerHigh.guard 20 z.u ≤ r.v := h.1 ▸ h.2.2
  have tape := LeaveTraceHistory.swapLetters (represented b 20 z small hfar).1 g s odd
  change xs.map Prod.snd = (letters 20 r).map _ at tape
  rw [eq] at tape
  let v : BasisState := fun q => (xs[q]?.getD (false, false)).2
  have raw := raw_exchange20m r.v z.u guard v id (by
    intro i
    have hi : i.val < xs.length := by simpa only [xs, SkywalkTrace.trace_length] using i.isLt
    have bit := congrArg (fun a : List Bool => a[i.val]?) tape
    have len := congrArg List.length tape
    simp only [List.length_map] at len
    have hi2 : i.val < (letters 20 ⟨z.u, r.v⟩).length := len ▸ hi
    simpa [v, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2] using bit)
  dsimp only
  intro i hi early
  change i < xs.length at hi
  have idx : i < 20 := by simpa only [xs, SkywalkTrace.trace_length] using hi
  simpa only [v, id_eq, List.getElem?_eq_getElem hi, Option.getD_some] using raw i idx early

/-- In a far block "u long at the start" xor "the first tick's swap record" is exactly farKey 0. -/
theorem key0Flag20 (b : Nat) (z : SkywalkNat.State) (g s : Bool) (small : min z.u z.v < 2 ^ b)
    (odd : z.v % 2 = 1) (hfar : far b 20 z) :
    (decide (2 ^ b ≤ z.u) ^^
      ((SkywalkTrace.trace 20 (SkywalkRails.encode g s z.u z.v))[0]?.getD (false, false)).2) =
      decide (farKey20 b z = 0) := by
  by_cases long : 2 ^ b ≤ z.u
  · have ch := certifiedChain20m b z g s small odd hfar
    have k0 : farKey20 b z = 0 := by rw [farKey20, if_pos long]
    rw [k0, decide_eq_true long]
    generalize SkywalkTrace.trace 20 (SkywalkRails.encode g s z.u z.v) = xs at ch ⊢
    cases xs with
    | nil => simp
    | cons v vs =>
      have hv : v.2 = false := by
        have h1 := ch.1
        simpa [long] using h1
      simp [hv]
  · have fs := firstSwap20m b z g s small odd hfar (decide_eq_false long)
    try dsimp only at fs
    have hi : 0 < (SkywalkTrace.trace 20 (SkywalkRails.encode g s z.u z.v)).length := by
      rw [SkywalkTrace.trace_length]; decide
    have h0 := fs 0 hi (Nat.zero_le _)
    have kw : farKey20 b z = wait 20 z.u := by rw [farKey20, if_neg long]
    rw [List.getElem?_eq_getElem hi, Option.getD_some, h0, kw, decide_eq_false long]
    by_cases w : wait 20 z.u = 0
    · simp [w]
    · have w' : ¬ 0 = wait 20 z.u := fun h => w h.symm
      simp [w, w']

end ShadowMath

end ECDSAAdd.Entrant.StairPacket.Shadow20
end

section

namespace ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.MappedCompressed ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket ECDSAAdd.Entrant.StairPacket.Partial ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Baselines ECDSAAdd.Challenge

set_option maxHeartbeats 2500000
set_option maxRecDepth 25000


/-! ### Section 3: Physical wire geometry for the 9 20-tick blocks (`s = 165..325`) -/

def wpP20 (s : Nat) : Nat := railP s - sbP20 s - 20
def e0P20 (s : Nat) : Nat := 1579 + sbP20 s
def a0P20 (s : Nat) : Nat := s + sbP20 s + 37
def b0P20 (s : Nat) : Nat := 787 + sbP20 s

/-- Next block's cutoff: `sbP20 (s+20)` for `s < 325`, handing off to `Shadow7.sbP 345 = 76` at `s = 325`. -/
def nextSb20 (s : Nat) : Nat := if s + 20 < 365 then sbP20 (s + 20) else Shadow7.sbP (s + 20)

def lowsP20 (s : Nat) : Nat := (if s + 20 < 365 then 22 else 17) + nextSb20 s - sbP20 s

def liveW20 (s : Nat) : Nat :=
  (if 224 ≤ s + 20 ∧ s + 20 ≤ 286 then min 256 (511 - (s + 20))
   else if 257 ≤ s + 20 then 512 - (s + 20)
   else min 257 (railP (s + 20))) - sbP20 s

/-- 21 one-hot barrel tags for shifts `0..20`: index 0 is `1581`, indices `1..19` are `1562..1580`, index 20 is `1560`. -/
def tagsP20 : List Wire :=
  [1581, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570,
   1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 1579, 1580, 1560]

def bankW20 (s i : Nat) : Wire :=
  if i < 3 then e0P20 s + i
  else if i < wpP20 s then bTopP s + 1 + i - wpP20 s
  else 1603 + i - wpP20 s

/-- Carry & barrel scratch pool for 20-tick blocks (`1603..`, skipping `e0P20 s .. e0P20 s + 9`). -/
def poolW20 (s i : Nat) : Wire :=
  if 1603 + i < e0P20 s then 1603 + i else 1613 + i

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.storeW20
theorem tagsP20_length : tagsP20.length = 21 := rfl

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.Shadow20.tagsP20_nodup
theorem tagsP20_range : ∀ q ∈ tagsP20, 1560 ≤ q ∧ q ≤ 1581 := by decide

theorem geom20_facts : ∀ j : Fin 10,
    let s := start20 j
    165 ≤ s ∧ s ≤ 345 ∧
    73 ≤ sbP20 s ∧ sbP20 s ≤ 163 ∧
    1652 ≤ e0P20 s ∧ e0P20 s ≤ 1742 ∧
    74 ≤ wpP20 s ∧ wpP20 s ≤ 115 ∧
    10 ≤ lowsP20 s ∧ lowsP20 s ≤ 12 ∧
    (liveW20 s = 74 ∨ CRTBarrel20.UsedWidth20 (liveW20 s)) ∧
    liveW20 s ≤ wpP20 s + 20 ∧
    lowsP20 s ≤ liveW20 s ∧
    1613 + wpP20 s + s < 2050 := by
  unfold CRTBarrel20.UsedWidth20
  decide +kernel

theorem bank20_cases (j : Fin 10) {i : Nat} (hi : i < wpP20 (start20 j) + 20) :
    let s := start20 j
    (i < 3 ∧ bankW20 s i = e0P20 s + i) ∨
    (3 ≤ i ∧ i < wpP20 s ∧ bankW20 s i = bTopP s + 1 + i - wpP20 s ∧
      b0P20 s + 22 ≤ bankW20 s i ∧ bankW20 s i ≤ bTopP s) ∨
    (wpP20 s ≤ i ∧ bankW20 s i = 1603 + i - wpP20 s ∧ 1603 ≤ bankW20 s i ∧ bankW20 s i ≤ 1622) := by
  have hg := geom20_facts j
  have hbt : bTopP (start20 j) = 785 + railP (start20 j) := rfl
  have hwp : wpP20 (start20 j) = railP (start20 j) - sbP20 (start20 j) - 20 := rfl
  have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl
  by_cases h1 : i < 3
  · left; exact ⟨h1, by simp [bankW20, h1]⟩
  · by_cases h2 : i < wpP20 (start20 j)
    · right; left
      refine ⟨by omega, h2, by simp [bankW20, h1, h2], ?_, ?_⟩ <;>
        (simp only [bankW20, h1, h2, if_false, if_true]; unfold Wire; omega)
    · right; right
      refine ⟨by omega, by simp [bankW20, h1, h2], ?_, ?_⟩ <;>
        (simp only [bankW20, h1, h2, if_false]; unfold Wire; omega)

theorem bank20_inj (j : Fin 10) {a b : Nat} (ha : a < wpP20 (start20 j) + 20)
    (hb : b < wpP20 (start20 j) + 20) (e : bankW20 (start20 j) a = bankW20 (start20 j) b) : a = b := by
  have hg := geom20_facts j
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  have ca := bank20_cases j ha
  have cb := bank20_cases j hb
  rcases ca with ⟨_, ea⟩ | ⟨_, _, ea, _, _⟩ | ⟨_, ea, _, _⟩ <;>
    rcases cb with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _, _⟩ <;>
    (rw [ea, eb] at e; unfold Wire at *; omega)

theorem pool20_cases (j : Fin 10) (i : Nat) :
    let s := start20 j
    (1603 + i < e0P20 s ∧ poolW20 s i = 1603 + i) ∨
    (e0P20 s ≤ 1603 + i ∧ poolW20 s i = 1613 + i) := by
  by_cases h : 1603 + i < e0P20 (start20 j)
  · left; exact ⟨h, by simp [poolW20, h]⟩
  · right; exact ⟨by omega, by simp [poolW20, h]⟩

theorem tagsP20_inj {a b : Nat} (ha : a < 21) (hb : b < 21)
    (e : tagsP20.getD a 0 = tagsP20.getD b 0) : a = b := by
  have h : ∀ x y : Fin 21, tagsP20.getD x.val 0 = tagsP20.getD y.val 0 → x = y := by decide
  exact congrArg Fin.val (h ⟨a, ha⟩ ⟨b, hb⟩ e)

theorem tagsP20_getD_range {k : Nat} (hk : k < 21) :
    1560 ≤ tagsP20.getD k 0 ∧ tagsP20.getD k 0 ≤ 1581 := by
  rw [List.getD_eq_getElem _ _ (by rw [tagsP20_length]; exact hk)]
  exact tagsP20_range _ (List.getElem_mem _)

/-! ### Section 4: `CRTBarrel20` physical instantiation for all 9 20-tick blocks -/

def place20 (s : Nat) (q : Nat) : Wire :=
  let n := liveW20 s
  if q < n then bankW20 s q
  else if q < n + 21 then tagsP20.getD (q - n) 0
  else poolW20 s (22 + (q - n - 21))

end ECDSAAdd.Entrant.StairPacket.Shadow20

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
namespace ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20
open Matrix20

/-- Across a factor slice, all bank digits agree with the same cropped certified
prototype20 in the applicable input or output orientation. -/
def PrefixAligned (dim slot : Nat) (mir : Bool) (src dst : Nat) :
    Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | off, (p,m) :: tail =>
    let len := fieldDegree p * m
    let psize := 135 - (slot - 1)
    UsedPrimary20 p m ∧
      (∀ j < len, digit width src (off+j) =
        clipShift dim 0 (digit width (prototypeWord20 p m psize (entryShift mir slot)) j)) ∧
      (∀ j < len, digit width dst (off+j) =
        clipShift dim 0 (digit width (prototypeWord20 p m psize (exitShift mir slot)) j)) ∧
      PrefixAligned dim slot mir src dst (off+len) tail

/-- Use the stock primary proofs for the residue prefix, while preserving every
quotient digit from the source. This avoids running a bank for each selector in
the kernel checker. -/
theorem prefix_action (n dim : Nat) (slot : Fin 22) (mir : Bool) (src dst : Nat)
    (parts : List (Nat × Nat)) (aligned : PrefixAligned dim slot.val mir src dst 0 parts) (q : Nat) :
    digit width (componentWord20 n mir slot.val 0 parts src) q =
      if q < extent20 parts then digit width dst q else digit width src q := by
  let crop := clipShift dim 0
  let D := extent20 parts
  have run (ps : List (Nat × Nat)) (off bank : Nat) (last : off+extent20 ps = D)
      (ok : PrefixAligned dim slot.val mir src dst off ps)
      (inv : ∀ q, digit width bank q =
        if q < off then digit width dst q else digit width src q) :
      ∀ q, digit width (componentWord20 n mir slot.val off ps bank) q =
        if q < D then digit width dst q else digit width src q := by
    induction ps generalizing off bank with
    | nil =>
      intro q
      change off+0 = D at last
      simp only [Nat.add_zero] at last
      simpa only [componentWord20,last] using inv q
    | cons pair tail ih =>
      obtain ⟨p,m⟩ := pair
      let len := fieldDegree p*m
      change off+(len+extent20 tail) = D at last
      rcases ok with ⟨factor,inputRows,outputRows,next⟩
      let pdim := 135 - (slot.val - 1)
      let input := prototypeWord20 p m pdim (entryShift mir slot.val)
      let output := prototypeWord20 p m pdim (exitShift mir slot.val)
      have before : Slice crop off len bank bank input := by
        refine ⟨?_,fun _ _ => rfl⟩
        intro j hj
        rw [inv,if_neg (by omega)]
        exact inputRows j hj
      have after := primary20_slice crop (clip_zero dim 0) (clip_xor dim 0)
        n off p m slot.val bank bank input mir before
      have action : primaryWord20 len input 0 p m slot.val mir = output :=
        beq_iff_eq.mp (prototype_checked20 p m factor slot mir)
      rw [action] at after
      change ∀ q, digit width (componentWord20 n mir slot.val (off+len) tail _) q = _
      apply ih _ _ (by omega) next
      intro q
      by_cases earlier : q < off
      · rw [after.exterior q (Or.inl earlier),inv,if_pos earlier,if_pos (by omega)]
      · by_cases contains : q < off+len
        · have localIdx : q-off < len := by omega
          have place : off+(q-off) = q := Nat.add_sub_of_le (Nat.le_of_not_lt earlier)
          rw [if_pos contains,←place,after.same _ localIdx,outputRows _ localIdx]
        · rw [after.exterior q (Or.inr (Nat.le_of_not_lt contains)),inv,if_neg earlier,if_neg contains]
  exact run parts 0 src (Nat.zero_add _) aligned (by intro i; simp) q

/-- The closed check visits the residue rows once. The quotient rows can be arbitrary. -/
def residueTable (n : Nat) (rs : Rows) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | off, (p,m) :: tail =>
    (decide (UsedPrimary20 p m) &&
      (List.range (fieldDegree p*m)).all (fun j =>
        Matrix20.read rs (off+j) == (Matrix20.read (prototype20 p) j &&& (2^n-1)))) &&
    residueTable n rs (off+fieldDegree p*m) tail

def residueWord (rs : Rows) (dim k : Nat) : Nat :=
  pack width (rs.toList.map (clipShift dim k))

private theorem residue_clip_bound (dim k v : Nat) (room : dim ≤ width) :
    clipShift dim k v < 2^width :=
  lt_of_le_of_lt Nat.and_le_right
    (lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide : 0<1))
      (Nat.pow_le_pow_right (by decide) room))

private theorem residue_word_digit (rs : Rows) (dim k q : Nat)
    (room : dim ≤ width) (hq : q < rs.size) :
    digit width (residueWord rs dim k) q = clipShift dim k (Matrix20.read rs q) := by
  let xs := rs.toList.map (clipShift dim k)
  have small : ∀ a ∈ xs, a < 2^width := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact residue_clip_bound dim k b room
  have h := digit_pack xs q (by simpa [xs] using hq) small
  simpa [xs,residueWord,Matrix20.read,List.getElem?_map,hq] using h

private theorem residue_prototype_digit (p m dim k : Nat)
    (use : UsedPrimary20 p m) (room : dim ≤ width) (q : Nat) (hq : q < fieldDegree p*m) :
    digit width (prototypeWord20 p m dim k) q = clipShift dim k (Matrix20.read (prototype20 p) q) := by
  let xs := ((prototype20 p).toList.take (fieldDegree p*m)).map (clipShift dim k)
  have small : ∀ a ∈ xs, a < 2^width := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact residue_clip_bound dim k b room
  have len : xs.length = fieldDegree p*m := by simp [xs,Nat.min_eq_left (prototype_size20 p m use)]
  have h := digit_pack xs q (len ▸ hq) small
  have inside : q < (prototype20 p).size := lt_of_lt_of_le hq (prototype_size20 p m use)
  simpa [xs,prototypeWord20,Matrix20.read,List.getElem?_map,List.getElem?_take,hq,inside] using h

private theorem residue_clip_factor (n sh dim k v : Nat)
    (high : n ≤ 135) (fit : dim ≤ n-sh) (hk : k ≤ sh) :
    clipShift dim k (v &&& (2^n-1)) = clipShift dim 0 (clipShift (135-sh) k v) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [clipShift,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,Nat.zero_add]
  by_cases h : i < dim
  · simp [h,show k+i<n by omega,show i<135-sh by omega]
  · simp [h]

private theorem residue_table_aligned (n dim : Nat) (slot : Fin 22) (mir : Bool)
    (rs : Rows) (size : rs.size = n) (high : n ≤ 135) (fit : dim ≤ n-(slot.val-1))
    (parts : List (Nat × Nat)) (off : Nat) (endp : off+extent20 parts ≤ n)
    (checked : residueTable n rs off parts = true) :
    PrefixAligned dim slot.val mir
      (residueWord rs dim (entryShift mir slot.val))
      (residueWord rs dim (exitShift mir slot.val)) off parts := by
  induction parts generalizing off with
  | nil => trivial
  | cons pair tail ih =>
    obtain ⟨p,m⟩ := pair
    let len := fieldDegree p*m
    change off+(len+extent20 tail) ≤ n at endp
    simp only [residueTable,Bool.and_eq_true] at checked
    obtain ⟨⟨used,table⟩,rest⟩ := checked
    have valid : UsedPrimary20 p m := of_decide_eq_true used
    have word (k : Nat) (fits : k ≤ slot.val-1) (j : Nat) (hj : j < len) :
        digit width (residueWord rs dim k) (off+j) =
          clipShift dim 0 (digit width (prototypeWord20 p m (135-(slot.val-1)) k) j) := by
      have rn : dim ≤ width := by unfold width; omega
      have hn : 135-(slot.val-1) ≤ width := by unfold width; omega
      have inside : off+j < rs.size := by rw [size]; omega
      have row := beq_iff_eq.mp (List.all_eq_true.mp table j (List.mem_range.mpr hj))
      rw [residue_word_digit rs dim k (off+j) rn inside, row,
          residue_prototype_digit p m (135-(slot.val-1)) k valid hn j hj,
          residue_clip_factor n (slot.val-1) dim k _ high fit fits]
    have shifts : entryShift mir slot.val ≤ slot.val-1 ∧ exitShift mir slot.val ≤ slot.val-1 := by
      cases mir <;> simp [entryShift,exitShift]
    exact ⟨valid,word _ shifts.1,word _ shifts.2,ih (off+len) (by omega) rest⟩

theorem residue_table_action (n dim : Nat) (slot : Fin 22) (mir : Bool) (rs : Rows)
    (size : rs.size = n) (high : n ≤ 135) (fit : dim ≤ n-(slot.val-1))
    (parts : List (Nat × Nat)) (extent_le : extent20 parts ≤ n)
    (checked : residueTable n rs 0 parts = true) (q : Nat) :
    digit width (componentWord20 n mir slot.val 0 parts
      (residueWord rs dim (entryShift mir slot.val))) q =
      if q < extent20 parts then digit width (residueWord rs dim (exitShift mir slot.val)) q
      else digit width (residueWord rs dim (entryShift mir slot.val)) q :=
  prefix_action n dim slot mir _ _ parts
    (residue_table_aligned n dim slot mir rs size high fit parts 0 (by simpa only [Nat.zero_add] using extent_le) checked) q


open Matrix20

/-- The array kept between the scalar field circuit and the quotient correction. -/
def keepPrefix (rs : Rows) (D : Nat) : Rows :=
  Array.ofFn (fun q : Fin rs.size => if q.val < D then Matrix20.read rs q else 0)

@[simp] theorem keepPrefix_size (rs : Rows) (D : Nat) : (keepPrefix rs D).size = rs.size := by
  simp [keepPrefix]

theorem read_keepPrefix (rs : Rows) (D q : Nat) (hq : q < rs.size) :
    Matrix20.read (keepPrefix rs D) q = if q < D then Matrix20.read rs q else 0 := by
  simp [Matrix20.read,keepPrefix,hq]

def windowRows (rs : Rows) (d k : Nat) : Rows := rs.map (clipShift d k)

@[simp] theorem windowRows_size (rs : Rows) (d k : Nat) : (windowRows rs d k).size = rs.size := by
  simp [windowRows]

theorem read_windowRows (rs : Rows) (dim k q : Nat) (hq : q < rs.size) :
    Matrix20.read (windowRows rs dim k) q = clipShift dim k (Matrix20.read rs q) := by
  simp [Matrix20.read,windowRows,hq]

/-- Zeroing the quotient preserves the one check of the certified prototype prefix. -/
theorem table_keepPrefix (n : Nat) (rs : Rows) (size : rs.size = n)
    (D : Nat) (fits : D ≤ n) (parts : List (Nat × Nat)) (off : Nat)
    (within : off+extent20 parts ≤ D) (tested : residueTable n rs off parts = true) :
    residueTable n (keepPrefix rs D) off parts = true := by
  induction parts generalizing off with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨p,m⟩ := pair
    change off+(fieldDegree p*m+extent20 tail) ≤ D at within
    simp only [residueTable,Bool.and_eq_true] at tested ⊢
    refine ⟨⟨tested.1.1,?_⟩,ih (off+fieldDegree p*m) (by omega) tested.2⟩
    apply List.all_eq_true.mpr
    intro j hj
    have bound := List.mem_range.mp hj
    rw [read_keepPrefix rs D (off+j) (by omega),if_pos (by omega)]
    exact List.all_eq_true.mp tested.1.2 j hj

/-- Lift the proved digit action to the array used by the circuit semantics. -/
theorem componentRows_keepPrefix (n dim D : Nat) (slot : Fin 22) (mir : Bool)
    (rs : Rows) (size : rs.size = n) (high : n ≤ 135) (fit : dim ≤ n-(slot.val-1))
    (parts : List (Nat × Nat)) (extent_eq : extent20 parts = D) (bound : D ≤ n)
    (test : residueTable n rs 0 parts = true) :
    componentRows20 mir slot.val 0 parts (windowRows (keepPrefix rs D) dim (entryShift mir slot.val)) =
      windowRows (keepPrefix rs D) dim (exitShift mir slot.val) := by
  let core := keepPrefix rs D
  have coreSize : core.size = n := (keepPrefix_size rs D).trans size
  have accepted : residueTable n core 0 parts = true :=
    table_keepPrefix n rs size D bound parts 0 (by omega) test
  have room : dim ≤ width := by unfold width; omega
  have matchRows (k : Nat) : Matches (residueWord core dim k) (windowRows core dim k) := by
    intro q hq
    have inCore : q < core.size := by simpa only [windowRows_size] using hq
    rw [read_windowRows core dim k q inCore]
    exact (residue_word_digit core dim k q room inCore).symm
  let left := windowRows core dim (entryShift mir slot.val)
  let right := windowRows core dim (exitShift mir slot.val)
  let out := componentRows20 mir slot.val 0 parts left
  have leftSize : left.size = n := (windowRows_size ..).trans coreSize
  have rightSize : right.size = n := (windowRows_size ..).trans coreSize
  have outSize : out.size = n := (componentRows20_size ..).trans leftSize
  have agree := components20_match n _ 0 slot.val mir parts left leftSize (by omega)
    (matchRows (entryShift mir slot.val))
  change out = right
  apply Array.ext (outSize.trans rightSize.symm)
  intro q ho hr
  have testBit := residue_table_action n dim slot mir core coreSize high fit parts (by omega) accepted q
  have result : Matrix20.read out q = Matrix20.read right q := by
    rw [agree q ho,testBit]
    by_cases kept : q < D
    · rw [if_pos (by omega)]
      exact (matchRows (exitShift mir slot.val) q hr).symm
    · have inside : q < core.size := coreSize ▸ (outSize ▸ ho)
      have eq (k : Nat) : digit width (residueWord core dim k) q = 0 := by
        rw [residue_word_digit core dim k q room inside]
        change clipShift dim k (Matrix20.read (keepPrefix rs D) q) = 0
        rw [read_keepPrefix rs D q (by omega),if_neg kept,clip_zero]
      rw [if_neg (by omega),eq]
      exact (matchRows (exitShift mir slot.val) q hr).trans (eq _) |>.symm
  simpa only [Matrix20.read,Array.getElem?_eq_getElem ho,Array.getElem?_eq_getElem hr,Option.getD_some] using result

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20.componentRows20_zero
end ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
namespace ECDSAAdd.Entrant.StairPacket.CRTBarrel20
theorem fitsComponents (n : Nat) (mir : Bool) : ∀ (off : Nat) (parts : List (Nat × Nat)),
    off + (parts.map (fun x => fieldDegree x.1 * x.2)).sum ≤ n →
    (∀ pair ∈ parts, UsedField20 pair.1) →
    Fits (· < n + 31) (components20 n mir off parts) := by
  intro off parts
  induction parts generalizing off with
  | nil => intro _ _; exact fits_nil
  | cons pair tail ih =>
    intro hend huf
    obtain ⟨p, m⟩ := pair
    simp only [List.map_cons, List.sum_cons] at hend
    have hp := huf (p, m) (List.mem_cons_self ..)
    have hd := used_degree20 p hp
    have hsc : ∀ (k : Nat) (o : Nat), o + fieldDegree p * k ≤ n →
        Fits (· < n + 31) ((List.range k).flatMap fun j =>
          renameProgram (fieldPlace20 n (o + fieldDegree p * j)) (fieldCore20 p mir)) := by
      intro k; induction k with
      | zero => intro _ _; exact fits_nil
      | succ k ihk =>
        intro o ho
        rw [Nat.mul_succ] at ho
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        refine fits_append (ihk o (by omega)) ?_
        have hm := fieldPlace20_maps hd.2 (show o + fieldDegree p * k + fieldDegree p ≤ n by omega)
        exact fits_rename (fits_core20 p hp mir) hm.1 hm.2
    have hprim : Fits (· < n + 31) (primary20 n off p m mir) := by
      unfold primary20
      refine fits_append (hsc m off (by omega)) ?_
      split_ifs with h8
      · simp only [Bool.and_eq_true, beq_iff_eq] at h8
        exact pascalR8_20_fits n off mir (by rw [h8.1, h8.2] at hend; omega)
      · exact fits_nil
    exact fits_append hprim (ih (off + fieldDegree p * m) (by omega)
      (fun x hx => huf x (List.mem_cons_of_mem _ hx)))



open CRTResidueEarlyLogic CRTResidueGroupedBasis

theorem residueBasisPrice (n : Nat) (pivots : List (Nat × Nat)) :
    count (basisProgram n pivots) = ⟨0, 0, (ops n pivots).length⟩ ∧
    count (basisProgram n pivots).reverse = ⟨0, 0, (ops n pivots).length⟩ :=
  ⟨count_map_cx Prod.fst Prod.snd (ops n pivots), count_map_cx_rev Prod.fst Prod.snd (ops n pivots)⟩

theorem residueFieldPrice (n : Nat) (mir : Bool) (parts : List (Nat × Nat))
    (allowed : ∀ pair ∈ parts, UsedField20 pair.1) :
    count (components20 n mir 0 parts) = partsPrice20 mir parts :=
  components20_count n mir 0 parts (fun p hp => field20_count p.1 (allowed p hp) mir)

private def correctionPulsePrice (tags : Nat) (sources : List (List Wire)) (mir : Bool)
    (i : Nat) : Count :=
  let len := tags - (i + 1) + (CRTResidueCorrection.paritySources sources i).tail.length
  if mir then ⟨0, 1, len + (2 + len)⟩ else ⟨1, 0, len + (1 + len)⟩

private theorem correctionPulse_count (width retained tags scratch : Nat)
    (sources : List (List Wire)) (mir : Bool) (i : Nat) :
    count (CRTResidueCorrection.pulseCorrection width retained tags scratch sources mir i) =
      correctionPulsePrice tags sources mir i := by
  let flags := CRTResidueThreshold.sites width tags i
  let ps := CRTResidueCorrection.paritySources sources i
  let a := ps.headD 0
  let p : Program := flags.map (fun w => .CX w scratch) ++ ps.tail.map (fun w => .CX w a)
  let len := tags - (i + 1) + ps.tail.length
  have flagsLen : flags.length = tags - (i + 1) := by
    simp only [flags, CRTResidueThreshold.sites, List.length_map, List.length_drop, List.length_range]
  have prep : count p = ⟨0, 0, len⟩ := by
    simp only [p, count_append, count_map_cx, cadd, Nat.zero_add, flagsLen, len]
  have rev : count p.reverse = ⟨0, 0, len⟩ := by
    apply (count_reverse_cxs p ?_).trans prep
    intro op hop
    rcases List.mem_append.mp hop with h | h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      trivial
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      trivial
  change count (p ++ [if mir then .measureX (retained + i) [] [.CZ scratch a]
    else .CCX scratch a (retained + i)] ++ p.reverse) = _
  simp only [count_append, prep, rev]
  cases mir <;>
    simp [correctionPulsePrice, len, ps, cadd, count, toffoliCount, measurementCount,
      Challenge.gateSlots, Challenge.instructionSlots, Nat.add_assoc]

private theorem correctionProgram_count (width retained tags scratch : Nat)
    (sources : List (List Wire)) (mir : Bool) :
    count (CRTResidueCorrection.correctionProgram width retained tags scratch sources mir) =
      csumBy (correctionPulsePrice tags sources mir) (List.range (width - retained)) := by
  exact count_flatMap _ _ (correctionPulse_count width retained tags scratch sources mir) _


open Matrix20

theorem placed_from_rows20 (n : Nat) (P : Program) (dim : Nat) (fits : Fits (· < n+31) P) (mir : Bool) (slot : Fin 22)
    (bank tagW scrW : Nat → Wire) (f : Wire → Wire)
    (hf_bank : ∀ i < n, f i = bank i)
    (hf_tag : ∀ k < 21, f (n + k) = tagW k)
    (hf_scr : ∀ k < 10, f (n + 21 + k) = scrW k)
    (hinj : ∀ a < n + 31, ∀ b < n + 31, f a = f b → a = b)
    (v : Nat) (s : State) (tape : List Bool)
    (small : v < 2 ^ dim)
    (shift : run P tape (frame20 (plain20 n dim (entryShift mir slot.val)) v.testBit dim slot.val s.phase) =
      frame20 (plain20 n dim (exitShift mir slot.val)) v.testBit dim slot.val s.phase)
    (input : ∀ i < n, s.basis (bank i) = (v <<< entryShift mir slot.val).testBit i)
    (tag : ∀ k < 21, s.basis (tagW k) = decide (slot.val = k + 1))
    (scratch : ∀ k < 10, s.basis (scrW k) = false) :
    let s' := run (renameProgram f P) tape s
    (∀ i < n, s'.basis (bank i) = (v <<< exitShift mir slot.val).testBit i) ∧
    s'.phase = s.phase ∧
    (∀ q, (∀ i < n, q ≠ bank i) → s'.basis q = s.basis q) := by
  let S := Finset.range (n + 31)
  let before := entryShift mir slot.val
  let after := exitShift mir slot.val
  have scope : wires P ⊆ S := fun _ hw => Finset.mem_range.mpr (support fits _ hw)
  have inj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b :=
    fun a ha b hb => hinj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb)
  have bankBit (k i : Nat) (ik : i < n) :
      (frame20 (plain20 n dim k) v.testBit dim slot.val s.phase).basis i = (v <<< k).testBit i := by
    simpa only [frame20, Matrix20.basis, plain20_size, if_pos ik] using plain20_bits n dim k v i small ik
  have other (k q : Nat) (qn : n ≤ q) (high : q < n + 31) :
      (frame20 (plain20 n dim k) v.testBit dim slot.val s.phase).basis q = s.basis (f q) := by
    have outside : ¬q < n := Nat.not_lt.mpr qn
    simp only [frame20, Matrix20.basis, plain20_size, if_neg outside]
    by_cases mid : q < n + 21
    · have k21 : q - n < 21 := by omega
      have hfq : f q = tagW (q - n) := by
        simpa only [show n + (q - n) = q by omega] using hf_tag (q - n) k21
      rw [hfq, tag (q - n) k21]
      simp [flags20, qn, mid]
    · have pos : q - n - 21 < 10 := by omega
      have hfq : f q = scrW (q - n - 21) := by
        simpa only [show n + 21 + (q - n - 21) = q by omega] using hf_scr (q - n - 21) pos
      rw [hfq, scratch _ pos]
      simp [flags20, mid]
  have result := run_rename_pool f S inj P scope tape
    (frame20 (plain20 n dim before) v.testBit dim slot.val s.phase) s rfl (by
      intro q hq
      by_cases low : q < n
      · rw [bankBit before q low, hf_bank q low]; exact (input q low).symm
      · exact other before q (Nat.le_of_not_lt low) (Finset.mem_range.mp hq))
  change run P tape (frame20 (plain20 n dim before) _ _ _ _) = frame20 (plain20 n dim after) _ _ _ _ at shift
  rw [shift] at result
  refine ⟨?_, result.1, ?_⟩
  · intro i bound
    have hi : i ∈ S := Finset.mem_range.mpr (Nat.lt_of_lt_of_le bound (Nat.le_add_right _ _))
    have bit := (result.2 i hi).trans (bankBit after i bound)
    rwa [hf_bank i bound] at bit
  · intro q free
    by_cases hit : q ∈ S.image f
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hit
      have above : n ≤ a := by
        by_contra! low
        exact free a low (hf_bank a low)
      exact Eq.trans (result.2 a ha) (other after a above (Finset.mem_range.mp ha))
    · exact run_rename_pool_outside f S P scope tape s q hit
end ECDSAAdd.Entrant.StairPacket.CRTBarrel20
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
namespace ECDSAAdd.Entrant.StairPacket.CRTResidueEarly165
open CRTBarrel.Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
set_option profiler.threshold 10

def encodedRows : Array Nat := #[
  19807040628566084398385987583, 13204693752377389598923991722, 3961408125713216879677197516, 2640938750475477919784798344, 15146560480668182187001049328,
  10097706987112121458000699552, 233024007394895110569246912, 155349338263263407046164608, 19498759840572837948605660928, 12999173227048558632403773952,
  3714783495318619719852936192, 2476522330212413146568624128, 14856413856674538469560741888, 9904275904449692313040494592, 906708199980136617000960,
  604472133320091078000640, 1571987351473498761776665681, 3143974702946997523553331362, 5344756995009895790040663316, 10689513990019791580081326632,
  4522867545105641319316485353, 6082477043417931429425618234, 12164954086835862858851236468, 3587101846118267253251005625, 7174203692236534506502011250,
  11697071237342175825818496604, 1498509284286487112753650417, 2997018568572974225507300834, 5994037137145948451014601668, 10652774956426285755569819000,
  1916810383409621070811547185, 3194683972349368451352578642, 5750431150228863212434641556, 10861925505987852734598767384, 1395407950349078352919560769,
  2790815900698156705839121538, 5581631801396313411678243076, 10077946308076676993307938888, 348851987587269588229890192, 697703975174539176459780384,
  19609264986246262816075468481, 585921148211486517113738050, 1171842296422973034227476100, 2343684592845946068454952200, 15001760758477434928067925200,
  9804632493123131408037734240, 13642243253365376243957576385, 7477445878164668089529165186, 8751399291716737680167270852, 17502798583433475360334541704,
  8993704031492682709991347664, 6821121626682688121978788192, 464454299057729385013447681, 774090498429548975022412802, 1393362897173188155040343044,
  2631907694660466515076203528, 5108997289635023235147924496, 10063176479584136675291366432, 164494230916279157192262720, 174170362146648519380042880,
  193522624607387243755603200, 232227149528864692506723840, 3714273520385484755941994497, 6190455867309141259903324162, 11142820561156454267825983492,
  1240509320284995885285314568, 1242927467108163518589964304, 1247763760754498785199263776, 1257436348047169318417862720, 1276781522632510384855060608,
  1315471871803192517729456384, 1392852570144556783478247936, 1547613966827285314975831040, 1857136760192742377970997248, 7207747962803939489664204800,
  14415495925607878979328409600, 9023951222649673560270831616, 18047902445299347120541663232, 16288764262032609842697338880, 12770487895499135287008690176,
  5733935162432186175631392768, 11467870324864372351262785536, 3128700021162660304139583488, 6257400042325320608279166976, 12514800084650641216558333952,
  5222559540735198034730680320, 10445119081470396069461360640, 1083197534374707740536733696, 2166395068749415481073467392, 4332790137498830962146934784,
  8665580274997661924293869568, 17331160549995323848587739136, 14855280471424563298789490688, 9903520314283042199192993792
]

def factors : List (Nat × Nat) := [(257,2), (21,1), (11,1), (13,1), (25,1), (31,1), (73,1), (115,1), (117,1), (2047,1), (8191,1)]

def paritySourcesTable : List (List Nat) := [[3, 5, 6, 7, 9, 15, 16, 17, 18, 19, 22, 23, 25, 27, 30, 32, 33, 34, 35, 37, 38, 39, 40, 41, 45, 49, 51, 52, 53, 54, 60, 61, 62, 63, 64, 65, 66, 68, 70, 71], [4, 5, 7, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 23, 24, 28, 30, 31, 33, 34, 35, 36, 38, 39, 41, 42, 50, 52, 53, 54, 55, 61, 63, 64, 65, 66, 67, 69, 71, 72], [0, 1, 2, 3, 4, 6, 7, 11, 13, 15, 18, 19, 20, 21, 23, 24, 25, 26, 29, 30, 31, 32, 35, 36, 37, 39, 42, 43, 46, 51, 52, 53, 54, 55, 56, 64, 65, 66, 67, 68, 70, 72, 73], [1, 3, 5, 6, 8, 9, 10, 11, 14, 15, 16, 19, 20, 21, 22, 24, 25, 26, 27, 30, 31, 32, 33, 36, 37, 38, 40, 43, 44, 46, 47, 52, 53, 54, 55, 56, 57, 65, 66, 67, 68, 69, 71, 73], [2, 3, 6, 9, 11, 15, 16, 17, 21, 22, 25, 27, 28, 31, 32, 33, 34, 37, 38, 39, 40, 41, 44, 45, 46, 47, 48, 53, 54, 55, 56, 57, 58, 62, 66, 67, 68, 69, 70, 72], [3, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 26, 28, 29, 30, 32, 33, 34, 35, 38, 39, 40, 41, 42, 45, 46, 47, 48, 49, 54, 55, 56, 57, 58, 59, 62, 63, 67, 68, 69, 70, 71, 73], [4, 5, 6, 7, 9, 13, 15, 16, 17, 18, 19, 21, 24, 27, 29, 30, 31, 33, 34, 35, 36, 39, 41, 42, 43, 47, 48, 49, 50, 55, 56, 57, 58, 59, 60, 63, 64, 68, 69, 70, 71, 72], [0, 1, 2, 3, 4, 6, 8, 9, 14, 15, 17, 18, 19, 22, 23, 25, 26, 28, 30, 31, 32, 35, 36, 37, 40, 42, 43, 44, 46, 48, 49, 50, 51, 56, 57, 58, 59, 60, 61, 62, 64, 65, 69, 70, 71, 72, 73], [1, 3, 5, 6, 9, 15, 18, 19, 20, 23, 24, 26, 27, 29, 30, 31, 32, 33, 34, 36, 37, 38, 40, 41, 43, 44, 45, 46, 47, 49, 50, 51, 57, 58, 59, 60, 61, 63, 65, 66, 70, 71, 72, 73], [2, 3, 6, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 23, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35, 37, 38, 39, 41, 42, 44, 45, 47, 48, 50, 51, 52, 58, 59, 60, 61, 62, 64, 66, 67, 71, 72, 73], [0, 1, 2, 4, 5, 6, 11, 13, 15, 16, 17, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 38, 39, 42, 43, 45, 46, 48, 49, 51, 52, 53, 59, 60, 61, 62, 63, 65, 67, 68, 72, 73], [0, 2, 5, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 21, 22, 25, 27, 28, 29, 30, 31, 33, 35, 36, 37, 39, 43, 44, 47, 49, 50, 52, 53, 54, 60, 61, 62, 63, 64, 66, 68, 69, 73], [1, 2, 6, 7, 9, 11, 15, 16, 17, 18, 19, 20, 22, 23, 28, 29, 30, 31, 32, 36, 37, 38, 44, 45, 46, 48, 50, 51, 52, 53, 54, 55, 61, 62, 63, 64, 65, 67, 69, 70], [0, 1, 3, 4, 5, 6, 8, 9, 12, 13, 14, 15, 17, 18, 19, 21, 24, 29, 30, 31, 32, 33, 34, 37, 38, 39, 45, 47, 49, 51, 52, 53, 54, 55, 56, 62, 63, 64, 65, 66, 68, 70, 71], [1, 4, 6, 9, 13, 15, 18, 19, 22, 23, 25, 26, 31, 32, 33, 34, 35, 38, 39, 40, 46, 48, 50, 52, 53, 54, 55, 56, 57, 63, 64, 65, 66, 67, 69, 71, 72], [2, 3, 4, 7, 8, 9, 14, 15, 16, 19, 20, 23, 24, 27, 30, 32, 33, 34, 35, 36, 39, 40, 41, 46, 47, 49, 51, 53, 54, 55, 56, 57, 58, 64, 65, 66, 67, 68, 70, 72, 73], [3, 5, 6, 7, 9, 15, 16, 17, 20, 21, 23, 24, 25, 28, 30, 31, 33, 35, 36, 37, 40, 41, 42, 46, 47, 48, 50, 54, 55, 56, 57, 58, 59, 65, 66, 67, 68, 69, 71, 73], [4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 29, 30, 31, 32, 34, 36, 37, 38, 40, 41, 42, 43, 47, 48, 49, 51, 55, 56, 57, 58, 59, 60, 62, 66, 67, 68, 69, 70, 72], [0, 1, 2, 3, 4, 6, 7, 11, 13, 15, 16, 17, 18, 19, 21, 22, 25, 26, 27, 30, 31, 32, 33, 34, 35, 37, 38, 39, 41, 42, 43, 44, 46, 48, 49, 50, 56, 57, 58, 59, 60, 61, 62, 63, 67, 68, 69, 70, 71, 73], [1, 3, 5, 6, 8, 9, 10, 11, 14, 15, 17, 18, 19, 20, 22, 23, 27, 28, 31, 32, 33, 34, 35, 36, 38, 39, 42, 43, 44, 45, 47, 49, 50, 51, 57, 58, 59, 60, 61, 63, 64, 68, 69, 70, 71, 72]]

def pivotPlan : List (Nat × Nat) := [(94,4616261104640786432), (94,13848783313922359297), (94,23081305523203932161), (94,69243916569491210247), (94,78476438774964551681), (94,235429316292099440659), (94,392378411605777514517), (94,1177129858461718478975), (94,1186365212996310204417), (94,3559085870745793790211), (94,5929451182119239024901), (94,17779136013851808237327), (94,17627103765094891323665), (94,15116196346636907254579), (94,12583709211259284297045), (94,32421740101765136383), (18,41654649802995269633), (19,83309299605955936258), (94,166618597992047837188), (94,333231868830461984776), (22,874731202372308369429), (94,2098465341664049168447), (94,4196922590920940847230), (94,4941949992224169590935), (94,14689809733761617166777), (94,8401051556499806094194), (94,11902806887690925180531), (94,13968887496856461249766), (94,9836907286723029637580), (94,7969454035929965600961), (31,4820340816971841622747), (94,9640678044179952477622), (33,4227650223353127549953), (94,14860155804336189301173), (35,2876067295529721071465), (36,5749409913284882992850), (37,11495050193834889452964), (94,8655629354090124484997), (94,15087664278146159035491), (94,7608218665503362812102), (94,12783564605768498341473), (94,12216418448373508328642), (43,1913722536277777940453), (94,9966011569271654671950), (94,16232687320630176337075), (94,5318172961173641271654), (51,3545145809373940947155), (48,7086034872675086643622), (94,17710450087044068703135), (51,14166147253499248813524), (51,15342892598921090143715), (94,3525787794397166040461), (54,1158707960140075948047), (55,2317415920280151896094), (94,4634651696575208972348), (94,5680158011895926847563), (59,12438322299288246634661), (60,12900096008720566882634), (61,11978969020214252216980), (94,3320575374082917035441), (94,6641150748165834070882), (94,13282301496331668141764), (94,9751096975352507686917), (94,8530243474155631845391), (94,17060486948311263690782), (67,6054122675116575268903), (68,12108245350233150537806), (94,2491993547276940427502), (94,4983987094553880855004), (94,15908928019374295131039), (71,2553910163051841152061), (72,5107820326103682304122), (73,10215640652207364608244), (94,3461698562784617082540), (94,13347970610282927243267), (94,26695941220565854486534), (94,53391882441131708973068), (94,106783764882263417946136), (94,213567529764526835892272), (94,427135059529053671784544), (94,854270119058107343569088), (94,1708540238116214687138176), (94,3417080476232429374276352), (94,6834160952464858748552704), (94,13668321904929717497105408), (94,27336643809859434994210816), (94,54673287619718869988421632), (94,109346575239437739976843264), (94,218693150478875479953686528), (94,437386300957750959907373056), (94,874772601915501919814746112), (94,1749545203831003839629492224), (94,3499090407662007679258984448), (94,6998180815324015358517968896)]

def packedEncoding : Nat := 0x2000000000000000000000000000000000003000000000000000000000000000000000003800000000000000000000000000000000001c00000000000000000000000000000000000e000000000000000000000000000000000007000000000000000000000000000000000003800000000000000000000000000000000021c00000000000000000000000000000000010e0000000000000000000000000000000002870000000000000000000000000000000001438000000000000000000000000000000000a1c00000000000000000000000000000000250e0000000000000000000000000000000012870000000000000000000000000000000029438000000000000000000000000000000034a1c00000000000000000000000000000003a50e00000000000000000000000000000001d28700000000000000000000000000000002e9438000000000000000000000000000000174a1c00000000000000000000000000000006003001800c00600300180000000000000005002801400a0050028014000000000000000480240120090048024012000000000000000440220110088044022011000000000000000420210108084042021010800000000000000410208104082041020810400000000000000408204102081040820410200000000000000404202101080840420210100000000000000402201100880440220110080000000000002401200900480240120090040000000000001400a005002801400a0050020000000000000c006003001800c00600300100000000000000c0180300600c018030060000000000000000a0140280500a01402805000000000000000090120240480901202404800000000000000088110220440881102204400000000000002084108210420841082104200000000000001082104208410821042084100000000000000881102204408811022044080000000000000480901202404809012024040000000000000280500a0140280500a014020000000000000180300600c0180300600c01000000000000160a4cb0526582932c1499600000000000001d0f6ae87b5743daba1ed5d0000000000000388df9c46fce237e711bf3880000000000001c46fce237e711bf388df9c4000000000000182932c149960a4cb05265820000000000002c149960a4cb0526582932c10000000000001fae33b0792a6845bf5c676000000000000030792a6845bf5c6760f254d00000000000000792a6845bf5c6760f254d0800000000000003c953422dfae33b0792a68400000000000001e4a9a116fd719d83c953420000000000003f5c6760f254d08b7eb8cec10000000000000241209048241209048241200000000000000120904824120904824120900000000000002090482412090482412090480000000000001209048241209048241209040000000000000904824120904824120904820000000000000482412090482412090482410000000000002318c6318c6318c6318c63180000000000001294a5294a5294a5294a52940000000000000a5294a5294a5294a5294a5200000000000006318c6318c6318c6318c631000000000000226bc4d789af135e26bc4d78000000000000135e26bc4d789af135e26bc400000000000009af135e26bc4d789af135e200000000000004d789af135e26bc4d789af100000000000025cb972e5cb972e5cb972e5c000000000000172e5cb972e5cb972e5cb9720000000000000b972e5cb972e5cb972e5cb9000000000000274e9d3a74e9d3a74e9d3a7400000000000013a74e9d3a74e9d3a74e9d3a0000000000000e9d3a74e9d3a74e9d3a74e9000000000000228a28a28a28a28a28a28a280000000000001145145145145145145145140000000000000a28a28a28a28a28a28a28a20000000000000514514514514514514514510000000000000000800080008000800080000000000000000000c000c000c000c000c0000000000000002000a000a000a000a000a0000000000000003000f000f000f000f000f0000000000000000800880088008800880088000000000000000c00cc00cc00cc00cc00cc000000000000002a00aa00aa00aa00aa00aa000000000000003f00ff00ff00ff00ff00ff0000000000000000808080808080808080808000000000000000c0c0c0c0c0c0c0c0c0c0c000000000000020a0a0a0a0a0a0a0a0a0a0a000000000000030f0f0f0f0f0f0f0f0f0f0f00000000000000888888888888888888888880000000000000ccccccccccccccccccccccc0000000000002aaaaaaaaaaaaaaaaaaaaaaa0000000000003fffffffffffffffffffffff

theorem prefixTable :
    CRTBarrel20.Packed20.residueTable 94 encodedRows 0 factors = true := by
  decide +kernel

private theorem quotientMasksCheck : ∀ i : Fin 20,
    let sites := paritySourcesTable.getD i.val []
    let q := CRTBarrel.Matrix.read encodedRows (74+i.val)
    let mix := sites.foldl (fun x j => x ^^^ CRTBarrel.Matrix.read encodedRows j) 0
    sites ≠ [] ∧ PeakNodup.nodupMask sites 0 = true ∧ (∀ j ∈ sites, j < 74) ∧
      q &&& (2^(74+i.val)-1) = 0 ∧ q ^^^ mix < 2^(i.val+1) := by
  decide +kernel

theorem quotientMasks : ∀ i : Fin 20,
    let sites := paritySourcesTable.getD i.val []
    let q := CRTBarrel.Matrix.read encodedRows (74+i.val)
    let mix := sites.foldl (fun x j => x ^^^ CRTBarrel.Matrix.read encodedRows j) 0
    sites ≠ [] ∧ sites.Nodup ∧ (∀ j ∈ sites, j < 74) ∧
      q &&& (2^(74+i.val)-1) = 0 ∧ q ^^^ mix < 2^(i.val+1) := by
  intro i
  have h := quotientMasksCheck i
  exact ⟨h.1, PeakNodup.nodup_of_mask _ h.2.1, h.2.2⟩

theorem basisShape : ∀ v ∈ pivotPlan.zipIdx,
    v.2 < 94 ∧ (v.1.1 < 94 → v.1.1 ≠ v.2) ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

theorem packedBasis :
    pivotPlan.zipIdx.reverse.foldl (quickStep 94) (identityWord CRTBarrel.Packed.width 94) =
      packedEncoding := by
  decide +kernel

theorem packedRows : ∀ j : Fin 94,
    digit CRTBarrel.Packed.width packedEncoding j.val = CRTBarrel.Matrix.read encodedRows j.val := by
  decide +kernel


open CRTResidueEarlyLogic
def field (mir : Bool) : Program := CRTBarrel20.components20 94 mir 0 factors
def logicalProgram (mir : Bool) : Program :=
  circuit 94 74 21 123 pivotPlan paritySourcesTable field mir
def bounds (mir : Bool) : CRTBarrel20.Count :=
  if mir then ⟨163, 42, 12758⟩ else ⟨183, 22, 12731⟩
end ECDSAAdd.Entrant.StairPacket.CRTResidueEarly165
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
namespace ECDSAAdd.Entrant.StairPacket.CRTResidueEarly165
open Arithmetic CRTBarrel CRTBarrel.Matrix CRTBarrel.Packed CRTResidueCorrection CRTResidueGroupedBasis CRTResidueEarlyLogic
private theorem encoded_size : encodedRows.size = 94 := rfl
private theorem packed_room : 94 ≤ CRTBarrel.Packed.width := by decide


section
attribute [local irreducible] CRTBarrel.Matrix.applyOps ops CRTBarrel.Matrix.units pivotPlan packedEncoding encodedRows
set_option maxHeartbeats 130000 in
private theorem coordinates_from
    (shape : CRTResidueGroupedBasis.Good 94 pivotPlan)
    (basis : pivotPlan.zipIdx.reverse.foldl (quickStep 94) (identityWord CRTBarrel.Packed.width 94) = packedEncoding)
    (rows : ∀ j : Fin 94, digit CRTBarrel.Packed.width packedEncoding j.val = CRTBarrel.Matrix.read encodedRows j.val) :
    CRTBarrel.Matrix.applyOps (ops 94 pivotPlan) (CRTBarrel.Matrix.units 94) = encodedRows :=
  @CRTResidueGroupedBasis.coordinates 94 pivotPlan shape encodedRows encoded_size packed_room packedEncoding basis rows
end


section
attribute [local irreducible] CRTBarrel.Matrix.applyOps ops CRTBarrel.Matrix.units pivotPlan packedEncoding encodedRows
set_option maxHeartbeats 130000 in
theorem coordinates : CRTBarrel.Matrix.applyOps (ops 94 pivotPlan) (CRTBarrel.Matrix.units 94) = encodedRows :=
  coordinates_from basisShape packedBasis packedRows
end

theorem parities : ∀ i : Fin 20, (paritySources paritySourcesTable i.val).Nodup ∧
    paritySources paritySourcesTable i.val ≠ [] ∧ ∀ q ∈ paritySources paritySourcesTable i.val, q < 74 := by
  intro i
  have h := quotientMasks i
  exact ⟨h.2.1,h.1,h.2.2.1⟩

private theorem tested : MaskOK 94 74 paritySourcesTable encodedRows := by
  intro i
  have h := quotientMasks i
  exact ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩



private theorem rowValue_agrees (x : Nat → Bool) (row dim : Nat) :
    CRTBarrel.rowValue x row dim = CRTBarrel20.rowValue x row dim := by
  induction dim with
  | zero => rfl
  | succ dim ih => simp only [CRTBarrel.rowValue, CRTBarrel20.rowValue, ih]

private theorem frame21 (rs : Rows) (x : Nat → Bool) (dim slot : Nat) (ph : Bool) :
    frameTagged 21 rs x dim slot ph = CRTBarrel20.frame20 rs x dim slot ph := by
  change State.mk ph (CRTBarrel.Matrix.basis rs x dim _) =
    State.mk ph (CRTBarrel20.Matrix20.basis rs x dim _)
  apply congrArg (State.mk ph)
  funext q
  unfold CRTBarrel.Matrix.basis CRTBarrel20.Matrix20.basis
  split
  · exact rowValue_agrees x _ dim
  · rfl

private theorem field_extent : CRTBarrel20.extent20 factors = 74 := by decide +kernel

private theorem field_allowed : ∀ pair ∈ factors, CRTBarrel20.UsedField20 pair.1 := by
  intro pair hp
  unfold CRTBarrel20.UsedField20
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

attribute [local irreducible] run CRTBarrel20.components20 CRTBarrel20.componentRows20 encodedRows in
set_option maxHeartbeats 180000 in
private theorem fields_run (slot : Fin 22) (dim : Nat) (fit : dim ≤ 94-(slot.val-1))
    (mir : Bool) (x : Nat → Bool) (phase : Bool) (tape : List Bool) :
    run (field mir) tape (frameTagged 21
      (windowRows (keepPrefix encodedRows 74) dim (entryShift mir slot.val)) x dim slot.val phase) =
    frameTagged 21
      (windowRows (keepPrefix encodedRows 74) dim (exitShift mir slot.val)) x dim slot.val phase := by
  let rs := windowRows (keepPrefix encodedRows 74) dim (entryShift mir slot.val)
  let dst := windowRows (keepPrefix encodedRows 74) dim (exitShift mir slot.val)
  let S (rows : Rows) := CRTBarrel20.frame20 rows x dim slot.val phase
  have size : rs.size = 94 := (windowRows_size ..).trans ((keepPrefix_size ..).trans encoded_size)
  have shortSlot : slot.val < 32 := Nat.lt_trans slot.isLt (by decide)
  have small : 0+CRTBarrel20.extent20 factors ≤ rs.size := by rw [size,field_extent]; decide
  have fieldName : field mir = CRTBarrel20.components20 rs.size mir 0 factors :=
    congrArg (fun n => CRTBarrel20.components20 n mir 0 factors) size.symm
  have mapped : run (CRTBarrel20.components20 rs.size mir 0 factors) tape (S rs) =
      S (CRTBarrel20.componentRows20 mir slot.val 0 factors rs) :=
    CRTBarrel20.frame_components20 rs mir 0 slot.val dim factors shortSlot small field_allowed x phase tape
  have result : CRTBarrel20.componentRows20 mir slot.val 0 factors rs = dst :=
    CRTBarrel20.Packed20.componentRows_keepPrefix 94 dim 74 slot mir encodedRows encoded_size
      (by decide) fit factors field_extent (by decide) prefixTable
  have atField : run (field mir) tape (S rs) =
      run (CRTBarrel20.components20 rs.size mir 0 factors) tape (S rs) :=
    congrArg (fun p => run p tape (S rs)) fieldName
  rw [frame21, frame21]
  exact atField.trans (mapped.trans (congrArg S result))

def liveDim (slot : Fin 22) : Nat := min 74 (94-(slot.val-1))

attribute [local irreducible] run CRTBarrel20.components20 CRTBarrel.Matrix.applyOps ops pivotPlan encodedRows in
set_option maxHeartbeats 180000 in
theorem logical_run (slot : Fin 22) (mir : Bool) (x : Nat → Bool) (phase : Bool) (tape : List Bool) :
    run (logicalProgram mir) tape
      (CRTBarrel20.frame20 (CRTBarrel20.plain20 94 (liveDim slot) (CRTBarrel20.entryShift mir slot.val))
        x (liveDim slot) slot.val phase) =
    CRTBarrel20.frame20 (CRTBarrel20.plain20 94 (liveDim slot) (CRTBarrel20.exitShift mir slot.val))
      x (liveDim slot) slot.val phase := by
  let dim := liveDim slot
  have inside : dim ≤ 74 := Nat.min_le_left ..
  have fits : dim ≤ 94-(slot.val-1) := Nat.min_le_right ..
  let inlet := frameTagged 21 (plain 94 dim (entryShift mir slot.val)) x dim slot.val phase
  let outlet := frameTagged 21 (plain 94 dim (exitShift mir slot.val)) x dim slot.val phase
  have typed : run (logicalProgram mir) tape inlet = outlet :=
    run_circuit 94 74 21 123 pivotPlan paritySourcesTable encodedRows encoded_size (by decide) (by decide)
      basisShape coordinates parities tested slot dim inside field x phase tape mir
      (fun b m => fields_run slot dim fits b x phase m)
  dsimp only [inlet, outlet] at typed
  rw [frame21, frame21] at typed
  exact typed
end ECDSAAdd.Entrant.StairPacket.CRTResidueEarly165
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
namespace ECDSAAdd.Entrant.StairPacket.CRTResidueEarly165
open Arithmetic Challenge CRTBarrel CRTBarrel.Placement CRTBarrel.Resources
open CRTResidueCorrection CRTResidueGroupedBasis CRTResidueEarlyLogic ECDSAAdd.RecordedQuantum

private def correctionCheck (mir : Bool) : Bool :=
  (correctionProgram 94 74 21 123 paritySourcesTable mir).all fun i =>
    physicalBit i && decide (∀ q ∈ i.wires, q < 125)

private theorem correction_checked (mir : Bool) : correctionCheck mir = true := by
  cases mir
  · simp only [correctionCheck, CRTResidueEarly45.m0_wires_lt]
    decide +kernel
  · simp only [correctionCheck, CRTResidueEarly45.m0_wires_lt]
    decide +kernel

private theorem correction_fits (mir : Bool) : Fits (· < 125)
    (correctionProgram 94 74 21 123 paritySourcesTable mir) := by
  intro i hi
  have ok := List.all_eq_true.mp (correction_checked mir) i hi
  simp only [Bool.and_eq_true] at ok
  obtain ⟨physical,cover⟩ := ok
  refine ⟨?_,of_decide_eq_true cover⟩
  cases i <;> simp_all [physicalBit,PhysicalInstr,ProperGate]

private theorem basis_fits : Fits (· < 125) (basisProgram 94 pivotPlan) := by
  apply fits_map
  intro pair hp
  obtain ⟨a,b⟩ := pair
  obtain ⟨ha,hb,separate⟩ := ops_bounds 94 pivotPlan basisShape (a,b) hp
  refine ⟨separate,?_⟩
  intro q hq
  simp only [Instr.wires,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> (unfold Wire at *; omega)

private theorem field_fits (mir : Bool) : Fits (· < 125) (field mir) :=
  CRTBarrel20.fitsComponents 94 mir 0 factors (by decide +kernel) field_allowed

theorem program_fits (mir : Bool) : Fits (· < 125) (logicalProgram mir) := by
  have b := basis_fits
  have r := fits_reverse b
  have c := correction_fits mir
  have f := field_fits mir
  cases mir
  · exact fits_append b (fits_append f (fits_append c r))
  · exact fits_append b (fits_append c (fits_append f r))
end ECDSAAdd.Entrant.StairPacket.CRTResidueEarly165
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
namespace ECDSAAdd.Entrant.StairPacket.CRTResidueEarly165
open CRTBarrel20 CRTResidueGroupedBasis CRTResidueCorrection CRTResidueEarlyLogic

private theorem correction_price (mir : Bool) :
    count (correctionProgram 94 74 21 123 paritySourcesTable mir) =
      (if mir then ⟨0, 20, 2154⟩ else ⟨20, 0, 2134⟩) := by
  cases mir <;> rw [correctionProgram_count] <;> decide +kernel

attribute [local irreducible] count in
theorem costs (mir : Bool) : count (logicalProgram mir) = bounds mir := by
  let P := basisProgram 94 pivotPlan
  let c := correctionProgram 94 74 21 123 paritySourcesTable
  have len : (ops 94 pivotPlan).length = 3144 := by decide +kernel
  have basisPrice : count P = ⟨0, 0, 3144⟩ :=
    (CRTBarrel20.residueBasisPrice 94 pivotPlan).1.trans
      (congrArg (fun y => (⟨0, 0, y⟩ : CRTBarrel20.Count)) len)
  have basisRevPrice : count P.reverse = ⟨0, 0, 3144⟩ :=
    (CRTBarrel20.residueBasisPrice 94 pivotPlan).2.trans
      (congrArg (fun y => (⟨0, 0, y⟩ : CRTBarrel20.Count)) len)
  have fieldPrice : count (field mir) = partsPrice20 mir factors :=
    CRTBarrel20.residueFieldPrice 94 mir factors field_allowed
  cases mir
  · change count (P ++ (field false ++ (c false ++ P.reverse))) = _
    rw [count_append, count_append, count_append, basisPrice, basisRevPrice, fieldPrice, correction_price]
    decide +kernel
  · change count (P ++ (c true ++ (field true ++ P.reverse))) = _
    rw [count_append, count_append, count_append, basisPrice, basisRevPrice, fieldPrice, correction_price]
    decide +kernel

open Shadow20
theorem width_at_start : liveW20 165 = 94 := by decide +kernel
end ECDSAAdd.Entrant.StairPacket.CRTResidueEarly165
end


section
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20

open Matrix20

private theorem clip_twice (dim k value : Nat) :
    clipShift dim 0 (clipShift dim k value) = clipShift dim k value := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [clipShift,Nat.testBit_shiftRight,Nat.zero_add,Nat.testBit_and]
  cases (2^dim-1).testBit i <;> simp

/-- Apply the checked prototype prefix to split coordinates. The high rows use
shift zero in both directions and are preserved by the scalar. -/
theorem componentRows_split (n D dim : Nat) (slot : Fin 22) (mir : Bool)
    (rs input output : Rows) (size : rs.size = n) (inputSize : input.size = n) (outputSize : output.size = n)
    (high : n ≤ 135) (fit : dim ≤ n-(slot.val-1)) (bound : D ≤ n)
    (parts : List (Nat × Nat)) (extent_eq : extent20 parts = D)
    (table : residueTable n rs 0 parts = true)
    (inputSpec : ∀ q < n, read input q = clipShift dim (if q < D then entryShift mir slot.val else 0) (read rs q))
    (outputSpec : ∀ q < n, read output q = clipShift dim (if q < D then exitShift mir slot.val else 0) (read rs q)) :
    componentRows20 mir slot.val 0 parts input = output := by
  let src := residueWord input dim 0
  let originalSrc := residueWord rs dim (entryShift mir slot.val)
  let originalDst := residueWord rs dim (exitShift mir slot.val)
  have room : dim ≤ width := by unfold width; omega
  have matched : Matches src input := by
    intro q hq
    have inside : q < n := inputSize ▸ hq
    change read input q = digit width (residueWord input dim 0) q
    rw [residue_word_digit input dim 0 q room hq,inputSpec q inside,clip_twice]
  have front (q : Nat) (low : q < D) : digit width src q = digit width originalSrc q := by
    have inside : q < n := lt_of_lt_of_le low bound
    have old := residue_word_digit rs dim (entryShift mir slot.val) q room (size.symm ▸ inside)
    have current := matched q (inputSize.symm ▸ inside)
    rw [inputSpec q inside,if_pos low] at current
    exact current.symm.trans old.symm
  have align (ps : List (Nat × Nat)) (off : Nat) (endp : off + extent20 ps ≤ D)
      (old : PrefixAligned dim slot.val mir originalSrc originalDst off ps) :
      PrefixAligned dim slot.val mir src originalDst off ps := by
    induction ps generalizing off with
    | nil => exact True.intro
    | cons pair tail ih =>
      obtain ⟨p,m⟩ := pair
      change off+(fieldDegree p*m+extent20 tail) ≤ D at endp
      obtain ⟨use,readIn,readOut,more⟩ := old
      refine ⟨use,?_,readOut,ih (off+fieldDegree p*m) (by omega) more⟩
      intro j hj
      exact (front (off+j) (by omega)).trans (readIn j hj)
  have original : PrefixAligned dim slot.val mir originalSrc originalDst 0 parts :=
    residue_table_aligned n dim slot mir rs size high fit parts 0 (by rw [Nat.zero_add,extent_eq]; exact bound) table
  have aligned := align parts 0
    (by simpa only [Nat.zero_add,extent_eq] using (Nat.le_refl D)) original
  let actual := componentRows20 mir slot.val 0 parts input
  have actualSize : actual.size = n := (componentRows20_size ..).trans inputSize
  have agree : Matches (componentWord20 n mir slot.val 0 parts src) actual :=
    components20_match n src 0 slot.val mir parts input inputSize
      (by rw [Nat.zero_add,extent_eq]; exact bound) matched
  change actual = output
  apply Array.ext (actualSize.trans outputSize.symm)
  intro q ha ho
  have inside : q < n := actualSize ▸ ha
  have readEq : read actual q = read output q := by
    rw [agree q ha,prefix_action n dim slot mir src originalDst parts aligned q,extent_eq,outputSpec q inside]
    by_cases low : q < D
    · simp only [if_pos low]
      exact residue_word_digit rs dim (exitShift mir slot.val) q room (size.symm ▸ inside)
    · simp only [if_neg low]
      rw [← matched q (inputSize.symm ▸ inside),inputSpec q inside,if_neg low]
  simpa only [Matrix20.read,Array.getElem?_eq_getElem ha,Array.getElem?_eq_getElem ho,Option.getD_some] using readEq

end ECDSAAdd.Entrant.StairPacket.CRTBarrel20.Packed20


namespace ECDSAAdd.Entrant.StairPacket.CRTBarrel20
open ECDSAAdd.RecordedQuantum

theorem lateResidueFits {bound : Nat} {program : Program}
    (checked : (program.all fun i =>
      CRTBarrel.Placement.physicalBit i && decide (∀ q ∈ i.wires, q < bound)) = true) :
    Fits (· < bound) program := by
  intro i hi
  have ok := List.all_eq_true.mp checked i hi
  simp only [Bool.and_eq_true] at ok
  obtain ⟨physical, cover⟩ := ok
  refine ⟨?_, of_decide_eq_true cover⟩
  cases i <;> simp_all [CRTBarrel.Placement.physicalBit, PhysicalInstr, ProperGate]

end ECDSAAdd.Entrant.StairPacket.CRTBarrel20
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.StairPacket.TwoLevel20

open ECDSAAdd CRTBarrel20 CRTBarrel20.Matrix20 CRTBarrel20.Packed20 CRTResidueEarlyLogic

theorem coherentStep_count20 (tags taps : List Wire) (a b target : Wire) :
    count (coherentStep tags taps a b target) = ⟨1, 0, 2 * (tags.length + taps.length) + 1⟩ := by
  unfold coherentStep
  rw [count_append, count_append]
  unfold coherentPrep
  rw [List.reverse_append, count_append, count_append]
  have h1 : count (tags.map (fun w => Instr.CX w a)) = ⟨0, 0, tags.length⟩ :=
    count_map_cx id (fun _ => a) tags
  have h2 : count (taps.map (fun w => Instr.CX w b)) = ⟨0, 0, taps.length⟩ :=
    count_map_cx id (fun _ => b) taps
  have h1r : count (tags.map (fun w => Instr.CX w a)).reverse = ⟨0, 0, tags.length⟩ :=
    count_map_cx_rev id (fun _ => a) tags
  have h2r : count (taps.map (fun w => Instr.CX w b)).reverse = ⟨0, 0, taps.length⟩ :=
    count_map_cx_rev id (fun _ => b) taps
  have h3 : count [Instr.CCX a b target] = ⟨1, 0, 1⟩ := rfl
  rw [h1, h2, h1r, h2r, h3]
  simp only [cadd]
  congr 1; omega

private theorem count20_flatMap_carry (n D1 kmax scratch : Nat) (masks : List Nat) (xs : List Nat) :
    count (xs.flatMap (carryStep n D1 kmax scratch masks)) =
      ⟨xs.length, 0, (xs.map fun i => 2 * ((kmax - i) + (carryTaps D1 masks i).tail.length) + 1).sum⟩ := by
  induction xs with
  | nil => rfl
  | cons i tail ih =>
    rw [List.flatMap_cons, count_append, ih]
    unfold carryStep
    rw [coherentStep_count20]
    have htag : (carryTags n kmax i).length = kmax - i := List.length_range'
    rw [htag]
    simp only [cadd, List.length_cons, List.map_cons, List.sum_cons]
    congr 1 <;> omega

theorem carryProgram_count20 (n D1 kmax scratch : Nat) (masks : List Nat) (mir : Bool) :
    count (carryProgram n D1 kmax scratch masks mir) =
      ⟨kmax, 0, carrySlotsCalc D1 kmax masks⟩ := by
  unfold carryProgram carryOrder carrySlotsCalc
  rw [count20_flatMap_carry]
  cases mir
  · simp [List.length_range]
  · simp [List.length_reverse, List.length_range, List.map_reverse]

theorem fits_of_placement {bound : Nat} {p : Program} (h : CRTBarrel.Placement.Fits (· < bound) p) :
    CRTBarrel20.Fits (· < bound) p := h

theorem applyOps20_eq (ops : List (Wire × Wire)) (r : Array Nat) :
    CRTBarrel20.Matrix20.applyOps ops r = CRTBarrel.Matrix.applyOps ops r := by
  induction ops generalizing r with
  | nil => rfl
  | cons op tail ih => exact ih _

theorem units20_eq (n : Nat) : CRTBarrel20.Matrix20.units n = CRTBarrel.Matrix.units n := rfl

private theorem xorAt20_agree (u v : BasisState) (xs : List Wire)
    (h : ∀ q ∈ xs, u q = v q) : CRTBarrel20.xorAt u xs = CRTBarrel20.xorAt v xs := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    rw [CRTBarrel20.xorAt, CRTBarrel20.xorAt, h q (by simp), ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

private theorem toggles_proper20 (xs : List Wire) (q : Wire) (fresh : q ∉ xs) :
    ProperProgram (xs.map (fun p => Instr.CX p q)) := by
  intro i hi
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
  exact fun eq => fresh (eq ▸ hp)

private def prepared20 (tags taps : List Wire) (a b : Wire) (bits : BasisState) : BasisState :=
  writeBit (writeBit bits a (bits a ^^ CRTBarrel20.xorAt bits tags)) b (bits b ^^ CRTBarrel20.xorAt bits taps)

private theorem prep_run20 (tags taps : List Wire) (a b : Wire)
    (ab : a ≠ b) (atags : a ∉ tags) (btaps : b ∉ taps) (ataps : a ∉ taps)
    (s : State) (m : List Bool) :
    run (coherentPrep tags taps a b) m s = ⟨s.phase, prepared20 tags taps a b s.basis⟩ := by
  cases s with
  | mk ph bits =>
    change run (CRTBarrel20.toggles tags a ++ CRTBarrel20.toggles taps b) m ⟨ph, bits⟩ = _
    rw [run_append, CRTBarrel20.run_toggles _ _ atags, CRTBarrel20.run_toggles _ _ btaps]
    have keep : CRTBarrel20.xorAt (writeBit bits a (bits a ^^ CRTBarrel20.xorAt bits tags)) taps =
        CRTBarrel20.xorAt bits taps :=
      xorAt20_agree _ _ _ (fun q hq => by
        have ne : q ≠ a := fun e => ataps (e ▸ hq)
        simp [writeBit, Function.update_of_ne ne])
    have pivotKeep : writeBit bits a (bits a ^^ CRTBarrel20.xorAt bits tags) b = bits b := by
      simp [writeBit, Function.update_of_ne ab.symm]
    simp only [prepared20, pivotKeep, keep]

theorem coherent_run20 (tags taps : List Wire) (a b target : Wire)
    (ab : a ≠ b) (ta : target ≠ a) (tb : target ≠ b)
    (atags : a ∉ tags) (btaps : b ∉ taps) (ataps : a ∉ taps)
    (ttags : target ∉ tags) (ttaps : target ∉ taps) (s : State) (m : List Bool) :
    run (coherentStep tags taps a b target) m s =
      ⟨s.phase, writeBit s.basis target
        (s.basis target ^^ ((s.basis a ^^ CRTBarrel20.xorAt s.basis tags) &&
          (s.basis b ^^ CRTBarrel20.xorAt s.basis taps)))⟩ := by
  let selector := s.basis a ^^ CRTBarrel20.xorAt s.basis tags
  let parity := s.basis b ^^ CRTBarrel20.xorAt s.basis taps
  let value := s.basis target ^^ (selector && parity)
  let next : State := ⟨s.phase, writeBit s.basis target value⟩
  let ready : State := ⟨s.phase, prepared20 tags taps a b s.basis⟩
  let toggled : State := ⟨s.phase, writeBit ready.basis target value⟩
  have first (tape : List Bool) : run (coherentPrep tags taps a b) tape s = ready :=
    prep_run20 tags taps a b ab atags btaps ataps s tape
  have middle (tape : List Bool) : run [Instr.CCX a b target] tape ready = toggled := by
    have ha : ready.basis a = selector := by
      simp only [ready, prepared20, writeBit, Function.update_of_ne ab, Function.update_self, selector]
    have hb : ready.basis b = parity := by
      simp only [ready, prepared20, writeBit, Function.update_self, parity]
    have ht : ready.basis target = s.basis target := by
      simp only [ready, prepared20, writeBit, Function.update_of_ne ta, Function.update_of_ne tb]
    change (⟨ready.phase, writeBit ready.basis target
      (ready.basis target ^^ (ready.basis a && ready.basis b))⟩ : State) = toggled
    rw [ha, hb, ht]
  have move : run (coherentPrep tags taps a b) [] next = toggled := by
    rw [prep_run20 tags taps a b ab atags btaps ataps]
    have same (xs : List Wire) (h : target ∉ xs) :
        CRTBarrel20.xorAt next.basis xs = CRTBarrel20.xorAt s.basis xs := by
      apply xorAt20_agree
      intro q hq
      have ne : q ≠ target := fun e => h (e ▸ hq)
      simp [next, writeBit, Function.update_of_ne ne]
    rw [show next.phase = s.phase from rfl]
    apply congrArg (State.mk s.phase)
    unfold prepared20
    rw [same tags ttags, same taps ttaps,
      show next.basis a = s.basis a by simp [next, writeBit, Function.update_of_ne ta.symm],
      show next.basis b = s.basis b by simp [next, writeBit, Function.update_of_ne tb.symm]]
    change Function.update (Function.update (Function.update s.basis target value) a selector) b parity =
      Function.update (Function.update (Function.update s.basis a selector) b parity) target value
    have firstSwap : Function.update (Function.update s.basis target value) a selector =
        Function.update (Function.update s.basis a selector) target value :=
      Function.update_comm ta value selector s.basis
    have secondSwap :
        Function.update (Function.update (Function.update s.basis a selector) target value) b parity =
          Function.update (Function.update (Function.update s.basis a selector) b parity) target value :=
      Function.update_comm tb value parity (Function.update s.basis a selector)
    exact (congrArg (fun bits : BasisState => Function.update bits b parity) firstSwap).trans secondSwap
  have proper : ProperProgram (coherentPrep tags taps a b) :=
    (properProgram_append _ _).mpr ⟨toggles_proper20 _ _ atags, toggles_proper20 _ _ btaps⟩
  have undo (tape : List Bool) : run (coherentPrep tags taps a b).reverse tape toggled = next := by
    rw [← move]
    exact run_reverse_proper _ proper next [] tape
  change run (coherentStep tags taps a b target) m s = next
  rw [coherentStep, run_append, run_append, first, middle, undo]

private theorem xorAt_range'_flags20 (n slot : Nat) (hslot : slot ≤ 21)
    (start len : Nat) (hstart : n < start) :
    CRTBarrel20.xorAt (CRTBarrel20.flags20 n slot) (List.range' start len) =
      decide (1 ≤ slot ∧ start ≤ n + (slot - 1) ∧ n + (slot - 1) < start + len) := by
  induction len generalizing start with
  | zero =>
    simp [List.range', CRTBarrel20.xorAt]
  | succ len ih =>
    rw [List.range'_succ, CRTBarrel20.xorAt, ih (start + 1) (by omega)]
    by_cases h1 : 1 ≤ slot ∧ n + (slot - 1) = start
    · have hfl : CRTBarrel20.flags20 n slot start = true := by
        unfold CRTBarrel20.flags20; exact decide_eq_true ⟨by omega, by omega, by omega⟩
      have hrh1 : decide (1 ≤ slot ∧ start + 1 ≤ n + (slot - 1) ∧ n + (slot - 1) < start + 1 + len) = false :=
        decide_eq_false (by omega)
      have hrh2 : decide (1 ≤ slot ∧ start ≤ n + (slot - 1) ∧ n + (slot - 1) < start + (len + 1)) = true :=
        decide_eq_true (by omega)
      rw [hfl, hrh1, hrh2]; rfl
    · have hfl : CRTBarrel20.flags20 n slot start = false := by
        unfold CRTBarrel20.flags20; exact decide_eq_false (by omega)
      have hiff : (1 ≤ slot ∧ start + 1 ≤ n + (slot - 1) ∧ n + (slot - 1) < start + 1 + len) ↔
          (1 ≤ slot ∧ start ≤ n + (slot - 1) ∧ n + (slot - 1) < start + (len + 1)) := by omega
      rw [hfl, Bool.false_xor]
      exact decide_eq_decide.mpr hiff

private theorem carryTags_xor20 (n : Nat) (slot : Fin 22) (i : Nat) (hi : i < 20) :
    CRTBarrel20.xorAt (CRTBarrel20.flags20 n slot.val) (carryTags n 20 i) = decide (i < slot.val - 1) := by
  unfold carryTags
  rw [xorAt_range'_flags20 n slot.val (Nat.le_of_lt_succ slot.isLt) (n + 1 + i) (20 - i) (by omega)]
  have hiff : (1 ≤ slot.val ∧ n + 1 + i ≤ n + (slot.val - 1) ∧ n + (slot.val - 1) < n + 1 + i + (20 - i)) ↔
      (i < slot.val - 1) := by omega
  exact decide_eq_decide.mpr hiff

private theorem rowValue20_two_pow (y : Nat → Bool) (r d : Nat) :
    CRTBarrel20.rowValue y (2 ^ r) d = if r < d then y r else false := by
  induction d with
  | zero => simp [CRTBarrel20.rowValue]
  | succ d ih =>
    rw [CRTBarrel20.rowValue, ih, Nat.testBit_two_pow]
    by_cases hlt : r < d
    · simp [hlt, Nat.lt_succ_of_lt hlt, Nat.ne_of_lt hlt]
    · by_cases heq : r = d
      · subst heq; simp
      · simp [hlt, show ¬ r < d + 1 by omega, heq]

private theorem clipShift20_two_pow (d k q : Nat) :
    CRTBarrel20.clipShift d k (2 ^ q) = if k ≤ q ∧ q - k < d then 2 ^ (q - k) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [CRTBarrel20.clipShift, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  by_cases hcond : k ≤ q ∧ q - k < d
  · rw [if_pos hcond, Nat.testBit_two_pow]
    by_cases hj : q - k = j
    · subst hj
      have hqk : q = k + (q - k) := (Nat.add_sub_cancel' hcond.1).symm
      rw [← hqk]; simp [hcond.2]
    · simp [show q ≠ k + j by omega, hj]
  · rw [if_neg hcond, Nat.zero_testBit]
    by_cases hjd : j < d
    · simp [hjd, show q ≠ k + j by omega]
    · simp [hjd]

private theorem rowValue_plain20 (m d k q : Nat) (y : Nat → Bool) (hq : q < m) :
    CRTBarrel20.rowValue y (Matrix20.read (CRTBarrel20.plain20 m d k) q) d =
      if k ≤ q ∧ q - k < d then y (q - k) else false := by
  have hr : Matrix20.read (CRTBarrel20.plain20 m d k) q = CRTBarrel20.clipShift d k (2 ^ q) := by
    simp [CRTBarrel20.plain20, Matrix20.read, Matrix20.units, hq]
  rw [hr, clipShift20_two_pow]
  split_ifs with h
  · rw [rowValue20_two_pow, if_pos h.2]
  · exact CRTBarrel20.rowValue_zero y d

private theorem selected_lt (D m q : Nat) (hq : q ∈ CRTBarrel.selected D m) : q < D := by
  unfold CRTBarrel.selected at hq
  exact List.mem_range.mp (List.mem_filter.mp hq).1

private theorem selected_nodup (D m : Nat) : (CRTBarrel.selected D m).Nodup :=
  List.Nodup.filter _ List.nodup_range

private theorem headD_not_mem_tail (xs : List Nat) (hnd : xs.Nodup) (hne : xs ≠ []) :
    xs.headD 0 ∉ xs.tail := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons _ _ => exact (List.nodup_cons.mp hnd).1

private theorem cons_headD_tail (xs : List Nat) (hne : xs ≠ []) :
    xs = xs.headD 0 :: xs.tail := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons _ _ => rfl

private theorem mem_tail_of_mem (xs : List Nat) (q : Nat) (hq : q ∈ xs.tail) : q ∈ xs := by
  cases xs with
  | nil => cases hq
  | cons _ _ => exact List.mem_cons_of_mem _ hq

private theorem headD_mem (xs : List Nat) (hne : xs ≠ []) : xs.headD 0 ∈ xs := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons _ _ => exact List.mem_cons_self

/-- Generic 2-level hierarchical CRT barrel semantic theorem for 20-shift (kmax = 20, Fin 22).
    Works identically for all Early (185..245) and Late (265..325) windows. -/
theorem run_twoLevel
    (n D1 : Nat) (hn : n ≤ 135) (hD1n : D1 + 20 ≤ n)
    (outerRows : Rows) (hsz : outerRows.size = n)
    (factors1 : List (Nat × Nat)) (hExt : extent20 factors1 = D1)
    (hUsed : ∀ pair ∈ factors1, CRTBarrel20.UsedField20 pair.1)
    (hTab : residueTable n outerRows 0 factors1 = true)
    (outerOps : List (Wire × Wire))
    (hCoord : applyOps outerOps (units n) = outerRows)
    (hBounds : ∀ p ∈ outerOps, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2)
    (masks parityRows : List Nat)
    (dimFn : Fin 22 → Nat)
    (hDim : ∀ slot : Fin 22, D1 ≤ dimFn slot ∧ dimFn slot ≤ n - (slot.val - 1))
    (hTapsNe : ∀ i : Fin 20, carryTaps D1 masks i.val ≠ [])
    (hParity : ∀ i : Fin 20,
      (carryTaps D1 masks i.val).foldr (fun q z => Matrix20.read outerRows q ^^^ z) 0 =
        parityRows.getD i.val 0)
    (hQuotZero : ∀ (slot : Fin 22) (i : Fin (n - D1)),
      dimFn slot - D1 ≤ i.val →
        CRTBarrel20.clipShift (dimFn slot) 0 (Matrix20.read outerRows (D1 + i.val)) = 0)
    (hQuotCarry : ∀ (slot : Fin 22) (i : Fin 20),
      CRTBarrel20.clipShift (dimFn slot) (slot.val - 1) (Matrix20.read outerRows (D1 + i.val)) =
        (if slot.val - 1 ≤ i.val then
          CRTBarrel20.clipShift (dimFn slot) 0 (Matrix20.read outerRows (D1 + (i.val - (slot.val - 1))))
        else 0) ^^^
        (if i.val < slot.val - 1 then
          CRTBarrel20.clipShift (dimFn slot) (slot.val - 1) (parityRows.getD i.val 0)
        else 0))
    (hQuotHigh : ∀ (slot : Fin 22) (i : Fin (n - D1 - 20)),
      CRTBarrel20.clipShift (dimFn slot) (slot.val - 1) (Matrix20.read outerRows (D1 + 20 + i.val)) =
        CRTBarrel20.clipShift (dimFn slot) 0 (Matrix20.read outerRows (D1 + (20 + i.val - (slot.val - 1)))))
    (inner : Bool → Program)
    (hInnerScope : ∀ mir, wires (inner mir) ⊆ Finset.range (n - D1 + 31))
    (hInnerRun : ∀ (slot : Fin 22) (mir : Bool) (y : Nat → Bool) (ph : Bool) (t : List Bool),
      run (inner mir) t
        (CRTBarrel20.frame20 (CRTBarrel20.plain20 (n - D1) (dimFn slot - D1) (CRTBarrel20.entryShift mir slot.val))
          y (dimFn slot - D1) slot.val ph) =
      CRTBarrel20.frame20 (CRTBarrel20.plain20 (n - D1) (dimFn slot - D1) (CRTBarrel20.exitShift mir slot.val))
          y (dimFn slot - D1) slot.val ph)
    (slot : Fin 22) (mir : Bool) (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    run (cnotProgram outerOps ++
          (twoLevelMiddle D1 (fun b => CRTBarrel20.components20 n b 0 factors1) inner
            (carryProgram n D1 20 (n + 29) masks) mir ++ (cnotProgram outerOps).reverse)) t
      (CRTBarrel20.frame20 (CRTBarrel20.plain20 n (dimFn slot) (CRTBarrel20.entryShift mir slot.val))
        x (dimFn slot) slot.val ph) =
    CRTBarrel20.frame20 (CRTBarrel20.plain20 n (dimFn slot) (CRTBarrel20.exitShift mir slot.val))
      x (dimFn slot) slot.val ph := by
  let dim := dimFn slot
  let sh := slot.val - 1
  have hD1dim : D1 ≤ dim := (hDim slot).1
  have hdimfit : dim ≤ n - sh := (hDim slot).2
  let coded (k : Nat) : Rows := outerRows.map (CRTBarrel20.clipShift dim k)
  let scalarFrame : Rows :=
    Array.ofFn (fun q : Fin n => CRTBarrel20.clipShift dim (if q.val < D1 then sh else 0) (Matrix20.read outerRows q.val))
  let raised (i : Nat) : Nat :=
    if sh ≤ i then CRTBarrel20.clipShift dim 0 (Matrix20.read outerRows (D1 + (i - sh))) else 0
  let layer (done : Nat) : Rows :=
    Array.ofFn (fun q : Fin n =>
      if q.val < D1 ∨ q.val - D1 < done then CRTBarrel20.clipShift dim sh (Matrix20.read outerRows q.val)
      else raised (q.val - D1))
  have coded_sz (k : Nat) : (coded k).size = n := by simp [coded, hsz]
  have scalar_sz : scalarFrame.size = n := by simp [scalarFrame]
  have layer_sz (done : Nat) : (layer done).size = n := by simp [layer]
  have coded_rd (k q : Nat) (hq : q < n) : Matrix20.read (coded k) q = CRTBarrel20.clipShift dim k (Matrix20.read outerRows q) := by
    simp [coded, Matrix20.read, hsz, hq]
  have scalar_rd (q : Nat) (hq : q < n) :
      Matrix20.read scalarFrame q = CRTBarrel20.clipShift dim (if q < D1 then sh else 0) (Matrix20.read outerRows q) := by
    simp [scalarFrame, Matrix20.read, hq]
  have layer_rd (done q : Nat) (hq : q < n) :
      Matrix20.read (layer done) q =
        if q < D1 ∨ q - D1 < done then CRTBarrel20.clipShift dim sh (Matrix20.read outerRows q)
        else raised (q - D1) := by
    simp [layer, Matrix20.read, hq]
  -- 1. Outer basis encode/decode
  have encode (k : Nat) (m : List Bool) :
      run (cnotProgram outerOps) m (CRTBarrel20.frame20 (CRTBarrel20.plain20 n dim k) x dim slot.val ph) =
        CRTBarrel20.frame20 (coded k) x dim slot.val ph := by
    have mapped : applyOps outerOps (CRTBarrel20.plain20 n dim k) = coded k := by
      rw [CRTBarrel20.plain20, apply_map outerOps (CRTBarrel20.clipShift dim k) (clip_zero dim k) (clip_xor dim k) (units n),
        hCoord]
    have step := run_ops outerOps (CRTBarrel20.plain20 n dim k) x dim (CRTBarrel20.flags20 n slot.val) ph m
      (fun p hp => by simpa only [plain20_size] using ⟨(hBounds p hp).1, (hBounds p hp).2.1⟩)
    rw [mapped] at step
    simpa only [CRTBarrel20.frame20, plain20_size, coded_sz] using step
  have decode (k : Nat) (m : List Bool) :
      run (cnotProgram outerOps).reverse m (CRTBarrel20.frame20 (coded k) x dim slot.val ph) =
        CRTBarrel20.frame20 (CRTBarrel20.plain20 n dim k) x dim slot.val ph := by
    have step := reverse_cnots outerOps (fun p hp => (hBounds p hp).2.2)
      (CRTBarrel20.frame20 (CRTBarrel20.plain20 n dim k) x dim slot.val ph) [] m
    rw [show cnotProgram outerOps.reverse = (cnotProgram outerOps).reverse from List.map_reverse,
      encode k []] at step
    exact step
  -- 2. Outer CRT field step
  have scalar_step (b : Bool) (m : List Bool) :
      run (CRTBarrel20.components20 n b 0 factors1) m
        (CRTBarrel20.frame20 (if b then scalarFrame else coded 0) x dim slot.val ph) =
      CRTBarrel20.frame20 (if b then coded 0 else scalarFrame) x dim slot.val ph := by
    let inp := if b then scalarFrame else coded 0
    let outp := if b then coded 0 else scalarFrame
    have hin : inp.size = n := by cases b <;> simp [inp, scalar_sz, coded_sz]
    have hout : outp.size = n := by cases b <;> simp [outp, scalar_sz, coded_sz]
    have hcomp := CRTBarrel20.frame_components20 inp b 0 slot.val dim factors1
      (Nat.lt_trans slot.isLt (by decide)) (by rw [hin, Nat.zero_add, hExt]; omega) hUsed x ph m
    rw [hin] at hcomp
    have hrows : CRTBarrel20.componentRows20 b slot.val 0 factors1 inp = outp := by
      apply componentRows_split n D1 dim slot b outerRows inp outp hsz hin hout hn hdimfit (by omega)
        factors1 hExt hTab
      · intro q hq; cases b
        · simpa [inp, CRTBarrel20.entryShift] using coded_rd 0 q hq
        · simpa [inp, CRTBarrel20.entryShift, sh] using scalar_rd q hq
      · intro q hq; cases b
        · simpa [outp, CRTBarrel20.exitShift, sh] using scalar_rd q hq
        · simpa [outp, CRTBarrel20.exitShift] using coded_rd 0 q hq
    exact hcomp.trans (congrArg (fun r => CRTBarrel20.frame20 r x dim slot.val ph) hrows)
  -- 3. Inner renamed barrel step
  have inner_step (b : Bool) (m : List Bool) :
      run (renameProgram (· + D1) (inner b)) m
        (CRTBarrel20.frame20 (if b then layer 0 else scalarFrame) x dim slot.val ph) =
      CRTBarrel20.frame20 (if b then scalarFrame else layer 0) x dim slot.val ph := by
    let qBits (j : Nat) : Bool :=
      CRTBarrel20.rowValue x (CRTBarrel20.clipShift dim 0 (Matrix20.read outerRows (D1 + j))) dim
    let pool : Finset Wire := Finset.range (n - D1 + 31)
    have hinj : ∀ a ∈ pool, ∀ c ∈ pool, a + D1 = c + D1 → a = c :=
      fun _ _ _ _ h => Nat.add_right_cancel h
    let tIn := CRTBarrel20.frame20 (CRTBarrel20.plain20 (n - D1) (dim - D1) (CRTBarrel20.entryShift b slot.val))
      qBits (dim - D1) slot.val ph
    let tOut := CRTBarrel20.frame20 (CRTBarrel20.plain20 (n - D1) (dim - D1) (CRTBarrel20.exitShift b slot.val))
      qBits (dim - D1) slot.val ph
    let sIn := CRTBarrel20.frame20 (if b then layer 0 else scalarFrame) x dim slot.val ph
    let sOut := CRTBarrel20.frame20 (if b then scalarFrame else layer 0) x dim slot.val ph
    have hFlagsEq (q : Nat) (hq : n - D1 ≤ q) :
        CRTBarrel20.flags20 (n - D1) slot.val q = CRTBarrel20.flags20 n slot.val (q + D1) := by
      unfold CRTBarrel20.flags20
      have h1 : (n - D1 ≤ q ∧ q < n - D1 + 21 ∧ slot.val = q - (n - D1) + 1) ↔
          (n ≤ q + D1 ∧ q + D1 < n + 21 ∧ slot.val = (q + D1) - n + 1) := by omega
      exact decide_eq_decide.mpr h1
    have hMatch0 (q : Nat) (_hq : q ∈ pool) :
        (CRTBarrel20.frame20 (CRTBarrel20.plain20 (n - D1) (dim - D1) 0) qBits (dim - D1) slot.val ph).basis q =
          (CRTBarrel20.frame20 scalarFrame x dim slot.val ph).basis (q + D1) := by
      by_cases hqm : q < n - D1
      · have hqn : q + D1 < n := by omega
        have hnot : ¬ (q + D1 < D1) := by omega
        simp only [CRTBarrel20.frame20, Matrix20.basis, plain20_size, scalar_sz, if_pos hqm, if_pos hqn,
          scalar_rd (q + D1) hqn, if_neg hnot, rowValue_plain20 (n - D1) (dim - D1) 0 q qBits hqm,
          Nat.zero_le, true_and, Nat.sub_zero]
        by_cases hqd : q < dim - D1
        · rw [if_pos hqd, Nat.add_comm q D1]
        · rw [if_neg hqd, Nat.add_comm q D1, hQuotZero slot ⟨q, hqm⟩ (Nat.le_of_not_lt hqd),
            CRTBarrel20.rowValue_zero]
      · have hqn : ¬ (q + D1 < n) := by omega
        simp only [CRTBarrel20.frame20, Matrix20.basis, plain20_size, scalar_sz, if_neg hqm, if_neg hqn]
        exact hFlagsEq q (Nat.le_of_not_lt hqm)
    have hMatchSh (q : Nat) (_hq : q ∈ pool) :
        (CRTBarrel20.frame20 (CRTBarrel20.plain20 (n - D1) (dim - D1) sh) qBits (dim - D1) slot.val ph).basis q =
          (CRTBarrel20.frame20 (layer 0) x dim slot.val ph).basis (q + D1) := by
      by_cases hqm : q < n - D1
      · have hqn : q + D1 < n := by omega
        have hnot : ¬ (q + D1 < D1 ∨ q + D1 - D1 < 0) := by omega
        simp only [CRTBarrel20.frame20, Matrix20.basis, plain20_size, layer_sz, if_pos hqm, if_pos hqn,
          layer_rd 0 (q + D1) hqn, if_neg hnot,
          rowValue_plain20 (n - D1) (dim - D1) sh q qBits hqm]
        rw [Nat.add_sub_cancel]
        by_cases hshq : sh ≤ q
        · by_cases hqd : q - sh < dim - D1
          · simp [hshq, hqd, raised, qBits]
          · have hlt : q - sh < n - D1 := by omega
            simp only [hshq, hqd, and_false, if_false, raised, if_pos hshq]
            rw [hQuotZero slot ⟨q - sh, hlt⟩ (Nat.le_of_not_lt hqd), CRTBarrel20.rowValue_zero]
        · simp [hshq, raised, CRTBarrel20.rowValue_zero]
      · have hqn : ¬ (q + D1 < n) := by omega
        simp only [CRTBarrel20.frame20, Matrix20.basis, plain20_size, layer_sz, if_neg hqm, if_neg hqn]
        exact hFlagsEq q (Nat.le_of_not_lt hqm)
    have hAgreeIn : ∀ q ∈ pool, tIn.basis q = sIn.basis (q + D1) := by
      intro q hq; cases b
      · simpa [tIn, sIn, CRTBarrel20.entryShift] using hMatch0 q hq
      · simpa [tIn, sIn, CRTBarrel20.entryShift, sh] using hMatchSh q hq
    have hAgreeOut : ∀ q ∈ pool, tOut.basis q = sOut.basis (q + D1) := by
      intro q hq; cases b
      · simpa [tOut, sOut, CRTBarrel20.exitShift, sh] using hMatchSh q hq
      · simpa [tOut, sOut, CRTBarrel20.exitShift] using hMatch0 q hq
    have hRel := run_rename_pool (· + D1) pool hinj (inner b) (hInnerScope b) m tIn sIn rfl hAgreeIn
    rw [hInnerRun slot b qBits ph m] at hRel
    apply State.extensionality
    · exact hRel.1
    · funext p
      by_cases hp : p ∈ pool.image (· + D1)
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        exact (hRel.2 q hq).trans (hAgreeOut q hq)
      · have hOut := run_rename_pool_outside (· + D1) pool (inner b) (hInnerScope b) m sIn p hp
        have hNotRange : (p : Nat) < D1 ∨ n + 31 ≤ (p : Nat) := by
          by_contra hcon
          have hmem : p - D1 ∈ pool := Finset.mem_range.mpr (by unfold Wire at *; omega)
          exact hp (Finset.mem_image.mpr ⟨p - D1, hmem, by unfold Wire at *; omega⟩)
        rw [hOut]
        rcases hNotRange with hlow | hhigh
        · have hpn : (p : Nat) < n := by unfold Wire at *; omega
          have hlow' : (p : Nat) < D1 ∨ (p : Nat) - D1 < 0 := Or.inl hlow
          cases b
          · simp only [sIn, Bool.false_eq_true, if_false,
              CRTBarrel20.frame20, Matrix20.basis, scalar_sz, layer_sz, if_pos hpn,
              scalar_rd p hpn, layer_rd 0 p hpn, if_pos hlow, if_pos hlow']
          · simp only [sIn, if_true,
              CRTBarrel20.frame20, Matrix20.basis, scalar_sz, layer_sz, if_pos hpn,
              scalar_rd p hpn, layer_rd 0 p hpn, if_pos hlow, if_pos hlow']
        · have hpn : ¬ ((p : Nat) < n) := by unfold Wire at *; omega
          cases b
          · simp only [sIn, Bool.false_eq_true, if_false,
              CRTBarrel20.frame20, Matrix20.basis, scalar_sz, layer_sz, if_neg hpn]
          · simp only [sIn, if_true,
              CRTBarrel20.frame20, Matrix20.basis, scalar_sz, layer_sz, if_neg hpn]
  -- 4. Carry steps (20 coherentSteps)
  have layer_parity (done : Nat) (i : Fin 20) :
      CRTBarrel20.xorAt (CRTBarrel20.frame20 (layer done) x dim slot.val ph).basis (carryTaps D1 masks i.val) =
        CRTBarrel20.rowValue x (CRTBarrel20.clipShift dim sh (parityRows.getD i.val 0)) dim := by
    have eval (xs : List Wire) (low : ∀ q ∈ xs, q < D1) :
        CRTBarrel20.xorAt (CRTBarrel20.frame20 (layer done) x dim slot.val ph).basis xs =
          CRTBarrel20.rowValue x (CRTBarrel20.clipShift dim sh (xs.foldr (fun q z => Matrix20.read outerRows q ^^^ z) 0)) dim := by
      induction xs with
      | nil => simp [CRTBarrel20.xorAt, clip_zero, CRTBarrel20.rowValue_zero]
      | cons q qs ih =>
        have hqD1 : q < D1 := low q (by simp)
        have hqn : (q : Nat) < n := by unfold Wire at *; omega
        rw [CRTBarrel20.xorAt, List.foldr_cons, clip_xor, CRTBarrel20.rowValue_xor,
          ih (fun r hr => low r (List.mem_cons_of_mem _ hr))]
        simp only [CRTBarrel20.frame20, Matrix20.basis, layer_sz, if_pos hqn, layer_rd done q hqn,
          if_pos (Or.inl hqD1)]
    exact (eval _ (fun q hq => selected_lt D1 _ q hq)).trans
      (congrArg (fun z => CRTBarrel20.rowValue x (CRTBarrel20.clipShift dim sh z) dim) (hParity i))
  have step_run (b : Bool) (i : Fin 20) (m : List Bool) :
      run (carryStep n D1 20 (n + 29) masks i.val) m
        (CRTBarrel20.frame20 (layer (if b then i.val + 1 else i.val)) x dim slot.val ph) =
      CRTBarrel20.frame20 (layer (if b then i.val else i.val + 1)) x dim slot.val ph := by
    let cur := if b then i.val + 1 else i.val
    let nxt := if b then i.val else i.val + 1
    set ts := carryTaps D1 masks i.val
    set a := ts.headD 0
    have hne : ts ≠ [] := hTapsNe i
    have ha_lt : a < D1 := selected_lt D1 _ a (headD_mem ts hne)
    have ha_nt : a ∉ ts.tail := headD_not_mem_tail ts (selected_nodup D1 _) hne
    have htags_bound : ∀ w ∈ carryTags n 20 i.val, n < (w : Nat) ∧ (w : Nat) < n + 21 := by
      intro w hw; have hm := List.mem_range'_1.mp hw; unfold Wire at *; omega
    have hscr_ntags : n + 29 ∉ carryTags n 20 i.val := fun hm => by have := (htags_bound (n + 29) hm).2; unfold Wire at *; omega
    have hdst_ntags : D1 + i.val ∉ carryTags n 20 i.val := fun hm => by have := (htags_bound (D1 + i.val) hm).1; unfold Wire at *; omega
    have hscr_ntail : n + 29 ∉ ts.tail := fun hm => by have := selected_lt D1 _ _ (mem_tail_of_mem ts _ hm); unfold Wire at *; omega
    have hdst_ntail : D1 + i.val ∉ ts.tail := fun hm => by have := selected_lt D1 _ _ (mem_tail_of_mem ts _ hm); unfold Wire at *; omega
    change run (carryStep n D1 20 (n + 29) masks i.val) m
      (CRTBarrel20.frame20 (layer cur) x dim slot.val ph) = CRTBarrel20.frame20 (layer nxt) x dim slot.val ph
    unfold carryStep
    rw [coherent_run20 _ _ _ _ _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)
      (by unfold Wire at *; omega) hscr_ntags ha_nt hscr_ntail hdst_ntags hdst_ntail]
    have hscr_zero : (CRTBarrel20.frame20 (layer cur) x dim slot.val ph).basis (n + 29) = false := by
      have hge : ¬ (n + 29 < n) := by omega
      simp [CRTBarrel20.frame20, Matrix20.basis, layer_sz, hge, CRTBarrel20.flags20]
    have htags_val :
        CRTBarrel20.xorAt (CRTBarrel20.frame20 (layer cur) x dim slot.val ph).basis (carryTags n 20 i.val) =
          decide (i.val < sh) := by
      rw [← carryTags_xor20 n slot i.val i.isLt]
      apply xorAt20_agree; intro w hw
      have hge : ¬ ((w : Nat) < n) := by have := (htags_bound w hw).1; unfold Wire at *; omega
      simp [CRTBarrel20.frame20, Matrix20.basis, layer_sz, hge]
    have hpar_val :
        ((CRTBarrel20.frame20 (layer cur) x dim slot.val ph).basis a ^^
          CRTBarrel20.xorAt (CRTBarrel20.frame20 (layer cur) x dim slot.val ph).basis ts.tail) =
        CRTBarrel20.rowValue x (CRTBarrel20.clipShift dim sh (parityRows.getD i.val 0)) dim := by
      have h1 : CRTBarrel20.xorAt (CRTBarrel20.frame20 (layer cur) x dim slot.val ph).basis ts =
          ((CRTBarrel20.frame20 (layer cur) x dim slot.val ph).basis a ^^
            CRTBarrel20.xorAt (CRTBarrel20.frame20 (layer cur) x dim slot.val ph).basis ts.tail) :=
        congrArg (CRTBarrel20.xorAt _) (cons_headD_tail ts hne)
      exact h1.symm.trans (layer_parity cur i)
    rw [hscr_zero, Bool.false_xor, htags_val, hpar_val]
    apply State.extensionality
    · rfl
    · funext q
      by_cases hq : q = D1 + i.val
      · subst q
        have hbnk : D1 + i.val < n := by omega
        have hnot1 : ¬ (D1 + i.val < D1) := by omega
        have hsub : D1 + i.val - D1 = i.val := Nat.add_sub_cancel_left D1 i.val
        have hqrv := congrArg (fun v => CRTBarrel20.rowValue x v dim) (hQuotCarry slot i)
        dsimp only at hqrv
        rw [CRTBarrel20.rowValue_xor] at hqrv
        have hcterm : CRTBarrel20.rowValue x
            (if i.val < sh then CRTBarrel20.clipShift dim sh (parityRows.getD i.val 0) else 0) dim =
            (decide (i.val < sh) && CRTBarrel20.rowValue x (CRTBarrel20.clipShift dim sh (parityRows.getD i.val 0)) dim) := by
          by_cases hlt : i.val < sh <;> simp [hlt, CRTBarrel20.rowValue_zero]
        rw [hcterm] at hqrv
        cases b
        · simp only [cur, nxt, Bool.false_eq_true, if_false, writeBit, Function.update_self,
            CRTBarrel20.frame20, Matrix20.basis, layer_sz, if_pos hbnk]
          rw [layer_rd i.val (D1 + i.val) hbnk, layer_rd (i.val + 1) (D1 + i.val) hbnk]
          simp only [hnot1, false_or, hsub, Nat.lt_irrefl, Nat.lt_succ_self, if_false, if_true]
          exact hqrv.symm
        · simp only [cur, nxt, if_true, writeBit, Function.update_self,
            CRTBarrel20.frame20, Matrix20.basis, layer_sz, if_pos hbnk]
          rw [layer_rd (i.val + 1) (D1 + i.val) hbnk, layer_rd i.val (D1 + i.val) hbnk]
          simp only [hnot1, false_or, hsub, Nat.lt_irrefl, Nat.lt_succ_self, if_false, if_true]
          rw [hqrv, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · simp only [writeBit, Function.update_of_ne hq]
        by_cases hbnk : (q : Nat) < n
        · have hiff : ((q : Nat) < D1 ∨ (q : Nat) - D1 < cur) ↔ ((q : Nat) < D1 ∨ (q : Nat) - D1 < nxt) := by
            cases b
            · simp only [cur, nxt, Bool.false_eq_true, if_false]; unfold Wire at *; omega
            · simp only [cur, nxt, if_true]; unfold Wire at *; omega
          simp only [CRTBarrel20.frame20, Matrix20.basis, layer_sz, if_pos hbnk]
          rw [layer_rd cur q hbnk, layer_rd nxt q hbnk]
          simp only [hiff]
        · simp [CRTBarrel20.frame20, Matrix20.basis, layer_sz, hbnk]
  have carry_fwd (k : Nat) (hk : k ≤ 20) (m : List Bool) :
      run ((List.range k).flatMap (carryStep n D1 20 (n + 29) masks)) m
        (CRTBarrel20.frame20 (layer 0) x dim slot.val ph) =
      CRTBarrel20.frame20 (layer k) x dim slot.val ph := by
    induction k generalizing m with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, run_append,
        ih (Nat.le_of_succ_le hk)]
      simpa using step_run false ⟨k, hk⟩ _
  have carry_rev (k : Nat) (hk : k ≤ 20) (m : List Bool) :
      run ((List.range k).reverse.flatMap (carryStep n D1 20 (n + 29) masks)) m
        (CRTBarrel20.frame20 (layer k) x dim slot.val ph) =
      CRTBarrel20.frame20 (layer 0) x dim slot.val ph := by
    induction k generalizing m with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.flatMap_append,
        List.flatMap_singleton, run_append]
      have h1 (tape : List Bool) := step_run true ⟨k, hk⟩ tape
      simp only [if_true] at h1
      rw [h1]
      exact ih (Nat.le_of_succ_le hk) _
  have layer_done : layer 20 = coded sh := by
    apply Array.ext (by simp [layer_sz, coded_sz])
    intro q hq1 hq2
    have hqn : q < n := by simpa only [layer_sz] using hq1
    have hread : Matrix20.read (layer 20) q = Matrix20.read (coded sh) q := by
      rw [layer_rd 20 q hqn, coded_rd sh q hqn]
      by_cases hlow : q < D1 ∨ q - D1 < 20
      · simp [hlow]
      · simp only [if_neg hlow, raised]
        have hshle : sh ≤ q - D1 := by omega
        rw [if_pos hshle]
        have hhi := hQuotHigh slot ⟨q - D1 - 20, by omega⟩
        have hqeq1 : D1 + 20 + (q - D1 - 20) = q := by omega
        have hqeq2 : 20 + (q - D1 - 20) - sh = q - D1 - sh := by omega
        rw [hqeq1, hqeq2] at hhi
        exact hhi.symm
    simpa only [Matrix20.read, Array.getElem?_eq_getElem hq1, Array.getElem?_eq_getElem hq2,
      Option.getD_some] using hread
  -- 5. Combine all stages!
  rw [run_append, run_append, encode (CRTBarrel20.entryShift mir slot.val)]
  cases mir
  · simp only [twoLevelMiddle, Bool.false_eq_true, if_false, CRTBarrel20.entryShift, CRTBarrel20.exitShift, run_append]
    have h1 (m : List Bool) := scalar_step false m
    have h2 (m : List Bool) := inner_step false m
    have h3 (m : List Bool) := carry_fwd 20 (Nat.le_refl 20) m
    simp only [Bool.false_eq_true, if_false] at h1 h2
    rw [h1, h2]
    change run (cnotProgram outerOps).reverse _
      (run ((List.range 20).flatMap (carryStep n D1 20 (n + 29) masks)) _
        (CRTBarrel20.frame20 (layer 0) x dim slot.val ph)) = _
    rw [h3, layer_done, decode sh]
  · simp only [twoLevelMiddle, if_true, CRTBarrel20.entryShift, CRTBarrel20.exitShift, run_append]
    have h3 (m : List Bool) := carry_rev 20 (Nat.le_refl 20) m
    have h2 (m : List Bool) := inner_step true m
    have h1 (m : List Bool) := scalar_step true m
    simp only [if_true] at h1 h2
    rw [← layer_done]
    change run (cnotProgram outerOps).reverse _
      (run (CRTBarrel20.components20 n true 0 factors1) _
        (run (renameProgram (· + D1) (inner true)) _
          (run ((List.range 20).reverse.flatMap (carryStep n D1 20 (n + 29) masks)) _
            (CRTBarrel20.frame20 (layer 20) x dim slot.val ph)))) = _
    rw [h3, h2, h1, decode 0]

/-- Generic 1-level Late inner barrel runner for 20-shift (r ∈ {2, 3, 4} parameterized by `shiftP`). -/
theorem run_oneLevelLate20
    (n D r : Nat) (hn : n ≤ 135) (hDn : D + r = n) (hr : r ≤ 4)
    (outerRows : Rows) (hsz : outerRows.size = n)
    (factors : List (Nat × Nat)) (hExt : extent20 factors = D)
    (hUsed : ∀ pair ∈ factors, CRTBarrel20.UsedField20 pair.1)
    (hTab : residueTable n outerRows 0 factors = true)
    (outerOps : List (Wire × Wire))
    (hCoord : applyOps outerOps (units n) = outerRows)
    (hBounds : ∀ p ∈ outerOps, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2)
    (masks parityRows : List Nat)
    (hTapsNe : ∀ i : Fin r, carryTaps D masks i.val ≠ [])
    (hParity : ∀ i : Fin r,
      (carryTaps D masks i.val).foldr (fun q z => Matrix20.read outerRows q ^^^ z) 0 =
        parityRows.getD i.val 0)
    (hQuot : ∀ (slot : Fin 22) (i : Fin r),
      (r - (slot.val - 1) ≤ i.val →
        CRTBarrel20.clipShift (n - (slot.val - 1)) 0 (Matrix20.read outerRows (D + i.val)) = 0) ∧
      CRTBarrel20.clipShift (n - (slot.val - 1)) (slot.val - 1) (Matrix20.read outerRows (D + i.val)) =
        (if slot.val - 1 ≤ i.val then
          CRTBarrel20.clipShift (n - (slot.val - 1)) 0 (Matrix20.read outerRows (D + (i.val - (slot.val - 1))))
        else 0) ^^^
        (if i.val < slot.val - 1 then
          CRTBarrel20.clipShift (n - (slot.val - 1)) (slot.val - 1) (parityRows.getD i.val 0)
        else 0))
    (shiftP : Bool → Program)
    (hShift : ∀ (slot : Fin 22) (b : Bool) (x : Nat → Bool) (ph : Bool) (m : List Bool),
      let sh := slot.val - 1
      let dim := n - sh
      let scalarFrame : Rows :=
        Array.ofFn (fun q : Fin n => CRTBarrel20.clipShift dim (if q.val < D then sh else 0) (Matrix20.read outerRows q.val))
      let layer0 : Rows :=
        Array.ofFn (fun q : Fin n =>
          if q.val < D then CRTBarrel20.clipShift dim sh (Matrix20.read outerRows q.val)
          else if sh ≤ q.val - D then CRTBarrel20.clipShift dim 0 (Matrix20.read outerRows (D + (q.val - D - sh)))
          else 0)
      run (shiftP b) m (CRTBarrel20.frame20 (if b then layer0 else scalarFrame) x dim slot.val ph) =
        CRTBarrel20.frame20 (if b then scalarFrame else layer0) x dim slot.val ph)
    (slot : Fin 22) (mir : Bool) (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    let corrP (b : Bool) : Program :=
      (carryOrder r b).flatMap (carryStep n D 20 (n + 29) masks)
    let mid (b : Bool) : Program :=
      if b then corrP true ++ (shiftP true ++ CRTBarrel20.components20 n true 0 factors)
      else CRTBarrel20.components20 n false 0 factors ++ (shiftP false ++ corrP false)
    run (cnotProgram outerOps ++ (mid mir ++ (cnotProgram outerOps).reverse)) t
      (CRTBarrel20.frame20 (CRTBarrel20.plain20 n (n - (slot.val - 1)) (CRTBarrel20.entryShift mir slot.val))
        x (n - (slot.val - 1)) slot.val ph) =
    CRTBarrel20.frame20 (CRTBarrel20.plain20 n (n - (slot.val - 1)) (CRTBarrel20.exitShift mir slot.val))
      x (n - (slot.val - 1)) slot.val ph := by
  intro corrP mid
  let sh := slot.val - 1
  let dim := n - sh
  let coded (k : Nat) : Rows := outerRows.map (CRTBarrel20.clipShift dim k)
  let scalarFrame : Rows :=
    Array.ofFn (fun q : Fin n => CRTBarrel20.clipShift dim (if q.val < D then sh else 0) (Matrix20.read outerRows q.val))
  let raised (i : Nat) : Nat :=
    if sh ≤ i then CRTBarrel20.clipShift dim 0 (Matrix20.read outerRows (D + (i - sh))) else 0
  let layer (done : Nat) : Rows :=
    Array.ofFn (fun q : Fin n =>
      if q.val < D ∨ q.val - D < done then CRTBarrel20.clipShift dim sh (Matrix20.read outerRows q.val)
      else raised (q.val - D))
  have coded_sz (k : Nat) : (coded k).size = n := by simp [coded, hsz]
  have scalar_sz : scalarFrame.size = n := by simp [scalarFrame]
  have layer_sz (done : Nat) : (layer done).size = n := by simp [layer]
  have coded_rd (k q : Nat) (hq : q < n) : Matrix20.read (coded k) q = CRTBarrel20.clipShift dim k (Matrix20.read outerRows q) := by
    simp [coded, Matrix20.read, hsz, hq]
  have scalar_rd (q : Nat) (hq : q < n) :
      Matrix20.read scalarFrame q = CRTBarrel20.clipShift dim (if q < D then sh else 0) (Matrix20.read outerRows q) := by
    simp [scalarFrame, Matrix20.read, hq]
  have layer_rd (done q : Nat) (hq : q < n) :
      Matrix20.read (layer done) q =
        if q < D ∨ q - D < done then CRTBarrel20.clipShift dim sh (Matrix20.read outerRows q)
        else raised (q - D) := by
    simp [layer, Matrix20.read, hq]
  have encode (k : Nat) (m : List Bool) :
      run (cnotProgram outerOps) m (CRTBarrel20.frame20 (CRTBarrel20.plain20 n dim k) x dim slot.val ph) =
        CRTBarrel20.frame20 (coded k) x dim slot.val ph := by
    have mapped : applyOps outerOps (CRTBarrel20.plain20 n dim k) = coded k := by
      rw [CRTBarrel20.plain20, apply_map outerOps (CRTBarrel20.clipShift dim k) (clip_zero dim k) (clip_xor dim k) (units n), hCoord]
    have step := run_ops outerOps (CRTBarrel20.plain20 n dim k) x dim (CRTBarrel20.flags20 n slot.val) ph m
      (fun p hp => by simpa only [plain20_size] using ⟨(hBounds p hp).1, (hBounds p hp).2.1⟩)
    rw [mapped] at step
    simpa only [CRTBarrel20.frame20, plain20_size, coded_sz] using step
  have decode (k : Nat) (m : List Bool) :
      run (cnotProgram outerOps).reverse m (CRTBarrel20.frame20 (coded k) x dim slot.val ph) =
        CRTBarrel20.frame20 (CRTBarrel20.plain20 n dim k) x dim slot.val ph := by
    have step := reverse_cnots outerOps (fun p hp => (hBounds p hp).2.2)
      (CRTBarrel20.frame20 (CRTBarrel20.plain20 n dim k) x dim slot.val ph) [] m
    rw [show cnotProgram outerOps.reverse = (cnotProgram outerOps).reverse from List.map_reverse,
      encode k []] at step
    exact step
  have scalar_step (b : Bool) (m : List Bool) :
      run (CRTBarrel20.components20 n b 0 factors) m
        (CRTBarrel20.frame20 (if b then scalarFrame else coded 0) x dim slot.val ph) =
      CRTBarrel20.frame20 (if b then coded 0 else scalarFrame) x dim slot.val ph := by
    let inp := if b then scalarFrame else coded 0
    let outp := if b then coded 0 else scalarFrame
    have hin : inp.size = n := by cases b <;> simp [inp, scalar_sz, coded_sz]
    have hout : outp.size = n := by cases b <;> simp [outp, scalar_sz, coded_sz]
    have hcomp := CRTBarrel20.frame_components20 inp b 0 slot.val dim factors
      (Nat.lt_trans slot.isLt (by decide)) (by rw [hin, Nat.zero_add, hExt]; omega) hUsed x ph m
    rw [hin] at hcomp
    have hrows : CRTBarrel20.componentRows20 b slot.val 0 factors inp = outp := by
      apply componentRows_split n D dim slot b outerRows inp outp hsz hin hout hn (Nat.le_refl _) (by omega)
        factors hExt hTab
      · intro q hq; cases b
        · simpa [inp, CRTBarrel20.entryShift] using coded_rd 0 q hq
        · simpa [inp, CRTBarrel20.entryShift, sh] using scalar_rd q hq
      · intro q hq; cases b
        · simpa [outp, CRTBarrel20.exitShift, sh] using scalar_rd q hq
        · simpa [outp, CRTBarrel20.exitShift] using coded_rd 0 q hq
    exact hcomp.trans (congrArg (fun r => CRTBarrel20.frame20 r x dim slot.val ph) hrows)
  have layer_parity (done : Nat) (i : Fin r) :
      CRTBarrel20.xorAt (CRTBarrel20.frame20 (layer done) x dim slot.val ph).basis (carryTaps D masks i.val) =
        CRTBarrel20.rowValue x (CRTBarrel20.clipShift dim sh (parityRows.getD i.val 0)) dim := by
    have eval (xs : List Wire) (low : ∀ q ∈ xs, q < D) :
        CRTBarrel20.xorAt (CRTBarrel20.frame20 (layer done) x dim slot.val ph).basis xs =
          CRTBarrel20.rowValue x (CRTBarrel20.clipShift dim sh (xs.foldr (fun q z => Matrix20.read outerRows q ^^^ z) 0)) dim := by
      induction xs with
      | nil => simp [CRTBarrel20.xorAt, clip_zero, CRTBarrel20.rowValue_zero]
      | cons q qs ih =>
        have hqD : q < D := low q (by simp)
        have hqn : (q : Nat) < n := by unfold Wire at *; omega
        rw [CRTBarrel20.xorAt, List.foldr_cons, clip_xor, CRTBarrel20.rowValue_xor,
          ih (fun p hp => low p (List.mem_cons_of_mem _ hp))]
        simp only [CRTBarrel20.frame20, Matrix20.basis, layer_sz, if_pos hqn, layer_rd done q hqn,
          if_pos (Or.inl hqD)]
    exact (eval _ (fun q hq => selected_lt D _ q hq)).trans
      (congrArg (fun z => CRTBarrel20.rowValue x (CRTBarrel20.clipShift dim sh z) dim) (hParity i))
  have step_run (b : Bool) (i : Fin r) (m : List Bool) :
      run (carryStep n D 20 (n + 29) masks i.val) m
        (CRTBarrel20.frame20 (layer (if b then i.val + 1 else i.val)) x dim slot.val ph) =
      CRTBarrel20.frame20 (layer (if b then i.val else i.val + 1)) x dim slot.val ph := by
    let cur := if b then i.val + 1 else i.val
    let nxt := if b then i.val else i.val + 1
    set ts := carryTaps D masks i.val
    set a := ts.headD 0
    have hne : ts ≠ [] := hTapsNe i
    have ha_lt : a < D := selected_lt D _ a (headD_mem ts hne)
    have ha_nt : a ∉ ts.tail := headD_not_mem_tail ts (selected_nodup D _) hne
    have htags_bound : ∀ w ∈ carryTags n 20 i.val, n < (w : Nat) ∧ (w : Nat) < n + 21 := by
      intro w hw; have hm := List.mem_range'_1.mp hw; unfold Wire at *; omega
    have hscr_ntags : n + 29 ∉ carryTags n 20 i.val := fun hm => by have := (htags_bound (n + 29) hm).2; unfold Wire at *; omega
    have hdst_ntags : D + i.val ∉ carryTags n 20 i.val := fun hm => by have := (htags_bound (D + i.val) hm).1; unfold Wire at *; omega
    have hscr_ntail : n + 29 ∉ ts.tail := fun hm => by have := selected_lt D _ _ (mem_tail_of_mem ts _ hm); unfold Wire at *; omega
    have hdst_ntail : D + i.val ∉ ts.tail := fun hm => by have := selected_lt D _ _ (mem_tail_of_mem ts _ hm); unfold Wire at *; omega
    change run (carryStep n D 20 (n + 29) masks i.val) m
      (CRTBarrel20.frame20 (layer cur) x dim slot.val ph) = CRTBarrel20.frame20 (layer nxt) x dim slot.val ph
    unfold carryStep
    rw [coherent_run20 _ _ _ _ _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)
      (by unfold Wire at *; omega) hscr_ntags ha_nt hscr_ntail hdst_ntags hdst_ntail]
    have hscr_zero : (CRTBarrel20.frame20 (layer cur) x dim slot.val ph).basis (n + 29) = false := by
      have hge : ¬ (n + 29 < n) := by omega
      simp [CRTBarrel20.frame20, Matrix20.basis, layer_sz, hge, CRTBarrel20.flags20]
    have htags_val :
        CRTBarrel20.xorAt (CRTBarrel20.frame20 (layer cur) x dim slot.val ph).basis (carryTags n 20 i.val) =
          decide (i.val < sh) := by
      rw [← carryTags_xor20 n slot i.val (by omega)]
      apply xorAt20_agree; intro w hw
      have hge : ¬ ((w : Nat) < n) := by have := (htags_bound w hw).1; unfold Wire at *; omega
      simp [CRTBarrel20.frame20, Matrix20.basis, layer_sz, hge]
    have hpar_val :
        ((CRTBarrel20.frame20 (layer cur) x dim slot.val ph).basis a ^^
          CRTBarrel20.xorAt (CRTBarrel20.frame20 (layer cur) x dim slot.val ph).basis ts.tail) =
        CRTBarrel20.rowValue x (CRTBarrel20.clipShift dim sh (parityRows.getD i.val 0)) dim := by
      have h1 : CRTBarrel20.xorAt (CRTBarrel20.frame20 (layer cur) x dim slot.val ph).basis ts =
          ((CRTBarrel20.frame20 (layer cur) x dim slot.val ph).basis a ^^
            CRTBarrel20.xorAt (CRTBarrel20.frame20 (layer cur) x dim slot.val ph).basis ts.tail) :=
        congrArg (CRTBarrel20.xorAt _) (cons_headD_tail ts hne)
      exact h1.symm.trans (layer_parity cur i)
    rw [hscr_zero, Bool.false_xor, htags_val, hpar_val]
    apply State.extensionality
    · rfl
    · funext q
      by_cases hq : q = D + i.val
      · subst q
        have hbnk : D + i.val < n := by omega
        have hnot1 : ¬ (D + i.val < D) := by omega
        have hsub : D + i.val - D = i.val := Nat.add_sub_cancel_left D i.val
        have hqrv := congrArg (fun v => CRTBarrel20.rowValue x v dim) (hQuot slot i).2
        dsimp only at hqrv
        rw [CRTBarrel20.rowValue_xor] at hqrv
        have hcterm : CRTBarrel20.rowValue x
            (if i.val < sh then CRTBarrel20.clipShift dim sh (parityRows.getD i.val 0) else 0) dim =
            (decide (i.val < sh) && CRTBarrel20.rowValue x (CRTBarrel20.clipShift dim sh (parityRows.getD i.val 0)) dim) := by
          by_cases hlt : i.val < sh <;> simp [hlt, CRTBarrel20.rowValue_zero]
        rw [hcterm] at hqrv
        cases b
        · simp only [cur, nxt, Bool.false_eq_true, if_false, writeBit, Function.update_self,
            CRTBarrel20.frame20, Matrix20.basis, layer_sz, if_pos hbnk]
          rw [layer_rd i.val (D + i.val) hbnk, layer_rd (i.val + 1) (D + i.val) hbnk]
          simp only [hnot1, false_or, hsub, Nat.lt_irrefl, Nat.lt_succ_self, if_false, if_true]
          exact hqrv.symm
        · simp only [cur, nxt, if_true, writeBit, Function.update_self,
            CRTBarrel20.frame20, Matrix20.basis, layer_sz, if_pos hbnk]
          rw [layer_rd (i.val + 1) (D + i.val) hbnk, layer_rd i.val (D + i.val) hbnk]
          simp only [hnot1, false_or, hsub, Nat.lt_irrefl, Nat.lt_succ_self, if_false, if_true]
          rw [hqrv, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · simp only [writeBit, Function.update_of_ne hq]
        by_cases hbnk : (q : Nat) < n
        · have hiff : ((q : Nat) < D ∨ (q : Nat) - D < cur) ↔ ((q : Nat) < D ∨ (q : Nat) - D < nxt) := by
            cases b
            · simp only [cur, nxt, Bool.false_eq_true, if_false]; unfold Wire at *; omega
            · simp only [cur, nxt, if_true]; unfold Wire at *; omega
          simp only [CRTBarrel20.frame20, Matrix20.basis, layer_sz, if_pos hbnk]
          rw [layer_rd cur q hbnk, layer_rd nxt q hbnk]
          simp only [hiff]
        · simp [CRTBarrel20.frame20, Matrix20.basis, layer_sz, hbnk]
  have carry_fwd (k : Nat) (hk : k ≤ r) (m : List Bool) :
      run ((List.range k).flatMap (carryStep n D 20 (n + 29) masks)) m
        (CRTBarrel20.frame20 (layer 0) x dim slot.val ph) =
      CRTBarrel20.frame20 (layer k) x dim slot.val ph := by
    induction k generalizing m with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, run_append,
        ih (Nat.le_of_succ_le hk)]
      simpa using step_run false ⟨k, hk⟩ _
  have carry_rev (k : Nat) (hk : k ≤ r) (m : List Bool) :
      run ((List.range k).reverse.flatMap (carryStep n D 20 (n + 29) masks)) m
        (CRTBarrel20.frame20 (layer k) x dim slot.val ph) =
      CRTBarrel20.frame20 (layer 0) x dim slot.val ph := by
    induction k generalizing m with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.flatMap_append,
        List.flatMap_singleton, run_append]
      have h1 (tape : List Bool) := step_run true ⟨k, hk⟩ tape
      simp only [if_true] at h1
      rw [h1]
      exact ih (Nat.le_of_succ_le hk) _
  have layer_done : layer r = coded sh := by
    apply Array.ext (by simp [layer_sz, coded_sz])
    intro q hq1 hq2
    have hqn : q < n := by simpa only [layer_sz] using hq1
    have hok : q < D ∨ q - D < r := by omega
    have hread : Matrix20.read (layer r) q = Matrix20.read (coded sh) q := by
      rw [layer_rd r q hqn, if_pos hok, coded_rd sh q hqn]
    simpa only [Matrix20.read, Array.getElem?_eq_getElem hq1, Array.getElem?_eq_getElem hq2,
      Option.getD_some] using hread
  have hLayer0Eq : layer 0 =
      Array.ofFn (fun q : Fin n =>
        if q.val < D then CRTBarrel20.clipShift dim sh (Matrix20.read outerRows q.val)
        else if sh ≤ q.val - D then CRTBarrel20.clipShift dim 0 (Matrix20.read outerRows (D + (q.val - D - sh)))
        else 0) := by
    apply Array.ext (by simp [layer])
    intro q h1 h2
    simp [layer, raised]
  rw [run_append, run_append, encode (CRTBarrel20.entryShift mir slot.val)]
  cases mir
  · simp only [mid, corrP, carryOrder, Bool.false_eq_true, if_false, CRTBarrel20.entryShift, CRTBarrel20.exitShift, run_append]
    have h1 (m : List Bool) := scalar_step false m
    have h2 (m : List Bool) := hShift slot false x ph m
    simp only [Bool.false_eq_true, if_false] at h1 h2
    rw [← hLayer0Eq] at h2
    rw [h1, h2, carry_fwd r (Nat.le_refl r), layer_done, decode sh]
  · simp only [mid, corrP, carryOrder, if_true, CRTBarrel20.entryShift, CRTBarrel20.exitShift, run_append]
    have h2 (m : List Bool) := hShift slot true x ph m
    have h1 (m : List Bool) := scalar_step true m
    simp only [if_true] at h1 h2
    rw [← hLayer0Eq] at h2
    rw [← layer_done, carry_rev r (Nat.le_refl r), h2, h1, decode 0]

/-- Shared shift lemma for r=2 (LateQuotientShiftTwo) in 20-shift inner Late barrels. -/
theorem shift_run20_two (n D : Nat) (hDn : D + 2 = n) (outerRows : Rows) (hsz : outerRows.size = n)
    (hQuot0 : ∀ (slot : Fin 22) (i : Fin 2), 2 - (slot.val - 1) ≤ i.val →
      CRTBarrel20.clipShift (n - (slot.val - 1)) 0 (Matrix20.read outerRows (D + i.val)) = 0)
    (slot : Fin 22) (b : Bool) (x : Nat → Bool) (ph : Bool) (m : List Bool) :
    let sp : Wire → Wire := fun q => [D, D + 1, n + 1, n + 29][q]?.getD 0
    let sh := slot.val - 1
    let dim := n - sh
    let scalarFrame : Rows :=
      Array.ofFn (fun q : Fin n => CRTBarrel20.clipShift dim (if q.val < D then sh else 0) (Matrix20.read outerRows q.val))
    let layer0 : Rows :=
      Array.ofFn (fun q : Fin n =>
        if q.val < D then CRTBarrel20.clipShift dim sh (Matrix20.read outerRows q.val)
        else if sh ≤ q.val - D then CRTBarrel20.clipShift dim 0 (Matrix20.read outerRows (D + (q.val - D - sh)))
        else 0)
    run (renameProgram sp (LateQuotientShiftTwo.program false b)) m
      (CRTBarrel20.frame20 (if b then layer0 else scalarFrame) x dim slot.val ph) =
    CRTBarrel20.frame20 (if b then scalarFrame else layer0) x dim slot.val ph := by
  intro sp sh dim scalarFrame layer0
  let b0 := CRTBarrel20.rowValue x (CRTBarrel20.clipShift dim 0 (Matrix20.read outerRows D)) dim
  let b1 := CRTBarrel20.rowValue x (CRTBarrel20.clipShift dim 0 (Matrix20.read outerRows (D + 1))) dim
  let wVal : Nat := (if b0 then 1 else 0) + (if b1 then 2 else 0)
  let word : Fin 16 := ⟨wVal, by dsimp [wVal]; cases b0 <;> cases b1 <;> decide⟩
  have hsmall : word.val < 2 ^ (LateQuotientShiftTwo.quotientWidth false - (LateQuotientShiftTwo.capShift sh).val) := by
    rw [LateQuotientShiftTwo.capShift_width]
    change wVal < 2 ^ (2 - sh)
    by_cases h0 : sh = 0
    · rw [h0]; dsimp [wVal]; cases b0 <;> cases b1 <;> decide
    · by_cases h1 : sh = 1
      · have hz1 := hQuot0 slot ⟨1, by decide⟩ (show 2 - (slot.val - 1) ≤ 1 by dsimp only [sh] at h1; omega)
        have hb1 : b1 = false := by dsimp only [b1, dim, sh]; rw [hz1, CRTBarrel20.rowValue_zero]
        rw [h1]; dsimp [wVal]; rw [hb1]; cases b0 <;> decide
      · have hz0 := hQuot0 slot ⟨0, by decide⟩ (show 2 - (slot.val - 1) ≤ 0 by dsimp only [sh] at h0 h1; omega)
        have hz1 := hQuot0 slot ⟨1, by decide⟩ (show 2 - (slot.val - 1) ≤ 1 by dsimp only [sh] at h0 h1; omega)
        have hb0 : b0 = false := by
          dsimp only [b0, dim, sh]; rw [show D = D + 0 from rfl, hz0, CRTBarrel20.rowValue_zero]
        have hb1 : b1 = false := by dsimp only [b1, dim, sh]; rw [hz1, CRTBarrel20.rowValue_zero]
        rw [show 2 - sh = 0 by dsimp only [sh] at h0 h1 ⊢; omega]; dsimp [wVal]; rw [hb0, hb1]; decide
  have hsp_inj : ∀ a ∈ LateQuotientShiftTwo.ports false, ∀ c ∈ LateQuotientShiftTwo.ports false,
      sp a = sp c → a = c := by
    intro a ha c hc heq
    have ha4 : (a : Nat) < 4 := Finset.mem_range.mp ha
    have hc4 : (c : Nat) < 4 := Finset.mem_range.mp hc
    unfold Wire at *
    interval_cases a <;> interval_cases c <;> (try rfl) <;>
      (dsimp only [sp] at heq; simp at heq; try omega)
  have hFrame (shifted : Bool) (rs : Rows) (hrsz : rs.size = n)
      (h0 : Matrix20.read rs D = if shifted then (if sh ≤ 0 then CRTBarrel20.clipShift dim 0 (Matrix20.read outerRows D) else 0) else CRTBarrel20.clipShift dim 0 (Matrix20.read outerRows D))
      (h1 : Matrix20.read rs (D + 1) = if shifted then (if sh ≤ 1 then CRTBarrel20.clipShift dim 0 (Matrix20.read outerRows (D + (1 - sh))) else 0) else CRTBarrel20.clipShift dim 0 (Matrix20.read outerRows (D + 1))) :
      LateQuotientShiftTwo.Frame false shifted sp (LateQuotientShiftTwo.capShift sh) word
        (CRTBarrel20.frame20 rs x dim slot.val ph) := by
    apply (LateQuotientShiftTwo.frame_iff false shifted sp _ _ _ hsmall).mpr
    intro q hq
    have hq4 : (q : Nat) < 4 := Finset.mem_range.mp hq
    unfold Wire at *
    interval_cases q
    · simp only [sp, List.getElem?_cons_zero, Option.getD_some, CRTBarrel20.frame20, Matrix20.basis,
        hrsz, if_pos (by omega : D < n), h0, LateQuotientShiftTwo.admittedBit,
        LateQuotientShiftTwo.quotientWidth, show (0 : Nat) < 2 by decide, if_true]
      cases shifted
      · simp only [Bool.false_eq_true, if_false]; change b0 = wVal.testBit 0
        dsimp [wVal]; cases b0 <;> cases b1 <;> decide
      · simp only [if_true]
        by_cases hsh0 : sh = 0
        · simp only [hsh0, Nat.le_refl, if_true]
          change b0 = (wVal <<< (LateQuotientShiftTwo.capShift 0).val).testBit 0
          dsimp [wVal]; cases b0 <;> cases b1 <;> decide
        · have hnot : ¬ sh ≤ 0 := by dsimp only [sh] at hsh0 ⊢; omega
          simp only [if_neg hnot, CRTBarrel20.rowValue_zero, Nat.testBit_shiftLeft]
          have hcap : 1 ≤ (LateQuotientShiftTwo.capShift sh).val := by unfold LateQuotientShiftTwo.capShift; dsimp only [sh] at hsh0 ⊢; omega
          simp [show ¬ ((LateQuotientShiftTwo.capShift sh).val ≤ 0) by omega]
    · simp only [sp, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        CRTBarrel20.frame20, Matrix20.basis, hrsz, if_pos (by omega : D + 1 < n), h1,
        LateQuotientShiftTwo.admittedBit, LateQuotientShiftTwo.quotientWidth, show (1 : Nat) < 2 by decide, if_true]
      cases shifted
      · simp only [Bool.false_eq_true, if_false]; change b1 = wVal.testBit 1
        dsimp [wVal]; cases b0 <;> cases b1 <;> decide
      · simp only [if_true]
        by_cases hsh0 : sh = 0
        · simp only [hsh0, Nat.zero_le, if_true, Nat.sub_zero]
          change b1 = (wVal <<< (LateQuotientShiftTwo.capShift 0).val).testBit 1
          dsimp [wVal]; cases b0 <;> cases b1 <;> decide
        · by_cases hsh1 : sh = 1
          · simp only [hsh1, Nat.le_refl, if_true, Nat.sub_self, Nat.add_zero]
            change b0 = (wVal <<< (LateQuotientShiftTwo.capShift 1).val).testBit 1
            dsimp [wVal]; cases b0 <;> cases b1 <;> decide
          · have hnot : ¬ sh ≤ 1 := by dsimp only [sh] at hsh0 hsh1 ⊢; omega
            simp only [if_neg hnot, CRTBarrel20.rowValue_zero, Nat.testBit_shiftLeft]
            have hcap : 2 ≤ (LateQuotientShiftTwo.capShift sh).val := by unfold LateQuotientShiftTwo.capShift; dsimp only [sh] at hsh0 hsh1 ⊢; omega
            simp [show ¬ ((LateQuotientShiftTwo.capShift sh).val ≤ 1) by omega]
    · have hge : ¬ (n + 1 < n) := by omega
      simp only [sp, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        CRTBarrel20.frame20, Matrix20.basis, hrsz, if_neg hge, CRTBarrel20.flags20,
        LateQuotientShiftTwo.admittedBit, LateQuotientShiftTwo.quotientWidth,
        LateQuotientShiftTwo.scratch, show ¬ (2 < 2) by decide, show (2 < 3) by decide, if_false, if_true]
      have hiff : (n ≤ n + 1 ∧ n + 1 < n + 21 ∧ slot.val = n + 1 - n + 1) ↔
          ((LateQuotientShiftTwo.capShift sh).val = 1) := by unfold LateQuotientShiftTwo.capShift; dsimp only [sh]; omega
      exact decide_eq_decide.mpr hiff
    · have hge : ¬ (n + 29 < n) := by omega
      simp only [sp, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        CRTBarrel20.frame20, Matrix20.basis, hrsz, if_neg hge, CRTBarrel20.flags20,
        LateQuotientShiftTwo.admittedBit, LateQuotientShiftTwo.quotientWidth,
        LateQuotientShiftTwo.scratch, show ¬ (3 < 2) by decide, show ¬ (3 < 3) by decide, if_false]
      exact decide_eq_false (by omega)
  have hL : LateQuotientShiftTwo.Frame false false sp (LateQuotientShiftTwo.capShift sh) word
      (CRTBarrel20.frame20 scalarFrame x dim slot.val ph) :=
    hFrame false scalarFrame (by simp [scalarFrame])
      (by simp [scalarFrame, Matrix20.read, show D < n by omega])
      (by simp [scalarFrame, Matrix20.read, show D + 1 < n by omega, show ¬ (D + 1 < D) by omega])
  have hR : LateQuotientShiftTwo.Frame false true sp (LateQuotientShiftTwo.capShift sh) word
      (CRTBarrel20.frame20 layer0 x dim slot.val ph) :=
    hFrame true layer0 (by simp [layer0])
      (by simp [layer0, Matrix20.read, show D < n by omega])
      (by simp [layer0, Matrix20.read, show D + 1 < n by omega, show ¬ (D + 1 < D) by omega])
  have hAgree : ∀ q, q ∉ (LateQuotientShiftTwo.ports false).image sp →
      (CRTBarrel20.frame20 layer0 x dim slot.val ph).basis q =
        (CRTBarrel20.frame20 scalarFrame x dim slot.val ph).basis q := by
    intro q hq
    by_cases hqn : (q : Nat) < n
    · have hqD : (q : Nat) < D := by
        by_contra hcon
        have h01 : q = D ∨ q = D + 1 := by unfold Wire at *; omega
        rcases h01 with rfl | rfl
        · exact hq (Finset.mem_image.mpr ⟨0, by decide, rfl⟩)
        · exact hq (Finset.mem_image.mpr ⟨1, by decide, rfl⟩)
      simp [CRTBarrel20.frame20, Matrix20.basis, layer0, scalarFrame, Matrix20.read, hqn, hqD]
    · simp [CRTBarrel20.frame20, Matrix20.basis, layer0, scalarFrame, hqn]
  cases b
  · obtain ⟨hp, hout, hout2⟩ := LateQuotientShiftTwo.placed_run false false sp hsp_inj _ word _ m hL
    apply State.extensionality
    · exact hp
    · funext q
      by_cases hmem : q ∈ (LateQuotientShiftTwo.ports false).image sp
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hmem
        exact (hout i hi).trans (hR i hi).symm
      · exact (hout2 q hmem).trans (hAgree q hmem).symm
  · obtain ⟨hp, hout, hout2⟩ := LateQuotientShiftTwo.placed_run false true sp hsp_inj _ word _ m hR
    apply State.extensionality
    · exact hp
    · funext q
      by_cases hmem : q ∈ (LateQuotientShiftTwo.ports false).image sp
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hmem
        exact (hout i hi).trans (hL i hi).symm
      · exact (hout2 q hmem).trans (hAgree q hmem)

private def pack4 (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)

private theorem pack4_lt (b0 b1 b2 b3 : Bool) : pack4 b0 b1 b2 b3 < 16 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem pack4_lt8 (b0 b1 b2 : Bool) : pack4 b0 b1 b2 false < 8 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private theorem pack4_testBit (b0 b1 b2 b3 : Bool) (j : Nat) (hj : j < 4) :
    (pack4 b0 b1 b2 b3).testBit j = [b0, b1, b2, b3].getD j false := by
  interval_cases j <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- Shared shift lemma for r=3 or r=4 (LateQuotientShift) in 20-shift inner Late barrels. -/
theorem shift_run20_34 (four : Bool) (n D : Nat)
    (hDn : D + LateQuotientShift.quotientWidth four = n) (outerRows : Rows) (hsz : outerRows.size = n)
    (hQuot0 : ∀ (slot : Fin 22) (i : Fin (LateQuotientShift.quotientWidth four)),
      LateQuotientShift.quotientWidth four - (slot.val - 1) ≤ i.val →
        CRTBarrel20.clipShift (n - (slot.val - 1)) 0 (Matrix20.read outerRows (D + i.val)) = 0)
    (slot : Fin 22) (b : Bool) (x : Nat → Bool) (ph : Bool) (m : List Bool) :
    let sp : Wire → Wire := fun q =>
      if four then [D, D + 1, D + 2, D + 3, n + 1, n + 2, n + 3, n + 29][q]?.getD 0
      else [D, D + 1, D + 2, n + 1, n + 2, n + 29][q]?.getD 0
    let sh := slot.val - 1
    let dim := n - sh
    let scalarFrame : Rows :=
      Array.ofFn (fun q : Fin n => CRTBarrel20.clipShift dim (if q.val < D then sh else 0) (Matrix20.read outerRows q.val))
    let layer0 : Rows :=
      Array.ofFn (fun q : Fin n =>
        if q.val < D then CRTBarrel20.clipShift dim sh (Matrix20.read outerRows q.val)
        else if sh ≤ q.val - D then CRTBarrel20.clipShift dim 0 (Matrix20.read outerRows (D + (q.val - D - sh)))
        else 0)
    run (renameProgram sp (LateQuotientShift.program four b)) m
      (CRTBarrel20.frame20 (if b then layer0 else scalarFrame) x dim slot.val ph) =
    CRTBarrel20.frame20 (if b then scalarFrame else layer0) x dim slot.val ph := by
  intro sp sh dim scalarFrame layer0
  let r := LateQuotientShift.quotientWidth four
  let bit (j : Nat) : Bool := CRTBarrel20.rowValue x (CRTBarrel20.clipShift dim 0 (Matrix20.read outerRows (D + j))) dim
  let wVal : Nat := pack4 (bit 0) (bit 1) (bit 2) (if four then bit 3 else false)
  have hbit (j : Nat) (hj : j < r) : wVal.testBit j = bit j := by
    have hj4 : j < 4 := by cases four <;> dsimp [r, LateQuotientShift.quotientWidth] at hj <;> omega
    rw [show wVal.testBit j = [bit 0, bit 1, bit 2, if four then bit 3 else false].getD j false from
      pack4_testBit _ _ _ _ j hj4]
    cases four <;> dsimp [r, LateQuotientShift.quotientWidth] at hj <;> interval_cases j <;> rfl
  have hwlt : wVal < 16 := pack4_lt _ _ _ _
  let word : Fin 16 := ⟨wVal, hwlt⟩
  have hsmall : word.val < 2 ^ (r - (LateQuotientShift.capShift sh).val) := by
    rw [LateQuotientShift.capShift_width]
    change wVal < 2 ^ (r - sh)
    have hhi : ∀ j, r - sh ≤ j → wVal.testBit j = false := by
      intro j hj
      by_cases hjr : j < r
      · rw [hbit j hjr]
        have hz := hQuot0 slot ⟨j, hjr⟩ hj
        dsimp only [bit, dim, sh]
        rw [hz, CRTBarrel20.rowValue_zero]
      · have hw2 : wVal < 2 ^ r := by
          cases four
          · exact pack4_lt8 (bit 0) (bit 1) (bit 2)
          · exact pack4_lt (bit 0) (bit 1) (bit 2) (bit 3)
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hw2 (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hjr)))
    have hmod : wVal % 2 ^ (r - sh) = wVal := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow]
      by_cases hlt : j < r - sh
      · simp [hlt]
      · simp [hlt, hhi j (Nat.le_of_not_lt hlt)]
    rw [← hmod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hsp_inj : ∀ a ∈ LateQuotientShift.ports four, ∀ c ∈ LateQuotientShift.ports four,
      sp a = sp c → a = c := by
    intro a ha c hc heq
    unfold Wire at *
    cases four <;> dsimp [LateQuotientShift.ports, LateQuotientShift.quotientWidth] at ha hc hDn <;>
      have ha' := Finset.mem_range.mp ha <;> have hc' := Finset.mem_range.mp hc <;>
      interval_cases a <;> interval_cases c <;> (try rfl) <;>
      (dsimp only [sp] at heq; simp at heq; try omega)
  have hFrame (shifted : Bool) (rs : Rows) (hrsz : rs.size = n)
      (hrows : ∀ j < r, Matrix20.read rs (D + j) =
        if shifted then (if sh ≤ j then CRTBarrel20.clipShift dim 0 (Matrix20.read outerRows (D + (j - sh))) else 0)
        else CRTBarrel20.clipShift dim 0 (Matrix20.read outerRows (D + j))) :
      LateQuotientShift.Frame four shifted sp (LateQuotientShift.capShift sh) word
        (CRTBarrel20.frame20 rs x dim slot.val ph) := by
    apply (LateQuotientShift.frame_iff four shifted sp _ _ _ hsmall).mpr
    intro q hq
    have hq2r : (q : Nat) < 2 * r := Finset.mem_range.mp hq
    unfold Wire at *
    by_cases hlow : q < r
    · have hlow' : q < LateQuotientShift.quotientWidth four := hlow
      have hspq : sp q = D + q := by
        cases four <;> dsimp [r, LateQuotientShift.quotientWidth] at hlow <;>
          interval_cases q <;> simp [sp]
      have hqn : D + q < n := by omega
      rw [hspq]
      simp only [CRTBarrel20.frame20, Matrix20.basis, hrsz, if_pos hqn, hrows q hlow,
        LateQuotientShift.admittedBit, if_pos hlow']
      cases shifted
      · simp only [Bool.false_eq_true, if_false]; exact (hbit q hlow).symm
      · simp only [if_true]
        by_cases hshq : sh ≤ q
        · have hcap_eq : (LateQuotientShift.capShift sh).val = sh := by
            unfold LateQuotientShift.capShift; dsimp only [sh] at hshq ⊢
            cases four <;> dsimp [r, LateQuotientShift.quotientWidth] at hlow <;> omega
          have hge_sh : q ≥ sh := hshq
          simp only [hcap_eq, Nat.testBit_shiftLeft, hge_sh, decide_true, Bool.true_and, if_true]
          exact (hbit (q - sh) (by omega)).symm
        · have hcap_gt : q < (LateQuotientShift.capShift sh).val := by
            unfold LateQuotientShift.capShift; dsimp only [sh] at hshq ⊢
            cases four <;> dsimp [r, LateQuotientShift.quotientWidth] at hlow <;> omega
          simp only [if_neg hshq, CRTBarrel20.rowValue_zero, Nat.testBit_shiftLeft]
          simp [show ¬ (q ≥ (LateQuotientShift.capShift sh).val) by omega]
    · have hnotlow' : ¬ q < LateQuotientShift.quotientWidth four := hlow
      by_cases hscr : q < LateQuotientShift.scratch four
      · have hspq : sp q = n + (q + 1 - r) := by
          cases four <;> dsimp [r, LateQuotientShift.quotientWidth, LateQuotientShift.scratch] at hlow hscr ⊢ <;>
            interval_cases q <;> simp [sp]
        rw [hspq]
        have hge : ¬ (n + (q + 1 - r) < n) := by omega
        simp only [CRTBarrel20.frame20, Matrix20.basis, hrsz, if_neg hge, CRTBarrel20.flags20,
          LateQuotientShift.admittedBit, if_neg hnotlow', if_pos hscr]
        have hiff : (n ≤ n + (q + 1 - r) ∧ n + (q + 1 - r) < n + 21 ∧ slot.val = n + (q + 1 - r) - n + 1) ↔
            ((LateQuotientShift.capShift sh).val = q + 1 - LateQuotientShift.quotientWidth four) := by
          unfold LateQuotientShift.capShift; dsimp only [sh]
          cases four <;> dsimp [r, LateQuotientShift.quotientWidth, LateQuotientShift.scratch] at hlow hscr ⊢ <;> omega
        exact decide_eq_decide.mpr hiff
      · have hspq : sp q = n + 29 := by
          cases four <;> dsimp [r, LateQuotientShift.quotientWidth, LateQuotientShift.scratch] at hq2r hscr ⊢ <;>
            interval_cases q <;> simp [sp]
        rw [hspq]
        have hge : ¬ (n + 29 < n) := by omega
        simp only [CRTBarrel20.frame20, Matrix20.basis, hrsz, if_neg hge, CRTBarrel20.flags20,
          LateQuotientShift.admittedBit, if_neg hnotlow', if_neg hscr]
        exact decide_eq_false (by omega)
  have hL : LateQuotientShift.Frame four false sp (LateQuotientShift.capShift sh) word
      (CRTBarrel20.frame20 scalarFrame x dim slot.val ph) :=
    hFrame false scalarFrame (by simp [scalarFrame]) (fun j hj => by
      simp [scalarFrame, Matrix20.read, show D + j < n by omega, show ¬ (D + j < D) by omega])
  have hR : LateQuotientShift.Frame four true sp (LateQuotientShift.capShift sh) word
      (CRTBarrel20.frame20 layer0 x dim slot.val ph) :=
    hFrame true layer0 (by simp [layer0]) (fun j hj => by
      simp [layer0, Matrix20.read, show D + j < n by omega, show ¬ (D + j < D) by omega])
  have hAgree : ∀ q, q ∉ (LateQuotientShift.ports four).image sp →
      (CRTBarrel20.frame20 layer0 x dim slot.val ph).basis q =
        (CRTBarrel20.frame20 scalarFrame x dim slot.val ph).basis q := by
    intro q hq
    by_cases hqn : (q : Nat) < n
    · have hqD : (q : Nat) < D := by
        by_contra hcon
        have hj : (q : Nat) - D < r := by unfold Wire at *; omega
        have hmem : q - D ∈ LateQuotientShift.ports four := Finset.mem_range.mpr (by unfold Wire at *; omega)
        have hsp_eq : sp (q - D) = q := by
          unfold Wire at *
          cases four <;> dsimp [r, LateQuotientShift.quotientWidth] at hj <;>
            have h1 : q - D = 0 ∨ q - D = 1 ∨ q - D = 2 ∨ q - D = 3 := by omega
          · rcases h1 with h | h | h | h <;> simp [sp, h] <;> omega
          · rcases h1 with h | h | h | h <;> simp [sp, h] <;> omega
        exact hq (Finset.mem_image.mpr ⟨q - D, hmem, hsp_eq⟩)
      simp [CRTBarrel20.frame20, Matrix20.basis, layer0, scalarFrame, Matrix20.read, hqn, hqD]
    · simp [CRTBarrel20.frame20, Matrix20.basis, layer0, scalarFrame, hqn]
  cases b
  · obtain ⟨hp, hout, hout2⟩ := LateQuotientShift.placed_run four false sp hsp_inj _ word _ m hL
    apply State.extensionality
    · exact hp
    · funext q
      by_cases hmem : q ∈ (LateQuotientShift.ports four).image sp
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hmem
        exact (hout i hi).trans (hR i hi).symm
      · exact (hout2 q hmem).trans (hAgree q hmem).symm
  · obtain ⟨hp, hout, hout2⟩ := LateQuotientShift.placed_run four true sp hsp_inj _ word _ m hR
    apply State.extensionality
    · exact hp
    · funext q
      by_cases hmem : q ∈ (LateQuotientShift.ports four).image sp
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hmem
        exact (hout i hi).trans (hL i hi).symm
      · exact (hout2 q hmem).trans (hAgree q hmem)

end ECDSAAdd.Entrant.StairPacket.TwoLevel20

end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
namespace ECDSAAdd.Entrant.StairPacket.CRTResidueEarly185
open CRTBarrel.Packed CRTBarrel20 CRTResidueGroupedBasis CRTResidueCorrection CRTResidueEarlyLogic
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Inner

def encodedRows : Array Nat := #[
  16848994587010299113, 22658992720462126394, 45317985440924252788, 13362995706939202745, 26725991413878405490,
  43574986000888704604, 20658641942467900817, 57922562463937142450, 42058148633036078436, 10329320971233950408,
  19910771381146817617, 39821542762293635234, 23424436918996256020, 46848873837992512040, 56735827745855544049,
  39684679196872881634, 5582382098907556804, 65261402020346875256, 57125401002455385649, 21422025375920769618,
  23802250417689744020, 28562700501227692824, 10396599399664091713, 20793198799328183426, 41586397598656366852,
  1299574924958011464, 2599149849916022928, 5198299699832045856, 73786976294838206463, 49191317529892137642,
  14757395258967641292, 9838263505978427528, 17361641481138401520, 11574427654092267680, 13889313184910721216,
  9259542123273814144, 36947557744117812225, 36983604141916951554, 37055696937515230212, 37199882528711787528,
  37488253711104902160, 38064996075891131424, 39218480805463589952, 41525450264608507008, 46139389182898341120,
  55367267019478009344, 68951306563693314048, 64115636832548421632, 54444297370258636800, 35101618445679067136,
  70203236891358134272, 66619497487878062080, 59452018680917917696, 45117061066997628928, 16447145839157051392,
  32894291678314102784, 65788583356628205568, 57790190418418204672, 41793404541998202880, 9799832789158199296,
  19599665578316398592, 39199331156632797184, 4611686018427387904, 9223372036854775808, 18446744073709551616,
  36893488147419103232
]

def factors : List (Nat × Nat) := [(11,1), (13,1), (19,1), (21,1), (25,1), (31,1), (73,1), (257,1), (2047,1)]

def paritySourcesTable : List (List Nat) := [[1, 3, 4, 8, 10, 17, 18, 19, 22, 23, 24, 25, 28, 29, 30, 32, 33, 35, 39, 40, 45], [2, 3, 4, 5, 9, 11, 14, 19, 20, 22, 23, 24, 25, 26, 29, 31, 32, 34, 35, 36, 40, 41], [0, 4, 5, 6, 10, 12, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 35, 36, 37, 41, 42], [0, 1, 5, 6, 7, 11, 13, 16, 21, 23, 24, 25, 26, 27, 29, 33, 34, 35, 37, 38, 42, 43], [0, 1, 2, 3, 6, 7, 8, 12, 14, 17, 18, 24, 25, 26, 27, 30, 31, 32, 33, 35, 38, 39, 43, 44], [1, 2, 4, 6, 7, 8, 9, 13, 14, 15, 18, 19, 25, 26, 27, 28, 29, 30, 32, 34, 35, 39, 40, 44, 45], [0, 2, 3, 5, 7, 8, 9, 10, 15, 16, 19, 20, 22, 26, 27, 29, 31, 32, 35, 40, 41, 45], [1, 3, 4, 6, 8, 9, 11, 14, 16, 17, 20, 21, 22, 23, 27, 30, 31, 33, 34, 35, 36, 41, 42], [2, 3, 4, 5, 7, 9, 10, 12, 15, 17, 21, 22, 23, 24, 28, 29, 30, 32, 33, 35, 36, 37, 42, 43], [0, 4, 5, 6, 8, 11, 13, 14, 16, 18, 22, 23, 24, 25, 29, 31, 32, 34, 35, 37, 38, 43, 44], [0, 1, 5, 6, 7, 9, 12, 14, 15, 17, 18, 19, 22, 23, 24, 25, 26, 28, 29, 32, 35, 38, 39, 44, 45], [0, 1, 2, 3, 7, 8, 13, 14, 15, 16, 19, 20, 22, 23, 24, 25, 26, 27, 29, 33, 34, 35, 39, 40, 45], [1, 2, 4, 8, 9, 10, 14, 15, 16, 17, 20, 21, 23, 24, 25, 26, 27, 30, 31, 32, 33, 35, 36, 40, 41], [0, 2, 3, 5, 6, 9, 11, 15, 16, 17, 21, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 36, 37, 41, 42], [1, 3, 4, 7, 10, 12, 16, 17, 18, 25, 26, 27, 29, 31, 32, 35, 37, 38, 42, 43], [2, 3, 4, 5, 8, 11, 13, 17, 18, 19, 22, 26, 27, 30, 31, 33, 34, 35, 38, 39, 43, 44], [0, 4, 5, 9, 12, 14, 19, 20, 22, 23, 27, 28, 29, 30, 32, 33, 35, 39, 40, 44, 45], [0, 1, 5, 6, 13, 15, 20, 21, 22, 23, 24, 29, 31, 32, 34, 35, 40, 41, 45], [0, 1, 2, 3, 6, 7, 10, 16, 21, 22, 23, 24, 25, 28, 29, 32, 35, 36, 41, 42], [1, 2, 4, 6, 7, 8, 11, 14, 17, 18, 22, 23, 24, 25, 26, 29, 33, 34, 35, 36, 37, 42, 43]]

def pivotPlan : List (Nat × Nat) := [(66,68992386120), (66,138253207696), (66,276237979936), (39,759453118195), (66,1999966380973), (66,2694183597127), (66,7243599399081), (66,8933076209153), (66,24973649399915), (45,69171056061934), (66,52022976948490), (66,27686035235219), (14,23662831028571), (66,2579361239007), (28,58016254962497), (66,6467265376180), (19,38371172567559), (38,64093312566275), (66,39712844698315), (42,51790958865252), (22,17096306924708), (66,25507024073202), (66,12327968005209), (24,45732534131478), (66,32757418608704), (66,31893488310411), (66,3116733782489), (66,58424537325049), (66,19111054820079), (66,24678188984249), (42,59625829398188), (66,34570680103149), (66,55293837311933), (66,51542323598309), (45,58978485434664), (38,2574016170201), (66,18453856774402), (66,5502263733481), (39,40226447352077), (40,14337012248509), (66,59500715342430), (42,14999538935406), (66,10964503803336), (66,38754024032673), (45,37714283874105), (66,726406191625), (66,5095308468881), (66,10190616937762), (66,20381233875524), (66,40762467751048), (66,81524935502096), (66,163049871004192), (66,326099742008384), (66,652199484016768), (66,1304398968033536), (66,2608797936067072), (66,5217595872134144), (66,10435191744268288), (66,20870383488536576), (66,41740766977073152), (66,83481533954146304), (66,166963067908292608), (66,333926135816585216), (66,667852271633170432), (66,1335704543266340864), (66,2671409086532681728)]

def packedEncoding : Nat := 0x2000000000000000000000000000000000001000000000000000000000000000000000000800000000000000000000000000000000000400000000000000000000000000000000002200000000000000000000000000000000001100000000000000000000000000000000000880000000000000000000000000000000002440000000000000000000000000000000003220000000000000000000000000000000003910000000000000000000000000000000001c88000000000000000000000000000000000e440000000000000000000000000000000027220000000000000000000000000000000033910000000000000000000000000000000039c8800000000000000000000000000000003ce4400000000000000000000000000000001e72200000000000000000000000000000002f3910000000000000000000000000000000379c880000000000000000000000000000003bce44000000000000000000000000000000300600c01803006000000000000000000000280500a0140280500000000000000000000024048090120240480000000000000000000022044088110220440000000000000000000021042084108210420000000000000000000020841082104208410000000000000000000020440881102204408000000000000000000020240480901202404000000000000000000020140280500a014020000000000000000000200c0180300600c0100000000000000000000808080808080808000000000000000000000c0c0c0c0c0c0c0c000000000000000000000a0a0a0a0a0a0a0a000000000000000000000f0f0f0f0f0f0f0f000000000000000000000888888888888888800000000000000000000cccccccccccccccc00000000000000000002aaaaaaaaaaaaaaaa00000000000000000003ffffffffffffffff000000000000000000004824120904824120000000000000000000002412090482412090000000000000000000001209048241209048000000000000000000024120904824120904000000000000000000012090482412090482000000000000000000009048241209048241000000000000000000018c6318c6318c6318000000000000000000014a5294a5294a529400000000000000000001294a5294a5294a520000000000000000000318c6318c6318c6310000000000000000000389af135e26bc4d78000000000000000000004d789af135e26bc40000000000000000000226bc4d789af135e200000000000000000003135e26bc4d789af1000000000000000000028a28a28a28a28a280000000000000000000145145145145145140000000000000000000228a28a28a28a28a2000000000000000000011451451451451451000000000000000000008f591eb23d647ac80000000000000000000247ac8f591eb23d640000000000000000000323d647ac8f591eb2000000000000000000011eb23d647ac8f591000000000000000000025cb972e5cb972e5c0000000000000000000172e5cb972e5cb97200000000000000000000b972e5cb972e5cb90000000000000000000274e9d3a74e9d3a74000000000000000000013a74e9d3a74e9d3a00000000000000000000e9d3a74e9d3a74e9

theorem prefixTable :
    CRTBarrel20.Packed20.residueTable 66 encodedRows 0 factors = true := by
  decide +kernel

private theorem quotientMasksCheck : ∀ i : Fin 20,
    let sites := paritySourcesTable.getD i.val []
    let q := CRTBarrel.Matrix.read encodedRows (46+i.val)
    let mix := sites.foldl (fun x j => x ^^^ CRTBarrel.Matrix.read encodedRows j) 0
    sites ≠ [] ∧ PeakNodup.nodupMask sites 0 = true ∧ (∀ j ∈ sites, j < 46) ∧
      q &&& (2^(46+i.val)-1) = 0 ∧ q ^^^ mix < 2^(i.val+1) := by
  decide +kernel

theorem quotientMasks : ∀ i : Fin 20,
    let sites := paritySourcesTable.getD i.val []
    let q := CRTBarrel.Matrix.read encodedRows (46+i.val)
    let mix := sites.foldl (fun x j => x ^^^ CRTBarrel.Matrix.read encodedRows j) 0
    sites ≠ [] ∧ sites.Nodup ∧ (∀ j ∈ sites, j < 46) ∧
      q &&& (2^(46+i.val)-1) = 0 ∧ q ^^^ mix < 2^(i.val+1) := by
  intro i
  have h := quotientMasksCheck i
  exact ⟨h.1, PeakNodup.nodup_of_mask _ h.2.1, h.2.2⟩

theorem basisShape : ∀ v ∈ pivotPlan.zipIdx,
    v.2 < 66 ∧ (v.1.1 < 66 → v.1.1 ≠ v.2) ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

theorem packedBasis :
    pivotPlan.zipIdx.reverse.foldl (quickStep 66) (identityWord CRTBarrel.Packed.width 66) =
      packedEncoding := by
  decide +kernel

theorem packedRows : ∀ j : Fin 66,
    digit CRTBarrel.Packed.width packedEncoding j.val = CRTBarrel.Matrix.read encodedRows j.val := by
  decide +kernel

def field (mir : Bool) : Program := CRTBarrel20.components20 66 mir 0 factors

def logicalProgram (mir : Bool) : Program :=
  circuit 66 46 21 95 pivotPlan paritySourcesTable field mir

private theorem encoded_size : encodedRows.size = 66 := rfl
private theorem packed_room : 66 ≤ CRTBarrel.Packed.width := by decide

section
attribute [local irreducible] CRTBarrel.Matrix.applyOps ops CRTBarrel.Matrix.units pivotPlan packedEncoding encodedRows
set_option maxHeartbeats 130000 in
private theorem coordinates_from
    (shape : CRTResidueGroupedBasis.Good 66 pivotPlan)
    (basis : pivotPlan.zipIdx.reverse.foldl (quickStep 66) (identityWord CRTBarrel.Packed.width 66) = packedEncoding)
    (rows : ∀ j : Fin 66, digit CRTBarrel.Packed.width packedEncoding j.val = CRTBarrel.Matrix.read encodedRows j.val) :
    CRTBarrel.Matrix.applyOps (ops 66 pivotPlan) (CRTBarrel.Matrix.units 66) = encodedRows :=
  @CRTResidueGroupedBasis.coordinates 66 pivotPlan shape encodedRows encoded_size packed_room packedEncoding basis rows
end

section
attribute [local irreducible] CRTBarrel.Matrix.applyOps ops CRTBarrel.Matrix.units pivotPlan packedEncoding encodedRows
set_option maxHeartbeats 130000 in
theorem coordinates : CRTBarrel.Matrix.applyOps (ops 66 pivotPlan) (CRTBarrel.Matrix.units 66) = encodedRows :=
  coordinates_from basisShape packedBasis packedRows
end

private theorem parities : ∀ i : Fin 20, (paritySources paritySourcesTable i.val).Nodup ∧
    paritySources paritySourcesTable i.val ≠ [] ∧ ∀ q ∈ paritySources paritySourcesTable i.val, q < 46 := by
  intro i; have h := quotientMasks i; exact ⟨h.2.1, h.1, h.2.2.1⟩

private theorem tested : CRTResidueCorrection.MaskOK 66 46 paritySourcesTable encodedRows := by
  intro i; have h := quotientMasks i; exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private theorem rowValue_agrees (x : Nat → Bool) (row dim : Nat) :
    CRTBarrel.rowValue x row dim = CRTBarrel20.rowValue x row dim := by
  induction dim with
  | zero => rfl
  | succ dim ih => simp only [CRTBarrel.rowValue, CRTBarrel20.rowValue, ih]

private theorem frame21 (rs : CRTBarrel.Matrix.Rows) (x : Nat → Bool) (dim slot : Nat) (ph : Bool) :
    CRTResidueCorrection.frameTagged 21 rs x dim slot ph = CRTBarrel20.frame20 rs x dim slot ph := by
  change State.mk ph (CRTBarrel.Matrix.basis rs x dim _) =
    State.mk ph (CRTBarrel20.Matrix20.basis rs x dim _)
  apply congrArg (State.mk ph)
  funext q
  unfold CRTBarrel.Matrix.basis CRTBarrel20.Matrix20.basis
  split
  · exact rowValue_agrees x _ dim
  · rfl

private theorem field_extent : CRTBarrel20.extent20 factors = 46 := by decide +kernel

private theorem field_allowed : ∀ pair ∈ factors, CRTBarrel20.UsedField20 pair.1 := by
  intro pair hp
  unfold CRTBarrel20.UsedField20
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

attribute [local irreducible] run CRTBarrel20.components20 CRTBarrel20.componentRows20 encodedRows in
set_option maxHeartbeats 180000 in
private theorem fields_run (slot : Fin 22) (dim : Nat) (fit : dim ≤ 66-(slot.val-1))
    (mir : Bool) (x : Nat → Bool) (phase : Bool) (tape : List Bool) :
    run (field mir) tape (CRTResidueCorrection.frameTagged 21
      (CRTBarrel.Packed.windowRows (CRTBarrel.Packed.keepPrefix encodedRows 46) dim (CRTBarrel.entryShift mir slot.val)) x dim slot.val phase) =
    CRTResidueCorrection.frameTagged 21
      (CRTBarrel.Packed.windowRows (CRTBarrel.Packed.keepPrefix encodedRows 46) dim (CRTBarrel.exitShift mir slot.val)) x dim slot.val phase := by
  let rs := CRTBarrel.Packed.windowRows (CRTBarrel.Packed.keepPrefix encodedRows 46) dim (CRTBarrel.entryShift mir slot.val)
  let dst := CRTBarrel.Packed.windowRows (CRTBarrel.Packed.keepPrefix encodedRows 46) dim (CRTBarrel.exitShift mir slot.val)
  let S (rows : CRTBarrel.Matrix.Rows) := CRTBarrel20.frame20 rows x dim slot.val phase
  have size : rs.size = 66 := (CRTBarrel.Packed.windowRows_size ..).trans ((CRTBarrel.Packed.keepPrefix_size ..).trans encoded_size)
  have shortSlot : slot.val < 32 := Nat.lt_trans slot.isLt (by decide)
  have small : 0+CRTBarrel20.extent20 factors ≤ rs.size := by rw [size,field_extent]; decide
  have fieldName : field mir = CRTBarrel20.components20 rs.size mir 0 factors :=
    congrArg (fun n => CRTBarrel20.components20 n mir 0 factors) size.symm
  have mapped : run (CRTBarrel20.components20 rs.size mir 0 factors) tape (S rs) =
      S (CRTBarrel20.componentRows20 mir slot.val 0 factors rs) :=
    CRTBarrel20.frame_components20 rs mir 0 slot.val dim factors shortSlot small field_allowed x phase tape
  have result : CRTBarrel20.componentRows20 mir slot.val 0 factors rs = dst :=
    CRTBarrel20.Packed20.componentRows_keepPrefix 66 dim 46 slot mir encodedRows encoded_size
      (by decide) fit factors field_extent (by decide) prefixTable
  have atField : run (field mir) tape (S rs) =
      run (CRTBarrel20.components20 rs.size mir 0 factors) tape (S rs) :=
    congrArg (fun p => run p tape (S rs)) fieldName
  rw [frame21, frame21]
  exact atField.trans (mapped.trans (congrArg S result))

def liveDim (slot : Fin 22) : Nat := min 46 (66-(slot.val-1))

attribute [local irreducible] run CRTBarrel20.components20 CRTBarrel.Matrix.applyOps ops pivotPlan encodedRows in
set_option maxHeartbeats 180000 in
theorem logical_run (slot : Fin 22) (mir : Bool) (x : Nat → Bool) (phase : Bool) (tape : List Bool) :
    run (logicalProgram mir) tape
      (CRTBarrel20.frame20 (CRTBarrel20.plain20 66 (liveDim slot) (CRTBarrel20.entryShift mir slot.val))
        x (liveDim slot) slot.val phase) =
    CRTBarrel20.frame20 (CRTBarrel20.plain20 66 (liveDim slot) (CRTBarrel20.exitShift mir slot.val))
      x (liveDim slot) slot.val phase := by
  let dim := liveDim slot
  have inside : dim ≤ 46 := Nat.min_le_left ..
  have fits : dim ≤ 66-(slot.val-1) := Nat.min_le_right ..
  let inlet := CRTResidueCorrection.frameTagged 21 (CRTBarrel.plain 66 dim (CRTBarrel.entryShift mir slot.val)) x dim slot.val phase
  let outlet := CRTResidueCorrection.frameTagged 21 (CRTBarrel.plain 66 dim (CRTBarrel.exitShift mir slot.val)) x dim slot.val phase
  have typed : run (logicalProgram mir) tape inlet = outlet :=
    run_circuit 66 46 21 95 pivotPlan paritySourcesTable encodedRows encoded_size (by decide) (by decide)
      basisShape coordinates parities tested slot dim inside field x phase tape mir
      (fun b m => fields_run slot dim fits b x phase m)
  dsimp only [inlet, outlet] at typed
  rw [frame21, frame21] at typed
  exact typed

private def correctionCheck (mir : Bool) : Bool :=
  (correctionProgram 66 46 21 95 paritySourcesTable mir).all fun i =>
    CRTBarrel.Placement.physicalBit i && decide (∀ q ∈ i.wires, q < 97)

private theorem correction_checked (mir : Bool) : correctionCheck mir = true := by
  cases mir
  · simp only [correctionCheck, CRTResidueEarly45.m0_wires_lt]; decide +kernel
  · simp only [correctionCheck, CRTResidueEarly45.m0_wires_lt]; decide +kernel

private theorem correction_fits (mir : Bool) : CRTBarrel20.Fits (· < 97)
    (correctionProgram 66 46 21 95 paritySourcesTable mir) :=
  CRTBarrel20.lateResidueFits (correction_checked mir)

private theorem basis_fits : CRTBarrel20.Fits (· < 97) (basisProgram 66 pivotPlan) := by
  intro instr hi
  obtain ⟨⟨a,b⟩, hp, rfl⟩ := List.mem_map.mp hi
  obtain ⟨ha, hb, sep⟩ := ops_bounds 66 pivotPlan basisShape (a,b) hp
  refine ⟨sep, ?_⟩
  intro q hq
  simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> (unfold Wire at *; omega)

private theorem field_fits (mir : Bool) : CRTBarrel20.Fits (· < 97) (field mir) :=
  CRTBarrel20.fitsComponents 66 mir 0 factors (by decide +kernel) field_allowed

theorem program_fits (mir : Bool) : CRTBarrel20.Fits (· < 97) (logicalProgram mir) := by
  have b := basis_fits
  have r := CRTBarrel20.fits_reverse b
  have c := correction_fits mir
  have f := field_fits mir
  cases mir
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append f (CRTBarrel20.fits_append c r))
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append c (CRTBarrel20.fits_append f r))

theorem logical_scope (mir : Bool) : wires (logicalProgram mir) ⊆ Finset.range 97 :=
  fun q hq => Finset.mem_range.mpr (CRTBarrel20.support (program_fits mir) q hq)

private theorem correction_price (mir : Bool) :
    CRTBarrel20.count (correctionProgram 66 46 21 95 paritySourcesTable mir) =
      (if mir then ⟨0, 20, 1328⟩ else ⟨20, 0, 1308⟩) := by
  cases mir <;> rw [CRTBarrel20.correctionProgram_count] <;> decide +kernel

attribute [local irreducible] CRTBarrel20.count in
theorem inner_cost (mir : Bool) :
    CRTBarrel20.count (logicalProgram mir) =
      CRTBarrel20.cadd ⟨0, 0, 1304⟩
        (CRTBarrel20.cadd (CRTBarrel20.partsPrice20 mir factors)
          (CRTBarrel20.cadd (if mir then ⟨0, 20, 1328⟩ else ⟨20, 0, 1308⟩) ⟨0, 0, 1304⟩)) := by
  let P := basisProgram 66 pivotPlan
  let c := correctionProgram 66 46 21 95 paritySourcesTable
  have len : (ops 66 pivotPlan).length = 1304 := by decide +kernel
  have bp : CRTBarrel20.count P = ⟨0, 0, 1304⟩ :=
    (CRTBarrel20.residueBasisPrice 66 pivotPlan).1.trans (congrArg (fun y => (⟨0, 0, y⟩ : CRTBarrel20.Count)) len)
  have brp : CRTBarrel20.count P.reverse = ⟨0, 0, 1304⟩ :=
    (CRTBarrel20.residueBasisPrice 66 pivotPlan).2.trans (congrArg (fun y => (⟨0, 0, y⟩ : CRTBarrel20.Count)) len)
  have fp : CRTBarrel20.count (field mir) = CRTBarrel20.partsPrice20 mir factors :=
    CRTBarrel20.residueFieldPrice 66 mir factors field_allowed
  cases mir
  · change CRTBarrel20.count (P ++ (field false ++ (c false ++ P.reverse))) = _
    rw [CRTBarrel20.count_append, CRTBarrel20.count_append, CRTBarrel20.count_append, bp, brp, fp, correction_price]
  · change CRTBarrel20.count (P ++ (c true ++ (field true ++ P.reverse))) = _
    rw [CRTBarrel20.count_append, CRTBarrel20.count_append, CRTBarrel20.count_append, bp, brp, fp, correction_price]
    decide +kernel

end Inner

def encodedRows : Array Nat := #[
  13255433048055816103839542179049, 18525665464752706843920324009274, 16768921325853743263893396732532, 18206257439498349829369973595321, 16130105275345029234792695904626,
  9103128719749174914684986797660, 6438860191635450928237222630481, 12877720383270901856474445260962, 1609715047908862732059305657620, 3219430095817725464118611315240,
  1962813832611451976511024318001, 3271356387685753294185040530002, 5888441497834355929533072954004, 11122611718131561200229137802008, 714448870578728116694815113793,
  1428897741157456233389630227586, 2857795482314912466779260455172, 5159908509735258620573664710728, 10319817019470517241147329421456, 357224435289364058347407556896,
  20282409603651670423947251286015, 13521606402434446949298167524010, 16225927682921336339157801028812, 10817285121947557559438534019208, 19089326685789807457832707092720,
  12726217790526538305221804728480, 15271461348631845966266165674176, 10180974232421230644177443782784, 951202404470229780507540851713, 1585337340783716300845901419522,
  2853607213410689341522622555140, 5390146958664635422876064826376, 10463226449172527585582949368848, 326975826536641487049467167776, 336884184916539713929754051648,
  356700901676336167690327819392, 396334335195929075211475354880, 475601202235114890253770425856, 16226971538985409011662310080512, 12171533474319147599377368875008,
  4060657344986624774807486464000, 8121314689973249549614972928000, 16242629379946499099229945856000, 12202849156241327774512640425984, 4123288708830985125078029565952,
  8246577417661970250156059131904, 16493154835323940500312118263808, 12703900066996210576676985241600, 5125390530340750729406719197184, 10250781060681501458813438394368,
  219152517711332493679625502720, 438305035422664987359251005440, 876610070845329974718502010880, 1753220141690659949437004021760, 3506440283381319898874008043520,
  7012880566762639797748016087040, 14025761133525279595496032174080, 7769112663398888767044813062144, 15538225326797777534089626124288, 10794041049943884644232000962560,
  1305672496236098864516750639104, 2611344992472197729033501278208, 5222689984944395458067002556416, 10445379969888790916134005112832, 608350336125911408320758939648,
  1216700672251822816641517879296, 2433401344503645633283035758592, 4866802689007291266566071517184, 9733605378014582533132143034368, 19467210756029165066264286068736,
  18652011908406659708581320851456, 17021614213161648993215390416896, 13760818822671627562483529547776, 7239228041691584701019807809536, 14478456083383169402039615619072,
  8674502563114668380131979952128, 17349005126229336760263959904256, 14415600648807003096580668522496, 8548791693962335769214085758976, 17097583387924671538428171517952,
  13912757172197672652909091749888, 7543104740743674881870932213760, 15086209481487349763741864427520, 9890009359323029103536477569024, 19780018718646058207072955138048,
  19277627833640445990198658990080, 18272846063629221556450066694144, 16263282523606772688952882102272, 12244155443561874953958512918528, 4205901283472079483969774551040,
  8411802566944158967939549102080, 16823605133888317935879098204160, 13364800664124965447810945122304, 6447191724598260471674638958592, 12894383449196520943349277917184,
  5506357294741371462751304548352, 11012714589482742925502609096704, 1743019575313815427057966907392, 3486039150627630854115933814784, 6972078301255261708231867629568,
  13944156602510523416463735259136, 7605903601369376408980219232256, 15211807202738752817960438464512, 10141204801825835211973625643008
]

def factors : List (Nat × Nat) := [(11,1), (13,1), (21,1), (31,1), (73,1), (257,1), (2047,1)]

def carryMasks : List Nat := [192400555549, 110014429306, 220009985204, 165069696353, 55218478731, 110554414359, 220805790254, 166665516125, 58451012794, 116993252724, 233700261537, 192450263307, 109979612695, 220075601006, 164971306141, 55265000826, 110527904436, 220877534497, 166590901771, 58501028951]

def carryParityRows : List Nat := [16226971538985409011662310080513, 12171533474319147599377368875011, 4060657344986624774807486464006, 8121314689973249549614972928013, 16242629379946499099229945856026, 12202849156241327774512640426036, 4123288708830985125078029566056, 8246577417661970250156059132113, 16493154835323940500312118264226, 12703900066996210576676985242437, 5125390530340750729406719198858, 10250781060681501458813438397717, 219152517711332493679625509419, 438305035422664987359251018838, 876610070845329974718502037676, 1753220141690659949437004075353, 3506440283381319898874008150707, 7012880566762639797748016301415, 14025761133525279595496032602831, 7769112663398888767044813919647]

def pivotPlan : List (Nat × Nat) := [(104,269501512), (104,540051600), (104,1079054624), (31,2966613747), (104,7812368941), (104,10524154695), (34,28295309481), (27,62435163240), (104,131688912106), (104,270199437806), (32,133962123788), (104,244675753073), (104,127146813914), (104,193408191189), (20,52858591439), (104,147579476534), (18,237079796927), (104,60375037793), (21,165527209231), (34,63191423480), (104,88439688679), (104,84302948824), (104,19320806341), (33,96039547519), (31,12456720229), (104,237663202832), (104,103104698637), (28,65827591409), (30,248782858167), (104,268494484493), (33,199899822747), (104,39310046221), (104,98128489259), (104,103531741456), (104,188141398329), (104,211919533384), (104,188612748001), (104,131274411443), (104,225046811415), (104,450093622830), (104,900187245660), (104,1800374491320), (104,3600748982640), (104,7201497965280), (104,14402995930560), (104,28805991861120), (104,57611983722240), (104,115223967444480), (104,230447934888960), (104,460895869777920), (104,921791739555840), (104,1843583479111680), (104,3687166958223360), (104,7374333916446720), (104,14748667832893440), (104,29497335665786880), (104,58994671331573760), (104,117989342663147520), (104,235978685326295040), (104,471957370652590080), (104,943914741305180160), (104,1887829482610360320), (104,3775658965220720640), (104,7551317930441441280), (104,15102635860882882560), (104,30205271721765765120), (104,60410543443531530240), (104,120821086887063060480), (104,241642173774126120960), (104,483284347548252241920), (104,966568695096504483840), (104,1933137390193008967680), (104,3866274780386017935360), (104,7732549560772035870720), (104,15465099121544071741440), (104,30930198243088143482880), (104,61860396486176286965760), (104,123720792972352573931520), (104,247441585944705147863040), (104,494883171889410295726080), (104,989766343778820591452160), (104,1979532687557641182904320), (104,3959065375115282365808640), (104,7918130750230564731617280), (104,15836261500461129463234560), (104,31672523000922258926469120), (104,63345046001844517852938240), (104,126690092003689035705876480), (104,253380184007378071411752960), (104,506760368014756142823505920), (104,1013520736029512285647011840), (104,2027041472059024571294023680), (104,4054082944118049142588047360), (104,8108165888236098285176094720), (104,16216331776472196570352189440), (104,32432663552944393140704378880), (104,64865327105888786281408757760), (104,129730654211777572562817515520), (104,259461308423555145125635031040), (104,518922616847110290251270062080), (104,1037845233694220580502540124160), (104,2075690467388441161005080248320), (104,4151380934776882322010160496640), (104,8302761869553764644020320993280)]

def packedEncoding : Nat := 0x800000000000000000000000000000000000c00000000000000000000000000000000000600000000000000000000000000000000000b000000000000000000000000000000000005800000000000000000000000000000000002c00000000000000000000000000000000001600000000000000000000000000000000008b0000000000000000000000000000000000458000000000000000000000000000000000a2c000000000000000000000000000000000516000000000000000000000000000000000a8b000000000000000000000000000000000d458000000000000000000000000000000006a2c000000000000000000000000000000003516000000000000000000000000000000009a8b00000000000000000000000000000000cd4580000000000000000000000000000000e6a2c0000000000000000000000000000000f35160000000000000000000000000000000f9a8b00000000000000000000000000000007cd458000000000000000000000000000000be6a2c0000000000000000000000000000005f3516000000000000000000000000000000af9a8b000000000000000000000000000000d7cd458000000000000000000000000000006be6a2c00000000000000000000000000000b5f351600000000000000000000000000000daf9a8b000000000000000000000000000006d7cd4580000000000000000000000000000b6be6a2c00000000000000000000000000005b5f35160000000000000000000000000000adaf9a8b0000000000000000000000000000d6d7cd458000000000000000000000000000eb6be6a2c000000000000000000000000000f5b5f35160000000000000000000000000007adaf9a8b0000000000000000000000000003d6d7cd458000000000000000000000000001eb6be6a2c000000000000000000000000000f5b5f35160000000000000000000000000007adaf9a8b0000000000000000000000000083d6d7cd458000000000000000000000000041eb6be6a2c000000000000000000000000020f5b5f35160000000000000000000000000107adaf9a8b0000000000000000000000000883d6d7cd458000000000000000000000000c41eb6be6a2c000000000000000000000000620f5b5f3516000000000000000000000000b107adaf9a8b0000000000000000000000005883d6d7cd458000000000000000000000002c41eb6be6a2c000000000000000000000001620f5b5f3516000000000000000000000000b107adaf9a8b0000000000000000000000005883d6d7cd458000000000000000000000002c41eb6be6a2c000000000000000000000081620f5b5f3516000000000000000000000040b107adaf9a8b0000000000000000000000a05883d6d7cd458000000000000000000000d02c41eb6be6a2c000000000000000000000681620f5b5f3516000000000000000000000340b107adaf9a8b0000000000000000000009a05883d6d7cd45800000000000000000000cd02c41eb6be6a2c000000000000000000006681620f5b5f3516000000000000000000003340b107adaf9a8b0000000000000000000099a05883d6d7cd4580000000000000000000ccd02c41eb6be6a2c00000000000000000000600c0180300600c018030060000000000000500a0140280500a01402805000000000000048090120240480901202404800000000000044088110220440881102204400000000000042084108210420841082104200000000000841082104208410821042084100000000000440881102204408811022044080000000000240480901202404809012024040000000000140280500a0140280500a0140200000000000c0180300600c0180300600c010000000000808080808080808080808080800000000000c0c0c0c0c0c0c0c0c0c0c0c0c00000000000a0a0a0a0a0a0a0a0a0a0a0a0a00000000000f0f0f0f0f0f0f0f0f0f0f0f0f00000000000888888888888888888888888880000000000cccccccccccccccccccccccccc0000000000aaaaaaaaaaaaaaaaaaaaaaaaaa0000000000ffffffffffffffffffffffffff00000000000482412090482412090482412000000000008241209048241209048241209000000000004120904824120904824120904800000000002412090482412090482412090400000000001209048241209048241209048200000000000904824120904824120904824100000000008c6318c6318c6318c6318c631800000000004a5294a5294a5294a5294a52940000000000294a5294a5294a5294a5294a52000000000018c6318c6318c6318c6318c631000000000028a28a28a28a28a28a28a28a280000000000145145145145145145145145140000000000a28a28a28a28a28a28a28a28a2000000000051451451451451451451451451000000000072e5cb972e5cb972e5cb972e5c0000000000cb972e5cb972e5cb972e5cb9720000000000e5cb972e5cb972e5cb972e5cb90000000000d3a74e9d3a74e9d3a74e9d3a740000000000e9d3a74e9d3a74e9d3a74e9d3a0000000000a74e9d3a74e9d3a74e9d3a74e9

theorem prefixTable :
    CRTBarrel20.Packed20.residueTable 104 encodedRows 0 factors = true := by
  decide +kernel

theorem basisShape : ∀ v ∈ pivotPlan.zipIdx,
    v.2 < 104 ∧ (v.1.1 < 104 → v.1.1 ≠ v.2) ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

theorem packedBasis :
    pivotPlan.zipIdx.reverse.foldl (quickStep 104) (identityWord CRTBarrel.Packed.width 104) =
      packedEncoding := by
  decide +kernel

theorem packedRows : ∀ j : Fin 104,
    digit CRTBarrel.Packed.width packedEncoding j.val = CRTBarrel.Matrix.read encodedRows j.val := by
  decide +kernel

def field (mir : Bool) : Program := CRTBarrel20.components20 104 mir 0 factors

def logicalProgram (mir : Bool) : Program :=
  twoLevelCircuit 104 38 pivotPlan field Inner.logicalProgram
    (carryProgram 104 38 20 133 carryMasks) mir

def bounds (mir : Bool) : CRTBarrel20.Count :=
  if mir then ⟨186, 40, 13065⟩ else ⟨206, 20, 13045⟩

private theorem encoded_size : encodedRows.size = 104 := rfl
private theorem packed_room : 104 ≤ CRTBarrel.Packed.width := by decide

section
attribute [local irreducible] CRTBarrel.Matrix.applyOps ops CRTBarrel.Matrix.units pivotPlan packedEncoding encodedRows
set_option maxHeartbeats 130000 in
private theorem coordinates_from
    (shape : CRTResidueGroupedBasis.Good 104 pivotPlan)
    (basis : pivotPlan.zipIdx.reverse.foldl (quickStep 104) (identityWord CRTBarrel.Packed.width 104) = packedEncoding)
    (rows : ∀ j : Fin 104, digit CRTBarrel.Packed.width packedEncoding j.val = CRTBarrel.Matrix.read encodedRows j.val) :
    CRTBarrel.Matrix.applyOps (ops 104 pivotPlan) (CRTBarrel.Matrix.units 104) = encodedRows :=
  @CRTResidueGroupedBasis.coordinates 104 pivotPlan shape encodedRows encoded_size packed_room packedEncoding basis rows
end

section
attribute [local irreducible] CRTBarrel.Matrix.applyOps ops CRTBarrel.Matrix.units pivotPlan packedEncoding encodedRows
set_option maxHeartbeats 130000 in
theorem coordinates : CRTBarrel.Matrix.applyOps (ops 104 pivotPlan) (CRTBarrel.Matrix.units 104) = encodedRows :=
  coordinates_from basisShape packedBasis packedRows
end

private theorem field_extent : CRTBarrel20.extent20 factors = 38 := by decide +kernel

private theorem field_allowed : ∀ pair ∈ factors, CRTBarrel20.UsedField20 pair.1 := by
  intro pair hp
  unfold CRTBarrel20.UsedField20
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem carry_taps_ne : ∀ i : Fin 20, carryTaps 38 carryMasks i.val ≠ [] := by decide +kernel

def liveDim (slot : Fin 22) : Nat := min 84 (104-(slot.val-1))

private theorem parity_cert : ∀ i : Fin 20,
    (carryTaps 38 carryMasks i.val).foldr (fun q z => CRTBarrel20.Matrix20.read encodedRows q ^^^ z) 0 =
      carryParityRows.getD i.val 0 := by
  decide +kernel

private theorem quot_zero_cert : ∀ (slot : Fin 22) (i : Fin 66),
    liveDim slot - 38 ≤ i.val →
      CRTBarrel20.clipShift (liveDim slot) 0 (CRTBarrel20.Matrix20.read encodedRows (38 + i.val)) = 0 := by
  decide +kernel

private theorem quot_carry_cert : ∀ (slot : Fin 22) (i : Fin 20),
    CRTBarrel20.clipShift (liveDim slot) (slot.val - 1) (CRTBarrel20.Matrix20.read encodedRows (38 + i.val)) =
      (if slot.val - 1 ≤ i.val then
        CRTBarrel20.clipShift (liveDim slot) 0 (CRTBarrel20.Matrix20.read encodedRows (38 + (i.val - (slot.val - 1))))
      else 0) ^^^
      (if i.val < slot.val - 1 then
        CRTBarrel20.clipShift (liveDim slot) (slot.val - 1) (carryParityRows.getD i.val 0)
      else 0) := by
  decide +kernel

private theorem quot_high_cert : ∀ (slot : Fin 22) (i : Fin 46),
    CRTBarrel20.clipShift (liveDim slot) (slot.val - 1) (CRTBarrel20.Matrix20.read encodedRows (38 + 20 + i.val)) =
      CRTBarrel20.clipShift (liveDim slot) 0 (CRTBarrel20.Matrix20.read encodedRows (38 + (20 + i.val - (slot.val - 1)))) := by
  decide +kernel

private theorem dim_eq_inner (slot : Fin 22) : liveDim slot - 38 = Inner.liveDim slot := by
  unfold liveDim Inner.liveDim; omega

theorem logical_run (slot : Fin 22) (mir : Bool) (x : Nat → Bool) (phase : Bool) (tape : List Bool) :
    run (logicalProgram mir) tape
      (CRTBarrel20.frame20 (CRTBarrel20.plain20 104 (liveDim slot) (CRTBarrel20.entryShift mir slot.val))
        x (liveDim slot) slot.val phase) =
    CRTBarrel20.frame20 (CRTBarrel20.plain20 104 (liveDim slot) (CRTBarrel20.exitShift mir slot.val))
      x (liveDim slot) slot.val phase := by
  have hCoord20 : CRTBarrel20.Matrix20.applyOps (ops 104 pivotPlan) (CRTBarrel20.Matrix20.units 104) = encodedRows := by
    rw [TwoLevel20.applyOps20_eq, TwoLevel20.units20_eq]; exact coordinates
  exact TwoLevel20.run_twoLevel 104 38 (by decide) (by decide) encodedRows encoded_size
    factors field_extent field_allowed prefixTable (ops 104 pivotPlan) hCoord20
    (ops_bounds 104 pivotPlan basisShape) carryMasks carryParityRows liveDim
    (fun s => ⟨by unfold liveDim; omega, Nat.min_le_right ..⟩)
    carry_taps_ne parity_cert quot_zero_cert quot_carry_cert quot_high_cert
    Inner.logicalProgram Inner.logical_scope
    (fun s b y ph t => by rw [dim_eq_inner s]; exact Inner.logical_run s b y ph t)
    slot mir x phase tape

private theorem basis_fits : CRTBarrel20.Fits (· < 135) (basisProgram 104 pivotPlan) := by
  intro instr hi
  obtain ⟨⟨a,b⟩, hp, rfl⟩ := List.mem_map.mp hi
  obtain ⟨ha, hb, sep⟩ := ops_bounds 104 pivotPlan basisShape (a,b) hp
  refine ⟨sep, ?_⟩
  intro q hq
  simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> (unfold Wire at *; omega)

private theorem field_fits (mir : Bool) : CRTBarrel20.Fits (· < 135) (field mir) :=
  CRTBarrel20.fitsComponents 104 mir 0 factors (by decide +kernel) field_allowed

private theorem inner_fits (mir : Bool) :
    CRTBarrel20.Fits (· < 135) (renameProgram (· + 38) (Inner.logicalProgram mir)) :=
  CRTBarrel20.fits_rename (Inner.program_fits mir)
    (fun _ hq => by unfold Wire at *; omega)
    (fun _ _ _ _ h => Nat.add_right_cancel h)

private theorem carry_fits (mir : Bool) :
    CRTBarrel20.Fits (· < 135) (carryProgram 104 38 20 133 carryMasks mir) :=
  TwoLevel20.fits_of_placement
    (CRTBarrel.Placement.carryProgram_fits 104 38 20 133 135 carryMasks mir
      (by decide) (by decide) (by decide) carry_taps_ne)

theorem program_fits (mir : Bool) : CRTBarrel20.Fits (· < 135) (logicalProgram mir) := by
  have b := basis_fits
  have r := CRTBarrel20.fits_reverse b
  have c := carry_fits mir
  have f := field_fits mir
  have inn := inner_fits mir
  cases mir
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append f (CRTBarrel20.fits_append inn c)) r)
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append c (CRTBarrel20.fits_append inn f)) r)

private theorem carry_price (mir : Bool) :
    CRTBarrel20.count (carryProgram 104 38 20 133 carryMasks mir) = ⟨20, 0, 1278⟩ := by
  rw [TwoLevel20.carryProgram_count20]
  have hc : carrySlotsCalc 38 20 carryMasks = 1278 := by decide +kernel
  rw [hc]

attribute [local irreducible] CRTBarrel20.count in
theorem costs (mir : Bool) : CRTBarrel20.count (logicalProgram mir) = bounds mir := by
  let P := basisProgram 104 pivotPlan
  let c := carryProgram 104 38 20 133 carryMasks
  have len : (ops 104 pivotPlan).length = 2080 := by decide +kernel
  have bp : CRTBarrel20.count P = ⟨0, 0, 2080⟩ :=
    (CRTBarrel20.residueBasisPrice 104 pivotPlan).1.trans (congrArg (fun y => (⟨0, 0, y⟩ : CRTBarrel20.Count)) len)
  have brp : CRTBarrel20.count P.reverse = ⟨0, 0, 2080⟩ :=
    (CRTBarrel20.residueBasisPrice 104 pivotPlan).2.trans (congrArg (fun y => (⟨0, 0, y⟩ : CRTBarrel20.Count)) len)
  have fp : CRTBarrel20.count (field mir) = CRTBarrel20.partsPrice20 mir factors :=
    CRTBarrel20.residueFieldPrice 104 mir factors field_allowed
  have inr : CRTBarrel20.count (renameProgram (· + 38) (Inner.logicalProgram mir)) =
      CRTBarrel20.count (Inner.logicalProgram mir) :=
    CRTBarrel20.count_rename (· + 38) _
  have inc := Inner.inner_cost mir
  cases mir
  · change CRTBarrel20.count (P ++ ((field false ++ (renameProgram (· + 38) (Inner.logicalProgram false) ++ c false)) ++ P.reverse)) = _
    rw [CRTBarrel20.count_append, CRTBarrel20.count_append, CRTBarrel20.count_append,
      CRTBarrel20.count_append, bp, brp, fp, inr, inc, carry_price]
    decide +kernel
  · change CRTBarrel20.count (P ++ ((c true ++ (renameProgram (· + 38) (Inner.logicalProgram true) ++ field true)) ++ P.reverse)) = _
    rw [CRTBarrel20.count_append, CRTBarrel20.count_append, CRTBarrel20.count_append,
      CRTBarrel20.count_append, bp, brp, fp, inr, inc, carry_price]
    decide +kernel

theorem width_at_start : Shadow20.liveW20 185 = 104 := by decide +kernel
end ECDSAAdd.Entrant.StairPacket.CRTResidueEarly185
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
namespace ECDSAAdd.Entrant.StairPacket.CRTResidueEarly205
open CRTBarrel.Packed CRTBarrel20 CRTResidueGroupedBasis CRTResidueCorrection CRTResidueEarlyLogic
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Inner

def encodedRows : Array Nat := #[
  2156671307137318286569, 539167826784329571642, 1078335653568659143284, 1710463450488217951417, 1059743659541613295986,
  855231725244108975708, 1643972120428908443025, 1976383946129730510514, 1591584650824638414180, 821986060214454221512,
  1274289368393396327505, 187395495351970048162, 1499163962815760385300, 637144684196698163752, 868392566989075815153,
  1736785133978151630306, 1112387026521480653764, 1614787904211949211000, 1828012832078572340785, 685504812029464627794,
  761672013366071808660, 914006416039286170392, 608551638848755800129, 1789904669790140573890, 1218626098145458540932,
  76068954856094475016, 152137909712188950032, 304275819424377900064, 600692409758369743425, 1201384819516739486850,
  41586397598656366852, 665382361578501869640, 1330764723157003739280, 300346204879184871712, 2361183241434822606847,
  787061080478274202282, 1416709944860893564108, 157412216095654840456, 2083396977736608182512, 601870238012797919392,
  1194480933902322024640, 9259542123273814144, 110734534038956018689, 184557556731593364482, 332203602116868056068,
  627495692887417439240, 1218079874428516205584, 38064996075891131424, 39218480805463589952, 41525450264608507008,
  46139389182898341120, 55367267019478009344, 1385744094543019507712, 410304947651216408576, 820609895302432817152,
  1641219790604865634304, 921256339774908661760, 1842512679549817323520, 1323842117664812040192, 286500993894801473536,
  573001987789602947072, 1146003975579205894144, 2292007951158411788288, 2222832660882000969728, 2084482080329179332608,
  1807780919223536058368, 1254378597012249509888, 147573952589676412928, 295147905179352825856, 590295810358705651712,
  1180591620717411303424
]

def factors : List (Nat × Nat) := [(11,1), (13,1), (19,1), (21,1), (25,1), (31,1), (67,1), (73,1), (257,1), (2047,1)]

def paritySourcesTable : List (List Nat) := [[0, 1, 2, 5, 8, 9, 11, 16, 17, 18, 19, 23, 24, 27, 30, 31, 34, 37, 38, 39, 40, 41, 43, 44, 47, 48, 50, 51], [1, 2, 3, 6, 9, 10, 12, 17, 19, 20, 22, 24, 25, 28, 31, 32, 35, 36, 37, 39, 41, 44, 45, 48, 49, 51], [0, 2, 4, 7, 11, 13, 14, 20, 21, 22, 23, 25, 26, 29, 32, 33, 34, 35, 37, 40, 41, 42, 45, 46, 49, 50], [1, 3, 5, 8, 12, 15, 21, 22, 23, 24, 26, 27, 28, 30, 33, 34, 36, 37, 41, 42, 43, 46, 47, 50, 51], [2, 3, 4, 9, 13, 16, 18, 23, 24, 25, 27, 29, 31, 35, 36, 38, 39, 40, 41, 43, 44, 47, 48, 51], [0, 3, 4, 5, 6, 10, 14, 17, 18, 19, 22, 24, 25, 26, 30, 32, 36, 39, 41, 42, 44, 45, 48, 49], [0, 1, 4, 5, 6, 7, 11, 14, 15, 19, 20, 22, 23, 25, 26, 27, 28, 31, 33, 34, 35, 36, 40, 41, 42, 43, 45, 46, 49, 50], [0, 1, 2, 5, 6, 7, 8, 10, 12, 15, 16, 20, 21, 23, 24, 26, 27, 28, 29, 32, 34, 36, 41, 43, 44, 46, 47, 50, 51], [1, 2, 3, 6, 7, 8, 9, 11, 13, 14, 16, 17, 21, 22, 24, 25, 27, 29, 30, 33, 34, 37, 38, 39, 40, 41, 44, 45, 47, 48, 51], [0, 2, 4, 7, 8, 9, 12, 15, 17, 18, 23, 25, 26, 30, 31, 35, 36, 37, 39, 41, 42, 45, 46, 48, 49], [1, 3, 5, 6, 8, 9, 13, 14, 16, 18, 19, 24, 26, 27, 28, 31, 32, 34, 35, 37, 40, 41, 42, 43, 46, 47, 49, 50], [2, 3, 4, 7, 9, 10, 14, 15, 17, 19, 20, 22, 25, 27, 29, 32, 33, 34, 36, 37, 41, 43, 44, 47, 48, 50, 51], [0, 3, 4, 5, 6, 8, 11, 14, 15, 16, 20, 21, 23, 26, 28, 30, 33, 35, 36, 38, 39, 40, 41, 44, 45, 48, 49, 51], [0, 1, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 21, 24, 27, 29, 31, 36, 39, 41, 42, 45, 46, 49, 50], [0, 1, 2, 5, 7, 8, 11, 13, 15, 16, 17, 18, 22, 25, 30, 32, 34, 35, 36, 40, 41, 42, 43, 46, 47, 50, 51], [1, 2, 3, 8, 9, 12, 16, 17, 18, 19, 22, 23, 26, 28, 31, 33, 34, 36, 41, 43, 44, 47, 48, 51], [0, 2, 4, 6, 9, 13, 17, 19, 20, 22, 23, 24, 27, 28, 29, 32, 34, 37, 38, 39, 40, 41, 42, 44, 45, 48, 49], [1, 3, 5, 7, 10, 14, 20, 21, 23, 24, 25, 29, 30, 33, 35, 36, 37, 39, 41, 42, 43, 45, 46, 49, 50], [2, 3, 4, 8, 11, 15, 21, 24, 25, 26, 30, 31, 34, 35, 37, 40, 41, 43, 44, 46, 47, 50, 51]]

def pivotPlan : List (Nat × Nat) := [(71,4415499289672), (71,8848178448528), (71,17679177027872), (45,48604851924723), (71,127997932282797), (71,172427801474119), (71,463590358993065), (71,571716817751553), (71,1598313711292523), (51,4426947614060014), (71,3329470686537994), (71,1771906450301331), (14,1514421249853787), (71,165079046229983), (34,3713040478677825), (71,413905021972404), (19,2455755174988295), (44,4101972040926211), (71,2541622092911307), (22,3314621296716644), (71,2293047511594944), (71,1741173761174870), (71,3597053272786639), (71,2926881841322774), (48,510998447347097), (35,55840703140043), (71,3151860434585501), (35,345423589163759), (71,86136751562521), (50,1945232701318073), (71,3603194529323752), (71,3528557461943603), (40,3389933403888199), (71,73981393651052), (71,1421199072710706), (51,3878557352597681), (71,1534652575128895), (49,2030852613875645), (47,439919796275571), (71,3022826414273291), (50,4372616484922664), (71,946143123039689), (46,2906278861004300), (71,2961122111177131), (45,3635186448591777), (71,2254142460568951), (50,1459053033308038), (71,2603386302354019), (71,1186277246679142), (71,2727273451221416), (71,108836012047486), (71,1975011987657827), (71,533748124730355), (71,1067496249460710), (71,2134992498921420), (71,4269984997842840), (71,8539969995685680), (71,17079939991371360), (71,34159879982742720), (71,68319759965485440), (71,136639519930970880), (71,273279039861941760), (71,546558079723883520), (71,1093116159447767040), (71,2186232318895534080), (71,4372464637791068160), (71,8744929275582136320), (71,17489858551164272640), (71,34979717102328545280), (71,69959434204657090560), (71,139918868409314181120)]

def packedEncoding : Nat := 0x4000000000000000000000000000000000002000000000000000000000000000000000001000000000000000000000000000000000000800000000000000000000000000000000004400000000000000000000000000000000006200000000000000000000000000000000007100000000000000000000000000000000007880000000000000000000000000000000007c40000000000000000000000000000000003e20000000000000000000000000000000001f10000000000000000000000000000000000f880000000000000000000000000000000047c40000000000000000000000000000000063e20000000000000000000000000000000031f10000000000000000000000000000000058f8800000000000000000000000000000002c7c40000000000000000000000000000000163e200000000000000000000000000000004b1f100000000000000000000000000000000300600c01803006000000000000000000000280500a01402805000000000000000000000240480901202404800000000000000000000220440881102204400000000000000000000210420841082104200000000000000000004208410821042084100000000000000000002204408811022044080000000000000000001202404809012024040000000000000000000a0140280500a014020000000000000000000600c0180300600c0100000000000000000000808080808080808000000000000000000040c0c0c0c0c0c0c0c000000000000000000020a0a0a0a0a0a0a0a000000000000000000070f0f0f0f0f0f0f0f00000000000000000000888888888888888880000000000000000004ccccccccccccccccc0000000000000000002aaaaaaaaaaaaaaaaa0000000000000000007fffffffffffffffff000000000000000000104824120904824120000000000000000000482412090482412090000000000000000000241209048241209048000000000000000000024120904824120904000000000000000000412090482412090482000000000000000000209048241209048241000000000000000000107eacdda4e2f28c20000000000000000000083f566ed271794610000000000000000000041fab376938bca308000000000000000000420fd59bb49c5e51840000000000000000006107eacdda4e2f28c200000000000000000020fd59bb49c5e51841000000000000000000318c6318c6318c6318000000000000000000294a5294a5294a529400000000000000000025294a5294a5294a520000000000000000006318c6318c6318c6310000000000000000005789af135e26bc4d780000000000000000003c4d789af135e26bc40000000000000000005e26bc4d789af135e20000000000000000002f135e26bc4d789af1000000000000000000228a28a28a28a28a280000000000000000005145145145145145140000000000000000000a28a28a28a28a28a20000000000000000004514514514514514510000000000000000002c8f591eb23d647ac80000000000000000005647ac8f591eb23d640000000000000000006b23d647ac8f591eb2000000000000000000591eb23d647ac8f5910000000000000000002e5cb972e5cb972e5c0000000000000000003972e5cb972e5cb9720000000000000000005cb972e5cb972e5cb90000000000000000003a74e9d3a74e9d3a740000000000000000001d3a74e9d3a74e9d3a00000000000000000074e9d3a74e9d3a74e9

theorem prefixTable :
    CRTBarrel20.Packed20.residueTable 71 encodedRows 0 factors = true := by
  decide +kernel

private theorem quotientMasksCheck : ∀ i : Fin 19,
    let sites := paritySourcesTable.getD i.val []
    let q := CRTBarrel.Matrix.read encodedRows (52+i.val)
    let mix := sites.foldl (fun x j => x ^^^ CRTBarrel.Matrix.read encodedRows j) 0
    sites ≠ [] ∧ PeakNodup.nodupMask sites 0 = true ∧ (∀ j ∈ sites, j < 52) ∧
      q &&& (2^(52+i.val)-1) = 0 ∧ q ^^^ mix < 2^(i.val+1) := by
  decide +kernel

theorem quotientMasks : ∀ i : Fin 19,
    let sites := paritySourcesTable.getD i.val []
    let q := CRTBarrel.Matrix.read encodedRows (52+i.val)
    let mix := sites.foldl (fun x j => x ^^^ CRTBarrel.Matrix.read encodedRows j) 0
    sites ≠ [] ∧ sites.Nodup ∧ (∀ j ∈ sites, j < 52) ∧
      q &&& (2^(52+i.val)-1) = 0 ∧ q ^^^ mix < 2^(i.val+1) := by
  intro i
  have h := quotientMasksCheck i
  exact ⟨h.1, PeakNodup.nodup_of_mask _ h.2.1, h.2.2⟩

theorem basisShape : ∀ v ∈ pivotPlan.zipIdx,
    v.2 < 71 ∧ (v.1.1 < 71 → v.1.1 ≠ v.2) ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

theorem packedBasis :
    pivotPlan.zipIdx.reverse.foldl (quickStep 71) (identityWord CRTBarrel.Packed.width 71) =
      packedEncoding := by
  decide +kernel

theorem packedRows : ∀ j : Fin 71,
    digit CRTBarrel.Packed.width packedEncoding j.val = CRTBarrel.Matrix.read encodedRows j.val := by
  decide +kernel

def field (mir : Bool) : Program := CRTBarrel20.components20 71 mir 0 factors

def logicalProgram (mir : Bool) : Program :=
  circuit 71 52 21 100 pivotPlan paritySourcesTable field mir

private theorem encoded_size : encodedRows.size = 71 := rfl
private theorem packed_room : 71 ≤ CRTBarrel.Packed.width := by decide

section
attribute [local irreducible] CRTBarrel.Matrix.applyOps ops CRTBarrel.Matrix.units pivotPlan packedEncoding encodedRows
set_option maxHeartbeats 130000 in
private theorem coordinates_from
    (shape : CRTResidueGroupedBasis.Good 71 pivotPlan)
    (basis : pivotPlan.zipIdx.reverse.foldl (quickStep 71) (identityWord CRTBarrel.Packed.width 71) = packedEncoding)
    (rows : ∀ j : Fin 71, digit CRTBarrel.Packed.width packedEncoding j.val = CRTBarrel.Matrix.read encodedRows j.val) :
    CRTBarrel.Matrix.applyOps (ops 71 pivotPlan) (CRTBarrel.Matrix.units 71) = encodedRows :=
  @CRTResidueGroupedBasis.coordinates 71 pivotPlan shape encodedRows encoded_size packed_room packedEncoding basis rows
end

section
attribute [local irreducible] CRTBarrel.Matrix.applyOps ops CRTBarrel.Matrix.units pivotPlan packedEncoding encodedRows
set_option maxHeartbeats 130000 in
theorem coordinates : CRTBarrel.Matrix.applyOps (ops 71 pivotPlan) (CRTBarrel.Matrix.units 71) = encodedRows :=
  coordinates_from basisShape packedBasis packedRows
end

private theorem parities : ∀ i : Fin 19, (paritySources paritySourcesTable i.val).Nodup ∧
    paritySources paritySourcesTable i.val ≠ [] ∧ ∀ q ∈ paritySources paritySourcesTable i.val, q < 52 := by
  intro i; have h := quotientMasks i; exact ⟨h.2.1, h.1, h.2.2.1⟩

private theorem tested : CRTResidueCorrection.MaskOK 71 52 paritySourcesTable encodedRows := by
  intro i; have h := quotientMasks i; exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private theorem rowValue_agrees (x : Nat → Bool) (row dim : Nat) :
    CRTBarrel.rowValue x row dim = CRTBarrel20.rowValue x row dim := by
  induction dim with
  | zero => rfl
  | succ dim ih => simp only [CRTBarrel.rowValue, CRTBarrel20.rowValue, ih]

private theorem frame21 (rs : CRTBarrel.Matrix.Rows) (x : Nat → Bool) (dim slot : Nat) (ph : Bool) :
    CRTResidueCorrection.frameTagged 21 rs x dim slot ph = CRTBarrel20.frame20 rs x dim slot ph := by
  change State.mk ph (CRTBarrel.Matrix.basis rs x dim _) =
    State.mk ph (CRTBarrel20.Matrix20.basis rs x dim _)
  apply congrArg (State.mk ph)
  funext q
  unfold CRTBarrel.Matrix.basis CRTBarrel20.Matrix20.basis
  split
  · exact rowValue_agrees x _ dim
  · rfl

private theorem field_extent : CRTBarrel20.extent20 factors = 52 := by decide +kernel

private theorem field_allowed : ∀ pair ∈ factors, CRTBarrel20.UsedField20 pair.1 := by
  intro pair hp
  unfold CRTBarrel20.UsedField20
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

attribute [local irreducible] run CRTBarrel20.components20 CRTBarrel20.componentRows20 encodedRows in
set_option maxHeartbeats 180000 in
private theorem fields_run (slot : Fin 22) (dim : Nat) (fit : dim ≤ 71-(slot.val-1))
    (mir : Bool) (x : Nat → Bool) (phase : Bool) (tape : List Bool) :
    run (field mir) tape (CRTResidueCorrection.frameTagged 21
      (CRTBarrel.Packed.windowRows (CRTBarrel.Packed.keepPrefix encodedRows 52) dim (CRTBarrel.entryShift mir slot.val)) x dim slot.val phase) =
    CRTResidueCorrection.frameTagged 21
      (CRTBarrel.Packed.windowRows (CRTBarrel.Packed.keepPrefix encodedRows 52) dim (CRTBarrel.exitShift mir slot.val)) x dim slot.val phase := by
  let rs := CRTBarrel.Packed.windowRows (CRTBarrel.Packed.keepPrefix encodedRows 52) dim (CRTBarrel.entryShift mir slot.val)
  let dst := CRTBarrel.Packed.windowRows (CRTBarrel.Packed.keepPrefix encodedRows 52) dim (CRTBarrel.exitShift mir slot.val)
  let S (rows : CRTBarrel.Matrix.Rows) := CRTBarrel20.frame20 rows x dim slot.val phase
  have size : rs.size = 71 := (CRTBarrel.Packed.windowRows_size ..).trans ((CRTBarrel.Packed.keepPrefix_size ..).trans encoded_size)
  have shortSlot : slot.val < 32 := Nat.lt_trans slot.isLt (by decide)
  have small : 0+CRTBarrel20.extent20 factors ≤ rs.size := by rw [size,field_extent]; decide
  have fieldName : field mir = CRTBarrel20.components20 rs.size mir 0 factors :=
    congrArg (fun n => CRTBarrel20.components20 n mir 0 factors) size.symm
  have mapped : run (CRTBarrel20.components20 rs.size mir 0 factors) tape (S rs) =
      S (CRTBarrel20.componentRows20 mir slot.val 0 factors rs) :=
    CRTBarrel20.frame_components20 rs mir 0 slot.val dim factors shortSlot small field_allowed x phase tape
  have result : CRTBarrel20.componentRows20 mir slot.val 0 factors rs = dst :=
    CRTBarrel20.Packed20.componentRows_keepPrefix 71 dim 52 slot mir encodedRows encoded_size
      (by decide) fit factors field_extent (by decide) prefixTable
  have atField : run (field mir) tape (S rs) =
      run (CRTBarrel20.components20 rs.size mir 0 factors) tape (S rs) :=
    congrArg (fun p => run p tape (S rs)) fieldName
  rw [frame21, frame21]
  exact atField.trans (mapped.trans (congrArg S result))

def liveDim (slot : Fin 22) : Nat := min 52 (71-(slot.val-1))

attribute [local irreducible] run CRTBarrel20.components20 CRTBarrel.Matrix.applyOps ops pivotPlan encodedRows in
set_option maxHeartbeats 180000 in
theorem logical_run (slot : Fin 22) (mir : Bool) (x : Nat → Bool) (phase : Bool) (tape : List Bool) :
    run (logicalProgram mir) tape
      (CRTBarrel20.frame20 (CRTBarrel20.plain20 71 (liveDim slot) (CRTBarrel20.entryShift mir slot.val))
        x (liveDim slot) slot.val phase) =
    CRTBarrel20.frame20 (CRTBarrel20.plain20 71 (liveDim slot) (CRTBarrel20.exitShift mir slot.val))
      x (liveDim slot) slot.val phase := by
  let dim := liveDim slot
  have inside : dim ≤ 52 := Nat.min_le_left ..
  have fits : dim ≤ 71-(slot.val-1) := Nat.min_le_right ..
  let inlet := CRTResidueCorrection.frameTagged 21 (CRTBarrel.plain 71 dim (CRTBarrel.entryShift mir slot.val)) x dim slot.val phase
  let outlet := CRTResidueCorrection.frameTagged 21 (CRTBarrel.plain 71 dim (CRTBarrel.exitShift mir slot.val)) x dim slot.val phase
  have typed : run (logicalProgram mir) tape inlet = outlet :=
    run_circuit 71 52 21 100 pivotPlan paritySourcesTable encodedRows encoded_size (by decide) (by decide)
      basisShape coordinates parities tested slot dim inside field x phase tape mir
      (fun b m => fields_run slot dim fits b x phase m)
  dsimp only [inlet, outlet] at typed
  rw [frame21, frame21] at typed
  exact typed

private def correctionCheck (mir : Bool) : Bool :=
  (correctionProgram 71 52 21 100 paritySourcesTable mir).all fun i =>
    CRTBarrel.Placement.physicalBit i && decide (∀ q ∈ i.wires, q < 102)

private theorem correction_checked (mir : Bool) : correctionCheck mir = true := by
  cases mir
  · simp only [correctionCheck, CRTResidueEarly45.m0_wires_lt]; decide +kernel
  · simp only [correctionCheck, CRTResidueEarly45.m0_wires_lt]; decide +kernel

private theorem correction_fits (mir : Bool) : CRTBarrel20.Fits (· < 102)
    (correctionProgram 71 52 21 100 paritySourcesTable mir) :=
  CRTBarrel20.lateResidueFits (correction_checked mir)

private theorem basis_fits : CRTBarrel20.Fits (· < 102) (basisProgram 71 pivotPlan) := by
  intro instr hi
  obtain ⟨⟨a,b⟩, hp, rfl⟩ := List.mem_map.mp hi
  obtain ⟨ha, hb, sep⟩ := ops_bounds 71 pivotPlan basisShape (a,b) hp
  refine ⟨sep, ?_⟩
  intro q hq
  simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> (unfold Wire at *; omega)

private theorem field_fits (mir : Bool) : CRTBarrel20.Fits (· < 102) (field mir) :=
  CRTBarrel20.fitsComponents 71 mir 0 factors (by decide +kernel) field_allowed

theorem program_fits (mir : Bool) : CRTBarrel20.Fits (· < 102) (logicalProgram mir) := by
  have b := basis_fits
  have r := CRTBarrel20.fits_reverse b
  have c := correction_fits mir
  have f := field_fits mir
  cases mir
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append f (CRTBarrel20.fits_append c r))
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append c (CRTBarrel20.fits_append f r))

theorem logical_scope (mir : Bool) : wires (logicalProgram mir) ⊆ Finset.range 102 :=
  fun q hq => Finset.mem_range.mpr (CRTBarrel20.support (program_fits mir) q hq)

private theorem correction_price (mir : Bool) :
    CRTBarrel20.count (correctionProgram 71 52 21 100 paritySourcesTable mir) =
      (if mir then ⟨0, 19, 1424⟩ else ⟨19, 0, 1405⟩) := by
  cases mir <;> rw [CRTBarrel20.correctionProgram_count] <;> decide +kernel

attribute [local irreducible] CRTBarrel20.count in
theorem inner_cost (mir : Bool) :
    CRTBarrel20.count (logicalProgram mir) =
      CRTBarrel20.cadd ⟨0, 0, 1862⟩
        (CRTBarrel20.cadd (CRTBarrel20.partsPrice20 mir factors)
          (CRTBarrel20.cadd (if mir then ⟨0, 19, 1424⟩ else ⟨19, 0, 1405⟩) ⟨0, 0, 1862⟩)) := by
  let P := basisProgram 71 pivotPlan
  let c := correctionProgram 71 52 21 100 paritySourcesTable
  have len : (ops 71 pivotPlan).length = 1862 := by decide +kernel
  have bp : CRTBarrel20.count P = ⟨0, 0, 1862⟩ :=
    (CRTBarrel20.residueBasisPrice 71 pivotPlan).1.trans (congrArg (fun y => (⟨0, 0, y⟩ : CRTBarrel20.Count)) len)
  have brp : CRTBarrel20.count P.reverse = ⟨0, 0, 1862⟩ :=
    (CRTBarrel20.residueBasisPrice 71 pivotPlan).2.trans (congrArg (fun y => (⟨0, 0, y⟩ : CRTBarrel20.Count)) len)
  have fp : CRTBarrel20.count (field mir) = CRTBarrel20.partsPrice20 mir factors :=
    CRTBarrel20.residueFieldPrice 71 mir factors field_allowed
  cases mir
  · change CRTBarrel20.count (P ++ (field false ++ (c false ++ P.reverse))) = _
    rw [CRTBarrel20.count_append, CRTBarrel20.count_append, CRTBarrel20.count_append, bp, brp, fp, correction_price]
  · change CRTBarrel20.count (P ++ (c true ++ (field true ++ P.reverse))) = _
    rw [CRTBarrel20.count_append, CRTBarrel20.count_append, CRTBarrel20.count_append, bp, brp, fp, correction_price]
    decide +kernel

end Inner

def encodedRows : Array Nat := #[
  9485140717953385904087205892748521, 2371285179488346476021801473187130, 4742570358976692952043602946374260, 7522697810790616406689852949421241, 4660801904511577556318713240402290,
  3761348905395308203344926474710620, 5919158203488569330000554212521361, 7230265848604605701913189688090290, 4075937980139556146765386717740388, 8151875960279112293530773435480776,
  5604383910799496487937678577570897, 824174104529337718814364496701602, 6593392836234701750514915973612820, 2802191955399748243968839288785448, 2009921364594126823947288901633585,
  3349868940990211373245481502722642, 6029764093782380471841866704900756, 1004960682297063411973644450816792, 365797821736308795747745338262081, 731595643472617591495490676524162,
  1463191286945235182990981353048324, 2641873156984452413733716331892808, 5283746313968904827467432663785616, 182898910868154397873872669131040, 10384593717069655257060992658440191,
  3461531239023218419020330886146730, 4153837486827862102824397063376076, 2769224991218574735216264708917384, 4886867631562190709205173015736560, 3257911754374793806136782010491040,
  3909494105249752567364138412589248, 2606329403499835044909425608392832, 1948062524355030590479443664309249, 3246770873925050984132406107182082, 5844187573065091771438330992927748,
  654427254275518088989188105978888, 659500333766025981151894990521360, 669646492747041765477308759606304, 689938810709073334128136297776192, 730523446633136471429791374115968,
  811692718481262746033101526795520, 974031262177515295239721832154624, 6591621458796766144243050716594176, 2798649200523877031425108774748160, 5597298401047754062850217549496320,
  810003085025852868639442440552448, 1620006170051705737278884881104896, 3240012340103411474557769762209792, 6480024680206822949115539524419584, 2575455643343990641170086390398976,
  5150911286687981282340172780797952, 10301822573375962564680345561595904, 10219051429682269872299698464751616, 10053509142294884487538404271063040, 9722424567520113718015815883685888,
  9060255417970572178970639108931584, 7735917118871489100880285559422976, 5087240520673322944699578460405760, 10174481041346645889399156920811520, 9964368365623636521737321183182848,
  9544143014177617786413649707925504, 8703692311285580315766306757410816, 7022790905501505374471620856381440, 3660988093933355491882249054322688, 7321976187866710983764498108645376,
  4259358658663766710468003558850560, 8518717317327533420936007117701120, 6652840917585411584811021576962048, 2921088118101167912561050495483904, 5842176236202335825122100990967808,
  1299758755335016393183209323495424, 2599517510670032786366418646990848, 5199035021340065572732837293981696, 13476325610475888404681929523200, 26952651220951776809363859046400,
  53905302441903553618727718092800, 107810604883807107237455436185600, 215621209767614214474910872371200, 431242419535228428949821744742400, 862484839070456857899643489484800,
  1724969678140913715799286978969600, 3449939356281827431598573957939200, 6899878712563654863197147915878400, 3415163708057654469333303173316608, 6830327416115308938666606346633216,
  3276061115160962620272220034826240, 6552122230321925240544440069652480, 2719650743574195224027887480864768, 5439301487148390448055774961729536, 494009257227125639050557265018880,
  988018514454251278101114530037760, 1976037028908502556202229060075520, 3952074057817005112404458120151040, 7904148115634010224808916240302080, 5423702514198365192556839822163968,
  462811311327075128052686985887744, 925622622654150256105373971775488, 1851245245308300512210747943550976, 3702490490616601024421495887101952, 7404980981233202048842991774203904,
  4425368245396748840624990889967616, 8850736490793497681249981779935232, 7316879264517340105438970901430272, 4249164811965024953816949144420352, 8498329623930049907633898288840704,
  6612065530790444558206803919241216, 2839537344511233859352615180042240, 5679074689022467718705230360084480, 973555660975280180349468061728768, 1947111321950560360698936123457536,
  3894222643901120721397872246915072, 7788445287802241442795744493830144, 5192296858534827628530496329220096
]

def factors : List (Nat × Nat) := [(11,1), (13,1), (19,1), (21,1), (31,1), (73,1), (257,1), (2047,1)]

def carryMasks : List Nat := [3001579895734, 1600264647525, 3203599787658, 2004572867924, 4010722533097, 3619019718043, 2842928659263, 1287190311542, 2576377357477, 749859310858, 1502789131796, 3000998083689, 1601248524507, 3202413146623, 2005403772918, 4010203565989, 3620062142282, 2841507626644, 1288038955369, 2575792681691]

def carryParityRows : List Nat := [6591621458796766144243050716594177, 2798649200523877031425108774748162, 5597298401047754062850217549496324, 810003085025852868639442440552457, 1620006170051705737278884881104914, 3240012340103411474557769762209828, 6480024680206822949115539524419656, 2575455643343990641170086390399120, 5150911286687981282340172780798240, 10301822573375962564680345561596481, 10219051429682269872299698464752771, 10053509142294884487538404271065350, 9722424567520113718015815883690509, 9060255417970572178970639108940826, 7735917118871489100880285559441461, 5087240520673322944699578460442730, 10174481041346645889399156920885460, 9964368365623636521737321183330729, 9544143014177617786413649708221267, 8703692311285580315766306758002342]

def pivotPlan : List (Nat × Nat) := [(113,4312024136), (113,8640825488), (113,17264873760), (35,47465819891), (113,124997903277), (113,168386475079), (113,452724951209), (113,558317260289), (113,1560853090411), (41,4323191008750), (113,3251436054794), (113,1730377195923), (40,1478926928219), (113,161210077151), (113,2286693528090), (113,2518830439854), (113,3470691859688), (28,3285529976152), (113,4334198383826), (113,3458620426964), (113,1752220978142), (113,576582767836), (113,3326563272942), (113,1475355941750), (35,199321352037), (40,4019180639973), (34,3144098984414), (113,3649441595888), (40,3599199433955), (113,847589128147), (41,2504389280676), (113,2943119590540), (113,4374873693387), (39,1650230625348), (113,2752062580550), (113,1042703758209), (41,2653122602686), (113,2315327733939), (40,3558136072429), (113,184700109652), (41,3012416296796), (113,1583198594867), (113,4238916928585), (113,8477833857170), (113,16955667714340), (113,33911335428680), (113,67822670857360), (113,135645341714720), (113,271290683429440), (113,542581366858880), (113,1085162733717760), (113,2170325467435520), (113,4340650934871040), (113,8681301869742080), (113,17362603739484160), (113,34725207478968320), (113,69450414957936640), (113,138900829915873280), (113,277801659831746560), (113,555603319663493120), (113,1111206639326986240), (113,2222413278653972480), (113,4444826557307944960), (113,8889653114615889920), (113,17779306229231779840), (113,35558612458463559680), (113,71117224916927119360), (113,142234449833854238720), (113,284468899667708477440), (113,568937799335416954880), (113,1137875598670833909760), (113,2275751197341667819520), (113,4551502394683335639040), (113,9103004789366671278080), (113,18206009578733342556160), (113,36412019157466685112320), (113,72824038314933370224640), (113,145648076629866740449280), (113,291296153259733480898560), (113,582592306519466961797120), (113,1165184613038933923594240), (113,2330369226077867847188480), (113,4660738452155735694376960), (113,9321476904311471388753920), (113,18642953808622942777507840), (113,37285907617245885555015680), (113,74571815234491771110031360), (113,149143630468983542220062720), (113,298287260937967084440125440), (113,596574521875934168880250880), (113,1193149043751868337760501760), (113,2386298087503736675521003520), (113,4772596175007473351042007040), (113,9545192350014946702084014080), (113,19090384700029893404168028160), (113,38180769400059786808336056320), (113,76361538800119573616672112640), (113,152723077600239147233344225280), (113,305446155200478294466688450560), (113,610892310400956588933376901120), (113,1221784620801913177866753802240), (113,2443569241603826355733507604480), (113,4887138483207652711467015208960), (113,9774276966415305422934030417920), (113,19548553932830610845868060835840), (113,39097107865661221691736121671680), (113,78194215731322443383472243343360), (113,156388431462644886766944486686720), (113,312776862925289773533888973373440), (113,625553725850579547067777946746880), (113,1251107451701159094135555893493760), (113,2502214903402318188271111786987520), (113,5004429806804636376542223573975040)]

def packedEncoding : Nat := 0x1000000000000000000000000000000000001800000000000000000000000000000000000c000000000000000000000000000000000006000000000000000000000000000000000003000000000000000000000000000000000011800000000000000000000000000000000008c0000000000000000000000000000000001460000000000000000000000000000000001a30000000000000000000000000000000000d1800000000000000000000000000000000168c000000000000000000000000000000001b46000000000000000000000000000000000da30000000000000000000000000000000016d1800000000000000000000000000000000b68c000000000000000000000000000000005b46000000000000000000000000000000002da30000000000000000000000000000000016d1800000000000000000000000000000010b68c000000000000000000000000000000185b460000000000000000000000000000000c2da30000000000000000000000000000000616d1800000000000000000000000000000030b68c000000000000000000000000000000185b460000000000000000000000000000010c2da30000000000000000000000000000008616d1800000000000000000000000000001430b68c00000000000000000000000000000a185b460000000000000000000000000000150c2da300000000000000000000000000000a8616d1800000000000000000000000000015430b68c0000000000000000000000000000aa185b460000000000000000000000000000550c2da300000000000000000000000000002a8616d1800000000000000000000000000015430b68c0000000000000000000000000000aa185b460000000000000000000000000000550c2da300000000000000000000000000002a8616d1800000000000000000000000000015430b68c0000000000000000000000000000aa185b460000000000000000000000000100550c2da300000000000000000000000000802a8616d1800000000000000000000000004015430b68c0000000000000000000000001200aa185b460000000000000000000000000900550c2da300000000000000000000000014802a8616d18000000000000000000000001a4015430b68c000000000000000000000000d200aa185b460000000000000000000000016900550c2da3000000000000000000000000b4802a8616d18000000000000000000000015a4015430b68c00000000000000000000001ad200aa185b4600000000000000000000001d6900550c2da300000000000000000000001eb4802a8616d180000000000000000000001f5a4015430b68c0000000000000000000000fad200aa185b4600000000000000000000017d6900550c2da30000000000000000000001beb4802a8616d18000000000000000000001df5a4015430b68c000000000000000000001efad200aa185b46000000000000000000001f7d6900550c2da3000000000000000000001fbeb4802a8616d1800000000000000000000fdf5a4015430b68c000000000000000000007efad200aa185b46000000000000000000013f7d6900550c2da3000000000000000000009fbeb4802a8616d1800000000000000000004fdf5a4015430b68c000000000000000000027efad200aa185b46000000000000000000113f7d6900550c2da3000000000000000000089fbeb4802a8616d1800000000000000000144fdf5a4015430b68c000000000000000000300600c0180300600c018030060000000000280500a0140280500a014028050000000000240480901202404809012024048000000000220440881102204408811022044000000000210420841082104208410821042000000000208410821042084108210420841000000000204408811022044088110220440800000001202404809012024048090120240400000000a0140280500a0140280500a0140200000000600c0180300600c0180300600c0100000000808080808080808080808080808000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000888888888888888888888888888800000000cccccccccccccccccccccccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaa00000001ffffffffffffffffffffffffffff00000000090482412090482412090482412000000001048241209048241209048241209000000000824120904824120904824120904800000000482412090482412090482412090400000000241209048241209048241209048200000000120904824120904824120904824100000000318c6318c6318c6318c6318c631800000001294a5294a5294a5294a5294a529400000000a5294a5294a5294a5294a5294a52000000006318c6318c6318c6318c6318c631000000008a28a28a28a28a28a28a28a28a280000000145145145145145145145145145140000000028a28a28a28a28a28a28a28a28a20000000114514514514514514514514514510000000191eb23d647ac8f591eb23d647ac800000000c8f591eb23d647ac8f591eb23d6400000001647ac8f591eb23d647ac8f591eb20000000123d647ac8f591eb23d647ac8f59100000000b972e5cb972e5cb972e5cb972e5c00000000e5cb972e5cb972e5cb972e5cb9720000000172e5cb972e5cb972e5cb972e5cb900000000e9d3a74e9d3a74e9d3a74e9d3a740000000074e9d3a74e9d3a74e9d3a74e9d3a00000001d3a74e9d3a74e9d3a74e9d3a74e9

theorem prefixTable :
    CRTBarrel20.Packed20.residueTable 113 encodedRows 0 factors = true := by
  decide +kernel

theorem basisShape : ∀ v ∈ pivotPlan.zipIdx,
    v.2 < 113 ∧ (v.1.1 < 113 → v.1.1 ≠ v.2) ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

theorem packedBasis :
    pivotPlan.zipIdx.reverse.foldl (quickStep 113) (identityWord CRTBarrel.Packed.width 113) =
      packedEncoding := by
  decide +kernel

theorem packedRows : ∀ j : Fin 113,
    digit CRTBarrel.Packed.width packedEncoding j.val = CRTBarrel.Matrix.read encodedRows j.val := by
  decide +kernel

def field (mir : Bool) : Program := CRTBarrel20.components20 113 mir 0 factors

def logicalProgram (mir : Bool) : Program :=
  twoLevelCircuit 113 42 pivotPlan field Inner.logicalProgram
    (carryProgram 113 42 20 142 carryMasks) mir

def bounds (mir : Bool) : CRTBarrel20.Count :=
  if mir then ⟨210, 49, 16040⟩ else ⟨229, 30, 16098⟩

private theorem encoded_size : encodedRows.size = 113 := rfl
private theorem packed_room : 113 ≤ CRTBarrel.Packed.width := by decide

section
attribute [local irreducible] CRTBarrel.Matrix.applyOps ops CRTBarrel.Matrix.units pivotPlan packedEncoding encodedRows
set_option maxHeartbeats 130000 in
private theorem coordinates_from
    (shape : CRTResidueGroupedBasis.Good 113 pivotPlan)
    (basis : pivotPlan.zipIdx.reverse.foldl (quickStep 113) (identityWord CRTBarrel.Packed.width 113) = packedEncoding)
    (rows : ∀ j : Fin 113, digit CRTBarrel.Packed.width packedEncoding j.val = CRTBarrel.Matrix.read encodedRows j.val) :
    CRTBarrel.Matrix.applyOps (ops 113 pivotPlan) (CRTBarrel.Matrix.units 113) = encodedRows :=
  @CRTResidueGroupedBasis.coordinates 113 pivotPlan shape encodedRows encoded_size packed_room packedEncoding basis rows
end

section
attribute [local irreducible] CRTBarrel.Matrix.applyOps ops CRTBarrel.Matrix.units pivotPlan packedEncoding encodedRows
set_option maxHeartbeats 130000 in
theorem coordinates : CRTBarrel.Matrix.applyOps (ops 113 pivotPlan) (CRTBarrel.Matrix.units 113) = encodedRows :=
  coordinates_from basisShape packedBasis packedRows
end

private theorem field_extent : CRTBarrel20.extent20 factors = 42 := by decide +kernel

private theorem field_allowed : ∀ pair ∈ factors, CRTBarrel20.UsedField20 pair.1 := by
  intro pair hp
  unfold CRTBarrel20.UsedField20
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem carry_taps_ne : ∀ i : Fin 20, carryTaps 42 carryMasks i.val ≠ [] := by decide +kernel

def liveDim (slot : Fin 22) : Nat := min 94 (113-(slot.val-1))

private theorem parity_cert : ∀ i : Fin 20,
    (carryTaps 42 carryMasks i.val).foldr (fun q z => CRTBarrel20.Matrix20.read encodedRows q ^^^ z) 0 =
      carryParityRows.getD i.val 0 := by
  decide +kernel

private theorem quot_zero_cert : ∀ (slot : Fin 22) (i : Fin 71),
    liveDim slot - 42 ≤ i.val →
      CRTBarrel20.clipShift (liveDim slot) 0 (CRTBarrel20.Matrix20.read encodedRows (42 + i.val)) = 0 := by
  decide +kernel

private theorem quot_carry_cert : ∀ (slot : Fin 22) (i : Fin 20),
    CRTBarrel20.clipShift (liveDim slot) (slot.val - 1) (CRTBarrel20.Matrix20.read encodedRows (42 + i.val)) =
      (if slot.val - 1 ≤ i.val then
        CRTBarrel20.clipShift (liveDim slot) 0 (CRTBarrel20.Matrix20.read encodedRows (42 + (i.val - (slot.val - 1))))
      else 0) ^^^
      (if i.val < slot.val - 1 then
        CRTBarrel20.clipShift (liveDim slot) (slot.val - 1) (carryParityRows.getD i.val 0)
      else 0) := by
  decide +kernel

private theorem quot_high_cert : ∀ (slot : Fin 22) (i : Fin 51),
    CRTBarrel20.clipShift (liveDim slot) (slot.val - 1) (CRTBarrel20.Matrix20.read encodedRows (42 + 20 + i.val)) =
      CRTBarrel20.clipShift (liveDim slot) 0 (CRTBarrel20.Matrix20.read encodedRows (42 + (20 + i.val - (slot.val - 1)))) := by
  decide +kernel

private theorem dim_eq_inner (slot : Fin 22) : liveDim slot - 42 = Inner.liveDim slot := by
  unfold liveDim Inner.liveDim; omega

theorem logical_run (slot : Fin 22) (mir : Bool) (x : Nat → Bool) (phase : Bool) (tape : List Bool) :
    run (logicalProgram mir) tape
      (CRTBarrel20.frame20 (CRTBarrel20.plain20 113 (liveDim slot) (CRTBarrel20.entryShift mir slot.val))
        x (liveDim slot) slot.val phase) =
    CRTBarrel20.frame20 (CRTBarrel20.plain20 113 (liveDim slot) (CRTBarrel20.exitShift mir slot.val))
      x (liveDim slot) slot.val phase := by
  have hCoord20 : CRTBarrel20.Matrix20.applyOps (ops 113 pivotPlan) (CRTBarrel20.Matrix20.units 113) = encodedRows := by
    rw [TwoLevel20.applyOps20_eq, TwoLevel20.units20_eq]; exact coordinates
  exact TwoLevel20.run_twoLevel 113 42 (by decide) (by decide) encodedRows encoded_size
    factors field_extent field_allowed prefixTable (ops 113 pivotPlan) hCoord20
    (ops_bounds 113 pivotPlan basisShape) carryMasks carryParityRows liveDim
    (fun s => ⟨by unfold liveDim; omega, Nat.min_le_right ..⟩)
    carry_taps_ne parity_cert quot_zero_cert quot_carry_cert quot_high_cert
    Inner.logicalProgram Inner.logical_scope
    (fun s b y ph t => by rw [dim_eq_inner s]; exact Inner.logical_run s b y ph t)
    slot mir x phase tape

private theorem basis_fits : CRTBarrel20.Fits (· < 144) (basisProgram 113 pivotPlan) := by
  intro instr hi
  obtain ⟨⟨a,b⟩, hp, rfl⟩ := List.mem_map.mp hi
  obtain ⟨ha, hb, sep⟩ := ops_bounds 113 pivotPlan basisShape (a,b) hp
  refine ⟨sep, ?_⟩
  intro q hq
  simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> (unfold Wire at *; omega)

private theorem field_fits (mir : Bool) : CRTBarrel20.Fits (· < 144) (field mir) :=
  CRTBarrel20.fitsComponents 113 mir 0 factors (by decide +kernel) field_allowed

private theorem inner_fits (mir : Bool) :
    CRTBarrel20.Fits (· < 144) (renameProgram (· + 42) (Inner.logicalProgram mir)) :=
  CRTBarrel20.fits_rename (Inner.program_fits mir)
    (fun _ hq => by unfold Wire at *; omega)
    (fun _ _ _ _ h => Nat.add_right_cancel h)

private theorem carry_fits (mir : Bool) :
    CRTBarrel20.Fits (· < 144) (carryProgram 113 42 20 142 carryMasks mir) :=
  TwoLevel20.fits_of_placement
    (CRTBarrel.Placement.carryProgram_fits 113 42 20 142 144 carryMasks mir
      (by decide) (by decide) (by decide) carry_taps_ne)

theorem program_fits (mir : Bool) : CRTBarrel20.Fits (· < 144) (logicalProgram mir) := by
  have b := basis_fits
  have r := CRTBarrel20.fits_reverse b
  have c := carry_fits mir
  have f := field_fits mir
  have inn := inner_fits mir
  cases mir
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append f (CRTBarrel20.fits_append inn c)) r)
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append c (CRTBarrel20.fits_append inn f)) r)

private theorem carry_price (mir : Bool) :
    CRTBarrel20.count (carryProgram 113 42 20 142 carryMasks mir) = ⟨20, 0, 1312⟩ := by
  rw [TwoLevel20.carryProgram_count20]
  have hc : carrySlotsCalc 42 20 carryMasks = 1312 := by decide +kernel
  rw [hc]

attribute [local irreducible] CRTBarrel20.count in
theorem costs (mir : Bool) : CRTBarrel20.count (logicalProgram mir) = bounds mir := by
  let P := basisProgram 113 pivotPlan
  let c := carryProgram 113 42 20 142 carryMasks
  have len : (ops 113 pivotPlan).length = 2332 := by decide +kernel
  have bp : CRTBarrel20.count P = ⟨0, 0, 2332⟩ :=
    (CRTBarrel20.residueBasisPrice 113 pivotPlan).1.trans (congrArg (fun y => (⟨0, 0, y⟩ : CRTBarrel20.Count)) len)
  have brp : CRTBarrel20.count P.reverse = ⟨0, 0, 2332⟩ :=
    (CRTBarrel20.residueBasisPrice 113 pivotPlan).2.trans (congrArg (fun y => (⟨0, 0, y⟩ : CRTBarrel20.Count)) len)
  have fp : CRTBarrel20.count (field mir) = CRTBarrel20.partsPrice20 mir factors :=
    CRTBarrel20.residueFieldPrice 113 mir factors field_allowed
  have inr : CRTBarrel20.count (renameProgram (· + 42) (Inner.logicalProgram mir)) =
      CRTBarrel20.count (Inner.logicalProgram mir) :=
    CRTBarrel20.count_rename (· + 42) _
  have inc := Inner.inner_cost mir
  cases mir
  · change CRTBarrel20.count (P ++ ((field false ++ (renameProgram (· + 42) (Inner.logicalProgram false) ++ c false)) ++ P.reverse)) = _
    rw [CRTBarrel20.count_append, CRTBarrel20.count_append, CRTBarrel20.count_append,
      CRTBarrel20.count_append, bp, brp, fp, inr, inc, carry_price]
    decide +kernel
  · change CRTBarrel20.count (P ++ ((c true ++ (renameProgram (· + 42) (Inner.logicalProgram true) ++ field true)) ++ P.reverse)) = _
    rw [CRTBarrel20.count_append, CRTBarrel20.count_append, CRTBarrel20.count_append,
      CRTBarrel20.count_append, bp, brp, fp, inr, inc, carry_price]
    decide +kernel

theorem width_at_start : Shadow20.liveW20 205 = 113 := by decide +kernel
end ECDSAAdd.Entrant.StairPacket.CRTResidueEarly205
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
namespace ECDSAAdd.Entrant.StairPacket.CRTResidueEarly225
open CRTBarrel.Packed CRTBarrel20 CRTResidueGroupedBasis CRTResidueCorrection CRTResidueEarlyLogic
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Inner

def encodedRows : Array Nat := #[
  124938199861748093842665, 69013481828394185170234, 138026963656788370340468, 67823594210663250943161, 135647188421326501886322,
  109469660831245948890716, 72479469363473586648465, 84617797396348521750194, 18119867340868396662116, 36239734681736793324232,
  81554519577177364960337, 11993311702526083082402, 95946493620208664659220, 40777259788588682480168, 45730874154250705345265,
  91461748308501410690530, 31807769165174174542788, 22865437077125352672632, 58496410626514314905137, 97494017710857191508562,
  24373504427714297877140, 29248205313257157452568, 57276949433284498364481, 96237234327183044847810, 41358741202537442857348,
  82717482405074885714696, 14319237358321124591120, 28638474716642249182240, 5323058892628014957121, 10646117785256029914242,
  21292235570512059828484, 38444314224535663579208, 76888628449071327158416, 2661529446314007478560, 21856159557443124513089,
  65549743688945976040386, 148205319840846243069636, 145294912229863839301000, 118800835478232266256976, 86485943504635885675680,
  151115727451828646838271, 50371909150609548946090, 60446290980731458735308, 40297527320487639156872, 80002443945085754208496,
  2963053479447620526240, 3555664175337144631488, 2370442783558096420992, 75668598259953279437825, 75742421282645916783618,
  75890067328031191475204, 76185359418801740858376, 76775943600342839624720, 77957111963425037157408, 80319448689589432222784,
  85044122141918222353536, 94493469046575802615040, 113392162855890963138048, 29151908474360277499904, 58303816948720554999808,
  116607633897441109999616, 82099540343053573160960, 13083353234278499483648, 26166706468556998967296, 52333412937113997934592,
  104666825874227995869184, 58217924296627344900096, 116435848593254689800192, 81755969734680732762112, 12396212017532818685952,
  24792424035065637371904, 49584848070131274743808, 99169696140262549487616, 47223664828696452136960, 94447329657392904273920,
  37778931862957161709568, 75557863725914323419136
]

def factors : List (Nat × Nat) := [(11,1), (13,1), (19,1), (21,1), (25,1), (31,1), (67,1), (73,1), (87,1), (257,1), (2047,1)]

def paritySourcesTable : List (List Nat) := [[0, 2, 4, 5, 8, 12, 13, 16, 17, 19, 22, 25, 31, 32, 34, 39, 40, 42, 43, 45, 47, 48, 49, 50, 51, 53, 54, 55, 57], [1, 5, 9, 10, 13, 17, 18, 20, 22, 23, 26, 32, 33, 35, 40, 43, 46, 47, 49, 50, 51, 52, 54, 55, 56], [2, 3, 6, 10, 11, 14, 19, 21, 22, 23, 24, 27, 28, 33, 34, 36, 41, 42, 43, 47, 48, 50, 51, 52, 53, 55, 56, 57], [0, 4, 6, 7, 10, 11, 12, 15, 20, 23, 24, 25, 28, 29, 34, 35, 37, 42, 44, 45, 46, 47, 49, 51, 52, 53, 54, 56, 57], [0, 1, 3, 5, 6, 7, 8, 10, 11, 12, 13, 16, 18, 21, 24, 25, 26, 29, 30, 34, 35, 36, 38, 40, 41, 42, 45, 47, 48, 50, 52, 53, 54, 55, 57], [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 17, 19, 25, 26, 27, 28, 30, 31, 35, 36, 37, 39, 40, 42, 46, 47, 48, 49, 51, 53, 54, 55, 56], [1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 14, 15, 18, 20, 22, 26, 27, 28, 29, 31, 32, 34, 36, 37, 38, 41, 42, 47, 48, 49, 50, 52, 54, 55, 56, 57], [0, 2, 4, 5, 6, 8, 9, 10, 13, 15, 16, 19, 21, 23, 27, 29, 30, 32, 33, 35, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 49, 50, 51, 53, 55, 56, 57], [1, 5, 7, 9, 10, 11, 14, 16, 17, 20, 22, 24, 30, 31, 33, 34, 36, 38, 39, 40, 42, 43, 45, 47, 48, 50, 51, 52, 54, 56, 57], [2, 3, 6, 8, 10, 11, 12, 15, 17, 18, 21, 22, 23, 25, 31, 32, 35, 37, 39, 40, 43, 46, 47, 48, 49, 51, 52, 53, 55, 57], [0, 4, 6, 7, 9, 10, 11, 12, 13, 14, 16, 19, 22, 23, 24, 26, 32, 33, 34, 36, 38, 41, 42, 43, 47, 48, 49, 50, 52, 53, 54, 56], [0, 1, 3, 5, 7, 8, 11, 12, 13, 14, 15, 17, 18, 20, 22, 23, 24, 25, 27, 28, 33, 34, 35, 37, 39, 42, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 57], [0, 1, 2, 3, 4, 8, 9, 12, 13, 14, 15, 16, 19, 21, 23, 24, 25, 26, 28, 29, 35, 36, 38, 40, 41, 42, 45, 47, 49, 50, 51, 52, 54, 55, 56], [1, 2, 3, 4, 5, 6, 9, 10, 13, 14, 15, 16, 17, 20, 24, 25, 26, 27, 29, 30, 34, 36, 37, 39, 40, 42, 46, 47, 48, 50, 51, 52, 53, 55, 56, 57], [0, 2, 4, 5, 7, 10, 11, 15, 16, 17, 18, 21, 22, 25, 26, 27, 28, 30, 31, 34, 35, 37, 38, 41, 42, 47, 49, 51, 52, 53, 54, 56, 57], [1, 5, 8, 10, 11, 12, 16, 17, 19, 23, 26, 27, 28, 29, 31, 32, 34, 35, 36, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 50, 52, 53, 54, 55, 57], [2, 3, 9, 10, 11, 12, 13, 17, 18, 20, 22, 24, 27, 29, 30, 32, 33, 34, 35, 36, 37, 39, 40, 42, 43, 45, 47, 48, 49, 51, 53, 54, 55, 56], [0, 4, 6, 11, 12, 13, 14, 19, 21, 23, 25, 30, 31, 33, 35, 36, 37, 38, 40, 43, 46, 47, 48, 49, 50, 52, 54, 55, 56, 57], [0, 1, 3, 5, 6, 7, 12, 13, 15, 20, 24, 26, 31, 32, 36, 37, 38, 39, 41, 42, 43, 47, 49, 50, 51, 53, 55, 56, 57]]

def pivotPlan : List (Nat × Nat) := [(77,282591941117000), (77,566283393861776), (77,1131467276095776), (51,3110710375542515), (77,8191867749999533), (77,11035379345601607), (77,29670295684729001), (77,36590360534027777), (77,102292911432945771), (57,283324531630255598), (77,213086138595780874), (77,113402418620506515), (14,96922343726860635), (77,10564741058072543), (40,237634551604882241), (77,26489733807746996), (34,157168105038825991), (46,111166379830119940), (55,273334262524796111), (32,95989983467695975), (57,196238178091880047), (77,262821390787782481), (36,212373911879487122), (77,220860257832775908), (77,133113638857295112), (34,193115321735140337), (77,180077330053635012), (42,171539476709299331), (36,116760135096560274), (77,1346171878202450), (77,172112051530450240), (77,28897740339866388), (77,184183816518196585), (51,53133886682387660), (77,49583179933664896), (77,184601621515759338), (49,262195103705577900), (77,147419627805568535), (46,101126672435028074), (77,244197445095445850), (41,252512013825040400), (44,153985455513702057), (46,252034549096228759), (77,96656493918357115), (45,39024406047556154), (50,51456883051951498), (77,217634555371414082), (49,45983354101649457), (57,191417167415782064), (77,261590793527773941), (77,138123510583536780), (54,164345203047881155), (77,67113537880110944), (77,260431890950152838), (56,222630525802680158), (77,218076472255531685), (77,35583348202412936), (77,6364831339812864), (77,77319199333255209), (77,154638398666510418), (77,309276797333020836), (77,618553594666041672), (77,1237107189332083344), (77,2474214378664166688), (77,4948428757328333376), (77,9896857514656666752), (77,19793715029313333504), (77,39587430058626667008), (77,79174860117253334016), (77,158349720234506668032), (77,316699440469013336064), (77,633398880938026672128), (77,1266797761876053344256), (77,2533595523752106688512), (77,5067191047504213377024), (77,10134382095008426754048), (77,20268764190016853508096)]

def packedEncoding : Nat := 0x1000000000000000000000000000000000000800000000000000000000000000000000001400000000000000000000000000000000000a00000000000000000000000000000000001500000000000000000000000000000000000a800000000000000000000000000000000005400000000000000000000000000000000002a00000000000000000000000000000000011500000000000000000000000000000000018a8000000000000000000000000000000000c5400000000000000000000000000000000162a000000000000000000000000000000000b1500000000000000000000000000000000058a8000000000000000000000000000000002c5400000000000000000000000000000001162a000000000000000000000000000000018b1500000000000000000000000000000000c58a8000000000000000000000000000000062c54000000000000000000000000000000180300600c01803006000000000000000000140280500a01402805000000000000000000120240480901202404800000000000000000110220440881102204400000000000000000108210420841082104200000000000000000104208410821042084100000000000000000102204408811022044080000000000000000101202404809012024040000000000000000100a0140280500a014020000000000000000100600c0180300600c01000000000000000000808080808080808080000000000000000000c0c0c0c0c0c0c0c0c0000000000000000000a0a0a0a0a0a0a0a0a0000000000000000010f0f0f0f0f0f0f0f0f000000000000000000888888888888888888800000000000000000ccccccccccccccccccc00000000000000000aaaaaaaaaaaaaaaaaaa00000000000000001fffffffffffffffffff000000000000000012506992834c941a64a00000000000000000192834c941a64a0d325000000000000000001ec473f6239fb11cfd8800000000000000001f6239fb11cfd88e7ec400000000000000000de1756f0bab785d5bc2000000000000000004a0d32506992834c941000000000000000000904824120904824120000000000000000010482412090482412090000000000000000008241209048241209048000000000000000004824120904824120904000000000000000002412090482412090482000000000000000001209048241209048241000000000000000006107eacdda4e2f28c20000000000000000003083f566ed271794610000000000000000011841fab376938bca308000000000000000008c20fd59bb49c5e51840000000000000000146107eacdda4e2f28c200000000000000000c20fd59bb49c5e51841000000000000000006318c6318c6318c6318000000000000000005294a5294a5294a5294000000000000000014a5294a5294a5294a5200000000000000000c6318c6318c6318c631000000000000000004d789af135e26bc4d78000000000000000006bc4d789af135e26bc40000000000000000135e26bc4d789af135e2000000000000000009af135e26bc4d789af1000000000000000008a28a28a28a28a28a280000000000000000145145145145145145140000000000000000028a28a28a28a28a28a2000000000000000011451451451451451451000000000000000007ac8f591eb23d647ac8000000000000000003d647ac8f591eb23d64000000000000000011eb23d647ac8f591eb200000000000000000f591eb23d647ac8f5910000000000000000172e5cb972e5cb972e5c00000000000000001cb972e5cb972e5cb97200000000000000000e5cb972e5cb972e5cb900000000000000001d3a74e9d3a74e9d3a7400000000000000000e9d3a74e9d3a74e9d3a00000000000000001a74e9d3a74e9d3a74e9

theorem prefixTable :
    CRTBarrel20.Packed20.residueTable 77 encodedRows 0 factors = true := by
  decide +kernel

private theorem quotientMasksCheck : ∀ i : Fin 19,
    let sites := paritySourcesTable.getD i.val []
    let q := CRTBarrel.Matrix.read encodedRows (58+i.val)
    let mix := sites.foldl (fun x j => x ^^^ CRTBarrel.Matrix.read encodedRows j) 0
    sites ≠ [] ∧ PeakNodup.nodupMask sites 0 = true ∧ (∀ j ∈ sites, j < 58) ∧
      q &&& (2^(58+i.val)-1) = 0 ∧ q ^^^ mix < 2^(i.val+1) := by
  decide +kernel

theorem quotientMasks : ∀ i : Fin 19,
    let sites := paritySourcesTable.getD i.val []
    let q := CRTBarrel.Matrix.read encodedRows (58+i.val)
    let mix := sites.foldl (fun x j => x ^^^ CRTBarrel.Matrix.read encodedRows j) 0
    sites ≠ [] ∧ sites.Nodup ∧ (∀ j ∈ sites, j < 58) ∧
      q &&& (2^(58+i.val)-1) = 0 ∧ q ^^^ mix < 2^(i.val+1) := by
  intro i
  have h := quotientMasksCheck i
  exact ⟨h.1, PeakNodup.nodup_of_mask _ h.2.1, h.2.2⟩

theorem basisShape : ∀ v ∈ pivotPlan.zipIdx,
    v.2 < 77 ∧ (v.1.1 < 77 → v.1.1 ≠ v.2) ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

theorem packedBasis :
    pivotPlan.zipIdx.reverse.foldl (quickStep 77) (identityWord CRTBarrel.Packed.width 77) =
      packedEncoding := by
  decide +kernel

theorem packedRows : ∀ j : Fin 77,
    digit CRTBarrel.Packed.width packedEncoding j.val = CRTBarrel.Matrix.read encodedRows j.val := by
  decide +kernel

def field (mir : Bool) : Program := CRTBarrel20.components20 77 mir 0 factors

def logicalProgram (mir : Bool) : Program :=
  circuit 77 58 21 106 pivotPlan paritySourcesTable field mir

private theorem encoded_size : encodedRows.size = 77 := rfl
private theorem packed_room : 77 ≤ CRTBarrel.Packed.width := by decide

section
attribute [local irreducible] CRTBarrel.Matrix.applyOps ops CRTBarrel.Matrix.units pivotPlan packedEncoding encodedRows
set_option maxHeartbeats 130000 in
private theorem coordinates_from
    (shape : CRTResidueGroupedBasis.Good 77 pivotPlan)
    (basis : pivotPlan.zipIdx.reverse.foldl (quickStep 77) (identityWord CRTBarrel.Packed.width 77) = packedEncoding)
    (rows : ∀ j : Fin 77, digit CRTBarrel.Packed.width packedEncoding j.val = CRTBarrel.Matrix.read encodedRows j.val) :
    CRTBarrel.Matrix.applyOps (ops 77 pivotPlan) (CRTBarrel.Matrix.units 77) = encodedRows :=
  @CRTResidueGroupedBasis.coordinates 77 pivotPlan shape encodedRows encoded_size packed_room packedEncoding basis rows
end

section
attribute [local irreducible] CRTBarrel.Matrix.applyOps ops CRTBarrel.Matrix.units pivotPlan packedEncoding encodedRows
set_option maxHeartbeats 130000 in
theorem coordinates : CRTBarrel.Matrix.applyOps (ops 77 pivotPlan) (CRTBarrel.Matrix.units 77) = encodedRows :=
  coordinates_from basisShape packedBasis packedRows
end

private theorem parities : ∀ i : Fin 19, (paritySources paritySourcesTable i.val).Nodup ∧
    paritySources paritySourcesTable i.val ≠ [] ∧ ∀ q ∈ paritySources paritySourcesTable i.val, q < 58 := by
  intro i; have h := quotientMasks i; exact ⟨h.2.1, h.1, h.2.2.1⟩

private theorem tested : CRTResidueCorrection.MaskOK 77 58 paritySourcesTable encodedRows := by
  intro i; have h := quotientMasks i; exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private theorem rowValue_agrees (x : Nat → Bool) (row dim : Nat) :
    CRTBarrel.rowValue x row dim = CRTBarrel20.rowValue x row dim := by
  induction dim with
  | zero => rfl
  | succ dim ih => simp only [CRTBarrel.rowValue, CRTBarrel20.rowValue, ih]

private theorem frame21 (rs : CRTBarrel.Matrix.Rows) (x : Nat → Bool) (dim slot : Nat) (ph : Bool) :
    CRTResidueCorrection.frameTagged 21 rs x dim slot ph = CRTBarrel20.frame20 rs x dim slot ph := by
  change State.mk ph (CRTBarrel.Matrix.basis rs x dim _) =
    State.mk ph (CRTBarrel20.Matrix20.basis rs x dim _)
  apply congrArg (State.mk ph)
  funext q
  unfold CRTBarrel.Matrix.basis CRTBarrel20.Matrix20.basis
  split
  · exact rowValue_agrees x _ dim
  · rfl

private theorem field_extent : CRTBarrel20.extent20 factors = 58 := by decide +kernel

private theorem field_allowed : ∀ pair ∈ factors, CRTBarrel20.UsedField20 pair.1 := by
  intro pair hp
  unfold CRTBarrel20.UsedField20
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

attribute [local irreducible] run CRTBarrel20.components20 CRTBarrel20.componentRows20 encodedRows in
set_option maxHeartbeats 180000 in
private theorem fields_run (slot : Fin 22) (dim : Nat) (fit : dim ≤ 77-(slot.val-1))
    (mir : Bool) (x : Nat → Bool) (phase : Bool) (tape : List Bool) :
    run (field mir) tape (CRTResidueCorrection.frameTagged 21
      (CRTBarrel.Packed.windowRows (CRTBarrel.Packed.keepPrefix encodedRows 58) dim (CRTBarrel.entryShift mir slot.val)) x dim slot.val phase) =
    CRTResidueCorrection.frameTagged 21
      (CRTBarrel.Packed.windowRows (CRTBarrel.Packed.keepPrefix encodedRows 58) dim (CRTBarrel.exitShift mir slot.val)) x dim slot.val phase := by
  let rs := CRTBarrel.Packed.windowRows (CRTBarrel.Packed.keepPrefix encodedRows 58) dim (CRTBarrel.entryShift mir slot.val)
  let dst := CRTBarrel.Packed.windowRows (CRTBarrel.Packed.keepPrefix encodedRows 58) dim (CRTBarrel.exitShift mir slot.val)
  let S (rows : CRTBarrel.Matrix.Rows) := CRTBarrel20.frame20 rows x dim slot.val phase
  have size : rs.size = 77 := (CRTBarrel.Packed.windowRows_size ..).trans ((CRTBarrel.Packed.keepPrefix_size ..).trans encoded_size)
  have shortSlot : slot.val < 32 := Nat.lt_trans slot.isLt (by decide)
  have small : 0+CRTBarrel20.extent20 factors ≤ rs.size := by rw [size,field_extent]; decide
  have fieldName : field mir = CRTBarrel20.components20 rs.size mir 0 factors :=
    congrArg (fun n => CRTBarrel20.components20 n mir 0 factors) size.symm
  have mapped : run (CRTBarrel20.components20 rs.size mir 0 factors) tape (S rs) =
      S (CRTBarrel20.componentRows20 mir slot.val 0 factors rs) :=
    CRTBarrel20.frame_components20 rs mir 0 slot.val dim factors shortSlot small field_allowed x phase tape
  have result : CRTBarrel20.componentRows20 mir slot.val 0 factors rs = dst :=
    CRTBarrel20.Packed20.componentRows_keepPrefix 77 dim 58 slot mir encodedRows encoded_size
      (by decide) fit factors field_extent (by decide) prefixTable
  have atField : run (field mir) tape (S rs) =
      run (CRTBarrel20.components20 rs.size mir 0 factors) tape (S rs) :=
    congrArg (fun p => run p tape (S rs)) fieldName
  rw [frame21, frame21]
  exact atField.trans (mapped.trans (congrArg S result))

def liveDim (slot : Fin 22) : Nat := min 58 (77-(slot.val-1))

attribute [local irreducible] run CRTBarrel20.components20 CRTBarrel.Matrix.applyOps ops pivotPlan encodedRows in
set_option maxHeartbeats 180000 in
theorem logical_run (slot : Fin 22) (mir : Bool) (x : Nat → Bool) (phase : Bool) (tape : List Bool) :
    run (logicalProgram mir) tape
      (CRTBarrel20.frame20 (CRTBarrel20.plain20 77 (liveDim slot) (CRTBarrel20.entryShift mir slot.val))
        x (liveDim slot) slot.val phase) =
    CRTBarrel20.frame20 (CRTBarrel20.plain20 77 (liveDim slot) (CRTBarrel20.exitShift mir slot.val))
      x (liveDim slot) slot.val phase := by
  let dim := liveDim slot
  have inside : dim ≤ 58 := Nat.min_le_left ..
  have fits : dim ≤ 77-(slot.val-1) := Nat.min_le_right ..
  let inlet := CRTResidueCorrection.frameTagged 21 (CRTBarrel.plain 77 dim (CRTBarrel.entryShift mir slot.val)) x dim slot.val phase
  let outlet := CRTResidueCorrection.frameTagged 21 (CRTBarrel.plain 77 dim (CRTBarrel.exitShift mir slot.val)) x dim slot.val phase
  have typed : run (logicalProgram mir) tape inlet = outlet :=
    run_circuit 77 58 21 106 pivotPlan paritySourcesTable encodedRows encoded_size (by decide) (by decide)
      basisShape coordinates parities tested slot dim inside field x phase tape mir
      (fun b m => fields_run slot dim fits b x phase m)
  dsimp only [inlet, outlet] at typed
  rw [frame21, frame21] at typed
  exact typed

private def correctionCheck (mir : Bool) : Bool :=
  (correctionProgram 77 58 21 106 paritySourcesTable mir).all fun i =>
    CRTBarrel.Placement.physicalBit i && decide (∀ q ∈ i.wires, q < 108)

private theorem correction_checked (mir : Bool) : correctionCheck mir = true := by
  cases mir
  · simp only [correctionCheck, CRTResidueEarly45.m0_wires_lt]; decide +kernel
  · simp only [correctionCheck, CRTResidueEarly45.m0_wires_lt]; decide +kernel

private theorem correction_fits (mir : Bool) : CRTBarrel20.Fits (· < 108)
    (correctionProgram 77 58 21 106 paritySourcesTable mir) :=
  CRTBarrel20.lateResidueFits (correction_checked mir)

private theorem basis_fits : CRTBarrel20.Fits (· < 108) (basisProgram 77 pivotPlan) := by
  intro instr hi
  obtain ⟨⟨a,b⟩, hp, rfl⟩ := List.mem_map.mp hi
  obtain ⟨ha, hb, sep⟩ := ops_bounds 77 pivotPlan basisShape (a,b) hp
  refine ⟨sep, ?_⟩
  intro q hq
  simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> (unfold Wire at *; omega)

private theorem field_fits (mir : Bool) : CRTBarrel20.Fits (· < 108) (field mir) :=
  CRTBarrel20.fitsComponents 77 mir 0 factors (by decide +kernel) field_allowed

theorem program_fits (mir : Bool) : CRTBarrel20.Fits (· < 108) (logicalProgram mir) := by
  have b := basis_fits
  have r := CRTBarrel20.fits_reverse b
  have c := correction_fits mir
  have f := field_fits mir
  cases mir
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append f (CRTBarrel20.fits_append c r))
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append c (CRTBarrel20.fits_append f r))

theorem logical_scope (mir : Bool) : wires (logicalProgram mir) ⊆ Finset.range 108 :=
  fun q hq => Finset.mem_range.mpr (CRTBarrel20.support (program_fits mir) q hq)

private theorem correction_price (mir : Bool) :
    CRTBarrel20.count (correctionProgram 77 58 21 106 paritySourcesTable mir) =
      (if mir then ⟨0, 19, 1654⟩ else ⟨19, 0, 1635⟩) := by
  cases mir <;> rw [CRTBarrel20.correctionProgram_count] <;> decide +kernel

attribute [local irreducible] CRTBarrel20.count in
theorem inner_cost (mir : Bool) :
    CRTBarrel20.count (logicalProgram mir) =
      CRTBarrel20.cadd ⟨0, 0, 2109⟩
        (CRTBarrel20.cadd (CRTBarrel20.partsPrice20 mir factors)
          (CRTBarrel20.cadd (if mir then ⟨0, 19, 1654⟩ else ⟨19, 0, 1635⟩) ⟨0, 0, 2109⟩)) := by
  let P := basisProgram 77 pivotPlan
  let c := correctionProgram 77 58 21 106 paritySourcesTable
  have len : (ops 77 pivotPlan).length = 2109 := by decide +kernel
  have bp : CRTBarrel20.count P = ⟨0, 0, 2109⟩ :=
    (CRTBarrel20.residueBasisPrice 77 pivotPlan).1.trans (congrArg (fun y => (⟨0, 0, y⟩ : CRTBarrel20.Count)) len)
  have brp : CRTBarrel20.count P.reverse = ⟨0, 0, 2109⟩ :=
    (CRTBarrel20.residueBasisPrice 77 pivotPlan).2.trans (congrArg (fun y => (⟨0, 0, y⟩ : CRTBarrel20.Count)) len)
  have fp : CRTBarrel20.count (field mir) = CRTBarrel20.partsPrice20 mir factors :=
    CRTBarrel20.residueFieldPrice 77 mir factors field_allowed
  cases mir
  · change CRTBarrel20.count (P ++ (field false ++ (c false ++ P.reverse))) = _
    rw [CRTBarrel20.count_append, CRTBarrel20.count_append, CRTBarrel20.count_append, bp, brp, fp, correction_price]
  · change CRTBarrel20.count (P ++ (c true ++ (field true ++ P.reverse))) = _
    rw [CRTBarrel20.count_append, CRTBarrel20.count_append, CRTBarrel20.count_append, bp, brp, fp, correction_price]
    decide +kernel

end Inner

def encodedRows : Array Nat := #[
  6531009995037696887338390595393189097, 6949664481899087713449825889969675578, 3265504997518848443669195297696594548, 6279817302920862391671529418647297209, 1925810639562397800112602355051837810,
  8456820634600094687450992950445026908, 2550144618885554107309943755530368401, 2977224068930526009221357090001985202, 5954448137861052018442714180003970404, 1275072309442777053654971877765184200,
  1687908566076083648131818489244882001, 3375817132152167296263636978489764002, 5738889124658684403648182863432598804, 843954283038041824065909244622441000, 1609012092190707211000598261633948401,
  3218024184381414422001196523267896802, 6436048368762828844002393046535793604, 804506046095353605500299130816974200, 2058159477344385867722023835272791601, 3430265795573976446203373058787986002,
  6174478432033157603166071505818374804, 1029079738672192933861011917636395800, 187288484728990103422845613190185537, 374576969457980206845691226380371074, 749153938915960413691382452760742148,
  1352639056376039635831662761929117768, 2705278112752079271663325523858235536, 5410556225504158543326651047716471072, 10633823966279326983230456482242756607, 3544607988759775661076818827414252202,
  6380294379767596189938273889345653964, 708921597751955132215363765482850440, 1251038113679920821556524292028559600, 834025409119947214371016194685706400, 1000830490943936657245219433622847680,
  667220327295957771496812955748565120, 3989632049879102649301900624505342977, 6649386749798504415503167707508904962, 1335072183357980964675245391273272324, 1340267016756261046249857241044763656,
  1350656683552821209399080940587746320, 1371436017145941535697528339673711648, 1412994684332182188294423137845642304, 1496112018704663493488212734189503616, 1662346687449626103875791926877226240,
  1994816024939551324650950312252671488, 9946120216386088966929817467019591680, 9258416466492850950629178451796426752, 7883008966706374918027900421350096896, 5132193967133422852825344360457437184,
  10264387934266845705650688720914874368, 9894951902254364428070920959586992128, 9156079838229401872911385436931227648, 7678335710179476762592314391619698688, 4722847454079626541954172300996640768,
  9445694908159253083908344601993281536, 8257565850039179184586232721743806464, 5881307733799031385942008961244856320, 1128791501318735788653561440246956032, 2257583002637471577307122880493912064,
  4515166005274943154614245760987824128, 9030332010549886309228491521975648256, 7426840054820445635226526561708539904, 4219856143361564287222596641174323200, 8439712286723128574445193282348646400,
  6245600607166930165659930082454536192, 1857377248054533348089403682666315776, 3714754496109066696178807365332631552, 7429508992218133392357614730665263104, 4225194018156939801484772979087769600,
  8450388036313879602969545958175539200, 6266952106348432222708635434108321792, 1900080246417537462186814385973886976, 3800160492835074924373628771947773952, 7600320985670149848747257543895547904,
  4566818005060972714264058605548339200, 9133636010121945428528117211096678400, 7633448053964563873825777939950600192, 4633072141649800764421099397658443776, 9266144283299601528842198795316887552,
  7898464600319876074453941108391018496, 5163105234360425165677425734539280384, 10326210468720850331354851469078560768, 10018596971162373679479246455914364928, 9403369976045420375728036429585973248,
  8172915985811513768225616376929189888, 5712008005343700553220776271615623168, 790192044408074123211096060988489728, 1580384088816148246422192121976979456, 3160768177632296492844384243953958912,
  6321536355264592985688768487907917824, 2009248744249858988147080493573079040, 4018497488499717976294160987146158080, 8036994976999435952588321974292316160, 5440165987719544921946187466341875712,
  246508009159762860661918450440994816, 493016018319525721323836900881989632, 986032036639051442647673801763979264, 1972064073278102885295347603527958528, 3944128146556205770590695207055917056,
  7888256293112411541181390414111834112, 5142688619945496099132324345980911616, 10285377239890992198264648691961823232, 9936930513502657413298840901680889856, 9240037060725987843367225321119023104,
  7846250155172648703503994159995289600, 5058676344065970423777531837747822592, 10117352688131940847555063675495645184, 9600881409984554711879670868748533760, 8567938853689782440528885255254310912,
  6502053741100237897827314028265865216, 2370283515921148812424171574288973824, 4740567031842297624848343148577947648, 9481134063684595249696686297155895296, 8328444161089863516162916112069033984,
  6023064355900400049095375741895311360, 1412304745521473114960295001547866112, 2824609491042946229920590003095732224, 5649218982085892459841180006191464448, 664613997892457936451903530140172288,
  1329227995784915872903807060280344576, 2658455991569831745807614120560689152, 5316911983139663491615228241121378304
]

def factors : List (Nat × Nat) := [(11,1), (13,1), (19,1), (21,1), (25,1), (31,1), (73,1), (257,1), (2047,1)]

def carryMasks : List Nat := [36882827052314, 3425904904764, 6842955633777, 13667385026787, 27263630725583, 54483774923734, 38524453226413, 6729290173274, 13449453278908, 26859178125681, 53640782861027, 36894571880847, 3417983665942, 6861195807341, 13648030799002, 27276470004028, 54475097657905, 38541458448483, 6705314333903, 13461094812118]

def carryParityRows : List Nat := [9946120216386088966929817467019591681, 9258416466492850950629178451796426754, 7883008966706374918027900421350096900, 5132193967133422852825344360457437192, 10264387934266845705650688720914874385, 9894951902254364428070920959586992162, 9156079838229401872911385436931227716, 7678335710179476762592314391619698825, 4722847454079626541954172300996641043, 9445694908159253083908344601993282087, 8257565850039179184586232721743807566, 5881307733799031385942008961244858524, 1128791501318735788653561440246960441, 2257583002637471577307122880493920883, 4515166005274943154614245760987841767, 9030332010549886309228491521975683535, 7426840054820445635226526561708610462, 4219856143361564287222596641174464317, 8439712286723128574445193282348928635, 6245600607166930165659930082455100663]

def pivotPlan : List (Nat × Nat) := [(123,68992386120), (123,138253207696), (123,276237979936), (39,759453118195), (123,1999966380973), (123,2694183597127), (123,7243599399081), (123,8933076209153), (123,24973649399915), (45,69171056061934), (123,52022976948490), (123,27686035235219), (14,23662831028571), (123,2579361239007), (28,58016254962497), (123,6467265376180), (27,38371172567559), (24,64093312566275), (37,7677826111692), (25,23435062701927), (123,35828866856896), (123,66657963917213), (123,15178248897685), (123,23112900837757), (123,9687482386749), (123,31893488310411), (123,47191539576008), (123,56683459963695), (30,10059898509956), (123,2519181481429), (123,51273434652533), (123,12412476555905), (37,19958382764920), (123,45068466111217), (41,21796865799417), (123,37622747927580), (41,38957772816702), (39,53355973301697), (123,26035951113557), (123,49705227661084), (45,46793938582753), (123,44673341273394), (123,56620978058652), (44,56925825569488), (123,38156593585224), (123,27634772479968), (123,5095308468881), (123,10190616937762), (123,20381233875524), (123,40762467751048), (123,81524935502096), (123,163049871004192), (123,326099742008384), (123,652199484016768), (123,1304398968033536), (123,2608797936067072), (123,5217595872134144), (123,10435191744268288), (123,20870383488536576), (123,41740766977073152), (123,83481533954146304), (123,166963067908292608), (123,333926135816585216), (123,667852271633170432), (123,1335704543266340864), (123,2671409086532681728), (123,5342818173065363456), (123,10685636346130726912), (123,21371272692261453824), (123,42742545384522907648), (123,85485090769045815296), (123,170970181538091630592), (123,341940363076183261184), (123,683880726152366522368), (123,1367761452304733044736), (123,2735522904609466089472), (123,5471045809218932178944), (123,10942091618437864357888), (123,21884183236875728715776), (123,43768366473751457431552), (123,87536732947502914863104), (123,175073465895005829726208), (123,350146931790011659452416), (123,700293863580023318904832), (123,1400587727160046637809664), (123,2801175454320093275619328), (123,5602350908640186551238656), (123,11204701817280373102477312), (123,22409403634560746204954624), (123,44818807269121492409909248), (123,89637614538242984819818496), (123,179275229076485969639636992), (123,358550458152971939279273984), (123,717100916305943878558547968), (123,1434201832611887757117095936), (123,2868403665223775514234191872), (123,5736807330447551028468383744), (123,11473614660895102056936767488), (123,22947229321790204113873534976), (123,45894458643580408227747069952), (123,91788917287160816455494139904), (123,183577834574321632910988279808), (123,367155669148643265821976559616), (123,734311338297286531643953119232), (123,1468622676594573063287906238464), (123,2937245353189146126575812476928), (123,5874490706378292253151624953856), (123,11748981412756584506303249907712), (123,23497962825513169012606499815424), (123,46995925651026338025212999630848), (123,93991851302052676050425999261696), (123,187983702604105352100851998523392), (123,375967405208210704201703997046784), (123,751934810416421408403407994093568), (123,1503869620832842816806815988187136), (123,3007739241665685633613631976374272), (123,6015478483331371267227263952748544), (123,12030956966662742534454527905497088), (123,24061913933325485068909055810994176), (123,48123827866650970137818111621988352), (123,96247655733301940275636223243976704), (123,192495311466603880551272446487953408), (123,384990622933207761102544892975906816)]

def packedEncoding : Nat := 0x4000000000000000000000000000000000002000000000000000000000000000000000001000000000000000000000000000000000000800000000000000000000000000000000004400000000000000000000000000000000002200000000000000000000000000000000001100000000000000000000000000000000004880000000000000000000000000000000006440000000000000000000000000000000007220000000000000000000000000000000003910000000000000000000000000000000001c88000000000000000000000000000000004e440000000000000000000000000000000067220000000000000000000000000000000073910000000000000000000000000000000079c8800000000000000000000000000000003ce4400000000000000000000000000000005e72200000000000000000000000000000006f3910000000000000000000000000000000779c880000000000000000000000000000007bce440000000000000000000000000000003de7220000000000000000000000000000005ef3910000000000000000000000000000002f79c880000000000000000000000000000017bce44000000000000000000000000000000bde7220000000000000000000000000000005ef3910000000000000000000000000000002f79c880000000000000000000000000000417bce44000000000000000000000000000060bde7220000000000000000000000000000305ef3910000000000000000000000000000182f79c880000000000000000000000000004c17bce44000000000000000000000000000260bde7220000000000000000000000000001305ef3910000000000000000000000000000982f79c880000000000000000000000000044c17bce44000000000000000000000000006260bde7220000000000000000000000000071305ef3910000000000000000000000000078982f79c8800000000000000000000000007c4c17bce4400000000000000000000000003e260bde72200000000000000000000000005f1305ef39100000000000000000000000006f8982f79c8800000000000000000000000037c4c17bce440000000000000000000000005be260bde7220000000000000000000000006df1305ef39100000000000000000000000036f8982f79c88000000000000000000000005b7c4c17bce44000000000000000000000002dbe260bde7220000000000000000000000016df1305ef391000000000000000000000004b6f8982f79c88000000000000000000000065b7c4c17bce44000000000000000000000032dbe260bde7220000000000000000000000596df1305ef39100000000000000000000002cb6f8982f79c88000000000000000000000165b7c4c17bce440000000000000000000004b2dbe260bde7220000000000000000000006596df1305ef39100000000000000000000032cb6f8982f79c88000000000000000000005965b7c4c17bce44000000000000000000006cb2dbe260bde7220000000000000000000036596df1305ef391000000000000000000001b2cb6f8982f79c8800000000000000000000d965b7c4c17bce44000000000000000000046cb2dbe260bde7220000000000000000000636596df1305ef391000000000000000000071b2cb6f8982f79c8800000000000000000038d965b7c4c17bce440000000000000000005c6cb2dbe260bde7220000000000000000006e36596df1305ef391000000000000000000771b2cb6f8982f79c88000000000000000007b8d965b7c4c17bce44000000000000000003dc6cb2dbe260bde722000000000000000005ee36596df1305ef391000000000000000006f71b2cb6f8982f79c88000000000000000077b8d965b7c4c17bce440000000000000000180300600c0180300600c018030060000000140280500a0140280500a014028050000000120240480901202404809012024048000000110220440881102204408811022044000000108210420841082104208410821042000000104208410821042084108210420841000000102204408811022044088110220440800000101202404809012024048090120240400000500a0140280500a0140280500a0140200000300600c0180300600c0180300600c01000000808080808080808080808080808080000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000888888888888888888888888888888000004cccccccccccccccccccccccccccccc000002aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000007ffffffffffffffffffffffffffffff000004120904824120904824120904824120000002090482412090482412090482412090000001048241209048241209048241209048000000904824120904824120904824120904000000482412090482412090482412090482000000241209048241209048241209048241000000c6318c6318c6318c6318c6318c6318000004a5294a5294a5294a5294a5294a529400000294a5294a5294a5294a5294a5294a520000018c6318c6318c6318c6318c6318c6310000009af135e26bc4d789af135e26bc4d78000004d789af135e26bc4d789af135e26bc40000026bc4d789af135e26bc4d789af135e200000135e26bc4d789af135e26bc4d789af1000000a28a28a28a28a28a28a28a28a28a280000045145145145145145145145145145140000028a28a28a28a28a28a28a28a28a28a2000001451451451451451451451451451451000000f591eb23d647ac8f591eb23d647ac80000047ac8f591eb23d647ac8f591eb23d640000023d647ac8f591eb23d647ac8f591eb2000001eb23d647ac8f591eb23d647ac8f5910000065cb972e5cb972e5cb972e5cb972e5c00000172e5cb972e5cb972e5cb972e5cb972000004b972e5cb972e5cb972e5cb972e5cb900000274e9d3a74e9d3a74e9d3a74e9d3a740000053a74e9d3a74e9d3a74e9d3a74e9d3a000004e9d3a74e9d3a74e9d3a74e9d3a74e9

theorem prefixTable :
    CRTBarrel20.Packed20.residueTable 123 encodedRows 0 factors = true := by
  decide +kernel

theorem basisShape : ∀ v ∈ pivotPlan.zipIdx,
    v.2 < 123 ∧ (v.1.1 < 123 → v.1.1 ≠ v.2) ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

theorem packedBasis :
    pivotPlan.zipIdx.reverse.foldl (quickStep 123) (identityWord CRTBarrel.Packed.width 123) =
      packedEncoding := by
  decide +kernel

theorem packedRows : ∀ j : Fin 123,
    digit CRTBarrel.Packed.width packedEncoding j.val = CRTBarrel.Matrix.read encodedRows j.val := by
  decide +kernel

def field (mir : Bool) : Program := CRTBarrel20.components20 123 mir 0 factors

def logicalProgram (mir : Bool) : Program :=
  twoLevelCircuit 123 46 pivotPlan field Inner.logicalProgram
    (carryProgram 123 46 20 152 carryMasks) mir

def bounds (mir : Bool) : CRTBarrel20.Count :=
  if mir then ⟨234, 59, 17637⟩ else ⟨253, 40, 17696⟩

private theorem encoded_size : encodedRows.size = 123 := rfl
private theorem packed_room : 123 ≤ CRTBarrel.Packed.width := by decide

section
attribute [local irreducible] CRTBarrel.Matrix.applyOps ops CRTBarrel.Matrix.units pivotPlan packedEncoding encodedRows
set_option maxHeartbeats 130000 in
private theorem coordinates_from
    (shape : CRTResidueGroupedBasis.Good 123 pivotPlan)
    (basis : pivotPlan.zipIdx.reverse.foldl (quickStep 123) (identityWord CRTBarrel.Packed.width 123) = packedEncoding)
    (rows : ∀ j : Fin 123, digit CRTBarrel.Packed.width packedEncoding j.val = CRTBarrel.Matrix.read encodedRows j.val) :
    CRTBarrel.Matrix.applyOps (ops 123 pivotPlan) (CRTBarrel.Matrix.units 123) = encodedRows :=
  @CRTResidueGroupedBasis.coordinates 123 pivotPlan shape encodedRows encoded_size packed_room packedEncoding basis rows
end

section
attribute [local irreducible] CRTBarrel.Matrix.applyOps ops CRTBarrel.Matrix.units pivotPlan packedEncoding encodedRows
set_option maxHeartbeats 130000 in
theorem coordinates : CRTBarrel.Matrix.applyOps (ops 123 pivotPlan) (CRTBarrel.Matrix.units 123) = encodedRows :=
  coordinates_from basisShape packedBasis packedRows
end

private theorem field_extent : CRTBarrel20.extent20 factors = 46 := by decide +kernel

private theorem field_allowed : ∀ pair ∈ factors, CRTBarrel20.UsedField20 pair.1 := by
  intro pair hp
  unfold CRTBarrel20.UsedField20
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem carry_taps_ne : ∀ i : Fin 20, carryTaps 46 carryMasks i.val ≠ [] := by decide +kernel

def liveDim (slot : Fin 22) : Nat := min 104 (123-(slot.val-1))

private theorem parity_cert : ∀ i : Fin 20,
    (carryTaps 46 carryMasks i.val).foldr (fun q z => CRTBarrel20.Matrix20.read encodedRows q ^^^ z) 0 =
      carryParityRows.getD i.val 0 := by
  decide +kernel

private theorem quot_zero_cert : ∀ (slot : Fin 22) (i : Fin 77),
    liveDim slot - 46 ≤ i.val →
      CRTBarrel20.clipShift (liveDim slot) 0 (CRTBarrel20.Matrix20.read encodedRows (46 + i.val)) = 0 := by
  decide +kernel

private theorem quot_carry_cert : ∀ (slot : Fin 22) (i : Fin 20),
    CRTBarrel20.clipShift (liveDim slot) (slot.val - 1) (CRTBarrel20.Matrix20.read encodedRows (46 + i.val)) =
      (if slot.val - 1 ≤ i.val then
        CRTBarrel20.clipShift (liveDim slot) 0 (CRTBarrel20.Matrix20.read encodedRows (46 + (i.val - (slot.val - 1))))
      else 0) ^^^
      (if i.val < slot.val - 1 then
        CRTBarrel20.clipShift (liveDim slot) (slot.val - 1) (carryParityRows.getD i.val 0)
      else 0) := by
  decide +kernel

private theorem quot_high_cert : ∀ (slot : Fin 22) (i : Fin 57),
    CRTBarrel20.clipShift (liveDim slot) (slot.val - 1) (CRTBarrel20.Matrix20.read encodedRows (46 + 20 + i.val)) =
      CRTBarrel20.clipShift (liveDim slot) 0 (CRTBarrel20.Matrix20.read encodedRows (46 + (20 + i.val - (slot.val - 1)))) := by
  decide +kernel

private theorem dim_eq_inner (slot : Fin 22) : liveDim slot - 46 = Inner.liveDim slot := by
  unfold liveDim Inner.liveDim; omega

theorem logical_run (slot : Fin 22) (mir : Bool) (x : Nat → Bool) (phase : Bool) (tape : List Bool) :
    run (logicalProgram mir) tape
      (CRTBarrel20.frame20 (CRTBarrel20.plain20 123 (liveDim slot) (CRTBarrel20.entryShift mir slot.val))
        x (liveDim slot) slot.val phase) =
    CRTBarrel20.frame20 (CRTBarrel20.plain20 123 (liveDim slot) (CRTBarrel20.exitShift mir slot.val))
      x (liveDim slot) slot.val phase := by
  have hCoord20 : CRTBarrel20.Matrix20.applyOps (ops 123 pivotPlan) (CRTBarrel20.Matrix20.units 123) = encodedRows := by
    rw [TwoLevel20.applyOps20_eq, TwoLevel20.units20_eq]; exact coordinates
  exact TwoLevel20.run_twoLevel 123 46 (by decide) (by decide) encodedRows encoded_size
    factors field_extent field_allowed prefixTable (ops 123 pivotPlan) hCoord20
    (ops_bounds 123 pivotPlan basisShape) carryMasks carryParityRows liveDim
    (fun s => ⟨by unfold liveDim; omega, Nat.min_le_right ..⟩)
    carry_taps_ne parity_cert quot_zero_cert quot_carry_cert quot_high_cert
    Inner.logicalProgram Inner.logical_scope
    (fun s b y ph t => by rw [dim_eq_inner s]; exact Inner.logical_run s b y ph t)
    slot mir x phase tape

private theorem basis_fits : CRTBarrel20.Fits (· < 154) (basisProgram 123 pivotPlan) := by
  intro instr hi
  obtain ⟨⟨a,b⟩, hp, rfl⟩ := List.mem_map.mp hi
  obtain ⟨ha, hb, sep⟩ := ops_bounds 123 pivotPlan basisShape (a,b) hp
  refine ⟨sep, ?_⟩
  intro q hq
  simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> (unfold Wire at *; omega)

private theorem field_fits (mir : Bool) : CRTBarrel20.Fits (· < 154) (field mir) :=
  CRTBarrel20.fitsComponents 123 mir 0 factors (by decide +kernel) field_allowed

private theorem inner_fits (mir : Bool) :
    CRTBarrel20.Fits (· < 154) (renameProgram (· + 46) (Inner.logicalProgram mir)) :=
  CRTBarrel20.fits_rename (Inner.program_fits mir)
    (fun _ hq => by unfold Wire at *; omega)
    (fun _ _ _ _ h => Nat.add_right_cancel h)

private theorem carry_fits (mir : Bool) :
    CRTBarrel20.Fits (· < 154) (carryProgram 123 46 20 152 carryMasks mir) :=
  TwoLevel20.fits_of_placement
    (CRTBarrel.Placement.carryProgram_fits 123 46 20 152 154 carryMasks mir
      (by decide) (by decide) (by decide) carry_taps_ne)

theorem program_fits (mir : Bool) : CRTBarrel20.Fits (· < 154) (logicalProgram mir) := by
  have b := basis_fits
  have r := CRTBarrel20.fits_reverse b
  have c := carry_fits mir
  have f := field_fits mir
  have inn := inner_fits mir
  cases mir
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append f (CRTBarrel20.fits_append inn c)) r)
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append c (CRTBarrel20.fits_append inn f)) r)

private theorem carry_price (mir : Bool) :
    CRTBarrel20.count (carryProgram 123 46 20 152 carryMasks mir) = ⟨20, 0, 1308⟩ := by
  rw [TwoLevel20.carryProgram_count20]
  have hc : carrySlotsCalc 46 20 carryMasks = 1308 := by decide +kernel
  rw [hc]

attribute [local irreducible] CRTBarrel20.count in
theorem costs (mir : Bool) : CRTBarrel20.count (logicalProgram mir) = bounds mir := by
  let P := basisProgram 123 pivotPlan
  let c := carryProgram 123 46 20 152 carryMasks
  have len : (ops 123 pivotPlan).length = 2136 := by decide +kernel
  have bp : CRTBarrel20.count P = ⟨0, 0, 2136⟩ :=
    (CRTBarrel20.residueBasisPrice 123 pivotPlan).1.trans (congrArg (fun y => (⟨0, 0, y⟩ : CRTBarrel20.Count)) len)
  have brp : CRTBarrel20.count P.reverse = ⟨0, 0, 2136⟩ :=
    (CRTBarrel20.residueBasisPrice 123 pivotPlan).2.trans (congrArg (fun y => (⟨0, 0, y⟩ : CRTBarrel20.Count)) len)
  have fp : CRTBarrel20.count (field mir) = CRTBarrel20.partsPrice20 mir factors :=
    CRTBarrel20.residueFieldPrice 123 mir factors field_allowed
  have inr : CRTBarrel20.count (renameProgram (· + 46) (Inner.logicalProgram mir)) =
      CRTBarrel20.count (Inner.logicalProgram mir) :=
    CRTBarrel20.count_rename (· + 46) _
  have inc := Inner.inner_cost mir
  cases mir
  · change CRTBarrel20.count (P ++ ((field false ++ (renameProgram (· + 46) (Inner.logicalProgram false) ++ c false)) ++ P.reverse)) = _
    rw [CRTBarrel20.count_append, CRTBarrel20.count_append, CRTBarrel20.count_append,
      CRTBarrel20.count_append, bp, brp, fp, inr, inc, carry_price]
    decide +kernel
  · change CRTBarrel20.count (P ++ ((c true ++ (renameProgram (· + 46) (Inner.logicalProgram true) ++ field true)) ++ P.reverse)) = _
    rw [CRTBarrel20.count_append, CRTBarrel20.count_append, CRTBarrel20.count_append,
      CRTBarrel20.count_append, bp, brp, fp, inr, inc, carry_price]
    decide +kernel

theorem width_at_start : Shadow20.liveW20 225 = 123 := by decide +kernel
end ECDSAAdd.Entrant.StairPacket.CRTResidueEarly225
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
namespace ECDSAAdd.Entrant.StairPacket.CRTResidueEarly245
open CRTBarrel.Packed CRTBarrel20 CRTResidueGroupedBasis CRTResidueCorrection CRTResidueEarlyLogic
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Inner

def encodedRows : Array Nat := #[
  385783876061201331433, 539167826784329571642, 488039843209953491572, 529871829770806647993, 469447849182907644274,
  264935914885403323996, 463380499711497139601, 205496515053613555378, 410993030107227110756, 231690249855748569800,
  93697747675985024081, 187395495351970048162, 318572342098349081876, 46848873837992512040, 278096756630370163441,
  556193513260740326882, 522091216162775002052, 434196283494537907576, 57125401002455385649, 95209001670758976082,
  171376203007366156948, 323710605680580518680, 18255828490050148417, 19017238714023618754, 38034477428047237508,
  76068954856094475016, 152137909712188950032, 304275819424377900064, 10396599399664091713, 20793198799328183426,
  41586397598656366852, 75086551219796217928, 150173102439592435856, 300346204879184871712, 590295810358705651711,
  196765270119568550570, 236118324143482260684, 157412216095654840456, 312509546660491227376, 11574427654092267680,
  13889313184910721216, 9259542123273814144, 18374966859414961920, 12249977906276641280, 14699973487531969536,
  9799982325021313024, 17294086455919964160, 11529390970613309440, 13835269164735971328, 9223512776490647552,
  110734534038956018689, 184557556731593364482, 332203602116868056068, 37199882528711787528, 37488253711104902160,
  38064996075891131424, 39218480805463589952, 41525450264608507008, 46139389182898341120, 55367267019478009344,
  277854082610250121216, 555708165220500242432, 521120520082294833152, 451945229805884014592, 313594649253062377472,
  36893488147419103232, 73786976294838206464, 147573952589676412928, 295147905179352825856
]

def factors : List (Nat × Nat) := [(11,1), (13,1), (19,1), (21,1), (25,1), (31,1), (67,1), (73,1), (257,2), (2047,1)]

def paritySourcesTable : List (List Nat) := [[1, 3, 4, 5, 7, 13, 14, 15, 19, 21, 22, 23, 24, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 45, 46, 47, 48, 49, 51, 54, 55, 56, 57], [2, 4, 5, 8, 10, 15, 16, 20, 22, 23, 24, 25, 28, 29, 30, 32, 33, 34, 36, 38, 41, 43, 44, 45, 47, 49, 50, 52, 55, 56, 57, 58], [0, 5, 9, 11, 14, 16, 17, 18, 21, 22, 23, 24, 25, 26, 29, 30, 31, 33, 34, 37, 38, 42, 43, 45, 48, 49, 51, 53, 56, 57, 58, 59], [0, 1, 3, 6, 10, 12, 15, 17, 19, 22, 23, 24, 25, 26, 27, 30, 31, 32, 35, 36, 37, 39, 40, 41, 42, 44, 45, 49, 52, 54, 57, 58, 59], [0, 1, 2, 4, 6, 7, 11, 13, 14, 16, 18, 20, 23, 24, 25, 26, 27, 28, 31, 32, 33, 36, 38, 39, 41, 43, 44, 46, 47, 48, 49, 50, 53, 55, 58, 59], [1, 2, 3, 5, 6, 7, 8, 12, 14, 15, 17, 19, 21, 22, 24, 25, 26, 27, 28, 29, 32, 33, 37, 38, 40, 41, 44, 47, 49, 50, 51, 54, 56, 59], [0, 2, 3, 4, 6, 7, 8, 9, 13, 14, 15, 16, 20, 23, 25, 26, 27, 28, 29, 30, 33, 34, 35, 36, 37, 39, 40, 42, 43, 44, 48, 49, 50, 51, 52, 55, 57], [1, 3, 4, 5, 7, 8, 9, 10, 14, 15, 16, 17, 18, 21, 22, 24, 26, 27, 29, 30, 31, 34, 36, 38, 39, 41, 42, 44, 49, 50, 51, 52, 53, 56, 58], [2, 4, 5, 6, 8, 9, 11, 15, 16, 17, 19, 23, 25, 27, 28, 30, 31, 32, 35, 36, 39, 42, 45, 46, 47, 48, 49, 51, 52, 53, 54, 57, 59]]

def pivotPlan : List (Nat × Nat) := [(69,1125917359621192), (69,2251851899111568), (69,4503686618353952), (53,12385125315571443), (69,32651551881896877), (69,43911000354403399), (69,118221285693802665), (69,145245456800517633), (69,408707887058145387), (59,1132666615200591342), (69,852323971143543050), (69,452677226954727827), (46,387447400645740891), (69,429130011757926020), (48,950731201575168833), (49,885727587807675637), (42,628645219379464711), (69,204916207913533686), (69,407320417145040419), (42,239180741924187654), (69,75901848703298158), (69,142593319327746168), (69,9287452316084883), (27,105634700113656055), (42,666013195987906775), (69,938151058517141774), (59,661286842587300960), (69,848157925485660896), (69,796654148393893388), (34,817302070121119186), (39,442209991853138358), (69,1056935717277732703), (69,134757530399954900), (69,948828286558895120), (69,481761811571881476), (69,591505593108707584), (47,29492670815053026), (53,70893505863226934), (52,743274852906783932), (69,36306159588649902), (52,1061187808282904826), (46,481692009075259638), (69,456570500529487159), (69,1137482426379415036), (69,261927149045180231), (47,232459368212404309), (52,719937697694980391), (69,823365481604304063), (52,655916675734269324), (69,275919877729829414), (69,410084762732851042), (58,1049591648703252176), (69,279613412778440988), (69,348341526914163395), (69,193358445871274607), (58,896760389888518609), (69,473124176773662016), (69,49027992258466433), (59,742713634456547276), (69,350448257278429492), (69,140901984337932531), (69,281803968675865062), (69,563607937351730124), (69,1127215874703460248), (69,2254431749406920496), (69,4508863498813840992), (69,9017726997627681984), (69,18035453995255363968), (69,36070907990510727936)]

def packedEncoding : Nat := 0x1000000000000000000000000000000000000800000000000000000000000000000000000400000000000000000000000000000000000200000000000000000000000000000000001100000000000000000000000000000000001880000000000000000000000000000000001c40000000000000000000000000000000001e20000000000000000000000000000000000f10000000000000000000000000000000000300600c01803006000000000000000000000280500a01402805000000000000000000000240480901202404800000000000000000000220440881102204400000000000000000000210420841082104200000000000000000000208410821042084100000000000000000000204408811022044080000000000000000001202404809012024040000000000000000000a0140280500a014020000000000000000000600c0180300600c0100000000000000000000800080008000800000000000000000000000c000c000c000c00000000000000000000000a000a000a000a00000000000000000000000f000f000f000f00000000000000000000000880088008800880000000000000000000000cc00cc00cc00cc0000000000000000000000aa00aa00aa00aa0000000000000000000000ff00ff00ff00ff0000000000000000000000808080808080808000000000000000000000c0c0c0c0c0c0c0c000000000000000000000a0a0a0a0a0a0a0a000000000000000000010f0f0f0f0f0f0f0f00000000000000000000888888888888888880000000000000000000ccccccccccccccccc0000000000000000000aaaaaaaaaaaaaaaaa0000000000000000001fffffffffffffffff000000000000000000104824120904824120000000000000000000082412090482412090000000000000000000041209048241209048000000000000000000024120904824120904000000000000000000012090482412090482000000000000000000009048241209048241000000000000000000107eacdda4e2f28c20000000000000000000083f566ed271794610000000000000000000041fab376938bca308000000000000000000020fd59bb49c5e51840000000000000000000107eacdda4e2f28c200000000000000000000fd59bb49c5e51841000000000000000000118c6318c6318c6318000000000000000000094a5294a5294a529400000000000000000005294a5294a5294a520000000000000000000318c6318c6318c6310000000000000000001789af135e26bc4d780000000000000000001c4d789af135e26bc40000000000000000001e26bc4d789af135e20000000000000000000f135e26bc4d789af1000000000000000000028a28a28a28a28a280000000000000000001145145145145145140000000000000000000a28a28a28a28a28a20000000000000000000514514514514514510000000000000000000c8f591eb23d647ac80000000000000000001647ac8f591eb23d640000000000000000000b23d647ac8f591eb2000000000000000000191eb23d647ac8f5910000000000000000000e5cb972e5cb972e5c0000000000000000001972e5cb972e5cb9720000000000000000001cb972e5cb972e5cb90000000000000000001a74e9d3a74e9d3a740000000000000000001d3a74e9d3a74e9d3a00000000000000000014e9d3a74e9d3a74e9

theorem prefixTable :
    CRTBarrel20.Packed20.residueTable 69 encodedRows 0 factors = true := by
  decide +kernel

private theorem quotientMasksCheck : ∀ i : Fin 9,
    let sites := paritySourcesTable.getD i.val []
    let q := CRTBarrel.Matrix.read encodedRows (60+i.val)
    let mix := sites.foldl (fun x j => x ^^^ CRTBarrel.Matrix.read encodedRows j) 0
    sites ≠ [] ∧ PeakNodup.nodupMask sites 0 = true ∧ (∀ j ∈ sites, j < 60) ∧
      q &&& (2^(60+i.val)-1) = 0 ∧ q ^^^ mix < 2^(i.val+1) := by
  decide +kernel

theorem quotientMasks : ∀ i : Fin 9,
    let sites := paritySourcesTable.getD i.val []
    let q := CRTBarrel.Matrix.read encodedRows (60+i.val)
    let mix := sites.foldl (fun x j => x ^^^ CRTBarrel.Matrix.read encodedRows j) 0
    sites ≠ [] ∧ sites.Nodup ∧ (∀ j ∈ sites, j < 60) ∧
      q &&& (2^(60+i.val)-1) = 0 ∧ q ^^^ mix < 2^(i.val+1) := by
  intro i
  have h := quotientMasksCheck i
  exact ⟨h.1, PeakNodup.nodup_of_mask _ h.2.1, h.2.2⟩

theorem basisShape : ∀ v ∈ pivotPlan.zipIdx,
    v.2 < 69 ∧ (v.1.1 < 69 → v.1.1 ≠ v.2) ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

theorem packedBasis :
    pivotPlan.zipIdx.reverse.foldl (quickStep 69) (identityWord CRTBarrel.Packed.width 69) =
      packedEncoding := by
  decide +kernel

theorem packedRows : ∀ j : Fin 69,
    digit CRTBarrel.Packed.width packedEncoding j.val = CRTBarrel.Matrix.read encodedRows j.val := by
  decide +kernel

def field (mir : Bool) : Program := CRTBarrel20.components20 69 mir 0 factors

def logicalProgram (mir : Bool) : Program :=
  circuit 69 60 21 98 pivotPlan paritySourcesTable field mir

private theorem encoded_size : encodedRows.size = 69 := rfl
private theorem packed_room : 69 ≤ CRTBarrel.Packed.width := by decide

section
attribute [local irreducible] CRTBarrel.Matrix.applyOps ops CRTBarrel.Matrix.units pivotPlan packedEncoding encodedRows
set_option maxHeartbeats 130000 in
private theorem coordinates_from
    (shape : CRTResidueGroupedBasis.Good 69 pivotPlan)
    (basis : pivotPlan.zipIdx.reverse.foldl (quickStep 69) (identityWord CRTBarrel.Packed.width 69) = packedEncoding)
    (rows : ∀ j : Fin 69, digit CRTBarrel.Packed.width packedEncoding j.val = CRTBarrel.Matrix.read encodedRows j.val) :
    CRTBarrel.Matrix.applyOps (ops 69 pivotPlan) (CRTBarrel.Matrix.units 69) = encodedRows :=
  @CRTResidueGroupedBasis.coordinates 69 pivotPlan shape encodedRows encoded_size packed_room packedEncoding basis rows
end

section
attribute [local irreducible] CRTBarrel.Matrix.applyOps ops CRTBarrel.Matrix.units pivotPlan packedEncoding encodedRows
set_option maxHeartbeats 130000 in
theorem coordinates : CRTBarrel.Matrix.applyOps (ops 69 pivotPlan) (CRTBarrel.Matrix.units 69) = encodedRows :=
  coordinates_from basisShape packedBasis packedRows
end

private theorem parities : ∀ i : Fin 9, (paritySources paritySourcesTable i.val).Nodup ∧
    paritySources paritySourcesTable i.val ≠ [] ∧ ∀ q ∈ paritySources paritySourcesTable i.val, q < 60 := by
  intro i; have h := quotientMasks i; exact ⟨h.2.1, h.1, h.2.2.1⟩

private theorem tested : CRTResidueCorrection.MaskOK 69 60 paritySourcesTable encodedRows := by
  intro i; have h := quotientMasks i; exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private theorem rowValue_agrees (x : Nat → Bool) (row dim : Nat) :
    CRTBarrel.rowValue x row dim = CRTBarrel20.rowValue x row dim := by
  induction dim with
  | zero => rfl
  | succ dim ih => simp only [CRTBarrel.rowValue, CRTBarrel20.rowValue, ih]

private theorem frame21 (rs : CRTBarrel.Matrix.Rows) (x : Nat → Bool) (dim slot : Nat) (ph : Bool) :
    CRTResidueCorrection.frameTagged 21 rs x dim slot ph = CRTBarrel20.frame20 rs x dim slot ph := by
  change State.mk ph (CRTBarrel.Matrix.basis rs x dim _) =
    State.mk ph (CRTBarrel20.Matrix20.basis rs x dim _)
  apply congrArg (State.mk ph)
  funext q
  unfold CRTBarrel.Matrix.basis CRTBarrel20.Matrix20.basis
  split
  · exact rowValue_agrees x _ dim
  · rfl

private theorem field_extent : CRTBarrel20.extent20 factors = 60 := by decide +kernel

private theorem field_allowed : ∀ pair ∈ factors, CRTBarrel20.UsedField20 pair.1 := by
  intro pair hp
  unfold CRTBarrel20.UsedField20
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

attribute [local irreducible] run CRTBarrel20.components20 CRTBarrel20.componentRows20 encodedRows in
set_option maxHeartbeats 180000 in
private theorem fields_run (slot : Fin 22) (dim : Nat) (fit : dim ≤ 69-(slot.val-1))
    (mir : Bool) (x : Nat → Bool) (phase : Bool) (tape : List Bool) :
    run (field mir) tape (CRTResidueCorrection.frameTagged 21
      (CRTBarrel.Packed.windowRows (CRTBarrel.Packed.keepPrefix encodedRows 60) dim (CRTBarrel.entryShift mir slot.val)) x dim slot.val phase) =
    CRTResidueCorrection.frameTagged 21
      (CRTBarrel.Packed.windowRows (CRTBarrel.Packed.keepPrefix encodedRows 60) dim (CRTBarrel.exitShift mir slot.val)) x dim slot.val phase := by
  let rs := CRTBarrel.Packed.windowRows (CRTBarrel.Packed.keepPrefix encodedRows 60) dim (CRTBarrel.entryShift mir slot.val)
  let dst := CRTBarrel.Packed.windowRows (CRTBarrel.Packed.keepPrefix encodedRows 60) dim (CRTBarrel.exitShift mir slot.val)
  let S (rows : CRTBarrel.Matrix.Rows) := CRTBarrel20.frame20 rows x dim slot.val phase
  have size : rs.size = 69 := (CRTBarrel.Packed.windowRows_size ..).trans ((CRTBarrel.Packed.keepPrefix_size ..).trans encoded_size)
  have shortSlot : slot.val < 32 := Nat.lt_trans slot.isLt (by decide)
  have small : 0+CRTBarrel20.extent20 factors ≤ rs.size := by rw [size,field_extent]; decide
  have fieldName : field mir = CRTBarrel20.components20 rs.size mir 0 factors :=
    congrArg (fun n => CRTBarrel20.components20 n mir 0 factors) size.symm
  have mapped : run (CRTBarrel20.components20 rs.size mir 0 factors) tape (S rs) =
      S (CRTBarrel20.componentRows20 mir slot.val 0 factors rs) :=
    CRTBarrel20.frame_components20 rs mir 0 slot.val dim factors shortSlot small field_allowed x phase tape
  have result : CRTBarrel20.componentRows20 mir slot.val 0 factors rs = dst :=
    CRTBarrel20.Packed20.componentRows_keepPrefix 69 dim 60 slot mir encodedRows encoded_size
      (by decide) fit factors field_extent (by decide) prefixTable
  have atField : run (field mir) tape (S rs) =
      run (CRTBarrel20.components20 rs.size mir 0 factors) tape (S rs) :=
    congrArg (fun p => run p tape (S rs)) fieldName
  rw [frame21, frame21]
  exact atField.trans (mapped.trans (congrArg S result))

def liveDim (slot : Fin 22) : Nat := min 60 (69-(slot.val-1))

attribute [local irreducible] run CRTBarrel20.components20 CRTBarrel.Matrix.applyOps ops pivotPlan encodedRows in
set_option maxHeartbeats 180000 in
theorem logical_run (slot : Fin 22) (mir : Bool) (x : Nat → Bool) (phase : Bool) (tape : List Bool) :
    run (logicalProgram mir) tape
      (CRTBarrel20.frame20 (CRTBarrel20.plain20 69 (liveDim slot) (CRTBarrel20.entryShift mir slot.val))
        x (liveDim slot) slot.val phase) =
    CRTBarrel20.frame20 (CRTBarrel20.plain20 69 (liveDim slot) (CRTBarrel20.exitShift mir slot.val))
      x (liveDim slot) slot.val phase := by
  let dim := liveDim slot
  have inside : dim ≤ 60 := Nat.min_le_left ..
  have fits : dim ≤ 69-(slot.val-1) := Nat.min_le_right ..
  let inlet := CRTResidueCorrection.frameTagged 21 (CRTBarrel.plain 69 dim (CRTBarrel.entryShift mir slot.val)) x dim slot.val phase
  let outlet := CRTResidueCorrection.frameTagged 21 (CRTBarrel.plain 69 dim (CRTBarrel.exitShift mir slot.val)) x dim slot.val phase
  have typed : run (logicalProgram mir) tape inlet = outlet :=
    run_circuit 69 60 21 98 pivotPlan paritySourcesTable encodedRows encoded_size (by decide) (by decide)
      basisShape coordinates parities tested slot dim inside field x phase tape mir
      (fun b m => fields_run slot dim fits b x phase m)
  dsimp only [inlet, outlet] at typed
  rw [frame21, frame21] at typed
  exact typed

private def correctionCheck (mir : Bool) : Bool :=
  (correctionProgram 69 60 21 98 paritySourcesTable mir).all fun i =>
    CRTBarrel.Placement.physicalBit i && decide (∀ q ∈ i.wires, q < 100)

private theorem correction_checked (mir : Bool) : correctionCheck mir = true := by
  cases mir
  · simp only [correctionCheck, CRTResidueEarly45.m0_wires_lt]; decide +kernel
  · simp only [correctionCheck, CRTResidueEarly45.m0_wires_lt]; decide +kernel

private theorem correction_fits (mir : Bool) : CRTBarrel20.Fits (· < 100)
    (correctionProgram 69 60 21 98 paritySourcesTable mir) :=
  CRTBarrel20.lateResidueFits (correction_checked mir)

private theorem basis_fits : CRTBarrel20.Fits (· < 100) (basisProgram 69 pivotPlan) := by
  intro instr hi
  obtain ⟨⟨a,b⟩, hp, rfl⟩ := List.mem_map.mp hi
  obtain ⟨ha, hb, sep⟩ := ops_bounds 69 pivotPlan basisShape (a,b) hp
  refine ⟨sep, ?_⟩
  intro q hq
  simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> (unfold Wire at *; omega)

private theorem field_fits (mir : Bool) : CRTBarrel20.Fits (· < 100) (field mir) :=
  CRTBarrel20.fitsComponents 69 mir 0 factors (by decide +kernel) field_allowed

theorem program_fits (mir : Bool) : CRTBarrel20.Fits (· < 100) (logicalProgram mir) := by
  have b := basis_fits
  have r := CRTBarrel20.fits_reverse b
  have c := correction_fits mir
  have f := field_fits mir
  cases mir
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append f (CRTBarrel20.fits_append c r))
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append c (CRTBarrel20.fits_append f r))

theorem logical_scope (mir : Bool) : wires (logicalProgram mir) ⊆ Finset.range 100 :=
  fun q hq => Finset.mem_range.mpr (CRTBarrel20.support (program_fits mir) q hq)

private theorem correction_price (mir : Bool) :
    CRTBarrel20.count (correctionProgram 69 60 21 98 paritySourcesTable mir) =
      (if mir then ⟨0, 9, 904⟩ else ⟨9, 0, 895⟩) := by
  cases mir <;> rw [CRTBarrel20.correctionProgram_count] <;> decide +kernel

attribute [local irreducible] CRTBarrel20.count in
theorem inner_cost (mir : Bool) :
    CRTBarrel20.count (logicalProgram mir) =
      CRTBarrel20.cadd ⟨0, 0, 1999⟩
        (CRTBarrel20.cadd (CRTBarrel20.partsPrice20 mir factors)
          (CRTBarrel20.cadd (if mir then ⟨0, 9, 904⟩ else ⟨9, 0, 895⟩) ⟨0, 0, 1999⟩)) := by
  let P := basisProgram 69 pivotPlan
  let c := correctionProgram 69 60 21 98 paritySourcesTable
  have len : (ops 69 pivotPlan).length = 1999 := by decide +kernel
  have bp : CRTBarrel20.count P = ⟨0, 0, 1999⟩ :=
    (CRTBarrel20.residueBasisPrice 69 pivotPlan).1.trans (congrArg (fun y => (⟨0, 0, y⟩ : CRTBarrel20.Count)) len)
  have brp : CRTBarrel20.count P.reverse = ⟨0, 0, 1999⟩ :=
    (CRTBarrel20.residueBasisPrice 69 pivotPlan).2.trans (congrArg (fun y => (⟨0, 0, y⟩ : CRTBarrel20.Count)) len)
  have fp : CRTBarrel20.count (field mir) = CRTBarrel20.partsPrice20 mir factors :=
    CRTBarrel20.residueFieldPrice 69 mir factors field_allowed
  cases mir
  · change CRTBarrel20.count (P ++ (field false ++ (c false ++ P.reverse))) = _
    rw [CRTBarrel20.count_append, CRTBarrel20.count_append, CRTBarrel20.count_append, bp, brp, fp, correction_price]
  · change CRTBarrel20.count (P ++ (c true ++ (field true ++ P.reverse))) = _
    rw [CRTBarrel20.count_append, CRTBarrel20.count_append, CRTBarrel20.count_append, bp, brp, fp, correction_price]
    decide +kernel

end Inner

def encodedRows : Array Nat := #[
  6531009995037696887338390595393189097, 6949664481899087713449825889969675578, 3265504997518848443669195297696594548, 6279817302920862391671529418647297209, 1925810639562397800112602355051837810,
  8456820634600094687450992950445026908, 2550144618885554107309943755530368401, 2977224068930526009221357090001985202, 5954448137861052018442714180003970404, 1275072309442777053654971877765184200,
  1687908566076083648131818489244882001, 3375817132152167296263636978489764002, 5738889124658684403648182863432598804, 843954283038041824065909244622441000, 1609012092190707211000598261633948401,
  3218024184381414422001196523267896802, 6436048368762828844002393046535793604, 804506046095353605500299130816974200, 2058159477344385867722023835272791601, 3430265795573976446203373058787986002,
  6174478432033157603166071505818374804, 1029079738672192933861011917636395800, 187288484728990103422845613190185537, 374576969457980206845691226380371074, 749153938915960413691382452760742148,
  1352639056376039635831662761929117768, 2705278112752079271663325523858235536, 5410556225504158543326651047716471072, 10633823966279326983230456482242756607, 3544607988759775661076818827414252202,
  6380294379767596189938273889345653964, 708921597751955132215363765482850440, 1251038113679920821556524292028559600, 834025409119947214371016194685706400, 1000830490943936657245219433622847680,
  667220327295957771496812955748565120, 9309768063863224012555847114803969792, 2661904053815707013960412582455060992, 5321049657834713813398586395394624512, 2758449796700214522238769515497472,
  4867852582412143274539005027348480, 3245235054941428849692670018232320, 3894282065929714619631204021878784, 2596188043953143079754136014585856, 3989632049879102649301900624505342977,
  6649386749798504415503167707508904962, 1335072183357980964675245391273272324, 1340267016756261046249857241044763656, 1350656683552821209399080940587746320, 1371436017145941535697528339673711648,
  1412994684332182188294423137845642304, 1496112018704663493488212734189503616, 1662346687449626103875791926877226240, 1994816024939551324650950312252671488, 5981249969692546669828435982942208000,
  1328675973105766356426415483641659392, 2657351946211532712852830967283318784, 5314703892423065425705661934566637568, 10629407784846130851411323869133275136, 10624991603412934719592191256023793664,
  10616159240546542455953926029804830720, 10598494514813757928677395577366904832, 10563165063348188874124334672491053056, 10492506160417050765018212862739349504, 10351188354554774546805969243235942400,
  10068552742830222110381482004229128192, 9503281519381117237532507526215499776, 8372739072482907491834558570188242944, 6111654178686488000438660658133729280, 1589484391093649017646864834024701952,
  3178968782187298035293729668049403904, 6357937564374596070587459336098807808, 2082051162469865157944462189954859008, 4164102324939730315888924379909718016, 8328204649879460631777848759819436032,
  6022585333479594280325241037396115456, 1411346700679861577420025592549474304, 2822693401359723154840051185098948608, 5645386802719446309680102370197897216, 656949639159565636129748258153037824,
  1313899278319131272259496516306075648, 2627798556638262544518993032612151296, 5255597113276525089037986065224302592, 10511194226553050178075972130448605184, 10388564486826773372921487778654453760,
  10143305007374219762612519075066150912, 9652786048469112541994581667889545216, 8671748130658898100758706853536333824, 6709672295038469218286957224829911040, 2785520623797611453343457967417065472,
  5571041247595222906686915934834130944, 508258528911118830143375387425505280, 1016517057822237660286750774851010560, 2033034115644475320573501549702021120, 4066068231288950641147003099404042240,
  8132136462577901282294006198808084480, 5630448958876475581357555915373412352, 627073951473624179484655348504068096, 1254147902947248358969310697008136192, 2508295805894496717938621394016272384,
  5016591611788993435877242788032544768, 10033183223577986871754485576065089536, 9432542480876646760278514669887422464, 8231260995473966537326572857532088320, 5828698024668606091422689232821420032,
  1023572083057885199614921983400083456, 2047144166115770399229843966800166912, 4094288332231540798459687933600333824, 8188576664463081596919375867200667648, 5743329362646836210608295252158578688,
  852834759014345437986134022074400768, 1705669518028690875972268044148801536, 3411339036057381751944536088297603072, 6822678072114763503889072176595206144, 3011532177950200024547687870947655680,
  6023064355900400049095375741895311360, 1412304745521473114960295001547866112, 2824609491042946229920590003095732224, 5649218982085892459841180006191464448, 664613997892457936451903530140172288,
  1329227995784915872903807060280344576, 2658455991569831745807614120560689152, 5316911983139663491615228241121378304
]

def factors : List (Nat × Nat) := [(11,1), (13,1), (19,1), (21,1), (25,1), (31,1), (73,1), (257,2), (2047,1)]

def carryMasks : List Nat := [3812504470392915, 7614816446537967, 15209805981844958, 12400466978229245, 6785976031958962, 13578374923021156, 9123363286143625, 244937549914451, 487601988110063, 965024366856606, 1910083045316413, 3815471150312050, 7612764661289124, 15214460923437321, 12395546833896979, 6789253378443375, 13576167606146270, 9127744481176061, 238855723242482, 490557161268132]

def carryParityRows : List Nat := [5981249969692546669828435982942208001, 1328675973105766356426415483641659394, 2657351946211532712852830967283318788, 5314703892423065425705661934566637576, 10629407784846130851411323869133275153, 10624991603412934719592191256023793698, 10616159240546542455953926029804830788, 10598494514813757928677395577366904969, 10563165063348188874124334672491053330, 10492506160417050765018212862739350053, 10351188354554774546805969243235943498, 10068552742830222110381482004229130388, 9503281519381117237532507526215504168, 8372739072482907491834558570188251729, 6111654178686488000438660658133746851, 1589484391093649017646864834024737094, 3178968782187298035293729668049474188, 6357937564374596070587459336098948376, 2082051162469865157944462189955140145, 4164102324939730315888924379910280291]

def pivotPlan : List (Nat × Nat) := [(123,17592458953800), (123,35185186343056), (123,70370104250656), (47,193517585362675), (123,510180496843693), (123,686109379736647), (123,1847207589005481), (123,2269460263439873), (123,6386060732944491), (53,17697915862101486), (123,13317562046589194), (123,7073081668116883), (40,6053865634089307), (123,6705156431959684), (42,14855175022095169), (43,13839493556225269), (34,9822581550762503), (123,3201815749853430), (123,6364381519654435), (36,3737199090691590), (123,1185966383524462), (123,2228020616087672), (35,17546661414398153), (123,1650542178384119), (34,10406456190103767), (53,14795123572933533), (123,9547749944972804), (123,467175225621488), (123,5189396441765573), (30,13469315324375758), (123,1301407857239822), (123,6249856303220711), (123,14876412854602546), (37,10457955827770903), (38,10920146948129135), (53,16947256023237635), (123,11371160793237577), (42,3129289316166589), (48,6685664104904019), (45,7366811187464957), (42,6015025120064963), (123,14403695756591627), (123,212901390497045), (46,1481223747684650), (123,17845473518614254), (123,13745861712417094), (123,3249860006006319), (51,2344798702741803), (52,4689597405483606), (51,11637672935799235), (123,15939330997360409), (53,9116387321458775), (123,1862622218296545), (123,4547031979411109), (123,1379862752244625), (123,2759725504489250), (123,5519451008978500), (123,11038902017957000), (123,22077804035914000), (123,44155608071828000), (123,88311216143656000), (123,176622432287312000), (123,353244864574624000), (123,706489729149248000), (123,1412979458298496000), (123,2825958916596992000), (123,5651917833193984000), (123,11303835666387968000), (123,22607671332775936000), (123,45215342665551872000), (123,90430685331103744000), (123,180861370662207488000), (123,361722741324414976000), (123,723445482648829952000), (123,1446890965297659904000), (123,2893781930595319808000), (123,5787563861190639616000), (123,11575127722381279232000), (123,23150255444762558464000), (123,46300510889525116928000), (123,92601021779050233856000), (123,185202043558100467712000), (123,370404087116200935424000), (123,740808174232401870848000), (123,1481616348464803741696000), (123,2963232696929607483392000), (123,5926465393859214966784000), (123,11852930787718429933568000), (123,23705861575436859867136000), (123,47411723150873719734272000), (123,94823446301747439468544000), (123,189646892603494878937088000), (123,379293785206989757874176000), (123,758587570413979515748352000), (123,1517175140827959031496704000), (123,3034350281655918062993408000), (123,6068700563311836125986816000), (123,12137401126623672251973632000), (123,24274802253247344503947264000), (123,48549604506494689007894528000), (123,97099209012989378015789056000), (123,194198418025978756031578112000), (123,388396836051957512063156224000), (123,776793672103915024126312448000), (123,1553587344207830048252624896000), (123,3107174688415660096505249792000), (123,6214349376831320193010499584000), (123,12428698753662640386020999168000), (123,24857397507325280772041998336000), (123,49714795014650561544083996672000), (123,99429590029301123088167993344000), (123,198859180058602246176335986688000), (123,397718360117204492352671973376000), (123,795436720234408984705343946752000), (123,1590873440468817969410687893504000), (123,3181746880937635938821375787008000), (123,6363493761875271877642751574016000), (123,12726987523750543755285503148032000), (123,25453975047501087510571006296064000), (123,50907950095002175021142012592128000), (123,101815900190004350042284025184256000), (123,203631800380008700084568050368512000), (123,407263600760017400169136100737024000)]

def packedEncoding : Nat := 0x4000000000000000000000000000000000002000000000000000000000000000000000001000000000000000000000000000000000000800000000000000000000000000000000004400000000000000000000000000000000002200000000000000000000000000000000001100000000000000000000000000000000004880000000000000000000000000000000002440000000000000000000000000000000005220000000000000000000000000000000002910000000000000000000000000000000001488000000000000000000000000000000000a440000000000000000000000000000000045220000000000000000000000000000000062910000000000000000000000000000000031488000000000000000000000000000000018a4400000000000000000000000000000000c5220000000000000000000000000000000462910000000000000000000000000000000631488000000000000000000000000000000718a4400000000000000000000000000000078c5220000000000000000000000000000003c62910000000000000000000000000000001e31488000000000000000000000000000000f18a4400000000000000000000000000000078c5220000000000000000000000000000043c62910000000000000000000000000000061e31488000000000000000000000000000030f18a4400000000000000000000000000001878c52200000000000000000000000000000c3c62910000000000000000000000000000061e31488000000000000000000000000000430f18a4400000000000000000000000000021878c52200000000000000000000000000050c3c62910000000000000000000000000006861e31488000000000000000000000000007430f18a44000000000000000000000000007a1878c522000000000000000000000000007d0c3c6291000000000000000000000000007e861e3148800000000000000000000000003f430f18a4400000000000000000000000001fa1878c52200000000000000000000000000fd0c3c6291000000000000000000000000007e861e3148800000000000000000000000043f430f18a4400000000000000000000000021fa1878c52200000000000000000000000010fd0c3c6291000000000000000000000000487e861e3148800000000000000000000000643f430f18a4400000000000000000000000321fa1878c52200000000000000000000000190fd0c3c6291000000000000000000000004c87e861e3148800000000000000000000002643f430f18a4400000000000000000000001321fa1878c52200000000000000000000004990fd0c3c6291000000000000000000000064c87e861e3148800000000000000000000072643f430f18a4400000000000000000000079321fa1878c5220000000000000000000007c990fd0c3c62910000000000000000000007e4c87e861e31488000000000000000000007f2643f430f18a44000000000000000000007f9321fa1878c522000000000000000000007fc990fd0c3c6291000000000000000000007fe4c87e861e3148800000000000000000007ff2643f430f18a4400000000000000000003ff9321fa1878c52200000000000000000001ffc990fd0c3c629100000000000000000000ffe4c87e861e3148800000000000000000047ff2643f430f18a44000000000000000000180300600c0180300600c018030060000000140280500a0140280500a014028050000000120240480901202404809012024048000000110220440881102204408811022044000000108210420841082104208410821042000000104208410821042084108210420841000000102204408811022044088110220440800000101202404809012024048090120240400000500a0140280500a0140280500a0140200000300600c0180300600c0180300600c0100000000800080008000800080008000800000000000c000c000c000c000c000c000c00000000000a000a000a000a000a000a000a00000000000f000f000f000f000f000f000f00000000000880088008800880088008800880000000400cc00cc00cc00cc00cc00cc00cc0000000200aa00aa00aa00aa00aa00aa00aa0000000700ff00ff00ff00ff00ff00ff00ff00000000808080808080808080808080808080000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000888888888888888888888888888888000004cccccccccccccccccccccccccccccc000002aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000007ffffffffffffffffffffffffffffff000004120904824120904824120904824120000002090482412090482412090482412090000001048241209048241209048241209048000000904824120904824120904824120904000000482412090482412090482412090482000000241209048241209048241209048241000000c6318c6318c6318c6318c6318c6318000004a5294a5294a5294a5294a5294a529400000294a5294a5294a5294a5294a5294a520000018c6318c6318c6318c6318c6318c6310000009af135e26bc4d789af135e26bc4d78000004d789af135e26bc4d789af135e26bc40000026bc4d789af135e26bc4d789af135e200000135e26bc4d789af135e26bc4d789af1000000a28a28a28a28a28a28a28a28a28a280000045145145145145145145145145145140000028a28a28a28a28a28a28a28a28a28a2000001451451451451451451451451451451000000f591eb23d647ac8f591eb23d647ac80000047ac8f591eb23d647ac8f591eb23d640000023d647ac8f591eb23d647ac8f591eb2000001eb23d647ac8f591eb23d647ac8f5910000065cb972e5cb972e5cb972e5cb972e5c00000172e5cb972e5cb972e5cb972e5cb972000004b972e5cb972e5cb972e5cb972e5cb900000274e9d3a74e9d3a74e9d3a74e9d3a740000053a74e9d3a74e9d3a74e9d3a74e9d3a000004e9d3a74e9d3a74e9d3a74e9d3a74e9

theorem prefixTable :
    CRTBarrel20.Packed20.residueTable 123 encodedRows 0 factors = true := by
  decide +kernel

theorem basisShape : ∀ v ∈ pivotPlan.zipIdx,
    v.2 < 123 ∧ (v.1.1 < 123 → v.1.1 ≠ v.2) ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

theorem packedBasis :
    pivotPlan.zipIdx.reverse.foldl (quickStep 123) (identityWord CRTBarrel.Packed.width 123) =
      packedEncoding := by
  decide +kernel

theorem packedRows : ∀ j : Fin 123,
    digit CRTBarrel.Packed.width packedEncoding j.val = CRTBarrel.Matrix.read encodedRows j.val := by
  decide +kernel

def field (mir : Bool) : Program := CRTBarrel20.components20 123 mir 0 factors

def logicalProgram (mir : Bool) : Program :=
  twoLevelCircuit 123 54 pivotPlan field Inner.logicalProgram
    (carryProgram 123 54 20 152 carryMasks) mir

def bounds (mir : Bool) : CRTBarrel20.Count :=
  if mir then ⟨259, 43, 19120⟩ else ⟨268, 34, 19189⟩

private theorem encoded_size : encodedRows.size = 123 := rfl
private theorem packed_room : 123 ≤ CRTBarrel.Packed.width := by decide

section
attribute [local irreducible] CRTBarrel.Matrix.applyOps ops CRTBarrel.Matrix.units pivotPlan packedEncoding encodedRows
set_option maxHeartbeats 130000 in
private theorem coordinates_from
    (shape : CRTResidueGroupedBasis.Good 123 pivotPlan)
    (basis : pivotPlan.zipIdx.reverse.foldl (quickStep 123) (identityWord CRTBarrel.Packed.width 123) = packedEncoding)
    (rows : ∀ j : Fin 123, digit CRTBarrel.Packed.width packedEncoding j.val = CRTBarrel.Matrix.read encodedRows j.val) :
    CRTBarrel.Matrix.applyOps (ops 123 pivotPlan) (CRTBarrel.Matrix.units 123) = encodedRows :=
  @CRTResidueGroupedBasis.coordinates 123 pivotPlan shape encodedRows encoded_size packed_room packedEncoding basis rows
end

section
attribute [local irreducible] CRTBarrel.Matrix.applyOps ops CRTBarrel.Matrix.units pivotPlan packedEncoding encodedRows
set_option maxHeartbeats 130000 in
theorem coordinates : CRTBarrel.Matrix.applyOps (ops 123 pivotPlan) (CRTBarrel.Matrix.units 123) = encodedRows :=
  coordinates_from basisShape packedBasis packedRows
end

private theorem field_extent : CRTBarrel20.extent20 factors = 54 := by decide +kernel

private theorem field_allowed : ∀ pair ∈ factors, CRTBarrel20.UsedField20 pair.1 := by
  intro pair hp
  unfold CRTBarrel20.UsedField20
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem carry_taps_ne : ∀ i : Fin 20, carryTaps 54 carryMasks i.val ≠ [] := by decide +kernel

def liveDim (slot : Fin 22) : Nat := min 114 (123-(slot.val-1))

private theorem parity_cert : ∀ i : Fin 20,
    (carryTaps 54 carryMasks i.val).foldr (fun q z => CRTBarrel20.Matrix20.read encodedRows q ^^^ z) 0 =
      carryParityRows.getD i.val 0 := by
  decide +kernel

private theorem quot_zero_cert : ∀ (slot : Fin 22) (i : Fin 69),
    liveDim slot - 54 ≤ i.val →
      CRTBarrel20.clipShift (liveDim slot) 0 (CRTBarrel20.Matrix20.read encodedRows (54 + i.val)) = 0 := by
  decide +kernel

private theorem quot_carry_cert : ∀ (slot : Fin 22) (i : Fin 20),
    CRTBarrel20.clipShift (liveDim slot) (slot.val - 1) (CRTBarrel20.Matrix20.read encodedRows (54 + i.val)) =
      (if slot.val - 1 ≤ i.val then
        CRTBarrel20.clipShift (liveDim slot) 0 (CRTBarrel20.Matrix20.read encodedRows (54 + (i.val - (slot.val - 1))))
      else 0) ^^^
      (if i.val < slot.val - 1 then
        CRTBarrel20.clipShift (liveDim slot) (slot.val - 1) (carryParityRows.getD i.val 0)
      else 0) := by
  decide +kernel

private theorem quot_high_cert : ∀ (slot : Fin 22) (i : Fin 49),
    CRTBarrel20.clipShift (liveDim slot) (slot.val - 1) (CRTBarrel20.Matrix20.read encodedRows (54 + 20 + i.val)) =
      CRTBarrel20.clipShift (liveDim slot) 0 (CRTBarrel20.Matrix20.read encodedRows (54 + (20 + i.val - (slot.val - 1)))) := by
  decide +kernel

private theorem dim_eq_inner (slot : Fin 22) : liveDim slot - 54 = Inner.liveDim slot := by
  unfold liveDim Inner.liveDim; omega

theorem logical_run (slot : Fin 22) (mir : Bool) (x : Nat → Bool) (phase : Bool) (tape : List Bool) :
    run (logicalProgram mir) tape
      (CRTBarrel20.frame20 (CRTBarrel20.plain20 123 (liveDim slot) (CRTBarrel20.entryShift mir slot.val))
        x (liveDim slot) slot.val phase) =
    CRTBarrel20.frame20 (CRTBarrel20.plain20 123 (liveDim slot) (CRTBarrel20.exitShift mir slot.val))
      x (liveDim slot) slot.val phase := by
  have hCoord20 : CRTBarrel20.Matrix20.applyOps (ops 123 pivotPlan) (CRTBarrel20.Matrix20.units 123) = encodedRows := by
    rw [TwoLevel20.applyOps20_eq, TwoLevel20.units20_eq]; exact coordinates
  exact TwoLevel20.run_twoLevel 123 54 (by decide) (by decide) encodedRows encoded_size
    factors field_extent field_allowed prefixTable (ops 123 pivotPlan) hCoord20
    (ops_bounds 123 pivotPlan basisShape) carryMasks carryParityRows liveDim
    (fun s => ⟨by unfold liveDim; omega, Nat.min_le_right ..⟩)
    carry_taps_ne parity_cert quot_zero_cert quot_carry_cert quot_high_cert
    Inner.logicalProgram Inner.logical_scope
    (fun s b y ph t => by rw [dim_eq_inner s]; exact Inner.logical_run s b y ph t)
    slot mir x phase tape

private theorem basis_fits : CRTBarrel20.Fits (· < 154) (basisProgram 123 pivotPlan) := by
  intro instr hi
  obtain ⟨⟨a,b⟩, hp, rfl⟩ := List.mem_map.mp hi
  obtain ⟨ha, hb, sep⟩ := ops_bounds 123 pivotPlan basisShape (a,b) hp
  refine ⟨sep, ?_⟩
  intro q hq
  simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> (unfold Wire at *; omega)

private theorem field_fits (mir : Bool) : CRTBarrel20.Fits (· < 154) (field mir) :=
  CRTBarrel20.fitsComponents 123 mir 0 factors (by decide +kernel) field_allowed

private theorem inner_fits (mir : Bool) :
    CRTBarrel20.Fits (· < 154) (renameProgram (· + 54) (Inner.logicalProgram mir)) :=
  CRTBarrel20.fits_rename (Inner.program_fits mir)
    (fun _ hq => by unfold Wire at *; omega)
    (fun _ _ _ _ h => Nat.add_right_cancel h)

private theorem carry_fits (mir : Bool) :
    CRTBarrel20.Fits (· < 154) (carryProgram 123 54 20 152 carryMasks mir) :=
  TwoLevel20.fits_of_placement
    (CRTBarrel.Placement.carryProgram_fits 123 54 20 152 154 carryMasks mir
      (by decide) (by decide) (by decide) carry_taps_ne)

theorem program_fits (mir : Bool) : CRTBarrel20.Fits (· < 154) (logicalProgram mir) := by
  have b := basis_fits
  have r := CRTBarrel20.fits_reverse b
  have c := carry_fits mir
  have f := field_fits mir
  have inn := inner_fits mir
  cases mir
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append f (CRTBarrel20.fits_append inn c)) r)
  · exact CRTBarrel20.fits_append b (CRTBarrel20.fits_append (CRTBarrel20.fits_append c (CRTBarrel20.fits_append inn f)) r)

private theorem carry_price (mir : Bool) :
    CRTBarrel20.count (carryProgram 123 54 20 152 carryMasks mir) = ⟨20, 0, 1504⟩ := by
  rw [TwoLevel20.carryProgram_count20]
  have hc : carrySlotsCalc 54 20 carryMasks = 1504 := by decide +kernel
  rw [hc]

attribute [local irreducible] CRTBarrel20.count in
theorem costs (mir : Bool) : CRTBarrel20.count (logicalProgram mir) = bounds mir := by
  let P := basisProgram 123 pivotPlan
  let c := carryProgram 123 54 20 152 carryMasks
  have len : (ops 123 pivotPlan).length = 3353 := by decide +kernel
  have bp : CRTBarrel20.count P = ⟨0, 0, 3353⟩ :=
    (CRTBarrel20.residueBasisPrice 123 pivotPlan).1.trans (congrArg (fun y => (⟨0, 0, y⟩ : CRTBarrel20.Count)) len)
  have brp : CRTBarrel20.count P.reverse = ⟨0, 0, 3353⟩ :=
    (CRTBarrel20.residueBasisPrice 123 pivotPlan).2.trans (congrArg (fun y => (⟨0, 0, y⟩ : CRTBarrel20.Count)) len)
  have fp : CRTBarrel20.count (field mir) = CRTBarrel20.partsPrice20 mir factors :=
    CRTBarrel20.residueFieldPrice 123 mir factors field_allowed
  have inr : CRTBarrel20.count (renameProgram (· + 54) (Inner.logicalProgram mir)) =
      CRTBarrel20.count (Inner.logicalProgram mir) :=
    CRTBarrel20.count_rename (· + 54) _
  have inc := Inner.inner_cost mir
  cases mir
  · change CRTBarrel20.count (P ++ ((field false ++ (renameProgram (· + 54) (Inner.logicalProgram false) ++ c false)) ++ P.reverse)) = _
    rw [CRTBarrel20.count_append, CRTBarrel20.count_append, CRTBarrel20.count_append,
      CRTBarrel20.count_append, bp, brp, fp, inr, inc, carry_price]
    decide +kernel
  · change CRTBarrel20.count (P ++ ((c true ++ (renameProgram (· + 54) (Inner.logicalProgram true) ++ field true)) ++ P.reverse)) = _
    rw [CRTBarrel20.count_append, CRTBarrel20.count_append, CRTBarrel20.count_append,
      CRTBarrel20.count_append, bp, brp, fp, inr, inc, carry_price]
    decide +kernel

theorem width_at_start : Shadow20.liveW20 245 = 123 := by decide +kernel
end ECDSAAdd.Entrant.StairPacket.CRTResidueEarly245
end



section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
end


section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
end


section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
end


section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
end

section
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Arithmetic ECDSAAdd.Entrant.StairPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
end

namespace ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.MappedCompressed ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket ECDSAAdd.Entrant.StairPacket.Partial ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Baselines ECDSAAdd.Challenge

theorem place20_inj (j : Fin 10) :
    ∀ a < liveW20 (start20 j) + 31, ∀ b < liveW20 (start20 j) + 31,
      place20 (start20 j) a = place20 (start20 j) b → a = b := by
  have hg := geom20_facts j
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  have hscr : ∀ k < 10, poolW20 (start20 j) (22 + k) = 1625 + k := by
    intro k hk; unfold poolW20; rw [if_pos (by omega)]; unfold Wire; omega
  have hbank_rng : ∀ i < liveW20 (start20 j),
      (1652 ≤ bankW20 (start20 j) i ∧ bankW20 (start20 j) i ≤ 1744) ∨
      (860 ≤ bankW20 (start20 j) i ∧ bankW20 (start20 j) i ≤ 1043) ∨
      (1603 ≤ bankW20 (start20 j) i ∧ bankW20 (start20 j) i ≤ 1622) := by
    intro i hi
    rcases bank20_cases j (i := i) (by omega) with ⟨_, e⟩ | ⟨_, _, e, _, _⟩ | ⟨_, e, _, _⟩
    · left; rw [e]; unfold Wire at *; omega
    · right; left; have hb0 : b0P20 (start20 j) = 787 + sbP20 (start20 j) := rfl; unfold Wire at *; omega
    · right; right; unfold Wire at *; omega
  intro a ha b hb eq
  unfold place20 at eq
  by_cases ha1 : a < liveW20 (start20 j) <;> by_cases hb1 : b < liveW20 (start20 j)
  · simp only [ha1, hb1, if_true] at eq
    exact bank20_inj j (by omega) (by omega) eq
  · simp only [ha1, hb1, if_true, if_false] at eq
    have ba := hbank_rng a ha1
    by_cases hb2 : b < liveW20 (start20 j) + 21
    · rw [if_pos hb2] at eq
      have tb := tagsP20_getD_range (k := b - liveW20 (start20 j)) (by omega)
      unfold Wire at *; omega
    · rw [if_neg hb2, hscr (b - liveW20 (start20 j) - 21) (by omega)] at eq
      unfold Wire at *; omega
  · simp only [ha1, hb1, if_true, if_false] at eq
    have bb := hbank_rng b hb1
    by_cases ha2 : a < liveW20 (start20 j) + 21
    · rw [if_pos ha2] at eq
      have ta := tagsP20_getD_range (k := a - liveW20 (start20 j)) (by omega)
      unfold Wire at *; omega
    · rw [if_neg ha2, hscr (a - liveW20 (start20 j) - 21) (by omega)] at eq
      unfold Wire at *; omega
  · simp only [ha1, hb1, if_false] at eq
    by_cases ha2 : a < liveW20 (start20 j) + 21 <;> by_cases hb2 : b < liveW20 (start20 j) + 21
    · simp only [ha2, hb2, if_true] at eq
      have := tagsP20_inj (a := a - liveW20 (start20 j)) (b := b - liveW20 (start20 j)) (by omega) (by omega) eq
      omega
    · simp only [ha2, hb2, if_true, if_false] at eq
      have ta := tagsP20_getD_range (k := a - liveW20 (start20 j)) (by omega)
      rw [hscr (b - liveW20 (start20 j) - 21) (by omega)] at eq
      unfold Wire at *; omega
    · simp only [ha2, hb2, if_true, if_false] at eq
      have tb := tagsP20_getD_range (k := b - liveW20 (start20 j)) (by omega)
      rw [hscr (a - liveW20 (start20 j) - 21) (by omega)] at eq
      unfold Wire at *; omega
    · simp only [ha2, hb2, if_false] at eq
      rw [hscr (a - liveW20 (start20 j) - 21) (by omega), hscr (b - liveW20 (start20 j) - 21) (by omega)] at eq
      unfold Wire at *; omega
end ECDSAAdd.Entrant.StairPacket.Shadow20

