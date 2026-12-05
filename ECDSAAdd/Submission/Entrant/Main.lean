import ECDSAAdd.Submission.Entrant.Wave3Initial
import ECDSAAdd.Submission.Entrant.Wave3Field
import ECDSAAdd.Challenge.Contract
import ECDSAAdd.Framework.Semantics
import ECDSAAdd.Framework.WireRename
import ECDSAAdd.Framework.WireRenamePool
import ECDSAAdd.Submission.Entrant.FullLogic
import ECDSAAdd.Submission.Entrant.StairSideA
import ECDSAAdd.Submission.Entrant.Stair44Stock
import ECDSAAdd.Submission.Entrant.OddField
import ECDSAAdd.Submission.Entrant.MainP1
import ECDSAAdd.Submission.Entrant.Mixed20D
import ECDSAAdd.Submission.Entrant.MainM0
import ECDSAAdd.Submission.Entrant.MainA
set_option linter.constructorNameAsVariable false


section
-- OpeningGeometry
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open W3_ContractsB2 WindowFieldView ExteriorPorts

theorem stage45_clear01 (x : Nat) (raw : State)
    (stage : Rolling1588.Integer.Stage base true x p 45 raw.basis) :
    raw.basis (base (Placement5.H 0)) = false ∧ raw.basis (base (Placement5.H 1)) = false := by
  obtain ⟨raw0, hcs, hbasis⟩ := stage
  have hpoolNd : (skywalkPoolWires base).Nodup :=
    skywalkShared_integer_nodup base MappedCompressed.LaneA.laneLogical_config.1
  have h45 : Rolling1588.Integer.encodePrefix base true 45 = Rolling1588.allEncode base true 8 :=
    StairField2V3Trace.encodePrefix_boundary base 8
  have hleg : NewHistory5.RawLegal base 8 raw0.basis := fun j hj =>
    W.stage_group_legal base hpoolNd x p 45 (5 * j) p_prime.pos (by norm_num [p])
      (by omega) (by decide) raw0.basis hcs
  have hm0 : base (Placement5.H 0) = History5.historyMap base (5 * 0) ⟨5, by decide⟩ := rfl
  have hm1 : base (Placement5.H 1) = History5.historyMap base (5 * 0) ⟨9, by decide⟩ := rfl
  rw [hbasis, h45]
  exact ⟨hm0 ▸ Rolling1588.allEncode_hole base true hpoolNd 8 0 (by decide) (by decide) raw0 [] hleg ⟨5, by decide⟩ (Or.inl rfl),
         hm1 ▸ Rolling1588.allEncode_hole base true hpoolNd 8 0 (by decide) (by decide) raw0 [] hleg ⟨9, by decide⟩ (Or.inr rfl)⟩

theorem rest_invol (q : Wire) : Stair44WalkMap.rest (Stair44WalkMap.rest q) = q := by
  by_cases hq : q ∈ ([1558, 1046, 1557, 1048, 1042, 530] : List Wire)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq
    have hf : Stair44WalkMap.rest q = q := by
      unfold Stair44WalkMap.rest Stair44WalkMap.shared
      simp only [Equiv.trans_apply, show base 1542 = 1558 from rfl, show base (Placement5.H 0) = 1046 by decide,
        show base 1541 = 1557 from rfl, show base (Placement5.H 1) = 1048 by decide,
        show base 1026 = 1042 from rfl, show base 514 = 530 from rfl,
        Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4,
        Equiv.swap_apply_of_ne_of_ne h5 h6]
    rw [hf, hf]

theorem phaseHost_invol (q : Wire) :
    Rolling1588Lifetime.phaseHost (Rolling1588Lifetime.phaseHost q) = q := by
  unfold Rolling1588Lifetime.phaseHost
  by_cases hq : q ∈ ([base 1026, base 721, base 1541, base 722, base 1542, base 720] : List Wire)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq
    have hf : ((Equiv.swap (base 1026) (base 721)).trans
        ((Equiv.swap (base 1541) (base 722)).trans (Equiv.swap (base 1542) (base 720)))) q = q := by
      simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
        Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_of_ne_of_ne h5 h6]
    rw [hf, hf]

theorem phaseHost_phaseRelabel (q : Wire) :
    Rolling1588Lifetime.phaseHost (StairPhysicalLayout.phaseRelabel q) = fieldPlace q := by
  delta StairPhysicalLayout.phaseRelabel
  exact phaseHost_invol (fieldPlace q)

theorem pullIn_basis_eq_phaseHost_relabel (st : State) (q : Wire) :
    (pullIn st).basis q = (pullState Rolling1588Lifetime.phaseHost st).basis (StairPhysicalLayout.phaseRelabel q) := by
  change st.basis (fieldPlace q) = st.basis (Rolling1588Lifetime.phaseHost (StairPhysicalLayout.phaseRelabel q))
  rw [phaseHost_phaseRelabel]





end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- OpeningPhases
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open W3_ContractsB2 WindowFieldView ExteriorPorts

open private ECDSAAdd.Entrant.W3_ContractsB2.ref425_all_zero
  ECDSAAdd.Entrant.W3_ContractsB2.restWires_b2
  ECDSAAdd.Entrant.W3_ContractsB2.rest_preserves_of_zero_b2
  ECDSAAdd.Entrant.W3_ContractsB2.holeS395_424
  from ECDSAAdd.Submission.Entrant.Wave3Field

private theorem restSitesInClean425 : ECDSAAdd.Entrant.W3_ContractsB2.restWires_b2.all (fun q =>
    ((pool223 ++ rowOmit18 ++ rowTargets18 87 ++ List.range' 874 60 ++ List.range' 531 30 ++
      List.range' 1556 89 ++ [StairPhysicalLayout.zeroWire]) ++
      (([528,529,530,1042,1043] : List Wire) ++ ECDSAAdd.Entrant.W3_ContractsB2.holeS395_424)).contains q) = true := by decide +kernel

private theorem fixedStockFromClean (s : State) (clean : ∀ q ∈
    (pool223 ++ rowOmit18 ++ rowTargets18 87 ++ List.range' 874 60 ++ List.range' 531 30 ++
      List.range' 1556 89 ++ [StairPhysicalLayout.zeroWire]) ++
      (([528,529,530,1042,1043] : List Wire) ++ ECDSAAdd.Entrant.W3_ContractsB2.holeS395_424), s.basis q = false) :
    pullState Stair44WalkMap.rest s = s :=
  ECDSAAdd.Entrant.W3_ContractsB2.rest_preserves_of_zero_b2 s (fun q h => clean q (List.contains_iff_mem.mp (List.all_eq_true.mp restSitesInClean425 q h)))

private theorem fixedStockTransport (s t : State) (e : s = t) (f : pullState Stair44WalkMap.rest t = t) :
    pullState Stair44WalkMap.rest s = s :=
  (congrArg (pullState Stair44WalkMap.rest) e).trans (f.trans e.symm)

theorem stockBeforePackingRest (x : Nat) (good : WideReference.Bounds x p) (raw : State)
    (stage : Rolling1588.Integer.Stage base true x p 45 raw.basis) (t : List Bool) :
    let ref := run (Shadow20.MergeCut.forward true) t (pullState (OB5.sig 44) raw)
    pullState Stair44WalkMap.rest ref = ref :=
  fixedStockTransport _ _ (congrFun (congrFun (Shadow20.MergeCut.run_eq true) t) (pullState (OB5.sig 44) raw))
    (fixedStockFromClean _ (ECDSAAdd.Entrant.W3_ContractsB2.ref425_all_zero x good raw stage (StockNativeCompare.normalized true x good)
      (stage45_clear01 x raw stage) t))

private theorem openingPack117Support : wires pack117Full ⊆ (d117List ++ realSites117).toFinset := by

  have fromD : d117List.toFinset ⊆ (d117List ++ realSites117).toFinset := by
    intro w used
    exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp used))
  have fromReal : realSites117.toFinset ⊆ (d117List ++ realSites117).toFinset := by
    intro w used
    exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp used))

  unfold pack117Full
  simp only [wires_append, Finset.union_subset_iff]
  exact ⟨⟨signExt117_wires_sub.trans fromD, codec117_wires_sub.1.trans fromReal⟩,
    relocate117_wires_sub.1.trans fromReal⟩

/-- `realSites117` evaluated once (356 entries), so later decides over it do not recompute it. -/
private theorem realSites117_lit : realSites117 =
   [411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432,
    433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454,
    455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476,
    477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498,
    499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520,
    521, 522, 523, 524, 525, 526, 2425, 1051, 1056, 1061, 1066, 1071, 1076, 1081, 1086, 1091, 1096, 1101, 1106,
    1111, 1116, 1053, 1058, 1605, 1602, 1600, 1597, 1595, 1592, 1590, 1166, 1171, 1176, 1181, 1186, 1191, 1196,
    1201, 1206, 1211, 1216, 1221, 1226, 1231, 1236, 1241, 1246, 1251, 1256, 1261, 1266, 1271, 1276, 1281, 1286,
    1291, 1296, 1812, 1807, 1802, 1797, 1792, 1787, 1782, 1777, 1772, 1767, 1762, 1757, 1752, 1747, 1742, 1737,
    1732, 1727, 1722, 1717, 1712, 1707, 1702, 1697, 1692, 1687, 1682, 1677, 1063, 1068, 1073, 1078, 1083, 1088,
    1093, 1098, 1560, 1561, 1103, 1108, 1113, 1118, 1168, 1173, 1178, 1183, 1188, 1193, 1198, 1203, 1208, 1213,
    1218, 1223, 1228, 1233, 1238, 1243, 1248, 1253, 1258, 1263, 1268, 1273, 1278, 1283, 1288, 1674, 1673, 1671,
    1669, 1668, 1666, 1664, 1298, 1810, 1805, 1800, 1795, 1790, 1785, 1780, 1775, 1770, 1765, 1760, 1755, 1750,
    1745, 1740, 1735, 1730, 1725, 1720, 1715, 1710, 1705, 1700, 1695, 1690, 1685, 1680, 1675, 1672, 1670, 1667,
    1665, 1662, 1660, 1657, 1655, 1652, 1650, 1647, 1645, 1642, 1640, 1637, 1635, 1632, 1630, 1627, 1625, 1622,
    1620, 1617, 1615, 1612, 1610, 1607, 1587, 1585, 1582, 1580, 1577, 1575, 1572, 1570, 1567, 1565, 1562, 1663,
    1661, 1659, 1658, 1656, 1654, 1653, 1651, 1649, 1648, 1646, 1644, 1643, 1641, 1639, 1638, 1636, 1634, 1633,
    1631, 1629, 1628, 1626, 1624, 1623, 1621, 1619, 1618, 1616, 1614, 1613, 1611, 1609, 1608, 1606, 1604, 1603,
    1601, 1599, 1598, 1596, 1594, 1593, 1591, 1589, 1588, 1586, 1584] := by
  decide +kernel

/-- `d117List` evaluated once (118 entries). -/
private theorem d117List_lit : d117List =
   [1051, 1056, 1061, 1066, 1071, 1076, 1081, 1086, 1091, 1096, 1101, 1106, 1111, 1116, 1053, 1058, 1605, 1602,
    1600, 1597, 1595, 1592, 1590, 1166, 1171, 1176, 1181, 1186, 1191, 1196, 1201, 1206, 1211, 1216, 1221, 1226,
    1231, 1236, 1241, 1246, 1251, 1256, 1261, 1266, 1271, 1276, 1281, 1286, 1291, 1296, 1812, 1807, 1802, 1797,
    1792, 1787, 1782, 1777, 1772, 1767, 1762, 1757, 1752, 1747, 1742, 1737, 1732, 1727, 1722, 1717, 1712, 1707,
    1702, 1697, 1692, 1687, 1682, 1677, 1063, 1068, 1073, 1078, 1083, 1088, 1093, 1098, 1560, 1561, 1103, 1108,
    1113, 1118, 1168, 1173, 1178, 1183, 1188, 1193, 1198, 1203, 1208, 1213, 1218, 1223, 1228, 1233, 1238, 1243,
    1248, 1253, 1258, 1263, 1268, 1273, 1278, 1283, 1288, 1293] := by
  decide +kernel

theorem opening395TailFixed :
    renameProgram Stair44WalkMap.rest firstPack395Tail = firstPack395Tail := by
  have moving : StairWireCheck.allSites (fun q => decide (Stair44WalkMap.rest q = q)) phaseBMove117 = true := by
    decide +kernel
  have fixed : (d117List ++ realSites117).all (fun w =>
      decide (Stair44WalkMap.rest (phaseRelabel w) = phaseRelabel w)) = true := by
    rw [d117List_lit, realSites117_lit]; decide +kernel
  apply (renameProgram_congr_support _ id _ ?_).trans (StairField2V3Win.renameProgram_id' _)
  intro q used
  simp only [firstPack395Tail, wires_append, Finset.mem_union] at used
  rcases used with move | rehosted
  · exact of_decide_eq_true (StairWireCheck.allSites_sound _ _ moving q move)
  · rw [renameProgram_support, Finset.mem_image] at rehosted
    obtain ⟨w, member, rfl⟩ := rehosted
    exact of_decide_eq_true (List.all_eq_true.mp fixed w (List.mem_toFinset.mp (openingPack117Support member)))




end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- OpeningPlacementBase
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open W3_ContractsB2 WindowFieldView ExteriorPorts

attribute [local irreducible] mixedTrue395F Shadow20.MergeCut.forward Rolling1588TickGap.forward
  Stair44Kernel.firstR firstPack395Tail WindowWalkCosts.firstPackTail StockWalkPrefix.regular

def divisionOpening395 : Program :=
  renameProgram phaseHost (Stair44Kernel.firstR ++ walkTrue395F ++ firstPack395Tail)

private theorem stockOpeningShape : ExteriorDivReady.beginW =
    renameProgram phaseHost (Stair44Kernel.firstR ++ (WindowWalkCosts.forward true 0 ++ WindowWalkCosts.firstPackTail)) := by
  simp only [ExteriorDivReady.beginW, ExteriorDivReady.pack, WindowStartStates.opening,
    WindowKernelPrograms.openWalk, Six505.rename_append, List.append_assoc]

private theorem cut395OpeningShape : walkTrue395F ++ firstPack395Tail =
    StockWalkPrefix.first true ++ renameProgram Stair44WalkMap.rest (mixedTrue395F ++ firstPack395Tail) := by
  simp only [walkTrue395F, StockWalkPrefix.first, Stair44WalkRun.forward, Six505.rename_append,
    opening395TailFixed, List.append_assoc]

private theorem cut425OpeningShape : WindowWalkCosts.forward true 0 ++ WindowWalkCosts.firstPackTail =
    StockWalkPrefix.first true ++ (renameProgram Stair44WalkMap.rest (Shadow20.MergeCut.forward true) ++
      WindowWalkCosts.firstPackTail) := by
  rw [StockWalkPrefix.split]
  simp only [StockWalkPrefix.forwardEnd, WindowWalkCosts.fwd_zero, List.append_nil, List.append_assoc]

private theorem placedStockBeforeTail (first A tail : Program) (a s : State) (m : List Bool)
    (prefixState : pullState Stair44WalkMap.rest (run first m a) = s)
    (fix : ∀ t, pullState Stair44WalkMap.rest (run A t s) = run A t s) :
    run (first ++ (renameProgram Stair44WalkMap.rest A ++ tail)) m a =
      run (A ++ tail) (m.drop (measurementCount first)) s := by
  rw [run_append first,run_take,run_append (renameProgram Stair44WalkMap.rest A),run_append A,
    (renameProgram_counts _ A).2]
  apply congrArg
  apply MappedCompressed.pullState_perm_injective Stair44WalkMap.rest
  rw [run_rename _ Stair44WalkMap.rest.injective,prefixState,fix]

private theorem fieldOpeningInput {o s : State} (F : EntryFrame s) (ag : AgreeOutsideR o s) :
    SkywalkArithmeticInput base F.x (regValue fieldR o.basis) o.basis ∧ pullState phaseHost o = o := by
  have num : skywalkArithmeticNumerator base = fieldR := rfl
  refine ⟨FrontierEntry1591Kernel.paired_input F.x (centerWord (F.Y/2)) s o
    (StairField13V3Clean.entryInput F) (fun q hq => ag.2 q (num ▸ hq)), ?_⟩
  have f := StairField13V3Clean.pull_phaseHost_entry F
  apply State.extensionality
  · rfl
  · funext q
    change o.basis (phaseHost q) = o.basis q
    by_cases h : q ∈ fieldR
    · rw [phaseHost_fix_fieldR q h]
    · have h' : phaseHost q ∉ fieldR := by
        intro hmem
        exact h (phaseHost.injective (phaseHost_fix_fieldR (phaseHost q) hmem) ▸ hmem)
      rw [ag.2 _ h', ag.2 _ h]
      exact congrFun (congrArg State.basis f) q

private theorem throughPlacedOpening (P A : Program) (a : State) (m : List Bool) (s u : State)
    (shape : P = StockWalkPrefix.first true ++ renameProgram Stair44WalkMap.rest A)
    (prefixState : pullState Stair44WalkMap.rest (run (StockWalkPrefix.first true) m a) = s)
    (out : run A (m.drop (measurementCount (StockWalkPrefix.first true))) s = u)
    (fix : pullState Stair44WalkMap.rest u = u) : run P m a = u := by
  apply MappedCompressed.pullState_perm_injective Stair44WalkMap.rest
  rw [shape,run_append,run_take,run_rename _ Stair44WalkMap.rest.injective,prefixState,out,fix]

private theorem firstPlacedPhase (x y : Nat) (o : State) (t : List Bool)
    (input : SkywalkArithmeticInput base x y o.basis) :
    pullState Stair44WalkMap.first (run Stair44Kernel.firstR t o) =
      run (FrontierEntry1591Native.forward base) t o := by
  rw [Stair44Kernel.firstR,run_rename _ Stair44WalkMap.first.injective,WindowStartStates.fixed x y o input]

private theorem actualInitialFrame {o s : State} (F : EntryFrame s) (ag : AgreeOutsideR o s)
    (t after : List Bool) (placed : State) (hp : run Stair44Kernel.firstR t o = placed) :
    ∃ raw : State, Rolling1588.Integer.Stage base true F.x p 45 raw.basis ∧
      pullState Stair44WalkMap.rest (run (StockWalkPrefix.first true) after placed) =
        pullState (OB5.sig 44) raw := by
  have input := (fieldOpeningInput F ag).1
  have stage := Rolling1588.Integer.stage_one base true F.x p _
    (FrontierEntry1591Native.caller_first_stageW base F.sharedNodup F.x _ F.x_pos F.x_lt o t input)
  have eq := firstPlacedPhase F.x _ o t input
  rw [hp] at eq
  exact ⟨_, StockWalkPrefix.cut120 true F.x (StockWalkEndpoints.bounds F.x F.x_pos F.x_lt) _ placed after stage eq⟩

private def startAt45 (raw : State) : State := pullState (OB5.sig 44) raw
def openingPacked395 (t : List Bool) (raw : State) : State := run (mixedTrue395F ++ firstPack395Tail) t (startAt45 raw)
def openingPacked425 (t : List Bool) (raw : State) : State := run (Shadow20.MergeCut.forward true ++ WindowWalkCosts.firstPackTail) t (startAt45 raw)

private theorem packedRest395 (x : Nat) (good : WideReference.Bounds x p) (raw : State)
    (stage : Rolling1588.Integer.Stage base true x p 45 raw.basis) (t : List Bool) :
    pullState Stair44WalkMap.rest (openingPacked395 t raw) = openingPacked395 t raw :=
  (mixedTrue395_pack_state x good raw stage (StockNativeCompare.normalized true x good)
    (stage45_clear01 x raw stage) t [] t []).2.2.2.2.2.2.2.1

private theorem outputsFrom45 (x : Nat) (good : WideReference.Bounds x p) (placed raw : State)
    (stage : Rolling1588.Integer.Stage base true x p 45 raw.basis) (after : List Bool)
    (prefixState : pullState Stair44WalkMap.rest (run (StockWalkPrefix.first true) after placed) = startAt45 raw) :
    let rest := after.drop (measurementCount (StockWalkPrefix.first true))
    run (walkTrue395F ++ firstPack395Tail) after placed = openingPacked395 rest raw ∧
    run (WindowWalkCosts.forward true 0 ++ WindowWalkCosts.firstPackTail) after placed = openingPacked425 rest raw := by
  intro rest
  constructor
  · exact throughPlacedOpening _ _ placed after _ _ cut395OpeningShape prefixState rfl
      (packedRest395 x good raw stage rest)
  · rw [cut425OpeningShape]
    exact placedStockBeforeTail _ _ _ placed _ after prefixState (stockBeforePackingRest x good raw stage)

private theorem placeOpeningPair (P Q first a b : Program) (s z u v : State) (t t0 t1 : List Bool)
    (ps : P = renameProgram phaseHost (first ++ a)) (qs : Q = renameProgram phaseHost (first ++ b))
    (fixed : pullState phaseHost s = s) (split0 : t.take (measurementCount first) = t0)
    (split1 : t.drop (measurementCount first) = t1) (step : run first t0 s = z)
    (left : run a t1 z = u) (right : run b t1 z = v) :
    pullState phaseHost (run P t s) = u ∧ pullState phaseHost (run Q t s) = v := by
  rw [ps,qs,run_rename _ phaseHost.injective,run_rename _ phaseHost.injective,fixed,
    run_append,run_append,split0,split1,step,left,right]
  exact ⟨rfl,rfl⟩

theorem placedOpeningPair {o s : State} (F : EntryFrame s) (ag : AgreeOutsideR o s) (m : List Bool) :
    ∃ (raw : State) (t : List Bool), Rolling1588.Integer.Stage base true F.x p 45 raw.basis ∧
      pullState phaseHost (run divisionOpening395 m o) = openingPacked395 t raw ∧
      pullState phaseHost (run ExteriorDivReady.beginW m o) = openingPacked425 t raw := by
  obtain ⟨t0, h0⟩ : ∃ z, m.take (measurementCount Stair44Kernel.firstR) = z := ⟨_,rfl⟩
  obtain ⟨t1, h1⟩ : ∃ z, m.drop (measurementCount Stair44Kernel.firstR) = z := ⟨_,rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, run Stair44Kernel.firstR t0 o = z := ⟨_,rfl⟩
  obtain ⟨raw, stage, pin⟩ := actualInitialFrame F ag t0 t1 z hz
  obtain ⟨left,right⟩ := outputsFrom45 F.x (StockWalkEndpoints.bounds F.x F.x_pos F.x_lt) z raw stage t1 pin
  have form : divisionOpening395 = renameProgram phaseHost (Stair44Kernel.firstR ++ (walkTrue395F ++ firstPack395Tail)) := by
    rw [divisionOpening395,List.append_assoc]
  exact ⟨raw,_,stage,placeOpeningPair _ _ _ _ _ o z _ _ m t0 t1 form stockOpeningShape
    (fieldOpeningInput F ag).2 h0 h1 hz left right⟩


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- OpeningPlaced
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open W3_ContractsB2 WindowFieldView ExteriorPorts

private theorem openingFieldCoordinate (s : State) :
    pullIn s = pullState phaseRelabel (pullState phaseHost s) := by
  apply State.extensionality
  · rfl
  · exact funext (pullIn_basis_eq_phaseHost_relabel s)

open private ECDSAAdd.Entrant.W3_ContractsB2.phaseRelabel_injective
  from ECDSAAdd.Submission.Entrant.Wave3Field

private theorem fieldRunFromPacked (P : Program) (t : List Bool) (u v a b : State)
    (run0 : run (renameProgram phaseRelabel P) t u = v)
    (ua : a = pullState phaseRelabel u) (vb : b = pullState phaseRelabel v) :
    run P t a = b := by
  rw [ua,vb,← run0]
  exact (run_rename phaseRelabel ECDSAAdd.Entrant.W3_ContractsB2.phaseRelabel_injective P t u).symm

private theorem packedOpeningTransitions (x : Nat) (good : WideReference.Bounds x p) (raw : State)
    (stage : Rolling1588.Integer.Stage base true x p 45 raw.basis) (t m : List Bool) :
    run (renameProgram phaseRelabel cut395WalkF) m (openingPacked395 t raw) = openingPacked425 t raw ∧
    run (renameProgram phaseRelabel cut395WalkR) m (openingPacked425 t raw) = openingPacked395 t raw := by
  have cmp := mixedTrue395_pack_state x good raw stage (StockNativeCompare.normalized true x good)
    (stage45_clear01 x raw stage) t m t m
  exact ⟨cmp.2.1,cmp.2.2.1⟩

private def rawOpeningFacts (x : Nat) (u v : State) : Prop :=
  u.phase = v.phase ∧ u.basis (phaseRelabel WindowFieldCosts.signHost) = StairBridgeDomain.realSign x p 395 ∧
    (∀ q ∈ hosts1524 117 false, u.basis (phaseRelabel q) = false) ∧
    (∀ q, q ∉ diff395L_B2 → u.basis (phaseRelabel q) = v.basis (phaseRelabel q))

private def fieldOpeningFacts (x : Nat) (a b : State) : Prop :=
  a.phase = b.phase ∧ a.basis WindowFieldCosts.signHost = StairBridgeDomain.realSign x p 395 ∧
    (∀ q ∈ hosts1524 117 false, a.basis q = false) ∧ (∀ q, q ∉ diff395 → a.basis q = b.basis q)

private theorem fromPackedFacts (x : Nat) (a b u v : State) (ha : a = pullState phaseRelabel u)
    (hb : b = pullState phaseRelabel v) (h : rawOpeningFacts x u v) : fieldOpeningFacts x a b := by
  rw [ha,hb]
  exact ⟨h.1,h.2.1,h.2.2.1,fun q away => h.2.2.2 q (fun hq => away (List.mem_toFinset.mpr hq))⟩

private theorem collectRawBits (x : Nat) (u v : State) (phase : Bool)
    (ph : u.phase = phase ∧ v.phase = phase)
    (sign : u.basis (phaseRelabel WindowFieldCosts.signHost) = StairBridgeDomain.realSign x p 395)
    (clean : ∀ q ∈ hosts1524 117 false, u.basis (phaseRelabel q) = false)
    (outside : ∀ q, q ∉ diff395L_B2 → u.basis (phaseRelabel q) = v.basis (phaseRelabel q)) :
    rawOpeningFacts x u v := ⟨ph.1.trans ph.2.symm,sign,clean,outside⟩

private def packedStateCertificate (x : Nat) (start0 u395 u425 : State) (m2 mR : List Bool) : Prop :=
    pullState (rowSwapPerm 87) u425 = u425 ∧
    run (renameProgram StairPhysicalLayout.phaseRelabel cut395WalkF) m2 u395 = u425 ∧
    run (renameProgram StairPhysicalLayout.phaseRelabel cut395WalkR) mR u425 = u395 ∧
    (u395.phase = start0.phase ∧ u425.phase = start0.phase) ∧
    u395.basis (StairPhysicalLayout.phaseRelabel WindowFieldCosts.signHost) = StairBridgeDomain.realSign x p 395 ∧
    (∀ q ∈ hosts1524 117 false, u395.basis (StairPhysicalLayout.phaseRelabel q) = false) ∧
    (∀ q, q ∉ diff395L_B2 → u395.basis (StairPhysicalLayout.phaseRelabel q) = u425.basis (StairPhysicalLayout.phaseRelabel q)) ∧
    (pullState Stair44WalkMap.rest u395 = u395 ∧ pullState Stair44WalkMap.rest u425 = u425)

private theorem pullPackedGeometry (x : Nat) (start u v : State) (t n : List Bool)
    (h : packedStateCertificate x start u v t n) : rawOpeningFacts x u v :=
  collectRawBits x u v start.phase h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1

private theorem packedOpeningGeometry (x : Nat) (good : WideReference.Bounds x p) (raw : State)
    (stage : Rolling1588.Integer.Stage base true x p 45 raw.basis) (t : List Bool) :
    rawOpeningFacts x (openingPacked395 t raw) (openingPacked425 t raw) :=
  pullPackedGeometry x (pullState (OB5.sig 44) raw)
    (run (mixedTrue395F ++ firstPack395Tail) t (pullState (OB5.sig 44) raw))
    (run (Shadow20.MergeCut.forward true ++ WindowWalkCosts.firstPackTail) t (pullState (OB5.sig 44) raw))
    [] [] (mixedTrue395_pack_state x good raw stage (StockNativeCompare.normalized true x good)
      (stage45_clear01 x raw stage) t [] t [])

private theorem openingJoinGeometry (x : Nat) (good : WideReference.Bounds x p) (a b raw : State)
    (t : List Bool) (stage : Rolling1588.Integer.Stage base true x p 45 raw.basis)
    (hu : pullState phaseHost a = openingPacked395 t raw) (hv : pullState phaseHost b = openingPacked425 t raw) :
    fieldOpeningFacts x (pullIn a) (pullIn b) :=
  fromPackedFacts x _ _ _ _ ((openingFieldCoordinate a).trans (congrArg (pullState phaseRelabel) hu))
    ((openingFieldCoordinate b).trans (congrArg (pullState phaseRelabel) hv)) (packedOpeningGeometry x good raw stage t)

theorem actualOpening395 {o s : State} (F : EntryFrame s) (ag : AgreeOutsideR o s) (m : List Bool) :
    let a := pullIn (run divisionOpening395 m o)
    let b := pullIn (run ExteriorDivReady.beginW m o)
    a.phase = b.phase ∧ a.basis WindowFieldCosts.signHost = StairBridgeDomain.realSign F.x p 395 ∧
    (∀ q ∈ hosts1524 117 false, a.basis q = false) ∧ (∀ q, q ∉ diff395 → a.basis q = b.basis q) := by
  obtain ⟨raw,t,stage,hu,hv⟩ := placedOpeningPair F ag m
  exact openingJoinGeometry F.x (StockWalkEndpoints.bounds F.x F.x_pos F.x_lt) _ _ raw t stage hu hv

theorem actualOpening395Walks {o s : State} (F : EntryFrame s) (ag : AgreeOutsideR o s) (m n : List Bool) :
    let a := pullIn (run divisionOpening395 m o)
    let b := pullIn (run ExteriorDivReady.beginW m o)
    run cut395WalkF n a = b ∧ run cut395WalkR n b = a := by
  intro a b
  obtain ⟨raw,t,stage,hu,hv⟩ := placedOpeningPair F ag m
  obtain ⟨forward,reverse⟩ := packedOpeningTransitions F.x (StockWalkEndpoints.bounds F.x F.x_pos F.x_lt) raw stage t n
  have ua : a = pullState phaseRelabel (openingPacked395 t raw) :=
    (openingFieldCoordinate _).trans (congrArg (pullState phaseRelabel) hu)
  have vb : b = pullState phaseRelabel (openingPacked425 t raw) :=
    (openingFieldCoordinate _).trans (congrArg (pullState phaseRelabel) hv)
  exact ⟨fieldRunFromPacked _ n _ _ a b forward ua vb,fieldRunFromPacked _ n _ _ b a reverse vb ua⟩



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- ActualDivision78
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open WindowFieldView
open private ECDSAAdd.Entrant.W3_ContractsB3.packetFieldOutput
  from ECDSAAdd.Submission.Entrant.Wave3Initial
open private OddStockLockstep.regValue_run_disjoint_R OddStockLockstep.div_piece1_rel
  OddStockLockstep.odd_cut_tagReady from ECDSAAdd.Submission.Entrant.MainA

open ExteriorPorts

private theorem rolesOutsideBanks_sites {q : Wire} (h : q ∈ allBanks) :
    q ∈ ([10, 13, 16, 19, 22, 25, 28, 31, 35, 39, 43, 47, 51, 55, 59, 63, 67, 71, 74, 77, 80, 83] : List Nat).flatMap
      (fun bk => (List.range 16).map (StairArchiveRelease.fieldPort bk)) := by
  rw [allBanks, Finset.mem_biUnion] at h
  obtain ⟨bk, hbk, hb⟩ := h
  rw [WindowFieldMask.bank, Finset.mem_image] at hb
  obtain ⟨i, hi, rfl⟩ := hb
  have hl : bk ∈ ([10, 13, 16, 19, 22, 25, 28, 31, 35, 39, 43, 47, 51, 55, 59, 63, 67, 71, 74, 77, 80, 83] : List Nat) := by
    simp only [WindowFieldMask.bankIds, Finset.mem_insert, Finset.mem_singleton] at hbk
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  exact List.mem_flatMap.mpr ⟨bk, hl, List.mem_map.mpr ⟨i, List.mem_range.mpr (Finset.mem_range.mp hi), rfl⟩⟩

private theorem rolesOutsideBanks : ∀ q ∈ exclusiveRoles62, q ∉ allBanks := by
  have tested : exclusiveRoles62.all (fun q => !(StairLoan.maskOf
      (([10, 13, 16, 19, 22, 25, 28, 31, 35, 39, 43, 47, 51, 55, 59, 63, 67, 71, 74, 77, 80, 83] : List Nat).flatMap
        (fun bk => (List.range 16).map (StairArchiveRelease.fieldPort bk)))).testBit q) = true := by
    decide +kernel
  intro q mem bank
  have bit := (Bool.not_eq_true' _).mp (List.all_eq_true.mp tested q mem)
  rw [StairLoan.testBit_maskOf] at bit
  exact of_decide_eq_false bit (rolesOutsideBanks_sites bank)

theorem actualOpeningFits {o s : State} (F : EntryFrame s) (ag : AgreeOutsideR o s)
    (hR : regValue fieldR o.basis = P1Life.oddWord (F.Y/2)) (m : List Bool) :
    let a := run divisionOpening395 m o
    let rows := fieldRows (StockRowVector.rows F.x p)
    ∃ n, (∀ j ∈ bankIds, rows j < 63145) ∧
      (∀ j ∈ bankIds, ArchiveStockRows.Chronology (5*j-5) F.x p (rows j)) ∧
      Fits78 rows (initialCode true) (pullIn a) (pullIn (run (cut eps 1) n o)) ∧
      (pullIn a).basis WindowFieldCosts.signHost = StairBridgeDomain.realSign F.x p 395 := by
  intro a rows
  obtain ⟨n, rb, hist, fit⟩ := divisionRecordedOpening F ag m
  obtain ⟨ph,sg,hosts,ext⟩ := actualOpening395 F ag m
  have rc := recordedOpeningRoles F _ n (firstPhaseOdd F ag hR n)
  refine ⟨n,rb,hist,initialFits78_from425 rows _ _ _ _ fit ph ext hosts ?_,sg⟩
  intro q mem
  have nd : q ∉ diff395 := fun hd => (diff395_disjoint_core78 q hd).2.2.2.1 mem
  exact (ext q nd).trans ((fit.outside q (rolesOutsideBanks q mem)).trans (rc q mem))

theorem actualDivisionThrough78 {tOdd tStd : State} (F : EntryFrame tStd) (hag : AgreeOutsideR tOdd tStd)
    (hR : regValue fieldR tOdd.basis = P1Life.oddWord (F.Y/2)) (m m1 m2 mG : List Bool) :
    let a1 := run divisionOpening395 m tOdd
    let rows := fieldRows (StockRowVector.rows F.x p)
    ∃ m0 : List Bool,
    let w1 := run (cut eps 1) m0 tOdd
    let a2 := run (StairSchedule.fieldRename (firstPacketQ1524 true)) m1 a1
    let w2 := run (StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf true)) m1 w1
    let a3 := run (StairSchedule.fieldRename FourScratchWindow.clearProgram) m2 a2
    let w3 := run (StairSchedule.fieldRename FourScratchWindow.clearProgram) m2 w2
    ∃ (n3 nG : List Bool) (origin : BasisState), FrontierReplay1591.Context origin ∧
      origin (base 2400) = true ∧ TraceOK F.x origin ∧
      OddRel P1Life.oddWord P1Life.oddWord w3 (run (cut eps 3) n3 tStd) ∧
      Fits78 rows (midCode78 true) (pullIn (run (liftF (group78SignExt true)) mG a3))
        (pullIn (run (liftF (WindowFieldCosts.ogroup true 1 78)) nG w3)) ∧
      OCutExt 79 origin (pullIn (run (liftF (WindowFieldCosts.ogroup true 1 78)) nG w3)) := by
  intro a1 rows
  obtain ⟨n, rb, h, fit, sg⟩ := actualOpeningFits F hag hR m
  exact ⟨n, divisionThroughGroup78 F a1 rows rb h n m1 m2 mG hag hR fit sg⟩



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- DivisionTracked
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram

private theorem firstFitsTracked (divide isA : Bool)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (en : origin (base 2400) = true) (x : Nat) (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int) (p : Int)))
    (X Y : Fp) (hz : FirstZero.FirstHyp divide origin X Y)
    (a w b s_rec : State) (m : List Bool)
    (rows : Nat → Nat) (code : Nat → CodecBitSliceVerify.Cols)
    (fit : Fits78 rows code (pullIn a) (pullIn w))
    (hwb_ry : OddStockLockstep.AgreeRY w b)
    (hrec : Rolling1588Frame.EncodedFieldFrame isA origin X Y s_rec)
    (hpb_fp : ∀ q, StairWireCheck.fpSup q = true → (pullState StairField13V3.fieldMap b).basis q = s_rec.basis q)
    (hRw : regValue OddStockLockstep.fieldR w.basis = P1Life.oddWord X)
    (hYw : regValue OddStockLockstep.fieldY w.basis = JointOdd1588.firstYIn divide Y)
    (hcleanIn : ∀ q ∈ (StairSchedule.exclusiveRoles ++ hostPlan.firstPacket divide).map StairField13V3.fieldMap,
      b.basis q = false)
    (hcleanOut : ∀ q ∈ StairSchedule.exclusiveRoles.map StairField13V3.fieldMap,
      (run (StairSchedule.fieldRename (Rolling1588.placedFirstPacket divide)) m b).basis q = false) :
    Fits78 rows code
      (pullIn (run (StairSchedule.fieldRename (firstPacketQ1524 divide)) m a))
      (pullIn (run (StairSchedule.fieldRename
        (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf divide)) m w)) ∧
      ∀ q ∈ diff395,
        (pullIn (run (StairSchedule.fieldRename (firstPacketQ1524 divide)) m a)).basis q = (pullIn a).basis q ∧
        (pullIn (run (StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf divide)) m w)).basis q = (pullIn w).basis q := by
  obtain ⟨phase, outside, keep, hosts, exclusive⟩ := firstPacketQ1524_step_ag divide isA
    origin ctx en x hx trace X Y hz a w b s_rec m fit.phase fit.outside fit.hostsClean fit.exclClean
    hwb_ry hrec hpb_fp hRw hYw hcleanIn hcleanOut
  refine ⟨⟨phase, outside, ?_, hosts, exclusive⟩, fun q hq => keep q (Finset.mem_union_right _ hq)⟩
  intro j hj i hi
  have site : StairArchiveRelease.fieldPort j i ∈ banks78Wires :=
    Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
  exact (keep _ (Finset.mem_union_left _ site)).1.trans (fit.bytes j hj i hi)


open private OddStockLockstep.firstBefore_eps OddStockLockstep.firstRolesAfter_eps
  OddStockLockstep.R0_eq OddStockLockstep.sig511_511 from ECDSAAdd.Submission.Entrant.MainA

private theorem divisionFirstTracked {tStd : State} (F : EntryFrame tStd)
    (a w : State) (m0 m1 : List Bool) (rows : Nat → Nat) (code : Nat → CodecBitSliceVerify.Cols)
    (fit : Fits78 rows code (pullIn a) (pullIn w))
    (rel : OddRel P1Life.oddWord centerWord w (run (cut eps 1) m0 tStd)) :
    Fits78 rows code
      (pullIn (run (StairSchedule.fieldRename (firstPacketQ1524 true)) m1 a))
      (pullIn (run (StairSchedule.fieldRename
        (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf true)) m1 w)) ∧
      ∀ q ∈ diff395,
        (pullIn (run (StairSchedule.fieldRename (firstPacketQ1524 true)) m1 a)).basis q = (pullIn a).basis q ∧
        (pullIn (run (StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf true)) m1 w)).basis q = (pullIn w).basis q := by
  have hcleanIn_raw : ∀ q ∈ (StairSchedule.exclusiveRoles ++ hostPlan.firstPacket true).map fieldMap,
      (run (cut eps 1) m0 tStd).basis q = false :=
    OddStockLockstep.firstBefore_eps tStd ⟨F⟩ m0
  have hcleanOut_raw : ∀ q ∈ StairSchedule.exclusiveRoles.map fieldMap,
      (run (StairSchedule.fieldRename (Rolling1588.placedFirstPacket true)) m1 (run (cut eps 1) m0 tStd)).basis q = false :=
    cleanCut_after OddStockLockstep.firstRolesAfter_eps
      (by rw [cut_succ eps 1 (eL 1 (by decide)), e1_L]) tStd ⟨F⟩ m0 m1
  obtain ⟨b1, hb1⟩ : ∃ st, run (cut eps 1) m0 tStd = st := ⟨_, rfl⟩
  rw [hb1] at rel hcleanIn_raw hcleanOut_raw
  obtain ⟨Q1, hstep1⟩ := ern1 F.x (StairOpenWiring.entryPlans F.x)
  obtain ⟨n0, hrel1, root, mpR, ⟨Froot, fx⟩, hreach1⟩ := hstep1 tStd tStd ⟨⟨F, rfl⟩, rfl⟩ m0
  obtain ⟨r0, hr0⟩ : ∃ s, run R0 mpR root = s := ⟨_, rfl⟩
  have hrel1_b1 : AgreeOutside (Δv 87) b1 r0 := by
    have h1 := hrel1.1
    rw [← ecut1, hb1, hreach1, hr0] at h1
    exact h1
  have actual_r := FrontierEntry1591Kernel.paired_input Froot.x Froot.Y.val Froot.source root Froot.input Froot.outsideNumerator
  let mp := mpR.take (measurementCount (renameProgram Rolling1588Lifetime.phaseHost (Rolling1588TickGap.firstPhase true)))
  let mS := mpR.drop (measurementCount (renameProgram Rolling1588Lifetime.phaseHost (Rolling1588TickGap.firstPhase true)))
  obtain ⟨orig_r, facts_r, legal_r, frames_r⟩ := Rolling1588Lifetime.entry_first_prepared
    Froot.sharedNodup Froot.historyAbove Froot.selectorsAway Froot.x Froot.Y Froot.x_pos Froot.x_lt
    Froot.source root mp Froot.input Froot.phase Froot.outsideNumerator Froot.numerator
  have ctx_r := Rolling1588Lifetime.prepared_context Froot.sharedNodup Froot.selectorsAway
    Froot.transcript Froot.x Froot.Y Froot.source orig_r facts_r legal_r Froot.selectorG_zero Froot.selectorS_zero
  have frameA_r := frames_r true
  have bits := Rolling1588Lifetime.first_clean true Froot.sharedNodup Froot.historyAbove Froot.x _ Froot.x_pos Froot.x_lt root mp actual_r
  have work := Rolling1588Lifetime.first_work_zero true Froot.sharedNodup Froot.x _ root mp actual_r
  have parity := Rolling1588Lifetime.first_parity true Froot.sharedNodup Froot.historyAbove Froot.x _ Froot.x_pos Froot.x_lt root mp actual_r
  rw [lf_eq] at frameA_r bits work parity
  obtain ⟨v, hv⟩ : ∃ v : State, run (Rolling1588.firstPhase true) mp root = v := ⟨_, rfl⟩
  rw [hv] at frameA_r bits work parity
  have hR0_eq : r0 = run (StairSchedule.paritySetup ++ StairSchedule.hostedX) mS v := by
    rw [← hr0, OddStockLockstep.R0_eq, run_append, first_phase_hosted true Froot.sharedNodup Froot.historyAbove Froot.x _ Froot.x_pos Froot.x_lt root mp actual_r, hv]
  have flag511 := Rolling1588Frame.field_special_at orig_r.basis (Froot.Y / 2) 0 v 511 (by simp) frameA_r
  have in511 : v.basis (base 511) = true :=
    (by rw [OddStockLockstep.sig511_511] at flag511; exact flag511 : v.basis (base 511) = orig_r.basis (base 511)).trans
      (trace_last Froot.x Froot.x_pos Froot.x_lt orig_r.basis facts_r.trace)
  have in1542 : v.basis (base 1542) = false := bits _ (by simp [FrontierEntry1591Native.workSites])
  have flags := field_flags orig_r.basis ctx_r (Froot.Y / 2) 0 v frameA_r
  have hag_fv := hosted_agree_force v flags.1 in511 flags.2 in1542 work parity mS
  let origin' := writeBit orig_r.basis (base 2400) true
  have ctx' := FrontierEntry1591.context_control_set orig_r.basis ctx_r true
  have trace' : skywalkTapeControls origin' (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (Froot.x : Int) (p : Int)) := by
    rw [FrontierEntry1591.trace_control_set]; exact facts_r.trace
  have input' := Rolling1588.frame_control_set orig_r.basis (Froot.Y / 2) 0 v true frameA_r
  have en' : origin' (base 2400) = true := by simp [origin', writeBit]
  have hpb_fp : ∀ q, StairWireCheck.fpSup q = true → (pullState fieldMap b1).basis q = (force v).basis q := by
    intro q hq
    have h1 := hrel1_b1.2 (fieldMap q) (fpSup_not_delta87 q hq)
    have h2 : (pullState fieldMap r0).basis q = (force v).basis q := by
      rw [hR0_eq, pullState_fieldMap_basis]; exact hag_fv q (fpSup_not_E q hq)
    exact h1.trans h2
  have hpb_ry : ∀ q ∈ ryWires, (pullState fieldMap b1).basis q = (force v).basis q := by
    intro q hq
    have h1 := hrel1_b1.2 (fieldMap q) (ryWires_not_delta87 q hq)
    have h2 : (pullState fieldMap r0).basis q = (force v).basis q := by
      rw [hR0_eq, pullState_fieldMap_basis]; exact hag_fv q (ryWires_not_E q hq)
    exact h1.trans h2
  have hv_vals := encodedFieldFrame_values true origin' (Froot.Y / 2) 0 (force v) input'
  have hbR : regValue fieldR b1.basis = centerWord (Froot.Y / 2) := by
    rw [← pullState_fieldMap_regValue_R]
    exact (regValue_congr _ _ _ (fun q hq => hpb_ry q ((mem_ryWires_iff q).mpr (Or.inl hq)))).trans hv_vals.1
  have hbY : regValue fieldY b1.basis = centerWord 0 := by
    rw [← pullState_fieldMap_regValue_Y]
    exact (regValue_congr _ _ _ (fun q hq => hpb_ry q ((mem_ryWires_iff q).mpr (Or.inr hq)))).trans hv_vals.2
  exact firstFitsTracked true true origin' ctx' en' Froot.x Froot.x_lt trace' (Froot.Y / 2) 0
    ⟨fun h => absurd h (by decide), fun _ => rfl⟩ a w b1 (force v) m1 rows code fit rel.1 input'
    hpb_fp (rel.2.1 _ hbR) (rel.2.2 _ hbY) hcleanIn_raw hcleanOut_raw


open private ECDSAAdd.Entrant.W3_ContractsB3.borrowedBoundary
  ECDSAAdd.Entrant.W3_ContractsB3.protectedPacketSite
  ECDSAAdd.Entrant.W3_ContractsB3.protectedPacketSites
  ECDSAAdd.Entrant.W3_ContractsB3.packetBoundaryProgram
  ECDSAAdd.Entrant.W3_ContractsB3.packetBoundarySupport
  from ECDSAAdd.Submission.Entrant.Wave3Initial

private theorem clearFieldKeepsDiff (s : State) (m : List Bool) (q : Wire) (mem : q ∈ diff395) :
    (pullIn (run (StairSchedule.fieldRename FourScratchWindow.clearProgram) m s)).basis q = (pullIn s).basis q := by
  rw [ECDSAAdd.Entrant.W3_ContractsB3.borrowedBoundary, StairField2V3RecScratch.pullIn_liftF]
  apply run_preserves_outside
  rw [renameProgram_support]
  intro h
  obtain ⟨w,use,rfl⟩ := Finset.mem_image.mp h
  have away := StairWireCheck.allSites_sound _ _ (ECDSAAdd.Entrant.W3_ContractsB3.packetBoundarySupport true) w
    (show w ∈ wires (ECDSAAdd.Entrant.W3_ContractsB3.packetBoundaryProgram true) from use)
  have prot := ECDSAAdd.Entrant.W3_ContractsB3.protectedPacketSite _ (Or.inr (Or.inl mem))
  exact Bool.false_ne_true (((Bool.not_eq_true' _).mp away).symm.trans (List.contains_iff_mem.mpr prot))

open WindowFieldView
open private ECDSAAdd.Entrant.W3_ContractsB3.packetFieldOutput
  from ECDSAAdd.Submission.Entrant.Wave3Initial
open private OddStockLockstep.regValue_run_disjoint_R OddStockLockstep.div_piece1_rel
  OddStockLockstep.odd_cut_tagReady from ECDSAAdd.Submission.Entrant.MainA

theorem divisionThroughGroup78Tracked {tOdd tStd : State} (F : EntryFrame tStd) (a1 : State)
    (rows : Nat → Nat) (rb : ∀ j ∈ bankIds, rows j < 63145)
    (history : ∀ j ∈ bankIds, ArchiveStockRows.Chronology (5*j-5) F.x p (rows j))
    (m0 m1 m2 mG : List Bool) (hag : AgreeOutsideR tOdd tStd)
    (hR : regValue fieldR tOdd.basis = P1Life.oddWord (F.Y/2))
    (fit : Fits78 rows (initialCode true) (pullIn a1) (pullIn (run (cut eps 1) m0 tOdd)))
    (hsign : (pullIn a1).basis WindowFieldCosts.signHost = StairBridgeDomain.realSign F.x p 395) :
    let w1 := run (cut eps 1) m0 tOdd
    let a2 := run (StairSchedule.fieldRename (firstPacketQ1524 true)) m1 a1
    let w2 := run (StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf true)) m1 w1
    let a3 := run (StairSchedule.fieldRename FourScratchWindow.clearProgram) m2 a2
    let w3 := run (StairSchedule.fieldRename FourScratchWindow.clearProgram) m2 w2
    ∃ (n3 nG : List Bool) (origin : BasisState), FrontierReplay1591.Context origin ∧
      origin (base 2400) = true ∧ TraceOK F.x origin ∧
      OddRel P1Life.oddWord P1Life.oddWord w3 (run (cut eps 3) n3 tStd) ∧
      Fits78 rows (midCode78 true) (pullIn (run (liftF (group78SignExt true)) mG a3))
        (pullIn (run (liftF (WindowFieldCosts.ogroup true 1 78)) nG w3)) ∧
      OCutExt 79 origin (pullIn (run (liftF (WindowFieldCosts.ogroup true 1 78)) nG w3)) ∧
      ∀ q ∈ diff395, (pullIn (run (liftF (group78SignExt true)) mG a3)).basis q = (pullIn a1).basis q ∧
        (pullIn (run (liftF (WindowFieldCosts.ogroup true 1 78)) nG w3)).basis q = (pullIn w1).basis q := by
  intro w1 a2 w2 a3 w3
  obtain ⟨fit2, keep2⟩ := divisionFirstTracked F a1 w1 m0 m1 rows (initialCode true) fit (firstPhaseOdd F hag hR m0)
  have fit3 : Fits78 rows (initialCode true) (pullIn a3) (pullIn w3) :=
    firstFieldBoundaryFits true rows (initialCode true) a2 w2 m2 fit2
  let n2 := WindowFieldJourney.joinTapes (cut eps 1) m0 m1
  let n3 := WindowFieldJourney.joinTapes (cut eps 2) n2 m2
  have rel2 := OddStockLockstep.div_piece1_rel F hag hR m0 m1
  rw [← entryFirstPhase] at rel2
  have rel3 : OddRel P1Life.oddWord P1Life.oddWord w3 (run (cut eps 3) n3 tStd) := by
    have e2 : cut eps 2 = cut eps 1 ++ StairSchedule.fieldRename (Rolling1588.placedFirstPacket true) := by
      rw [cut_succ eps 1 (eL 1 (by decide)), e1_L]
    have e3 : cut eps 3 = cut eps 2 ++ StairSchedule.fieldRename FourScratchWindow.clearProgram := by
      rw [cut_succ eps 2 (eL 2 (by decide)), e2_L]
    rw [e3, WindowFieldJourney.joined, e2, WindowFieldJourney.joined]
    exact oddRel_disjoint _ (disjoint_ryWires_fieldRename clearProgram_notRY) rel2 m2
  obtain ⟨⟨rec,fr,ag,cv,win⟩,loan⟩ := entryCut3_pin_loan_full F n3
  obtain ⟨origin,ctx,en,tr,cut1,_⟩ := odd_cut_ocutExt 1 (by decide) (by decide) F.x w3 _ rec rel3 fr ag loan
  have tag := OddStockLockstep.odd_cut_tagReady F.x F.x_pos F.x_lt w3 _ rec rel3 ag cv win
  have sign := sign395_from_record F.x rows rb history (pullIn a3) (pullIn w3) origin ctx tr cut1.ocut fit3
    ((firstAndClearSign a1 m1 m2).trans hsign) (recordedPrefixFive F.x w3 _ rec rel3 ag win)
  obtain ⟨nG, throughGroup, keepG, cut79⟩ := group78_step_fits78 true F.x rows rb origin ctx en tr history mG _ _
    fit3 cut1 tag.2 sign
  refine ⟨n3,nG,origin,ctx,en,tr,rel3,?_,?_,?_⟩
  · rw [StairField2V3RecScratch.pullIn_liftF, StairField2V3RecScratch.pullIn_liftF]
    exact throughGroup
  · rw [StairField2V3RecScratch.pullIn_liftF]
    exact cut79


  · intro q hq
    rw [StairField2V3RecScratch.pullIn_liftF,StairField2V3RecScratch.pullIn_liftF]
    exact ⟨(keepG q hq).trans ((clearFieldKeepsDiff a2 m2 q hq).trans (keep2 q hq).1),
      (run_preserves_outside _ nG (pullIn w3) q (diff395_not_in_ogroup78 true 1 78 (by decide) (by decide) q hq)).trans
        ((clearFieldKeepsDiff w2 m2 q hq).trans (keep2 q hq).2)⟩


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- DivisionPinned78
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram


open WindowFieldView
open private ECDSAAdd.Entrant.W3_ContractsB3.packetFieldOutput
  from ECDSAAdd.Submission.Entrant.Wave3Initial
open private OddStockLockstep.regValue_run_disjoint_R OddStockLockstep.div_piece1_rel
  OddStockLockstep.odd_cut_tagReady OddStockLockstep.odd_cut_signReady from ECDSAAdd.Submission.Entrant.MainA

theorem divisionThroughGroup78Pinned {tOdd tStd : State} (F : EntryFrame tStd) (a1 : State)
    (rows : Nat → Nat) (rb : ∀ j ∈ bankIds, rows j < 63145)
    (history : ∀ j ∈ bankIds, ArchiveStockRows.Chronology (5*j-5) F.x p (rows j))
    (m0 m1 m2 mG : List Bool) (hag : AgreeOutsideR tOdd tStd)
    (hR : regValue fieldR tOdd.basis = P1Life.oddWord (F.Y/2))
    (fit : Fits78 rows (initialCode true) (pullIn a1) (pullIn (run (cut eps 1) m0 tOdd)))
    (hsign : (pullIn a1).basis WindowFieldCosts.signHost = StairBridgeDomain.realSign F.x p 395) :
    let w1 := run (cut eps 1) m0 tOdd
    let a2 := run (StairSchedule.fieldRename (firstPacketQ1524 true)) m1 a1
    let w2 := run (StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf true)) m1 w1
    let a3 := run (StairSchedule.fieldRename FourScratchWindow.clearProgram) m2 a2
    let w3 := run (StairSchedule.fieldRename FourScratchWindow.clearProgram) m2 w2
    ∃ (n3 nG : List Bool) (origin : BasisState), FrontierReplay1591.Context origin ∧
      origin (base 2400) = true ∧ TraceOK F.x origin ∧
      OddRel P1Life.oddWord P1Life.oddWord w3 (run (cut eps 3) n3 tStd) ∧
      OCut 1 origin (pullIn w3) ∧
      regValue WindowFieldCosts.p0Sites (pullIn w3).basis ∈ TagPack1542.used7 ∧
      SignReady (pullIn w3) ∧
      Fits78 rows (midCode78 true) (pullIn (run (liftF (group78SignExt true)) mG a3))
        (pullIn (run (liftF (WindowFieldCosts.ogroup true 1 78)) nG w3)) ∧
      OCutExt 79 origin (pullIn (run (liftF (WindowFieldCosts.ogroup true 1 78)) nG w3)) ∧
      ∀ q ∈ diff395, (pullIn (run (liftF (group78SignExt true)) mG a3)).basis q = (pullIn a1).basis q ∧
        (pullIn (run (liftF (WindowFieldCosts.ogroup true 1 78)) nG w3)).basis q = (pullIn w1).basis q := by
  intro w1 a2 w2 a3 w3
  obtain ⟨fit2, keep2⟩ := _root_.ECDSAAdd.Entrant.W3_ContractsB3.divisionFirstTracked F a1 w1 m0 m1 rows (initialCode true) fit (firstPhaseOdd F hag hR m0)
  have fit3 : Fits78 rows (initialCode true) (pullIn a3) (pullIn w3) :=
    firstFieldBoundaryFits true rows (initialCode true) a2 w2 m2 fit2
  let n2 := WindowFieldJourney.joinTapes (cut eps 1) m0 m1
  let n3 := WindowFieldJourney.joinTapes (cut eps 2) n2 m2
  have rel2 := OddStockLockstep.div_piece1_rel F hag hR m0 m1
  rw [← entryFirstPhase] at rel2
  have rel3 : OddRel P1Life.oddWord P1Life.oddWord w3 (run (cut eps 3) n3 tStd) := by
    have e2 : cut eps 2 = cut eps 1 ++ StairSchedule.fieldRename (Rolling1588.placedFirstPacket true) := by
      rw [cut_succ eps 1 (eL 1 (by decide)), e1_L]
    have e3 : cut eps 3 = cut eps 2 ++ StairSchedule.fieldRename FourScratchWindow.clearProgram := by
      rw [cut_succ eps 2 (eL 2 (by decide)), e2_L]
    rw [e3, WindowFieldJourney.joined, e2, WindowFieldJourney.joined]
    exact oddRel_disjoint _ (disjoint_ryWires_fieldRename clearProgram_notRY) rel2 m2
  obtain ⟨⟨rec,fr,ag,cv,win⟩,loan⟩ := entryCut3_pin_loan_full F n3
  obtain ⟨origin,ctx,en,tr,cut1,_⟩ := odd_cut_ocutExt 1 (by decide) (by decide) F.x w3 _ rec rel3 fr ag loan
  have tag := OddStockLockstep.odd_cut_tagReady F.x F.x_pos F.x_lt w3 _ rec rel3 ag cv win
  have sign := sign395_from_record F.x rows rb history (pullIn a3) (pullIn w3) origin ctx tr cut1.ocut fit3
    ((firstAndClearSign a1 m1 m2).trans hsign) (recordedPrefixFive F.x w3 _ rec rel3 ag win)
  obtain ⟨nG, throughGroup, keepG, cut79⟩ := group78_step_fits78 true F.x rows rb origin ctx en tr history mG _ _
    fit3 cut1 tag.2 sign
  have ready := OddStockLockstep.odd_cut_signReady F.x 1 w3 _ rec rel3 fr ag cv win
  refine ⟨n3,nG,origin,ctx,en,tr,rel3,cut1.ocut,tag.2,ready,?_,?_,?_⟩
  · rw [StairField2V3RecScratch.pullIn_liftF, StairField2V3RecScratch.pullIn_liftF]
    exact throughGroup
  · rw [StairField2V3RecScratch.pullIn_liftF]
    exact cut79


  · intro q hq
    rw [StairField2V3RecScratch.pullIn_liftF,StairField2V3RecScratch.pullIn_liftF]
    exact ⟨(keepG q hq).trans ((_root_.ECDSAAdd.Entrant.W3_ContractsB3.clearFieldKeepsDiff a2 m2 q hq).trans (keep2 q hq).1),
      (run_preserves_outside _ nG (pullIn w3) q (diff395_not_in_ogroup78 true 1 78 (by decide) (by decide) q hq)).trans
        ((_root_.ECDSAAdd.Entrant.W3_ContractsB3.clearFieldKeepsDiff w2 m2 q hq).trans (keep2 q hq).2)⟩


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- Cut395StockSpecial
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open W3_ContractsB2 WindowFieldView ExteriorPorts


def referenceFixedSites395 : List Wire := [2425,528,529,530,1043,1556,1813]

private theorem fixedReadPlacement : referenceFixedSites395.all (fun q =>
    decide (WindowFieldView.wire q = q) && !(wireBlock base 0 512 ++ wireBlock base 1028 512).contains q) = true := by
  decide +kernel

private theorem frameOutsideEncoding (wordR wordY : Fp → Nat) (c : Nat) (origin : BasisState)
    (X Y : Fp) (s : State) (h : RouteA.Rolling1588.CutFrame wordR wordY c origin X Y s)
    (q : Wire) (noRegisters : q ∉ ryWires) (noHistory : q ∉ wireBlock base 0 512 ++ wireBlock base 1028 512) :
    s.basis q = origin q := by
  obtain ⟨raw,_,pair,encoded⟩ := h
  have cover : wires (Rolling1588.allEncodeCut base c 102) ⊆
      (wireBlock base 0 512 ++ wireBlock base 1028 512).toFinset := by
    rw [Rolling1588.allEncodeCut_support_eq]
    exact NewHistory5.allEncode_history_support base 102 (by decide)
  rw [encoded,run_preserves_outside _ _ _ _ (fun used => noHistory (List.mem_toFinset.mp (cover used)))]
  exact pair.2.2 q (fun h => noRegisters ((mem_ryWires_iff q).mpr (Or.inl h)))
    (fun h => noRegisters ((mem_ryWires_iff q).mpr (Or.inr h)))

theorem referenceFixedSiteRead (c : Nat) (origin : BasisState) (s : State) (cut : OCut c origin s)
    (q : Wire) (atSite : q ∈ referenceFixedSites395) (noReg : q ∉ ryWires)
    (used : q ∈ surface) (notTag : q ≠ base 720) : s.basis q = origin q := by
  obtain ⟨_,X,Y,ideal,fr,tracks⟩ := cut
  have check := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp fixedReadPlacement q atSite)
  have coord := of_decide_eq_true check.1
  have away : q ∉ wireBlock base 0 512 ++ wireBlock base 1028 512 := fun member => Bool.false_ne_true (((Bool.not_eq_true' _).mp check.2).symm.trans (List.contains_iff_mem.mpr member))
  have bit := frameOutsideEncoding _ _ c origin X Y _ fr q noReg away
  change ideal.basis (WindowFieldView.wire q) = origin q at bit
  rw [coord] at bit
  exact (tracks q used notTag).trans bit

open private WindowFieldView.packetUses from ECDSAAdd.Submission.Entrant.MainM0

private theorem groupTouchesSurface (d : Bool) (j n : Nat) (lo : 1 ≤ j) (hi : j+n ≤ 85) :
    ∀ q ∈ wires (WindowFieldCosts.ogroup d j n), q ∈ surface ∧ q ≠ base 720 := by
  unfold WindowFieldCosts.ogroup
  induction n generalizing j with
  | zero => simp [PacketSequence.program,wires]
  | succ n ih =>
    intro q used
    cases d <;> simp only [PacketSequence.program,Bool.false_eq_true,if_false,if_true,wires_append,Finset.mem_union] at used
    · rcases used with tail | head
      · exact ih (j+1) (by omega) (by omega) q tail
      · exact WindowFieldView.packetUses false j lo (by omega) (WindowFieldCosts.ot_opk_sub false j head)
    · rcases used with head | tail
      · exact WindowFieldView.packetUses true j lo (by omega) (WindowFieldCosts.ot_opk_sub true j head)
      · exact ih (j+1) (by omega) (by omega) q tail

theorem groupPreservesFixedSites395 (origin : BasisState) (s : State) (t : List Bool)
    (c1 : OCut 1 origin s) (c79 : OCut 79 origin (run (WindowFieldCosts.ogroup true 1 78) t s))
    (q : Wire) (mem : q ∈ referenceFixedSites395) (noReg : q ∉ ryWires) :
    (run (WindowFieldCosts.ogroup true 1 78) t s).basis q = s.basis q := by
  by_cases used : q ∈ wires (WindowFieldCosts.ogroup true 1 78)
  · have scope := groupTouchesSurface true 1 78 (by decide) (by decide) q used
    exact (referenceFixedSiteRead 79 origin _ c79 q mem noReg scope.1 scope.2).trans
      (referenceFixedSiteRead 1 origin _ c1 q mem noReg scope.1 scope.2).symm
  · exact run_preserves_outside _ t s q used


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- Cut395FirstSpecial
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a

open private OddStockLockstep.base_not_ryWires_of_zeroRegion
  OddStockLockstep.allEncode_510_free
  OddStockLockstep.q6Clean_of_encoded5
  OddStockLockstep.q6Clean_of_agreeRY
  OddStockLockstep.fixedLayout_r_eq
  OddStockLockstep.fixedLayout_y_eq
  OddStockLockstep.endpointL_r_eq
  OddStockLockstep.endpointL_y_eq
  OddStockLockstep.convWork_clean_of_encodedCanonical
  OddStockLockstep.bcWork_clean_of_encodedCanonical
  OddStockLockstep.yHosts44_sub_fieldY
  OddStockLockstep.converterLayout760_word_eq_fieldR
  OddStockLockstep.converterLayout760_wires_nodup
  from ECDSAAdd.Submission.Entrant.MainA


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open private ECDSAAdd.Entrant.W3_ContractsB3.packetFieldOutput
  from ECDSAAdd.Submission.Entrant.Wave3Initial

private theorem fixedFieldCoordinates395 : referenceFixedSites395.all (fun q =>
    decide (OB5.sig 511 q = q ∧ Prefix1590.borrow q = q) &&
    !(wireBlock base 0 512 ++ wireBlock base 1028 512).contains q) = true := by decide +kernel

private theorem packetFrameFixed395 (wr wy : Fp → Nat) (mode : Bool) (origin : BasisState)
    (X Y : Fp) (s : State) (frame : JointOdd1588.EncodedFieldFrameOdd wr wy mode origin X Y s)
    (q : Wire) (site : q ∈ referenceFixedSites395) (noReg : q ∉ ryWires) : s.basis q = origin q := by
  obtain ⟨raw,_,pair,encoded⟩ := frame
  have check := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp fixedFieldCoordinates395 q site)
  have fixed := (of_decide_eq_true check.1).1
  have cover : wires (Rolling1588.allEncode base mode 102) ⊆ (wireBlock base 0 512 ++ wireBlock base 1028 512).toFinset := by
    rw [Rolling1588.allEncode_support_eq]
    exact NewHistory5.allEncode_history_support base 102 (by decide)
  have away : q ∉ wires (Rolling1588.allEncode base mode 102) := fun used =>
    Bool.false_ne_true (((Bool.not_eq_true' _).mp check.2).symm.trans
      (List.contains_iff_mem.mpr (List.mem_toFinset.mp (cover used))))
  have bit := congrArg (fun st : State => st.basis q) encoded
  change s.basis (OB5.sig 511 q) = (run (Rolling1588.allEncode base mode 102) [] raw).basis q at bit
  rw [fixed,run_preserves_outside _ _ _ _ away] at bit
  exact bit.trans (pair.2.2 q (fun h => noReg ((mem_ryWires_iff q).mpr (Or.inl h)))
    (fun h => noReg ((mem_ryWires_iff q).mpr (Or.inr h))))

private theorem stockFirstSpecialFromFrame (divide isA : Bool)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (en : origin (base 2400) = true) (x : Nat) (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int) (p : Int)))
    (X Y : Fp) (hz : FirstZero.FirstHyp divide origin X Y)
    (w b s_rec : State) (m : List Bool)
    (hwb_ry : OddStockLockstep.AgreeRY w b)
    (hrec : Rolling1588Frame.EncodedFieldFrame isA origin X Y s_rec)
    (hpb_fp : ∀ q, StairWireCheck.fpSup q = true → (pullState StairField13V3.fieldMap b).basis q = s_rec.basis q)
    (hRw : regValue OddStockLockstep.fieldR w.basis = P1Life.oddWord X)
    (hYw : regValue OddStockLockstep.fieldY w.basis = JointOdd1588.firstYIn divide Y)
    (hcleanIn : ∀ q ∈ (StairSchedule.exclusiveRoles ++ hostPlan.firstPacket divide).map StairField13V3.fieldMap,
      b.basis q = false)
    (hcleanOut : ∀ q ∈ StairSchedule.exclusiveRoles.map StairField13V3.fieldMap,
      (run (StairSchedule.fieldRename (Rolling1588.placedFirstPacket divide)) m b).basis q = false) :
    ∀ q ∈ referenceFixedSites395, q ∉ ryWires →
    (pullIn (run (StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf divide)) m w)).basis q =
      (pullIn w).basis q := by
  let P_odd := JointOdd1588.placedFirstPacketOdd WindowCallerCosts.oddFirstHalf divide
  let P_std := Rolling1588.placedFirstPacket divide
  have hfp_odd : ∀ q ∈ wires P_odd, StairWireCheck.fpSup q = true :=
    StairWireCheck.allSites_sound StairWireCheck.fpSup P_odd
      (JointOdd1588.placedFirstPacketOdd_passSup WindowCallerCosts.oddFirstHalf divide
        (WindowCallerCosts.oddFirstHalf_support divide))
  have hfp_std : ∀ q ∈ wires P_std, StairWireCheck.fpSup q = true :=
    StairWireCheck.allSites_sound StairWireCheck.fpSup P_std
      (by cases divide; exact StairFirstPacketKernel.passSup_false; exact StairFirstPacketKernel.passSup_true)

  have coords (s : State) (q : Wire) : (pullState fieldMap s).basis q = (pullIn s).basis (Prefix1590.borrow q) :=
    congrArg s.basis (firstFieldCoordinates q)
  let s_odd := OddStockLockstep.spliceRY (pullState StairField13V3.fieldMap w) s_rec
  have hframe_odd : JointOdd1588.EncodedFieldFrameOdd P1Life.oddWord (JointOdd1588.firstYIn divide) isA origin X Y s_odd :=
    OddStockLockstep.encodedFieldFrame_spliceRY P1Life.oddWord (JointOdd1588.firstYIn divide) isA origin X Y
      (pullState StairField13V3.fieldMap w) s_rec hrec
      (by rw [OddStockLockstep.pullState_fieldMap_regValue_R]; exact hRw)
      (by rw [OddStockLockstep.pullState_fieldMap_regValue_Y]; exact hYw)
  have hrun_odd := JointOdd1588.placedFirstPacketOdd_frame WindowCallerCosts.oddFirstHalf divide isA
    (OddFullPassBridge.oddFirstHalf_law divide) (WindowCallerCosts.oddFirstHalf_support divide)
    origin ctx en x hx trace X Y hz s_odd m hframe_odd
  have hrun_std := Rolling1588.placedFirstPacket_frame divide isA origin ctx en x hx trace X Y hz s_rec m hrec
  have hpw_sodd : ∀ q, StairWireCheck.fpSup q = true → (pullState StairField13V3.fieldMap w).basis q = s_odd.basis q := by
    intro q hfp
    by_cases hry : q ∈ OddStockLockstep.ryWires
    · simp only [s_odd, OddStockLockstep.spliceRY, hry, if_true]
    · simp only [s_odd, OddStockLockstep.spliceRY, hry, if_false]
      exact ((OddStockLockstep.pullState_fieldMap_agreeRY hwb_ry).2 q hry).trans (hpb_fp q hfp)
  have wz := run_local_increment P_odd (pullState fieldMap w) s_odd m (fun q hq => hpw_sodd q (hfp_odd q hq))
  have bz := run_local_increment P_std (pullState fieldMap b) s_rec m (fun q hq => hpb_fp q (hfp_std q hq))
  have stdAg (q : Wire) (inside : StairWireCheck.fpSup q = true) :
      (run P_std m (pullState fieldMap b)).basis q = (run P_std m s_rec).basis q := by
    by_cases used : q ∈ wires P_std
    · exact bz.2 q used
    · rw [run_preserves_outside P_std m _ q used, run_preserves_outside P_std m _ q used]
      exact hpb_fp q inside
  have cout : OddStockLockstep.AgreeRY (run P_odd m s_odd) (run P_std m s_rec) :=
    OddStockLockstep.encodedFieldFrame_agreeRY P1Life.oddWord (JointOdd1588.firstYOut divide) isA origin _ _ _ _ _ _
      (by rw [hrun_odd.1, hrun_std.1]; rfl) hrun_odd.2 hrun_std.2
  have roleIn (q : Wire) (hq : q ∈ StairSchedule.exclusiveRoles) : (pullState fieldMap w).basis q = false :=
    ((OddStockLockstep.pullState_fieldMap_agreeRY hwb_ry).2 q (OddStockLockstep.exclusiveRoles_not_ryWires q hq)).trans
      (hcleanIn _ (List.mem_map.mpr ⟨q, List.mem_append_left _ hq, rfl⟩))
  have hostIn (q : Wire) (hq : q ∈ hostPlan.firstPacket divide) : (pullState fieldMap w).basis q = false :=
    ((OddStockLockstep.pullState_fieldMap_agreeRY hwb_ry).2 q (OddStockLockstep.hosts_not_ryWires 87 (by decide) q
      (by simpa [StairV3Primitives.hostPlan] using hq))).trans
      (hcleanIn _ (List.mem_map.mpr ⟨q, List.mem_append_right _ hq, rfl⟩))
  have roleOut (q : Wire) (hq : q ∈ StairSchedule.exclusiveRoles) :
      (run P_odd m (pullState fieldMap w)).basis q = false := by
    by_cases used : q ∈ wires P_odd
    · have clean := hcleanOut (fieldMap q) (List.mem_map.mpr ⟨q, hq, rfl⟩)
      have lowered : (run P_std m (pullState fieldMap b)).basis q = false := by
        rw [StairField13V3.fieldRename_eq] at clean
        have pin : (pullState fieldMap (run (renameProgram fieldMap P_std) m b)).basis q = false := clean
        rwa [run_rename fieldMap fieldMap_injective] at pin
      exact (wz.2 q used).trans ((cout.2 q (OddStockLockstep.exclusiveRoles_not_ryWires q hq)).trans
        ((stdAg q (hfp_odd q used)).symm.trans lowered))
    · rw [run_preserves_outside P_odd m _ q used]
      exact roleIn q hq
  have hreb_w := JointOdd1588.hostedFirstPacketOdd_run_eq WindowCallerCosts.oddFirstHalf divide
    (WindowCallerCosts.oddFirstHalf_support divide) m (pullState fieldMap w) roleIn hostIn roleOut
  intro q atSite noReg
  have check := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp fixedFieldCoordinates395 q atSite)
  have fixed : Prefix1590.borrow q = q := (of_decide_eq_true check.1).2
  have inputCoord : (pullState fieldMap w).basis q = (pullIn w).basis q := by
    change w.basis (fieldMap q) = w.basis (fieldPlace q)
    rw [firstFieldCoordinates,fixed]
  rw [ECDSAAdd.Entrant.W3_ContractsB3.packetFieldOutput,hreb_w,fixed]
  by_cases used : q ∈ wires P_odd
  · have before := packetFrameFixed395 _ _ isA origin X Y s_odd hframe_odd q atSite noReg
    have after := packetFrameFixed395 _ _ isA origin _ _ (run P_odd m s_odd) hrun_odd.2 q atSite noReg
    exact (wz.2 q used).trans (after.trans (before.symm.trans ((hpw_sodd q (hfp_odd q used)).symm.trans inputCoord)))
  · exact (run_preserves_outside P_odd m _ q used).trans inputCoord

open private OddStockLockstep.firstBefore_eps OddStockLockstep.firstRolesAfter_eps
  OddStockLockstep.R0_eq OddStockLockstep.sig511_511 from ECDSAAdd.Submission.Entrant.MainA

theorem divisionFirstPreservesFixed395 {tStd : State} (F : EntryFrame tStd) (w : State) (m0 m1 : List Bool)
    (rel : OddRel P1Life.oddWord centerWord w (run (cut eps 1) m0 tStd)) :
    ∀ q ∈ referenceFixedSites395, q ∉ ryWires →
      (pullIn (run (StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf true)) m1 w)).basis q =
        (pullIn w).basis q := by
  have hcleanIn_raw : ∀ q ∈ (StairSchedule.exclusiveRoles ++ hostPlan.firstPacket true).map fieldMap,
      (run (cut eps 1) m0 tStd).basis q = false :=
    OddStockLockstep.firstBefore_eps tStd ⟨F⟩ m0
  have hcleanOut_raw : ∀ q ∈ StairSchedule.exclusiveRoles.map fieldMap,
      (run (StairSchedule.fieldRename (Rolling1588.placedFirstPacket true)) m1 (run (cut eps 1) m0 tStd)).basis q = false :=
    cleanCut_after OddStockLockstep.firstRolesAfter_eps
      (by rw [cut_succ eps 1 (eL 1 (by decide)), e1_L]) tStd ⟨F⟩ m0 m1
  obtain ⟨b1, hb1⟩ : ∃ st, run (cut eps 1) m0 tStd = st := ⟨_, rfl⟩
  rw [hb1] at rel hcleanIn_raw hcleanOut_raw
  obtain ⟨Q1, hstep1⟩ := ern1 F.x (StairOpenWiring.entryPlans F.x)
  obtain ⟨n0, hrel1, root, mpR, ⟨Froot, fx⟩, hreach1⟩ := hstep1 tStd tStd ⟨⟨F, rfl⟩, rfl⟩ m0
  obtain ⟨r0, hr0⟩ : ∃ s, run R0 mpR root = s := ⟨_, rfl⟩
  have hrel1_b1 : AgreeOutside (Δv 87) b1 r0 := by
    have h1 := hrel1.1
    rw [← ecut1, hb1, hreach1, hr0] at h1
    exact h1
  have actual_r := FrontierEntry1591Kernel.paired_input Froot.x Froot.Y.val Froot.source root Froot.input Froot.outsideNumerator
  let mp := mpR.take (measurementCount (renameProgram Rolling1588Lifetime.phaseHost (Rolling1588TickGap.firstPhase true)))
  let mS := mpR.drop (measurementCount (renameProgram Rolling1588Lifetime.phaseHost (Rolling1588TickGap.firstPhase true)))
  obtain ⟨orig_r, facts_r, legal_r, frames_r⟩ := Rolling1588Lifetime.entry_first_prepared
    Froot.sharedNodup Froot.historyAbove Froot.selectorsAway Froot.x Froot.Y Froot.x_pos Froot.x_lt
    Froot.source root mp Froot.input Froot.phase Froot.outsideNumerator Froot.numerator
  have ctx_r := Rolling1588Lifetime.prepared_context Froot.sharedNodup Froot.selectorsAway
    Froot.transcript Froot.x Froot.Y Froot.source orig_r facts_r legal_r Froot.selectorG_zero Froot.selectorS_zero
  have frameA_r := frames_r true
  have bits := Rolling1588Lifetime.first_clean true Froot.sharedNodup Froot.historyAbove Froot.x _ Froot.x_pos Froot.x_lt root mp actual_r
  have work := Rolling1588Lifetime.first_work_zero true Froot.sharedNodup Froot.x _ root mp actual_r
  have parity := Rolling1588Lifetime.first_parity true Froot.sharedNodup Froot.historyAbove Froot.x _ Froot.x_pos Froot.x_lt root mp actual_r
  rw [lf_eq] at frameA_r bits work parity
  obtain ⟨v, hv⟩ : ∃ v : State, run (Rolling1588.firstPhase true) mp root = v := ⟨_, rfl⟩
  rw [hv] at frameA_r bits work parity
  have hR0_eq : r0 = run (StairSchedule.paritySetup ++ StairSchedule.hostedX) mS v := by
    rw [← hr0, OddStockLockstep.R0_eq, run_append, first_phase_hosted true Froot.sharedNodup Froot.historyAbove Froot.x _ Froot.x_pos Froot.x_lt root mp actual_r, hv]
  have flag511 := Rolling1588Frame.field_special_at orig_r.basis (Froot.Y / 2) 0 v 511 (by simp) frameA_r
  have in511 : v.basis (base 511) = true :=
    (by rw [OddStockLockstep.sig511_511] at flag511; exact flag511 : v.basis (base 511) = orig_r.basis (base 511)).trans
      (trace_last Froot.x Froot.x_pos Froot.x_lt orig_r.basis facts_r.trace)
  have in1542 : v.basis (base 1542) = false := bits _ (by simp [FrontierEntry1591Native.workSites])
  have flags := field_flags orig_r.basis ctx_r (Froot.Y / 2) 0 v frameA_r
  have hag_fv := hosted_agree_force v flags.1 in511 flags.2 in1542 work parity mS
  let origin' := writeBit orig_r.basis (base 2400) true
  have ctx' := FrontierEntry1591.context_control_set orig_r.basis ctx_r true
  have trace' : skywalkTapeControls origin' (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (Froot.x : Int) (p : Int)) := by
    rw [FrontierEntry1591.trace_control_set]; exact facts_r.trace
  have input' := Rolling1588.frame_control_set orig_r.basis (Froot.Y / 2) 0 v true frameA_r
  have en' : origin' (base 2400) = true := by simp [origin', writeBit]
  have hpb_fp : ∀ q, StairWireCheck.fpSup q = true → (pullState fieldMap b1).basis q = (force v).basis q := by
    intro q hq
    have h1 := hrel1_b1.2 (fieldMap q) (fpSup_not_delta87 q hq)
    have h2 : (pullState fieldMap r0).basis q = (force v).basis q := by
      rw [hR0_eq, pullState_fieldMap_basis]; exact hag_fv q (fpSup_not_E q hq)
    exact h1.trans h2
  have hpb_ry : ∀ q ∈ ryWires, (pullState fieldMap b1).basis q = (force v).basis q := by
    intro q hq
    have h1 := hrel1_b1.2 (fieldMap q) (ryWires_not_delta87 q hq)
    have h2 : (pullState fieldMap r0).basis q = (force v).basis q := by
      rw [hR0_eq, pullState_fieldMap_basis]; exact hag_fv q (ryWires_not_E q hq)
    exact h1.trans h2
  have hv_vals := encodedFieldFrame_values true origin' (Froot.Y / 2) 0 (force v) input'
  have hbR : regValue fieldR b1.basis = centerWord (Froot.Y / 2) := by
    rw [← pullState_fieldMap_regValue_R]
    exact (regValue_congr _ _ _ (fun q hq => hpb_ry q ((mem_ryWires_iff q).mpr (Or.inl hq)))).trans hv_vals.1
  have hbY : regValue fieldY b1.basis = centerWord 0 := by
    rw [← pullState_fieldMap_regValue_Y]
    exact (regValue_congr _ _ _ (fun q hq => hpb_ry q ((mem_ryWires_iff q).mpr (Or.inr hq)))).trans hv_vals.2
  exact stockFirstSpecialFromFrame true true origin' ctx' en' Froot.x Froot.x_lt trace' (Froot.Y / 2) 0
    ⟨fun h => absurd h (by decide), fun _ => rfl⟩ w b1 (force v) m1 rel.1 input' hpb_fp (rel.2.1 _ hbR) (rel.2.2 _ hbY) hcleanIn_raw hcleanOut_raw


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- Cut395OpeningClear
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open private OddStockLockstep.firstBefore_eps OddStockLockstep.firstRolesAfter_eps
  OddStockLockstep.R0_eq OddStockLockstep.sig511_511 from ECDSAAdd.Submission.Entrant.MainA

open W3_ContractsB2

def openingWorkSites395 : List Wire :=
  (List.range 204).flatMap fun k => [OB5.sig 511 (base (Placement5.W k)),OB5.sig 511 (base (Placement5.H k))]

def openingZeroSite395 (q : Wire) : Prop := q ∈ openingWorkSites395 ∨ q ∈ StairPhysicalLayout.hosts 87

theorem openingWorkIndex395 {q : Wire} (hq : q ∈ openingWorkSites395) :
    ∃ u, Placement5.zeroRegion u ∧ OB5.sig 511 (base u) = q := by
  obtain ⟨k, hk, member⟩ := List.mem_flatMap.mp hq
  have bound := List.mem_range.mp hk
  rcases (show q = OB5.sig 511 (base (Placement5.W k)) ∨ q = OB5.sig 511 (base (Placement5.H k)) by simpa using member) with e | e
  · exact ⟨_,Or.inl (by unfold Placement5.workRegion Placement5.W; omega),e.symm⟩
  · exact ⟨_,Or.inr (Placement5.H_region k bound),e.symm⟩

/-- `cut395Superset` evaluated once (1298 entries, in order, duplicates kept), so later scans over it (and over
    `multiplicationWalkCover`, the same list) do not re-evaluate `realSites117`, `phiSeg117`, `rowSwapB 87`. -/
private theorem cut395Superset_lit : ECDSAAdd.Entrant.W3_ContractsB2.cut395Superset =
   [1293, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431,
    432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453,
    454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475,
    476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497,
    498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519,
    520, 521, 522, 523, 524, 525, 526, 2425, 1051, 1056, 1061, 1066, 1071, 1076, 1081, 1086, 1091, 1096, 1101,
    1106, 1111, 1116, 1053, 1058, 1605, 1602, 1600, 1597, 1595, 1592, 1590, 1166, 1171, 1176, 1181, 1186, 1191,
    1196, 1201, 1206, 1211, 1216, 1221, 1226, 1231, 1236, 1241, 1246, 1251, 1256, 1261, 1266, 1271, 1276, 1281,
    1286, 1291, 1296, 1812, 1807, 1802, 1797, 1792, 1787, 1782, 1777, 1772, 1767, 1762, 1757, 1752, 1747, 1742,
    1737, 1732, 1727, 1722, 1717, 1712, 1707, 1702, 1697, 1692, 1687, 1682, 1677, 1063, 1068, 1073, 1078, 1083,
    1088, 1093, 1098, 1560, 1561, 1103, 1108, 1113, 1118, 1168, 1173, 1178, 1183, 1188, 1193, 1198, 1203, 1208,
    1213, 1218, 1223, 1228, 1233, 1238, 1243, 1248, 1253, 1258, 1263, 1268, 1273, 1278, 1283, 1288, 1674, 1673,
    1671, 1669, 1668, 1666, 1664, 1298, 1810, 1805, 1800, 1795, 1790, 1785, 1780, 1775, 1770, 1765, 1760, 1755,
    1750, 1745, 1740, 1735, 1730, 1725, 1720, 1715, 1710, 1705, 1700, 1695, 1690, 1685, 1680, 1675, 1672, 1670,
    1667, 1665, 1662, 1660, 1657, 1655, 1652, 1650, 1647, 1645, 1642, 1640, 1637, 1635, 1632, 1630, 1627, 1625,
    1622, 1620, 1617, 1615, 1612, 1610, 1607, 1587, 1585, 1582, 1580, 1577, 1575, 1572, 1570, 1567, 1565, 1562,
    1663, 1661, 1659, 1658, 1656, 1654, 1653, 1651, 1649, 1648, 1646, 1644, 1643, 1641, 1639, 1638, 1636, 1634,
    1633, 1631, 1629, 1628, 1626, 1624, 1623, 1621, 1619, 1618, 1616, 1614, 1613, 1611, 1609, 1608, 1606, 1604,
    1603, 1601, 1599, 1598, 1596, 1594, 1593, 1591, 1589, 1588, 1586, 1584, 733, 411, 412, 413, 414, 415, 416, 417,
    418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439,
    440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461,
    462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483,
    484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505,
    506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 2425,
    528, 529, 1051, 1056, 1061, 1066, 1071, 1076, 1081, 1086, 1091, 1096, 1101, 1106, 1111, 1116, 1053, 1058, 1605,
    1602, 1600, 1597, 1595, 1592, 1590, 1166, 1171, 1176, 1181, 1186, 1191, 1196, 1201, 1206, 1211, 1216, 1221,
    1226, 1231, 1236, 1241, 1246, 1251, 1256, 1261, 1266, 1271, 1276, 1281, 1286, 1291, 1296, 1812, 1807, 1802,
    1797, 1792, 1787, 1782, 1777, 1772, 1767, 1762, 1757, 1752, 1747, 1742, 1737, 1732, 1727, 1722, 1717, 1712,
    1707, 1702, 1697, 1692, 1687, 1682, 1677, 1063, 1068, 1073, 1078, 1083, 1088, 1093, 1098, 1560, 1561, 1103,
    1108, 1113, 1118, 1168, 1173, 1178, 1183, 1188, 1193, 1198, 1203, 1208, 1213, 1218, 1223, 1228, 1233, 1238,
    1243, 1248, 1253, 1258, 1263, 1268, 1273, 1278, 1283, 1288, 1293, 1298, 1810, 1805, 1800, 1795, 1790, 1785,
    1780, 1775, 1770, 1765, 1760, 1755, 1750, 1745, 1740, 1735, 1730, 1725, 1720, 1715, 1710, 1705, 1700, 1695,
    1690, 1685, 1680, 1675, 1642, 1640, 1637, 1635, 1632, 1630, 1627, 1625, 1622, 1620, 1617, 1615, 1612, 1610,
    1607, 1587, 1585, 1582, 1580, 1577, 1575, 1572, 1570, 1567, 1565, 1562, 1644, 1643, 1641, 1639, 1638, 1636,
    1634, 1633, 1631, 1629, 1628, 1626, 1624, 1623, 1621, 1619, 1618, 1616, 1614, 1613, 1611, 1609, 1608, 1606,
    1604, 1603, 1601, 1599, 1598, 1596, 1594, 1593, 1591, 1589, 1645, 1646, 1647, 1648, 1649, 1650, 1651, 1652,
    1653, 1654, 1655, 1656, 1657, 1658, 1659, 1660, 1661, 1662, 1663, 1664, 1665, 1666, 1667, 1668, 1669, 1670,
    1671, 1672, 1673, 1674, 1053, 1046, 1058, 1048, 1063, 1672, 1068, 1667, 1073, 1662, 1078, 1657, 1083, 1652,
    1088, 1647, 1093, 530, 1098, 1043, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454,
    455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476,
    477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498,
    499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520,
    521, 522, 523, 524, 525, 526, 2425, 1051, 1056, 1061, 1066, 1071, 1076, 1081, 1086, 1091, 1096, 1101, 1106,
    1111, 1116, 1046, 1048, 1605, 1602, 1600, 1597, 1595, 1592, 1590, 1166, 1171, 1176, 1181, 1186, 1191, 1196,
    1201, 1206, 1211, 1216, 1221, 1226, 1231, 1236, 1241, 1246, 1251, 1256, 1261, 1266, 1271, 1276, 1281, 1286,
    1291, 1296, 1812, 1807, 1802, 1797, 1792, 1787, 1782, 1777, 1772, 1767, 1762, 1757, 1752, 1747, 1742, 1737,
    1732, 1727, 1722, 1717, 1712, 1707, 1702, 1697, 1692, 1687, 1682, 1677, 1672, 1667, 1662, 1657, 1652, 1647,
    530, 1043, 1560, 1644, 1643, 1641, 1639, 1638, 1636, 1634, 1053, 1058, 1063, 1068, 1073, 1078, 1083, 1088,
    1093, 1098, 1103, 1108, 1113, 1118, 1587, 1585, 1582, 1580, 1577, 1575, 1572, 1570, 1567, 1168, 1173, 1178,
    1183, 1188, 1193, 1198, 1203, 1208, 1213, 1218, 1223, 1228, 1233, 1238, 1243, 1248, 1253, 1258, 1263, 1268,
    1273, 1278, 1283, 1288, 1293, 1298, 1810, 1805, 1800, 1795, 1790, 1785, 1780, 1775, 1770, 1765, 1760, 1755,
    1750, 1745, 1740, 1735, 1730, 1725, 1720, 1715, 1710, 1705, 1700, 1695, 1690, 1685, 1680, 1675, 1670, 1665,
    1660, 1655, 1650, 1645, 1556, 1642, 1640, 1637, 1635, 1632, 1630, 1627, 1625, 1622, 1620, 1617, 1615, 1612,
    1610, 1607, 1629, 1628, 1626, 1624, 1623, 1621, 1619, 1618, 1616, 1614, 1613, 1611, 1609, 1608, 1606, 1604,
    1603, 1601, 1599, 1598, 1596, 1594, 1593, 1591, 1589, 1588, 1586, 1584, 1583, 1561, 528, 529, 733, 1053, 1058,
    1063, 1068, 1073, 1078, 1083, 1088, 1093, 1098, 1103, 1108, 1113, 1118, 1587, 1585, 1582, 1580, 1577, 1575,
    1572, 1570, 1567, 1168, 1173, 1178, 1183, 1188, 1193, 1198, 1203, 1208, 1213, 1218, 1223, 1228, 1233, 1238,
    1243, 1248, 1253, 1258, 1263, 1268, 1273, 1278, 1283, 1288, 1293, 1298, 1810, 1805, 1800, 1795, 1790, 1785,
    1780, 1775, 1770, 1765, 1760, 1755, 1750, 1745, 1740, 1735, 1730, 1725, 1720, 1715, 1710, 1705, 1700, 1695,
    1690, 1685, 1680, 1675, 1670, 1665, 1660, 1655, 1650, 1645, 1556, 1813, 1562, 1644, 1643, 1642, 1641, 1640,
    1639, 1638, 1637, 1636, 1635, 1634, 1633, 1632, 1631, 1630, 1629, 1628, 1627, 1626, 1625, 1624, 1623, 1622,
    1621, 1620, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460,
    461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482,
    483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504,
    505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526,
    1644, 1643, 1641, 1639, 1638, 1636, 1634, 1633, 1631, 1629, 1628, 1626, 1624, 1623, 1621, 1619, 1618, 1616,
    1614, 1613, 1611, 1609, 1608, 1606, 1604, 1603, 1601, 1599, 1598, 1596, 1594, 1593, 1591, 1589, 1588, 1586,
    1584, 1583, 1581, 1579, 1578, 1576, 1574, 1573, 1571, 1569, 1568, 1566, 1564, 1563, 1561] := by
  unfold ECDSAAdd.Entrant.W3_ContractsB2.cut395Superset; rw [realSites117_lit]; decide +kernel

private theorem openingWorkMask395 : (cut395Superset.filter fun q => (StairLoan.maskOf openingWorkSites395).testBit q).all
    (fun q => !(StairLoan.maskOf (futurePayload 87 ++ StairField2V3RecScratch.E)).testBit q) = true := by
  rw [cut395Superset_lit]; decide +kernel

private theorem stockWorkAvoids395 {q : Wire} (used : q ∈ wires cut395WalkF) (work : q ∈ openingWorkSites395)
    (coord : fieldMap q = fieldPlace q) : fieldMap q ∉ Δv 87 ∧ q ∉ StairField2V3RecScratch.E := by
  have filtered : q ∈ cut395Superset.filter (fun w => (StairLoan.maskOf openingWorkSites395).testBit w) :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp (cut395Walk_wires_sub.1 used),by rw [StairLoan.testBit_maskOf,decide_eq_true work]⟩
  have no := StairLoan.not_mem_of_maskOf ((Bool.not_eq_true' _).mp (List.all_eq_true.mp openingWorkMask395 q filtered))
  refine ⟨?_,fun h => no (List.mem_append_right _ h)⟩
  rw [coord,Δv]
  intro h
  obtain ⟨w,hw,e⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  have same : w = q := ExteriorPorts.fieldEquiv.injective e
  exact no (List.mem_append_left _ (same ▸ hw))

theorem recordedOpeningCutZeros {tStd : State} (F : EntryFrame tStd) (w : State) (m0 : List Bool)
    (rel : OddRel P1Life.oddWord centerWord w (run (cut eps 1) m0 tStd)) :
    ∀ q ∈ wires cut395WalkF, openingZeroSite395 q → (pullIn w).basis q = false := by
  have hc := OddStockLockstep.firstBefore_eps tStd ⟨F⟩ m0
  obtain ⟨b1, hb1⟩ : ∃ st, run (cut eps 1) m0 tStd = st := ⟨_, rfl⟩
  rw [hb1] at rel hc
  obtain ⟨Q1, hstep1⟩ := ern1 F.x (StairOpenWiring.entryPlans F.x)
  obtain ⟨n0, hrel1, root, mpR, ⟨Froot, fx⟩, hreach1⟩ := hstep1 tStd tStd ⟨⟨F, rfl⟩, rfl⟩ m0
  obtain ⟨r0, hr0⟩ : ∃ s, run R0 mpR root = s := ⟨_, rfl⟩
  have hrel1_b1 : AgreeOutside (Δv 87) b1 r0 := by
    have h1 := hrel1.1
    rw [← ecut1, hb1, hreach1, hr0] at h1
    exact h1
  have actual_r := FrontierEntry1591Kernel.paired_input Froot.x Froot.Y.val Froot.source root Froot.input Froot.outsideNumerator
  let mp := mpR.take (measurementCount (renameProgram Rolling1588Lifetime.phaseHost (Rolling1588TickGap.firstPhase true)))
  let mS := mpR.drop (measurementCount (renameProgram Rolling1588Lifetime.phaseHost (Rolling1588TickGap.firstPhase true)))
  obtain ⟨orig_r, facts_r, legal_r, frames_r⟩ := Rolling1588Lifetime.entry_first_prepared
    Froot.sharedNodup Froot.historyAbove Froot.selectorsAway Froot.x Froot.Y Froot.x_pos Froot.x_lt
    Froot.source root mp Froot.input Froot.phase Froot.outsideNumerator Froot.numerator
  have ctx_r := Rolling1588Lifetime.prepared_context Froot.sharedNodup Froot.selectorsAway
    Froot.transcript Froot.x Froot.Y Froot.source orig_r facts_r legal_r Froot.selectorG_zero Froot.selectorS_zero
  have frameA_r := frames_r true
  have bits := Rolling1588Lifetime.first_clean true Froot.sharedNodup Froot.historyAbove Froot.x _ Froot.x_pos Froot.x_lt root mp actual_r
  have work := Rolling1588Lifetime.first_work_zero true Froot.sharedNodup Froot.x _ root mp actual_r
  have parity := Rolling1588Lifetime.first_parity true Froot.sharedNodup Froot.historyAbove Froot.x _ Froot.x_pos Froot.x_lt root mp actual_r
  rw [lf_eq] at frameA_r bits work parity
  obtain ⟨v, hv⟩ : ∃ v : State, run (Rolling1588.firstPhase true) mp root = v := ⟨_, rfl⟩
  rw [hv] at frameA_r bits work parity
  have hR0_eq : r0 = run (StairSchedule.paritySetup ++ StairSchedule.hostedX) mS v := by
    rw [← hr0, OddStockLockstep.R0_eq, run_append, first_phase_hosted true Froot.sharedNodup Froot.historyAbove Froot.x _ Froot.x_pos Froot.x_lt root mp actual_r, hv]
  have flag511 := Rolling1588Frame.field_special_at orig_r.basis (Froot.Y / 2) 0 v 511 (by simp) frameA_r
  have in511 : v.basis (base 511) = true :=
    (by rw [OddStockLockstep.sig511_511] at flag511; exact flag511 : v.basis (base 511) = orig_r.basis (base 511)).trans
      (trace_last Froot.x Froot.x_pos Froot.x_lt orig_r.basis facts_r.trace)
  have in1542 : v.basis (base 1542) = false := bits _ (by simp [FrontierEntry1591Native.workSites])
  have flags := field_flags orig_r.basis ctx_r (Froot.Y / 2) 0 v frameA_r
  have hag_fv := hosted_agree_force v flags.1 in511 flags.2 in1542 work parity mS
  let origin' := writeBit orig_r.basis (base 2400) true
  have ctx' := FrontierEntry1591.context_control_set orig_r.basis ctx_r true
  have trace' : skywalkTapeControls origin' (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (Froot.x : Int) (p : Int)) := by
    rw [FrontierEntry1591.trace_control_set]; exact facts_r.trace
  have input' := Rolling1588.frame_control_set orig_r.basis (Froot.Y / 2) 0 v true frameA_r
  have en' : origin' (base 2400) = true := by simp [origin', writeBit]
  have inputCut : Rolling1588.CutFrame 1 origin' (Froot.Y / 2) 0 (pullState (OB5.sig 511) (force v)) := by
    simpa only [Rolling1588.CutFrame, Rolling1588Frame.EncodedFieldFrame,
      Rolling1588.EncodedFieldFrame5, Rolling1588.allEncodeCut_one] using input'
  have zeros := Rolling1588.cutFrame_zero_region 1 origin' ctx' (Froot.Y/2) 0 (pullState (OB5.sig 511) (force v)) inputCut
  intro q used isZero
  have geometry := cut395Walk_disjoint_facts q (Finset.mem_union_left _ used)
  have coord : fieldMap q = fieldPlace q := (firstFieldCoordinates q).trans (congrArg fieldPlace geometry.1)
  change w.basis (fieldPlace q) = false
  rw [← coord]
  have same := (pullState_fieldMap_agreeRY rel.1).2 q geometry.2.1
  rcases isZero with work | host
  · obtain ⟨u,hz,eq⟩ := openingWorkIndex395 work
    obtain ⟨away,off⟩ := stockWorkAvoids395 used work coord
    have ref := hrel1_b1.2 (fieldMap q) away
    have bit : (pullState fieldMap r0).basis q = (force v).basis q := by
      rw [hR0_eq,pullState_fieldMap_basis]
      exact hag_fv q off
    have old : (force v).basis (OB5.sig 511 (base u)) = false := zeros u hz
    rw [eq] at old
    exact same.trans (ref.trans (bit.trans old))
  · have before : q ∈ hostPlan.firstPacket true := by simpa [StairV3Primitives.hostPlan] using host
    exact same.trans (hc (fieldMap q) (List.mem_map.mpr ⟨q,List.mem_append_right _ before,rfl⟩))


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- Cut395StockFrame
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open W3_ContractsB2 WindowFieldView ExteriorPorts


private def referenceCover395 := (diff395L ++ referenceFixedSites395) ++ (openingWorkSites395 ++ StairPhysicalLayout.hosts 87)

private theorem referenceCoverMask395 :
    cut395Superset.all (fun q => (StairLoan.maskOf referenceCover395).testBit q) = true := by
  rw [cut395Superset_lit]; decide +kernel

theorem stockCutClassification395 {q : Wire} (used : q ∈ wires cut395WalkF) :
    q ∈ diff395 ∨ q ∈ referenceFixedSites395 ∨ openingZeroSite395 q := by
  have cover := StairLoan.mem_of_maskOf (List.all_eq_true.mp referenceCoverMask395 q (List.mem_toFinset.mp (cut395Walk_wires_sub.1 used)))
  change q ∈ (diff395L ++ referenceFixedSites395) ++ (openingWorkSites395 ++ StairPhysicalLayout.hosts 87) at cover
  rcases List.mem_append.mp cover with early | clean
  · rcases List.mem_append.mp early with diff | fixed
    · exact Or.inl (List.mem_toFinset.mpr diff)
    · exact Or.inr (Or.inl fixed)
  · exact Or.inr (Or.inr (List.mem_append.mp clean))

private theorem clearLeavesFixed395 : StairWireCheck.allSites (fun q => !referenceFixedSites395.contains (Prefix1590.borrow q))
    FourScratchWindow.clearProgram = true := by decide +kernel

open private ECDSAAdd.Entrant.W3_ContractsB3.borrowedBoundary
  from ECDSAAdd.Submission.Entrant.Wave3Initial

theorem clearRetainsFixed395 (s : State) (m : List Bool) (q : Wire) (mem : q ∈ referenceFixedSites395) :
    (pullIn (run (StairSchedule.fieldRename FourScratchWindow.clearProgram) m s)).basis q = (pullIn s).basis q := by
  rw [ECDSAAdd.Entrant.W3_ContractsB3.borrowedBoundary,StairField2V3RecScratch.pullIn_liftF]
  apply run_preserves_outside
  rw [renameProgram_support]
  intro h
  obtain ⟨w,use,rfl⟩ := Finset.mem_image.mp h
  have off := StairWireCheck.allSites_sound _ _ clearLeavesFixed395 w use
  exact Bool.false_ne_true (((Bool.not_eq_true' _).mp off).symm.trans (List.contains_iff_mem.mpr mem))

theorem stockFixedThrough79 {s : State} (F : EntryFrame s) (w1 w2 w3 : State) (m0 m1 m2 nG : List Bool)
    (origin : BasisState) (rel : OddRel P1Life.oddWord centerWord w1 (run (cut eps 1) m0 s))
    (first : w2 = run (StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf true)) m1 w1)
    (clear : w3 = run (StairSchedule.fieldRename FourScratchWindow.clearProgram) m2 w2)
    (before : OCut 1 origin (pullIn w3)) (after : OCutExt 79 origin (run (WindowFieldCosts.ogroup true 1 78) nG (pullIn w3)))
    (kept : ∀ q ∈ diff395, (run (WindowFieldCosts.ogroup true 1 78) nG (pullIn w3)).basis q = (pullIn w1).basis q) :
    ∀ q ∈ wires cut395WalkF ∪ diff395, (run (WindowFieldCosts.ogroup true 1 78) nG (pullIn w3)).basis q = (pullIn w1).basis q := by
  intro q scope
  by_cases d : q ∈ diff395
  · exact kept q d
  · have used := (Finset.mem_union.mp scope).resolve_right d
    rcases (stockCutClassification395 used).resolve_left d with fixed | zero
    · have noReg := (cut395Walk_disjoint_facts q (Finset.mem_union_left _ used)).2.1
      have g := groupPreservesFixedSites395 origin (pullIn w3) nG before after.ocut q fixed noReg
      have c := clearRetainsFixed395 w2 m2 q fixed
      rw [← clear] at c
      have f := divisionFirstPreservesFixed395 F w1 m0 m1 rel q fixed noReg
      rw [← first] at f
      exact g.trans (c.trans f)
    · have initial := recordedOpeningCutZeros F w1 m0 rel q used zero
      apply Eq.trans _ initial.symm
      rcases zero with work | host
      · obtain ⟨u,mem,eq⟩ := openingWorkIndex395 work
        exact eq ▸ after.zeroReg u mem
      · exact after.hosts87 q host


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- Cut395Transfer
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open W3_ContractsB2 WindowFieldView ExteriorPorts

open private ECDSAAdd.Entrant.W3_ContractsB3.firstBankSites
  ECDSAAdd.Entrant.W3_ContractsB3.firstBankIncludes
  from ECDSAAdd.Submission.Entrant.Wave3Initial

private theorem noEarlyBankInCut : ∀ q ∈ wires cut395WalkF, q ∉ banks78Wires := by
  have mask : cut395Superset.all
      (fun w => !(StairLoan.maskOf ECDSAAdd.Entrant.W3_ContractsB3.firstBankSites).testBit w) = true := by
    rw [cut395Superset_lit]; decide +kernel
  intro q hq hb
  have cutSite := List.mem_toFinset.mp (cut395Walk_wires_sub.1 hq)
  have bit := (Bool.not_eq_true' _).mp (List.all_eq_true.mp mask q cutSite)
  rw [StairLoan.testBit_maskOf] at bit
  exact of_decide_eq_false bit
    (ECDSAAdd.Entrant.W3_ContractsB3.firstBankIncludes hb)

private theorem phase_eq_from_zero_increment {a b c : Bool} (e : (a ^^ b) = (c ^^ c)) : a = b := by
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

theorem move395RestoresBanks (rows : Nat → Nat) (u b r0 a r : State) (m : List Bool)
    (initial : Fits rows (initialCode true) b r0)
    (outside0 : ∀ q, q ∉ diff395 → u.basis q = b.basis q)
    (move : run cut395WalkF m u = b) (phase0 : b.phase = u.phase)
    (current : Fits78 rows (midCode78 true) a r)
    (keep : ∀ q ∈ diff395, a.basis q = u.basis q)
    (oldKeep : ∀ q ∈ wires cut395WalkF ∪ diff395, r.basis q = r0.basis q) :
    Fits rows (midCode78 true) (run cut395WalkF m a) r := by
  have input (q : Wire) (hit : q ∈ wires cut395WalkF) : a.basis q = u.basis q := by
    by_cases hd : q ∈ diff395
    · exact keep q hd
    · have low := noEarlyBankInCut q hit
      have none : q ∉ allBanks := by
        rw [allBanks_split]
        intro h
        rcases Finset.mem_union.mp h with early | late
        · exact low early
        · exact hd (Finset.mem_of_mem_erase (banks8083_sub_diff395NoSign late))
      exact (current.outside q low hd).trans ((oldKeep q (Finset.mem_union_left _ hit)).trans
        ((initial.outside q none).symm.trans (outside0 q hd).symm))
  obtain ⟨ph, bits⟩ := run_local_increment cut395WalkF a u m input
  rw [move] at ph bits
  rw [phase0] at ph
  have tracked (q : Wire) (h : q ∈ wires cut395WalkF ∪ diff395) :
      (run cut395WalkF m a).basis q = b.basis q := by
    by_cases hit : q ∈ wires cut395WalkF
    · exact bits q hit
    · have hd := (Finset.mem_union.mp h).resolve_left hit
      exact (run_preserves_outside _ m a q hit).trans ((keep q hd).trans
        ((run_preserves_outside _ m u q hit).symm.trans (congrArg (fun z : State => z.basis q) move)))
  refine ⟨(phase_eq_from_zero_increment ph).trans current.phase, ?_, ?_⟩
  · intro q hn
    by_cases track : q ∈ wires cut395WalkF ∪ diff395
    · exact (tracked q track).trans ((initial.outside q hn).trans (oldKeep q track).symm)
    · have noCut : q ∉ wires cut395WalkF := fun h => track (Finset.mem_union_left _ h)
      have noDiff : q ∉ diff395 := fun h => track (Finset.mem_union_right _ h)
      have noEarly : q ∉ banks78Wires := fun h => hn (allBanks_split ▸ Finset.mem_union_left _ h)
      exact (run_preserves_outside _ m a q noCut).trans (current.outside q noEarly noDiff)
  · intro j hj i hi
    rcases Finset.mem_union.mp (bankIds_split ▸ hj) with early | late
    · have e : StairArchiveRelease.fieldPort j i ∈ banks78Wires :=
        Finset.mem_biUnion.mpr ⟨j,early,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩
      exact (run_preserves_outside _ m a _ (fun h => noEarlyBankInCut _ h e)).trans (current.bytes j early i hi)
    · have e : StairArchiveRelease.fieldPort j i ∈ banks8083Wires :=
        Finset.mem_biUnion.mpr ⟨j,late,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩
      have on := tracked _ (Finset.mem_union_right _ (Finset.mem_of_mem_erase (banks8083_sub_diff395NoSign e)))
      rw [(midCode78_eq_at_8083 j late).1]
      exact on.trans (initial.bytes j hj i hi)


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- DivisionTransferPhysical
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut



open WindowFieldView W3_ContractsB2 ExteriorPorts



theorem openingFitsPair {o s : State} (F : EntryFrame s) (ag : AgreeOutsideR o s)
    (hR : regValue fieldR o.basis = P1Life.oddWord (F.Y/2)) (m : List Bool) :
    let rows := fieldRows (StockRowVector.rows F.x p)
    let u := pullIn (run divisionOpening395 m o)
    let b := pullIn (run ExteriorDivReady.beginW m o)
    ∃ n, (∀ j ∈ bankIds, rows j < 63145) ∧
      (∀ j ∈ bankIds, ArchiveStockRows.Chronology (5*j-5) F.x p (rows j)) ∧
      Fits rows (initialCode true) b (pullIn (run (cut eps 1) n o)) ∧
      Fits78 rows (initialCode true) u (pullIn (run (cut eps 1) n o)) ∧
      u.basis WindowFieldCosts.signHost = StairBridgeDomain.realSign F.x p 395 := by
  intro rows u b
  obtain ⟨n, rb, hist, hf⟩ := divisionRecordedOpening F ag m
  obtain ⟨ph, sg, hosts, ext⟩ := actualOpening395 F ag m
  have rc := recordedOpeningRoles F _ n (firstPhaseOdd F ag hR n)
  refine ⟨n,rb,hist,hf,initialFits78_from425 rows _ _ _ _ hf ph ext hosts ?_,sg⟩
  intro q h
  have nd : q ∉ diff395 := fun hd => (diff395_disjoint_core78 q hd).2.2.2.1 h
  exact (ext q nd).trans ((hf.outside q (_root_.ECDSAAdd.Entrant.W3_ContractsB3.rolesOutsideBanks q h)).trans (rc q h))

theorem divisionRestoreAfterGroup {s : State} (F : EntryFrame s)
    (rows : Nat → Nat) (origin : BasisState) (a1 b w1 w2 w3 a78 : State) (n m1 m2 nG mCut : List Bool)
    (rel : OddRel P1Life.oddWord centerWord w1 (run (cut eps 1) n s))
    (first : w2 = run (StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf true)) m1 w1)
    (clear : w3 = run (StairSchedule.fieldRename FourScratchWindow.clearProgram) m2 w2)
    (initial : Fits rows (initialCode true) b (pullIn w1))
    (phase : (pullIn a1).phase = b.phase)
    (outside : ∀ q, q ∉ diff395 → (pullIn a1).basis q = b.basis q)
    (move : run cut395WalkF mCut (pullIn a1) = b)
    (before : OCut 1 origin (pullIn w3)) :
    let r := run (liftF (WindowFieldCosts.ogroup true 1 78)) nG w3
    Fits78 rows (midCode78 true) (pullIn a78) (pullIn r) → OCutExt 79 origin (pullIn r) →
    (∀ q ∈ diff395, (pullIn a78).basis q = (pullIn a1).basis q ∧ (pullIn r).basis q = (pullIn w1).basis q) →
    Fits rows (midCode78 true) (pullIn (run (liftF cut395WalkF) mCut a78)) (pullIn r) := by
  intro r mid after kept
  have coordinate : pullIn r = run (WindowFieldCosts.ogroup true 1 78) nG (pullIn w3) :=
    StairField2V3RecScratch.pullIn_liftF _ _ _
  have keptRef (q : Wire) (h : q ∈ diff395) :
      (run (WindowFieldCosts.ogroup true 1 78) nG (pullIn w3)).basis q = (pullIn w1).basis q := by
    rw [← coordinate]
    exact (kept q h).2
  have afterRef : OCutExt 79 origin (run (WindowFieldCosts.ogroup true 1 78) nG (pullIn w3)) := by
    rw [← coordinate]
    exact after
  have ref := stockFixedThrough79 F w1 w2 w3 n m1 m2 nG origin rel first clear before afterRef keptRef
  have old (q : Wire) (h : q ∈ wires cut395WalkF ∪ diff395) : (pullIn r).basis q = (pullIn w1).basis q := by
    rw [coordinate]
    exact ref q h
  rw [StairField2V3RecScratch.pullIn_liftF]
  exact move395RestoresBanks rows (pullIn a1) b (pullIn w1) (pullIn a78) (pullIn r) mCut initial outside
    move phase.symm mid (fun q h => (kept q h).1) old



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- ActualDivision395
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut



open WindowFieldView W3_ContractsB2 ExteriorPorts


theorem actualDivisionRestores425 {o s : State} (F : EntryFrame s) (ag : AgreeOutsideR o s)
    (hR : regValue fieldR o.basis = P1Life.oddWord (F.Y/2)) (m m1 m2 mG mCut : List Bool) :
    let a1 := run divisionOpening395 m o
    let rows := fieldRows (StockRowVector.rows F.x p)
    ∃ m0 : List Bool,
    let w1 := run (cut eps 1) m0 o
    let a2 := run (StairSchedule.fieldRename (firstPacketQ1524 true)) m1 a1
    let w2 := run (StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf true)) m1 w1
    let a3 := run (StairSchedule.fieldRename FourScratchWindow.clearProgram) m2 a2
    let w3 := run (StairSchedule.fieldRename FourScratchWindow.clearProgram) m2 w2
    let a78 := run (liftF (group78SignExt true)) mG a3
    let a79 := run (liftF cut395WalkF) mCut a78
    ∃ (n3 nG : List Bool) (origin : BasisState),
      let r79 := run (liftF (WindowFieldCosts.ogroup true 1 78)) nG w3
      (∀ j ∈ bankIds, rows j < 63145) ∧
      (∀ j ∈ bankIds, ArchiveStockRows.Chronology (5*j-5) F.x p (rows j)) ∧
      FrontierReplay1591.Context origin ∧ origin (base 2400) = true ∧ TraceOK F.x origin ∧
      OddRel P1Life.oddWord P1Life.oddWord w3 (run (cut eps 3) n3 s) ∧
      OCut 1 origin (pullIn w3) ∧
      regValue WindowFieldCosts.p0Sites (pullIn w3).basis ∈ TagPack1542.used7 ∧ SignReady (pullIn w3) ∧
      Fits rows (midCode78 true) (pullIn a79) (pullIn r79) ∧ OCutExt 79 origin (pullIn r79) := by
  intro a1 rows

  obtain ⟨m0, rb, hist, initial, fit, sign⟩ := openingFitsPair F ag hR m
  refine ⟨m0, ?_⟩
  intro w1 a2 w2 a3 w3 a78 a79
  obtain ⟨n3,nG,origin,ctx,en,tr,rel3,cut1,tag,ready,mid,cut79,kept⟩ :=
    divisionThroughGroup78Pinned F a1 rows rb hist m0 m1 m2 mG ag hR fit sign
  obtain ⟨phase,_,_,outside⟩ := actualOpening395 F ag m
  have restored := divisionRestoreAfterGroup F rows origin a1 (pullIn (run ExteriorDivReady.beginW m o))
    w1 w2 w3 a78 m0 m1 m2 nG mCut (firstPhaseOdd F ag hR m0) rfl rfl initial phase outside
    (actualOpening395Walks F ag m mCut).1 cut1 mid cut79 kept
  exact ⟨n3,nG,origin,rb,hist,ctx,en,tr,rel3,cut1,tag,ready,restored,cut79⟩


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- Bridge425TrajectoryAlgebra
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic MappedCompressed
open StairPacket StairPhysicalLayout StairOuterPlacement StairField2V3Seg StairField2V3Delta
open StairField2V3Entry StairField2V3RecScratch StairField2V3ExitPlanR StairField2V3LastRecX
open StairField13V3 StairField13V3Clean StairField2V3Replay StairConcreteAssembly OddStockLockstep
open WindowFieldJourney WindowFieldMask WindowFieldView W3_Assembly W3_Walk395

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
attribute [local irreducible] run wires measurementCount renameProgram cut

open private ECDSAAdd.Entrant.W3_ContractsB3.bridge425Mid_subset
  ECDSAAdd.Entrant.W3_ContractsB3.referenceZero
  ECDSAAdd.Entrant.W3_ContractsB3.zeroOutsidePayload
  from ECDSAAdd.Submission.Entrant.Wave3Field

open private ECDSAAdd.Entrant.W3_ContractsB3.bridge425ForwardScratch
  ECDSAAdd.Entrant.W3_ContractsB3.bridge425ReverseScratch
  from ECDSAAdd.Submission.Entrant.Wave3Field

open private ECDSAAdd.Entrant.W3_ContractsB3.forward425Core
  ECDSAAdd.Entrant.W3_ContractsB3.forward425Pack
  ECDSAAdd.Entrant.W3_ContractsB3.forward425Cover
  ECDSAAdd.Entrant.W3_ContractsB3.forward425Core_support
  from ECDSAAdd.Submission.Entrant.Wave3Field

private theorem fourPartsZero (A B C D : Program) (s : State) (tape : List Bool) (q : Wire)
    (clean : ∀ m1 m2 m3 m4, (run D m4 (run C m3 (run B m2 (run A m1 s)))).basis q = false) :
    (run (((A ++ B) ++ C) ++ D) tape s).basis q = false := by
  rw [run_append ((A ++ B) ++ C) D, run_append (A ++ B) C, run_append A B]
  exact clean _ _ _ _

private def scheduledCore (B B' : Nat) : Program :=
  StairPhysicalPrimitives.unpack B ++ StairPhysicalPrimitives.tickForward (startFor B) ++
    StairPhysicalPrimitives.middleForward (startFor B + 1) (startFor B' - startFor B - 1) ++
    StairV3Primitives.orientF (startFor B')

private theorem scheduledCore_clean (B B' : Nat) (pair : (B, B') ∈ StairField2V3Walk.rowPairs)
    (x : Nat) (origin : BasisState) (trace : TraceOK x origin) (u : State)
    (payload : ∀ q ∈ futurePayload B, u.basis q = cmpBits B x q)
    (scratch : ∀ q ∈ scratchT B B', u.basis q = false)
    (high : ∀ q, base 4000 ≤ q → u.basis q = false) (tape : List Bool) (q : Wire)
    (work : q ∈ StairCodec.workSites (physicalLayout B') B') :
    (run (scheduledCore B B') tape u).basis q = false := by
  apply fourPartsZero
  intro m1 m2 m3 m4
  exact (StairField2V3TripLT42.traj B B' pair x origin trace u payload scratch high m1 m2 m3 m4).2.1.2.2 q work

private theorem scheduled425_eq : ECDSAAdd.Entrant.W3_ContractsB3.forward425Core = scheduledCore 87 62 := by
  simp only [ECDSAAdd.Entrant.W3_ContractsB3.forward425Core, scheduledCore, StairPhysicalV3.cp_unpack, StairPhysicalV3.cp_tickForward,
    StairPhysicalV3.cp_middleForward, StairPhysicalV3.cp_orient,
    show startFor 87 = 425 from rfl, show startFor 62 = 450 from rfl]




end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- Bridge425Trajectory
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic MappedCompressed
open StairPacket StairPhysicalLayout StairOuterPlacement StairField2V3Seg StairField2V3Delta
open StairField2V3Entry StairField2V3RecScratch StairField2V3ExitPlanR StairField2V3LastRecX
open StairField13V3 StairField13V3Clean StairField2V3Replay StairConcreteAssembly OddStockLockstep
open WindowFieldJourney WindowFieldMask WindowFieldView W3_Assembly W3_Walk395

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
attribute [local irreducible] run wires measurementCount renameProgram cut

open private ECDSAAdd.Entrant.W3_ContractsB3.bridge425Mid_subset
  ECDSAAdd.Entrant.W3_ContractsB3.referenceZero
  ECDSAAdd.Entrant.W3_ContractsB3.zeroOutsidePayload
  from ECDSAAdd.Submission.Entrant.Wave3Field

open private ECDSAAdd.Entrant.W3_ContractsB3.bridge425ForwardScratch
  ECDSAAdd.Entrant.W3_ContractsB3.bridge425ReverseScratch
  from ECDSAAdd.Submission.Entrant.Wave3Field

open private ECDSAAdd.Entrant.W3_ContractsB3.forward425Core
  ECDSAAdd.Entrant.W3_ContractsB3.forward425Pack
  ECDSAAdd.Entrant.W3_ContractsB3.forward425Cover
  ECDSAAdd.Entrant.W3_ContractsB3.forward425Core_support
  from ECDSAAdd.Submission.Entrant.Wave3Field



private def clippedAt (cutoff : Wire) (s : State) : State :=
  ⟨s.phase, fun q => if cutoff ≤ q then false else s.basis q⟩

private theorem clippedLow (cutoff : Wire) (s : State) (q : Wire) (h : q < cutoff) :
    (clippedAt cutoff s).basis q = s.basis q := by
  simp only [clippedAt, Nat.not_le.mpr h, if_false]

private theorem clippedHigh (cutoff : Wire) (s : State) (q : Wire) (h : cutoff ≤ q) :
    (clippedAt cutoff s).basis q = false := by
  simp only [clippedAt, h, if_true]

private theorem clippedZero (cutoff : Wire) (s : State) (q : Wire) (h : s.basis q = false) :
    (clippedAt cutoff s).basis q = false := by
  by_cases high : cutoff ≤ q
  · exact clippedHigh cutoff s q high
  · exact (clippedLow cutoff s q (Nat.lt_of_not_ge high)).trans h

private theorem clippedProgramValue (P Q : Program) (cutoff : Wire) (s : State) (m : List Bool)
    (support : ∀ q ∈ wires P, q < cutoff) (eq : P = Q) (q : Wire) (hq : q ∈ wires P)
    (h : (run Q m (clippedAt cutoff s)).basis q = false) : (run P m s).basis q = false := by
  cases eq
  have hlocal : ∀ r ∈ wires P, s.basis r = (clippedAt cutoff s).basis r :=
    fun r hr => (clippedLow cutoff s r (support r hr)).symm
  exact ((run_local_increment P s (clippedAt cutoff s) m hlocal).2 q hq).trans h

private theorem cover425Below : ECDSAAdd.Entrant.W3_ContractsB3.forward425Cover.all (fun q => decide (q < base 4000)) = true := by
  decide +kernel

private theorem payload425Below : (futurePayload 87).all (fun q => decide (q < base 4000)) = true := by
  decide +kernel

private theorem clip425Payload {x : Nat} {b record : State} (cv : CvX x 87 b.basis record.basis) :
    ∃ origin, TraceOK x origin ∧ ∀ q ∈ futurePayload 87,
      (clippedAt (base 4000) (pullIn b)).basis q = cmpBits 87 x q := by
  obtain ⟨origin, trace, bits⟩ := cv
  refine ⟨origin, trace, ?_⟩
  intro q hq
  have low := of_decide_eq_true (List.all_eq_true.mp payload425Below q hq)
  exact (clippedLow (base 4000) (pullIn b) q low).trans (bits q hq).2

private theorem clip425Scheduled {x : Nat} {b record : State} (m : List Bool)
    (frame : FrameAt x 85 record) (agree : AgreeOutside (Δv 87) b record)
    (cv : CvX x 87 b.basis record.basis) (q : Wire)
    (work : q ∈ StairCodec.workSites (physicalLayout 62) 62) :
    (run (_root_.ECDSAAdd.Entrant.W3_ContractsB3.scheduledCore 87 62) m (clippedAt (base 4000) (pullIn b))).basis q = false := by
  obtain ⟨origin, trace, bits⟩ := clip425Payload cv
  exact _root_.ECDSAAdd.Entrant.W3_ContractsB3.scheduledCore_clean 87 62 (by decide) x origin trace (clippedAt (base 4000) (pullIn b)) bits
    (fun r hr => clippedZero (base 4000) (pullIn b) r (ECDSAAdd.Entrant.W3_ContractsB3.bridge425ForwardScratch frame agree r hr))
    (fun r hr => clippedHigh (base 4000) (pullIn b) r hr) m q work

private theorem forward425Core_work {x : Nat} {b record : State} (tape : List Bool)
    (frame : FrameAt x 85 record) (agree : AgreeOutside (Δv 87) b record)
    (cv : CvX x 87 b.basis record.basis) :
    ∀ q ∈ StairCodec.workSites (physicalLayout 62) 62, q ∈ wires ECDSAAdd.Entrant.W3_ContractsB3.forward425Core →
      (run ECDSAAdd.Entrant.W3_ContractsB3.forward425Core tape (pullIn b)).basis q = false := by
  intro q work used
  exact clippedProgramValue ECDSAAdd.Entrant.W3_ContractsB3.forward425Core (_root_.ECDSAAdd.Entrant.W3_ContractsB3.scheduledCore 87 62) (base 4000) (pullIn b) tape
    (fun r hr => of_decide_eq_true (List.all_eq_true.mp cover425Below r (ECDSAAdd.Entrant.W3_ContractsB3.forward425Core_support r hr)))
    _root_.ECDSAAdd.Entrant.W3_ContractsB3.scheduled425_eq q used (clip425Scheduled tape frame agree cv q work)



end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- Bridge425Forward
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic MappedCompressed
open StairPacket StairPhysicalLayout StairOuterPlacement StairField2V3Seg StairField2V3Delta
open StairField2V3Entry StairField2V3RecScratch StairField2V3ExitPlanR StairField2V3LastRecX
open StairField13V3 StairField13V3Clean StairField2V3Replay StairConcreteAssembly OddStockLockstep
open WindowFieldJourney WindowFieldMask WindowFieldView W3_Assembly W3_Walk395

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
attribute [local irreducible] run wires measurementCount renameProgram cut

open private ECDSAAdd.Entrant.W3_ContractsB3.bridge425Mid_subset
  ECDSAAdd.Entrant.W3_ContractsB3.referenceZero
  ECDSAAdd.Entrant.W3_ContractsB3.zeroOutsidePayload
  from ECDSAAdd.Submission.Entrant.Wave3Field

open private ECDSAAdd.Entrant.W3_ContractsB3.bridge425ForwardScratch
  ECDSAAdd.Entrant.W3_ContractsB3.bridge425ReverseScratch
  from ECDSAAdd.Submission.Entrant.Wave3Field

open private ECDSAAdd.Entrant.W3_ContractsB3.forward425Core
  ECDSAAdd.Entrant.W3_ContractsB3.forward425Pack
  ECDSAAdd.Entrant.W3_ContractsB3.forward425Cover
  ECDSAAdd.Entrant.W3_ContractsB3.forward425Core_support
  from ECDSAAdd.Submission.Entrant.Wave3Field



private def initialSites : List Wire := rowOmit18.drop 9 ++ rowTargets18 87
private def exitSites : List Wire := bridge425MidSites.filter (fun w => !initialSites.contains w)

private theorem outsideExitRows : exitSites.all
    (fun q => !(StairLoan.maskOf (StairPhysicalPrimitives.rowSitesL 62)).testBit q) = true := by
  decide +kernel

private theorem suffixOff {q : Wire} (mem : q ∈ exitSites) :
    q ∉ wires (checkpointPrimitives.pack 62) := by
  intro used
  exact StairLoan.not_mem_of_maskOf
    ((Bool.not_eq_true' _).mp (List.all_eq_true.mp outsideExitRows q mem))
    (StairPhysicalPrimitives.pack_rows 62 (by decide) q used)

private def coverBits : Nat := 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034a5294a5294a5294a5294a5294a5294a5294a5294bfffffffffffffffed6b5f100000000000000000000000000000000000000000000000000000000000000005294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a52808000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000077fffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def workBits : Nat := 0x421084210842000000000000000000000000000000000000ffca5297fed6a00000000000000000000000000000000000000000000000000000000000000000004210842108421084210842108421084210842108421084210842108421084200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem coverBits_eq : StairLoan.maskOf ECDSAAdd.Entrant.W3_ContractsB3.forward425Cover = coverBits := by decide +kernel
private theorem workBits_eq :
    StairLoan.maskOf (StairCodec.workSites (physicalLayout 62) 62) = workBits := by decide +kernel

private def forwardMidCheck (q : Wire) : Bool := !coverBits.testBit q || workBits.testBit q
private theorem initialTable : initialSites.all forwardMidCheck = true := by decide +kernel

private theorem initialPackClear :
    StairWireCheck.allSites (fun q => !(StairLoan.maskOf bridge425MidSites).testBit q)
      ECDSAAdd.Entrant.W3_ContractsB3.forward425Pack = true := by decide +kernel

private theorem prefixDecompose : bridge425ForwardPrefix = ECDSAAdd.Entrant.W3_ContractsB3.forward425Core ++ ECDSAAdd.Entrant.W3_ContractsB3.forward425Pack := by
  simp only [bridge425ForwardPrefix, ECDSAAdd.Entrant.W3_ContractsB3.forward425Core, ECDSAAdd.Entrant.W3_ContractsB3.forward425Pack, List.append_assoc]

private theorem initialSiteKnown (q : Wire) (initial : q ∈ initialSites) (used : q ∈ wires ECDSAAdd.Entrant.W3_ContractsB3.forward425Core) :
    q ∈ StairCodec.workSites (physicalLayout 62) 62 := by
  have selected := List.all_eq_true.mp initialTable q initial
  simp only [forwardMidCheck, Bool.or_eq_true, Bool.not_eq_true', ← coverBits_eq, ← workBits_eq] at selected
  rcases selected with noCover | work
  · exact False.elim (StairLoan.not_mem_of_maskOf noCover (ECDSAAdd.Entrant.W3_ContractsB3.forward425Core_support q used))
  · exact of_decide_eq_true ((StairLoan.testBit_maskOf _ q).symm.trans work)

private theorem offLastAppend (P Q : Program) (m : List Bool) (s : State) (q : Wire) (absent : q ∉ wires Q) :
    (run (P ++ Q) m s).basis q = (run P (m.take (measurementCount P)) s).basis q := by
  rw [run_append, run_preserves_outside Q _ _ q absent]

private theorem initialMidClean {x : Nat} {b : State} (stock : Bridge425Record x 87 b)
    (tape : List Bool) (q : Wire) (hq : q ∈ bridge425MidSites) (initial : q ∈ initialSites) :
    (run bridge425ForwardPrefix tape (pullIn b)).basis q = false := by
  have absent : q ∉ wires ECDSAAdd.Entrant.W3_ContractsB3.forward425Pack := by
    intro used
    exact StairLoan.not_mem_of_maskOf
      ((Bool.not_eq_true' _).mp (StairWireCheck.allSites_sound _ _ initialPackClear q used)) hq
  have cleanIn := bridge425EndpointClean (Or.inl rfl) stock q (ECDSAAdd.Entrant.W3_ContractsB3.bridge425Mid_subset q hq)
  obtain ⟨record, frame, agree, cv⟩ := stock
  rw [prefixDecompose, offLastAppend ECDSAAdd.Entrant.W3_ContractsB3.forward425Core ECDSAAdd.Entrant.W3_ContractsB3.forward425Pack _ _ q absent]
  by_cases used : q ∈ wires ECDSAAdd.Entrant.W3_ContractsB3.forward425Core
  · exact _root_.ECDSAAdd.Entrant.W3_ContractsB3.forward425Core_work _ frame agree cv q (initialSiteKnown q initial used) used
  · rw [run_preserves_outside ECDSAAdd.Entrant.W3_ContractsB3.forward425Core _ _ q used]
    exact cleanIn

private theorem forwardStockSplit : bridge425Stock true = bridge425ForwardPrefix ++ checkpointPrimitives.pack 62 := by
  simp only [bridge425Stock, if_true, bridge425ForwardPrefix, StairSchedule.forwardSegment, List.append_assoc]

theorem bridge425ForwardMidClean {x : Nat} {b : State} (stock : Bridge425Record x 87 b)
    (m : List Bool) (exit : Bridge425Record x 62 (run (liftF (bridge425Stock true)) m b)) :
    ∀ q ∈ bridge425MidSites,
      (run bridge425ForwardPrefix (m.take (measurementCount bridge425ForwardPrefix)) (pullIn b)).basis q = false := by
  intro q hq
  by_cases initial : q ∈ initialSites
  · exact initialMidClean stock _ q hq initial
  · have mem : q ∈ exitSites := List.mem_filter.mpr ⟨hq, by simpa using initial⟩
    have clean := bridge425EndpointClean (Or.inr rfl) exit q (ECDSAAdd.Entrant.W3_ContractsB3.bridge425Mid_subset q hq)
    rw [StairField2V3RecScratch.pullIn_liftF, forwardStockSplit, run_append,
      run_preserves_outside _ _ _ q (suffixOff mem)] at clean
    exact clean



end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- Bridge425Reverse
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic MappedCompressed
open StairPacket StairPhysicalLayout StairOuterPlacement StairField2V3Seg StairField2V3Delta
open StairField2V3Entry StairField2V3RecScratch StairField2V3ExitPlanR StairField2V3LastRecX
open StairField13V3 StairField13V3Clean StairField2V3Replay StairConcreteAssembly OddStockLockstep
open WindowFieldJourney WindowFieldMask WindowFieldView W3_Assembly W3_Walk395

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
attribute [local irreducible] run wires measurementCount renameProgram cut

open private ECDSAAdd.Entrant.W3_ContractsB3.bridge425Mid_subset
  ECDSAAdd.Entrant.W3_ContractsB3.referenceZero
  ECDSAAdd.Entrant.W3_ContractsB3.zeroOutsidePayload
  from ECDSAAdd.Submission.Entrant.Wave3Field

open private ECDSAAdd.Entrant.W3_ContractsB3.bridge425ForwardScratch
  ECDSAAdd.Entrant.W3_ContractsB3.bridge425ReverseScratch
  from ECDSAAdd.Submission.Entrant.Wave3Field

private def reverseMidCheck (q : Wire) : Bool :=
  !(StairLoan.maskOf (StairPhysicalPrimitives.rowSitesL 62)).testBit q ||
    (StairLoan.maskOf (StairField2V3Decode.ZList 62)).testBit q

private def bridge425ReverseMidClean_inZ (q : Wire) : Bool :=
  ((StairLoan.maskOf (StairPhysicalLayout.rowSites 62 ++ StairField2V3Seg.allBC)).testBit q &&
      !(StairLoan.maskOf (StairPhysicalLayout.futurePayload 62)).testBit q &&
      !(StairLoan.maskOf (StairField2V3Decode.unpackSites 62)).testBit q) ||
    (StairLoan.maskOf (StairCodec.workSites (StairPhysicalLayout.physicalLayout 62) 62)).testBit q ||
    ((StairLoan.maskOf (StairPhysicalLayout.futurePayload 62)).testBit q &&
      !(StairLoan.maskOf (StairField2V3Seg.restLetters 62)).testBit q &&
      !(StairLoan.maskOf (StairField2V3Unpack.aReg 62)).testBit q &&
      !(StairLoan.maskOf (StairField2V3Decode.unpackSites 62)).testBit q)

private theorem bridge425ReverseMidClean_gen (R F U W L G : List Wire) (q : Wire)
    (h : (((StairLoan.maskOf R).testBit q && !(StairLoan.maskOf F).testBit q &&
        !(StairLoan.maskOf U).testBit q) ||
      (StairLoan.maskOf W).testBit q ||
      ((StairLoan.maskOf F).testBit q && !(StairLoan.maskOf L).testBit q &&
        !(StairLoan.maskOf G).testBit q && !(StairLoan.maskOf U).testBit q)) = true) :
    q ∈ R.filter (fun q => decide (q ∉ F) && decide (q ∉ U)) ++ W ++
      F.filter (fun q => decide (q ∉ L) && decide (q ∉ G) && decide (q ∉ U)) := by
  simp only [StairLoan.testBit_maskOf, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at h
  simp only [List.mem_append, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  tauto

private theorem bridge425ReverseMidClean_z {q : Wire} (h : bridge425ReverseMidClean_inZ q = true) :
    q ∈ StairField2V3Decode.ZList 62 := by
  unfold bridge425ReverseMidClean_inZ at h
  unfold StairField2V3Decode.ZList
  exact bridge425ReverseMidClean_gen _ _ _ _ _ _ q h

theorem bridge425ReverseMidClean {x : Nat} {b : State} (stock : Bridge425Record x 62 b)
    (hx0 : 0 < x) (hx : x < p) (tape : List Bool) :
    ∀ q ∈ bridge425MidSites, (run (checkpointPrimitives.unpack 62) tape (pullIn b)).basis q = false := by
  let U := checkpointPrimitives.unpack 62
  have table : bridge425MidSites.all (fun q =>
      !(StairLoan.maskOf (StairPhysicalPrimitives.rowSitesL 62)).testBit q ||
        bridge425ReverseMidClean_inZ q) = true := by
    decide +kernel
  intro q hq
  have cleanIn := bridge425EndpointClean (Or.inr rfl) stock q (ECDSAAdd.Entrant.W3_ContractsB3.bridge425Mid_subset q hq)
  obtain ⟨record, frame, agree, _, _, bits⟩ := stock
  by_cases used : q ∈ wires U
  · have selected := List.all_eq_true.mp table q hq
    rcases (Bool.or_eq_true _ _).mp selected with noCover | zero
    · have covered := StairPhysicalPrimitives.unpack_rows 62 (by decide) q used
      exact False.elim (StairLoan.not_mem_of_maskOf ((Bool.not_eq_true' _).mp noCover) covered)
    · have hzero := bridge425ReverseMidClean_z zero
      have clean := StairField2V3Decode.zlist_zero 62 (by decide) x hx0 hx (pullIn b)
        (fun w hw => (bits w hw).2) (ECDSAAdd.Entrant.W3_ContractsB3.bridge425ReverseScratch frame agree) tape
      exact clean.2.2.2.1 q hzero
  · rw [run_preserves_outside U _ _ q used]
    exact cleanIn



end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- Bridge425Transfer
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic
open StairPacket StairOuterPlacement StairField2V3Seg StairField2V3Delta StairField2V3Replay
open StairField2V3Entry StairField2V3ExitPlanR StairField2V3LastRecX StairField2V3RecScratch
open StairConcreteAssembly WindowFieldMask WindowFieldJourney WindowFieldView
open StairField13V3 StairField13V3Clean StairLoanField7Transport StairLoanField7RR StairHostsSchedule
open W3_Assembly W3_Walk395 W3_ContractsB1 OddStockLockstep
open private ECDSAAdd.Entrant.W3_ContractsB3.lateArchiveFrames_transport
  from ECDSAAdd.Submission.Entrant.Wave3Field

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
attribute [local irreducible] run wires measurementCount renameProgram cut

theorem bridge425SwapSafe (q : Wire) (use : q ∈ bridge425SwapSites) :
    q ∉ allBanks ∧ q ∉ ryWires := by
  have table : bridge425SwapSites.all (fun w => !bankPortList.contains w && OddStockLockstep.notRY w) = true := by
    decide +kernel
  have entry := List.all_eq_true.mp table q use
  simp only [Bool.and_eq_true, Bool.not_eq_true', contains_eq_false_iff, OddStockLockstep.notRY_iff] at entry
  exact ⟨fun h => entry.1 (mem_bankPortList h), entry.2⟩

theorem bridge425Support (divide : Bool) :
    ExteriorPorts.Clear (bridge425Stock divide) ∧
    (∀ q ∈ wires (bridge425Stock divide), q ∉ ryWires) := by
  cases divide
  · exact ⟨ExteriorPorts.reverse425, reverse425_notRY⟩
  · exact ⟨ExteriorPorts.forward425, forward425_notRY⟩

theorem bridge425CleanTransfer {rows : Nat → Nat} {code : Nat → CodecBitSliceVerify.Cols} {a r b : State}
    (fit : Fits rows code (pullIn a) (pullIn r)) (rel : OddRel P1Life.oddWord P1Life.oddWord r b)
    (clean : ∀ q ∈ bridge425SwapSites, (pullIn b).basis q = false) :
    ∀ q ∈ bridge425SwapSites, (pullIn a).basis q = false := by
  intro q hq
  obtain ⟨bank, ry⟩ := bridge425SwapSafe q hq
  exact (fit.outside q bank).trans (((pullIn_agreeRY rel.1).2 q ry).trans (clean q hq))

theorem bridge425MiddleTransfer {divide : Bool} {rows : Nat → Nat}
    {code : Nat → CodecBitSliceVerify.Cols} {a r b : State} {tape : List Bool}
    (fit : Fits rows code (pullIn a) (pullIn r)) (rel : OddRel P1Life.oddWord P1Life.oddWord r b)
    (before : ∀ q ∈ bridge425SwapSites, (pullIn a).basis q = false)
    (middle : ∀ q ∈ bridge425MidSites, (run (bridge425Prefix divide) tape (pullIn b)).basis q = false) :
    ∀ q ∈ bridge425MidSites, (run (bridge425Prefix divide) tape (pullIn a)).basis q = false := by
  obtain ⟨clear, notRY⟩ := bridge425Support divide
  have agrees (q : Wire) (use : q ∈ wires (bridge425Prefix divide)) :
      (pullIn a).basis q = (pullIn b).basis q := by
    have used := bridge425Prefix_support divide use
    have notBank (mem : q ∈ allBanks) : False := clear q ((ExteriorPorts.whole_iff q).mp mem) used
    exact (fit.outside q notBank).trans ((pullIn_agreeRY rel.1).2 q (notRY q used))
  intro q hq
  by_cases used : q ∈ wires (bridge425Prefix divide)
  · exact ((run_local_increment _ _ _ tape agrees).2 q used).trans (middle q hq)
  · rw [run_preserves_outside _ _ _ q used]
    apply before q
    simp only [bridge425MidSites, bridge425SwapSites, List.mem_append] at hq ⊢
    rcases hq with (omitted | left) | right
    · exact Or.inl (Or.inl (List.mem_of_mem_drop omitted))
    · exact Or.inl (Or.inr left)
    · exact Or.inr right




end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- Bridge425StockMid
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic
open StairPacket StairOuterPlacement StairField2V3Seg StairField2V3Delta StairField2V3Replay
open StairField2V3Entry StairField2V3ExitPlanR StairField2V3LastRecX StairField2V3RecScratch
open StairConcreteAssembly WindowFieldMask WindowFieldJourney WindowFieldView
open StairField13V3 StairField13V3Clean StairLoanField7Transport StairLoanField7RR StairHostsSchedule
open W3_Assembly W3_Walk395 W3_ContractsB1 OddStockLockstep
open private ECDSAAdd.Entrant.W3_ContractsB3.lateArchiveFrames_transport
  from ECDSAAdd.Submission.Entrant.Wave3Field

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
attribute [local irreducible] run wires measurementCount renameProgram cut

private theorem bridgeMidAlongPrefix (P Q : Program) (eq : P = Q) (m : List Bool) (s : State)
    (checked : ∀ q ∈ bridge425MidSites, (run Q (m.take (measurementCount Q)) s).basis q = false) :
    ∀ q ∈ bridge425MidSites, (run P (m.take (measurementCount P)) s).basis q = false := by
  cases eq
  exact checked

theorem bridge425StockMid {x : Nat} {b : State} (divide : Bool) (hx0 : 0 < x) (hx : x < ECDSAAdd.p)
    (m : List Bool) (entry : Bridge425Record x (if divide then 87 else 62) b)
    (exit : Bridge425Record x (if divide then 62 else 87) (run (liftF (bridge425Stock divide)) m b)) :
    ∀ q ∈ bridge425MidSites,
      (run (bridge425Prefix divide) (m.take (measurementCount (bridge425Prefix divide))) (pullIn b)).basis q = false := by
  cases divide
  · exact bridgeMidAlongPrefix (bridge425Prefix false) (checkpointPrimitives.unpack 62) rfl m (pullIn b)
      (bridge425ReverseMidClean entry hx0 hx (m.take (measurementCount (checkpointPrimitives.unpack 62))))
  · exact bridgeMidAlongPrefix (bridge425Prefix true) bridge425ForwardPrefix rfl m (pullIn b)
      (bridge425ForwardMidClean entry m exit)



end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- Bridge425LocalRestore
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic
open StairPacket StairOuterPlacement StairField2V3Seg StairField2V3Delta StairField2V3Replay
open StairField2V3Entry StairField2V3ExitPlanR StairField2V3LastRecX StairField2V3RecScratch
open StairConcreteAssembly WindowFieldMask WindowFieldJourney WindowFieldView
open StairField13V3 StairField13V3Clean StairLoanField7Transport StairLoanField7RR StairHostsSchedule
open W3_Assembly W3_Walk395 W3_ContractsB1 OddStockLockstep
open private ECDSAAdd.Entrant.W3_ContractsB3.lateArchiveFrames_transport
  from ECDSAAdd.Submission.Entrant.Wave3Field

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
attribute [local irreducible] run wires measurementCount renameProgram cut

private theorem revInSites {q : Wire} (hq : q ∈ rowOmit18 ++ rowTargets18 62 ++ rowTargets18 87) : q ∈ bridge425SwapSites := by
  simp only [bridge425SwapSites, List.mem_append] at hq ⊢
  tauto
private theorem revMidSites {q : Wire} (hq : q ∈ rowOmit18.drop 9 ++ rowTargets18 62 ++ rowTargets18 87) : q ∈ bridge425MidSites := by
  simp only [bridge425MidSites, List.mem_append] at hq ⊢
  tauto
private theorem output87Sites {q : Wire} (hq : q ∈ rowOmit18 ++ rowTargets18 87) : q ∈ bridge425SwapSites := by
  simp only [bridge425SwapSites, List.mem_append] at hq ⊢
  tauto
private theorem output62Sites {q : Wire} (hq : q ∈ rowOmit18 ++ rowTargets18 62) : q ∈ bridge425SwapSites := by
  simp only [bridge425SwapSites, List.mem_append] at hq ⊢
  tauto
private def Restores (host stock pre : Program) (input mid output : List Wire) : Prop :=
  ∀ (s : State) (m : List Bool),
    (∀ q ∈ input, s.basis q = false) →
    (∀ q ∈ mid, (run pre (m.take (measurementCount pre)) s).basis q = false) →
    (∀ q ∈ output, (run stock m s).basis q = false) →
    run host m s = run stock m s

private theorem widenRestore {H S P : Program} {i j k a b c : List Wire}
    (h : Restores H S P i j k) (hi : ∀ q ∈ i, q ∈ a)
    (hj : ∀ q ∈ j, q ∈ b) (hk : ∀ q ∈ k, q ∈ c) : Restores H S P a b c :=
  fun s m before middle after => h s m (fun q hq => before q (hi q hq))
    (fun q hq => middle q (hj q hq)) (fun q hq => after q (hk q hq))

private theorem chooseRestore (d : Bool) (H₀ H₁ S₀ S₁ P₀ P₁ : Program) (a b c : List Wire)
    (neg : Restores H₀ S₀ P₀ a b c) (pos : Restores H₁ S₁ P₁ a b c) :
    Restores (if d then H₁ else H₀) (if d then S₁ else S₀) (if d then P₁ else P₀) a b c := by
  cases d
  · exact neg
  · exact pos

private theorem reverseRestores : Restores reverseSeg87To62Ext
    (StairSchedule.reverseSegment checkpointPrimitives 87 62 425 450) (checkpointPrimitives.unpack 62)
    (rowOmit18 ++ rowTargets18 62 ++ rowTargets18 87) (rowOmit18.drop 9 ++ rowTargets18 62 ++ rowTargets18 87)
    (rowOmit18 ++ rowTargets18 87) := W3_ContractsB1.reverseSeg87To62Ext_run

private theorem transportForwardSites (H S P Q : Program) (i j i' j' k : List Wire)
    (ep : P = Q) (ei : i = i') (ej : j = j')
    (checked : Restores H S P i j k) : Restores H S Q i' j' k := by
  cases ep
  cases ei
  cases ej
  exact checked

private theorem forwardRestoresNative : Restores forwardSeg87To62Ext
    (StairSchedule.forwardSegment checkpointPrimitives 87 62 425 450)
    (checkpointPrimitives.unpack 87 ++ checkpointPrimitives.tickForward 425 ++
      checkpointPrimitives.middleForward 426 24 ++ checkpointPrimitives.orient 450 ++
      renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst MappedCompressed.base true 450))
    (rowOmit18 ++ rowTargets18 87 ++ rowTargets18 62) (rowOmit18.drop 9 ++ rowTargets18 87 ++ rowTargets18 62) (rowOmit18 ++ rowTargets18 62) :=
  W3_ContractsB1.forwardSeg87To62Ext_run

private theorem forwardRestores : Restores forwardSeg87To62Ext
    (StairSchedule.forwardSegment checkpointPrimitives 87 62 425 450) bridge425ForwardPrefix
    bridge425SwapSites bridge425MidSites (rowOmit18 ++ rowTargets18 62) :=
  transportForwardSites forwardSeg87To62Ext (StairSchedule.forwardSegment checkpointPrimitives 87 62 425 450)
    (checkpointPrimitives.unpack 87 ++ checkpointPrimitives.tickForward 425 ++
      checkpointPrimitives.middleForward 426 24 ++ checkpointPrimitives.orient 450 ++
      renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst MappedCompressed.base true 450)) bridge425ForwardPrefix
    (rowOmit18 ++ rowTargets18 87 ++ rowTargets18 62) (rowOmit18.drop 9 ++ rowTargets18 87 ++ rowTargets18 62) bridge425SwapSites bridge425MidSites
    (rowOmit18 ++ rowTargets18 62) rfl rfl rfl forwardRestoresNative

theorem bridge425LocalRestore (divide : Bool) : Restores (bridge425Hosted divide) (bridge425Stock divide)
    (bridge425Prefix divide) bridge425SwapSites bridge425MidSites bridge425SwapSites :=
  chooseRestore divide _ _ _ _ _ _ _ _ _
    (widenRestore reverseRestores (fun _ h => revInSites h) (fun _ h => revMidSites h) (fun _ h => output87Sites h))
    (widenRestore forwardRestores (fun _ h => h) (fun _ h => h) (fun _ h => output62Sites h))

theorem liftsEqOfRun (P Q : Program) (m : List Bool) (a : State)
    (eq : run P m (pullIn a) = run Q m (pullIn a)) : run (liftF P) m a = run (liftF Q) m a := by
  apply MappedCompressed.pullState_perm_injective ExteriorPorts.fieldEquiv
  change pullIn _ = pullIn _
  rw [StairField2V3RecScratch.pullIn_liftF, StairField2V3RecScratch.pullIn_liftF]
  exact eq




end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- Bridge425Step
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic
open StairPacket StairOuterPlacement StairField2V3Seg StairField2V3Delta StairField2V3Replay
open StairField2V3Entry StairField2V3ExitPlanR StairField2V3LastRecX StairField2V3RecScratch
open StairConcreteAssembly WindowFieldMask WindowFieldJourney WindowFieldView
open StairField13V3 StairField13V3Clean StairLoanField7Transport StairLoanField7RR StairHostsSchedule
open W3_Assembly W3_Walk395 W3_ContractsB1 OddStockLockstep
open private ECDSAAdd.Entrant.W3_ContractsB3.lateArchiveFrames_transport
  from ECDSAAdd.Submission.Entrant.Wave3Field

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
attribute [local irreducible] run wires measurementCount renameProgram cut

/-- The moved nine wires preserve the archive and the stock R/Y relation across the 425–450 segment. -/
theorem bridge425LiveStep (divide : Bool) (x : Nat) (hx0 : 0 < x) (hx : x < ECDSAAdd.p)
    (rows : Nat → Nat) (code : Nat → CodecBitSliceVerify.Cols) (a r b : State) (m : List Bool)
    (fit : Fits rows code (pullIn a) (pullIn r)) (frames : LateArchiveFrames rows r)
    (rel : OddRel P1Life.oddWord P1Life.oddWord r b)
    (entry : Bridge425Record x (if divide then 87 else 62) b)
    (exit : Bridge425Record x (if divide then 62 else 87) (run (liftF (bridge425Stock divide)) m b)) :
    ∃ r', Fits rows code (pullIn (run (liftF (bridge425Hosted divide)) m a)) (pullIn r') ∧
      OddRel P1Life.oddWord P1Life.oddWord r' (run (liftF (bridge425Stock divide)) m b) ∧
      LateArchiveFrames rows r' ∧ (∀ q ∈ allBanks, (pullIn r').basis q = (pullIn r).basis q) := by
  let P := bridge425Stock divide
  obtain ⟨clear, notRY⟩ := bridge425Support divide
  have avoidsBanks (q : Wire) (mem : q ∈ allBanks) : q ∉ wires P :=
    clear q ((ExteriorPorts.whole_iff q).mp mem)
  have fitStock : Fits rows code (pullIn (run (liftF P) m a)) (pullIn (run (liftF P) m r)) := by
    rw [StairField2V3RecScratch.pullIn_liftF, StairField2V3RecScratch.pullIn_liftF]
    exact WindowFieldMask.plain P rows code m _ _ fit avoidsBanks
  have relStock := oddRel_disjoint (liftF P) (disjoint_ryWires_liftF notRY) rel m
  have startBudget : (if divide then 87 else 62) = 87 ∨ (if divide then 87 else 62) = 62 := by
    cases divide <;> decide
  have endBudget : (if divide then 62 else 87) = 87 ∨ (if divide then 62 else 87) = 62 := by
    cases divide <;> decide
  have before := bridge425CleanTransfer fit rel (bridge425EndpointClean startBudget entry)
  have after := bridge425CleanTransfer fitStock relStock (bridge425EndpointClean endBudget exit)
  have middle := bridge425MiddleTransfer fit rel before (bridge425StockMid divide hx0 hx m entry exit)
  have afterLocal : ∀ q ∈ bridge425SwapSites, (run P m (pullIn a)).basis q = false := by
    rw [← StairField2V3RecScratch.pullIn_liftF]
    exact after
  have restore := liftsEqOfRun (bridge425Hosted divide) P m a
    (bridge425LocalRestore divide (pullIn a) m before middle afterLocal)
  have banks : ∀ q ∈ allBanks, (pullIn (run (liftF P) m r)).basis q = (pullIn r).basis q := by
    intro q hq
    rw [StairField2V3RecScratch.pullIn_liftF, run_preserves_outside P m _ q (avoidsBanks q hq)]
  exact ⟨_, restore ▸ fitStock, relStock, ECDSAAdd.Entrant.W3_ContractsB3.lateArchiveFrames_transport frames banks, banks⟩

theorem bridge425DivisionStep {t : State} (F : EntryFrame t) (rows : Nat → Nat)
    (code : Nat → CodecBitSliceVerify.Cols) (a r : State) (u m : List Bool)
    (fit : Fits rows code (pullIn a) (pullIn r)) (frames : LateArchiveFrames rows r)
    (rel : OddRel P1Life.oddWord P1Life.oddWord r (run (cut eps 4) u t)) :
    ∃ r', Fits rows code (pullIn (run (liftF forwardSeg87To62Ext) m a)) (pullIn r') ∧
      OddRel P1Life.oddWord P1Life.oddWord r' (run (cut eps 5) (joinTapes (cut eps 4) u m) t) ∧
      LateArchiveFrames rows r' ∧ (∀ q ∈ allBanks, (pullIn r').basis q = (pullIn r).basis q) := by
  have out : Bridge425Record F.x 62 (run (cut eps 5) (joinTapes (cut eps 4) u m) t) := by
    obtain ⟨rec, frame, agree, cv, _⟩ := divStockPin5 F (joinTapes (cut eps 4) u m)
    exact ⟨rec, frame, agree, cv⟩
  rw [bridge425DivisionCut, WindowFieldJourney.joined] at out ⊢
  exact bridge425LiveStep true F.x F.x_pos F.x_lt rows code a r _ m fit frames rel (divStockPin4 F u) out

theorem bridge425MultiplicationStep (mode : Nat) {t : State} (F : ExitFrame mode t) (rows : Nat → Nat)
    (code : Nat → CodecBitSliceVerify.Cols) (a r : State) (u m : List Bool)
    (fit : Fits rows code (pullIn a) (pullIn r)) (frames : LateArchiveFrames rows r)
    (rel : OddRel P1Life.oddWord P1Life.oddWord r (run (cut (xps mode) 20) u t)) :
    ∃ r', Fits rows code (pullIn (run (liftF reverseSeg87To62Ext) m a)) (pullIn r') ∧
      OddRel P1Life.oddWord P1Life.oddWord r'
        (run (cut (xps mode) 21) (joinTapes (cut (xps mode) 20) u m) t) ∧
      LateArchiveFrames rows r' ∧ (∀ q ∈ allBanks, (pullIn r').basis q = (pullIn r).basis q) := by
  have out := mulStockPin21 mode F (joinTapes (cut (xps mode) 20) u m)
  rw [bridge425MultiplicationCut, WindowFieldJourney.joined] at out ⊢
  exact bridge425LiveStep false F.x F.x_pos F.x_lt rows code a r _ m fit frames rel (mulStockPin20 mode F u) out




end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- RowCuts
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd
open StairPacket StairOuterPlacement StairField2V3Seg StairField2V3Delta StairField2V3Entry
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3LastRecX
open StairField13V3 StairField13V3Clean StairLoanField7Transport StairLoanField7RR
open StairConcreteAssembly StairHostsSchedule OddStockLockstep
open WindowFieldJourney WindowFieldMask WindowFieldView W3_Assembly W3_Walk395

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
attribute [local irreducible] run measurementCount renameProgram cut

def StockRowReady (j depth start len : Nat) : Prop :=
  cut eps (j+1) = cut eps j ++ stockLateGroup true depth start len ∧
  ∀ {t : State}, EntryFrame t → ∀ u v : List Bool,
    (∀ q ∈ (StairSchedule.exclusiveRoles.drop depth).map fieldPlace,
      (run (cut eps j) u t).basis q = false) ∧
    (∀ q ∈ (StairSchedule.exclusiveRoles.drop depth).map fieldPlace,
      (run (stockLateGroup true depth start len) v (run (cut eps j) u t)).basis q = false)

private theorem stockRowReadyOf {j depth start len : Nat}
    (member : (j,depth,start,len) ∈ [(3,0,1,84),(5,13,85,5),(7,22,90,3),(9,30,93,3),
        (11,36,96,2),(13,41,98,2),(17,43,100,2)])
    (stepEq : cut eps (j+1) = cut eps j ++ stockLateGroup true depth start len) :
    StockRowReady j depth start len := by
  refine ⟨stepEq, ?_⟩
  intro t F u v
  constructor
  · intro q hq
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
    exact groupsBefore_eps j depth start len member t ⟨F⟩ u (fieldPlace w)
      (List.mem_map.mpr ⟨w, List.mem_append_left _ hw, lowMap_eq_fieldPlace w⟩)
  · intro q hq
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
    exact cleanCut_after (groupsRolesAfter_eps j depth start len member) stepEq t ⟨F⟩ u v (fieldPlace w)
      (List.mem_map.mpr ⟨w, hw, lowMap_eq_fieldPlace w⟩)

private theorem stockGroupEq (depth start len : Nat) :
    grpL StairConcrete.bestLoans depth start len = stockLateGroup true depth start len :=
  grpL_eq depth start len

theorem stockCutReady5 : StockRowReady 5 13 85 5 :=
  stockRowReadyOf (by decide) ((cut_succ eps 5 (eL 5 (by decide))).trans
    (congrArg (fun p => cut eps 5 ++ p) (e5_L.trans (stockGroupEq 13 85 5))))



theorem stockCutReady7 : StockRowReady 7 22 90 3 :=
  stockRowReadyOf (by decide) ((cut_succ eps 7 (eL 7 (by decide))).trans
    (congrArg (fun p => cut eps 7 ++ p) (e7_L.trans (stockGroupEq 22 90 3))))



theorem stockCutReady9 : StockRowReady 9 30 93 3 :=
  stockRowReadyOf (by decide) ((cut_succ eps 9 (eL 9 (by decide))).trans
    (congrArg (fun p => cut eps 9 ++ p) (e9_L.trans (stockGroupEq 30 93 3))))



theorem stockCutReady11 : StockRowReady 11 36 96 2 :=
  stockRowReadyOf (by decide) ((cut_succ eps 11 (eL 11 (by decide))).trans
    (congrArg (fun p => cut eps 11 ++ p) (e11_L.trans (stockGroupEq 36 96 2))))



private theorem cut13Group : (eps[13]'(eL 13 (by decide))).L = grpL StairConcrete.bestLoans 41 98 2 := rfl

theorem stockCutReady13 : StockRowReady 13 41 98 2 :=
  stockRowReadyOf (by decide) ((cut_succ eps 13 (eL 13 (by decide))).trans
    (congrArg (fun p => cut eps 13 ++ p) (cut13Group.trans (stockGroupEq 41 98 2))))



end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- RowBytesReachable
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd
open StairPacket StairField2V3Seg StairField13V3 StairField13V3Clean StairConcreteAssembly
open WindowFieldMask WindowFieldJourney OddStockLockstep

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
attribute [local irreducible] run measurementCount renameProgram cut

private theorem appendCut {ps : List Piece} {j : Nat} {P : Program} (hj : j < ps.length)
    (same : (ps[j]'hj).L = P) : cut ps (j + 1) = cut ps j ++ P :=
  (cut_succ ps j hj).trans (congrArg (fun next => cut ps j ++ next) same)

private theorem divisionCuts {t : State} (F : EntryFrame t) :
    LateStockCuts true F.x eps t 5 (latePieces true) := by
  change LateStockCuts true F.x eps t 5
    [.row 62 89 13 85 5, .segment 62 47 450 465, .row 47 92 22 90 3,
     .segment 47 32 465 480, .row 32 95 30 93 3, .segment 32 22 480 490,
     .row 22 97 36 96 2, .segment 22 12 490 500, .row 12 99 41 98 2]
  refine LateStockCuts.row stockCutReady5.1 (divStockPin5 F) (stockCutReady5.2 F) ?_
  refine LateStockCuts.segment (appendCut (eL 6 (by decide)) e6_L) ?_
  refine LateStockCuts.row stockCutReady7.1 (divStockPin7 F) (stockCutReady7.2 F) ?_
  refine LateStockCuts.segment (appendCut (eL 8 (by decide)) e8_L) ?_
  refine LateStockCuts.row stockCutReady9.1 (divStockPin9 F) (stockCutReady9.2 F) ?_
  refine LateStockCuts.segment (appendCut (eL 10 (by decide)) e10_L) ?_
  refine LateStockCuts.row stockCutReady11.1 (divStockPin11 F) (stockCutReady11.2 F) ?_
  refine LateStockCuts.segment (appendCut (eL 12 (by decide)) e12_L) ?_
  exact LateStockCuts.row stockCutReady13.1 (divStockPin13 F) (stockCutReady13.2 F) True.intro

private theorem multiplicationCuts (mode : Nat) {t : State} (F : ExitFrame mode t) :
    LateStockCuts false F.x (xps mode) t 11 (latePieces false) := by
  change LateStockCuts false F.x (xps mode) t 11
    [.row 12 99 41 98 2, .segment 22 12 490 500, .row 22 97 36 96 2,
     .segment 32 22 480 490, .row 32 95 30 93 3, .segment 47 32 465 480,
     .row 47 92 22 90 3, .segment 62 47 450 465, .row 62 89 13 85 5]
  refine LateStockCuts.row (reverseStockCut11 mode).1 (mulStockPin11 mode F) ((reverseStockCut11 mode).2 F) ?_
  refine LateStockCuts.segment (appendCut (xL mode 12 (by decide)) (x12_L mode)) ?_
  refine LateStockCuts.row (reverseStockCut13 mode).1 (mulStockPin13 mode F) ((reverseStockCut13 mode).2 F) ?_
  refine LateStockCuts.segment (appendCut (xL mode 14 (by decide)) (x14_L mode)) ?_
  refine LateStockCuts.row (reverseStockCut15 mode).1 (mulStockPin15 mode F) ((reverseStockCut15 mode).2 F) ?_
  refine LateStockCuts.segment (appendCut (xL mode 16 (by decide)) (x16_L mode)) ?_
  refine LateStockCuts.row (reverseStockCut17 mode).1 (mulStockPin17 mode F) ((reverseStockCut17 mode).2 F) ?_
  refine LateStockCuts.segment (appendCut (xL mode 18 (by decide)) (x18_L mode)) ?_
  exact LateStockCuts.row (reverseStockCut19 mode).1 (mulStockPin19 mode F) ((reverseStockCut19 mode).2 F) True.intro

/-- Division from stock cut 5 through stock cut 14, ending just before `forwardLastExt`. -/
theorem lateRows_div_bytes {t : State} (F : EntryFrame t) (rows : Nat → Nat) (a r : State) (u m : List Bool)
    (fit : Fits rows (finalCode true (plan true) (initialCode true)) (pullIn a) (pullIn r))
    (frames : LateArchiveFrames rows r)
    (rel : OddRel P1Life.oddWord P1Life.oddWord r (run (cut eps 5) u t)) :
    ∃ r', Fits rows (finalCode true (plan true) (initialCode true))
      (pullIn (run (lateRowsProgram true) m a)) (pullIn r') ∧
      OddRel P1Life.oddWord P1Life.oddWord r'
        (run (cut eps 14) (joinTapes (cut eps 5) u (lateRowsStockTape true m)) t) ∧
      LateArchiveFrames rows r' ∧ (∀ q ∈ allBanks, (pullIn r').basis q = (pullIn r).basis q) :=
  lateRows_transition_bytes_at_cut true F.x eps t 5 rows a r u m fit frames rel (divisionCuts F)

/-- Multiplication from stock cut 11 through stock cut 20, ending just before `reverseSeg87To62Ext`. -/
theorem lateRows_mul_bytes (mode : Nat) {t : State} (F : ExitFrame mode t)
    (rows : Nat → Nat) (a r : State) (u m : List Bool)
    (fit : Fits rows (initialCode false) (pullIn a) (pullIn r)) (frames : LateArchiveFrames rows r)
    (rel : OddRel P1Life.oddWord P1Life.oddWord r (run (cut (xps mode) 11) u t)) :
    ∃ r', Fits rows (initialCode false) (pullIn (run (lateRowsProgram false) m a)) (pullIn r') ∧
      OddRel P1Life.oddWord P1Life.oddWord r'
        (run (cut (xps mode) 20) (joinTapes (cut (xps mode) 11) u (lateRowsStockTape false m)) t) ∧
      LateArchiveFrames rows r' ∧ (∀ q ∈ allBanks, (pullIn r').basis q = (pullIn r).basis q) :=
  lateRows_transition_bytes_at_cut false F.x (xps mode) t 11 rows a r u m fit frames rel (multiplicationCuts mode F)






end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- TerminalRows
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic
open StairPacket StairOuterPlacement StairField2V3Seg StairField2V3Delta StairField2V3Replay
open StairField2V3Entry StairField2V3ExitPlanR StairField2V3LastRecX
open StairField2V3RecScratch StairConcreteAssembly WindowFieldMask WindowFieldJourney WindowFieldView
open StairField13V3Clean StairLoanField7Transport StairLoanField7RR StairHostsSchedule
open StairField13V3 W3_Assembly W3_Walk395 W3_ContractsB1 OddStockLockstep
open private ECDSAAdd.Entrant.W3_ContractsB3.lateSegment_transition
  ECDSAAdd.Entrant.W3_ContractsB3.lateArchiveFrames_transport
  from ECDSAAdd.Submission.Entrant.Wave3Field

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
attribute [local irreducible] run wires measurementCount renameProgram cut

private theorem terminalSwapSupport (q : Wire) (use : q ∈ rowOmit18 ++ rowTargets18 12) :
    q ∉ allBanks ∧ q ∉ ryWires := by
  have checked : (rowOmit18 ++ rowTargets18 12).all
    (fun w => !bankPortList.contains w && OddStockLockstep.notRY w) = true := by decide +kernel
  have good := List.all_eq_true.mp checked q use
  simp only [Bool.and_eq_true, Bool.not_eq_true', contains_eq_false_iff, OddStockLockstep.notRY_iff] at good
  exact ⟨fun hb => good.1 (mem_bankPortList hb), good.2⟩

theorem terminalDivision_step {t : State} (F : EntryFrame t) (rows : Nat → Nat)
    (code : Nat → CodecBitSliceVerify.Cols) (a r : State) (u m : List Bool)
    (fit : Fits rows code (pullIn a) (pullIn r)) (frames : LateArchiveFrames rows r)
    (rel : OddRel P1Life.oddWord P1Life.oddWord r (run (cut eps 14) u t)) :
    ∃ r', Fits rows code (pullIn (run (liftF forwardLastExt) m a)) (pullIn r') ∧
      OddRel P1Life.oddWord P1Life.oddWord r' (run (cut eps 15) (joinTapes (cut eps 14) u m) t) ∧
      LateArchiveFrames rows r' ∧ (∀ q ∈ allBanks, (pullIn r').basis q = (pullIn r).basis q) := by
  obtain ⟨before, after⟩ := terminalDivisionClean F u m
  obtain ⟨stepped, related, banks⟩ := ECDSAAdd.Entrant.W3_ContractsB3.lateSegment_transition rows code 12
    (StairSchedule.forwardLast cp) a r _ m fit rel ExteriorPorts.forwardLast forwardLast_notRY
    terminalSwapSupport before after
  refine ⟨_, stepped, ?_, ECDSAAdd.Entrant.W3_ContractsB3.lateArchiveFrames_transport frames banks, banks⟩
  have cut15 : cut eps 15 = cut eps 14 ++ liftF (StairSchedule.forwardLast cp) :=
    (cut_succ eps 14 (eL 14 (by decide))).trans (congrArg (fun p => cut eps 14 ++ p) (by rfl))
  rw [cut15, WindowFieldJourney.joined]
  exact related

theorem terminalMultiplication_step (mode : Nat) {t : State} (F : ExitFrame mode t) (rows : Nat → Nat)
    (code : Nat → CodecBitSliceVerify.Cols) (a r : State) (u m : List Bool)
    (fit : Fits rows code (pullIn a) (pullIn r)) (frames : LateArchiveFrames rows r)
    (rel : OddRel P1Life.oddWord P1Life.oddWord r (run (cut (xps mode) 10) u t)) :
    ∃ r', Fits rows code (pullIn (run (liftF reverseLastExt) m a)) (pullIn r') ∧
      OddRel P1Life.oddWord P1Life.oddWord r'
        (run (cut (xps mode) 11) (joinTapes (cut (xps mode) 10) u m) t) ∧
      LateArchiveFrames rows r' ∧ (∀ q ∈ allBanks, (pullIn r').basis q = (pullIn r).basis q) := by
  obtain ⟨before, after⟩ := terminalMultiplicationClean mode F u m
  obtain ⟨stepped, related, banks⟩ := ECDSAAdd.Entrant.W3_ContractsB3.lateSegment_transition rows code 12
    (StairSchedule.reverseLast cp) a r _ m fit rel ExteriorPorts.reverseLast reverseLast_notRY
    terminalSwapSupport before after
  refine ⟨_, stepped, ?_, ECDSAAdd.Entrant.W3_ContractsB3.lateArchiveFrames_transport frames banks, banks⟩
  have cut11 : cut (xps mode) 11 = cut (xps mode) 10 ++ liftF (StairSchedule.reverseLast cp) :=
    (cut_succ (xps mode) 10 (xL mode 10 (by decide))).trans
      (congrArg (fun p => cut (xps mode) 10 ++ p) (x10_L mode))
  rw [cut11, WindowFieldJourney.joined]
  exact related




end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- LateFieldSpan
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd
open StairPacket StairField2V3Seg StairField13V3 StairField13V3Clean StairConcreteAssembly
open StairOuterPlacement StairField2V3RecScratch StairField2V3Replay StairField2V3Entry
open StairField2V3ExitPlanR StairField2V3LastRecX StairLoanField7Transport StairLoanField7RR StairHostsSchedule
open WindowFieldMask WindowFieldJourney OddStockLockstep W3_Assembly W3_Walk395

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
attribute [local irreducible] run measurementCount renameProgram cut

def lateDivisionSpan : Program :=
  liftF forwardSeg87To62Ext ++ lateRowsProgram true ++ liftF forwardLastExt

def lateMultiplicationSpan : Program :=
  liftF reverseLastExt ++ lateRowsProgram false ++ liftF reverseSeg87To62Ext

theorem entryTailPrefixQ1524_span :
    liftF entryTailPrefixQ1524 =
      liftF (group78SignExt true ++ cutRow395Div row395PacketsDiv) ++ lateDivisionSpan := by
  simp only [entryTailPrefixQ1524_lateRows, lateDivisionSpan,
    StairField13V3Clean.liftF_append, List.append_assoc]

theorem exitHeadSuffixQ1524_span :
    liftF exitHeadSuffixQ1524 =
      lateMultiplicationSpan ++ liftF (cutRow395Mul row395PacketsMul ++ group78SignExt false) := by
  simp only [exitHeadSuffixQ1524_lateRows, lateMultiplicationSpan,
    StairField13V3Clean.liftF_append, List.append_assoc]

theorem lateDivisionSpan_bytes {t : State} (F : EntryFrame t) (rows : Nat → Nat) (a r : State)
    (u m : List Bool)
    (fit : Fits rows (lateRowsCode true) (pullIn a) (pullIn r)) (frames : LateArchiveFrames rows r)
    (rel : OddRel P1Life.oddWord P1Life.oddWord r (run (cut eps 4) u t)) :
    ∃ tape r', Fits rows (lateRowsCode true) (pullIn (run lateDivisionSpan m a)) (pullIn r') ∧
      OddRel P1Life.oddWord P1Life.oddWord r' (run (cut eps 15) tape t) ∧
      LateArchiveFrames rows r' ∧ (∀ q ∈ allBanks, (pullIn r').basis q = (pullIn r).basis q) := by
  let first := liftF forwardSeg87To62Ext
  let middle := lateRowsProgram true
  let last := liftF forwardLastExt
  let pre := m.take (measurementCount (first ++ middle))
  let m1 := pre.take (measurementCount first)
  let m2 := pre.drop (measurementCount first)
  let m3 := m.drop (measurementCount (first ++ middle))
  let u5 := joinTapes (cut eps 4) u m1
  let u14 := joinTapes (cut eps 5) u5 (lateRowsStockTape true m2)
  let u15 := joinTapes (cut eps 14) u14 m3
  obtain ⟨r5, fit5, rel5, frame5, bank5⟩ := bridge425DivisionStep F rows (lateRowsCode true)
    a r u m1 fit frames rel
  obtain ⟨r14, fit14, rel14, frame14, bank14⟩ := lateRows_div_bytes F rows
    (run first m1 a) r5 u5 m2 fit5 frame5 rel5
  obtain ⟨r15, fit15, rel15, frame15, bank15⟩ := terminalDivision_step F rows (lateRowsCode true)
    (run middle m2 (run first m1 a)) r14 u14 m3 fit14 frame14 rel14
  refine ⟨u15, r15, ?_, rel15, frame15, fun q hq => (bank15 q hq).trans ((bank14 q hq).trans (bank5 q hq))⟩
  change Fits rows (lateRowsCode true) (pullIn (run ((first ++ middle) ++ last) m a)) (pullIn r15)
  rw [run_append (first ++ middle) last, run_append first middle]
  exact fit15

theorem lateMultiplicationSpan_bytes (mode : Nat) {t : State} (F : ExitFrame mode t)
    (rows : Nat → Nat) (a r : State) (u m : List Bool)
    (fit : Fits rows (lateRowsCode false) (pullIn a) (pullIn r)) (frames : LateArchiveFrames rows r)
    (rel : OddRel P1Life.oddWord P1Life.oddWord r (run (cut (xps mode) 10) u t)) :
    ∃ tape r', Fits rows (lateRowsCode false) (pullIn (run lateMultiplicationSpan m a)) (pullIn r') ∧
      OddRel P1Life.oddWord P1Life.oddWord r' (run (cut (xps mode) 21) tape t) ∧
      LateArchiveFrames rows r' ∧ (∀ q ∈ allBanks, (pullIn r').basis q = (pullIn r).basis q) := by
  let first := liftF reverseLastExt
  let middle := lateRowsProgram false
  let last := liftF reverseSeg87To62Ext
  let pre := m.take (measurementCount (first ++ middle))
  let m1 := pre.take (measurementCount first)
  let m2 := pre.drop (measurementCount first)
  let m3 := m.drop (measurementCount (first ++ middle))
  let u11 := joinTapes (cut (xps mode) 10) u m1
  let u20 := joinTapes (cut (xps mode) 11) u11 (lateRowsStockTape false m2)
  let u21 := joinTapes (cut (xps mode) 20) u20 m3
  obtain ⟨r11, fit11, rel11, frame11, bank11⟩ := terminalMultiplication_step mode F rows (lateRowsCode false)
    a r u m1 fit frames rel
  obtain ⟨r20, fit20, rel20, frame20, bank20⟩ := lateRows_mul_bytes mode F rows
    (run first m1 a) r11 u11 m2 fit11 frame11 rel11
  obtain ⟨r21, fit21, rel21, frame21, bank21⟩ := bridge425MultiplicationStep mode F rows (lateRowsCode false)
    (run middle m2 (run first m1 a)) r20 u20 m3 fit20 frame20 rel20
  refine ⟨u21, r21, ?_, rel21, frame21, fun q hq => (bank21 q hq).trans ((bank20 q hq).trans (bank11 q hq))⟩
  change Fits rows (lateRowsCode false) (pullIn (run ((first ++ middle) ++ last) m a)) (pullIn r21)
  rw [run_append (first ++ middle) last, run_append first middle]
  exact fit21






end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- DivisionStock84
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut



open WindowFieldView

private theorem divisionStockFour :
    cut eps 4 = cut eps 3 ++ grpL StairConcrete.bestLoans 0 1 84 := by
  rw [cut_succ eps 3 (eL 3 (by decide)), e3_L]

theorem divisionStockGroup84 {s : State} (F : EntryFrame s) (r : State) (u m : List Bool)
    (rel : OddRel P1Life.oddWord P1Life.oddWord r (run (cut eps 3) u s)) :
    OddRel P1Life.oddWord P1Life.oddWord (run (liftF (WindowFieldCosts.ogroup true 1 84)) m r)
      (run (cut eps 4) (joinTapes (cut eps 3) u m) s) := by
  obtain ⟨⟨rec, frame, agree⟩, loan⟩ := entryCut3_pin_loan F u
  have cleanIn : ∀ q ∈ (StairSchedule.exclusiveRoles ++ hostPlan.group true 0 1 84).map lowMap,
      (run (cut eps 3) u s).basis q = false := by
    intro q hq
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
    rw [hp_group true 0 1 84 (by decide)] at hw
    rw [lowMap_eq_fieldPlace]
    exact loan w hw
  have cleanOut : ∀ q ∈ StairSchedule.exclusiveRoles.map lowMap,
      (run (liftF (renameProgram (OB5.sig 511) (StairGroups.groups true 0 1 84))) m
        (run (cut eps 3) u s)).basis q = false := by
    intro q hq
    exact cleanCut_after (groupsRolesAfter_eps 3 0 1 84 (List.Mem.head _))
      (divisionStockFour.trans (congrArg (cut eps 3 ++ ·) (grpL_eq 0 1 84)))
      s ⟨F⟩ u m q (by simpa only [List.drop_zero] using hq)
  have placed : liftF (WindowFieldCosts.ogroup true 1 84) =
      renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup true 1 84) := ExteriorPorts.placedShape _
  rw [divisionStockFour, WindowFieldJourney.joined, grpL_eq, placed]
  exact odd_ogroup84_step true F.x r _ rec m rel frame agree cleanIn cleanOut

theorem divisionStockGroupSplit :
    liftF (WindowFieldCosts.ogroup true 1 84) =
      liftF (WindowFieldCosts.ogroup true 1 78) ++ liftF (WindowFieldCosts.ogroup true 79 6) := by
  rw [← StairField13V3Clean.liftF_append]
  exact congrArg liftF (packetProgram_split_true (WindowFieldCosts.opk true) 1 78 6)

theorem divisionRecorded84 {s : State} (F : EntryFrame s) (r : State) (u n1 n2 : List Bool)
    (rel : OddRel P1Life.oddWord P1Life.oddWord r (run (cut eps 3) u s)) :
    let v := run (liftF (WindowFieldCosts.ogroup true 1 78)) n1 r
    ∃ n, OddRel P1Life.oddWord P1Life.oddWord (run (liftF (WindowFieldCosts.ogroup true 79 6)) n2 v)
      (run (cut eps 4) n s) := by
  let a := liftF (WindowFieldCosts.ogroup true 1 78)
  let tape := joinTapes a n1 n2
  have result := divisionStockGroup84 F r u tape rel
  rw [divisionStockGroupSplit, WindowFieldJourney.joined] at result
  exact ⟨joinTapes (cut eps 3) u tape, result⟩

theorem divisionArchive85 (x : Nat) (rows : Nat → Nat) (r : State) (origin : BasisState)
    (rb : ∀ j ∈ bankIds, rows j < 63145)
    (history : ∀ j ∈ bankIds, ArchiveStockRows.Chronology (5*j-5) x p (rows j))
    (ctx : FrontierReplay1591.Context origin) (tr : TraceOK x origin) (cut85 : OCut 85 origin (pullIn r)) :
    LateArchiveFrames rows r := by
  intro j hj i hi
  have hiJ := (List.mem_range'_1.mp (WindowFieldMask.geometry hj).2).2
  have eq : boundaryCols j 85 = StairArchiveNativeCut.canonical false false := by
    simp [boundaryCols, show ¬85 ≤ j by omega, show ¬85 ≤ j+1 by omega]
  rw [← eq]
  have frame := osee j 85 x (rows j) hj (rb j hj) origin ctx tr (history j hj) (pullIn r) cut85
  exact frame i (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- DivisionRow79Sign
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut



open WindowFieldView
open private WindowFieldView.ref_avoids_tag_ready WindowFieldView.signHost_outside_banks
  WindowFieldView.p0_in_tag from ECDSAAdd.Submission.Entrant.MainA

private theorem first78P0 (r : State) (m : List Bool) :
    regValue WindowFieldCosts.p0Sites (run (WindowFieldCosts.ogroup true 1 78) m r).basis =
      regValue WindowFieldCosts.p0Sites r.basis := by
  apply regValue_congr
  intro q hq
  apply run_preserves_outside
  have away := WindowFieldView.ref_avoids_tag_ready true q (List.mem_append_right _ hq)
  rw [show (84 : Nat) = 78 + 6 from rfl, packetProgram_split_true, wires_append] at away
  exact fun h => away (Finset.mem_union_left _ h)

theorem divisionRow79Ready (x : Nat) (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) (tr : TraceOK x origin) (r : State) (m : List Bool)
    (cut1 : OCut 1 origin r) (ready : SignReady r)
    (tag : regValue WindowFieldCosts.p0Sites r.basis ∈ TagPack1542.used7)
    (cut79 : OCut 79 origin (run (WindowFieldCosts.ogroup true 1 78) m r)) :
    let v := run (WindowFieldCosts.ogroup true 1 78) m r
    regValue WindowFieldCosts.p0Sites v.basis ∈ TagPack1542.used7 ∧ SignReady v := by
  intro v
  have p0 := first78P0 r m
  have parity := (ocut_signPayload_parity 79 x origin ctx tr v cut79).trans
    (ocut_signPayload_parity 1 x origin ctx tr r cut1).symm
  have sign := run_preserves_outside _ m r _ (ogroup_avoids_sign true 1 78 (by decide) (by decide))
  refine ⟨p0 ▸ tag, ?_⟩
  unfold SignReady at ready ⊢
  rw [show v.basis WindowFieldCosts.signHost = r.basis WindowFieldCosts.signHost from sign,
    parity, show regValue WindowFieldCosts.p0Sites v.basis = _ from p0]
  exact ready

private theorem codeAt79 (j : Nat) (hj : j ∈ bankIds) :
    (midCode78 true j).take 16 = (ArchivePortAction.code (decide (79 ≤ j))).take 16 := by
  rcases Finset.mem_union.mp (bankIds_split ▸ hj) with low | high
  · have lt := (Finset.mem_filter.mp low).2
    rw [show decide (79 ≤ j) = false from decide_eq_false (by omega),
      midCode78_bank_eq j hj, (midCode78_eq_at_78 j low).2]
    exact initial_signCode false j
  · have ge : 79 ≤ j := by
      rcases Finset.mem_insert.mp high with eq | single
      · omega
      · have eq := Finset.mem_singleton.mp single
        omega
    rw [show decide (79 ≤ j) = true from decide_eq_true ge, (midCode78_eq_at_8083 j high).1]
    exact initial_signCode true j

private theorem divisionRow79Sign_shape : signPayUpTo 84 = WindowFieldCosts.signPayload := by
  unfold signPayUpTo WindowFieldCosts.signPayload
  apply List.flatMap_congr
  intro j hj
  have hj' := List.mem_range'_1.mp hj
  unfold signPkSitesOf
  rw [if_pos (by omega)]

theorem divisionRow79Sign (x : Nat) (rows : Nat → Nat)
    (rb : ∀ j ∈ bankIds, rows j < 63145)
    (history : ∀ j ∈ bankIds, ArchiveStockRows.Chronology (5*j-5) x p (rows j))
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin) (tr : TraceOK x origin)
    (a r : State) (fit : Fits rows (midCode78 true) a r) (cut79 : OCut 79 origin r) (ready : SignReady r) :
    a.basis WindowFieldCosts.signHost = signDatumPay 84 a := by
  have payload := fits_signPayUpTo_parity 84 (by decide) rows (midCode78 true) (fun j => decide (79 ≤ j)) a r fit codeAt79 (by
    intro j hj
    have neq : j ≠ 78 := fun eq => absurd (eq ▸ hj) (by decide)
    have same : (79 ≤ j + 1) ↔ (79 ≤ j) := by omega
    simpa only [boundaryCols, same] using osee j 79 x (rows j) hj (rb j hj) origin ctx tr (history j hj) r cut79)
  have p0 := regValue_congr WindowFieldCosts.p0Sites a.basis r.basis
    (fun q hq => fit.outside q (tagSites_disjoint_allBanks q (WindowFieldView.p0_in_tag q hq)))
  have shape : signPayUpTo 84 = WindowFieldCosts.signPayload := divisionRow79Sign_shape
  unfold signDatumPay
  rw [fit.outside _ WindowFieldView.signHost_outside_banks, payload, p0, shape]
  exact ready



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- DivisionRows84
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut



open WindowFieldView


theorem divisionRows79To84 {s : State} (F : EntryFrame s) (rows : Nat → Nat)
    (origin : BasisState) (a79 w3 : State) (n3 nG m79 : List Bool)
    (rb : ∀ j ∈ bankIds, rows j < 63145)
    (hist : ∀ j ∈ bankIds, ArchiveStockRows.Chronology (5*j-5) F.x p (rows j))
    (ctx : FrontierReplay1591.Context origin) (en : origin (base 2400) = true) (tr : TraceOK F.x origin)
    (rel3 : OddRel P1Life.oddWord P1Life.oddWord w3 (run (cut eps 3) n3 s))
    (cut1 : OCut 1 origin (pullIn w3))
    (tag : regValue WindowFieldCosts.p0Sites (pullIn w3).basis ∈ TagPack1542.used7) (ready : SignReady (pullIn w3)) :
    let r79 := run (liftF (WindowFieldCosts.ogroup true 1 78)) nG w3
    Fits rows (midCode78 true) (pullIn a79) (pullIn r79) → OCutExt 79 origin (pullIn r79) →
    ∃ (n4 : List Bool) (r4 : State),
      Fits rows (lateRowsCode true) (pullIn (run (liftF row395PacketsDiv) m79 a79)) (pullIn r4) ∧
      OddRel P1Life.oddWord P1Life.oddWord r4 (run (cut eps 4) n4 s) ∧ LateArchiveFrames rows r4 := by
  intro r79 fit cut79
  have coord : pullIn r79 = run (WindowFieldCosts.ogroup true 1 78) nG (pullIn w3) :=
    StairField2V3RecScratch.pullIn_liftF _ _ _
  have start := cut79.ocut
  rw [coord] at start
  obtain ⟨tag79, ready79⟩ := divisionRow79Ready F.x origin ctx tr (pullIn w3) nG cut1 ready tag start
  rw [← coord] at tag79 ready79
  have sig := divisionRow79Sign F.x rows rb hist origin ctx tr (pullIn a79) (pullIn r79) fit cut79.ocut ready79
  obtain ⟨n79, fin, out⟩ := row395_step_fits true F.x rows rb origin ctx en tr hist m79 _ _ fit cut79 tag79 sig
  let r4 := run (liftF (WindowFieldCosts.ogroup true 79 6)) n79 r79
  have coord4 : pullIn r4 = run (WindowFieldCosts.ogroup true 79 6) n79 (pullIn r79) :=
    StairField2V3RecScratch.pullIn_liftF _ _ _
  have actual4 : OCut 85 origin (pullIn r4) := by
    rw [coord4]
    exact out.ocut
  obtain ⟨n4,rel4⟩ := divisionRecorded84 F w3 n3 nG n79 rel3
  refine ⟨n4,r4,?_,rel4,divisionArchive85 F.x rows r4 origin rb hist ctx tr actual4⟩
  rw [StairField2V3RecScratch.pullIn_liftF, coord4]
  exact fin


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- ActualDivision15
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut



open WindowFieldView


open W3_ContractsB2 ExteriorPorts

def divisionThroughRows84Program : Program :=
  divisionOpening395 ++ (StairSchedule.fieldRename (firstPacketQ1524 true) ++
    (StairSchedule.fieldRename FourScratchWindow.clearProgram ++ (liftF (group78SignExt true) ++
    (liftF cut395WalkF ++ liftF row395PacketsDiv))))

private theorem tapesForSix (A B C D E F : Program) (m : List Bool) (s : State) :
    ∃ t0 t1 t2 t3 t4 t5 : List Bool, run (A ++ (B ++ (C ++ (D ++ (E ++ F))))) m s =
      run F t5 (run E t4 (run D t3 (run C t2 (run B t1 (run A t0 s))))) := by
  rw [run_append A, run_append B, run_append C, run_append D, run_append E]
  exact ⟨_, _, _, _, _, _, rfl⟩

theorem actualDivisionAt4 {o s : State} (F : EntryFrame s) (ag : AgreeOutsideR o s)
    (hR : regValue fieldR o.basis = P1Life.oddWord (F.Y/2)) (m : List Bool) :
    let rows := fieldRows (StockRowVector.rows F.x p)
    ∃ (u : List Bool) (r : State),
      Fits rows (lateRowsCode true) (pullIn (run divisionThroughRows84Program m o)) (pullIn r) ∧
      OddRel P1Life.oddWord P1Life.oddWord r (run (cut eps 4) u s) ∧ LateArchiveFrames rows r := by
  intro rows
  obtain ⟨m0,m1,m2,mG,mCut,m79,exec⟩ := tapesForSix divisionOpening395
    (StairSchedule.fieldRename (firstPacketQ1524 true)) (StairSchedule.fieldRename FourScratchWindow.clearProgram)
    (liftF (group78SignExt true)) (liftF cut395WalkF) (liftF row395PacketsDiv) m o
  obtain ⟨n0,n3,nG,origin,rb,hist,ctx,en,tr,rel,cut1,tag,ready,fit,cut79⟩ := actualDivisionRestores425 F ag hR m0 m1 m2 mG mCut
  obtain ⟨u,r,fin,record,frames⟩ := divisionRows79To84 F rows origin _ _ n3 nG m79 rb hist ctx en tr rel cut1 tag ready fit cut79
  refine ⟨u,r,?_,record,frames⟩
  change Fits rows (lateRowsCode true) (pullIn (run (_ ++ _) m o)) (pullIn r)
  rw [exec]
  exact fin

def divisionThroughLateProgram : Program := divisionThroughRows84Program ++ lateDivisionSpan

theorem actualDivisionAt15 {o s : State} (F : EntryFrame s) (ag : AgreeOutsideR o s)
    (hR : regValue fieldR o.basis = P1Life.oddWord (F.Y/2)) (m : List Bool) :
    let rows := fieldRows (StockRowVector.rows F.x p)
    ∃ (u : List Bool) (r : State),
      Fits rows (lateRowsCode true) (pullIn (run divisionThroughLateProgram m o)) (pullIn r) ∧
      OddRel P1Life.oddWord P1Life.oddWord r (run (cut eps 15) u s) ∧ LateArchiveFrames rows r := by
  intro rows
  let head := m.take (measurementCount divisionThroughRows84Program)
  let tail := m.drop (measurementCount divisionThroughRows84Program)
  obtain ⟨u4,r4,fit4,rel4,frames4⟩ := actualDivisionAt4 F ag hR head
  obtain ⟨u,r,fit,rel,frames,_⟩ := lateDivisionSpan_bytes F rows (run divisionThroughRows84Program head o)
    r4 u4 tail fit4 frames4 rel4
  refine ⟨u,r,?_,rel,frames⟩
  rw [divisionThroughLateProgram, run_append]
  exact fit



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- DivisionReturnPair
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut



open WindowFieldView


open ExteriorPorts

private theorem groupInField : ∀ b : Bank, groupId b ∈ bankIds := by decide +kernel

private theorem groupTick : ∀ b : Bank, 5 * groupId b - 5 = StockArchiveBanks.tick b := by decide +kernel

theorem returnNative {rows : Bank → Nat} {r : State} (frame : LateArchiveFrames (fieldRows rows) r) :
    ∀ b, nativeAt false b (rows b) r := by
  intro b i
  have bit := frame (groupId b) (groupInField b) i.val (Finset.mem_range.mpr i.isLt)
  rw [field_ports b i, rowsAt] at bit
  change r.basis (fieldEquiv (siteAt b i)) = _ at bit
  rwa [fieldFix b i] at bit

theorem divisionPairAfterLate (x : Nat) (rows : Bank → Nat) (a r : State)
    (rb : ∀ j ∈ bankIds, fieldRows rows j < 63145)
    (history : ∀ j ∈ bankIds, ArchiveStockRows.Chronology (5*j-5) x p (fieldRows rows j))
    (fit : Fits (fieldRows rows) (lateRowsCode true) (pullIn a) (pullIn r))
    (frames : LateArchiveFrames (fieldRows rows) r) : Paired false x a r rows := by
  have labels (b : Bank) : rows b < 63145 ∧ ArchiveStockRows.Chronology (StockArchiveBanks.tick b) x p (rows b) := by
    have bound := rb (groupId b) (groupInField b)
    have hist := history (groupId b) (groupInField b)
    rw [rowsAt, groupTick] at hist
    rw [rowsAt] at bound
    exact ⟨bound, hist⟩
  exact pairFinished (d := true) (fitsUnpull fieldEquiv fieldFix fit) labels (returnNative frames)

theorem actualDivisionPair15 {o s : State} (F : EntryFrame s) (ag : AgreeOutsideR o s)
    (hR : regValue fieldR o.basis = P1Life.oddWord (F.Y/2)) (m : List Bool) :
    ∃ (u : List Bool) (r : State), Paired false F.x (run divisionThroughLateProgram m o) r (StockRowVector.rows F.x p) ∧
      OddRel P1Life.oddWord P1Life.oddWord r (run (cut eps 15) u s) := by
  obtain ⟨_,rb,hist,_⟩ := divisionRecordedOpening F ag []
  obtain ⟨u,r,fit,rel,frames⟩ := actualDivisionAt15 F ag hR m
  exact ⟨u,r,divisionPairAfterLate F.x _ _ r rb hist fit frames,rel⟩



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- DivisionParityCut
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a

open OddStockLockstep

attribute [local irreducible] run wires measurementCount renameProgram

open StairField2V3ExitPlan
open private OddStockLockstep.div_cut18_frame from ECDSAAdd.Submission.Entrant.MainA


open WindowFieldView ExteriorPorts StairLoanField7RR

theorem divisionImage15 {tStd : State} (F : EntryFrame tStd) :
    ∀ u, ∃ s1, StairField2V3Win.WinImg (run (cut eps 15) u tStd).basis s1 := by
  let V := entryReachTransportR_best StairOpenWiring.half760 F.x
  intro u
  obtain ⟨Q13, h13⟩ := ern13 F.x (StairOpenWiring.entryPlans F.x) V
  have h14 := crel_append h13 (sharedEn F.x 12 (grpL StairConcrete.bestLoans 41 98 2)
    (R5L StairConcrete.bestLoans) (away_of_sub _ _ _ entryGroupSub_best.2.2.2.2.2 (grp_away 12 (by decide) 98 2 (by decide))))
  have hcut15 : cut eps 15 = (ES13 ++ grpL StairConcrete.bestLoans 41 98 2) ++ liftF (StairSchedule.forwardLast cp) := by
    rw [cut_succ eps 14 (eL 14 (by decide)), cut_succ eps 13 (eL 13 (by decide)), ecut13,
        show (eps[13]'(eL 13 (by decide))).L = grpL StairConcrete.bestLoans 41 98 2 from rfl,
        show (eps[14]'(eL 14 (by decide))).L = liftF (StairSchedule.forwardLast cp) from rfl]
  obtain ⟨n14, hrr14⟩ := h14 tStd tStd ⟨⟨F, rfl⟩, rfl⟩
    (u.take (measurementCount (ES13 ++ grpL StairConcrete.bestLoans 41 98 2)))
  obtain ⟨s0, nR6, ⟨F0, fx⟩, hs0⟩ := V.r6 _ hrr14.2
  have phi := StairField2V3LastRecX.lastRecX F.x s0 F0 fx nR6
  rw [← hs0] at phi
  obtain ⟨hcl, s1, hw, hpar⟩ := phi
  have ft := StairField2V3LastSpec.ftSpec_pinned F.x _ _ hrr14.1.1 hrr14.1.2 ⟨hcl, s1, hw, hpar⟩
    (u.drop (measurementCount (ES13 ++ grpL StairConcrete.bestLoans 41 98 2)))
  refine ⟨s1, ?_⟩
  rw [hcut15, run_append]
  erw [ft]
  exact WindowSignBracket.winImg_sx _ _ _ hw

private def divisionStock15Piece := StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.paritySetup
private def divisionStock16Piece := StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram

private theorem divisionCut16Shape : cut eps 16 = cut eps 15 ++ divisionStock15Piece := by
  rw [cut_succ eps 15 (eL 15 (by decide))]
  rfl

private theorem divisionCut17Shape : cut eps 17 = cut eps 16 ++ divisionStock16Piece := by
  rw [cut_succ eps 16 (eL 16 (by decide))]
  rfl

theorem divisionStockBracket {s : State} (F : EntryFrame s) (r : State) (u m : List Bool)
    (rel : OddRel P1Life.oddWord P1Life.oddWord r (run (cut eps 15) u s)) :
    ∃ n, OddRel P1Life.oddWord P1Life.oddWord (run WindowSignBracket.SXN m r) (run (cut eps 17) n s) := by
  obtain ⟨s1, hw⟩ := divisionImage15 F u
  have ready : StairField2V3Win.WinImg r.basis s1 :=
    ⟨hw.1,hw.2.1,fun q hq => (rel.1.2 q (WindowSignBracket.L_notRY q hq)).trans (hw.2.2 q hq)⟩
  let n1 := m.take (measurementCount divisionStock15Piece)
  let n2 := m.drop (measurementCount divisionStock15Piece)
  let n16 := joinTapes (cut eps 15) u n1
  have rel16 := oddRel_disjoint divisionStock15Piece (disjoint_ryWires_append
    (disjoint_ryWires_fieldRename unprefix_notRY) paritySetup_notRY) rel n1
  have rel17 := oddRel_disjoint divisionStock16Piece (disjoint_ryWires_append hostedX_notRY
    (disjoint_ryWires_fieldRename clearProgram_notRY)) rel16 n2
  have shape : StairField2V3Win.SXW = divisionStock15Piece ++ divisionStock16Piece := by
    simp only [StairField2V3Win.SXW,divisionStock15Piece,divisionStock16Piece,List.append_assoc]
  refine ⟨joinTapes (cut eps 16) n16 n2, ?_⟩
  rw [WindowSignBracket.sxn_eq_sxw r s1 ready m m, shape, run_append, divisionCut17Shape, joined,
    divisionCut16Shape, joined]
  exact rel17

def divisionParityBracket : Program := WindowFieldParity.setup ++ (StairSchedule.hostedX ++ WindowParityCaller.signWin)

theorem divisionBracketPair (x : Nat) (rows : Bank → Nat) (a r : State) (m : List Bool) (pair : Paired false x a r rows) :
    ∃ n, Paired false x (run divisionParityBracket m a) (run WindowSignBracket.SXN n r) rows := by
  let m1 := m.take (measurementCount WindowFieldParity.setup)
  let m2 := m.drop (measurementCount WindowFieldParity.setup)
  let bracket := StairSchedule.hostedX ++ WindowParityCaller.signWin
  have p1 := WindowFieldParity.setup_through pair m1 m1
  have p2 := p1.through bracket (ExteriorPorts.both WindowExitOuter.hostedX ExteriorDivPieces.signWinSafe) m2
  have shape : WindowSignBracket.SXN = StairSchedule.paritySetup ++ bracket := by
    simp only [WindowSignBracket.SXN,bracket,List.append_assoc]
  refine ⟨joinTapes StairSchedule.paritySetup m1 m2,?_⟩
  rw [divisionParityBracket,run_append,shape,joined]
  exact p2

theorem actualDivisionBracket17 {s : State} (F : EntryFrame s) (a r : State) (u m : List Bool)
    (pair : Paired false F.x a r (StockRowVector.rows F.x p))
    (rel : OddRel P1Life.oddWord P1Life.oddWord r (run (cut eps 15) u s)) :
    ∃ (n : List Bool) (r17 : State), Paired false F.x (run divisionParityBracket m a) r17 (StockRowVector.rows F.x p) ∧
      OddRel P1Life.oddWord P1Life.oddWord r17 (run (cut eps 17) n s) := by
  obtain ⟨old,paired⟩ := divisionBracketPair F.x _ a r m pair
  obtain ⟨n, next⟩ := divisionStockBracket F r u old rel
  exact ⟨n,_,paired,next⟩


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- LastGroup
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a

open OddStockLockstep

attribute [local irreducible] run wires measurementCount renameProgram

private def lastLocation (k w : Nat) : Nat :=
  if w < 16 then w else 16 + piExtB k (w - 16)

private theorem lastLocation_eq (k w : Nat) : lastLocation k w = shifted (piExt k) w := by
  change _ = shiftedFn (piExt k) w
  simp only [lastLocation, shiftedFn, piExt_eqB, Nat.add_comm]

private def lastSiteCheck (k w : Nat) : Bool := !(epMaskK.testBit (sigK (lastLocation k w)))

private theorem zeroRegion_no_enable : ¬Placement5.zeroRegion 2400 := by
  unfold Placement5.zeroRegion
  decide

private theorem stockEnableAbsent (divide : Bool) (k : Nat) (lo : 1 ≤ k) (hi : k < 102) :
    base 2400 ∉ wires (Rolling1588.basePacket divide k) := by
  intro used
  have placed : shifted (Placement5.pi k) (base 2400) = base 2400 := by
    rw [shifted_base, Placement5.pi_outside k 2400 hi zeroRegion_no_enable]
  have inPacket : base 2400 ∈ wires (Rolling1588.packet divide k) := by
    rw [Rolling1588.packet, renameProgram_support]
    exact Finset.mem_image.mpr ⟨_, used, placed⟩
  have single : Rolling1588.groups divide k 1 = Rolling1588.packet divide k := by
    cases divide <;> simp only [Rolling1588.groups, PacketSequence.program, if_true, if_false,
      Bool.false_eq_true, List.append_nil, List.nil_append]
  have inGroup : base 2400 ∈ wires (renameProgram (OB5.sig 511) (Rolling1588.groups divide k 1)) := by
    rw [single, renameProgram_support]
    exact Finset.mem_image.mpr ⟨_, inPacket, by decide⟩
  have off : Off (base 2400) := by
    cases divide
    · exact StairField2V3ExitRec.groupsF_off k 1 lo hi _ inGroup
    · exact StairField2V3RecScratch.groups_off k 1 lo hi _ inGroup
  exact off.1 (by decide +kernel)

private theorem extendedEnableAbsent (divide : Bool) (k : Nat) (lo : 1 ≤ k) (hi : k < 102) :
    base 2400 ∉ wires (basePacketExt divide 62 k) := by
  intro used
  rcases W3_ContractsB1.basePacketExt_wires_sub_base_or_zero divide 62 (Or.inr (by decide))
    k hi _ used with stock | ⟨u, eq, zero⟩
  · exact stockEnableAbsent divide k lo hi stock
  · have hu : u = 2400 := (show Function.Injective base from fun _ _ h => Nat.add_right_cancel h) eq.symm
    exact zeroRegion_no_enable (hu ▸ zero)

private def lastCoverCheck (k w : Nat) : Bool := decide (w = base 2400) || lastSiteCheck k w

private theorem checkedPacket100 : (StairArchiveInactive.cover 100).all (lastCoverCheck 100) = true := by
  decide +kernel

private theorem checkedPacket101 : (StairArchiveInactive.cover 101).all (lastCoverCheck 101) = true := by
  decide +kernel

private theorem lastPacket_off (divide : Bool) (k : Nat) (lo : 1 ≤ k) (hk : k < 102)
    (checked : (StairArchiveInactive.cover k).all (lastCoverCheck k) = true) :
    ∀ q ∈ wires (renameProgram (OB5.sig 511) (packetExt divide 62 k)), Off q := by
  intro q hq
  rw [renameProgram_support] at hq
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
  rw [packetExt, renameProgram_support] at hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  have read := W3_ContractsB1.basePacketExt_wires_sub_readSites divide 62 (Or.inr (by decide)) k hk hw
  have checkedWire := List.all_eq_true.mp checked w (StairArchiveInactive.cover_read k read)
  have different : w ≠ base 2400 := fun eq => extendedEnableAbsent divide k lo hk (eq ▸ hw)
  simp only [lastCoverCheck, different, decide_false, Bool.false_or, lastSiteCheck, Bool.not_eq_true'] at checkedWire
  have tested := checkedWire
  apply off_of_not_EP
  apply StairLoan.not_mem_of_maskOf
  simpa only [epMaskK_eq, sigK_eq, lastLocation_eq] using tested

private theorem lastGroup_parts (divide : Bool) (d start : Nat) :
    groupsExt divide d start 2 =
      (if divide then packetExt divide d start ++ packetExt divide d (start + 1)
       else packetExt divide d (start + 1) ++ packetExt divide d start) := by
  cases divide <;> simp only [groupsExt, PacketSequence.program, Bool.false_eq_true, if_false, if_true,
    List.append_nil, List.nil_append]

private theorem lastGroup_off (divide : Bool) :
    ∀ q ∈ wires (renameProgram (OB5.sig 511) (groupsExt divide 62 100 2)), Off q := by
  have first := lastPacket_off divide 100 (by decide) (by decide) checkedPacket100
  have last := lastPacket_off divide 101 (by decide) (by decide) checkedPacket101
  intro q used
  rw [lastGroup_parts] at used
  cases divide <;> simp only [Bool.false_eq_true, if_false, if_true, Six505.rename_append,
    wires_append, Finset.mem_union] at used
  · exact used.elim (last q) (first q)
  · exact used.elim (first q) (last q)

/-- The two terminal packets have exhausted all 62 role wires and require no host wires. -/
theorem lastGroup_step (divide : Bool) (x : Nat) (a b : State) (m : List Bool)
    (rel : OddRel P1Life.oddWord P1Life.oddWord a b)
    (frame : FrameAt x (if divide then 100 else 102) b) :
    OddRel P1Life.oddWord P1Life.oddWord
      (run (renameProgram ExteriorPorts.fieldEquiv (hostedGroupExt [] divide 62 100 2)) m a)
      (run (liftF (renameProgram (OB5.sig 511) (StairGroups.groups divide 43 100 2))) m b) := by
  have exhausted : exclusiveRoles62.drop 62 = [] := by decide +kernel
  exact W3_ContractsB1.odd_hostedGroupExt_step [] divide 62 43 100 2 0 x
    (Or.inr (by decide)) (by decide) (by decide) (by decide) (Or.inl rfl)
    (fun h => False.elim (h rfl)) a b b m rel frame rfl
    (by simp [exhausted]) (by simp [exhausted]) (by simp) (by simp) (lastGroup_off divide)



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- TerminalDiv
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a

open OddStockLockstep

attribute [local irreducible] run wires measurementCount renameProgram

open StairField2V3ExitPlan StairLoanField7RR WindowFieldView
open private OddStockLockstep.div_cut18_frame from ECDSAAdd.Submission.Entrant.MainA

private theorem stockTerminalGroup {s0 : State} (F0 : EntryFrame s0) (nR6 m' : List Bool) : run (grpL StairConcrete.bestLoans 43 100 2) m' (run R6 nR6 s0) =
    run (grp 100 2) m' (run R6 nR6 s0) := by
  have hg6 := (g_R6 s0 F0 nR6).1
  obtain ⟨orig, X, Y, s_rec, ctx, en, _, hcut, hagree_rec⟩ := hg6
  have hsub : wires (renameProgram (OB5.sig 511) (StairGroups.groups true 43 100 2)) ⊆
      wires (renameProgram (OB5.sig 511) (Rolling1588.groups true 100 2)) := by
    rw [renameProgram_support, renameProgram_support]
    exact Finset.image_subset_image (StairLoanGroupSupport.groups_sub true 43 (by decide) 100 2)
  have hoff : ∀ q ∈ wires (renameProgram (OB5.sig 511) (Rolling1588.groups true 100 2)), Off q :=
    groups_off 100 2 (by decide) (by decide)
  have hrun_eq : run (renameProgram (OB5.sig 511) (StairGroups.groups true 43 100 2)) m' s_rec =
      run (renameProgram (OB5.sig 511) (Rolling1588.groups true 100 2)) m' s_rec := by
    apply pullState_sig511_injective
    rw [run_rename (OB5.sig 511) (OB5.sig_injective 511 (by decide)),
        run_rename (OB5.sig 511) (OB5.sig_injective 511 (by decide))]
    exact StairLoanReplay.groups_run_eq StairOpenWiring.half760 true 43 100 2 (by decide) (by decide) (by decide)
      orig ctx en X Y (pullState (OB5.sig 511) s_rec) m' m' hcut
  rw [grpL_eq, StairField2V3Entry.grp, StairField2V3Seg.liftF_run, StairField2V3Seg.liftF_run]
  apply congrArg pullOut
  exact local_eq_of_sub _ _ hsub (pullIn (run R6 nR6 s0)) s_rec m'
    (fun q hq => hagree_rec q (hoff q hq)) hrun_eq

theorem divisionLastPackets {s : State} (F : EntryFrame s) (a : State) (u m : List Bool)
    (rel : OddRel P1Life.oddWord P1Life.oddWord a (run (cut eps 17) u s)) :
    let b := run (cut eps 18) (joinTapes (cut eps 17) u m) s
    OddRel P1Life.oddWord P1Life.oddWord (run (liftF (hostedGroupExt [] true 62 100 2)) m a) b ∧
    ∃ (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
      (en : origin (base 2400) = true) (X Y : Fp) (ref : State),
      (Replay5.endPayload true origin (X, Y)).1 = Y ∧
      Rolling1588Frame.EncodedFieldFrame false origin X Y ref ∧
      (∀ q, Off q → (pullIn b).basis q = ref.basis q) := by
  dsimp only
  have cut18 : cut eps 18 = cut eps 17 ++ grpL StairConcrete.bestLoans 43 100 2 :=
    (cut_succ eps 17 (eL 17 (by decide))).trans (congrArg (fun P => cut eps 17 ++ P) (by rfl))
  rw [cut18, WindowFieldJourney.joined]
  obtain ⟨s0, F0, n, sameX, record⟩ := divisionCut17Record F u
  have frame : FrameAt F.x 100 (run (cut eps 17) u s) := by
    rw [record, ← sameX]
    exact (g_R6 s0 F0 n).1
  have stepped := lastGroup_step true F.x a _ m rel frame
  refine ⟨?_, ?_⟩
  · rw [show liftF (hostedGroupExt [] true 62 100 2) = _ from ExteriorPorts.placedShape _, grpL_eq]
    exact stepped
  · rw [record, stockTerminalGroup F0 n m, ← WindowFieldJourney.joined R6 (grp 100 2) n m s0]
    exact OddStockLockstep.div_cut18_frame F0 (WindowFieldJourney.joinTapes R6 n m)



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- TerminalMulPin
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a

open OddStockLockstep

attribute [local irreducible] run wires measurementCount renameProgram

open StairField2V3ExitPlan StairLoanField7RR WindowFieldView
open private OddStockLockstep.div_cut18_frame from ECDSAAdd.Submission.Entrant.MainA

theorem multiplicationCut7Frame (k : Nat) {s : State} (F : ExitFrame k s) : ∀ u, FrameAt F.x 102 (run (cut (xps k) 7) u s) := by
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
  refine ⟨origin', X', Y', run headCore mB' (force v), ctx', en',
    ⟨F.x_pos, F.x_lt, trace', ctx'.legal⟩, hcut102, ?_⟩
  intro q hq
  rw [hrun7, pullIn_liftF, hloc]
  exact run_agree_offP _ headCore_off (pullIn sA) (force v) mB' hpre_ag q hq



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- EndpointGeometry
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.measurementCount ECDSAAdd.renameProgram

open private ECDSAAdd.Entrant.W3_ContractsA.compareSelected_wires_w3
  ECDSAAdd.Entrant.W3_ContractsA.rawAddClean_wires_w3
  from ECDSAAdd.Submission.Entrant.Wave3Initial

private def EndpointOff (P : Program) : Prop := ∀ q ∈ wires P, Off q

private theorem bothExtendedEndpointsOff :
    EndpointOff (renameProgram (OB5.sig 511) endPacket760DivOddLoanExt) ∧
    EndpointOff (renameProgram (OB5.sig 511) endPacket760OddLoanExt) := by
  let sw760B (w : Wire) : Wire := StairPlaceFast.swB (base 760) (base 717) w
  let sw719B (w : Wire) : Wire := StairPlaceFast.swB (base 719) (base 510) w
  let shPi0B (q : Wire) : Wire := if q < 16 then q else piExt0B (q - 16) + 16
  have hsw_eq : ∀ (a b w : Wire), Equiv.swap a b w = StairPlaceFast.swB a b w :=
    fun a b w => (StairPlaceFast.swap_eq_sw a b w).trans (StairPlaceFast.swB_eq a b w).symm
  have hshPi0 : ∀ q, shifted piExt0 q = shPi0B q := fun q => by
    change shiftedFn piExt0 q = shPi0B q
    unfold shiftedFn; dsimp only [shPi0B]
    split_ifs
    · rfl
    · rw [piExt0_eqB]
  let checkPost (z : Wire) : Bool :=
    !(StairField2V3RecScratch.epMaskK.testBit (StairField2V3RecScratch.sigK (sw760B (shPi0B z))))
  let checkD (z : Wire) : Bool := checkPost (sw719B z)
  have hbase_lw : checkPost (base 510) = true ∧ checkPost (base 2409) = true ∧ checkD (base 512) = true := by
    decide +kernel
  have hlw_ok : ∀ (P : Program), (∀ z ∈ wires P, checkD z = true) →
      EndpointOff (renameProgram (OB5.sig 511)
        (renameProgram (Equiv.swap (base 760) (base 717))
          (renameProgram (shifted piExt0) (ControlLoan1589.loanWindow (base 510) (base 2409) (base 719) P)))) := by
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
    apply StairField2V3RecScratch.off_of_not_EP
    apply StairLoan.not_mem_of_maskOf
    rw [StairField2V3RecScratch.epMaskK_eq, ← StairField2V3RecScratch.sigK_eq]
    exact (Bool.not_eq_true' _).mp hchk
  have hendD : EndpointOff (renameProgram (OB5.sig 511) endPacket760DivOddLoanExt) := by
    let r62Mask : Nat :=
      12320783580498070283561958468381062552918870554167045028392529483174266531747293311920256014549149465853647653700220861536899153206091417495344235542970659714414033805191464466177961888384230997417960026204546516729848082321948392030208
    let h62Mask : Nat :=
      20483336071938366068146498930232290525519878963381830227844366977225572133192325358877631048771436359513597407862106925459269602817031539223097295040344377999708954949878453677858164590619559668798808814519899085105589996042302968149862933645331404638742909759447358299280560654699383017013215230423558771535487639914061060937308262579305396233552536415204506061321360625768571856932089593821364835602289067363008023690104034476378812697473666855070311762430173676759954097301378753913409367183611270477472745310888855183673130116120258024759095518970937900866991829465655242954085044699535623057557341703839032816679826171579138253329344753565696
    have hr62M_eq : r62Mask = StairLoan.maskOf retiredRoles62 := by decide +kernel
    have hh62M_eq : h62Mask = StairLoan.maskOf rHosts62 := by decide +kernel
    let mD : Nat :=
      9948084948989955582843722883607641090480252720987142242163750049706807209497689280320546663344117780131745302799624798041197134246580556961094370316728794274241101153553893059681134495999180914826300769666089698345151627519088466253497863125632237890388592272336207819050539275737233397052898885834914920331985832218099262302212390329121439924539117489424610028330260663966084116032413208206745202850661962064083409419424137385390239101326045104496910052423419539685948885603986897535327933534017484157454326452067859803734565257904002986986562055072433175267562081705156427804480952345985851553131560364919263616421002432253098471507609826888907198708603443746224532712352087110413716608792038154846856341706010453074213689360384
    have hmD_eq : mD = StairLoan.maskOf (half760Env.filter (fun z => mD.testBit z)) := by decide +kernel
    have hmD_ok : half760Env.all (fun z =>
        !(mD.testBit z) || (!(h62Mask.testBit z) && (r62Mask.testBit z || checkD z))) = true := by decide +kernel
    have hD_chk :
        DecoderBiasReuse.fixedLayout.wires.all checkD = true ∧
        allSites (fun z => mD.testBit z) OddFullPass.CompareDecoderOdd.window760Odd0 = true ∧
        rHosts62.all checkD = true := by
      decide +kernel
    have hmD_sound : ∀ z : Wire, mD.testBit z = true →
        (!(h62Mask.testBit z) && (r62Mask.testBit z || checkD z)) = true := by
      intro z hz
      have hmem : z ∈ half760Env := (List.mem_filter.mp (StairLoan.mem_of_maskOf (hmD_eq ▸ hz))).1
      have h0 := List.all_eq_true.mp hmD_ok z hmem
      rw [hz] at h0; simpa using h0
    have hD_pre : ∀ z ∈ wires (OddFullPass.CompareDecoderOdd.k5PreOdd ++ OddFullPass.CompareDecoderOdd.k5SufOdd),
        checkD z = true := by
      intro z hz
      have hz' : z ∈ wires OddFullPass.CompareDecoderOdd.cellDecoderOddLoan := by
        rw [OddFullPass.CompareDecoderOdd.cellDecoderOddLoan_k5]
        simp only [wires_append, Finset.mem_union] at hz ⊢
        tauto
      have hf := List.mem_toFinset.mp (CompareDecoder.support
        (CompareDecoder.BoundaryLoan.Inclusion.cellDecoderLoan_sub
          (OddFullPass.CompareDecoderOdd.cellDecoderOddLoan_sub_loan hz')))
      exact List.all_eq_true.mp hD_chk.1 z hf
    apply hlw_ok
    intro z hz
    rw [wires_append, Finset.mem_union] at hz
    rcases hz with hz | hpad
    · have hz' : z ∈ wires cellDecoderOddLoanExt := by
        rw [LaneI.mem_wires_iff] at hz ⊢
        obtain ⟨ins, hins, hzi⟩ := hz
        exact ⟨ins, (List.eraseIdx_sublist _ _).subset hins, hzi⟩
      unfold cellDecoderOddLoanExt at hz'
      simp only [wires_append, Finset.mem_union] at hz'
      rcases hz' with (hpre | hwin) | hsuf
      · exact hD_pre z (by rw [wires_append, Finset.mem_union]; exact Or.inl hpre)
      · have hhf : ∀ h ∈ rHosts62, h ∉ wires OddFullPass.CompareDecoderOdd.window760Odd0 := by
          intro h hh hmem
          have h0 := (Bool.and_eq_true _ _).mp (hmD_sound h (allSites_sound hD_chk.2.1 h hmem))
          have hb : h62Mask.testBit h = true := hh62M_eq.symm ▸ (StairLoan.testBit_maskOf _ _).trans (decide_eq_true hh)
          rw [hb] at h0; exact Bool.false_ne_true h0.1
        have hrf := StairLoan.rebindMany_roles_free retiredRoles62 rHosts62
          OddFullPass.CompareDecoderOdd.window760Odd0 rHosts62_length.symm rHosts62_nodup hhf
        have hsub := StairLoanSupport.rebindMany_support_loose retiredRoles62 rHosts62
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
  have hendM : EndpointOff (renameProgram (OB5.sig 511) endPacket760OddLoanExt) := by
    let L := Q6EndpointCell.ports base (base 2409)
    let y0 := L.y.getD 0 0
    let checkM (z : Wire) : Bool := checkD (StairPlaceFast.swB (InverseTailC.last L) L.lower z)
    let r61Mask : Nat :=
      12320783580498067459547999760163565603810028349539181677038617631596741848345362449226425653350649559979726658470223890639033654922094839372047369664579712087860945318245358035381870405668110424785887533501018792972488603487418026295296
    have hr61M_eq : r61Mask = StairLoan.maskOf (retiredRoles62.take 61) := by decide +kernel
    let corrBase : List Wire :=
      L.ymsb :: L.parity :: L.one :: L.r ++ (L.carry.take 255).filter (fun w => !(r61Mask.testBit w))
    let corrBaseM : Nat :=
      62781242384605915295659323688603520176084600672948022316426733918026643613066959860939777875573266492424404367540887924459747873988188278909438911330928077725176223342897563824804137570288916355157321544797379359722238712845197583748937087167346906390414639121082361667803726933424325039344089279338125909469618521831514824550357990843714485829506475018435237276647022544514123347617429736858764869084952830984105813633682216782668657962156472568823969088998206010227434794917142129933545547846323345022349520913064204600639414076511345368906771332468976387831351817657941675669426992128353722475896076114984426892986541584366520220201003906775130350149596311148921779352411502704881587644712032927744
    have hcorrBaseM_eq : corrBaseM = StairLoan.maskOf corrBase := by decide +kernel
    let endMGoodMask : Nat :=
      9948084948989955582843722883607641090480252720987142242163750049706807209497689280341029999416056146199891801729857088566717013209962387188938737293954366407433426512431524108452570854927473451147833828236941164909565162967457065907820151031213540066906665740450405167985597106027653632307588842447187371905580280244597131357513223482938195807282732737328617621251675034290213616560817286520601794306472071173960340467642599521265767176886245327228634348740350594680697374129915366381369858380649824302350672098049185744017901386376203377910557760189077133065747225891962697294606091599536493351412417653901353758249929467724055475030776307531054028393628899456152586673091272675463426082137512315257322820794999680267283754647552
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
        · have hs := List.mem_toFinset.mp (ECDSAAdd.Entrant.W3_ContractsA.compareSelected_wires_w3 _ _ _ _ _ _ h3)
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
        · have hs := List.mem_toFinset.mp (ECDSAAdd.Entrant.W3_ContractsA.rawAddClean_wires_w3 _ _ _ h3)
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
    have hsub61_ok : ∀ z ∈ wires (StairLoan.mappedSubLoan 61 (retiredRoles62.take 61)
        (mappedConstant (some L.parity) 256 p) L.r (L.carry.take 255) L.one), z ∈ corrBase := by
      have hlen_c : (mappedConstant (some L.parity) 256 p).length = L.r.length ∧
          (L.carry.take 255).length + 1 = L.r.length ∧
          61 + 1 ≤ (L.carry.take 255).length ∧
          61 ≤ (retiredRoles62.take 61).length := by decide +kernel
      have hnd1 : (L.one :: (L.r ++ L.carry.take 255)).Nodup :=
        PeakNodup.nodup_of_mask _ (by decide +kernel)
      have hnd2 : ((retiredRoles62.take 61).take 61 ++ (L.carry.take 255).take 61).Nodup :=
        PeakNodup.nodup_of_mask _ (by decide +kernel)
      have hpar_not : L.parity ∉ L.one :: (L.r ++ L.carry.take 255) := by decide +kernel
      have haway : ∀ w ∈ mappedWires (mappedConstant (some L.parity) 256 p),
          w ∉ L.one :: (L.r ++ L.carry.take 255) := fun w hw => by
        have := (Option.mem_some_iff.mp (mappedConstant_wires (some L.parity) 256 p w hw)).symm
        subst this; exact hpar_not
      have hrole_chk :
          ((retiredRoles62.take 61).take 61).all (fun r =>
            !(L.r.contains r) && decide (r ≠ L.parity) && decide (r ≠ L.one) &&
            !(((L.carry.take 255).take 62).contains r)) = true ∧
          ((L.carry.take 255).take 61).all (fun c => corrBaseM.testBit c) = true := by
        decide +kernel
      have hsub61 := StairLoanSupport.mappedSubLoan_support_lift 61 (retiredRoles62.take 61)
        (mappedConstant (some L.parity) 256 p) L.r (L.carry.take 255) L.one
        hlen_c.1 hlen_c.2.1 hlen_c.2.2.1 hlen_c.2.2.2 hnd1 haway hnd2
        (fun r hr hmem => by
          have h0 := List.all_eq_true.mp hrole_chk.1 r hr
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h0
          simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with ((hm1 | hm2) | hm3) | hm4
          · have hmp : r ∈ mappedWires (mappedConstant (some L.parity) 256 p) := by
              have htk : mappedWires ((mappedConstant (some L.parity) 256 p).take 62) ⊆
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
      rcases Finset.mem_union.mp (hsub61 hz) with h1 | h2
      · obtain ⟨hm_sub, hnot_r⟩ := Finset.mem_sdiff.mp h1
        have hmw := List.mem_toFinset.mp (mappedSub_wires_subset _ _ _ _ hm_sub)
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_assoc] at hmw
        simp only [corrBase, List.mem_cons, List.mem_append, List.mem_filter]
        rcases hmw with hbit | hr | hc | rfl
        · have heq := (Option.mem_some_iff.mp (mappedConstant_wires (some L.parity) 256 p z hbit)).symm
          exact Or.inl (Or.inr (Or.inl heq))
        · exact Or.inl (Or.inr (Or.inr (Or.inr hr)))
        · refine Or.inr ⟨hc, ?_⟩
          have hnr : z ∉ retiredRoles62.take 61 := fun hm =>
            hnot_r (List.mem_toFinset.mpr (by simpa only [List.take_take, Nat.min_self] using hm))
          rw [hr61M_eq, StairLoan.testBit_maskOf, decide_eq_false hnr]; rfl
        · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact StairLoan.mem_of_maskOf (hcorrBaseM_eq ▸ List.all_eq_true.mp hrole_chk.2 z (List.mem_toFinset.mp h2))
    apply hlw_ok
    intro z hz
    unfold paddedOddLoan62 halfOddLoan62 tailBorrowedOddLoan62 at hz
    simp only [wires_append, Finset.mem_union] at hz
    rcases hz with (((hx1 | hbor) | hx2) | hpad)
    · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at hx1
      rw [hx1]; exact hM_chk.1
    · rw [renameProgram_support, Finset.mem_image] at hbor
      obtain ⟨u, hu, rfl⟩ := hbor
      unfold InverseTailC.borrowSwap
      rw [hsw_eq]
      change checkM u = true
      unfold tailProgramOddLoan62 at hu
      simp only [wires_append, Finset.mem_union] at hu
      rcases hu with ((hdec | hraw) | hcor) | hfin
      · exact hendM_of_mask u (hdec_raw_ok u (Or.inl hdec))
      · exact hendM_of_mask u (hdec_raw_ok u (Or.inr (Or.inl hraw)))
      · unfold correctionOddLoan61 at hcor
        simp only [wires_append, Finset.mem_union] at hcor
        rcases hcor with (hpre | hmid) | hsuf
        · exact hendM_of_mask u (hdec_raw_ok u (Or.inr (Or.inr (by simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at hpre ⊢; tauto))))
        · rw [renameProgram_support, Finset.mem_image] at hmid
          obtain ⟨v, hv, rfl⟩ := hmid
          rw [hsw_eq]
          have hv_mem : v ∈ corrBase := by
            unfold correctionLoan61 at hv
            simp only [wires_append, Finset.mem_union] at hv
            rcases hv with (hs1 | h61) | hs2
            · exact StairLoan.mem_of_maskOf (hcorrBaseM_eq ▸ allSites_sound hM_chk.2.2.2.2 v hs1)
            · exact hsub61_ok v h61
            · exact StairLoan.mem_of_maskOf (hcorrBaseM_eq ▸ allSites_sound hM_chk.2.2.2.2 v hs2)
          exact List.all_eq_true.mp hM_chk.2.2.2.1 v hv_mem
        · exact hendM_of_mask u (hdec_raw_ok u (Or.inr (Or.inr (by simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at hsuf ⊢; tauto))))
      · exact hendM_of_mask u (hdec_raw_ok u (Or.inr (Or.inr (by simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false] at hfin ⊢; tauto))))
    · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false] at hx2
      rw [hx2]; exact hM_chk.1
    · have hc := (InverseEndpointWires.pad_facts 256 (base 512)).2.2.2.1 hpad
      rw [Finset.mem_singleton.mp hc]; exact hbase_lw.2.2
  exact ⟨hendD, hendM⟩

private theorem endPacketDivExt_off :
    ∀ q ∈ wires (renameProgram (OB5.sig 511) endPacket760DivOddLoanExt), Off q := bothExtendedEndpointsOff.1

private theorem endPacketMulExt_off :
    ∀ q ∈ wires (renameProgram (OB5.sig 511) endPacket760OddLoanExt), Off q := bothExtendedEndpointsOff.2

private theorem endPacketDivStock_off :
    ∀ q ∈ wires (renameProgram (OB5.sig 511) OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan), Off q := by
  let P1s := renameProgram (OB5.sig 511) StairConcrete.bestLoans.divEndpoint
  have hdiv_off : ∀ q ∈ wires P1s, Off q := by
    have hnotz : EP.all (fun e =>
        let v := Equiv.swap (base 760) (base 717) (OB5.sig 511 e)
        decide (16 ≤ v) && !(decide (Placement5.workRegion (v - 16))) &&
          !(decide (Placement5.holeRegion (v - 16)))) = true := by decide +kernel
    have hpi0_fix_ep : ∀ e ∈ EP,
        shifted Placement5.pi0 (Equiv.swap (base 760) (base 717) (OB5.sig 511 e)) =
          Equiv.swap (base 760) (base 717) (OB5.sig 511 e) := by
      intro e he
      set v := Equiv.swap (base 760) (base 717) (OB5.sig 511 e)
      have hb := List.all_eq_true.mp hnotz e he
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hb
      have hsub : base (v - 16) = v := Nat.sub_add_cancel hb.1.1
      rw [← hsub, shifted_base, Placement5.pi0_outside (v - 16) (fun hz => hz.elim hb.1.2 hb.2)]
    -- EP membership through a bitmask instead of list scans (~1.7 s of kernel time in this theorem)
    have hok : DecoderBiasReuse.fixedLayout.wires.all (fun w =>
        !((StairLoan.maskOf EP).testBit (OB5.sig 511 (Equiv.swap (base 760) (base 717)
          (Equiv.swap (base 719) (base 510) w))))) = true := by decide +kernel
    have hok_ep : ∀ w, OB5.sig 511 (Equiv.swap (base 760) (base 717) (shifted Placement5.pi0 w)) ∈ EP →
        OB5.sig 511 (Equiv.swap (base 760) (base 717) w) ∈ EP := by
      intro w hm
      have hfix := hpi0_fix_ep _ hm
      rw [OB5.sig_invol 511 (by decide), Equiv.swap_apply_self] at hfix
      have hweq : w = shifted Placement5.pi0 w :=
        ((shifted Placement5.pi0).injective hfix).symm
      rwa [← hweq] at hm
    intro q hq
    rw [show P1s = renameProgram (OB5.sig 511) StairConcrete.bestLoans.divEndpoint from rfl,
        renameProgram_support, StairConcrete.bestLoans_divEndpoint] at hq
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
    unfold CompareDecoder.BoundaryLoan.endPacket760DivLoan at hy
    rw [renameProgram_support] at hy; obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp hy
    rw [renameProgram_support] at hu1; obtain ⟨u2, hu2, rfl⟩ := Finset.mem_image.mp hu1
    apply off_of_not_EP
    intro hmem
    have hm' := hok_ep u2 hmem
    rcases Finset.mem_union.mp (ControlLoan1589.loanWindow_support _ _ _ _ hu2) with h | h
    · rw [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl <;> exact absurd hm' (by decide +kernel)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
      rw [wires_append, Finset.mem_union] at hz
      rcases hz with hz | hz
      · have h1 := List.all_eq_true.mp hok z (List.mem_toFinset.mp (CompareDecoder.support (CompareDecoder.BoundaryLoan.Inclusion.cellDecoderLoan_sub hz)))
        simp [hm', StairLoan.testBit_maskOf] at h1
      · have hc := (InverseEndpointWires.pad_facts 507 (base 512)).2.2.2.1 hz
        rw [Finset.mem_singleton] at hc; rw [hc] at hm'; exact absurd hm' (by decide +kernel)
  have hsub : wires (renameProgram (OB5.sig 511) OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan) ⊆ wires P1s := by
    simp only [P1s, renameProgram_support, StairConcrete.bestLoans_divEndpoint]
    exact Finset.image_subset_image OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan_wires_sub
  exact fun q hq => hdiv_off q (hsub hq)

private theorem endPacketMulStock_off :
    ∀ q ∈ wires (renameProgram (OB5.sig 511) OddFullPass.InverseTailCOdd.endPacket760OddLoan44), Off q := by
  have hsub : wires OddFullPass.InverseTailCOdd.endPacket760OddLoan44 ⊆
      wires (R2SqEp760.endPacket760 false) :=
    OddFullPass.InverseTailCOdd.endPacket760OddLoan44_wires_sub.trans StairEndpointLoan44.endPacket760Loan44_support
  intro q hq
  apply StairField2V3ExitRec.headCore_off q
  rw [StairField2V3ExitRec.headCore, wires_append, Finset.mem_union]
  right
  rw [renameProgram_support] at hq ⊢
  exact Finset.image_subset_image hsub hq

end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- EndpointPackets
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a

open private OddStockLockstep.base_not_ryWires_of_zeroRegion
  OddStockLockstep.allEncode_510_free
  OddStockLockstep.q6Clean_of_encoded5
  OddStockLockstep.q6Clean_of_agreeRY
  OddStockLockstep.fixedLayout_r_eq
  OddStockLockstep.fixedLayout_y_eq
  OddStockLockstep.endpointL_r_eq
  OddStockLockstep.endpointL_y_eq
  OddStockLockstep.convWork_clean_of_encodedCanonical
  OddStockLockstep.bcWork_clean_of_encodedCanonical
  OddStockLockstep.yHosts44_sub_fieldY
  OddStockLockstep.converterLayout760_word_eq_fieldR
  OddStockLockstep.converterLayout760_wires_nodup
  from ECDSAAdd.Submission.Entrant.MainA



attribute [local irreducible] run wires measurementCount renameProgram

private theorem piExt0_fixOutside (q : Nat) (outside : ¬ Placement5.zeroRegion q) : piExt0 q = q := by
  have noHole : ¬ (1030 ≤ q ∧ q ≤ 1537 ∧ ((q - 1030) % 5 = 0 ∨ (q - 1030) % 5 = 2)) :=
    fun hole => outside (Or.inr hole)
  simp only [piExt0, Equiv.trans_apply, Placement5.pi0_outside q outside, swap18H_eqB, swap18HB, if_neg noHole]

private theorem run_eq_of_off_frame {P Q : Program}
    (hP : ∀ q ∈ wires P, Off q) (hQ : ∀ q ∈ wires Q, Off q)
    (u s_ref : State) (mP mQ : List Bool)
    (hag : ∀ q, Off q → u.basis q = s_ref.basis q)
    (heq : run P mP s_ref = run Q mQ s_ref) :
    run P mP u = run Q mQ u := by
  have h1 := run_local_increment P u s_ref mP (fun q hq => hag q (hP q hq))
  have h2 := run_local_increment Q u s_ref mQ (fun q hq => hag q (hQ q hq))
  apply State.extensionality
  · have hp1 := h1.1; have hp2 := h2.1
    rw [heq] at hp1
    revert hp1 hp2
    generalize (run P mP u).phase = a; generalize (run Q mQ u).phase = b
    generalize (run Q mQ s_ref).phase = c; generalize u.phase = d; generalize s_ref.phase = e
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
  · funext q
    by_cases hp : q ∈ wires P
    · by_cases hq : q ∈ wires Q
      · rw [h1.2 q hp, h2.2 q hq, heq]
      · rw [h1.2 q hp, run_preserves_outside Q mQ u q hq, heq,
            run_preserves_outside Q mQ s_ref q hq, hag q (hP q hp)]
    · by_cases hq : q ∈ wires Q
      · rw [run_preserves_outside P mP u q hp, h2.2 q hq, ← heq,
            run_preserves_outside P mP s_ref q hp, hag q (hQ q hq)]
      · rw [run_preserves_outside P mP u q hp, run_preserves_outside Q mQ u q hq]

private theorem endPacketDivExt_step_pullIn_inj : Function.Injective StairField2V3Seg.pullIn :=
  fun s t h => MappedCompressed.pullState_perm_injective ExteriorPorts.fieldEquiv h

theorem endPacketDivExt_step (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (en : origin (base 2400) = true) (X Y : Fp)
    (hend : (Replay5.endPayload true origin (X, Y)).1 = Y)
    (a b s_rec : State) (m : List Bool)
    (hrel : OddStockLockstep.OddRel P1Life.oddWord P1Life.oddWord a b)
    (hframe : Rolling1588Frame.EncodedFieldFrame false origin X Y s_rec)
    (hpb_rec : ∀ q, Off q → (pullIn b).basis q = s_rec.basis q) :
    OddStockLockstep.AgreeOutsideR
        (run (liftF (renameProgram (OB5.sig 511) endPacket760DivOddLoanExt ++
          HalfFieldOB5.copyN)) m a)
        (run (liftF (renameProgram (OB5.sig 511) StairConcrete.bestLoans.divEndpoint ++
          HalfFieldOB5.copyN ++ StairConcrete.bestLoans.canon)) m b) ∧
      regValue OddStockLockstep.fieldR (run (liftF (renameProgram (OB5.sig 511) endPacket760DivOddLoanExt ++
          HalfFieldOB5.copyN)) m a).basis = P1Life.oddWord Y ∧
      regValue OddStockLockstep.fieldR (run (liftF (renameProgram (OB5.sig 511) StairConcrete.bestLoans.divEndpoint ++
          HalfFieldOB5.copyN ++ StairConcrete.bestLoans.canon)) m b).basis = (2 * Y).val := by
  let P1e := renameProgram (OB5.sig 511) endPacket760DivOddLoanExt
  let P1s := renameProgram (OB5.sig 511) OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan
  have hmc_eq : measurementCount P1e = measurementCount P1s := by
    simp only [P1e, P1s, (renameProgram_counts _ _).2]
    exact endPacket760DivOddLoanExt_counts_eq.2.1
  let a0 := OddStockLockstep.spliceRY (pullIn a) s_rec
  have hpull_rel : OddStockLockstep.OddRel P1Life.oddWord P1Life.oddWord (pullIn a) (pullIn b) :=
    OddStockLockstep.pullIn_oddRel hrel
  have hrel0_ag : OddStockLockstep.AgreeRY a0 s_rec :=
    ⟨rfl, fun q hq => by simp only [a0, OddStockLockstep.spliceRY, if_neg hq]⟩
  have hvals := OddStockLockstep.encodedFieldFrame_values false origin X Y s_rec hframe
  have ha0_vals : regValue OddStockLockstep.fieldR a0.basis = P1Life.oddWord X ∧
      regValue OddStockLockstep.fieldY a0.basis = P1Life.oddWord Y := by
    have hR_eq : regValue OddStockLockstep.fieldR a0.basis = regValue OddStockLockstep.fieldR (pullIn a).basis :=
      regValue_congr _ _ _ (fun q hq => by simp only [a0, OddStockLockstep.spliceRY, if_pos ((OddStockLockstep.mem_ryWires_iff q).mpr (Or.inl hq))])
    have hRb_eq : regValue OddStockLockstep.fieldR (pullIn b).basis = regValue OddStockLockstep.fieldR s_rec.basis :=
      regValue_congr _ _ _ (fun q hq => hpb_rec q (OddStockLockstep.ryWires_off q ((OddStockLockstep.mem_ryWires_iff q).mpr (Or.inl hq))))
    have hY_eq : regValue OddStockLockstep.fieldY a0.basis = regValue OddStockLockstep.fieldY (pullIn a).basis :=
      regValue_congr _ _ _ (fun q hq => by simp only [a0, OddStockLockstep.spliceRY, if_pos ((OddStockLockstep.mem_ryWires_iff q).mpr (Or.inr hq))])
    have hYb_eq : regValue OddStockLockstep.fieldY (pullIn b).basis = regValue OddStockLockstep.fieldY s_rec.basis :=
      regValue_congr _ _ _ (fun q hq => hpb_rec q (OddStockLockstep.ryWires_off q ((OddStockLockstep.mem_ryWires_iff q).mpr (Or.inr hq))))
    exact ⟨hR_eq.trans (hpull_rel.2.1 X (hRb_eq.trans hvals.1)),
           hY_eq.trans (hpull_rel.2.2 Y (hYb_eq.trans hvals.2))⟩
  have hsig_a0 := OddStockLockstep.pullState_sig511_agreeRY hrel0_ag
  have hzero_b0 := Rolling1588.encoded_zero_region base (base 2409) false ctx.hn (ctx.hp _ (by simp))
    origin ctx.env ctx.legal X Y _ hframe
  have hzero_a0 : ∀ q, Placement5.zeroRegion q → (pullState (OB5.sig 511) a0).basis (base q) = false :=
    fun q hq => (hsig_a0.2 (base q) (OddStockLockstep.base_not_ryWires_of_zeroRegion q hq)).trans (hzero_b0 q hq)
  have h510_notRY : base 510 ∉ OddStockLockstep.ryWires := by decide +kernel
  have h2409_notRY : base 2409 ∉ OddStockLockstep.ryWires := by decide +kernel
  have h760_notRY : base 760 ∉ OddStockLockstep.ryWires := by decide +kernel
  have h717_notRY : base 717 ∉ OddStockLockstep.ryWires := by decide +kernel
  have hXeq : X = (if (pullState (OB5.sig 511) a0).basis (base 510) then 1 else 3) * Y := by
    obtain ⟨raw, _, hpair, henc⟩ := hframe
    have hout510 : raw.basis (base 510) = origin (base 510) :=
      hpair.2.2 (base 510) (by decide +kernel) (by decide +kernel)
    have h510_b : (pullState (OB5.sig 511) s_rec).basis (base 510) = origin (base 510) := by
      rw [henc, run_preserves_outside _ [] raw _ (fun hw => OddStockLockstep.allEncode_510_free false hw), hout510]
    rw [(hsig_a0.2 (base 510) h510_notRY).trans h510_b]
    have hd : (X + (if origin (base 510) then Y else -Y)) / 2 = Y := by
      simpa only [Replay5.endPayload, mixedTranscriptBit, en, if_true] using hend
    have h2 : (2 : Fp) ≠ 0 := by decide
    have hmul : X + (if origin (base 510) then Y else -Y) = 2 * Y := by
      have h1 : ((X + (if origin (base 510) then Y else -Y)) / 2) * 2 = Y * 2 := congrArg (· * 2) hd
      rw [div_mul_cancel₀ _ h2] at h1; exact h1.trans (mul_comm Y 2)
    cases h : origin (base 510) <;> simp only [h, Bool.false_eq_true, if_true, if_false] at hmul ⊢ <;> linear_combination hmul
  have hflag_b0 : (pullState (OB5.sig 511) s_rec).basis (base 2409) = false := by
    obtain ⟨raw, _, hpair, henc⟩ := hframe
    have hne : base 2409 ∉ wires (Rolling1588.allEncode base false 102) := fun hw =>
      absurd (List.mem_toFinset.mp (Rolling1588.allEncode_history_support base false 102 (by decide) hw)) (by decide +kernel)
    rw [henc, run_preserves_outside _ [] raw _ hne]
    exact (hpair.2.2 (base 2409) (by decide +kernel) (by decide +kernel)).trans ctx.hg0
  have hclean := OddStockLockstep.q6Clean_of_agreeRY hsig_a0 (OddStockLockstep.q6Clean_of_encoded5 origin ctx X Y _ hframe)
  have hflag := (hsig_a0.2 (base 2409) h2409_notRY).trans hflag_b0
  have hYa0 : regValue DecoderBiasReuse.fixedLayout.y (pullState (OB5.sig 511) a0).basis = P1Life.oddWord Y := by
    rw [OddStockLockstep.fixedLayout_y_eq, OddStockLockstep.pullState_sig511_regValue_Y]; exact ha0_vals.2
  have hRa0 : regValue DecoderBiasReuse.fixedLayout.r (pullState (OB5.sig 511) a0).basis =
      P1Life.oddWord ((if (pullState (OB5.sig 511) a0).basis (base 510) then 1 else 3) * Y) := by
    rw [OddStockLockstep.fixedLayout_r_eq, OddStockLockstep.pullState_sig511_regValue_R, ← hXeq]; exact ha0_vals.1
  have h760 := (hsig_a0.2 (base 760) h760_notRY).trans (R2SqEp760.encoded5_760 origin ctx X Y _ hframe)
  have h717 := (hsig_a0.2 (base 717) h717_notRY).trans (R2SqEp760.encoded5_717 origin ctx X Y _ hframe)
  let m1 := m.take (measurementCount P1e)
  have hspecE := endPacket760DivOddLoanExt_frame Y (pullState (OB5.sig 511) a0) m1
    hclean hflag hYa0 hRa0
    (Placement5.shifted_zero_boundary piExt0 piExt0_fixOutside _ hzero_a0)
    h760 h717
  have hspecS := OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan_frame Y (pullState (OB5.sig 511) a0) m1
    hclean hflag hYa0 hRa0
    (Placement5.shifted_zero_boundary Placement5.pi0 Placement5.pi0_outside _ hzero_a0)
    h760 h717
  have ha0_eq : run P1e m1 a0 = run P1s m1 a0 := by
    apply OddStockLockstep.pullState_sig511_injective
    dsimp only [P1e, P1s]
    rw [run_rename (OB5.sig 511) (OB5.sig_injective 511 (by decide)),
        run_rename (OB5.sig 511) (OB5.sig_injective 511 (by decide))]
    apply State.extensionality _ _ (hspecE.1.trans hspecS.1.symm)
    funext q
    by_cases hr : q ∈ DecoderBiasReuse.fixedLayout.r
    · exact (regValue_eq_iff _ _ _).mp (hspecE.2.1.trans hspecS.2.1.symm) q hr
    · exact (hspecE.2.2 q hr).trans (hspecS.2.2 q hr).symm
  have hag_off : ∀ q, Off q → (pullIn a).basis q = a0.basis q := fun q hq => by
    by_cases hry : q ∈ OddStockLockstep.ryWires
    · simp only [a0, OddStockLockstep.spliceRY, if_pos hry]
    · simp only [a0, OddStockLockstep.spliceRY, if_neg hry]
      exact ((OddStockLockstep.pullIn_agreeRY hrel.1).2 q hry).trans (hpb_rec q hq)
  have hstep_eq : run (liftF (P1e ++ HalfFieldOB5.copyN)) m a = run (liftF (P1s ++ HalfFieldOB5.copyN)) m a := by
    apply endPacketDivExt_step_pullIn_inj
    rw [StairField2V3RecScratch.pullIn_liftF, StairField2V3RecScratch.pullIn_liftF, run_append, run_append, ← hmc_eq]
    exact congrArg (run HalfFieldOB5.copyN (m.drop (measurementCount P1e)))
      (run_eq_of_off_frame _root_.ECDSAAdd.Entrant.W3_ContractsB3.endPacketDivExt_off _root_.ECDSAAdd.Entrant.W3_ContractsB3.endPacketDivStock_off (pullIn a) a0 m1 m1 hag_off ha0_eq)
  rw [hstep_eq]
  exact OddStockLockstep.divEndTailNC origin ctx en X Y hend a b s_rec m hrel hframe hpb_rec

private theorem endPacketMulExt_step_pullIn_inj : Function.Injective StairField2V3Seg.pullIn :=
  fun s t h => MappedCompressed.pullState_perm_injective ExteriorPorts.fieldEquiv h

theorem endPacketMulExt_step (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (ha : regValue (skywalkSharedField base).a origin = 0)
    (en : origin (base 2400) = true) (Y : Fp)
    (b b' s_rec : State) (m : List Bool)
    (hrec : Rolling1588Frame.EncodedCanonicalFrame false origin Y 0 s_rec)
    (hpb_rec : ∀ q, Off q → (pullIn b).basis q = s_rec.basis q)
    (hag : OddStockLockstep.AgreeOutsideR b' b)
    (hval : regValue OddStockLockstep.fieldR b'.basis = P1Life.oddWord (Y / 2)) :
    ∃ m_ref, OddStockLockstep.OddRel P1Life.oddWord P1Life.oddWord
      (run (liftF (HalfFieldOB5.copyN ++ renameProgram (OB5.sig 511) endPacket760OddLoanExt)) m b')
      (run (liftF (StairConcrete.bestLoans.center ++ HalfFieldOB5.copyN ++
        StairSchedule.placedEndPacket StairConcrete.bestLoans false 68)) m_ref b) := by
  let Pce := OddFullPass.HalfConvertOdd.center760OddLoan
  let Pme := renameProgram (OB5.sig 511) endPacket760OddLoanExt
  let Pms := renameProgram (OB5.sig 511) OddFullPass.InverseTailCOdd.endPacket760OddLoan44
  have hb'_eq : b' = run (liftF Pce) [] b :=
    (OddStockLockstep.mulCenter_absorb origin ctx ha Y b s_rec hrec hpb_rec b' hag hval []).symm
  let mCopy := m.take (measurementCount HalfFieldOB5.copyN)
  let mEp := m.drop (measurementCount HalfFieldOB5.copyN)
  let m_ref := WindowFieldJourney.joinTapes (liftF (Pce ++ HalfFieldOB5.copyN))
    (WindowFieldJourney.joinTapes (liftF Pce) [] mCopy) []
  -- Prove `a2 := run (Pce ++ copyN) ... s_rec` satisfies `endPacket760OddLoanExt_frame` & `endPacket760OddLoan44_frame`:
  have hs_vals := OddStockLockstep.mulCanonical_RY origin Y s_rec hrec
  have hcw_s := OddStockLockstep.convWork_clean_of_encodedCanonical origin ctx ha Y s_rec hrec
  have hy43_s : ∀ q ∈ OddFullPass.HalfConvertOdd.yHosts44, s_rec.basis q = false := fun q hq =>
    (regValue_zero OddStockLockstep.fieldY s_rec.basis).mp hs_vals.2 q (OddStockLockstep.yHosts44_sub_fieldY q hq)
  let a1 := run Pce [] s_rec
  let b1 := run StairConcrete.bestLoans.center [] s_rec
  have ha1_eq := OddFullPass.HalfConvertOdd.center760OddLoan_run_eq_centerOdd Y s_rec []
    (by rw [OddStockLockstep.converterLayout760_word_eq_fieldR]; exact hs_vals.1) hcw_s hy43_s
  have ha1_corr := OddFullPass.HalfConvertOdd.centerOdd_correct StairBoundaryLoan.converterLayout760
    StairBoundaryLoan.converterLayout760_facts.widths OddStockLockstep.converterLayout760_wires_nodup
    Y s_rec [] (by rw [OddStockLockstep.converterLayout760_word_eq_fieldR]; exact hs_vals.1) hcw_s
  rw [OddStockLockstep.converterLayout760_word_eq_fieldR] at ha1_corr
  have hb1_eq : b1 = run R2SqEp760.center760 [] s_rec :=
    StairBoundaryLoan.center760Loan_run_eq origin ctx ha Y s_rec [] [] hrec
  have hb1_frame : Rolling1588Frame.EncodedFieldFrame false origin (Y / 2) 0 b1 := by
    rw [hb1_eq]; exact (R2SqEp760.center760_frame origin ctx ha Y s_rec [] hrec).2
  have hb1_corr : b1.phase = s_rec.phase ∧ regValue OddStockLockstep.fieldR b1.basis = BalancedField.centerWord (Y / 2) ∧
      ∀ q, q ∉ OddStockLockstep.fieldR → b1.basis q = s_rec.basis q := by
    rw [hb1_eq, StairBoundaryLoan.center760_eq]
    have hc := HalfConvert.center_correct StairBoundaryLoan.converterLayout760
      StairBoundaryLoan.converterLayout760_facts.widths OddStockLockstep.converterLayout760_wires_nodup
      Y s_rec [] (by rw [OddStockLockstep.converterLayout760_word_eq_fieldR]; exact hs_vals.1)
      (OddStockLockstep.bcWork_clean_of_encodedCanonical origin ctx ha Y s_rec hrec)
    rw [OddStockLockstep.converterLayout760_word_eq_fieldR] at hc
    exact ⟨hc.1, hc.2.1, hc.2.2.2⟩
  have ha1p : a1.phase = s_rec.phase := by
    rw [show a1 = run Pce [] s_rec from rfl, ha1_eq]; exact ha1_corr.1
  have ha1out : ∀ q, q ∉ OddStockLockstep.fieldR → a1.basis q = s_rec.basis q := fun q hq => by
    rw [show a1 = run Pce [] s_rec from rfl, ha1_eq]; exact ha1_corr.2.2.2 q hq
  have ha1_agR : OddStockLockstep.AgreeOutsideR a1 b1 :=
    ⟨ha1p.trans hb1_corr.1.symm, fun q hq => (ha1out q hq).trans (hb1_corr.2.2 q hq).symm⟩
  let a2 := run HalfFieldOB5.copyN mCopy a1
  let b2 := run HalfFieldOB5.copyN mCopy b1
  have hc_a := OddStockLockstep.copyN_step ctx.hn a1 mCopy
  have hc_b := OddStockLockstep.copyN_step ctx.hn b1 mCopy
  have hb2_frame : Rolling1588Frame.EncodedFieldFrame false origin (Y / 2) (Y / 2) b2 :=
    (Rolling1588HalfFieldOB5.copy_fill ctx.hn origin (Y / 2) b1 mCopy hb1_frame).2
  have ha1_R : regValue OddStockLockstep.fieldR a1.basis = P1Life.oddWord (Y / 2) := by
    rw [show a1 = run Pce [] s_rec from rfl, ha1_eq]; exact ha1_corr.2.1
  have ha1_Y0 : regValue OddStockLockstep.fieldY a1.basis = 0 :=
    (regValue_congr _ _ _ (fun q hq => ha1out q (fun hr => OddStockLockstep.fieldR_disjoint_fieldY q hr hq))).trans hs_vals.2
  have ha2_R : regValue OddStockLockstep.fieldR a2.basis = P1Life.oddWord (Y / 2) :=
    (regValue_congr _ _ _ (fun q hq => hc_a.2.1 q (OddStockLockstep.fieldR_disjoint_fieldY q hq))).trans ha1_R
  have ha2_Y : regValue OddStockLockstep.fieldY a2.basis = P1Life.oddWord (Y / 2) := by
    change regValue OddStockLockstep.fieldY (run HalfFieldOB5.copyN mCopy a1).basis = _
    rw [hc_a.2.2, ha1_Y0, ha1_R, Nat.zero_xor]
  have ha2_ag : OddStockLockstep.AgreeRY a2 b2 :=
    ⟨hc_a.1.trans (ha1_agR.1.trans hc_b.1.symm), fun q hq => by
      have hny : q ∉ OddStockLockstep.fieldY := fun h => hq ((OddStockLockstep.mem_ryWires_iff q).mpr (Or.inr h))
      have hnr : q ∉ OddStockLockstep.fieldR := fun h => hq ((OddStockLockstep.mem_ryWires_iff q).mpr (Or.inl h))
      change (run HalfFieldOB5.copyN mCopy a1).basis q = (run HalfFieldOB5.copyN mCopy b1).basis q
      rw [hc_a.2.1 q hny, hc_b.2.1 q hny]; exact ha1_agR.2 q hnr⟩
  have hsig_a2 := OddStockLockstep.pullState_sig511_agreeRY ha2_ag
  have hzero_b2 := Rolling1588.encoded_zero_region base (base 2409) false ctx.hn (ctx.hp _ (by simp))
    origin ctx.env ctx.legal (Y / 2) (Y / 2) _ hb2_frame
  have hzero_a2 : ∀ q, Placement5.zeroRegion q → (pullState (OB5.sig 511) a2).basis (base q) = false :=
    fun q hq => (hsig_a2.2 (base q) (OddStockLockstep.base_not_ryWires_of_zeroRegion q hq)).trans (hzero_b2 q hq)
  have hflag_b2 : (pullState (OB5.sig 511) b2).basis (base 2409) = false := by
    obtain ⟨raw, _, hpair, henc⟩ := hb2_frame
    have hne : base 2409 ∉ wires (Rolling1588.allEncode base false 102) := fun hw =>
      absurd (List.mem_toFinset.mp (Rolling1588.allEncode_history_support base false 102 (by decide) hw)) (by decide +kernel)
    rw [henc, run_preserves_outside _ [] raw _ hne]
    exact (hpair.2.2 (base 2409) (by decide +kernel) (by decide +kernel)).trans ctx.hg0
  have hclean2 := OddStockLockstep.q6Clean_of_agreeRY hsig_a2 (OddStockLockstep.q6Clean_of_encoded5 origin ctx (Y / 2) (Y / 2) _ hb2_frame)
  have hflag2 := (hsig_a2.2 (base 2409) (by decide +kernel)).trans hflag_b2
  have hRa2 : regValue (Q6EndpointCell.ports base (base 2409)).r (pullState (OB5.sig 511) a2).basis = P1Life.oddWord (Y / 2) := by
    rw [OddStockLockstep.endpointL_r_eq, OddStockLockstep.pullState_sig511_regValue_R]; exact ha2_R
  have hYa2 : regValue (Q6EndpointCell.ports base (base 2409)).y (pullState (OB5.sig 511) a2).basis = P1Life.oddWord (Y / 2) := by
    rw [OddStockLockstep.endpointL_y_eq, OddStockLockstep.pullState_sig511_regValue_Y]; exact ha2_Y
  have h760_2 := (hsig_a2.2 (base 760) (by decide +kernel)).trans (R2SqEp760.encoded5_760 origin ctx _ _ _ hb2_frame)
  have h717_2 := (hsig_a2.2 (base 717) (by decide +kernel)).trans (R2SqEp760.encoded5_717 origin ctx _ _ _ hb2_frame)
  have hspecE := endPacket760OddLoanExt_frame (Y / 2) (pullState (OB5.sig 511) a2) mEp
    hclean2 hflag2 hRa2 hYa2
    (Placement5.shifted_zero_boundary piExt0 piExt0_fixOutside _ hzero_a2)
    h760_2 h717_2
  have hspecS := OddFullPass.InverseTailCOdd.endPacket760OddLoan44_frame (Y / 2) (pullState (OB5.sig 511) a2) []
    hclean2 hflag2 hRa2 hYa2
    (Placement5.shifted_zero_boundary Placement5.pi0 Placement5.pi0_outside _ hzero_a2)
    h760_2 h717_2
  have ha2_eq : run Pme mEp a2 = run Pms [] a2 := by
    apply OddStockLockstep.pullState_sig511_injective
    dsimp only [Pme, Pms]
    rw [run_rename (OB5.sig 511) (OB5.sig_injective 511 (by decide)),
        run_rename (OB5.sig 511) (OB5.sig_injective 511 (by decide))]
    apply State.extensionality _ _ (hspecE.1.trans hspecS.1.symm)
    funext q
    by_cases hr : q ∈ (Q6EndpointCell.ports base (base 2409)).r
    · exact (regValue_eq_iff _ _ _).mp (hspecE.2.1.trans hspecS.2.1.symm) q hr
    · exact (hspecE.2.2 q hr).trans (hspecS.2.2 q hr).symm
  -- Lift `Pce ++ copyN` agreement on `Off` wires from `s_rec` to `pullIn b`:
  have hPce_off : ∀ q ∈ wires Pce, Off q := fun q hq =>
    StairField2V3ExitRec.headCore_off q (by
      simp only [StairField2V3ExitRec.headCore, wires_append, Finset.mem_union]
      rcases Finset.mem_union.mp (OddFullPass.HalfConvertOdd.center760OddLoan_wires_sub hq) with center | copy
      · exact Or.inl (Or.inl (StairLoanConverterSupport.center760Loan_sub center))
      · exact Or.inl (Or.inr copy))
  have hcopy_off : ∀ q ∈ wires HalfFieldOB5.copyN, Off q := fun q hq =>
    StairField2V3ExitRec.headCore_off q (by simp only [StairField2V3ExitRec.headCore, wires_append, Finset.mem_union]; exact Or.inl (Or.inr hq))
  have hag_b1 : ∀ q, Off q → (run Pce [] (pullIn b)).basis q = a1.basis q :=
    StairField2V3RecScratch.run_agree_offP Pce hPce_off (pullIn b) s_rec [] hpb_rec
  have hag_b2 : ∀ q, Off q → (run HalfFieldOB5.copyN mCopy (run Pce [] (pullIn b))).basis q = a2.basis q :=
    StairField2V3RecScratch.run_agree_offP HalfFieldOB5.copyN hcopy_off _ a1 mCopy hag_b1
  have hrun_eq : run (liftF (HalfFieldOB5.copyN ++ Pme)) m b' =
      run (liftF (Pce ++ HalfFieldOB5.copyN ++ Pms)) m_ref b := by
    apply endPacketMulExt_step_pullIn_inj
    rw [hb'_eq, StairField2V3RecScratch.pullIn_liftF, StairField2V3RecScratch.pullIn_liftF,
        StairField2V3RecScratch.pullIn_liftF, run_append HalfFieldOB5.copyN]
    have hm_ref_run : run (Pce ++ HalfFieldOB5.copyN ++ Pms) m_ref (pullIn b) =
        run Pms [] (run HalfFieldOB5.copyN mCopy (run Pce [] (pullIn b))) := by
      have h1 : run (liftF (Pce ++ HalfFieldOB5.copyN ++ Pms)) m_ref b =
          run (liftF Pms) [] (run (liftF HalfFieldOB5.copyN) mCopy (run (liftF Pce) [] b)) := by
        dsimp only [m_ref]
        rw [liftF_append, WindowFieldJourney.joined, liftF_append, WindowFieldJourney.joined]
      have h2 := congrArg pullIn h1
      simpa only [StairField2V3RecScratch.pullIn_liftF] using h2
    rw [hm_ref_run]
    exact run_eq_of_off_frame _root_.ECDSAAdd.Entrant.W3_ContractsB3.endPacketMulExt_off _root_.ECDSAAdd.Entrant.W3_ContractsB3.endPacketMulStock_off
      (run HalfFieldOB5.copyN mCopy (run Pce [] (pullIn b))) a2 mEp [] hag_b2 ha2_eq
  refine ⟨m_ref, ?_⟩
  rw [hrun_eq]
  exact OddStockLockstep.mulHeadCore_step origin ctx ha en Y b s_rec m_ref hrec hpb_rec




end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- TerminalPair
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a

open OddStockLockstep

attribute [local irreducible] run wires measurementCount renameProgram

open StairField2V3ExitPlan StairLoanField7RR WindowFieldView
theorem multiplicationTerminalPackets (k : Nat) {s : State} (F : ExitFrame k s) (a : State) (u m : List Bool)
    (rel : OddRel P1Life.oddWord P1Life.oddWord a (run (cut (xps k) 7) u s)) :
    OddRel P1Life.oddWord P1Life.oddWord (run (liftF (hostedGroupExt [] false 62 100 2)) m a)
      (run (cut (xps k) 8) (joinTapes (cut (xps k) 7) u m) s) := by
  have stepped := lastGroup_step false F.x a _ m rel (multiplicationCut7Frame k F u)
  rw [cut_succ (xps k) 7 (xL k 7 (by decide)), x7_L, WindowFieldJourney.joined,
      show liftF (hostedGroupExt [] false 62 100 2) = _ from ExteriorPorts.placedShape _]
  exact stepped

def divisionEndpointQ1524 : Program := liftF (renameProgram (OB5.sig 511) endPacket760DivOddLoanExt ++ HalfFieldOB5.copyN)
def divisionEndpointStock : Program := liftF (renameProgram (OB5.sig 511) StairConcrete.bestLoans.divEndpoint ++
  HalfFieldOB5.copyN ++ StairConcrete.bestLoans.canon)

theorem divisionTerminalField {s : State} (F : EntryFrame s) (a : State) (u m n : List Bool)
    (rel : OddRel P1Life.oddWord P1Life.oddWord a (run (cut eps 17) u s)) :
    let b := run (cut eps 18) (joinTapes (cut eps 17) u m) s
    let ext := run divisionEndpointQ1524 n (run (liftF (hostedGroupExt [] true 62 100 2)) m a)
    let stock := run divisionEndpointStock n b
    AgreeOutsideR ext stock ∧ ∃ Y : Fp, regValue fieldR ext.basis = P1Life.oddWord Y ∧ regValue fieldR stock.basis = (2 * Y).val := by
  dsimp only
  obtain ⟨related, origin, ctx, en, X, Y, ref, payload, frame, agrees⟩ := divisionLastPackets F a u m rel
  have finish := endPacketDivExt_step origin ctx en X Y payload _ _ ref n related frame agrees
  exact ⟨finish.1, Y, finish.2⟩



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- DivisionHeadShape
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut



open WindowFieldView


open W3_ContractsB2 ExteriorPorts

def terminalGroupDiv := liftF (hostedGroupExt [] true 62 100 2)
def divisionEndClear := StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.hostedX
def divisionEndTail := divisionEndClear ++ WindowFieldParity.setup
def divisionReturnProgram := (terminalGroupDiv ++ divisionEndpointQ1524) ++ divisionEndTail
def divisionHeadBody := ((divisionThroughLateProgram ++ divisionParityBracket) ++ divisionReturnProgram) ++ ExteriorDivPieces.post

private theorem borrowedPlaced (P : Program) : StairSchedule.fieldRename (renameProgram Prefix1590.borrow P) = liftF P := rfl

private theorem prefixPieces : StairSchedule.fieldRename entryLowPrefixQ1524 =
    StairSchedule.fieldRename (firstPacketQ1524 true) ++ (StairSchedule.fieldRename FourScratchWindow.clearProgram ++
    ((liftF (group78SignExt true) ++ (liftF cut395WalkF ++ liftF row395PacketsDiv)) ++ lateDivisionSpan)) := by
  rw [entryLowPrefixQ1524,fieldRename_append,fieldRename_append,borrowedPlaced,entryTailPrefixQ1524_span,
    StairField13V3Clean.liftF_append, cutRow395Div_split,StairField13V3Clean.liftF_append,List.append_assoc]

private theorem suffixPieces : StairSchedule.fieldRename entryLowSuffixQ1524 =
    (terminalGroupDiv ++ divisionEndpointQ1524) ++ StairSchedule.fieldRename FourScratchWindow.unprefix := by
  simp only [entryLowSuffixQ1524,fieldRename_append,borrowedPlaced,entryTailSuffixQ1524,terminalGroupDiv,
    divisionEndpointQ1524,StairField13V3Clean.liftF_append,List.append_assoc]

theorem divisionHeadExact : divHeadQ1524 = divisionHeadBody := by
  simp only [divHeadQ1524,divBeforeQ1524,entryFieldHostedQ1524,prefixPieces,suffixPieces,divisionHeadBody,
    divisionReturnProgram,divisionEndTail,divisionEndClear,divisionThroughLateProgram,divisionThroughRows84Program,
    divisionParityBracket,divisionOpening395,ExteriorDivPieces.post,List.append_assoc]

theorem divisionCut24Suffix : cut eps 24 = cut eps 18 ++
    (divisionEndpointStock ++ (divisionEndClear ++ StairSchedule.paritySetup)) := by
  rw [cut_succ eps 23 (eL 23 (by decide)),cut_succ eps 22 (eL 22 (by decide)),
    cut_succ eps 21 (eL 21 (by decide)),cut_succ eps 20 (eL 20 (by decide)),cut_succ eps 19 (eL 19 (by decide)),
    cut_succ eps 18 (eL 18 (by decide)),
    show (eps[18]'(eL 18 (by decide))).L = liftF (renameProgram (OB5.sig 511) StairConcrete.bestLoans.divEndpoint) from rfl,
    show (eps[19]'(eL 19 (by decide))).L = liftF HalfFieldOB5.copyN from rfl,
    show (eps[20]'(eL 20 (by decide))).L = liftF StairConcrete.bestLoans.canon from rfl,
    show (eps[21]'(eL 21 (by decide))).L = StairSchedule.fieldRename FourScratchWindow.unprefix from rfl,
    show (eps[22]'(eL 22 (by decide))).L = StairSchedule.hostedX from rfl,
    show (eps[23]'(eL 23 (by decide))).L = StairSchedule.paritySetup from rfl]
  simp only [divisionEndpointStock,divisionEndClear,StairField13V3Clean.liftF_append,List.append_assoc]

theorem stockDivideBefore {s : State} (F : EntryFrame s) (m : List Bool) :
    run (Stair44Kernel.divLead ++ Stair44Kernel.fieldD) m s = run (cut eps 24) m s := by
  rw [WindowStockHead.beforeD F, ← Stair44DivisionCut.selected cp hostPlan]
  unfold cut
  exact Stair44HostedCut.entry 24 s ⟨F⟩ m




end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- DivisionHeadJoin
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut



open WindowFieldView


open ExteriorPorts WindowMiddleContract

private theorem tailClear : Clear divisionEndClear :=
  both (fieldRename_free unprefixSafe) WindowExitOuter.hostedX

private theorem divisionEndTailPair (x : Nat) (rows : Bank → Nat) (a r : State) (m : List Bool)
    (pair : Paired false x a r rows) :
    ∃ n, Paired false x (run divisionEndTail m a) (run (divisionEndClear ++ StairSchedule.paritySetup) n r) rows := by
  let front := m.take (measurementCount divisionEndClear)
  let last := m.drop (measurementCount divisionEndClear)
  have moved := pair.through divisionEndClear tailClear front
  have after := WindowFieldParity.setup_through moved last last
  refine ⟨joinTapes divisionEndClear front last, ?_⟩
  rw [divisionEndTail, run_append, joined]
  exact after

theorem divisionReturn24 {s : State} (F : EntryFrame s) (a r : State) (u m : List Bool)
    (pair : Paired false F.x a r (StockRowVector.rows F.x p))
    (rel : OddRel P1Life.oddWord P1Life.oddWord r (run (cut eps 17) u s))
    (groupClear : Clear terminalGroupDiv) (endpointClear : Clear divisionEndpointQ1524) :
    ∃ (n : List Bool) (odd : State), Paired false F.x (run divisionReturnProgram m a) odd (StockRowVector.rows F.x p) ∧
      DivNCOut odd (run (cut eps 24) n s) := by
  let before := m.take (measurementCount (terminalGroupDiv ++ divisionEndpointQ1524))
  let mG := before.take (measurementCount terminalGroupDiv)
  let mE := before.drop (measurementCount terminalGroupDiv)
  let mT := m.drop (measurementCount (terminalGroupDiv ++ divisionEndpointQ1524))
  have group := pair.through terminalGroupDiv groupClear mG
  have endpoint := group.through divisionEndpointQ1524 endpointClear mE
  obtain ⟨t,pp⟩ := divisionEndTailPair F.x _ _ _ mT endpoint
  obtain ⟨outside,Y,vodd,vstd⟩ := divisionTerminalField F r u mG mE rel
  let u18 := joinTapes (cut eps 17) u mG
  let nt := joinTapes divisionEndpointStock mE t
  have out := divNCOut_run _ tail2123_notFieldR ⟨Y,outside,vodd,vstd⟩ t
  let odd := run (divisionEndClear ++ StairSchedule.paritySetup) t
    (run divisionEndpointQ1524 mE (run terminalGroupDiv mG r))
  refine ⟨joinTapes (cut eps 18) u18 nt,odd,?_,?_⟩
  · rw [divisionReturnProgram,run_append (terminalGroupDiv ++ divisionEndpointQ1524),run_append terminalGroupDiv]
    exact pp
  · rw [divisionCut24Suffix,joined,joined]
    exact out

theorem divisionHeadReached {o s : State} (F : EntryFrame s) (ag : AgreeOutsideR o s)
    (hR : regValue fieldR o.basis = P1Life.oddWord (F.Y/2)) (m : List Bool)
    (groupClear : Clear terminalGroupDiv) (endpointClear : Clear divisionEndpointQ1524) :
    ∃ (n : List Bool) (odd : State),
      Paired false F.x (pullState phaseHost (run divHeadQ1524 m o)) (pullState phaseHost odd) (StockRowVector.rows F.x p) ∧
      DivNCOut odd (run oldDivHead n s) := by
  let pre := m.take (measurementCount ((divisionThroughLateProgram ++ divisionParityBracket) ++ divisionReturnProgram))
  let post := m.drop (measurementCount ((divisionThroughLateProgram ++ divisionParityBracket) ++ divisionReturnProgram))
  let opening := pre.take (measurementCount (divisionThroughLateProgram ++ divisionParityBracket))
  let ret := pre.drop (measurementCount (divisionThroughLateProgram ++ divisionParityBracket))
  let early := opening.take (measurementCount divisionThroughLateProgram)
  let br := opening.drop (measurementCount divisionThroughLateProgram)
  obtain ⟨u15,r15,p15,rel15⟩ := actualDivisionPair15 F ag hR early
  obtain ⟨u17,r17,p17,rel17⟩ := actualDivisionBracket17 F _ r15 u15 br p15 rel15
  obtain ⟨u24,r24,p24,rel24⟩ := divisionReturn24 F _ r17 u17 ret p17 rel17 groupClear endpointClear
  have fin := p24.through ExteriorDivPieces.post ExteriorDivPieces.postFree post
  have old := divNCOut_run _ divPost_notFieldR rel24 post
  refine ⟨joinTapes (Stair44Kernel.divLead ++ Stair44Kernel.fieldD) u24 post,run ExteriorDivPieces.post post r24,?_,?_⟩
  · rw [divisionHeadExact,divisionHeadBody,run_append _ ExteriorDivPieces.post,run_append _ divisionReturnProgram,
      run_append divisionThroughLateProgram divisionParityBracket]
    exact pairPull phaseHost phaseHost.injective phaseFix fin
  · rw [oldDivHead,joined,stockDivideBefore F]
    exact old


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- DivisionOuter
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut



open WindowFieldView


open ExteriorPorts WindowMiddleContract


open WindowKernelReplay WindowStockHead
private theorem divisionWindowTail (x : Nat) (nz : 0 < x) (lt : x < p)
    (a ref : State) (P : Program) (m : List Bool)
    (pair : Paired false x (pullState phaseHost a) (pullState phaseHost ref) (StockRowVector.rows x p))
    (known : Endpoint false x 505 (pullState phaseHost ref)) :
    ∃ old, run (renameProgram phaseHost (walkFalse425ExtR 80 ++ P)) m a =
      run (renameProgram phaseHost (Stair44WalkRun.backward false 490 ++ P)) old ref := by
  let orig := WindowWalkCosts.backward false 80
  let suffix := m.drop (measurementCount (walkFalse425ExtR 80))
  have walk := W3_ContractsB2.walkFalse425ExtR_eq_backward 80 x nz lt (by decide)
    (pullState phaseHost a) (pullState phaseHost ref) pair known m
  obtain ⟨old, close⟩ := tailFalse 80 x nz lt (by decide) a ref P (joinTapes orig m suffix) pair known
  refine ⟨old, Eq.trans ?_ close⟩
  apply MappedCompressed.pullState_perm_injective phaseHost
  rw [run_rename _ phaseHost.injective, run_rename _ phaseHost.injective, joined, run_append, run_take]
  exact congrArg (run P suffix) walk

theorem divisionWholeWithClears (gc : Clear terminalGroupDiv) (ec : Clear divisionEndpointQ1524) :
    SqOddContract.EntryCorrectOddNC divisionQ1524 := by
  intro hn hl ho hf x Y hx0 hx s tOdd m input hg hs phase eq val
  let tStd := OddStockLockstep.stdOfOdd tOdd Y
  have hag := stdOfOdd_agree tOdd Y
  let FStd : EntryFrame tStd :=
    ⟨hn, hl, ho, hf, x, Y, hx0, hx, s, input, hg, hs, phase,
      fun q hq => (hag.2 q hq).symm.trans (eq q hq), stdOfOdd_val tOdd Y⟩

  obtain ⟨nOld, odd, v, Yh, hAgHead, hValOdd, hValOld⟩ := divisionHeadReached FStd hag val m gc ec
  have hEndOdd : Endpoint false x 505 (pullState phaseHost odd) := by
    obtain ⟨s0, enc, st, hpool⟩ := div_endpoint FStd nOld
    refine ⟨s0, enc, st, fun q hq => ?_⟩
    have hq_notR : phaseHost q ∉ OddStockLockstep.fieldR :=
      OddStockLockstep.fieldR_disjoint_pool (phaseHost q) (Stair44DivTerm.host_pool q (List.mem_toFinset.mp hq))
    rw [pullState_basis_tail]
    have hhp := hpool q hq
    rw [pullState_basis_tail] at hhp
    exact (hAgHead.2 (phaseHost q) hq_notR).trans hhp
  obtain ⟨post, htail⟩ := divisionWindowTail x hx0 hx
    (run divHeadQ1524 m tOdd) odd
    (renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base))
    (m.drop (measurementCount divHeadQ1524)) v hEndOdd
  have hdiv_eq : run divisionQ1524 m tOdd =
      run (renameProgram phaseHost (Stair44WalkRun.backward false 490 ++
        renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base)))
        post odd := by
    rw [divQ1524_head_split, run_append divHeadQ1524, run_take]
    exact htail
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
    (fun q hq => (hag.2 q hq).symm.trans (eq q hq)) (stdOfOdd_val tOdd Y)
  have h2 : 2 * Yh' = skywalkArithmeticResult true x Y := ZMod.val_injective _ (hRs.symm.trans old.2.1)
  have hY : Yh' = skywalkArithmeticResult true x Y / 2 := by
    rw [← h2, mul_div_cancel_left₀ _ (by decide : (2 : Fp) ≠ 0)]
  dsimp only
  refine ⟨hAg.1.trans old.1, ?_, fun q hq => (hAg.2 q hq).trans (old.2.2 q hq)⟩
  rw [hRo, hY]
  rfl


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- TerminalBankFast
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut



open WindowFieldView


open ExteriorPorts



open private ExteriorPorts.src_fix ExteriorPorts.miss from ECDSAAdd.Submission.Entrant.MainA

private theorem checkSites : ∀ (b : Bank) (i : Fin 16),
    16 ≤ sigK (siteAt b i) ∧ ¬ Placement5.workRegion (sigK (siteAt b i) - 16) ∧
      ¬ Placement5.holeRegion (sigK (siteAt b i) - 16) := by decide +kernel

theorem terminalBankPlacementDomain : ∀ (b : Bank) (i : Fin 16),
    16 ≤ OB5.sig 511 (siteAt b i) ∧ ¬ Placement5.workRegion (OB5.sig 511 (siteAt b i) - 16) ∧
      ¬ Placement5.holeRegion (OB5.sig 511 (siteAt b i) - 16) := by
  intro b i
  simpa only [sigK_eq] using checkSites b i


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- TerminalBankPreimage
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut



open WindowFieldView


open ExteriorPorts



open private ExteriorPorts.src_fix ExteriorPorts.miss from ECDSAAdd.Submission.Entrant.MainA

theorem inverseExtendedBank (k : Nat) (hi : k < 102) (b : Bank) (i : Fin 16) :
    (shifted (piExt k)).symm (OB5.sig 511 (siteAt b i)) = src k b i := by
  obtain ⟨h16,hw,hh⟩ := terminalBankPlacementDomain b i
  rw [ExteriorPorts.src_fix k hi b i h16 hw hh]
  generalize OB5.sig 511 (siteAt b i) = x at h16 hw hh ⊢
  apply (Equiv.symm_apply_eq (shifted (piExt k))).mpr
  have hx : x = base (x - 16) := by simp only [base, Wire] at *; omega
  rw [hx, shifted_base, piExt_outside k _ hi (fun h => h.elim hw hh)]

theorem latePacketBankFree (d : Bool) (k : Nat) (lo : 85 ≤ k) (hi : k < 102) :
    Clear (renameProgram (OB5.sig 511) (packetExt d 62 k)) := by
  intro q bank used
  obtain ⟨b,i,rfl⟩ := StockArchiveBanks.bank_rep q bank
  rw [renameProgram_support] at used
  obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp used
  rw [packetExt,renameProgram_support] at hv
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  have same : src k b i = w := by
    rw [←inverseExtendedBank k hi b i, ←eq, OB5.sig_invol 511 (by decide), Equiv.symm_apply_apply]
  apply ExteriorPorts.miss k (List.mem_range'_1.mpr (by omega)) b i
  rw [same]
  exact StairArchiveInactive.cover_read k (W3_ContractsB1.basePacketExt_wires_sub_readSites d 62 (Or.inr (by decide)) k hi hw)



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- TerminalGroupBanks
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut



open WindowFieldView


open ExteriorPorts



open private ExteriorPorts.src_fix ExteriorPorts.miss from ECDSAAdd.Submission.Entrant.MainA

theorem terminalGroupBanks (d : Bool) : Clear (liftF (hostedGroupExt [] d 62 100 2)) := by
  have baseClear : Clear (renameProgram (OB5.sig 511) (groupsExt d 62 100 2)) := by
    have p0 := latePacketBankFree d 100 (by decide) (by decide)
    have p1 := latePacketBankFree d 101 (by decide) (by decide)
    intro q inBank used
    rw [_root_.ECDSAAdd.Entrant.W3_ContractsB3.lastGroup_parts] at used
    cases d <;> simp only [Bool.false_eq_true, if_false, if_true, Six505.rename_append, wires_append, Finset.mem_union] at used
    · exact used.elim (p1 q inBank) (p0 q inBank)
    · exact used.elim (p0 q inBank) (p1 q inBank)
  have shape : hostedGroupExt [] d 62 100 2 = renameProgram (OB5.sig 511) (groupsExt d 62 100 2) := by
    have empty : exclusiveRoles62.drop 62 = [] := by decide +kernel
    simp [hostedGroupExt,empty,StairLoan.rebindMany,placedGroupsExt]
  have liftClear (P : Program) (c : Clear P) : Clear (liftF P) := by
    rw [show liftF P = renameProgram fieldEquiv P from ExteriorPorts.placedShape P]
    exact ExteriorPorts.fieldMapped c
  rw [shape]
  exact liftClear _ baseClear



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- TerminalEndpointBanks
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut



open WindowFieldView


open ExteriorPorts
open W3_ContractsA W3_Roles
private theorem divEndpointFree : Clear (renameProgram (OB5.sig 511) endPacket760DivOddLoanExt) := by
  let sw760B (w : Wire) : Wire := StairPlaceFast.swB (base 760) (base 717) w
  let sw719B (w : Wire) : Wire := StairPlaceFast.swB (base 719) (base 510) w
  let shPi0B (q : Wire) : Wire := if q < 16 then q else piExt0B (q - 16) + 16
  have hsw_eq : ∀ (a b w : Wire), Equiv.swap a b w = StairPlaceFast.swB a b w := fun a b w => by
    rw [StairPlaceFast.swap_eq_sw, StairPlaceFast.swB_eq]
  have hshPi0 : ∀ q, shifted piExt0 q = shPi0B q := fun q => by
    change shiftedFn piExt0 q = shPi0B q
    unfold shiftedFn; dsimp only [shPi0B]
    split_ifs
    · rfl
    · rw [piExt0_eqB]
  let checkPost (z : Wire) : Bool :=
    free (sigK (sw760B (shPi0B z)))
  let checkD (z : Wire) : Bool := checkPost (sw719B z)
  have hbase_lw : checkPost (base 510) = true ∧ checkPost (base 2409) = true ∧ checkD (base 512) = true := by
    decide +kernel
  have hlw_ok : ∀ (P : Program), (∀ z ∈ wires P, checkD z = true) →
      Clear (renameProgram (OB5.sig 511)
        (renameProgram (Equiv.swap (base 760) (base 717))
          (renameProgram (shifted piExt0) (ControlLoan1589.loanWindow (base 510) (base 2409) (base 719) P)))) := by
    intro P hP q bank hq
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
    rw [hsw_eq, hshPi0, ←sigK_eq] at bank
    obtain ⟨b,i,eq⟩ := StockArchiveBanks.bank_rep _ bank
    unfold checkPost at hchk
    rw [←eq, occupied] at hchk
    contradiction
  let r62Mask : Nat :=
    12320783580498070283561958468381062552918870554167045028392529483174266531747293311920256014549149465853647653700220861536899153206091417495344235542970659714414033805191464466177961888384230997417960026204546516729848082321948392030208
  let h62Mask : Nat :=
    20483336071938366068146498930232290525519878963381830227844366977225572133192325358877631048771436359513597407862106925459269602817031539223097295040344377999708954949878453677858164590619559668798808814519899085105589996042302968149862933645331404638742909759447358299280560654699383017013215230423558771535487639914061060937308262579305396233552536415204506061321360625768571856932089593821364835602289067363008023690104034476378812697473666855070311762430173676759954097301378753913409367183611270477472745310888855183673130116120258024759095518970937900866991829465655242954085044699535623057557341703839032816679826171579138253329344753565696
  have hr62M_eq : r62Mask = StairLoan.maskOf retiredRoles62 := by decide +kernel
  have hh62M_eq : h62Mask = StairLoan.maskOf rHosts62 := by decide +kernel
  let mD : Nat :=
    9948084948989955582843722883607641090480252720987142242163750049706807209497689280320546663344117780131745302799624798041197134246580556961094370316728794274241101153553893059681134495999180914826300769666089698345151627519088466253497863125632237890388592272336207819050539275737233397052898885834914920331985832218099262302212390329121439924539117489424610028330260663966084116032413208206745202850661962064083409419424137385390239101326045104496910052423419539685948885603986897535327933534017484157454326452067859803734565257904002986986562055072433175267562081705156427804480952345985851553131560364919263616421002432253098471507609826888907198708603443746224532712352087110413716608792038154846856341706010453074213689360384
  have hmD_eq : mD = StairLoan.maskOf (half760Env.filter (fun z => mD.testBit z)) := by decide +kernel
  have hmD_ok : half760Env.all (fun z =>
      !(mD.testBit z) || (!(h62Mask.testBit z) && (r62Mask.testBit z || checkD z))) = true := by decide +kernel
  have hD_chk :
      DecoderBiasReuse.fixedLayout.wires.all checkD = true ∧
      allSites (fun z => mD.testBit z) OddFullPass.CompareDecoderOdd.window760Odd0 = true ∧
      rHosts62.all checkD = true := by
    decide +kernel
  have hmD_sound : ∀ z : Wire, mD.testBit z = true →
      (!(h62Mask.testBit z) && (r62Mask.testBit z || checkD z)) = true := by
    intro z hz
    have hmem : z ∈ half760Env := (List.mem_filter.mp (StairLoan.mem_of_maskOf (hmD_eq ▸ hz))).1
    have h0 := List.all_eq_true.mp hmD_ok z hmem
    rw [hz] at h0; simpa using h0
  have hD_pre : ∀ z ∈ wires (OddFullPass.CompareDecoderOdd.k5PreOdd ++ OddFullPass.CompareDecoderOdd.k5SufOdd),
      checkD z = true := by
    intro z hz
    have hz' : z ∈ wires OddFullPass.CompareDecoderOdd.cellDecoderOddLoan := by
      rw [OddFullPass.CompareDecoderOdd.cellDecoderOddLoan_k5]
      simp only [wires_append, Finset.mem_union] at hz ⊢
      tauto
    have hf := List.mem_toFinset.mp (CompareDecoder.support
      (CompareDecoder.BoundaryLoan.Inclusion.cellDecoderLoan_sub
        (OddFullPass.CompareDecoderOdd.cellDecoderOddLoan_sub_loan hz')))
    exact List.all_eq_true.mp hD_chk.1 z hf
  apply hlw_ok
  intro z hz
  rw [wires_append, Finset.mem_union] at hz
  rcases hz with hz | hpad
  · have hz' : z ∈ wires cellDecoderOddLoanExt := by
      rw [LaneI.mem_wires_iff] at hz ⊢
      obtain ⟨ins, hins, hzi⟩ := hz
      exact ⟨ins, (List.eraseIdx_sublist _ _).subset hins, hzi⟩
    unfold cellDecoderOddLoanExt at hz'
    simp only [wires_append, Finset.mem_union] at hz'
    rcases hz' with (hpre | hwin) | hsuf
    · exact hD_pre z (by rw [wires_append, Finset.mem_union]; exact Or.inl hpre)
    · have hhf : ∀ h ∈ rHosts62, h ∉ wires OddFullPass.CompareDecoderOdd.window760Odd0 := by
        intro h hh hmem
        have h0 := (Bool.and_eq_true _ _).mp (hmD_sound h (allSites_sound hD_chk.2.1 h hmem))
        have hb : h62Mask.testBit h = true := hh62M_eq.symm ▸ (StairLoan.testBit_maskOf _ _).trans (decide_eq_true hh)
        rw [hb] at h0; exact Bool.false_ne_true h0.1
      have hrf := StairLoan.rebindMany_roles_free retiredRoles62 rHosts62
        OddFullPass.CompareDecoderOdd.window760Odd0 rHosts62_length.symm rHosts62_nodup hhf
      have hsub := StairLoanSupport.rebindMany_support_loose retiredRoles62 rHosts62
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

theorem divisionEndpointBanks : Clear divisionEndpointQ1524 := by
  change Clear (liftF _)
  rw [show liftF (renameProgram (OB5.sig 511) endPacket760DivOddLoanExt ++ HalfFieldOB5.copyN) = _ from ExteriorPorts.placedShape _]
  exact ExteriorPorts.fieldMapped (both divEndpointFree WindowExteriorFixed.copy)



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- ActualDivisionKernel
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut



open WindowFieldView


open ExteriorPorts WindowMiddleContract


open WindowKernelReplay WindowStockHead
theorem actualDivisionKernel : SqOddContract.EntryCorrectOddNC divisionQ1524 :=
  divisionWholeWithClears (terminalGroupBanks true) divisionEndpointBanks


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- MultiplicationPacked425Bytes
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic MappedCompressed Secp256k1
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney ExteriorPorts
open W3_ContractsB3a

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

attribute [local irreducible] run measurementCount

def multiplicationPacked425 (m : List Bool) (raw : State) : State :=
  run (Shadow20.MergeCut.forward true ++ WindowWalkCosts.firstPackTail) m
    (pullState (OB5.sig 44) raw)

/-- Packing keeps the integer-walk archive pair on the same row vector. -/
theorem multiplicationPacked425Pair (x : Nat) (good : WideReference.Bounds x p)
    (raw : State) (stage : Rolling1588.Integer.Stage base true x p 45 raw.basis)
    (norm : StockWalkWindow.NewNormalized true x) (m : List Bool) :
    Paired true x (multiplicationPacked425 m raw)
      (run WindowWalkCosts.firstPackTail (m.drop (measurementCount (Shadow20.MergeCut.forward true)))
        (run (Rolling1588TickGap.forward true 45 380 ++ WindowWalkCosts.firstPackHead) []
          (pullState (OB5.sig 44) raw)))
      (StockRowVector.rows x p) := by
  rw [multiplicationPacked425, run_append (Shadow20.MergeCut.forward true)]
  have pair := StockWalkWindow.windowTrue x good raw stage
    (m.take (measurementCount (Shadow20.MergeCut.forward true))) [] norm
  have appendZero : StockWalkPrefix.forwardEnd true 0 = Shadow20.MergeCut.forward true := by
    change Shadow20.MergeCut.forward true ++ [] = _
    exact List.append_nil _
  rw [appendZero] at pair
  exact pair.through WindowWalkCosts.firstPackTail firstPackTail_free _

attribute [local irreducible] multiplicationPacked425

private def multiplicationPhasePerm : Equiv.Perm Wire :=
  fieldEquiv.trans Rolling1588Lifetime.phaseHost

theorem multiplicationPhaseKeepsBanks : ExteriorPorts.Fixed StairPhysicalLayout.phaseRelabel := by
  intro b i
  change Rolling1588Lifetime.phaseHost (fieldEquiv (siteAt b i)) = siteAt b i
  rw [fieldFix b i]
  exact phaseFix b i

theorem multiplicationPacked425FitsFromPair (x : Nat) (rows : Bank → Nat) (a r : State)
    (pair : Paired true x a r rows) :
    Fits (fieldRows rows) (initialCode true)
      (pullState StairPhysicalLayout.phaseRelabel a) (pullState StairPhysicalLayout.phaseRelabel r) := by
  change Fits (fieldRows rows) (initialCode true)
    (pullState multiplicationPhasePerm a) (pullState multiplicationPhasePerm r)
  exact ExteriorPorts.fitsPull multiplicationPhasePerm multiplicationPhasePerm.injective
    multiplicationPhaseKeepsBanks (ExteriorPorts.fits pair)

private theorem multiplicationHighBank (j : Nat) (hj : j ∈ ({80, 83} : Finset Nat)) :
    j ∈ bankIds := by
  rw [bankIds_split]
  exact Finset.mem_union_right _ hj

/-- Both high banks of the canonical packed witness have all sixteen opening bits. -/
theorem multiplicationPacked425HighBytes (x : Nat) (good : WideReference.Bounds x p)
    (raw : State) (stage : Rolling1588.Integer.Stage base true x p 45 raw.basis)
    (norm : StockWalkWindow.NewNormalized true x) (m : List Bool) :
    ∀ j ∈ ({80, 83} : Finset Nat),
      byteFrame j (fieldRows (StockRowVector.rows x p) j) (initialCode true j)
        (pullState StairPhysicalLayout.phaseRelabel (multiplicationPacked425 m raw)) := by
  have pair := multiplicationPacked425Pair x good raw stage norm m
  have fit := multiplicationPacked425FitsFromPair x _ _ _ pair
  exact fun j hj => fit.bytes j (multiplicationHighBank j hj)






end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- MultiplicationCut79High
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic MappedCompressed Secp256k1
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney ExteriorPorts
open W3_ContractsB3a

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

attribute [local irreducible] run multiplicationPacked425

private theorem multiplicationHighOutputCode (j : Nat) (hj : j ∈ ({80, 83} : Finset Nat)) :
    initialCode true j = StairArchiveRelease.outputCols (StairArchiveNativeCut.leave true) := by
  have bank : j ∈ bankIds := by
    rw [bankIds_split]
    exact Finset.mem_union_right _ hj
  exact (midCode78_eq_at_8083 j hj).1.symm.trans
    ((midCode78_bank_eq j bank).trans (midCode78_eq_at_8083 j hj).2)

/-- Both high-bank frames use the actual cut-79 output code. -/
theorem multiplicationCut79HighBytes (x : Nat) (good : WideReference.Bounds x p)
    (raw : State) (stage : Rolling1588.Integer.Stage base true x p 45 raw.basis)
    (norm : StockWalkWindow.NewNormalized true x) (m : List Bool) :
    ∀ j ∈ ({80, 83} : Finset Nat),
      byteFrame j (fieldRows (StockRowVector.rows x p) j)
        (StairArchiveRelease.outputCols (StairArchiveNativeCut.leave true))
        (pullState StairPhysicalLayout.phaseRelabel (multiplicationPacked425 m raw)) := by
  intro j hj
  rw [← multiplicationHighOutputCode j hj]
  exact multiplicationPacked425HighBytes x good raw stage norm m j hj



end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- MultiplicationStockJoin
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairPhysicalLayout StairOuterPlacement
open StairPacket WindowFieldView WindowFieldJourney OddStockLockstep W3_ContractsB3a

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
attribute [local irreducible] run wires measurementCount renameProgram cut

/-- The actual multiplication cut 22 appends the stock reverse group, with loan depth zero. -/
theorem multiplicationStockCut22 (k : Nat) :
    cut (xps k) 22 = cut (xps k) 21 ++ grpFL StairConcrete.bestLoans 0 1 84 := by
  rw [cut_succ (xps k) 21 (xL k 21 (by decide)), x21_L]

/-- The actual multiplication cut 23 appends the stock unprefix. -/
theorem multiplicationStockCut23 (k : Nat) :
    cut (xps k) 23 = cut (xps k) 22 ++ StairSchedule.fieldRename FourScratchWindow.unprefix := by
  rw [cut_succ (xps k) 22 (xL k 22 (by decide)), x22_L]

/-- Reverse packets 84 through 1 match the actual cut 21 to 22 on the same tape. -/
theorem multiplicationStockGroup84 (k : Nat) {s : State} (F : ExitFrame k s)
    (r : State) (u21 m : List Bool)
    (rel : OddRel P1Life.oddWord P1Life.oddWord r (run (cut (xps k) 21) u21 s)) :
    OddRel P1Life.oddWord P1Life.oddWord (run (liftF (WindowFieldCosts.ogroup false 1 84)) m r)
      (run (cut (xps k) 22) (joinTapes (cut (xps k) 21) u21 m) s) := by
  obtain ⟨⟨record, frame, agree⟩, loan⟩ := exitCut21_pin_loan k F u21
  have groupShape : grpFL StairConcrete.bestLoans 0 1 84 =
      liftF (renameProgram (OB5.sig 511) (StairGroups.groups false 0 1 84)) := rfl
  have cleanIn : ∀ q ∈ (StairSchedule.exclusiveRoles ++ hostPlan.group false 0 1 84).map lowMap,
      (run (cut (xps k) 21) u21 s).basis q = false := by
    intro q hq
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
    rw [hp_group false 0 1 84 (by decide)] at hw
    rw [lowMap_eq_fieldPlace]
    exact loan w hw
  have cleanOut : ∀ q ∈ StairSchedule.exclusiveRoles.map lowMap,
      (run (liftF (renameProgram (OB5.sig 511) (StairGroups.groups false 0 1 84))) m
        (run (cut (xps k) 21) u21 s)).basis q = false := by
    intro q hq
    exact cleanCut_after (exitGroupsRolesAfter_xps k 21 0 1 84 (by simp))
      ((multiplicationStockCut22 k).trans (congrArg (cut (xps k) 21 ++ ·) groupShape))
      s ⟨F⟩ u21 m q (by simpa only [List.drop_zero] using hq)
  have placed : liftF (WindowFieldCosts.ogroup false 1 84) =
      renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup false 1 84) :=
    ExteriorPorts.placedShape _
  rw [multiplicationStockCut22, WindowFieldJourney.joined, groupShape, placed]
  exact odd_ogroup84_step false F.x r _ record m rel frame agree cleanIn cleanOut

/-- The same physical unprefix preserves the odd-word relation up to the actual first packet. -/
theorem multiplicationStockUnprefix (k : Nat) (s r : State) (u22 m : List Bool)
    (rel : OddRel P1Life.oddWord P1Life.oddWord r (run (cut (xps k) 22) u22 s)) :
    OddRel P1Life.oddWord P1Life.oddWord (run (StairSchedule.fieldRename FourScratchWindow.unprefix) m r)
      (run (cut (xps k) 23) (joinTapes (cut (xps k) 22) u22 m) s) := by
  rw [multiplicationStockCut23, WindowFieldJourney.joined]
  exact oddRel_disjoint _ (disjoint_ryWires_fieldRename unprefix_notRY) rel m






end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- MultiplicationRecord
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open private OddStockLockstep.mul_cut23_frame OddStockLockstep.exitFirstBefore_xps
  OddStockLockstep.exitFirstRolesAfter_xps from ECDSAAdd.Submission.Entrant.MainA

theorem multiplicationFirstRecordedFits (k : Nat) {s : State} (F : ExitFrame k s)
    (a w : State) (u23 mFp : List Bool) (rows : Nat → Nat) (code : Nat → CodecBitSliceVerify.Cols)
    (fit : Fits78 rows code (pullIn a) (pullIn w))
    (rel : OddRel P1Life.oddWord P1Life.oddWord w (run (cut (xps k) 23) u23 s)) :
    Fits78 rows code
      (pullIn (run (StairSchedule.fieldRename (firstPacketQ1524 false)) mFp a))
      (pullIn (run (StairSchedule.fieldRename
        (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf false)) mFp w)) := by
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
  exact firstPacketQ1524_fits false true origin ctx en F.x F.x_lt tr P23.1 P23.2 hz23 a w
    (run (cut (xps k) 23) u23 s) s23 mFp rows code fit rel.1 hfr23 hpb_fp
    (rel.2.1 _ hb23_vals.1) (rel.2.2 _ hb23_vals.2) hcleanIn23 hcleanOut23


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- MultiplicationEarlyJoin
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairPhysicalLayout StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldView WindowFieldJourney OddStockLockstep
open W3_Roles W3_Walk395 W3_Assembly W3_ContractsB3a

open private OddStockLockstep.odd_cut_tagReady OddStockLockstep.odd_cut_signReady
  OddStockLockstep.sign_cut_sites_off WindowFieldView.signHost_outside_banks
  WindowFieldView.p0_in_tag from ECDSAAdd.Submission.Entrant.MainA
open private WindowFieldView.tagData_avoids_opk from ECDSAAdd.Submission.Entrant.MainM0
open private ECDSAAdd.Entrant.W3_ContractsB3a.bankIdsList
  ECDSAAdd.Entrant.W3_ContractsB3a.mem_bankIdsList
  ECDSAAdd.Entrant.W3_ContractsB3a.omit18Base_zeroReg
  from ECDSAAdd.Submission.Entrant.Wave3Initial

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
attribute [local irreducible] run wires measurementCount renameProgram cut

private theorem multiplicationRecordedPrefixFive (x : Nat) (r b record : State)
    (rel : OddRel P1Life.oddWord P1Life.oddWord r b)
    (agree : AgreeOutside (Δv 87) b record) (win : StairField2V3Win.WinT x record) :
    WindowFieldCosts.prefixParityValue (regValue WindowFieldCosts.p0Sites (pullIn r).basis) =
      TraceParity5.xorRange 5 (TraceParity5.rawS x) := by
  have same (q : Wire) (hq : q ∈ WindowFieldCosts.p0Sites) :
      (pullIn r).basis q = (pullIn record).basis q := by
    obtain ⟨notRY, notFuture⟩ := OddStockLockstep.sign_cut_sites_off q (List.mem_append_right _ hq)
    refine ((pullIn_agreeRY rel.1).2 q notRY).trans ?_
    apply agree.2
    intro hit
    simp only [Δv, List.mem_toFinset, List.mem_map] at hit
    obtain ⟨w, hw, eq⟩ := hit
    have sameWire : w = q := by
      have eqInv := congrArg fieldPlaceInv eq
      rwa [inv_fieldPlace, inv_fieldPlace] at eqInv
    exact notFuture (sameWire ▸ hw)
  obtain ⟨s1, c0, origin, X, Y, st, clean, canonical, ctx, tr, frame, agreeTape, payload⟩ := win
  have bits : regValue WindowFieldCosts.p0Sites (pullIn r).basis =
      regValue WindowFieldCosts.p0Sites (run FourScratchWindow.prefixProgram [] s1).basis := by
    apply regValue_congr
    intro q hq
    have agreement := same q hq
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
    exact agreement.trans (payload ⟨i.val + 1, by omega⟩ (Nat.succ_ne_zero _))
  rw [bits, WindowFieldCosts.prefixParityValue_correct s1 clean canonical]
  have first := StairField2V3LastRecXPar.cut_packet c0 origin ctx X Y st frame x tr 0 (by decide)
  simp only [Nat.mul_zero, Nat.zero_add] at first
  refine Eq.trans ?_ first
  apply TraceParity5.xorRange_congr
  intro i hi
  exact (agreeTape ⟨i, hi⟩).symm

/-- Recover the odd packet cut and its seven-bit tag from the actual multiplication cut 21. -/
theorem multiplicationStockCut21Ready (k : Nat) {s : State} (F : ExitFrame k s)
    (r : State) (u21 : List Bool)
    (rel : OddRel P1Life.oddWord P1Life.oddWord r (run (cut (xps k) 21) u21 s)) :
    ∃ origin : BasisState, FrontierReplay1591.Context origin ∧ origin (base 2400) = true ∧
      TraceOK F.x origin ∧ OCutExt 85 origin (pullIn r) ∧
      regValue WindowFieldCosts.p0Sites (pullIn r).basis ∈ TagPack1542.used7 ∧
      SignReady (pullIn r) ∧
      WindowFieldCosts.prefixParityValue (regValue WindowFieldCosts.p0Sites (pullIn r).basis) =
        TraceParity5.xorRange 5 (TraceParity5.rawS F.x) := by
  obtain ⟨⟨record, frame, agree, cv, win⟩, loan⟩ := exitCut21_pin_loan_full k F u21
  obtain ⟨origin, ctx, en, tr, oddCut, _⟩ :=
    odd_cut_ocutExt 85 (by decide) (by decide) F.x r _ record rel frame agree loan
  have tag := OddStockLockstep.odd_cut_tagReady F.x F.x_pos F.x_lt r _ record rel agree cv win
  have sign := OddStockLockstep.odd_cut_signReady F.x 85 r _ record rel frame agree cv win
  exact ⟨origin, ctx, en, tr, oddCut, tag.2, sign, multiplicationRecordedPrefixFive F.x r _ record rel agree win⟩

/-- The retained inverse integer walk between the two hosted multiplication groups. -/
def multiplicationWalk425To395 : Program :=
  renameProgram (rowSwapPerm 87) (StairPhysicalPrimitives.unpack 87) ++ move87To117 ++
    renameProgram phiSeg117 core395To425R ++ pack117Full

theorem multiplicationEarlyProgram :
    liftF (cutRow395Mul row395PacketsMul ++ group78SignExt false) =
      (liftF row395PacketsMul ++ liftF multiplicationWalk425To395) ++ liftF (group78SignExt false) := by
  have split : cutRow395Mul row395PacketsMul = row395PacketsMul ++ multiplicationWalk425To395 := by
    simp only [cutRow395Mul, multiplicationWalk425To395, List.append_assoc]
  rw [split, StairField13V3Clean.liftF_append, StairField13V3Clean.liftF_append]

/-- The new packed data and hosts supplied by the physical reverse walk. -/
structure Multiplication395Raw (x : Nat) (before after : State) : Prop where
  phase : after.phase = before.phase
  outside : ∀ q, q ∉ diff395 → after.basis q = before.basis q
  hosts : ∀ q ∈ hosts1524 117 false, q ∈ diff395 → after.basis q = false
  sign : after.basis WindowFieldCosts.signHost = StairBridgeDomain.realSign x ECDSAAdd.p 395

private theorem multiplicationLoansOutsideBanks (q : Wire)
    (loan : q ∈ exclusiveRoles62 ++ StairPhysicalLayout.hosts 87) : q ∉ allBanks := by
  have clear : (exclusiveRoles62 ++ StairPhysicalLayout.hosts 87).all (fun w =>
      !(StairLoan.maskOf (ECDSAAdd.Entrant.W3_ContractsB3a.bankIdsList.flatMap fun j =>
        (List.range 16).map (StairArchiveRelease.fieldPort j))).testBit w) = true := by
    decide +kernel
  intro member
  rw [allBanks, Finset.mem_biUnion] at member
  obtain ⟨j, hj, hBank⟩ := member
  rw [WindowFieldMask.bank, Finset.mem_image] at hBank
  obtain ⟨i, hi, rfl⟩ := hBank
  have atPort : StairArchiveRelease.fieldPort j i ∈
      ECDSAAdd.Entrant.W3_ContractsB3a.bankIdsList.flatMap (fun b => (List.range 16).map (StairArchiveRelease.fieldPort b)) :=
    List.mem_flatMap.mpr ⟨j, ECDSAAdd.Entrant.W3_ContractsB3a.mem_bankIdsList hj, List.mem_map.mpr ⟨i, List.mem_range.mpr (Finset.mem_range.mp hi), rfl⟩⟩
  have absent := (Bool.not_eq_true' _).mp (List.all_eq_true.mp clear _ loan)
  rw [StairLoan.testBit_maskOf] at absent
  exact (of_decide_eq_false absent) atPort

private theorem multiplicationFits78AfterWalk {x : Nat} {rows : Nat → Nat} {a a395 r : State}
    {origin : BasisState} (fit : Fits rows (midCode78 false) a r) (cut79 : OCutExt 79 origin r)
    (raw : Multiplication395Raw x a a395) : Fits78 rows (midCode78 false) a395 r := by
  refine ⟨raw.phase.trans fit.phase, ?_, ?_, ?_, ?_⟩
  · intro q low diff
    apply (raw.outside q diff).trans
    apply fit.outside
    rw [allBanks_split]
    intro member
    rcases Finset.mem_union.mp member with h | h
    · exact low h
    · exact diff (Finset.mem_of_mem_erase (banks8083_sub_diff395NoSign h))
  · intro j hj i hi
    have member : StairArchiveRelease.fieldPort j i ∈ banks78Wires :=
      Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
    exact (raw.outside _ (banks78_disjoint_diff395 _ member)).trans
      (fit.bytes j (Finset.mem_filter.mp hj).1 i hi)
  · intro q hq
    rcases hosts117_split_hosts87_diff395 q hq with shared | moved
    · exact (raw.outside q (hosts87_disjoint_diff395 q shared)).trans
        ((fit.outside q (multiplicationLoansOutsideBanks q (List.mem_append_right _ shared))).trans (cut79.hosts87 q shared))
    · exact raw.hosts q hq (Finset.mem_of_mem_erase moved)
  · intro q hq
    have unchanged : q ∉ diff395 := fun diff => (diff395_disjoint_core78 q diff).2.2.2.1 hq
    refine (raw.outside q unchanged).trans
      ((fit.outside q (multiplicationLoansOutsideBanks q (List.mem_append_left _ hq))).trans ?_)
    rcases List.mem_append.mp (show q ∈ StairSchedule.exclusiveRoles ++ omit18Base from hq) with old | extra
    · exact cut79.excl44 q old
    · obtain ⟨u, hu, rfl⟩ := ECDSAAdd.Entrant.W3_ContractsB3a.omit18Base_zeroReg q extra
      exact cut79.zeroReg u hu

private theorem multiplicationP0OutsideBanks (q : Wire) (hq : q ∈ WindowFieldCosts.p0Sites) :
    q ∉ allBanks := tagSites_disjoint_allBanks q (WindowFieldView.p0_in_tag q hq)

private theorem multiplicationRow84Sign (x : Nat) (rows : Nat → Nat)
    (rb : ∀ j ∈ bankIds, rows j < 63145)
    (history : ∀ j ∈ bankIds, ArchiveStockRows.Chronology (5 * j - 5) x ECDSAAdd.p (rows j))
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin) (tr : TraceOK x origin)
    (a r : State) (fit : Fits rows (initialCode false) a r)
    (cut85 : OCut 85 origin r) (ready : SignReady r) :
    a.basis WindowFieldCosts.signHost = signDatumPay 84 a := by
  have payload := fits_signPayUpTo_parity 84 (by decide) rows (initialCode false) (fun _ => false) a r fit
    (fun j _ => WindowFieldView.initial_signCode false j) (by
      intro j hj
      have hjHi := (List.mem_range'_1.mp (WindowFieldMask.geometry hj).2).2
      have code : WindowFieldView.boundaryCols j 85 = StairArchiveNativeCut.canonical false false := by
        simp [WindowFieldView.boundaryCols, show ¬85 ≤ j by omega, show ¬85 ≤ j + 1 by omega]
      rw [← code]
      exact WindowFieldView.osee j 85 x (rows j) hj (rb j hj) origin ctx tr (history j hj) r cut85)
  have p0 : regValue WindowFieldCosts.p0Sites a.basis = regValue WindowFieldCosts.p0Sites r.basis :=
    regValue_congr _ _ _ (fun q hq => fit.outside q (multiplicationP0OutsideBanks q hq))
  have payShape : signPayUpTo 84 = WindowFieldCosts.signPayload := divisionRow79Sign_shape
  have sign := fit.outside WindowFieldCosts.signHost WindowFieldView.signHost_outside_banks
  change r.basis WindowFieldCosts.signHost = (TraceParity5.parity (WindowFieldCosts.signPayload.map r.basis) ^^
    WindowFieldCosts.prefixParityValue (regValue WindowFieldCosts.p0Sites r.basis)) at ready
  unfold signDatumPay
  rw [sign, payload, p0, payShape]
  exact ready

private theorem multiplicationRow79P0Outside (q : Wire) (hq : q ∈ WindowFieldCosts.p0Sites) :
    q ∉ wires (WindowFieldCosts.ogroup false 79 6) := by
  have table : WindowFieldCosts.p0Sites.all
      (fun w => ((List.range' 7 7).map WindowFieldCosts.tagPort).contains w) = true := by decide +kernel
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp table q hq))
  have tagHi : i < 86 := by have h := (List.mem_range'_1.mp hi).2; omega
  have avoid : ∀ n j : Nat, 79 ≤ j → j + n ≤ 85 →
      WindowFieldCosts.tagPort i ∉ wires (PacketSequence.program false (WindowFieldCosts.opk false) j n) := by
    intro n
    induction n with
    | zero => intro j _ _; simp [PacketSequence.program, wires]
    | succ n ih =>
      intro j lo endAt h
      simp only [PacketSequence.program, Bool.false_eq_true, if_false, wires_append, Finset.mem_union] at h
      rcases h with tail | head
      · exact ih (j + 1) (by omega) (by omega) tail
      · exact WindowFieldView.tagData_avoids_opk false i tagHi j (by omega) (by omega) head
  exact avoid 6 79 (by decide) (by decide)

private theorem multiplicationRow79P0 (r : State) (m : List Bool) :
    regValue WindowFieldCosts.p0Sites (run (WindowFieldCosts.ogroup false 79 6) m r).basis =
      regValue WindowFieldCosts.p0Sites r.basis :=
  regValue_congr _ _ _ (fun q hq => run_preserves_outside _ m r q (multiplicationRow79P0Outside q hq))

private theorem multiplicationRealSign395 (x : Nat) :
    StairBridgeDomain.realSign x ECDSAAdd.p 395 = TraceParity5.xorRange 395 (TraceParity5.rawS x) := by
  let rails := SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int)
  have telescope := TraceParity5.trace_telescope 395 false false (SkywalkNat.init x ECDSAAdd.p)
    (by norm_num [SkywalkNat.init, ECDSAAdd.p]) (by norm_num [SkywalkNat.init, ECDSAAdd.p])
  change TraceParity5.swapParity (SkywalkTrace.trace 395 rails) =
    (TraceParity5.smallSign rails ^^ TraceParity5.smallSign (SkywalkTrace.next^[395] rails)) at telescope
  have initial : TraceParity5.smallSign rails = false := by
    rw [show rails = SkywalkRails.encode false false (x : Int) (ECDSAAdd.p : Int) from rfl,
      TraceParity5.smallSign_encode]
    simp [SkywalkRails.signed, SkywalkRails.neg]
  have current : TraceParity5.smallSign (SkywalkTrace.next^[395] rails) =
      StairBridgeDomain.realSign x ECDSAAdd.p 395 := by
    change TraceParity5.smallSign (SkywalkTrace.next^[395] rails) =
      StairBridgeDomain.checkpointSign (SkywalkTrace.next^[395] rails)
    generalize (SkywalkTrace.next^[395] rails) = st
    unfold TraceParity5.smallSign StairBridgeDomain.checkpointSign
    split <;> simp_all
  rw [initial, Bool.false_xor, current] at telescope
  have indexed := TraceParity5.swapParity_index (SkywalkTrace.trace 395 rails) (false, false)
  rw [SkywalkTrace.trace_length] at indexed
  refine telescope.symm.trans (indexed.symm.trans ?_)
  apply TraceParity5.xorRange_congr
  intro i hi
  change ((SkywalkTrace.trace 395 rails).getD i (false, false)).2 =
    ((SkywalkTrace.trace 512 rails).getD i (false, false)).2
  rw [SkywalkTrace.trace_getD_code 395 rails i hi, SkywalkTrace.trace_getD_code 512 rails i (by omega)]

private theorem multiplicationGroup78Sign (x : Nat) (rows : Nat → Nat)
    (rb : ∀ j ∈ bankIds, rows j < 63145)
    (history : ∀ j ∈ bankIds, ArchiveStockRows.Chronology (5 * j - 5) x ECDSAAdd.p (rows j))
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin) (tr : TraceOK x origin)
    (a r : State) (fit : Fits78 rows (midCode78 false) a r) (cut79 : OCut 79 origin r)
    (sign : a.basis WindowFieldCosts.signHost = StairBridgeDomain.realSign x ECDSAAdd.p 395)
    (prefixBits : WindowFieldCosts.prefixParityValue (regValue WindowFieldCosts.p0Sites r.basis) =
      TraceParity5.xorRange 5 (TraceParity5.rawS x)) :
    a.basis WindowFieldCosts.signHost = signDatumPay 78 a := by
  have p0 : regValue WindowFieldCosts.p0Sites a.basis = regValue WindowFieldCosts.p0Sites r.basis := by
    apply regValue_congr
    intro q hq
    apply fit.outside q _ (fun diff => (diff395_disjoint_core78 q diff).2.1 hq)
    intro low
    apply multiplicationP0OutsideBanks q hq
    rw [allBanks_split]
    exact Finset.mem_union_left _ low
  have payload : TraceParity5.parity ((signPayUpTo 78).map a.basis) =
      TraceParity5.parity ((signPayUpTo 78).map r.basis) := by
    apply fits_signPayUpTo78_parity rows (midCode78 false) (fun _ => false) a r
      (fun q hq low => fit.outside q low (fun diff => (diff395_disjoint_core78 q diff).2.2.1 hq)) fit.bytes
    · intro j hj
      rw [(midCode78_eq_at_78 j hj).2]
      exact WindowFieldView.initial_signCode false j
    · intro j hj
      have member := (Finset.mem_filter.mp hj).1
      have lo := (Finset.mem_filter.mp hj).2
      have not78 : j ≠ 78 := fun eq => absurd (eq ▸ member) (by decide)
      have shape : WindowFieldView.boundaryCols j 79 = StairArchiveNativeCut.canonical false false := by
        simp [WindowFieldView.boundaryCols, show ¬79 ≤ j by omega, show ¬79 ≤ j + 1 by omega]
      rw [← shape]
      exact WindowFieldView.osee j 79 x (rows j) member (rb j member) origin ctx tr (history j member) r cut79
  unfold signDatumPay
  rw [sign, multiplicationRealSign395, payload, ocut_signPayUpTo78_parity 79 x origin ctx tr r cut79, p0, prefixBits,
    show (395 : Nat) = (78 + 1) * 5 from rfl, StairField2V3LastRecX.split_first, Bool.xor_comm]

private theorem multiplicationReferenceGroup84Split :
    liftF (WindowFieldCosts.ogroup false 1 84) =
      liftF (WindowFieldCosts.ogroup false 79 6) ++ liftF (WindowFieldCosts.ogroup false 1 78) := by
  rw [← StairField13V3Clean.liftF_append]
  exact congrArg liftF (packetProgram_split_false (WindowFieldCosts.opk false) 1 78 6)

/-- The multiplication packet receives the actual xps cut 23 once the physical 395 opening is supplied. -/
theorem multiplicationEarlyThroughPacket (k : Nat) {s : State} (F : ExitFrame k s)
    (rows : Nat → Nat) (rb : ∀ j ∈ bankIds, rows j < 63145)
    (history : ∀ j ∈ bankIds, ArchiveStockRows.Chronology (5 * j - 5) F.x ECDSAAdd.p (rows j))
    (a21 r21 : State) (u21 m79 mWalk m78 mUn mFp : List Bool)
    (fit : Fits rows (lateRowsCode false) (pullIn a21) (pullIn r21))
    (rel : OddRel P1Life.oddWord P1Life.oddWord r21 (run (cut (xps k) 21) u21 s)) :
    let a79 := run (liftF row395PacketsMul) m79 a21
    let a395 := run (liftF multiplicationWalk425To395) mWalk a79
    Multiplication395Raw F.x (pullIn a79) (pullIn a395) →
    ∃ n79 n78 : List Bool,
      let code := finalCode false (plan78 false) (midCode78 false)
      let r79 := run (liftF (WindowFieldCosts.ogroup false 79 6)) n79 r21
      let r22 := run (liftF (WindowFieldCosts.ogroup false 1 78)) n78 r79
      let a22 := run (liftF (group78SignExt false)) m78 a395
      let n84 := joinTapes (liftF (WindowFieldCosts.ogroup false 79 6)) n79 n78
      let u22 := joinTapes (cut (xps k) 21) u21 n84
      let r23 := run (StairSchedule.fieldRename FourScratchWindow.unprefix) mUn r22
      let a23 := run (StairSchedule.fieldRename FourScratchWindow.unprefix) mUn a22
      let u23 := joinTapes (cut (xps k) 22) u22 mUn
      OddRel P1Life.oddWord P1Life.oddWord r22 (run (cut (xps k) 22) u22 s) ∧
      OddRel P1Life.oddWord P1Life.oddWord r23 (run (cut (xps k) 23) u23 s) ∧
      Fits78 rows code (pullIn a23) (pullIn r23) ∧
      Fits78 rows code
        (pullIn (run (StairSchedule.fieldRename (firstPacketQ1524 false)) mFp a23))
        (pullIn (run (StairSchedule.fieldRename
          (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf false)) mFp r23)) := by
  intro a79 a395 raw
  obtain ⟨origin, ctx, en, tr, cut85, tag85, ready85, prefix85⟩ := multiplicationStockCut21Ready k F r21 u21 rel
  have sign84 := multiplicationRow84Sign F.x rows rb history origin ctx tr (pullIn a21) (pullIn r21) fit cut85.ocut ready85
  obtain ⟨n79, step79, frame79⟩ := row395_step_fits false F.x rows rb origin ctx en tr history m79
    (pullIn a21) (pullIn r21) fit cut85 tag85 sign84
  let ref79 := liftF (WindowFieldCosts.ogroup false 79 6)
  let r79 := run ref79 n79 r21
  have fit79 : Fits rows (midCode78 false) (pullIn a79) (pullIn r79) := by
    change Fits rows (midCode78 false) (pullIn (run (liftF row395PacketsMul) m79 a21))
      (pullIn (run (liftF (WindowFieldCosts.ogroup false 79 6)) n79 r21))
    rw [pullIn_liftF, pullIn_liftF]
    exact step79
  have cut79 : OCutExt 79 origin (pullIn r79) := by
    change OCutExt 79 origin (pullIn (run (liftF (WindowFieldCosts.ogroup false 79 6)) n79 r21))
    rw [pullIn_liftF]
    exact frame79
  have sameP0 : regValue WindowFieldCosts.p0Sites (pullIn r79).basis =
      regValue WindowFieldCosts.p0Sites (pullIn r21).basis := by
    change regValue WindowFieldCosts.p0Sites (pullIn (run (liftF (WindowFieldCosts.ogroup false 79 6)) n79 r21)).basis = _
    rw [pullIn_liftF]
    exact multiplicationRow79P0 (pullIn r21) n79
  have fit395 := multiplicationFits78AfterWalk fit79 cut79 raw
  have sign78 := multiplicationGroup78Sign F.x rows rb history origin ctx tr (pullIn a395) (pullIn r79)
    fit395 cut79.ocut raw.sign (by rw [sameP0]; exact prefix85)
  obtain ⟨n78, step78, _, _⟩ := group78_step_fits78 false F.x rows rb origin ctx en tr history m78
    (pullIn a395) (pullIn r79) fit395 cut79 (sameP0.symm ▸ tag85) sign78
  let code := finalCode false (plan78 false) (midCode78 false)
  let r22 := run (liftF (WindowFieldCosts.ogroup false 1 78)) n78 r79
  let a22 := run (liftF (group78SignExt false)) m78 a395
  have fit22 : Fits78 rows code (pullIn a22) (pullIn r22) := by
    change Fits78 rows code (pullIn (run (liftF (group78SignExt false)) m78 a395))
      (pullIn (run (liftF (WindowFieldCosts.ogroup false 1 78)) n78 r79))
    rw [pullIn_liftF (group78SignExt false) m78 a395,
      pullIn_liftF (WindowFieldCosts.ogroup false 1 78) n78 r79]
    exact step78
  let n84 := joinTapes ref79 n79 n78
  let u22 := joinTapes (cut (xps k) 21) u21 n84
  have rel22 : OddRel P1Life.oddWord P1Life.oddWord r22 (run (cut (xps k) 22) u22 s) := by
    have stock := multiplicationStockGroup84 k F r21 u21 n84 rel
    rw [multiplicationReferenceGroup84Split] at stock
    change OddRel P1Life.oddWord P1Life.oddWord
      (run (ref79 ++ liftF (WindowFieldCosts.ogroup false 1 78)) (joinTapes ref79 n79 n78) r21)
      (run (cut (xps k) 22) u22 s) at stock
    rw [WindowFieldJourney.joined] at stock
    exact stock
  let unprefix := StairSchedule.fieldRename FourScratchWindow.unprefix
  let r23 := run unprefix mUn r22
  let a23 := run unprefix mUn a22
  let u23 := joinTapes (cut (xps k) 22) u22 mUn
  have rel23 := multiplicationStockUnprefix k s r22 u22 mUn rel22
  have fit23 : Fits78 rows code (pullIn a23) (pullIn r23) :=
    firstFieldBoundaryFits false rows code a22 r22 mUn fit22
  exact ⟨n79, n78, rel22, rel23, fit23, multiplicationFirstRecordedFits k F a23 r23 u23 mFp rows code fit23 rel23⟩





end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- MultiplicationSeam
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairPhysicalLayout StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldView WindowFieldJourney OddStockLockstep
open W3_Roles W3_Walk395 W3_Assembly W3_ContractsB3a

open private ECDSAAdd.Entrant.W3_ContractsB3.firstBankSites
  ECDSAAdd.Entrant.W3_ContractsB3.firstBankIncludes
  from ECDSAAdd.Submission.Entrant.Wave3Initial

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
attribute [local irreducible] run wires measurementCount renameProgram cut

theorem multiplicationLowSuffixProgram :
    StairSchedule.fieldRename exitLowSuffixQ1524 =
      lateMultiplicationSpan ++ (liftF row395PacketsMul ++ (liftF multiplicationWalk425To395 ++
        (liftF (group78SignExt false) ++ (StairSchedule.fieldRename FourScratchWindow.unprefix ++
          StairSchedule.fieldRename (firstPacketQ1524 false))))) := by
  simp only [exitLowSuffixQ1524, StairField13V3.fieldRename_append]
  change (liftF exitHeadSuffixQ1524 ++ StairSchedule.fieldRename FourScratchWindow.unprefix) ++ _ = _
  rw [exitHeadSuffixQ1524_span, multiplicationEarlyProgram]
  simp only [List.append_assoc]

/-- Feed the late span into the real multiplication packet using the original candidate tape. -/
theorem multiplicationSpanThroughPacket (k : Nat) {s : State} (F : ExitFrame k s)
    (rows : Nat → Nat) (rb : ∀ j ∈ bankIds, rows j < 63145)
    (history : ∀ j ∈ bankIds, ArchiveStockRows.Chronology (5 * j - 5) F.x ECDSAAdd.p (rows j))
    (a r : State) (u10 m : List Bool)
    (fit : Fits rows (lateRowsCode false) (pullIn a) (pullIn r)) (frames : LateArchiveFrames rows r)
    (rel : OddRel P1Life.oddWord P1Life.oddWord r (run (cut (xps k) 10) u10 s)) :
    let t79 := m.drop (measurementCount lateMultiplicationSpan)
    let tWalk := t79.drop (measurementCount (liftF row395PacketsMul))
    let t78 := tWalk.drop (measurementCount (liftF multiplicationWalk425To395))
    let tUn := t78.drop (measurementCount (liftF (group78SignExt false)))
    let tFp := tUn.drop (measurementCount (StairSchedule.fieldRename FourScratchWindow.unprefix))
    let a21 := run lateMultiplicationSpan (m.take (measurementCount lateMultiplicationSpan)) a
    let a79 := run (liftF row395PacketsMul) (t79.take (measurementCount (liftF row395PacketsMul))) a21
    let a395 := run (liftF multiplicationWalk425To395)
      (tWalk.take (measurementCount (liftF multiplicationWalk425To395))) a79
    Multiplication395Raw F.x (pullIn a79) (pullIn a395) →
    ∃ (u23 : List Bool) (r23 : State),
      OddRel P1Life.oddWord P1Life.oddWord r23 (run (cut (xps k) 23) u23 s) ∧
      Fits78 rows (finalCode false (plan78 false) (midCode78 false))
        (pullIn (run (StairSchedule.fieldRename exitLowSuffixQ1524) m a))
        (pullIn (run (StairSchedule.fieldRename
          (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf false)) tFp r23)) := by
  intro t79 tWalk t78 tUn tFp a21 a79 a395 raw
  let mLate := m.take (measurementCount lateMultiplicationSpan)
  let m79 := t79.take (measurementCount (liftF row395PacketsMul))
  let mWalk := tWalk.take (measurementCount (liftF multiplicationWalk425To395))
  let m78 := t78.take (measurementCount (liftF (group78SignExt false)))
  let mUn := tUn.take (measurementCount (StairSchedule.fieldRename FourScratchWindow.unprefix))
  obtain ⟨u21, r21, fit21, rel21, _, _⟩ := lateMultiplicationSpan_bytes k F rows a r u10 mLate fit frames rel
  obtain ⟨_, _, _, rel23, _, fitFp⟩ := multiplicationEarlyThroughPacket k F rows rb history
    a21 r21 u21 m79 mWalk m78 mUn tFp fit21 rel21 raw
  refine ⟨_, _, rel23, ?_⟩
  rw [multiplicationLowSuffixProgram, run_append lateMultiplicationSpan,
    run_append (liftF row395PacketsMul), run_append (liftF multiplicationWalk425To395),
    run_append (liftF (group78SignExt false)), run_append (StairSchedule.fieldRename FourScratchWindow.unprefix)]
  exact fitFp

/-- The reverse walk's input support together with its required outgoing host and sign sites. -/
def multiplication395InputSite (q : Wire) : Prop :=
  q ∈ wires multiplicationWalk425To395 ∨
    (q ∈ hosts1524 117 false ∧ q ∈ diff395) ∨ q = WindowFieldCosts.signHost

private def multiplicationWalkCover : List Wire :=
  [dSite117 117] ++ realSites117 ++ coreDomList117.map phiSeg117 ++
    (move117To87Pairs.flatMap fun p => [p.1, p.2]) ++
    (StairPhysicalPrimitives.rowSitesL 87).map (rowSwapB 87)

private theorem multiplicationWalkCovered : wires multiplicationWalk425To395 ⊆ multiplicationWalkCover.toFinset := by
  have moveSupport : ∀ w ∈ wires move87To117, w ∈ move117To87Pairs.flatMap (fun p => [p.1, p.2]) := by
    have checked : StairWireCheck.allSites (fun w => (move117To87Pairs.flatMap (fun p => [p.1, p.2])).contains w)
        move87To117 = true := by decide +kernel
    exact fun w hw => List.contains_iff_mem.mp (StairWireCheck.allSites_sound _ _ checked w hw)
  have signSupport : ∀ w ∈ wires signExt117, w ∈ [dSite117 117] ++ realSites117 := by
    have checked : StairWireCheck.allSites (fun w => ([dSite117 117] ++ realSites117).contains w)
        signExt117 = true := by decide +kernel
    exact fun w hw => List.contains_iff_mem.mp (StairWireCheck.allSites_sound _ _ checked w hw)
  intro q hq
  simp only [multiplicationWalk425To395, pack117Full, wires_append, Finset.mem_union] at hq
  rw [List.mem_toFinset]
  unfold multiplicationWalkCover
  rcases hq with (((unpack | move) | core) | ((sign | pack) | relocate))
  · rw [renameProgram_support, Finset.mem_image] at unpack
    obtain ⟨v, hv, rfl⟩ := unpack
    rw [rowSwapPerm, swapPerm_eqB]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨v, StairPhysicalPrimitives.unpack_rows 87 (by decide) v hv, rfl⟩)
  · exact List.mem_append_left _ (List.mem_append_right _ (moveSupport q move))
  · rw [renameProgram_support, Finset.mem_image] at core
    obtain ⟨v, hv, rfl⟩ := core
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨v, List.mem_toFinset.mp (W3_ContractsA.core395To425_dom.2 hv), rfl⟩)))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (signSupport q sign)))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_toFinset.mp (codec117_wires_sub.1 pack)))))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_toFinset.mp (relocate117_wires_sub.1 relocate)))))

/-- Same body as `cut395Superset` (syntactically), so `rfl` is a cheap delta check. -/
private theorem multiplicationWalkCover_lit : multiplicationWalkCover = ECDSAAdd.Entrant.W3_ContractsB2.cut395Superset :=
  rfl

theorem multiplication395InputOutsideEarlyBanks (q : Wire) (site : multiplication395InputSite q) :
    q ∉ banks78Wires := by
  intro bank
  rcases site with used | ⟨_, moved⟩ | rfl
  · let bankMask : Nat := 205773114712187275122282265934791413813420171637852214230962872875308814855653093040830952275422569351119438989629214358982619470176341027932897218332169374738540791859891294497388473266612258704585325714709697648616812319499565950336931708581868994478324652532349117686352529925153906857449661753458344226226837065892505309066832484367278402547928632322042354803432662230770459038040304126648746813448825294922242881284405199869947783882138373973753631186533459673434847818540774691482850484400692046050323998584996182561492942536113668220780544
    have bankMask_eq : bankMask = StairLoan.maskOf ECDSAAdd.Entrant.W3_ContractsB3.firstBankSites := by decide +kernel
    have clear : multiplicationWalkCover.all (fun w => !bankMask.testBit w) = true := by
      rw [multiplicationWalkCover_lit, cut395Superset_lit]; decide +kernel
    have member := List.mem_toFinset.mp (multiplicationWalkCovered used)
    have absent := (Bool.not_eq_true' _).mp (List.all_eq_true.mp clear q member)
    have outside : (StairLoan.maskOf ECDSAAdd.Entrant.W3_ContractsB3.firstBankSites).testBit q = false := by
      rw [← bankMask_eq]
      exact absent
    exact (StairLoan.not_mem_of_maskOf outside) (ECDSAAdd.Entrant.W3_ContractsB3.firstBankIncludes bank)
  · exact banks78_disjoint_diff395 q bank moved
  · exact banks78_disjoint_diff395 _ bank signHost_mem_diff395

/-- Transfer the canonical packed walk result using agreement on its support and required output sites. -/
theorem multiplication395RawFromReference (x : Nat) (a79 raw425 raw395 : State) (m : List Bool)
    (rawRun : run multiplicationWalk425To395 m raw425 = raw395)
    (raw : Multiplication395Raw x raw425 raw395)
    (agree : ∀ q : Wire, multiplication395InputSite q → (pullIn a79).basis q = raw425.basis q) :
    Multiplication395Raw x (pullIn a79) (pullIn (run (liftF multiplicationWalk425To395) m a79)) := by
  rw [pullIn_liftF]
  subst raw395
  have replay := Arithmetic.run_local_increment multiplicationWalk425To395 (pullIn a79) raw425 m
    (fun q mem => agree q (Or.inl mem))
  have targetMatch (q : Wire)
      (target : (q ∈ hosts1524 117 false ∧ q ∈ diff395) ∨ q = WindowFieldCosts.signHost) :
      (run multiplicationWalk425To395 m (pullIn a79)).basis q =
        (run multiplicationWalk425To395 m raw425).basis q := by
    by_cases used : q ∈ wires multiplicationWalk425To395
    · exact replay.2 q used
    · rw [run_preserves_outside _ m (pullIn a79) q used, run_preserves_outside _ m raw425 q used]
      exact agree q (Or.inr target)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact StairArchiveNativeCut.ot_xor_cancel _ _ _
      (replay.1.trans (by simp only [raw.phase, Bool.xor_self]))
  · intro q exterior
    by_cases used : q ∈ wires multiplicationWalk425To395
    · exact (replay.2 q used).trans ((raw.outside q exterior).trans (agree q (Or.inl used)).symm)
    · exact run_preserves_outside _ m (pullIn a79) q used
  · intro q host moved
    exact (targetMatch q (Or.inl ⟨host, moved⟩)).trans (raw.hosts q host moved)
  · exact (targetMatch _ (Or.inr rfl)).trans raw.sign

/-- At the reverse row, only banks 80 and 83 from the packed reference can meet the walk input sites. -/
theorem multiplication395RawFromRowFit (x : Nat) (rows : Nat → Nat)
    (a79 r79 raw425 raw395 : State) (m : List Bool)
    (fit : Fits rows (midCode78 false) (pullIn a79) (pullIn r79))
    (rawRun : run multiplicationWalk425To395 m raw425 = raw395)
    (raw : Multiplication395Raw x raw425 raw395)
    (reference : ∀ q : Wire, multiplication395InputSite q → q ∉ allBanks →
      (pullIn r79).basis q = raw425.basis q)
    (lateBytes : ∀ j ∈ ({80, 83} : Finset Nat), ∀ i ∈ Finset.range 16,
      multiplication395InputSite (StairArchiveRelease.fieldPort j i) →
      raw425.basis (StairArchiveRelease.fieldPort j i) =
        (CodecBitSliceVerify.get (StairArchiveRelease.outputCols (StairArchiveNativeCut.leave true)) i).testBit (rows j)) :
    Multiplication395Raw x (pullIn a79) (pullIn (run (liftF multiplicationWalk425To395) m a79)) := by
  apply multiplication395RawFromReference x a79 raw425 raw395 m rawRun raw
  intro q site
  by_cases all : q ∈ allBanks
  · rw [allBanks_split, Finset.mem_union] at all
    have late := all.resolve_left (multiplication395InputOutsideEarlyBanks q site)
    rw [banks8083Wires, Finset.mem_biUnion] at late
    obtain ⟨j, hj, slot⟩ := late
    rw [WindowFieldMask.bank, Finset.mem_image] at slot
    obtain ⟨i, hi, rfl⟩ := slot
    have bank : j ∈ bankIds := by
      rw [bankIds_split]
      exact Finset.mem_union_right _ hj
    have value := fit.bytes j bank i hi
    rw [(midCode78_eq_at_8083 j hj).2] at value
    exact value.trans (lateBytes j hj i hi site).symm
  · exact (fit.outside q all).trans (reference q site all)

/-- Consume the physical packed-state law and the two high-bank opening frames. -/
theorem multiplication395RawFromPackedReference (x : Nat) (rows : Nat → Nat)
    (a79 r79 u425 u395 : State) (m : List Bool)
    (fit : Fits rows (midCode78 false) (pullIn a79) (pullIn r79))
    (physical : run (renameProgram StairPhysicalLayout.phaseRelabel multiplicationWalk425To395) m u425 = u395)
    (phase : u395.phase = u425.phase)
    (outside : ∀ q, q ∉ diff395L →
      u395.basis (StairPhysicalLayout.phaseRelabel q) = u425.basis (StairPhysicalLayout.phaseRelabel q))
    (hosts : ∀ q ∈ hosts1524 117 false, u395.basis (StairPhysicalLayout.phaseRelabel q) = false)
    (sign : u395.basis (StairPhysicalLayout.phaseRelabel WindowFieldCosts.signHost) =
      StairBridgeDomain.realSign x ECDSAAdd.p 395)
    (reference : ∀ q : Wire, multiplication395InputSite q → q ∉ allBanks →
      (pullIn r79).basis q = u425.basis (StairPhysicalLayout.phaseRelabel q))
    (high : ∀ j ∈ ({80, 83} : Finset Nat),
      byteFrame j (rows j) (initialCode true j) (pullState StairPhysicalLayout.phaseRelabel u425)) :
    Multiplication395Raw x (pullIn a79) (pullIn (run (liftF multiplicationWalk425To395) m a79)) := by
  let pull := pullState StairPhysicalLayout.phaseRelabel
  have rawRun : run multiplicationWalk425To395 m (pull u425) = pull u395 :=
    (run_rename StairPhysicalLayout.phaseRelabel StairPhysicalV3.phaseRelabel_injective
      multiplicationWalk425To395 m u425).symm.trans (congrArg pull physical)
  have raw : Multiplication395Raw x (pull u425) (pull u395) :=
    ⟨phase, fun q hq => outside q (fun member => hq (List.mem_toFinset.mpr member)),
      fun q hq _ => hosts q hq, sign⟩
  apply multiplication395RawFromRowFit x rows a79 r79 (pull u425) (pull u395) m fit rawRun raw reference
  intro j hj i hi _
  have bank : j ∈ bankIds := by
    rw [bankIds_split]
    exact Finset.mem_union_right _ hj
  have code : initialCode true j = StairArchiveRelease.outputCols (StairArchiveNativeCut.leave true) :=
    (midCode78_eq_at_8083 j hj).1.symm.trans ((midCode78_bank_eq j bank).trans (midCode78_eq_at_8083 j hj).2)
  rw [← code]
  exact high j hj i hi








end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- MultiplicationCut79Surface
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic MappedCompressed Secp256k1 RecordedQuantum
open StairConcreteAssembly StairField13V3 StairField13V3Clean StairField2V3Seg
open StairField2V3Entry StairField2V3RecScratch StairOuterPlacement StairPhysicalLayout
open StairPacket StockArchiveBanks WindowFieldCosts WindowFieldMask WindowFieldView ExteriorPorts
open W3_Roles W3_Walk395 W3_ContractsB3a



set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4500000

attribute [local irreducible] run wires measurementCount renameProgram cut

def multiplicationCut79ZeroRegions : List Nat :=
  (List.range 204).flatMap (fun i => [Placement5.W i, Placement5.H i])

def multiplicationCut79RecordZeros : List Wire :=
  multiplicationCut79ZeroRegions.map (fun i => OB5.sig 511 (base i)) ++
    StairSchedule.exclusiveRoles ++ hosts 87

def multiplicationCut79Scratch : List Wire := [528, 529, 530, 1043, 1556, 2425]

def multiplicationCut79Quiet : List Wire :=
  List.range' 411 5 ++ List.range' 426 5 ++ [1656, 1658, 1659, 1671, 1673, 1674] ++
    (futurePayload 87).filter (fun q => !(hosts 87).contains q)

def multiplicationCut79Codec87Sites : List Wire :=
  bSite 87 :: StairCodec.declaredSites (physicalLayout 87) 87

def multiplicationCut79Cover : List Wire :=
  (_root_.ECDSAAdd.Entrant.W3_ContractsB3.multiplicationWalkCover.filter (· != 1813)) ++
    (hosts1524 117 false).filter (fun q => diff395L.contains q) ++ [signHost]

private theorem unpack87Avoids1813 : (1813 : Wire) ∉ wires (StairPhysicalPrimitives.unpack 87) := by
  have hUn : StairWireCheck.allSites (fun q => decide (q ≠ 1813)) (unrelocate 87) = true := by
    decide +kernel
  have hSign : StairWireCheck.allSites (fun q => decide (q ≠ 1813))
      (StairPhysicalPrimitives.signExt 87) = true := by decide +kernel
  intro used
  simp only [StairPhysicalPrimitives.unpack, wires_append, Finset.mem_union] at used
  rcases used with (move | code) | extend
  · exact of_decide_eq_true (StairWireCheck.allSites_sound _ _ hUn _ move) rfl
  · exact (by decide +kernel : (1813 : Wire) ∉ StairCodec.declaredSites (physicalLayout 87) 87)
      (List.mem_toFinset.mp (StairCodec.unpack_support (physicalLayout 87) 87 (by decide) code))
  · exact of_decide_eq_true (StairWireCheck.allSites_sound _ _ hSign _ extend) rfl

theorem multiplicationCut79No1813 : ¬multiplication395InputSite 1813 := by
  intro site
  rcases site with used | host | sign
  · simp only [multiplicationWalk425To395, pack117Full, wires_append, Finset.mem_union] at used
    rcases used with (((unpack | move) | core) | ((signExt | pack) | moveOut))
    · rw [renameProgram_support, Finset.mem_image] at unpack
      obtain ⟨w, hw, toW⟩ := unpack
      have fixed : rowSwapPerm 87 1813 = 1813 := by rw [rowSwapPerm_eqB]; decide +kernel
      have same := (rowSwapPerm 87).injective (toW.trans fixed.symm)
      exact unpack87Avoids1813 (same ▸ hw)
    · have scan : StairWireCheck.allSites (fun q => decide (q ≠ 1813)) move87To117 = true := by
        decide +kernel
      exact of_decide_eq_true (StairWireCheck.allSites_sound _ _ scan _ move) rfl
    · rw [renameProgram_support, Finset.mem_image] at core
      obtain ⟨w, hw, toW⟩ := core
      exact (by decide +kernel : (1813 : Wire) ∉ coreDomList117.map phiSeg117)
        (List.mem_map.mpr ⟨w, List.mem_toFinset.mp (W3_ContractsA.core395To425_dom.2 hw), toW⟩)
    · have scan : StairWireCheck.allSites (fun q => decide (q ≠ 1813)) signExt117 = true := by
        decide +kernel
      exact of_decide_eq_true (StairWireCheck.allSites_sound _ _ scan _ signExt) rfl
    · exact (by rw [realSites117_lit]; decide +kernel : (1813 : Wire) ∉ realSites117)
        (List.mem_toFinset.mp (codec117_wires_sub.1 pack))
    · exact (by rw [realSites117_lit]; decide +kernel : (1813 : Wire) ∉ realSites117)
        (List.mem_toFinset.mp (relocate117_wires_sub.1 moveOut))
  · exact (by decide +kernel : (1813 : Wire) ∉ hosts1524 117 false) host.1
  · exact (by decide : (1813 : Wire) ≠ signHost) sign

theorem multiplicationCut79Covered (q : Wire) (site : multiplication395InputSite q) :
    q ∈ multiplicationCut79Cover := by
  have qNe : q ≠ 1813 := fun eq => multiplicationCut79No1813 (eq ▸ site)
  rcases site with used | ⟨host, moved⟩ | rfl
  · apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_filter.mpr ⟨List.mem_toFinset.mp (_root_.ECDSAAdd.Entrant.W3_ContractsB3.multiplicationWalkCovered used), bne_iff_ne.mpr qNe⟩
  · apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_filter.mpr ⟨host, List.contains_iff_mem.mpr (List.mem_toFinset.mp moved)⟩
  · exact List.mem_append_right _ List.mem_cons_self




theorem multiplicationCut79Classify (q : Wire) (site : multiplication395InputSite q)
    (outside : q ∉ allBanks) :
    q ∈ multiplicationCut79RecordZeros ∨ q ∈ multiplicationCut79Scratch ∨ q ∈ multiplicationCut79Quiet := by
  let unionMask : Nat := 9948084948989955582843722883544859848095646805691482918475146529530722608824741258024603265498029502586824841868917310691143746717537982821397849369494618533445238233522085197121642777785686388672332485914043897308014759635223708937265570303590364435049107485625735191559159826389375539419178437686356138322297541347458391543742211445266329024858413641007437257657299050985663972007514519085622378171132573643937391827584850583274119067091230933678120626771224448164640657320855364209303845229908117738990149059889350181207700336316413012482036252446306094855225850812161312001800747668595254019733579418957740994431686872059005743929639855804910505425145070893389512174430743670308385745112026584213657542304450278303409083777024
  let cover := StockArchiveBanks.archives ++ multiplicationCut79RecordZeros ++
    multiplicationCut79Scratch ++ multiplicationCut79Quiet
  have matchMask : unionMask = StairLoan.maskOf cover := by decide +kernel
  have scan : multiplicationCut79Cover.all (fun w => unionMask.testBit w) = true := by
    unfold multiplicationCut79Cover; rw [multiplicationWalkCover_lit, cut395Superset_lit]; decide +kernel
  have inCover : q ∈ cover := StairLoan.mem_of_maskOf
    (matchMask ▸ List.all_eq_true.mp scan q (multiplicationCut79Covered q site))
  simp only [cover, List.mem_append] at inCover
  rcases inCover with (((bank | release) | scratch) | quiet)
  · exact False.elim (outside ((whole_iff q).mpr bank))
  · exact Or.inl release
  · exact Or.inr (Or.inl scratch)
  · exact Or.inr (Or.inr quiet)

theorem multiplicationCut79RecordedZero {origin : BasisState} {r : State}
    (frame : OCutExt 79 origin r) (q : Wire) (member : q ∈ multiplicationCut79RecordZeros) :
    r.basis q = false := by
  have ids : ∀ i ∈ multiplicationCut79ZeroRegions, Placement5.zeroRegion i := by
    intro i hi
    obtain ⟨k, hk, hi⟩ := List.mem_flatMap.mp hi
    have within := List.mem_range.mp hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · apply Or.inl; unfold Placement5.workRegion Placement5.W; omega
    · exact Or.inr (Placement5.H_region k within)
  unfold multiplicationCut79RecordZeros at member
  rcases List.mem_append.mp member with first | host
  · rcases List.mem_append.mp first with region | role
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp region
      exact frame.zeroReg i (ids i hi)
    · exact frame.excl44 q role
  · exact frame.hosts87 q host




end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- MultiplicationCut79PackedClean
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic MappedCompressed Secp256k1 RecordedQuantum
open StairPhysicalLayout StairPacket W3_Walk395 W3_ContractsB2

open private ECDSAAdd.Entrant.W3_ContractsB2.packed425_zero_b2
  ECDSAAdd.Entrant.W3_ContractsB2.packedZero425Wires_b2
  ECDSAAdd.Entrant.W3_ContractsB2.packedZero425Mask_b2
  ECDSAAdd.Entrant.W3_ContractsB2.packedZero425_mask_eq_b2
  ECDSAAdd.Entrant.W3_ContractsB2.pack87_on_ref425
  ECDSAAdd.Entrant.W3_ContractsB2.ref425_all_zero
  ECDSAAdd.Entrant.W3_ContractsB2.holeS395_424
  from ECDSAAdd.Submission.Entrant.Wave3Field

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4500000

attribute [local irreducible] run wires measurementCount renameProgram

private def extra425Clean : List Wire :=
  [528, 529, 733, 1562, 1563, 1564, 1566, 1568, 1569, 1571, 1573, 1574, 1576, 1578, 1579, 1581, 1631, 1633]

private theorem pack87Covered (q : Wire) (used : q ∈ wires (StairPhysicalPrimitives.pack 87)) :
    q ∈ multiplicationCut79Codec87Sites := by
  have moveChecked : StairWireCheck.allSites (fun q => multiplicationCut79Codec87Sites.contains q)
      (relocate 87) = true := by decide +kernel
  have signChecked : StairWireCheck.allSites (fun q => multiplicationCut79Codec87Sites.contains q)
      (StairPhysicalPrimitives.signExt 87) = true := by decide +kernel
  simp only [StairPhysicalPrimitives.pack, wires_append, Finset.mem_union] at used
  rcases used with (hs | hc) | hm
  · exact List.contains_iff_mem.mp (StairWireCheck.allSites_sound _ _ signChecked q hs)
  · exact List.mem_cons_of_mem _ (List.mem_toFinset.mp
      (StairCodec.pack_support (physicalLayout 87) 87 (by decide) hc))
  · exact List.contains_iff_mem.mp (StairWireCheck.allSites_sound _ _ moveChecked q hm)

private theorem pack87AvoidsExtra (q : Wire) (extra : q ∈ extra425Clean) :
    q ∉ wires (renameProgram phaseRelabel (StairPhysicalPrimitives.pack 87)) := by
  have scan : multiplicationCut79Codec87Sites.all (fun w => !(extra425Clean.contains (phaseRelabel w))) = true := by
    simp only [StairPhysicalV3.phaseRelabel_eqB]
    decide +kernel
  rw [renameProgram_support, Finset.mem_image]
  rintro ⟨w, used, rfl⟩
  have no := (Bool.not_eq_true' _).mp (List.all_eq_true.mp scan w (pack87Covered w used))
  exact Bool.false_ne_true (no.symm.trans (List.contains_iff_mem.mpr extra))

private theorem phaseMoveAvoidsExtra (q : Wire) (extra : q ∈ extra425Clean) :
    q ∉ wires StairPhysicalLayout.phaseBMove := by
  have scan : StairWireCheck.allSites (fun w => !(extra425Clean.contains w))
      StairPhysicalLayout.phaseBMove = true := by decide +kernel
  intro used
  have no := (Bool.not_eq_true' _).mp (StairWireCheck.allSites_sound _ _ scan q used)
  exact Bool.false_ne_true (no.symm.trans (List.contains_iff_mem.mpr extra))

private theorem extraIsRefZero (q : Wire) (extra : q ∈ extra425Clean) :
    q ∈ (pool223 ++ rowOmit18 ++ rowTargets18 87 ++ List.range' 874 60 ++ List.range' 531 30 ++
      List.range' 1556 89 ++ [StairPhysicalLayout.zeroWire]) ++
      (([528, 529, 530, 1042, 1043] : List Wire) ++ ECDSAAdd.Entrant.W3_ContractsB2.holeS395_424) := by
  have scan : ∀ q ∈ extra425Clean,
      q ∈ (pool223 ++ rowOmit18 ++ rowTargets18 87 ++ List.range' 874 60 ++ List.range' 531 30 ++
        List.range' 1556 89 ++ [StairPhysicalLayout.zeroWire]) ++
        (([528, 529, 530, 1042, 1043] : List Wire) ++ ECDSAAdd.Entrant.W3_ContractsB2.holeS395_424) := by
    decide +kernel
  exact scan q extra

private theorem openingCleanMask (q : Wire) (site : multiplication395InputSite q)
    (clean : q ∈ multiplicationCut79RecordZeros ++ multiplicationCut79Scratch) :
    phaseRelabel q ∈ ECDSAAdd.Entrant.W3_ContractsB2.packedZero425Wires_b2 ∨ phaseRelabel q ∈ extra425Clean := by
  let cleanMask : Nat := 9948084948989955582843722883544859848095646805691482918475146529530722608824741258024603265498029502586824841868917310691143746717537982821397849369494618533445238233522085197121642777579913273960145210791761631373223345821802128483037023862574576443359719897930826973756550436332814094376924193586815972102767543343885319887079766762229179341429780596007279523929816671540304090514790351168926691063424708139512931652026243922549895282785238149520177634706781975247353055452845601847932812761655709700588847878931916909387290418857784065807697178386350160614909801077007298749970069444897413313615035672101418443228233364357728501948202877025368151716313860620403057807504795664794582732579092278555900029539572730908028138684416
  have maskEq : cleanMask = StairLoan.maskOf (multiplicationCut79RecordZeros ++ multiplicationCut79Scratch) := by
    decide +kernel
  have scan : multiplicationCut79Cover.all (fun w =>
      !cleanMask.testBit w || ECDSAAdd.Entrant.W3_ContractsB2.packedZero425Mask_b2.testBit (phaseRelabel w) ||
        extra425Clean.contains (phaseRelabel w)) = true := by
    simp only [StairPhysicalV3.phaseRelabel_eqB]
    unfold multiplicationCut79Cover; rw [multiplicationWalkCover_lit, cut395Superset_lit]
    decide +kernel
  have selected := List.all_eq_true.mp scan q (multiplicationCut79Covered q site)
  have yes : cleanMask.testBit q = true := by
    rw [maskEq, StairLoan.testBit_maskOf, decide_eq_true clean]
  rw [yes, Bool.not_true, Bool.false_or] at selected
  exact (Bool.or_eq_true _ _ |>.mp selected).elim
    (fun h => Or.inl (StairLoan.mem_of_maskOf (ECDSAAdd.Entrant.W3_ContractsB2.packedZero425_mask_eq_b2 ▸ h)))
    (fun h => Or.inr (List.contains_iff_mem.mp h))

private theorem pack87TailRun (s : State) :
    run WindowWalkCosts.firstPackTail [] s =
      run (renameProgram phaseRelabel (StairPhysicalPrimitives.pack 87)) []
        (run StairPhysicalLayout.phaseBMove [] s) := by
  rw [WindowWalkCosts.firstPackTail, run_append StairPhysicalLayout.phaseBMove, List.take_nil, List.drop_nil]

theorem multiplicationPacked425Clean (x : Nat) (good : WideReference.Bounds x p)
    (raw : State) (stage : Rolling1588.Integer.Stage base true x p 45 raw.basis) (q : Wire)
    (site : multiplication395InputSite q)
    (clean : q ∈ multiplicationCut79RecordZeros ++ multiplicationCut79Scratch) :
    (multiplicationPacked425 [] raw).basis (phaseRelabel q) = false := by
  have norm := StockNativeCompare.normalized true x good
  have holes := stage45_clear01 x raw stage
  have sRefEq : run (Shadow20.MergeCut.forward true) [] (pullState (OB5.sig 44) raw) = (run (Shadow20.MixedWindow425.forward425 true) [] (pullState (OB5.sig 44) raw)) :=
    congrFun (congrFun (Shadow20.MergeCut.run_eq true) []) (pullState (OB5.sig 44) raw)
  have prefixSplit : multiplicationPacked425 [] raw = run WindowWalkCosts.firstPackTail []
      (run (Shadow20.MergeCut.forward true) [] (pullState (OB5.sig 44) raw)) := by
    rw [multiplicationPacked425, run_append (Shadow20.MergeCut.forward true), List.take_nil, List.drop_nil]
  have packedEq : multiplicationPacked425 [] raw =
      run (renameProgram phaseRelabel (StairPhysicalPrimitives.pack 87)) [] (run StairPhysicalLayout.phaseBMove [] (run (Shadow20.MixedWindow425.forward425 true) [] (pullState (OB5.sig 44) raw))) :=
    prefixSplit.trans ((congrArg (run WindowWalkCosts.firstPackTail []) sRefEq).trans (pack87TailRun (run (Shadow20.MixedWindow425.forward425 true) [] (pullState (OB5.sig 44) raw))))
  have refClean := ECDSAAdd.Entrant.W3_ContractsB2.ref425_all_zero x good raw stage norm holes []
  have packClean := (ECDSAAdd.Entrant.W3_ContractsB2.pack87_on_ref425 x good raw stage norm holes [] [] []).2.2.2
  rcases openingCleanMask q site clean with packed | extra
  · exact ECDSAAdd.Entrant.W3_ContractsB2.packed425_zero_b2 _ (run StairPhysicalLayout.phaseBMove [] (run (Shadow20.MixedWindow425.forward425 true) [] (pullState (OB5.sig 44) raw))) (run (Shadow20.MixedWindow425.forward425 true) [] (pullState (OB5.sig 44) raw)) [] packedEq rfl refClean packClean _ packed
  · rw [packedEq, run_preserves_outside _ [] (run StairPhysicalLayout.phaseBMove [] (run (Shadow20.MixedWindow425.forward425 true) [] (pullState (OB5.sig 44) raw))) _ (pack87AvoidsExtra _ extra)]
    rw [run_preserves_outside _ [] (run (Shadow20.MixedWindow425.forward425 true) [] (pullState (OB5.sig 44) raw)) _ (phaseMoveAvoidsExtra _ extra)]
    exact refClean _ (extraIsRefZero _ extra)



end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- MultiplicationCut79Scratch
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic MappedCompressed Secp256k1 RecordedQuantum
open StairPacket WindowFieldView
open W3_ContractsB3a

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4500000

attribute [local irreducible] run wires

private def scratchPacketWitnesses : List (Wire × Nat) :=
  [(528,1060), (529,1064), (530,1068), (1043,2311), (1556,2084), (2425,28)]

private def containsWireAt (p : Program) (item : Wire × Nat) : Bool :=
  match p[item.2]? with
  | some i => (OddFullPass.instrWiresList i).contains item.1
  | none => false

private theorem wireOfWitness {p : Program} {q : Wire} {k : Nat}
    (checked : containsWireAt p (q,k) = true) : q ∈ wires p := by
  unfold containsWireAt at checked
  cases h : p[k]? with
  | none => simp only [h, Bool.false_eq_true] at checked
  | some i =>
    have member : (OddFullPass.instrWiresList i).contains q = true := by simpa only [h] using checked
    exact (OddFullPass.mem_wires_iff_flatMap p q).mpr
      (List.mem_flatMap.mpr ⟨i, List.mem_of_getElem? h, List.contains_iff_mem.mp member⟩)

private theorem scratchRawPacket {q : Wire} (member : q ∈ multiplicationCut79Scratch) :
    q ∈ wires (StairGroups.basePacket false 0 79) := by
  have checked : scratchPacketWitnesses.all (containsWireAt (StairGroups.basePacket false 0 79)) = true := by
    decide +kernel
  have onList : q ∈ scratchPacketWitnesses.map Prod.fst := member
  obtain ⟨⟨w,k⟩, selected, same⟩ := List.mem_map.mp onList
  change w = q at same
  subst w
  exact wireOfWitness (List.all_eq_true.mp checked (q,k) selected)

private theorem scratchWireOnSurface (q : Wire) (member : q ∈ multiplicationCut79Scratch) :
    q ∈ surface := by
  have pointwise : multiplicationCut79Scratch.all (fun w => decide
      (StairArchiveInactive.host (OB5.sig 511 (shifted (Placement5.pi 79) w)) = w)) = true := by
    decide +kernel
  have fixed := of_decide_eq_true (List.all_eq_true.mp pointwise q member)
  have placed : shifted (Placement5.pi 79) q ∈ wires (StairGroups.packet false 0 79) := by
    rw [StairGroups.packet, renameProgram_support]
    exact Finset.mem_image.mpr ⟨q, scratchRawPacket member, rfl⟩
  have tagged : OB5.sig 511 (shifted (Placement5.pi 79) q) ∈
      wires (renameProgram (OB5.sig 511) (StairGroups.packet false 0 79)) := by
    rw [renameProgram_support]
    exact Finset.mem_image.mpr ⟨_, placed, rfl⟩
  have used : q ∈ wires (StairArchiveInactive.packet false 79) := by
    rw [StairArchiveInactive.packet, StairArchiveInactive.hosts_eq, renameProgram_support]
    exact Finset.mem_image.mpr ⟨_, tagged, fixed⟩
  rw [surface]
  apply Finset.mem_union_left
  exact Finset.mem_biUnion.mpr ⟨79, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, Finset.mem_union_left _ used⟩

private theorem scratchGeometry (q : Wire) (member : q ∈ multiplicationCut79Scratch) :
    wire q = q ∧ q ≠ base 720 ∧
    q ∉ RouteA.Rolling1588.fieldR ∧ q ∉ RouteA.Rolling1588.fieldY ∧
    q ∉ wireBlock base 0 512 ++ wireBlock base 1028 512 ∧
    (q ∈ Q6EndpointCell.workIds.map base ∨ q = base 2409) := by
  have checked : ∀ q ∈ multiplicationCut79Scratch,
      wire q = q ∧ q ≠ base 720 ∧
      q ∉ RouteA.Rolling1588.fieldR ∧ q ∉ RouteA.Rolling1588.fieldY ∧
      q ∉ wireBlock base 0 512 ++ wireBlock base 1028 512 ∧
      (q ∈ Q6EndpointCell.workIds.map base ∨ q = base 2409) := by
    decide +kernel
  exact checked q member

/-- The six exceptional scratch inputs are clean on the actual odd reference cut. -/
theorem multiplicationCut79ScratchZero {origin : BasisState} (ctx : FrontierReplay1591.Context origin)
    {s : State} (frame : OCut 79 origin s) (q : Wire) (member : q ∈ multiplicationCut79Scratch) :
    s.basis q = false := by
  obtain ⟨wireFixed, notTag, noR, noY, noHistory, workOrSelector⟩ := scratchGeometry q member
  obtain ⟨_, X, Y, ideal, cutFrame, tracks⟩ := frame
  obtain ⟨raw, _, rawFrame, encoded⟩ := cutFrame
  have supported : wires (Rolling1588.allEncodeCut base 79 102) ⊆
      (wireBlock base 0 512 ++ wireBlock base 1028 512).toFinset := by
    rw [Rolling1588.allEncodeCut_support_eq]
    exact NewHistory5.allEncode_history_support base 102 (by decide)
  have clean : origin q = false := by
    rcases workOrSelector with work | selector
    · exact Q6EndpointCell.clean_of_env base origin ctx.env ctx.parity q work
    · rw [selector]
      exact ctx.hg0
  calc
    s.basis q = ideal.basis q := tracks q (scratchWireOnSurface q member) notTag
    _ = (pullState wire ideal).basis q := (congrArg ideal.basis wireFixed).symm
    _ = (run (Rolling1588.allEncodeCut base 79 102) [] raw).basis q :=
      congrArg (fun st : State => st.basis q) encoded
    _ = raw.basis q := run_preserves_outside _ [] raw q
      (fun used => noHistory (List.mem_toFinset.mp (supported used)))
    _ = origin q := rawFrame.2.2 q noR noY
    _ = false := clean



end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- MultiplicationCut79ZeroCompare
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic MappedCompressed Secp256k1 RecordedQuantum
open StairPhysicalLayout StairPacket W3_ContractsB3a

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

attribute [local irreducible] multiplicationPacked425

/-- Compare the selected clean sites without requiring a stock state match. -/
theorem multiplicationCut79CleanAgreement (x : Nat) (good : WideReference.Bounds x p)
    (raw : State) (stage : Rolling1588.Integer.Stage base true x p 45 raw.basis)
    {origin : BasisState} (ctx : FrontierReplay1591.Context origin) {r79 : State}
    (cut79 : OCutExt 79 origin r79) (q : Wire) (site : multiplication395InputSite q)
    (clean : q ∈ multiplicationCut79RecordZeros ++ multiplicationCut79Scratch) :
    r79.basis q = (multiplicationPacked425 [] raw).basis (phaseRelabel q) := by
  have b := multiplicationPacked425Clean x good raw stage q site clean
  rcases List.mem_append.mp clean with h | h
  · exact (multiplicationCut79RecordedZero cut79 q h).trans b.symm
  · exact (multiplicationCut79ScratchZero ctx cut79.ocut q h).trans b.symm



end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- MultiplicationCut79Actual
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic MappedCompressed Secp256k1 RecordedQuantum
open StairConcreteAssembly StairField13V3 StairField13V3Clean
open StairField2V3Replay StairField2V3Seg StairField2V3Entry StairField2V3ExitPlanR
open StairField2V3Delta StairField2V3Couple StairField2V3JuncRef
open StairLoanExitReachX StairLoanField7Transport StairLoanField7R
open StairPacket StockArchiveBanks ExteriorPorts WindowFieldJourney
open OddStockLockstep Rolling1588Lifetime
open W3_ContractsB3a

open private Stair44MultiplyCut.reached425
  from ECDSAAdd.Submission.Entrant.MainA


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000

attribute [local irreducible] run wires measurementCount renameProgram cut

private theorem logicalCut24Shape (k : Nat) :
    cut (xps k) 24 = StairField2V3Replay.exitReferenceOpening ++ Stair44MultiplyCut.lastRows := by
  unfold cut
  exact Stair44MultiplyCut.logical k

theorem multiplicationCut24Junction (k : Nat) {s : State} (F : ExitFrame k s) (m : List Bool) :
    ∃ root : State, StairField2V3Final.Adm StairField2V3JuncSel2.ExtraSel F.x root ∧
      run (cut (xps k) 24) m s = run (selJ0 StairField2V3Final.P) [] root := by
  let opening := StairField2V3Replay.exitReferenceOpening
  let u := run opening (m.take (measurementCount opening)) s
  let rest := m.drop (measurementCount opening)
  obtain ⟨Q, reach⟩ := Stair44MultiplyCut.reached425 k F.x
  obtain ⟨old, relation, reached⟩ := reach u u
    ⟨⟨s, F, rfl, m.take (measurementCount opening), rfl⟩, rfl⟩ rest
  have ordinary := (exitReachTransportR_best StairOpenWiring.half760 k F.x).f _ reached
  obtain ⟨root, tape, admitted, eq⟩ := StairField2V3ExitRecClose.closeRec_of
    StairField2V3JuncSel2.ExtraSel StairField2V3JuncSel2.extraSel_genuine k F.x _ ordinary
  rw [eq] at relation
  have shape : run (cut (xps k) 24) m s = run Stair44MultiplyCut.lastRows rest u := by
    rw [logicalCut24Shape, run_append StairField2V3Replay.exitReferenceOpening]
  exact ⟨root, admitted, shape.trans (relX_unique F.x 87 _ _ _ relation
    (StairField2V3JuncSel2.junc F.x root admitted [] tape))⟩

/-- The old group and unprefix identify the actual logical cut 23, with the tapes kept separate. -/
theorem multiplicationCut79ToStock23 (k : Nat) {s : State} (F : ExitFrame k s)
    (r21 : State) (u21 n79 n78 mUn : List Bool)
    (rel21 : OddRel P1Life.oddWord P1Life.oddWord r21 (run (cut (xps k) 21) u21 s)) :
    let p79 := liftF (WindowFieldCosts.ogroup false 79 6)
    let p78 := liftF (WindowFieldCosts.ogroup false 1 78)
    let un := StairSchedule.fieldRename FourScratchWindow.unprefix
    let u22 := joinTapes (cut (xps k) 21) u21 (joinTapes p79 n79 n78)
    let u23 := joinTapes (cut (xps k) 22) u22 mUn
    OddRel P1Life.oddWord P1Life.oddWord
      (run un mUn (run p78 n78 (run p79 n79 r21)))
      (run (cut (xps k) 23) u23 s) := by
  intro p79 p78 un u22 u23
  have step := multiplicationStockGroup84 k F r21 u21 (joinTapes p79 n79 n78) rel21
  rw [_root_.ECDSAAdd.Entrant.W3_ContractsB3.multiplicationReferenceGroup84Split, joined] at step
  exact multiplicationStockUnprefix k s _ u22 mUn step




end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- MultiplicationCut79Quiet
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic MappedCompressed Secp256k1 RecordedQuantum
open StairConcreteAssembly StairField13V3 StairField13V3Clean StairField2V3Seg
open StairField2V3Entry StairField2V3RecScratch StairOuterPlacement StairPhysicalLayout
open StairPacket WindowFieldCosts WindowFieldMask WindowFieldView ExteriorPorts
open W3_ContractsB3a OddStockLockstep

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

attribute [local irreducible] run wires measurementCount renameProgram cut
private theorem quietGeometry (q : Wire) (member : q ∈ multiplicationCut79Quiet) :
    let w := OB5.sig 511 q
    ((411 ≤ w ∧ w ≤ 526) ∨ (1439 ≤ w ∧ w ≤ 1555)) ∧
    ¬ Placement5.zeroRegion (w - 16) ∧
    q ∉ StairSchedule.exclusiveRoles ∧ q ∉ hosts 87 ∧
    Prefix1590.borrow q = q ∧ StairWireCheck.fpSup q = false ∧ notRY q = true := by
  have scan : multiplicationCut79Quiet.all (fun q =>
      let w := OB5.sig 511 q
      decide ((((411 ≤ w ∧ w ≤ 526) ∨ (1439 ≤ w ∧ w ≤ 1555)) ∧
        ¬ (Placement5.workRegion (w - 16) ∨ Placement5.holeRegion (w - 16)) ∧
        q ∉ StairSchedule.exclusiveRoles ∧ q ∉ hosts 87 ∧
        Prefix1590.borrow q = q ∧ StairWireCheck.fpSup q = false ∧ notRY q = true))) = true := by
    decide +kernel
  unfold Placement5.zeroRegion
  exact of_decide_eq_true (List.all_eq_true.mp scan q member)

private theorem outsideEarlyCover (j w : Nat) (bound : j ≤ 78)
    (band : (411 ≤ w ∧ w ≤ 526) ∨ (1439 ≤ w ∧ w ≤ 1555)) : inCoverB j w = false := by
  have w16 : 16 ≤ w := band.elim
    (fun h => Nat.le_trans (by decide : 16 ≤ 411) h.1)
    (fun h => Nat.le_trans (by decide : 16 ≤ 1439) h.1)
  unfold inCoverB
  rw [decide_eq_true w16, Bool.true_and]
  apply decide_eq_false_iff_not.mpr
  intro covered
  change w - 16 = 2400 ∨ w - 16 = 2409 ∨ w - 16 = 2410 ∨ w - 16 = 1797 ∨
    w - 16 = 1540 ∨ w - 16 = 1541 ∨
    (512 ≤ w - 16 ∧ w - 16 < 769) ∨ (770 ≤ w - 16 ∧ w - 16 < 1028) ∨
    (2056 ≤ w - 16 ∧ w - 16 < 2313) ∨
    (5 * j ≤ w - 16 ∧ w - 16 < 5 * j + 5) ∨
    (1028 + 5 * j ≤ w - 16 ∧ w - 16 < 1028 + 5 * j + 5) at covered
  rcases covered with ctl | g | parity | carry | mask | flag | work | work | work | history | history <;>
    rcases band with ⟨lo, hi⟩ | ⟨lo, hi⟩ <;> omega

private theorem quietPacket (q : Wire) (member : q ∈ multiplicationCut79Quiet)
    (j : Nat) (bound : j ≤ 78) : q ∉ wires (opk false j) := by
  obtain ⟨band, region, role, host, _, _, _⟩ := quietGeometry q member
  let w := OB5.sig 511 q
  change (411 ≤ w ∧ w ≤ 526) ∨ (1439 ≤ w ∧ w ≤ 1555) at band
  have h16 : 16 ≤ w := band.elim
    (fun h => Nat.le_trans (by decide : 16 ≤ 411) h.1)
    (fun h => Nat.le_trans (by decide : 16 ≤ 1439) h.1)
  have fixed : StairArchiveInactive.host q = q :=
    WindowFieldView.rebinder_fix _ _ _ role host
  have fixedInv : StairArchiveInactive.host.symm q = q :=
    StairArchiveInactive.host.injective ((StairArchiveInactive.host.apply_symm_apply q).trans fixed.symm)
  have back : StairArchiveInactive.preimage j q = w := by
    rw [StairArchiveInactive.preimage, fixedInv]
    change (shifted (Placement5.pi j)).symm w = w
    apply (shifted (Placement5.pi j)).injective
    rw [Equiv.apply_symm_apply]
    have wid : base (w - 16) = w := Nat.sub_add_cancel h16
    conv_rhs => rw [← wid]
    rw [shifted_base, Placement5.pi_outside j (w - 16) (by omega) region]
    exact wid.symm
  have off := outsideEarlyCover j w bound band
  intro use
  apply not_mem_cover_of_inCoverB j w off
  rw [← back]
  exact StairArchiveInactive.original false j (by omega) (WindowFieldCosts.ot_opk_sub false j use)

theorem multiplicationCut79QuietGroup (q : Wire) (member : q ∈ multiplicationCut79Quiet) :
    q ∉ wires (ogroup false 1 78) := by
  have avoid (n : Nat) : ∀ j, j + n ≤ 79 →
      q ∉ wires (PacketSequence.program false (opk false) j n) := by
    induction n with
    | zero => intro j _; simp [PacketSequence.program, wires]
    | succ n ih =>
      intro j bound used
      simp only [PacketSequence.program, Bool.false_eq_true, if_false, wires_append, Finset.mem_union] at used
      rcases used with tail | head
      · exact ih (j + 1) (by omega) tail
      · exact quietPacket q member j (by omega) head
  exact avoid 78 1 (by decide)

private theorem fieldRenameAsLift (P : Program) :
    StairSchedule.fieldRename P = liftF (renameProgram Prefix1590.borrow P) := by
  unfold liftF
  rw [renameProgram_comp]
  congr 1
  symm
  exact (renameProgram_congr_support _ id P (fun q _ => by
    change Prefix1590.borrow (Prefix1590.borrow q) = q
    unfold Prefix1590.borrow
    exact Equiv.swap_apply_self _ _ _)).trans (StairField2V3Win.renameProgram_id' _)

private theorem quietUnprefix (q : Wire) (member : q ∈ multiplicationCut79Quiet) :
    q ∉ wires (renameProgram Prefix1590.borrow FourScratchWindow.unprefix) := by
  have scan : StairWireCheck.allSites
      (fun w => !(StairLoan.maskOf multiplicationCut79Quiet).testBit (Prefix1590.borrow w))
      FourScratchWindow.unprefix = true := by decide +kernel
  rw [renameProgram_support, Finset.mem_image]
  rintro ⟨w, hw, rfl⟩
  exact StairLoan.not_mem_of_maskOf
    ((Bool.not_eq_true' _).mp (StairWireCheck.allSites_sound _ _ scan w hw)) member

private theorem quietFirst (q : Wire) (member : q ∈ multiplicationCut79Quiet) :
    q ∉ wires (renameProgram Prefix1590.borrow (Rolling1588.placedFirstPacket false)) := by
  obtain ⟨_, _, _, _, fixed, notFp, _⟩ := quietGeometry q member
  rw [renameProgram_support, Finset.mem_image]
  rintro ⟨w, hw, eq⟩
  have same := Prefix1590.borrow.injective (eq.trans fixed.symm)
  have active := StairWireCheck.allSites_sound _ _ StairFirstPacketKernel.passSup_false w hw
  exact Bool.false_ne_true (notFp.symm.trans (same ▸ active))

theorem multiplicationCut79QuietOutsideRY (q : Wire) (member : q ∈ multiplicationCut79Quiet) :
    q ∉ ryWires := (notRY_iff q).mp (quietGeometry q member).2.2.2.2.2.2

theorem multiplicationCut79UnprefixBit (s : State) (m : List Bool)
    (q : Wire) (member : q ∈ multiplicationCut79Quiet) :
    (pullIn (run (StairSchedule.fieldRename FourScratchWindow.unprefix) m s)).basis q = (pullIn s).basis q := by
  rw [fieldRenameAsLift, pullIn_liftF]
  exact run_preserves_outside _ m (pullIn s) q (quietUnprefix q member)

theorem multiplicationCut79FirstBit (s : State) (m : List Bool)
    (q : Wire) (member : q ∈ multiplicationCut79Quiet) :
    (pullIn (run (StairSchedule.fieldRename (Rolling1588.placedFirstPacket false)) m s)).basis q =
      (pullIn s).basis q := by
  rw [fieldRenameAsLift, pullIn_liftF]
  exact run_preserves_outside _ m (pullIn s) q (quietFirst q member)






end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- MultiplicationCut79QuietActual
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic MappedCompressed Secp256k1 RecordedQuantum
open StairConcreteAssembly StairField13V3 StairField13V3Clean StairField2V3Seg
open StairField2V3Entry StairField2V3RecScratch StairOuterPlacement StairPhysicalLayout
open StairPacket StockArchiveBanks WindowFieldCosts WindowFieldMask WindowFieldJourney ExteriorPorts
open W3_ContractsB3a OddStockLockstep

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4500000

attribute [local irreducible] run wires measurementCount renameProgram cut

private theorem quietAfterGroup (r : State) (q : Wire) (member : q ∈ multiplicationCut79Quiet) :
    (pullIn (run (liftF (ogroup false 1 78)) [] r)).basis q = (pullIn r).basis q :=
  (congrArg (fun st : State => st.basis q) (pullIn_liftF (ogroup false 1 78) [] r)).trans
    (run_preserves_outside _ [] (pullIn r) q (multiplicationCut79QuietGroup q member))

private theorem quietAfterUnprefix (r : State) (q : Wire) (member : q ∈ multiplicationCut79Quiet) :
    (pullIn r).basis q =
      (pullIn (run (StairSchedule.fieldRename FourScratchWindow.unprefix) []
        (run (liftF (ogroup false 1 78)) [] r))).basis q :=
  (quietAfterGroup r q member).symm.trans
    (multiplicationCut79UnprefixBit (run (liftF (ogroup false 1 78)) [] r) [] q member).symm

private theorem quietAcrossStock (odd stock : State) (agreement : AgreeRY odd stock)
    (q : Wire) (member : q ∈ multiplicationCut79Quiet) :
    (pullIn odd).basis q =
      (pullIn (run (StairSchedule.fieldRename (Rolling1588.placedFirstPacket false)) [] stock)).basis q :=
  ((pullIn_agreeRY agreement).2 q (multiplicationCut79QuietOutsideRY q member)).trans
    (multiplicationCut79FirstBit stock [] q member).symm

private theorem quietAfterPacket (r b23 : State)
    (relation : OddRel P1Life.oddWord P1Life.oddWord
      (run (StairSchedule.fieldRename FourScratchWindow.unprefix) []
        (run (liftF (ogroup false 1 78)) [] r)) b23) :
    ∀ q ∈ multiplicationCut79Quiet,
      (pullIn r).basis q =
        (pullIn (run (StairSchedule.fieldRename (Rolling1588.placedFirstPacket false)) [] b23)).basis q := by
  intro q member
  exact (quietAfterUnprefix r q member).trans (quietAcrossStock _ b23 relation.1 q member)

private theorem runActualFirstPacket (k : Nat) (s : State) (t : List Bool) :
    run (cut (xps k) 24) (joinTapes (cut (xps k) 23) t []) s =
      run (StairSchedule.fieldRename (Rolling1588.placedFirstPacket false)) [] (run (cut (xps k) 23) t s) := by
  let fp := StairSchedule.fieldRename (Rolling1588.placedFirstPacket false)
  have shape : cut (xps k) 24 = cut (xps k) 23 ++ fp := by
    rw [cut_succ (xps k) 23 (xL k 23 (by decide))]
    rfl
  exact (congrArg (fun circuit => run circuit (joinTapes (cut (xps k) 23) t []) s) shape).trans
    (joined (cut (xps k) 23) fp t [] s)

theorem multiplicationQuietAtLogicalCut24 (k : Nat) {s : State} (F : ExitFrame k s)
    (r21 : State) (u21 n79 : List Bool)
    (rel21 : OddRel P1Life.oddWord P1Life.oddWord r21 (run (cut (xps k) 21) u21 s)) :
    let r79 := run (liftF (ogroup false 79 6)) n79 r21
    ∃ u24, ∀ q ∈ multiplicationCut79Quiet,
      (pullIn r79).basis q = (pullIn (run (cut (xps k) 24) u24 s)).basis q := by
  intro r79
  let p79 := liftF (ogroup false 79 6)
  let u22 := joinTapes (cut (xps k) 21) u21 (joinTapes p79 n79 [])
  let u23 := joinTapes (cut (xps k) 22) u22 []
  let b23 := run (cut (xps k) 23) u23 s
  have rel23 := multiplicationCut79ToStock23 k F r21 u21 n79 [] [] rel21
  have quiet := quietAfterPacket r79 b23 rel23
  have logical := runActualFirstPacket k s u23
  exact ⟨joinTapes (cut (xps k) 23) u23 [], fun q member =>
    (quiet q member).trans (congrArg (fun b : State => (pullIn b).basis q) logical.symm)⟩



end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- MultiplicationCut79JunctionPack
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic MappedCompressed Secp256k1 RecordedQuantum
open StairConcreteAssembly StairField13V3 StairField13V3Clean
open StairField2V3Seg StairField2V3Entry StairField2V3Couple StairField2V3JuncRef
open StairPacket Rolling1588Lifetime

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

attribute [local irreducible] run renameProgram measurementCount
  Rolling1588TickGap.forward WindowWalkCosts.firstPackHead WindowWalkCosts.firstPackTail
  StockWalkPrefix.regular

private theorem runAppendNil (a b : Program) (s : State) :
    run (a ++ b) [] s = run b [] (run a [] s) := by
  rw [run_append a b, List.take_nil, List.drop_nil]

private theorem firstPackPull (root : State) :
    pullState phaseHost (run (selJ0 StairField2V3Final.P) [] root) =
      run checkpointPrimitives.firstPack [] (pullState phaseHost root) := by
  exact run_rename phaseHost phaseHost.injective checkpointPrimitives.firstPack [] root

private theorem firstPackSplice (q : Program) (start : State) :
    run checkpointPrimitives.firstPack [] (run q [] start) =
      run WindowWalkCosts.firstPackTail [] (run (q ++ WindowWalkCosts.firstPackHead) [] start) := by
  have split := congrArg (fun circuit => run circuit [] (run q [] start)) WindowWalkCosts.firstPack_split
  have tail := runAppendNil WindowWalkCosts.firstPackHead WindowWalkCosts.firstPackTail (run q [] start)
  have head := runAppendNil q WindowWalkCosts.firstPackHead start
  exact split.trans (tail.trans (congrArg (run WindowWalkCosts.firstPackTail []) head.symm))

private theorem admittedStageOne (x : Nat) (root : State)
    (admitted : StairField2V3Final.Adm StairField2V3JuncSel2.ExtraSel x root) :
    ∃ (one : State) (tape : List Bool), Rolling1588.Integer.Stage base true x p 1 one.basis ∧
      pullState phaseHost root = run (Rolling1588TickGap.forward true 1 424) tape one := by
  obtain ⟨one, tape, atOne, started⟩ := admitted.2.2.2
  exact ⟨one, tape, Rolling1588.Integer.stage_one base true x p one atOne, started⟩

private theorem recoveredCanonicalStart (x : Nat) (good : WideReference.Bounds x p) (root : State)
    (admitted : StairField2V3Final.Adm StairField2V3JuncSel2.ExtraSel x root) :
    ∃ raw : State, Rolling1588.Integer.Stage base true x p 45 raw.basis ∧
      pullState phaseHost root =
        run (Rolling1588TickGap.forward true 45 380) [] (pullState (OB5.sig 44) raw) := by
  obtain ⟨one, tape, stage, start⟩ := admittedStageOne x root admitted
  exact ⟨StockWalkPrefix.regular true one [], StockWalkEndpoints.endpoint_stage true x good one stage,
    start.trans (StockWalkEndpoints.decompose_true x good one tape stage)⟩

theorem multiplicationPackJunctionFromStage45 (x : Nat) (good : WideReference.Bounds x p) (root : State)
    (admitted : StairField2V3Final.Adm StairField2V3JuncSel2.ExtraSel x root) :
    ∃ raw : State, Rolling1588.Integer.Stage base true x p 45 raw.basis ∧
      pullState phaseHost (run (selJ0 StairField2V3Final.P) [] root) =
        run WindowWalkCosts.firstPackTail []
          (run (Rolling1588TickGap.forward true 45 380 ++ WindowWalkCosts.firstPackHead) []
            (pullState (OB5.sig 44) raw)) := by
  obtain ⟨raw, stage, front⟩ := recoveredCanonicalStart x good root admitted
  have start := congrArg (run checkpointPrimitives.firstPack []) front
  have suffix := firstPackSplice (Rolling1588TickGap.forward true 45 380) (pullState (OB5.sig 44) raw)
  exact ⟨raw, stage, (firstPackPull root).trans (start.trans suffix)⟩



end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- MultiplicationCut79Stock
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic MappedCompressed Secp256k1 RecordedQuantum
open StairConcreteAssembly StairField13V3 StairField13V3Clean
open StairField2V3Replay StairField2V3Seg StairField2V3Entry StairField2V3ExitPlanR
open StairField2V3Delta StairField2V3Couple StairField2V3JuncRef
open StairLoanExitReachX StairLoanField7Transport StairLoanField7R
open StairPacket StockArchiveBanks ExteriorPorts WindowFieldJourney
open OddStockLockstep Rolling1588Lifetime
open W3_ContractsB3a

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000

attribute [local irreducible] run wires measurementCount renameProgram cut

/-- Read the recovered multiplication stock state before its 87-row unpack. -/
theorem multiplicationCut24PackedStock (k : Nat) {s : State} (F : ExitFrame k s) (m : List Bool) :
    ∃ raw : State, Rolling1588.Integer.Stage base true F.x p 45 raw.basis ∧
      pullState phaseHost (run (cut (xps k) 24) m s) =
        run WindowWalkCosts.firstPackTail []
          (run (Rolling1588TickGap.forward true 45 380 ++ WindowWalkCosts.firstPackHead) []
            (pullState (OB5.sig 44) raw)) := by
  obtain ⟨root, admitted, cutEq⟩ := multiplicationCut24Junction k F m
  obtain ⟨raw, stage, packedEq⟩ := multiplicationPackJunctionFromStage45 F.x
    (StockWalkEndpoints.bounds F.x F.x_pos F.x_lt) root admitted
  exact ⟨raw, stage, (congrArg (pullState phaseHost) cutEq).trans packedEq⟩



end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- MultiplicationCut79Exterior
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic MappedCompressed Secp256k1 RecordedQuantum
open StairConcreteAssembly StairField13V3 StairField13V3Clean StairField2V3Seg
open StairField2V3Entry StairField2V3RecScratch StairOuterPlacement StairPhysicalLayout
open StairPacket StockArchiveBanks WindowFieldCosts WindowFieldMask WindowFieldJourney ExteriorPorts
open W3_ContractsB3a OddStockLockstep

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4500000

attribute [local irreducible] run wires measurementCount renameProgram cut multiplicationPacked425

private theorem quietPackedBit {rows : Nat → Nat} (r79 logical stock packed : State)
    (fit : Fits rows (initialCode true) (pullState phaseRelabel packed) (pullState phaseRelabel stock))
    (matched : pullState Rolling1588Lifetime.phaseHost logical = stock) (q : Wire) (outside : q ∉ allBanks)
    (preserved : (pullIn r79).basis q = (pullIn logical).basis q) :
    (pullIn r79).basis q = packed.basis (phaseRelabel q) :=
  preserved.trans ((pullIn_basis_eq_phaseHost_relabel logical q).trans
    ((congrArg (fun st : State => st.basis (phaseRelabel q)) matched).trans (fit.outside q outside).symm))

private theorem actualOddCut79 (k : Nat) {s : State} (F : ExitFrame k s) (r21 : State) (u21 n79 : List Bool)
    (rel21 : OddRel P1Life.oddWord P1Life.oddWord r21 (run (cut (xps k) 21) u21 s)) :
    ∃ origin : BasisState, FrontierReplay1591.Context origin ∧
      OCutExt 79 origin (pullIn (run (liftF (ogroup false 79 6)) n79 r21)) := by
  obtain ⟨origin, ctx, enabled, _, cut85, _, _, _⟩ := multiplicationStockCut21Ready k F r21 u21 rel21
  refine ⟨origin, ctx, ?_⟩
  rw [pullIn_liftF]
  exact oselected_ext false 79 6 (by decide) (by decide) origin ctx enabled _ n79 cut85

private def nativePackedStock (raw : State) : State :=
  run WindowWalkCosts.firstPackTail []
    (run (Rolling1588TickGap.forward true 45 380 ++ WindowWalkCosts.firstPackHead) []
      (pullState (OB5.sig 44) raw))

private theorem nilPackedFit (x : Nat) (good : WideReference.Bounds x p) (raw : State)
    (stage : Rolling1588.Integer.Stage base true x p 45 raw.basis) :
    Fits (fieldRows (StockRowVector.rows x p)) (initialCode true)
      (pullState phaseRelabel (multiplicationPacked425 [] raw)) (pullState phaseRelabel (nativePackedStock raw)) := by
  have pair := multiplicationPacked425Pair x good raw stage (StockNativeCompare.normalized true x good) []
  have fit := multiplicationPacked425FitsFromPair x _ _ _ pair
  simpa only [List.drop_nil, nativePackedStock] using fit

private theorem exteriorAtPackedStock (x : Nat) (good : WideReference.Bounds x p) (raw : State)
    (stage : Rolling1588.Integer.Stage base true x p 45 raw.basis) (r79 logical : State)
    {origin : BasisState} (ctx : FrontierReplay1591.Context origin) (frame : OCutExt 79 origin (pullIn r79))
    (matchStock : pullState Rolling1588Lifetime.phaseHost logical = nativePackedStock raw)
    (quiet : ∀ q ∈ multiplicationCut79Quiet, (pullIn r79).basis q = (pullIn logical).basis q) :
    ∀ q : Wire, multiplication395InputSite q → q ∉ allBanks →
      (pullIn r79).basis q = (multiplicationPacked425 [] raw).basis (phaseRelabel q) := by
  intro q site outside
  have zero := multiplicationCut79CleanAgreement x good raw stage ctx frame q site
  rcases multiplicationCut79Classify q site outside with record | scratch | still
  · exact zero (List.mem_append_left _ record)
  · exact zero (List.mem_append_right _ scratch)
  · exact quietPackedBit r79 logical (nativePackedStock raw) (multiplicationPacked425 [] raw)
      (nilPackedFit x good raw stage) matchStock q outside (quiet q still)

/-- The actual odd reference at cut 79 agrees with one canonical packed 425 witness on all required input sites. -/
theorem multiplicationActualCut79Packed425 (k : Nat) {s : State} (F : ExitFrame k s)
    (r21 : State) (u21 n79 : List Bool)
    (rel21 : OddRel P1Life.oddWord P1Life.oddWord r21 (run (cut (xps k) 21) u21 s)) :
    let r79 := run (liftF (ogroup false 79 6)) n79 r21
    let rows := ExteriorPorts.fieldRows (StockRowVector.rows F.x p)
    ∃ raw : State, Rolling1588.Integer.Stage base true F.x p 45 raw.basis ∧
      let u425 := multiplicationPacked425 [] raw
      (∀ q : Wire, multiplication395InputSite q → q ∉ allBanks →
        (pullIn r79).basis q = u425.basis (phaseRelabel q)) ∧
      (∀ j ∈ ({80, 83} : Finset Nat),
        byteFrame j (rows j) (StairArchiveRelease.outputCols (StairArchiveNativeCut.leave true))
          (pullState phaseRelabel u425)) := by
  intro r79 rows
  obtain ⟨origin, ctx, cut79⟩ := actualOddCut79 k F r21 u21 n79 rel21
  obtain ⟨u24, quiet⟩ := multiplicationQuietAtLogicalCut24 k F r21 u21 n79 rel21
  obtain ⟨raw, stage, matched⟩ := multiplicationCut24PackedStock k F u24
  have good := StockWalkEndpoints.bounds F.x F.x_pos F.x_lt
  exact ⟨raw, stage, exteriorAtPackedStock F.x good raw stage r79 (run (cut (xps k) 24) u24 s)
    ctx cut79 matched quiet,
    multiplicationCut79HighBytes F.x good raw stage (StockNativeCompare.normalized true F.x good) []⟩



end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- MultiplicationFieldReturn
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open private OddStockLockstep.mul_cut23_frame OddStockLockstep.exitFirstBefore_xps
  OddStockLockstep.exitFirstRolesAfter_xps from ECDSAAdd.Submission.Entrant.MainA


open private OddStockLockstep.regValue_run_disjoint_R_mul OddStockLockstep.regValue_pull_put_eq_R
  from ECDSAAdd.Submission.Entrant.MainA

theorem multiplicationFirstLogical24 (k : Nat) {s : State} (F : ExitFrame k s)
    (a23 : State) (u23 mFp : List Bool)
    (hrel23 : OddRel P1Life.oddWord P1Life.oddWord a23 (run (cut (xps k) 23) u23 s)) :
    let u24 := joinTapes (cut (xps k) 23) u23 mFp
    let a24 := run (StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf false)) mFp a23
    AgreeOutsideR a24 (run (cut (xps k) 24) u24 s) ∧
      regValue fieldR a24.basis = P1Life.oddWord (F.Y * (F.x : Fp) / 2) := by
  intro tape24 a24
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
  -- Piece 24: `renameProgram phaseHost checkpointPrimitives.firstUnpack` (disjoint from `fieldR`!)
  let u24 := WindowFieldJourney.joinTapes (cut (xps k) 23) u23 mFp
  have hb24_eq : run (StairSchedule.fieldRename (Rolling1588.placedFirstPacket false)) mFp (run (cut (xps k) 23) u23 s) =
      run (cut (xps k) 24) u24 s := by
    have hc24 : cut (xps k) 24 = cut (xps k) 23 ++ StairSchedule.fieldRename (Rolling1588.placedFirstPacket false) := by
      rw [cut_succ (xps k) 23 (xL k 23 (by decide))]; rfl
    rw [hc24, WindowFieldJourney.joined]
  rw [hb24_eq] at ha24_agR
  let PFu := renameProgram Rolling1588Lifetime.phaseHost WindowWalkCosts.firstUnpackHead
  let m25 : List Bool := []
  -- Relate `run (renameProgram phaseHost firstUnpackHead) m25 (run (cut (xps k) 24) u24 s)` to `run oldMulHead425 u25_H s`!
  let u25_H := WindowFieldJourney.joinTapes (Stair44Kernel.mulLead ++ StairHostsSchedule.exitFieldHosted checkpointPrimitives hostPlan) u24 m25
  have hold25 : run WindowMiddleContract.oldMulHead425 u25_H s =
      run PFu m25 (run (cut (xps k) 24) u24 s) := by
    have hsh : WindowMiddleContract.oldMulHead425 =
        (Stair44Kernel.mulLead ++ StairHostsSchedule.exitFieldHosted checkpointPrimitives hostPlan) ++ PFu := rfl
    have hlead : run (Stair44Kernel.mulLead ++ StairHostsSchedule.exitFieldHosted checkpointPrimitives hostPlan) u24 s =
        run (Stair44MultiplyCut.beforeClose hostPlan) u24 s := by
      rw [Stair44MultiplyCut.beforeClose, run_append, run_append, WindowStockHead.countM, WindowStockHead.leadM k F]
    rw [hsh, WindowFieldJourney.joined, hlead, ← Stair44MultiplyCut.selected k hostPlan]
    exact congrArg (run PFu m25)
      (by unfold cut; exact Stair44HostedCut.exit k 24 s ⟨F⟩ u24)
  -- Identify `Y0 / 2 * F.x = F.Y * F.x / 2` via `Stair44Kernel.mul_run` + `centerWord_injective`!
  have hY0_eq : Y0 / 2 * (F.x : Fp) = F.Y * (F.x : Fp) / 2 := by
    have hb24_R : regValue fieldR (run (cut (xps k) 24) u24 s).basis = centerWord (Y0 / 2 * (F.x : Fp)) := by
      rw [← hb24_eq]
      have h1 := hfp23.2.2.2.1
      rw [hV_eq] at h1
      exact h1
    have hb25_R : regValue fieldR (run WindowMiddleContract.oldMulHead425 u25_H s).basis = centerWord (Y0 / 2 * (F.x : Fp)) := by
      rw [hold25, OddStockLockstep.regValue_run_disjoint_R_mul PFu firstUnpackHead_notFieldR m25]
      exact hb24_R
    let mFull := WindowFieldJourney.joinTapes WindowMiddleContract.oldMulHead425 u25_H []
    have hfull_R1 : regValue fieldR (run (Stair44Kernel.multiplication k) mFull s).basis = centerWord (Y0 / 2 * (F.x : Fp)) := by
      rw [WindowMiddleContract.old_mul_head_split425 k, WindowFieldJourney.joined,
          OddStockLockstep.regValue_run_disjoint_R_mul _ (mulRawTail425_notFieldR k) []]
      exact hb25_R
    have hfull_R2 : regValue fieldR (run (Stair44Kernel.multiplication k) mFull s).basis = centerWord (F.Y * (F.x : Fp) / 2) := by
      have hpk_notR : ParityXExitInverse23Kernel.pkP ∉ fieldR := (notFieldR_iff _).mp (by decide)
      rw [Stair44Kernel.mul_run k F mFull,
          StairCallerReplay.hostedExit_pw Stair44Kernel.hostReplay k F.k_lt F.sharedNodup F.historyAbove
            F.selectorsAway F.transcript F.x F.Y F.x_pos F.x_lt s mFull F.input F.selectorG_zero F.selectorS_zero]
      have hkx := (ParityXExitInverse23Kernel.kernelX_correct k F.k_lt F.sharedNodup F.historyAbove
        F.selectorsAway F.transcript F.x F.Y F.x_pos F.x_lt s mFull F.input F.selectorG_zero F.selectorS_zero).2.1
      have hnum_eq : skywalkArithmeticNumerator base = fieldR := rfl
      rw [hnum_eq] at hkx
      exact (OddStockLockstep.regValue_pull_put_eq_R _ outMap_symm_fix_fieldR _ _ hpk_notR _).trans hkx
    exact centerWord_injective (hfull_R1.symm.trans hfull_R2)
  refine ⟨ha24_agR, ?_⟩
  have before := hfp23.2.1
  rw [hV_eq] at before
  rw [←hY0_eq]
  exact before


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- MultiplicationPacketTracked
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open private OddStockLockstep.mul_cut23_frame OddStockLockstep.exitFirstBefore_xps
  OddStockLockstep.exitFirstRolesAfter_xps from ECDSAAdd.Submission.Entrant.MainA



theorem multiplicationFirstTracked (k : Nat) {s : State} (F : ExitFrame k s)
    (a w : State) (u23 mFp : List Bool) (rows : Nat → Nat) (code : Nat → CodecBitSliceVerify.Cols)
    (fit : Fits78 rows code (pullIn a) (pullIn w))
    (rel : OddRel P1Life.oddWord P1Life.oddWord w (run (cut (xps k) 23) u23 s)) :
    Fits78 rows code
      (pullIn (run (StairSchedule.fieldRename (firstPacketQ1524 false)) mFp a))
      (pullIn (run (StairSchedule.fieldRename
        (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf false)) mFp w)) ∧
    (∀ q ∈ diff395,
      (pullIn (run (StairSchedule.fieldRename (firstPacketQ1524 false)) mFp a)).basis q = (pullIn a).basis q ∧
        (pullIn (run (StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf false)) mFp w)).basis q =
        (pullIn w).basis q) := by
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
  exact _root_.ECDSAAdd.Entrant.W3_ContractsB3.firstFitsTracked false true origin ctx en F.x F.x_lt tr P23.1 P23.2 hz23 a w
    (run (cut (xps k) 23) u23 s) s23 mFp rows code fit rel.1 hfr23 hpb_fp
    (rel.2.1 _ hb23_vals.1) (rel.2.2 _ hb23_vals.2) hcleanIn23 hcleanOut23

open private ECDSAAdd.Entrant.W3_ContractsB3.borrowedBoundary
  ECDSAAdd.Entrant.W3_ContractsB3.protectedPacketSite
  ECDSAAdd.Entrant.W3_ContractsB3.protectedPacketSites
  ECDSAAdd.Entrant.W3_ContractsB3.packetBoundaryProgram
  ECDSAAdd.Entrant.W3_ContractsB3.packetBoundarySupport
  from ECDSAAdd.Submission.Entrant.Wave3Initial

theorem multiplicationUnprefixKeepsDiff (s : State) (m : List Bool) (q : Wire) (mem : q ∈ diff395) :
    (pullIn (run (StairSchedule.fieldRename FourScratchWindow.unprefix) m s)).basis q = (pullIn s).basis q := by
  rw [ECDSAAdd.Entrant.W3_ContractsB3.borrowedBoundary, StairField2V3RecScratch.pullIn_liftF]
  apply run_preserves_outside
  rw [renameProgram_support]
  intro h
  obtain ⟨w,use,rfl⟩ := Finset.mem_image.mp h
  have away := StairWireCheck.allSites_sound _ _ (ECDSAAdd.Entrant.W3_ContractsB3.packetBoundarySupport false) w
    (show w ∈ wires (ECDSAAdd.Entrant.W3_ContractsB3.packetBoundaryProgram false) from use)
  have prot := ECDSAAdd.Entrant.W3_ContractsB3.protectedPacketSite _ (Or.inr (Or.inl mem))
  exact Bool.false_ne_true (((Bool.not_eq_true' _).mp away).symm.trans (List.contains_iff_mem.mpr prot))



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- MultiplicationActualPhysical79
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open W3_ContractsB2 WindowFieldView ExteriorPorts




theorem multiplicationActualPhysical79 (k : Nat) {s : State} (F : ExitFrame k s)
    (a21 r21 : State) (u21 m79 mWalk : List Bool)
    (rb : ∀ j ∈ bankIds, fieldRows (StockRowVector.rows F.x p) j < 63145)
    (history : ∀ j ∈ bankIds, ArchiveStockRows.Chronology (5 * j - 5) F.x p (fieldRows (StockRowVector.rows F.x p) j))
    (fit : Fits (fieldRows (StockRowVector.rows F.x p)) (lateRowsCode false) (pullIn a21) (pullIn r21))
    (rel : OddRel P1Life.oddWord P1Life.oddWord r21 (run (cut (xps k) 21) u21 s)) :
    let a79 := run (liftF row395PacketsMul) m79 a21
    Multiplication395Raw F.x (pullIn a79) (pullIn (run (liftF multiplicationWalk425To395) mWalk a79)) := by
  intro a79
  let rows := fieldRows (StockRowVector.rows F.x p)
  obtain ⟨origin, ctx, en, tr, cut85, tag85, ready85, _⟩ := multiplicationStockCut21Ready k F r21 u21 rel
  have sign84 := _root_.ECDSAAdd.Entrant.W3_ContractsB3.multiplicationRow84Sign F.x rows rb history origin ctx tr (pullIn a21) (pullIn r21) fit cut85.ocut ready85
  obtain ⟨n79, step79, _⟩ := row395_step_fits false F.x rows rb origin ctx en tr history m79
    (pullIn a21) (pullIn r21) fit cut85 tag85 sign84
  let r79 := run (liftF (WindowFieldCosts.ogroup false 79 6)) n79 r21
  have fit79 : Fits rows (midCode78 false) (pullIn a79) (pullIn r79) := by
    change Fits rows _ (pullIn (run (liftF row395PacketsMul) m79 a21))
      (pullIn (run (liftF (WindowFieldCosts.ogroup false 79 6)) n79 r21))
    rw [pullIn_liftF, pullIn_liftF]
    exact step79
  obtain ⟨raw, stage, reference, _⟩ := multiplicationActualCut79Packed425 k F r21 u21 n79 rel
  have good := StockWalkEndpoints.bounds F.x F.x_pos F.x_lt
  have norm := StockNativeCompare.normalized true F.x good
  obtain ⟨_,_,phys,⟨p395,p425⟩,sign,hosts,ext,_⟩ :=
    mixedTrue395_pack_state F.x good raw stage norm (stage45_clear01 F.x raw stage) [] [] [] mWalk
  have high := multiplicationPacked425HighBytes F.x good raw stage norm []
  exact multiplication395RawFromPackedReference F.x rows a79 r79 (multiplicationPacked425 [] raw) _
    mWalk fit79 phys (p395.trans p425.symm) ext hosts sign reference high


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- MultiplicationEarlyTracked
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairPhysicalLayout StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldView WindowFieldJourney OddStockLockstep
open W3_Roles W3_Walk395 W3_Assembly W3_ContractsB3a

open private OddStockLockstep.odd_cut_tagReady OddStockLockstep.odd_cut_signReady
  OddStockLockstep.sign_cut_sites_off WindowFieldView.signHost_outside_banks
  WindowFieldView.p0_in_tag from ECDSAAdd.Submission.Entrant.MainA
open private WindowFieldView.tagData_avoids_opk from ECDSAAdd.Submission.Entrant.MainM0
open private ECDSAAdd.Entrant.W3_ContractsB3a.bankIdsList
  ECDSAAdd.Entrant.W3_ContractsB3a.mem_bankIdsList
  ECDSAAdd.Entrant.W3_ContractsB3a.omit18Base_zeroReg
  from ECDSAAdd.Submission.Entrant.Wave3Initial

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
attribute [local irreducible] run wires measurementCount renameProgram cut


theorem multiplicationThroughPacketTracked (k : Nat) {s : State} (F : ExitFrame k s)
    (rows : Nat → Nat) (rb : ∀ j ∈ bankIds, rows j < 63145)
    (history : ∀ j ∈ bankIds, ArchiveStockRows.Chronology (5 * j - 5) F.x ECDSAAdd.p (rows j))
    (a21 r21 : State) (u21 m79 mWalk m78 mUn mFp : List Bool)
    (fit : Fits rows (lateRowsCode false) (pullIn a21) (pullIn r21))
    (rel : OddRel P1Life.oddWord P1Life.oddWord r21 (run (cut (xps k) 21) u21 s)) :
    let a79 := run (liftF row395PacketsMul) m79 a21
    let a395 := run (liftF multiplicationWalk425To395) mWalk a79
    Multiplication395Raw F.x (pullIn a79) (pullIn a395) →
    ∃ n79 n78 : List Bool,
      let code := finalCode false (plan78 false) (midCode78 false)
      let r79 := run (liftF (WindowFieldCosts.ogroup false 79 6)) n79 r21
      let r22 := run (liftF (WindowFieldCosts.ogroup false 1 78)) n78 r79
      let a22 := run (liftF (group78SignExt false)) m78 a395
      let n84 := joinTapes (liftF (WindowFieldCosts.ogroup false 79 6)) n79 n78
      let u22 := joinTapes (cut (xps k) 21) u21 n84
      let r23 := run (StairSchedule.fieldRename FourScratchWindow.unprefix) mUn r22
      let a23 := run (StairSchedule.fieldRename FourScratchWindow.unprefix) mUn a22
      let u23 := joinTapes (cut (xps k) 22) u22 mUn
      OddRel P1Life.oddWord P1Life.oddWord r22 (run (cut (xps k) 22) u22 s) ∧
      OddRel P1Life.oddWord P1Life.oddWord r23 (run (cut (xps k) 23) u23 s) ∧
      Fits78 rows code (pullIn a23) (pullIn r23) ∧
      Fits78 rows code
        (pullIn (run (StairSchedule.fieldRename (firstPacketQ1524 false)) mFp a23))
        (pullIn (run (StairSchedule.fieldRename
          (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf false)) mFp r23)) ∧
      Fits rows (midCode78 false) (pullIn a79) (pullIn r79) ∧
      ∀ q ∈ diff395,
        (pullIn (run (StairSchedule.fieldRename (firstPacketQ1524 false)) mFp a23)).basis q = (pullIn a395).basis q ∧
        (pullIn (run (StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf false)) mFp r23)).basis q = (pullIn r79).basis q := by
  intro a79 a395 raw
  obtain ⟨origin, ctx, en, tr, cut85, tag85, ready85, prefix85⟩ := multiplicationStockCut21Ready k F r21 u21 rel
  have sign84 := _root_.ECDSAAdd.Entrant.W3_ContractsB3.multiplicationRow84Sign F.x rows rb history origin ctx tr (pullIn a21) (pullIn r21) fit cut85.ocut ready85
  obtain ⟨n79, step79, frame79⟩ := row395_step_fits false F.x rows rb origin ctx en tr history m79
    (pullIn a21) (pullIn r21) fit cut85 tag85 sign84
  let ref79 := liftF (WindowFieldCosts.ogroup false 79 6)
  let r79 := run ref79 n79 r21
  have fit79 : Fits rows (midCode78 false) (pullIn a79) (pullIn r79) := by
    change Fits rows (midCode78 false) (pullIn (run (liftF row395PacketsMul) m79 a21))
      (pullIn (run (liftF (WindowFieldCosts.ogroup false 79 6)) n79 r21))
    rw [pullIn_liftF, pullIn_liftF]
    exact step79
  have cut79 : OCutExt 79 origin (pullIn r79) := by
    change OCutExt 79 origin (pullIn (run (liftF (WindowFieldCosts.ogroup false 79 6)) n79 r21))
    rw [pullIn_liftF]
    exact frame79
  have sameP0 : regValue WindowFieldCosts.p0Sites (pullIn r79).basis =
      regValue WindowFieldCosts.p0Sites (pullIn r21).basis := by
    change regValue WindowFieldCosts.p0Sites (pullIn (run (liftF (WindowFieldCosts.ogroup false 79 6)) n79 r21)).basis = _
    rw [pullIn_liftF]
    exact _root_.ECDSAAdd.Entrant.W3_ContractsB3.multiplicationRow79P0 (pullIn r21) n79
  have fit395 := _root_.ECDSAAdd.Entrant.W3_ContractsB3.multiplicationFits78AfterWalk fit79 cut79 raw
  have sign78 := _root_.ECDSAAdd.Entrant.W3_ContractsB3.multiplicationGroup78Sign F.x rows rb history origin ctx tr (pullIn a395) (pullIn r79)
    fit395 cut79.ocut raw.sign (by rw [sameP0]; exact prefix85)
  obtain ⟨n78, step78, keep78, _⟩ := group78_step_fits78 false F.x rows rb origin ctx en tr history m78
    (pullIn a395) (pullIn r79) fit395 cut79 (sameP0.symm ▸ tag85) sign78
  let code := finalCode false (plan78 false) (midCode78 false)
  let r22 := run (liftF (WindowFieldCosts.ogroup false 1 78)) n78 r79
  let a22 := run (liftF (group78SignExt false)) m78 a395
  have fit22 : Fits78 rows code (pullIn a22) (pullIn r22) := by
    change Fits78 rows code (pullIn (run (liftF (group78SignExt false)) m78 a395))
      (pullIn (run (liftF (WindowFieldCosts.ogroup false 1 78)) n78 r79))
    rw [pullIn_liftF (group78SignExt false) m78 a395,
      pullIn_liftF (WindowFieldCosts.ogroup false 1 78) n78 r79]
    exact step78
  let n84 := joinTapes ref79 n79 n78
  let u22 := joinTapes (cut (xps k) 21) u21 n84
  have rel22 : OddRel P1Life.oddWord P1Life.oddWord r22 (run (cut (xps k) 22) u22 s) := by
    have stock := multiplicationStockGroup84 k F r21 u21 n84 rel
    rw [_root_.ECDSAAdd.Entrant.W3_ContractsB3.multiplicationReferenceGroup84Split] at stock
    change OddRel P1Life.oddWord P1Life.oddWord
      (run (ref79 ++ liftF (WindowFieldCosts.ogroup false 1 78)) (joinTapes ref79 n79 n78) r21)
      (run (cut (xps k) 22) u22 s) at stock
    rw [WindowFieldJourney.joined] at stock
    exact stock
  let unprefix := StairSchedule.fieldRename FourScratchWindow.unprefix
  let r23 := run unprefix mUn r22
  let a23 := run unprefix mUn a22
  let u23 := joinTapes (cut (xps k) 22) u22 mUn
  have rel23 := multiplicationStockUnprefix k s r22 u22 mUn rel22
  have fit23 : Fits78 rows code (pullIn a23) (pullIn r23) :=
    firstFieldBoundaryFits false rows code a22 r22 mUn fit22
  obtain ⟨fitLast, keptLast⟩ := multiplicationFirstTracked k F a23 r23 u23 mFp rows code fit23 rel23
  refine ⟨n79, n78, rel22, rel23, fit23, fitLast, fit79, ?_⟩
  intro q inDiff
  have ga : (pullIn a22).basis q = (pullIn a395).basis q := by
    change (pullIn (run (liftF (group78SignExt false)) m78 a395)).basis q = _
    rw [pullIn_liftF]
    exact keep78 q inDiff
  have gr : (pullIn r22).basis q = (pullIn r79).basis q := by
    change (pullIn (run (liftF (WindowFieldCosts.ogroup false 1 78)) n78 r79)).basis q = _
    rw [pullIn_liftF]
    exact run_preserves_outside _ n78 (pullIn r79) q (diff395_not_in_ogroup78 false 1 78 (by decide) (by decide) q inDiff)
  exact ⟨(keptLast q inDiff).1.trans ((multiplicationUnprefixKeepsDiff a22 mUn q inDiff).trans ga),
    (keptLast q inDiff).2.trans ((multiplicationUnprefixKeepsDiff r22 mUn q inDiff).trans gr)⟩


end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- MultiplicationDiffTransport
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open W3_ContractsB2 WindowFieldView ExteriorPorts


theorem transferMultiplicationDiff (rows : Nat → Nat) (a r native after : State) (m : List Bool)
    (fit : Fits rows (midCode78 false) (pullIn a) (pullIn r))
    (runCanon : run multiplicationWalk425To395 m native = after)
    (selected : ∀ q, multiplication395InputSite q → q ∉ allBanks → (pullIn r).basis q = native.basis q)
    (unwritten : ∀ q ∈ diff395, q ∉ allBanks → (pullIn r).basis q = native.basis q)
    (high : ∀ j ∈ ({80,83} : Finset Nat),
      byteFrame j (rows j) (StairArchiveRelease.outputCols (StairArchiveNativeCut.leave true)) native) :
    ∀ q ∈ diff395, (pullIn (run (liftF multiplicationWalk425To395) m a)).basis q = after.basis q := by
  have agree (q : Wire) (need : multiplication395InputSite q ∨ q ∈ diff395) :
      (pullIn a).basis q = native.basis q := by
    by_cases all : q ∈ allBanks
    · have early : q ∉ banks78Wires := need.elim (multiplication395InputOutsideEarlyBanks q)
        (fun hd hb => banks78_disjoint_diff395 q hb hd)
      rw [allBanks_split, Finset.mem_union] at all
      have late := all.resolve_left early
      rw [banks8083Wires, Finset.mem_biUnion] at late
      obtain ⟨j,hj,slot⟩ := late
      rw [WindowFieldMask.bank, Finset.mem_image] at slot
      obtain ⟨i,hi,rfl⟩ := slot
      have bank : j ∈ bankIds := by rw [bankIds_split]; exact Finset.mem_union_right _ hj
      have value := fit.bytes j bank i hi
      rw [(midCode78_eq_at_8083 j hj).2] at value
      exact value.trans (high j hj i hi).symm
    · exact (fit.outside q all).trans (need.elim (fun h => selected q h all) (fun h => unwritten q h all))
  have check := Arithmetic.run_local_increment multiplicationWalk425To395 (pullIn a) native m
    (fun q hit => agree q (Or.inl (Or.inl hit)))
  intro q hd
  rw [pullIn_liftF, ←runCanon]
  by_cases hit : q ∈ wires multiplicationWalk425To395
  · exact check.2 q hit
  · rw [run_preserves_outside _ m (pullIn a) q hit,run_preserves_outside _ m native q hit]
    exact agree q (Or.inr hd)

theorem sameMultiplicationLowBytes (rows : Bank → Nat) (a r packed native : State)
    (fit : Fits78 (fieldRows rows) (finalCode false (plan78 false) (midCode78 false)) a r)
    (canonical : Fits (fieldRows rows) (initialCode true) packed native) :
    ∀ q ∈ banks78Wires, a.basis q = packed.basis q := by
  intro q mem
  obtain ⟨j,low,slot⟩ := Finset.mem_biUnion.mp mem
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp slot
  have all := (Finset.mem_filter.mp low).1
  obtain ⟨b,hb⟩ := ExteriorPorts.idAt j all
  have planId := plan_split78 false
  simp only [Bool.false_eq_true,if_false] at planId
  have code : finalCode false (plan78 false) (midCode78 false) j = finalCode false (plan false) (initialCode false) j := by
    unfold midCode78
    rw [if_neg Bool.false_ne_true, ←finalCode_append, ←planId]
  have short := (ExteriorPorts.completeCode false b).trans (ExteriorPorts.enterCode true (groupId b))
  rw [hb] at short
  have bit := fit.bytes j low i hi
  rw [code] at bit
  exact bit.trans ((StairArchiveHandoff.wires_eq _ _ 16 short i _ (Finset.mem_range.mp hi)).trans (canonical.bytes j all i hi).symm)



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- MultiplicationReturnGeometry
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open W3_ContractsB2 WindowFieldView ExteriorPorts


open private ECDSAAdd.Entrant.W3_ContractsB3.firstBankSites
  ECDSAAdd.Entrant.W3_ContractsB3.firstBankIncludes
  from ECDSAAdd.Submission.Entrant.Wave3Initial
private theorem returnSitesCheck :
    (ECDSAAdd.Entrant.W3_ContractsB3.firstBankSites ++ diff395L).all (fun q => notFieldR (StairPlaceFast.fieldPlaceB q)) = true := by
  decide +kernel

theorem returnProtectedNotR (q : Wire) (member : q ∈ banks78Wires ∨ q ∈ diff395) :
    fieldPlace q ∉ fieldR := by
  have h : q ∈ ECDSAAdd.Entrant.W3_ContractsB3.firstBankSites ++ diff395L := member.elim
    (fun hb => List.mem_append_left _ (ECDSAAdd.Entrant.W3_ContractsB3.firstBankIncludes hb))
    (fun hd => List.mem_append_right _ (List.mem_toFinset.mp hd))
  apply (notFieldR_iff _).mp
  rw [StairPlaceFast.fieldPlace_eqB]
  exact List.all_eq_true.mp returnSitesCheck q h

theorem multiplicationRegisterKept (rows : Nat → Nat) (code : Nat → CodecBitSliceVerify.Cols)
    (a r : State) (fit : Fits78 rows code (pullIn a) (pullIn r)) :
    regValue fieldR a.basis = regValue fieldR r.basis := by
  apply regValue_congr
  intro q inR
  have fix := fieldPlace_fix_ryWires q ((mem_ryWires_iff q).mpr (Or.inl inR))
  have other : ¬ (q ∈ banks78Wires ∨ q ∈ diff395) := fun h => returnProtectedNotR q h (fix.symm ▸ inR)
  have bit := fit.outside q (fun h => other (Or.inl h)) (fun h => other (Or.inr h))
  change a.basis (fieldPlace q) = r.basis (fieldPlace q) at bit
  rwa [fix] at bit



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- MultiplicationQuietChoice
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic MappedCompressed Secp256k1 RecordedQuantum
open StairConcreteAssembly StairField13V3 StairField13V3Clean StairField2V3Seg
open StairField2V3Entry StairField2V3RecScratch StairOuterPlacement StairPhysicalLayout
open StairPacket StockArchiveBanks WindowFieldCosts WindowFieldMask WindowFieldJourney ExteriorPorts
open W3_ContractsB3a OddStockLockstep

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4500000

attribute [local irreducible] run wires measurementCount renameProgram cut multiplicationPacked425



private theorem quietAnyTapes (P : Program) (s r : State) (sites : List Wire) (v : List Bool)
    (one : ∃ u : List Bool, ∀ q ∈ sites, (pullIn r).basis q = (pullIn (run P u s)).basis q) :
    ∀ q ∈ sites, (pullIn r).basis q = (pullIn (run P v s)).basis q := by
  obtain ⟨u, h⟩ := one
  intro q hq
  have eqBasis := Arithmetic.run_basis_records P s s u v rfl
  exact (h q hq).trans (congrFun eqBasis (StairOuterPlacement.fieldPlace q))


theorem quietChosenTape (k : Nat) {s : State} (F : ExitFrame k s)
    (r21 : State) (u21 n79 actual24 : List Bool)
    (rel21 : OddRel P1Life.oddWord P1Life.oddWord r21 (run (cut (xps k) 21) u21 s)) :
    let r79 := run (liftF (ogroup false 79 6)) n79 r21
    ∀ q ∈ multiplicationCut79Quiet, (pullIn r79).basis q = (pullIn (run (cut (xps k) 24) actual24 s)).basis q :=
  quietAnyTapes (cut (xps k) 24) s (run (liftF (ogroup false 79 6)) n79 r21)
    multiplicationCut79Quiet actual24 (multiplicationQuietAtLogicalCut24 k F r21 u21 n79 rel21)


end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- MultiplicationNativeChoice
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic MappedCompressed Secp256k1 RecordedQuantum
open StairConcreteAssembly StairField13V3 StairField13V3Clean StairField2V3Seg
open StairField2V3Entry StairField2V3RecScratch StairOuterPlacement StairPhysicalLayout
open StairPacket StockArchiveBanks WindowFieldCosts WindowFieldMask WindowFieldJourney ExteriorPorts
open W3_ContractsB3a OddStockLockstep

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4500000

attribute [local irreducible] run wires measurementCount renameProgram cut multiplicationPacked425



def multiplicationNative425 (raw : State) := _root_.ECDSAAdd.Entrant.W3_ContractsB3.nativePackedStock raw

theorem multiplicationStockPackedWitness (k : Nat) {s : State} (F : ExitFrame k s) (m : List Bool) :
    ∃ raw : State, Rolling1588.Integer.Stage base true F.x p 45 raw.basis ∧
      pullState Rolling1588Lifetime.phaseHost (run (cut (xps k) 24) m s) = multiplicationNative425 raw :=
  multiplicationCut24PackedStock k F m


theorem returnPackedFit (x : Nat) (good : WideReference.Bounds x p) (raw : State)
    (stage : Rolling1588.Integer.Stage base true x p 45 raw.basis) :
    Fits (fieldRows (StockRowVector.rows x p)) (initialCode true)
      (pullState phaseRelabel (multiplicationPacked425 [] raw)) (pullState phaseRelabel (multiplicationNative425 raw)) :=
  _root_.ECDSAAdd.Entrant.W3_ContractsB3.nilPackedFit x good raw stage



end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- MultiplicationPackedChoice
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic MappedCompressed Secp256k1 RecordedQuantum
open StairConcreteAssembly StairField13V3 StairField13V3Clean StairField2V3Seg
open StairField2V3Entry StairField2V3RecScratch StairOuterPlacement StairPhysicalLayout
open StairPacket StockArchiveBanks WindowFieldCosts WindowFieldMask WindowFieldJourney ExteriorPorts
open W3_ContractsB3a OddStockLockstep

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4500000

attribute [local irreducible] run wires measurementCount renameProgram cut multiplicationPacked425



theorem multiplicationCut79PackedChoice (k : Nat) {s : State} (F : ExitFrame k s)
    (r21 : State) (u21 n79 actual24 : List Bool)
    (rel21 : OddRel P1Life.oddWord P1Life.oddWord r21 (run (cut (xps k) 21) u21 s)) :
    let r79 := run (liftF (ogroup false 79 6)) n79 r21
    let rows := fieldRows (StockRowVector.rows F.x p)
    ∃ raw : State, Rolling1588.Integer.Stage base true F.x p 45 raw.basis ∧
      let u425 := multiplicationPacked425 [] raw
      let native := multiplicationNative425 raw
      pullState Rolling1588Lifetime.phaseHost (run (cut (xps k) 24) actual24 s) = native ∧
      (∀ q : Wire, multiplication395InputSite q → q ∉ allBanks →
        (pullIn r79).basis q = u425.basis (phaseRelabel q)) ∧
      (∀ j ∈ ({80, 83} : Finset Nat), byteFrame j (rows j) (StairArchiveRelease.outputCols (StairArchiveNativeCut.leave true))
        (pullState phaseRelabel u425)) := by
  intro r79 rows
  obtain ⟨origin, ctx, cut79⟩ := _root_.ECDSAAdd.Entrant.W3_ContractsB3.actualOddCut79 k F r21 u21 n79 rel21
  have selected := quietChosenTape k F r21 u21 n79 actual24 rel21
  obtain ⟨raw, stage, matched⟩ := multiplicationStockPackedWitness k F actual24
  have good := StockWalkEndpoints.bounds F.x F.x_pos F.x_lt
  exact ⟨raw, stage, matched, _root_.ECDSAAdd.Entrant.W3_ContractsB3.exteriorAtPackedStock F.x good raw stage r79 (run (cut (xps k) 24) actual24 s)
    ctx cut79 matched selected, multiplicationCut79HighBytes F.x good raw stage (StockNativeCompare.normalized true F.x good) []⟩


end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- MultiplicationReturnAgreement
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open W3_ContractsB2 WindowFieldView ExteriorPorts


private theorem canonicalReferenceBit (r b native packed : State) (rows : Nat → Nat)
    (matched : pullState phaseHost b = native)
    (fit : Fits rows (initialCode true) (pullState phaseRelabel packed) (pullState phaseRelabel native))
    (refEq : AgreeOutsideR r b) (q : Wire) (notR : fieldPlace q ∉ fieldR) (outside : q ∉ allBanks) :
    (pullIn r).basis q = packed.basis (phaseRelabel q) := by
  have off : (pullIn r).basis q = (pullIn b).basis q := refEq.2 (fieldPlace q) notR
  exact off.trans ((pullIn_basis_eq_phaseHost_relabel b q).trans
    ((congrArg (fun s : State => s.basis (phaseRelabel q)) matched).trans (fit.outside q outside).symm))

theorem returnFieldAgreement (rows : Bank → Nat) (a79 r79 a24 r24 logical packed native restored : State)
    (t : List Bool)
    (fit79 : Fits (fieldRows rows) (midCode78 false) (pullIn a79) (pullIn r79))
    (fit24 : Fits78 (fieldRows rows) (finalCode false (plan78 false) (midCode78 false)) (pullIn a24) (pullIn r24))
    (canonical : Fits (fieldRows rows) (initialCode true) (pullState phaseRelabel packed) (pullState phaseRelabel native))
    (matched : pullState phaseHost logical = native) (refEq : AgreeOutsideR r24 logical)
    (phys : run multiplicationWalk425To395 t (pullState phaseRelabel packed) = pullState phaseRelabel restored)
    (phase : restored.phase = packed.phase)
    (outsideRestored : ∀ q, q ∉ diff395 → restored.basis (phaseRelabel q) = packed.basis (phaseRelabel q))
    (selected : ∀ q, multiplication395InputSite q → q ∉ allBanks → (pullIn r79).basis q = packed.basis (phaseRelabel q))
    (high : ∀ j ∈ ({80,83} : Finset Nat), byteFrame j (fieldRows rows j)
      (StairArchiveRelease.outputCols (StairArchiveNativeCut.leave true)) (pullState phaseRelabel packed))
    (kept : ∀ q ∈ diff395, (pullIn a24).basis q =
      (pullIn (run (liftF multiplicationWalk425To395) t a79)).basis q ∧ (pullIn r24).basis q = (pullIn r79).basis q) :
    AgreeOutsideR (pullState phaseHost a24) restored := by
  have unwritten (q : Wire) (hd : q ∈ diff395) (off : q ∉ allBanks) :
      (pullIn r79).basis q = (pullState phaseRelabel packed).basis q :=
    (kept q hd).2.symm.trans (canonicalReferenceBit r24 logical native packed _ matched canonical refEq q
      (returnProtectedNotR q (Or.inr hd)) off)
  have transfer := transferMultiplicationDiff (fieldRows rows) a79 r79 (pullState phaseRelabel packed)
    (pullState phaseRelabel restored) t fit79 phys selected unwritten high
  have sameLow := sameMultiplicationLowBytes rows (pullIn a24) (pullIn r24)
    (pullState phaseRelabel packed) (pullState phaseRelabel native) fit24 canonical
  have bit (q : Wire) (notR : fieldPlace q ∉ fieldR) :
      (pullIn a24).basis q = restored.basis (phaseRelabel q) := by
    by_cases hd : q ∈ diff395
    · exact (kept q hd).1.trans (transfer q hd)
    by_cases low : q ∈ banks78Wires
    · exact (sameLow q low).trans (outsideRestored q hd).symm
    have off : q ∉ allBanks := by
      rw [allBanks_split, Finset.mem_union]
      exact fun h => h.elim low (fun late => hd (Finset.mem_of_mem_erase (banks8083_sub_diff395NoSign late)))
    exact (fit24.outside q low hd).trans
      ((canonicalReferenceBit r24 logical native packed _ matched canonical refEq q notR off).trans (outsideRestored q hd).symm)
  constructor
  · exact fit24.phase.trans (refEq.1.trans ((congrArg State.phase matched).trans (canonical.phase.symm.trans phase.symm)))
  · intro w hw
    let eqv : Equiv.Perm Wire := fieldEquiv.trans phaseHost
    obtain ⟨q, hq⟩ := eqv.surjective w
    change phaseRelabel q = w at hq
    subst w
    have notR : fieldPlace q ∉ fieldR := by
      intro hit
      apply hw
      change phaseHost (fieldPlace q) ∈ fieldR
      rwa [phaseHost_fix_fieldR _ hit]
    exact (pullIn_basis_eq_phaseHost_relabel a24 q).symm.trans (bit q notR)


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- MultiplicationPacketMeeting
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open W3_ContractsB2 WindowFieldView ExteriorPorts


def MultiplicationMeeting (x : Nat) (s b : State) : Prop :=
  ∃ raw : State, Rolling1588.Integer.Stage base true x p 45 raw.basis ∧
    pullState phaseHost b = multiplicationNative425 raw ∧
    AgreeOutsideR (pullState phaseHost s) (openingPacked395 [] raw)

theorem trackedReturnMeeting (k : Nat) {s : State} (F : ExitFrame k s) (r21 : State)
    (u21 m79 t u24 : List Bool) (a79 a24 r24 : State)
    (rel21 : OddRel P1Life.oddWord P1Life.oddWord r21 (run (cut (xps k) 21) u21 s))
    (fit79 : Fits (fieldRows (StockRowVector.rows F.x p)) (midCode78 false) (pullIn a79)
      (pullIn (run (liftF (WindowFieldCosts.ogroup false 79 6)) m79 r21)))
    (fit24 : Fits78 (fieldRows (StockRowVector.rows F.x p)) (finalCode false (plan78 false) (midCode78 false))
      (pullIn a24) (pullIn r24))
    (refEq : AgreeOutsideR r24 (run (cut (xps k) 24) u24 s))
    (kept : ∀ q ∈ diff395, (pullIn a24).basis q =
      (pullIn (run (liftF multiplicationWalk425To395) t a79)).basis q ∧
      (pullIn r24).basis q = (pullIn (run (liftF (WindowFieldCosts.ogroup false 79 6)) m79 r21)).basis q) :
    MultiplicationMeeting F.x a24 (run (cut (xps k) 24) u24 s) := by
  let r79 := run (liftF (WindowFieldCosts.ogroup false 79 6)) m79 r21
  obtain ⟨raw,st,matched,selected,high⟩ := multiplicationCut79PackedChoice k F r21 u21 m79 u24 rel21
  have good := StockWalkEndpoints.bounds F.x F.x_pos F.x_lt
  obtain ⟨_, _, phys, phase, _, _, outside, _⟩ := mixedTrue395_pack_state F.x good raw st
    (StockNativeCompare.normalized true F.x good) (stage45_clear01 F.x raw st) [] [] [] t
  have pullRun (u v : State) (law : run (renameProgram phaseRelabel multiplicationWalk425To395) t u = v) :
      run multiplicationWalk425To395 t (pullState phaseRelabel u) = pullState phaseRelabel v :=
    (run_rename phaseRelabel StairPhysicalV3.phaseRelabel_injective multiplicationWalk425To395 t u).symm.trans
      (congrArg (pullState phaseRelabel) law)
  have coord : run multiplicationWalk425To395 t (pullState phaseRelabel (multiplicationPacked425 [] raw)) =
      pullState phaseRelabel (openingPacked395 [] raw) := pullRun _ _ phys
  refine ⟨raw, st, matched, ?_⟩
  exact returnFieldAgreement (StockRowVector.rows F.x p) a79 r79 a24 r24 (run (cut (xps k) 24) u24 s)
    (multiplicationPacked425 [] raw) (multiplicationNative425 raw) (openingPacked395 [] raw) t fit79 fit24
    (returnPackedFit F.x good raw st) matched refEq coord (phase.1.trans phase.2.symm)
    (fun q off => outside q (fun h => off (List.mem_toFinset.mpr h))) selected high kept


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- MultiplicationMappedContract
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut



open WindowFieldView


open ExteriorPorts WindowMiddleContract


open WindowKernelReplay WindowStockHead
theorem multiplicationContractFromWhole (k : Nat) (hk : k < p)
    (whole : ∀ {s o : State} (F : ExitFrame k s), AgreeOutsideR o s →
      regValue fieldR o.basis = P1Life.oddWord (F.Y / 2) → ∀ m : List Bool,
      ∃ u : List Bool, AgreeOutsideR (run (multiplicationQ1524Raw k) m o) (run (Stair44Kernel.multiplication k) u s) ∧
        regValue fieldR (run (multiplicationQ1524Raw k) m o).basis = P1Life.oddWord (F.Y * (F.x : Fp) / 2)) :
    SqOddContract.ExitMatchesOddNC (renameProgram Stair44Kernel.outMap.symm (multiplicationQ1524Raw k)) k := by
  intro hn hlo ho hf x Y hx0 hx s t m input hg0 hs0 hph hsame hval
  let F : ExitFrame k s := ⟨hk, hn, hlo, ho, hf, x, Y, hx0, hx, input, hg0, hs0⟩
  have hag : OddStockLockstep.AgreeOutsideR t s := ⟨hph, hsame⟩
  obtain ⟨mFull,hAgFull,hValFull⟩ := whole F hag hval m
  have hren := run_rename Stair44Kernel.outMap.symm Stair44Kernel.outMap.symm.injective (multiplicationQ1524Raw k) m t
  rw [WindowKernelReplay.outMap_clean_odd F hag] at hren
  have hout_eq : run (renameProgram Stair44Kernel.outMap.symm (multiplicationQ1524Raw k)) m t =
      pullState Stair44Kernel.outMap (run (multiplicationQ1524Raw k) m t) := by
    have h1 := congrArg (pullState Stair44Kernel.outMap) hren
    rwa [WindowKernelReplay.unpull_symm] at h1
  have hold_eq_m : run (Stair44Kernel.multiplication k) mFull s = run (Stair44Kernel.multiplication k) m s :=
    State.extensionality _ _ ((WindowKernelReplay.old_phase k F mFull).trans (WindowKernelReplay.old_phase k F m).symm)
      (Arithmetic.run_basis_records _ _ _ _ _ rfl)
  have href_eq : pullState Stair44Kernel.outMap (run (Stair44Kernel.multiplication k) mFull s) =
      ParityEven.put (run (ParityXExitInverse23Kernel.kernelX k) m s)
        ParityXExitInverse23Kernel.pkP (s.basis (base 2400) && decide (k < x)) := by
    rw [hold_eq_m, Stair44Kernel.mul_run k F m, WindowKernelReplay.unpull_symm]
    exact StairCallerReplay.hostedExit_pw Stair44Kernel.hostReplay k hk hn hlo ho hf x Y hx0 hx s m input hg0 hs0
  dsimp only
  rw [hout_eq, ← href_eq]
  refine ⟨by rw [WindowKernelReplay.pullState_phase_tail, WindowKernelReplay.pullState_phase_tail]; exact hAgFull.1, ?_, ?_⟩
  · exact (WindowKernelReplay.regValue_pull_eq_R_tail (⇑Stair44Kernel.outMap) OddStockLockstep.outMap_fix_fieldR _).trans hValFull
  · intro q hq
    have hnr : Stair44Kernel.outMap q ∉ OddStockLockstep.fieldR := fun hmem => by
      have hfix := OddStockLockstep.outMap_symm_fix_fieldR (Stair44Kernel.outMap q) hmem
      rw [Equiv.symm_apply_apply] at hfix
      exact hq (hfix.symm ▸ hmem)
    rw [WindowKernelReplay.pullState_basis_tail, WindowKernelReplay.pullState_basis_tail]
    exact hAgFull.2 (Stair44Kernel.outMap q) hnr


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- MultiplicationOpening
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 500000

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic MappedCompressed Secp256k1
open Stair44PointMap StairConcreteAssembly StairField2V3Replay StairField13V3Clean
open Rolling1588Lifetime StairPacket StockArchiveBanks WindowFieldJourney ExteriorPorts
open OddStockLockstep W3_Assembly W3_ContractsB1 W3_ContractsB2

attribute [local irreducible] run measurementCount renameProgram
  walkFalse425ExtF WindowWalkCosts.forward Stair44Outer.forwardEnd
  FrontierEntry1591Native.forward

def multiplicationOpening425 : Program :=
  renameProgram phaseHost
    (Stair44Kernel.firstR ++ (walkFalse425ExtF 79 ++ Stair44Outer.forwardEnd))

theorem multiplicationOpening425_run (k : Nat) {o s : State} (F : ExitFrame k s)
    (ag : AgreeOutsideR o s) (m : List Bool) :
    run multiplicationOpening425 m o = run WindowExitStages.beginW m o := by
  have input : SkywalkArithmeticInput base F.x (regValue fieldR o.basis) o.basis :=
    FrontierEntry1591Kernel.paired_input F.x F.Y.val s o F.input ag.2
  have fix := mulPullPhaseHost_odd k F ag
  have shape : WindowExitStages.beginW = renameProgram phaseHost
      (Stair44Kernel.firstR ++ (WindowWalkCosts.forward false 79 ++ Stair44Outer.forwardEnd)) := by
    simp only [WindowExitStages.beginW, WindowStartStates.opening, WindowExitStages.endF,
      WindowKernelPrograms.openWalk, Six505.rename_append, List.append_assoc]
  let t := m.take (measurementCount Stair44Kernel.firstR)
  let a := run Stair44Kernel.firstR t o
  let raw := run (FrontierEntry1591Native.forward base) t o
  have stage := Rolling1588.Integer.stage_one base false F.x p _
    (FrontierEntry1591Native.caller_first_stageW base F.sharedNodup F.x _
      F.x_pos F.x_lt o t input)
  have ha0 := run_rename Stair44WalkMap.first Stair44WalkMap.first.injective
    (FrontierEntry1591Native.forward base) t o
  rw [WindowStartStates.fixed F.x _ o input] at ha0
  have ha : pullState Stair44WalkMap.first a = raw := ha0
  apply MappedCompressed.pullState_perm_injective phaseHost
  rw [multiplicationOpening425, shape, run_rename _ phaseHost.injective,
    run_rename _ phaseHost.injective, fix, run_append Stair44Kernel.firstR,
    run_append Stair44Kernel.firstR, run_append (walkFalse425ExtF 79),
    run_append (WindowWalkCosts.forward false 79), (walkFalse425Ext_counts 79).2.1]
  exact congrArg (run Stair44Outer.forwardEnd _)
    (walkFalse425ExtF_eq_forward 79 F.x F.x_pos F.x_lt (by decide) raw a _ stage ha)

theorem multiplicationOpening425_pair (k : Nat) {o s : State} (F : ExitFrame k s)
    (ag : AgreeOutsideR o s) (m : List Bool) :
    ∃ u, Paired false F.x (run multiplicationOpening425 m o)
      (run exitReferenceOpening u o) (StockRowVector.rows F.x p) := by
  obtain ⟨u, pair⟩ := WindowExitStages.begin_pairNC k F ag m
  refine ⟨u, ?_⟩
  rw [multiplicationOpening425_run k F ag m, ← WindowExitStages.begin_recordNC k F ag u]
  exact pair




end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- MultiplicationOpeningPrefix
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic MappedCompressed Secp256k1
open StairConcreteAssembly StairField2V3Replay StairField2V3Entry StairField13V3 StairField13V3Clean StairHostsSchedule
open Rolling1588Lifetime StairPacket StockArchiveBanks WindowFieldJourney ExteriorPorts
open OddStockLockstep W3_Assembly W3_Walk395 W3_Roles W3_ContractsB1

attribute [local irreducible] run measurementCount renameProgram
  walkFalse425ExtF Stair44Outer.forwardEnd

def multiplicationParityAndClear : Program :=
  WindowFieldParity.setup ++
    (StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram)

def multiplicationEndpoint : Program :=
  liftF (HalfFieldOB5.copyN ++ renameProgram (OB5.sig 511) endPacket760OddLoanExt)

def multiplicationRows101100 : Program :=
  liftF (hostedGroupExt [] false 62 100 2)

def multiplicationBracket : Program :=
  WindowFieldParity.setup ++ (StairSchedule.hostedX ++ WindowParityCaller.signWin)

def multiplicationThroughXps10 : Program :=
  multiplicationOpening425 ++ (multiplicationParityAndClear ++
    (multiplicationEndpoint ++ (multiplicationRows101100 ++ multiplicationBracket)))

theorem mulHeadQ1524_prefix_xps10 :
    mulHeadQ1524 = multiplicationThroughXps10 ++
      (StairSchedule.fieldRename exitLowSuffixQ1524 ++ renameProgram phaseHost firstUnpack395Head) := by
  simp only [mulHeadQ1524, multiplicationThroughXps10, multiplicationOpening425,
    multiplicationParityAndClear, multiplicationEndpoint, multiplicationRows101100, multiplicationBracket,
    exitFieldHostedQ1524, exitLowPrefixQ1524, exitHeadPrefixQ1524, liftF,
    StairField13V3.fieldRename_append, Six505.rename_append, List.append_assoc]

theorem multiplicationOpeningPairedAt4 (k : Nat) {o s : State} (F : ExitFrame k s)
    (ag : AgreeOutsideR o s) (m : List Bool) :
    ∃ u, Paired false F.x (run (multiplicationOpening425 ++ multiplicationParityAndClear) m o)
      (run mulP03 u o) (StockRowVector.rows F.x p) := by
  let rest := m.drop (measurementCount multiplicationOpening425)
  let mp := rest.take (measurementCount WindowFieldParity.setup)
  let mc := rest.drop (measurementCount WindowFieldParity.setup)
  obtain ⟨u0, pair0⟩ := multiplicationOpening425_pair k F ag
    (m.take (measurementCount multiplicationOpening425))
  have pair1 := WindowFieldParity.setup_through pair0 mp mp
  have pair4 := pair1.through
    (StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram)
    (ExteriorPorts.both WindowExitOuter.hostedX (ExteriorPorts.fieldRename_free ExteriorPorts.clearSafe)) mc
  let n := joinTapes StairSchedule.paritySetup mp mc
  refine ⟨joinTapes exitReferenceOpening u0 n, ?_⟩
  have shape : mulP03 = exitReferenceOpening ++ (StairSchedule.paritySetup ++
      (StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram)) := by
    simp only [mulP03, List.append_assoc]
  rw [run_append multiplicationOpening425, multiplicationParityAndClear,
    run_append WindowFieldParity.setup, shape, joined]
  dsimp only [n]
  rw [joined]
  exact pair4




end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- MultiplicationEndpointReference
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic RecordedQuantum Challenge MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3Couple StairField2V3Entry StairField2V3RecScratch StairField2V3ExitRec
open StairField2V3LastRecX StairField2V3EntryPlanR StairField2V3ExitPlanR
open StairField13V3 StairField13V3Clean StairOuterPlacement StairPhysicalLayout
open StairLoanExitReachX StairLoanField7Transport StairPacket
open OddStockLockstep WindowFieldJourney

attribute [local irreducible] run measurementCount wires renameProgram cut

private theorem multiplicationCut4Enabled (k : Nat) {s : State} (F : ExitFrame k s)
    (m0 : List Bool) :
    ∃ (origin : BasisState), FrontierReplay1591.Context origin ∧
      regValue (skywalkSharedField base).a origin = 0 ∧ origin (base 2400) = true ∧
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
  refine ⟨origin', ctx', ha', by simp [origin', writeBit], force v, input', ?_⟩
  intro q hq
  have hb4_eq : run mulP03 m0 s = run (StairSchedule.fieldRename FourScratchWindow.clearProgram)
      (mRest.drop (measurementCount (StairSchedule.paritySetup ++ StairSchedule.hostedX)))
      (run (StairSchedule.paritySetup ++ StairSchedule.hostedX)
        (mRest.take (measurementCount (StairSchedule.paritySetup ++ StairSchedule.hostedX))) v) := by
    have shape : mulP03 = StairField2V3Replay.exitReferenceOpening ++
        ((StairSchedule.paritySetup ++ StairSchedule.hostedX) ++
          StairSchedule.fieldRename FourScratchWindow.clearProgram) := by
      simp only [mulP03, List.append_assoc]
    rw [shape, run_append, run_append, hopen, hv]
  rw [hb4_eq, field_pullIn]
  exact window_agree _ (force v) _ (hosted_agree_force v flags.1 in511 flags.2 in1542 work parity _)
    clean codes.2.2 z768 q hq.1 hq.2

private theorem multiplicationStockEndpointShape (k : Nat) :
    cut (xps k) 7 = mulP03 ++ liftF (StairConcrete.bestLoans.center ++ HalfFieldOB5.copyN ++
      StairSchedule.placedEndPacket StairConcrete.bestLoans false 68) := by
  rw [cut_succ (xps k) 6 (xL k 6 (by decide)), cut_succ (xps k) 5 (xL k 5 (by decide)),
    cut_succ (xps k) 4 (xL k 4 (by decide)), cut_succ (xps k) 3 (xL k 3 (by decide)),
    cut_succ (xps k) 2 (xL k 2 (by decide)), cut_succ (xps k) 1 (xL k 1 (by decide)),
    cut_succ (xps k) 0 (xL k 0 (by decide)), cut_zero, x0_L, x1_L, x2_L, x3_L, x4_L, x5_L, x6_L]
  simp only [mulP03, liftF_append, List.nil_append, List.append_assoc]

theorem multiplicationEndpointReference (k : Nat) {o s : State} (F : ExitFrame k s)
    (ag : AgreeOutsideR o s) (hR : regValue fieldR o.basis = P1Life.oddWord (F.Y / 2))
    (u m : List Bool) :
    ∃ n, OddRel P1Life.oddWord P1Life.oddWord (run multiplicationEndpoint m (run mulP03 u o))
      (run (cut (xps k) 7) n s) := by
  obtain ⟨origin, ctx, ha, en, rec, frame, agree⟩ := multiplicationCut4Enabled k F u
  have ag4 := mulP03_agree k F ag u
  obtain ⟨v, step⟩ := endPacketMulExt_step origin ctx ha en F.Y
    (run mulP03 u s) (run mulP03 u o) rec m frame agree ag4.1 (ag4.2.trans hR)
  refine ⟨joinTapes mulP03 u v, ?_⟩
  rw [multiplicationStockEndpointShape, joined]
  exact step



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- MultiplicationBracketReference
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic RecordedQuantum Challenge MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3Couple StairField2V3Entry StairField2V3RecScratch StairField2V3ExitRec
open StairField2V3LastRecX StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3ExitPlan
open StairField13V3 StairField13V3Clean StairOuterPlacement StairPhysicalLayout
open StairLoanExitReachX StairLoanField7Transport StairPacket StockArchiveBanks
open OddStockLockstep WindowFieldJourney WindowFieldMask ExteriorPorts

attribute [local irreducible] run wires measurementCount renameProgram cut

private theorem multiplicationStockImage8 (k : Nat) {s : State} (F : ExitFrame k s)
    (u : List Bool) :
    ∃ v, StairField2V3Win.WinImg (run (cut (xps k) 8) u s).basis v := by
  have shape : cut (xps k) 8 = exitReferenceOpening ++ headEL StairConcrete.bestLoans := by
    rw [cut_succ (xps k) 7 (xL k 7 (by decide)), cut_succ (xps k) 6 (xL k 6 (by decide)),
      cut_succ (xps k) 5 (xL k 5 (by decide)), cut_succ (xps k) 4 (xL k 4 (by decide)),
      cut_succ (xps k) 3 (xL k 3 (by decide)), cut_succ (xps k) 2 (xL k 2 (by decide)),
      cut_succ (xps k) 1 (xL k 1 (by decide)), cut_succ (xps k) 0 (xL k 0 (by decide)),
      cut_zero, x0_L, x1_L, x2_L, x3_L, x4_L, x5_L, x6_L, x7_L]
    simp only [headEL, liftF_append, List.nil_append, List.append_assoc]
  rw [shape, run_append]
  have reached := reachX_head StairOpenWiring.half760 k F.x _
    ⟨_, u.drop (measurementCount exitReferenceOpening),
      ⟨s, F, rfl, u.take (measurementCount exitReferenceOpening), rfl⟩, rfl⟩
  obtain ⟨⟨_, v, image, _⟩, _⟩ := StairField2V3LastRecX.juncRecX k F.x _ reached
  exact ⟨v, image⟩

theorem multiplicationStockBracket (k : Nat) {s : State} (F : ExitFrame k s)
    (r : State) (u m : List Bool)
    (rel : OddRel P1Life.oddWord P1Life.oddWord r (run (cut (xps k) 8) u s)) :
    ∃ n, OddRel P1Life.oddWord P1Life.oddWord (run WindowSignBracket.SXN m r)
      (run (cut (xps k) 10) n s) := by
  obtain ⟨v, image⟩ := multiplicationStockImage8 k F u
  have ready : StairField2V3Win.WinImg r.basis v :=
    ⟨image.1, image.2.1, fun q hq =>
      (rel.1.2 q (WindowSignBracket.L_notRY q hq)).trans (image.2.2 q hq)⟩
  let A := StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.paritySetup
  let B := StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram
  let mA := m.take (measurementCount A)
  let mB := m.drop (measurementCount A)
  let u9 := joinTapes (cut (xps k) 8) u mA
  have rel9 := oddRel_disjoint A (disjoint_ryWires_append
    (disjoint_ryWires_fieldRename unprefix_notRY) paritySetup_notRY) rel mA
  have rel10 := oddRel_disjoint B (disjoint_ryWires_append hostedX_notRY
    (disjoint_ryWires_fieldRename clearProgram_notRY)) rel9 mB
  have shape : StairField2V3Win.SXW = A ++ B := by
    simp only [StairField2V3Win.SXW, A, B, List.append_assoc]
  refine ⟨joinTapes (cut (xps k) 9) u9 mB, ?_⟩
  rw [WindowSignBracket.sxn_eq_sxw r v ready m m, shape, run_append A,
    cut_succ (xps k) 9 (xL k 9 (by decide)), x9_L, joined]
  dsimp only [u9]
  rw [cut_succ (xps k) 8 (xL k 8 (by decide)), x8_L, joined]
  exact rel10

theorem multiplicationBracketPair (x : Nat) (rows : Bank → Nat) (a r : State)
    (m : List Bool) (pair : Paired false x a r rows) :
    ∃ n, Paired false x (run multiplicationBracket m a) (run WindowSignBracket.SXN n r) rows := by
  let A := StairSchedule.paritySetup
  let B := StairSchedule.hostedX ++ WindowParityCaller.signWin
  let mA := m.take (measurementCount WindowFieldParity.setup)
  let mB := m.drop (measurementCount WindowFieldParity.setup)
  have stepA := WindowFieldParity.setup_through pair mA mA
  have stepB := stepA.through B (ExteriorPorts.both WindowExitOuter.hostedX ExteriorPorts.signWinSafeX) mB
  have shape : WindowSignBracket.SXN = A ++ B := by
    simp only [WindowSignBracket.SXN, A, B, List.append_assoc]
  refine ⟨joinTapes A mA mB, ?_⟩
  rw [multiplicationBracket, run_append WindowFieldParity.setup, shape, joined]
  exact stepB

theorem multiplicationLateArchiveFrames {x : Nat} {rows : Bank → Nat} {a r : State}
    (pair : Paired false x a r rows) : LateArchiveFrames (fieldRows rows) r := by
  intro j hj i hi
  obtain ⟨b, rfl⟩ := idAt j hj
  let idx : Fin 16 := ⟨i, Finset.mem_range.mp hi⟩
  have port : StairArchiveRelease.fieldPort (groupId b) i = siteAt b idx := field_ports b idx
  rw [port, rowsAt]
  change r.basis (fieldEquiv (siteAt b idx)) = _
  rw [fieldFix b idx]
  exact pair.stock b idx

theorem multiplicationLateFit {x : Nat} {rows : Bank → Nat} {a r : State}
    (pair : Paired false x a r rows) : Fits (fieldRows rows) (lateRowsCode false) (pullIn a) (pullIn r) :=
  fitsPull fieldEquiv fieldEquiv.injective fieldFix (ExteriorPorts.fits pair)






end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- MultiplicationEndpointBanks
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic MappedCompressed StairField2V3Entry StairField2V3RecScratch
open StairPacket StockArchiveBanks ExteriorPorts W3_Roles StairSiteAvoidance
open private ECDSAAdd.Entrant.W3_ContractsB2.maskArchives_b2
  ECDSAAdd.Entrant.W3_ContractsB2.not_mem_archives_of_testBit_b2
  from ECDSAAdd.Submission.Entrant.Wave3Field
open private ECDSAAdd.Entrant.W3_ContractsA.swap_eq_swB
  from ECDSAAdd.Submission.Entrant.Wave3Initial

attribute [local irreducible] wires renameProgram

private def mulEndpointLayout := Q6EndpointCell.ports base (base 2409)

private def mulEndpointShift (q : Wire) : Wire :=
  if q < 16 then q else piExt0B (q - 16) + 16

private theorem mulEndpointShift_eq (q : Wire) : shifted piExt0 q = mulEndpointShift q := by
  change shiftedFn piExt0 q = mulEndpointShift q
  unfold shiftedFn mulEndpointShift
  split_ifs
  · rfl
  · rw [piExt0_eqB]

private def afterLoanClear (q : Wire) : Bool :=
  !(ECDSAAdd.Entrant.W3_ContractsB2.maskArchives_b2.testBit
    (sigK (StairPlaceFast.swB (base 760) (base 717) (mulEndpointShift q))))

private def beforeLoanClear (q : Wire) : Bool :=
  afterLoanClear (StairPlaceFast.swB (base 719) (base 510) q)

private def beforeBorrowClear (q : Wire) : Bool :=
  beforeLoanClear (StairPlaceFast.swB (InverseTailC.last mulEndpointLayout) mulEndpointLayout.lower q)

private theorem mulEndpointControlsClear :
    afterLoanClear (base 510) = true ∧ afterLoanClear (base 2409) = true ∧
      beforeLoanClear (base 512) = true ∧ beforeLoanClear mulEndpointLayout.sign = true := by
  decide +kernel

open private ECDSAAdd.Entrant.W3_ContractsA.compareSelected_wires_w3 from ECDSAAdd.Submission.Entrant.Wave3Initial

private theorem mulEndpointDecisionClear_corr {x : Wire} :
    ∀ cs : List Correction, x ∈ corrWs cs → x ∈ correctionWires cs
  | [], h => by simp [corrWs] at h
  | .Z t :: cs, h => by
    simp only [corrWs, List.mem_cons] at h
    simp only [correctionWires, Finset.mem_union, Finset.mem_singleton]
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (mulEndpointDecisionClear_corr cs h)
  | .CZ a b :: cs, h => by
    simp only [corrWs, List.mem_cons] at h
    simp only [correctionWires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (mulEndpointDecisionClear_corr cs h)

private theorem mulEndpointDecisionClear_instr {x : Wire} (i : Instr) (h : x ∈ instrWs i) : x ∈ i.wires := by
  cases i with
  | X t => simpa [instrWs, Instr.wires] using h
  | CX a t => simpa [instrWs, Instr.wires] using h
  | CCX a b t => simpa [instrWs, Instr.wires] using h
  | measureX t c0 c1 =>
    simp only [instrWs, List.mem_cons, List.mem_append] at h
    simp only [Instr.wires, Finset.mem_union, Finset.mem_singleton]
    rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (mulEndpointDecisionClear_corr c0 h))
    · exact Or.inr (mulEndpointDecisionClear_corr c1 h)

private theorem mulEndpointDecisionClear_mem :
    ∀ (P : Program) (i : Instr), i ∈ P → ∀ x ∈ i.wires, x ∈ wires P
  | [], _, hi, _, _ => absurd hi List.not_mem_nil
  | j :: P, i, hi, x, hx => by
    simp only [wires, Finset.mem_union]
    rcases List.mem_cons.mp hi with rfl | hi'
    · exact Or.inl hx
    · exact Or.inr (mulEndpointDecisionClear_mem P i hi' x hx)

private theorem mulEndpointDecisionClear_sites (c : Wire → Bool) (P : Program)
    (h : ∀ x ∈ wires P, c x = true) : allSites c P = true := by
  unfold allSites
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro x hx
  exact h x (mulEndpointDecisionClear_mem P i hi x (mulEndpointDecisionClear_instr i hx))

private theorem mulEndpointDecisionClear :
    allSites beforeBorrowClear (OddFullPass.InverseTailCOdd.decisionOddLoan44 mulEndpointLayout) = true := by
  have sites : allSites beforeBorrowClear (OddFullPass.InverseTailCOdd.prepOddClean mulEndpointLayout) = true ∧
      (mulEndpointLayout.sign :: mulEndpointLayout.parity :: mulEndpointLayout.low.getD 0 0 ::
        mulEndpointLayout.ylow.getD 0 0 :: (mulEndpointLayout.ylow ++ mulEndpointLayout.low)).all
          beforeBorrowClear = true := by
    decide +kernel
  have inList := List.all_eq_true.mp sites.2
  apply mulEndpointDecisionClear_sites
  intro u hd
  unfold OddFullPass.InverseTailCOdd.decisionOddLoan44 at hd
  simp only [wires_append, wires_reverse, Finset.mem_union] at hd
  rcases hd with (((h1 | h2) | h3) | h4) | h5
  · exact allSites_sound sites.1 u h1
  · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at h2
    apply inList
    simp only [List.mem_cons, List.mem_append]
    tauto
  · have hs := List.mem_toFinset.mp (ECDSAAdd.Entrant.W3_ContractsA.compareSelected_wires_w3 _ _ _ _ _ _ h3)
    simp only [List.mem_cons, List.mem_append] at hs
    apply inList
    simp only [List.mem_cons, List.mem_append]
    rcases hs with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_of_mem_drop h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_of_mem_drop h)))))
  · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at h4
    apply inList
    simp only [List.mem_cons, List.mem_append]
    tauto
  · exact allSites_sound sites.1 u h5

private theorem mulEndpointRawClear_append (c : Wire → Bool) (P Q : Program) :
    allSites c (P ++ Q) = (allSites c P && allSites c Q) := by
  simp only [allSites, List.all_append]

private theorem mulEndpointRawClear_copy (c : Wire → Bool) :
    ∀ (ys rs : List Wire), ys.all c = true → rs.all c = true → allSites c (copyRegister none ys rs) = true
  | a :: ys, b :: rs, hy, hr => by
    have ih := mulEndpointRawClear_copy c ys rs (by simp_all) (by simp_all)
    simp only [List.all_cons, Bool.and_eq_true] at hy hr
    rw [copyRegister, mulEndpointRawClear_append, ih]
    simp [allSites, copyGate, instrWs, hy.1, hr.1]
  | [], _, _, _ => by simp [copyRegister, allSites]
  | _ :: _, [], _, _ => by simp [copyRegister, allSites]

private theorem mulEndpointRawClear_add (c : Wire → Bool) (s : Wire) (hs : c s = true) (ys : List Wire) :
    ∀ (rs : List Wire), ys.all c = true → rs.all c = true →
      allSites c (OddFullPass.InverseTailCOdd.rawAddClean s ys rs) = true := by
  induction ys with
  | nil => intro rs _ _; simp [OddFullPass.InverseTailCOdd.rawAddClean, allSites]
  | cons y0 ys1 ih1 =>
    intro rs hy hr
    cases ys1 with
    | nil => simp [OddFullPass.InverseTailCOdd.rawAddClean, allSites]
    | cons y1 ys2 =>
      cases ys2 with
      | nil =>
        cases rs with
        | nil => simp [OddFullPass.InverseTailCOdd.rawAddClean, allSites]
        | cons r1 rs1 =>
          cases rs1 with
          | nil => simp_all [OddFullPass.InverseTailCOdd.rawAddClean, allSites, instrWs]
          | cons _ _ => simp [OddFullPass.InverseTailCOdd.rawAddClean, allSites]
      | cons y2 ys3 =>
        cases rs with
        | nil => simp [OddFullPass.InverseTailCOdd.rawAddClean, allSites]
        | cons r1 rs1 =>
          cases rs1 with
          | nil => simp [OddFullPass.InverseTailCOdd.rawAddClean, allSites]
          | cons r2 rs2 =>
            have ih := ih1 (r2 :: rs2) (by simp_all) (by simp_all)
            rw [OddFullPass.InverseTailCOdd.rawAddClean, mulEndpointRawClear_append, mulEndpointRawClear_append, ih]
            simp_all [OddFullPass.InverseTailCOdd.rawCarryStep, allSites, instrWs]

private theorem mulEndpointRawClear :
    allSites beforeBorrowClear (OddFullPass.InverseTailCOdd.rawOddLoan44 mulEndpointLayout) = true := by
  have sites : beforeBorrowClear mulEndpointLayout.sign = true ∧
      mulEndpointLayout.y.all beforeBorrowClear = true ∧ mulEndpointLayout.r.all beforeBorrowClear = true ∧
      allSites beforeBorrowClear [.X mulEndpointLayout.sign,
        .CX (mulEndpointLayout.y.getD 0 0) (mulEndpointLayout.r.getD 1 0),
        .CX mulEndpointLayout.sign (mulEndpointLayout.r.getD 1 0)] = true ∧
      allSites beforeBorrowClear [.X mulEndpointLayout.sign,
        .CX (mulEndpointLayout.y.getD 0 0) (mulEndpointLayout.r.getD 0 0),
        .CX mulEndpointLayout.sign (mulEndpointLayout.r.getD 0 0)] = true := by
    decide +kernel
  have rdrop : (mulEndpointLayout.r.drop 1).all beforeBorrowClear = true :=
    List.all_eq_true.mpr fun x hx => List.all_eq_true.mp sites.2.2.1 x (List.mem_of_mem_drop hx)
  unfold OddFullPass.InverseTailCOdd.rawOddLoan44
  rw [mulEndpointRawClear_append, mulEndpointRawClear_append, mulEndpointRawClear_append,
    mulEndpointRawClear_copy _ _ _ sites.2.1 sites.2.2.1, sites.2.2.2.1,
    mulEndpointRawClear_add _ _ sites.1 _ _ sites.2.1 rdrop, sites.2.2.2.2]
  rfl

private theorem mulEndpointCorrectionClear (q : Wire)
    (used : q ∈ wires (correctionOddLoan61 mulEndpointLayout)) : beforeBorrowClear q = true := by
  let L := mulEndpointLayout
  let y0 := L.y.getD 0 0
  have pre : allSites beforeBorrowClear ([.CX L.r0 y0, .CX L.sign y0] : Program) = true := by decide +kernel
  have core : ∀ v ∈ wires (correctionLoan61 L),
      (fun z => beforeBorrowClear (StairPlaceFast.swB (base 713) y0 z)) v = true := by
    have sites : (L.parity :: L.one :: (L.r ++ L.carry)).all
        (fun z => beforeBorrowClear (StairPlaceFast.swB (base 713) y0 z)) = true ∧
        allSites (fun z => beforeBorrowClear (StairPlaceFast.swB (base 713) y0 z))
          (signComplement L.ymsb L.r) = true := by
      decide +kernel
    have hlen_c : (mappedConstant (some L.parity) 256 p).length = L.r.length ∧
        (L.carry.take 255).length + 1 = L.r.length ∧
        61 + 1 ≤ (L.carry.take 255).length ∧
        61 ≤ (retiredRoles62.take 61).length := by decide +kernel
    have hnd1 : (L.one :: (L.r ++ L.carry.take 255)).Nodup :=
      PeakNodup.nodup_of_mask _ (by decide +kernel)
    have hnd2 : ((retiredRoles62.take 61).take 61 ++ (L.carry.take 255).take 61).Nodup :=
      PeakNodup.nodup_of_mask _ (by decide +kernel)
    have hpar_not : L.parity ∉ L.one :: (L.r ++ L.carry.take 255) := by decide +kernel
    have haway : ∀ w ∈ mappedWires (mappedConstant (some L.parity) 256 p),
        w ∉ L.one :: (L.r ++ L.carry.take 255) := fun w hw => by
      have := (Option.mem_some_iff.mp (mappedConstant_wires (some L.parity) 256 p w hw)).symm
      subst this; exact hpar_not
    have hrole_chk :
        ((retiredRoles62.take 61).take 61).all (fun r =>
          !(L.r.contains r) && decide (r ≠ L.parity) && decide (r ≠ L.one) &&
          !(((L.carry.take 255).take 62).contains r)) = true := by
      decide +kernel
    have hsub61 := StairLoanSupport.mappedSubLoan_support_lift 61 (retiredRoles62.take 61)
      (mappedConstant (some L.parity) 256 p) L.r (L.carry.take 255) L.one
      hlen_c.1 hlen_c.2.1 hlen_c.2.2.1 hlen_c.2.2.2 hnd1 haway hnd2
      (fun r hr hmem => by
        have h0 := List.all_eq_true.mp hrole_chk r hr
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h0
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with ((hm1 | hm2) | hm3) | hm4
        · have hmp : r ∈ mappedWires (mappedConstant (some L.parity) 256 p) := by
            have htk : mappedWires ((mappedConstant (some L.parity) 256 p).take 62) ⊆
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
        have h0 := List.all_eq_true.mp hrole_chk r hr
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h0
        exact Bool.false_ne_true (h0.1.1.1.symm.trans (List.contains_iff_mem.mpr hmem)))
    have inSites : ∀ z ∈ wires (StairLoan.mappedSubLoan 61 (retiredRoles62.take 61)
        (mappedConstant (some L.parity) 256 p) L.r (L.carry.take 255) L.one),
        z ∈ L.parity :: L.one :: (L.r ++ L.carry) := by
      intro z hz
      rcases Finset.mem_union.mp (hsub61 hz) with h1 | h2
      · have hmw := List.mem_toFinset.mp (mappedSub_wires_subset _ _ _ _ (Finset.mem_sdiff.mp h1).1)
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_assoc] at hmw
        rcases hmw with hbit | hr | hc | rfl
        · have heq := (Option.mem_some_iff.mp (mappedConstant_wires (some L.parity) 256 p z hbit)).symm
          exact heq ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hr))
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_of_mem_take hc)))
        · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_of_mem_take (List.mem_of_mem_take (List.mem_toFinset.mp h2)))))
    intro v hv
    unfold correctionLoan61 at hv
    simp only [wires_append, Finset.mem_union] at hv
    rcases hv with (hs1 | h61) | hs2
    · exact allSites_sound sites.2 v hs1
    · exact List.all_eq_true.mp sites.1 v (inSites v h61)
    · exact allSites_sound sites.2 v hs2
  have post : allSites beforeBorrowClear ([.CX L.r0 y0, .CX L.sign y0, .CX L.parity y0] : Program) = true := by
    decide +kernel
  change q ∈ wires (correctionOddLoan61 L) at used
  unfold correctionOddLoan61 at used
  simp only [wires_append, Finset.mem_union] at used
  rcases used with (first | middle) | last
  · exact allSites_sound pre q first
  · rw [renameProgram_support] at middle
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp middle
    rw [ECDSAAdd.Entrant.W3_ContractsA.swap_eq_swB]
    exact core v hv
  · exact allSites_sound post q last

private theorem mulEndpointBodyClear (q : Wire)
    (used : q ∈ wires (paddedOddLoan62 mulEndpointLayout (base 512))) : beforeLoanClear q = true := by
  let L := mulEndpointLayout
  have tail : allSites beforeBorrowClear
      ([.CX L.r0 L.parity, .CX (L.ylow.headD L.ymsb) L.parity, .CX L.sign L.parity] : Program) = true := by
    decide +kernel
  change q ∈ wires (paddedOddLoan62 L (base 512)) at used
  unfold paddedOddLoan62 halfOddLoan62 tailBorrowedOddLoan62 at used
  simp only [wires_append, Finset.mem_union] at used
  rcases used with (((first | middle) | last) | pad)
  · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at first
    rw [first]
    exact mulEndpointControlsClear.2.2.2
  · rw [renameProgram_support] at middle
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp middle
    unfold InverseTailC.borrowSwap
    rw [ECDSAAdd.Entrant.W3_ContractsA.swap_eq_swB]
    change beforeBorrowClear v = true
    unfold tailProgramOddLoan62 at hv
    simp only [wires_append, Finset.mem_union] at hv
    rcases hv with ((decision | raw) | correction) | cleanup
    · exact allSites_sound mulEndpointDecisionClear v decision
    · exact allSites_sound mulEndpointRawClear v raw
    · exact mulEndpointCorrectionClear v correction
    · exact allSites_sound tail v cleanup
  · simp only [wires, Instr.wires, Finset.mem_union, Finset.mem_singleton,
      Finset.notMem_empty, or_false] at last
    rw [last]
    exact mulEndpointControlsClear.2.2.2
  · have target := (InverseEndpointWires.pad_facts 256 (base 512)).2.2.2.1 pad
    rw [Finset.mem_singleton.mp target]
    exact mulEndpointControlsClear.2.2.1

private theorem mulEndpointLogicalClear :
    Clear (renameProgram (OB5.sig 511) endPacket760OddLoanExt) := by
  intro q archive used
  unfold endPacket760OddLoanExt at used
  rw [renameProgram_support] at used
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp used
  rw [renameProgram_support] at hu
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
  rw [renameProgram_support] at hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  have after : afterLoanClear w = true := by
    rcases Finset.mem_union.mp (ControlLoan1589.loanWindow_support _ _ _ _ hw) with extra | body
    · rcases Finset.mem_insert.mp extra with rfl | flag
      · exact mulEndpointControlsClear.1
      · rw [Finset.mem_singleton.mp flag]
        exact mulEndpointControlsClear.2.1
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp body
      rw [ECDSAAdd.Entrant.W3_ContractsA.swap_eq_swB]
      exact mulEndpointBodyClear z hz
  apply ECDSAAdd.Entrant.W3_ContractsB2.not_mem_archives_of_testBit_b2 _ archive
  simpa only [afterLoanClear, sigK_eq, ← mulEndpointShift_eq, ← ECDSAAdd.Entrant.W3_ContractsA.swap_eq_swB] using after

theorem multiplicationEndpointBanks :
    Clear (liftF (HalfFieldOB5.copyN ++ renameProgram (OB5.sig 511) endPacket760OddLoanExt)) := by
  rw [show liftF (HalfFieldOB5.copyN ++ renameProgram (OB5.sig 511) endPacket760OddLoanExt) = _ from
    ExteriorPorts.placedShape _]
  exact ExteriorPorts.fieldMapped (both WindowExteriorFixed.copy mulEndpointLogicalClear)



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- MultiplicationThroughXps10
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 600000

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Secp256k1
open StairConcreteAssembly StairField2V3Seg StairField13V3 StairField13V3Clean
open StairPacket WindowFieldMask WindowFieldJourney ExteriorPorts
open OddStockLockstep W3_ContractsB3a

attribute [local irreducible] run measurementCount cut

def multiplicationReferenceThroughXps10 : Program :=
  ((mulP03 ++ multiplicationEndpoint) ++ multiplicationRows101100) ++ WindowSignBracket.SXN

/-- The candidate prefix and one executed odd reference both reach the recorded multiplication cut 10. -/
theorem actualMultiplicationAt10 (k : Nat) {o s : State} (F : ExitFrame k s)
    (ag : AgreeOutsideR o s) (hR : regValue fieldR o.basis = P1Life.oddWord (F.Y / 2))
    (m : List Bool) :
    let rows := fieldRows (StockRowVector.rows F.x p)
    ∃ (u n : List Bool),
      let r := run multiplicationReferenceThroughXps10 n o
      Fits rows (lateRowsCode false) (pullIn (run multiplicationThroughXps10 m o)) (pullIn r) ∧
      LateArchiveFrames rows r ∧
      OddRel P1Life.oddWord P1Life.oddWord r (run (cut (xps k) 10) u s) := by
  intro rows
  let A4 := multiplicationOpening425 ++ multiplicationParityAndClear
  let A7 := A4 ++ multiplicationEndpoint
  let A8 := A7 ++ multiplicationRows101100
  let R7 := mulP03 ++ multiplicationEndpoint
  let R8 := R7 ++ multiplicationRows101100
  let m8 := m.take (measurementCount A8)
  let m7 := m8.take (measurementCount A7)
  let m4 := m7.take (measurementCount A4)
  let mEnd := m7.drop (measurementCount A4)
  let mGroup := m8.drop (measurementCount A7)
  let mBracket := m.drop (measurementCount A8)
  let a4 := run A4 m4 o
  let a7 := run multiplicationEndpoint mEnd a4
  let a8 := run multiplicationRows101100 mGroup a7
  obtain ⟨n4, pair4⟩ := multiplicationOpeningPairedAt4 k F ag m4
  let r4 := run mulP03 n4 o
  let r7 := run multiplicationEndpoint mEnd r4
  let r8 := run multiplicationRows101100 mGroup r7
  obtain ⟨u7, rel7⟩ := multiplicationEndpointReference k F ag hR n4 mEnd
  have endpointClear : Clear multiplicationEndpoint := by
    unfold multiplicationEndpoint
    exact multiplicationEndpointBanks
  have rowsClear : Clear multiplicationRows101100 := by
    unfold multiplicationRows101100
    exact terminalGroupBanks false
  have pair7 := pair4.through multiplicationEndpoint endpointClear mEnd
  have pair8 := pair7.through multiplicationRows101100 rowsClear mGroup
  let u8 := joinTapes (cut (xps k) 7) u7 mGroup
  have rel8 : OddRel P1Life.oddWord P1Life.oddWord r8 (run (cut (xps k) 8) u8 s) :=
    multiplicationTerminalPackets k F r7 u7 mGroup rel7
  obtain ⟨mb, pair10⟩ := multiplicationBracketPair F.x (StockRowVector.rows F.x p) a8 r8 mBracket pair8
  obtain ⟨u, rel10⟩ := multiplicationStockBracket k F r8 u8 mb rel8
  let n7 := joinTapes mulP03 n4 mEnd
  let n8 := joinTapes R7 n7 mGroup
  let n := joinTapes R8 n8 mb
  have runR7 : run R7 n7 o = r7 := joined mulP03 multiplicationEndpoint n4 mEnd o
  have runR8 : run R8 n8 o = r8 :=
    (joined R7 multiplicationRows101100 n7 mGroup o).trans
      (congrArg (run multiplicationRows101100 mGroup) runR7)
  have reference : run multiplicationReferenceThroughXps10 n o = run WindowSignBracket.SXN mb r8 :=
    (joined R8 WindowSignBracket.SXN n8 mb o).trans
      (congrArg (run WindowSignBracket.SXN mb) runR8)
  have runA7 : run A7 m7 o = a7 := run_append A4 multiplicationEndpoint m7 o
  have runA8 : run A8 m8 o = a8 :=
    (run_append A7 multiplicationRows101100 m8 o).trans
      (congrArg (run multiplicationRows101100 mGroup) runA7)
  have shape : multiplicationThroughXps10 = A8 ++ multiplicationBracket := by
    simp only [multiplicationThroughXps10, A4, A7, A8, List.append_assoc]
  have candidate : run multiplicationThroughXps10 m o = run multiplicationBracket mBracket a8 :=
    (congrArg (fun P => run P m o) shape).trans
      ((run_append A8 multiplicationBracket m o).trans
        (congrArg (run multiplicationBracket mBracket) runA8))
  let outcome (a r : State) : Prop :=
    Fits rows (lateRowsCode false) (pullIn a) (pullIn r) ∧ LateArchiveFrames rows r ∧
      OddRel P1Life.oddWord P1Life.oddWord r (run (cut (xps k) 10) u s)
  have checked : outcome (run multiplicationBracket mBracket a8) (run WindowSignBracket.SXN mb r8) :=
    ⟨multiplicationLateFit pair10, multiplicationLateArchiveFrames pair10, rel10⟩
  exact ⟨u, n, (congrArg₂ outcome candidate reference).mpr checked⟩



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- MultiplicationSuffixMeeting
namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairPhysicalLayout StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldView WindowFieldJourney OddStockLockstep
open W3_Roles W3_Walk395 W3_Assembly W3_ContractsB3a

open private ECDSAAdd.Entrant.W3_ContractsB3.firstBankSites
  ECDSAAdd.Entrant.W3_ContractsB3.firstBankIncludes
  from ECDSAAdd.Submission.Entrant.Wave3Initial

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
attribute [local irreducible] run wires measurementCount renameProgram cut

open ExteriorPorts

theorem multiplicationSuffixMeeting (k : Nat) {s : State} (F : ExitFrame k s)
    (rb : ∀ j ∈ bankIds, fieldRows (StockRowVector.rows F.x p) j < 63145)
    (history : ∀ j ∈ bankIds, ArchiveStockRows.Chronology (5 * j - 5) F.x ECDSAAdd.p (fieldRows (StockRowVector.rows F.x p) j))
    (a r : State) (u10 m : List Bool)
    (fit : Fits (fieldRows (StockRowVector.rows F.x p)) (lateRowsCode false) (pullIn a) (pullIn r)) (frames : LateArchiveFrames (fieldRows (StockRowVector.rows F.x p)) r)
    (rel : OddRel P1Life.oddWord P1Life.oddWord r (run (cut (xps k) 10) u10 s)) :
    ∃ u24 : List Bool,
      MultiplicationMeeting F.x (run (StairSchedule.fieldRename exitLowSuffixQ1524) m a) (run (cut (xps k) 24) u24 s) ∧
      regValue fieldR (run (StairSchedule.fieldRename exitLowSuffixQ1524) m a).basis = P1Life.oddWord (F.Y * (F.x : Fp) / 2) := by
  let t79 := m.drop (measurementCount lateMultiplicationSpan)
  let tWalk := t79.drop (measurementCount (liftF row395PacketsMul))
  let t78 := tWalk.drop (measurementCount (liftF multiplicationWalk425To395))
  let tUn := t78.drop (measurementCount (liftF (group78SignExt false)))
  let tFp := tUn.drop (measurementCount (StairSchedule.fieldRename FourScratchWindow.unprefix))
  let rows := fieldRows (StockRowVector.rows F.x p)
  let mLate := m.take (measurementCount lateMultiplicationSpan)
  let m79 := t79.take (measurementCount (liftF row395PacketsMul))
  let mWalk := tWalk.take (measurementCount (liftF multiplicationWalk425To395))
  let m78 := t78.take (measurementCount (liftF (group78SignExt false)))
  let mUn := tUn.take (measurementCount (StairSchedule.fieldRename FourScratchWindow.unprefix))
  obtain ⟨u21, r21, fit21, rel21, _, _⟩ := lateMultiplicationSpan_bytes k F rows a r u10 mLate fit frames rel
  let a21 := run lateMultiplicationSpan mLate a
  have raw := multiplicationActualPhysical79 k F a21 r21 u21 m79 mWalk rb history fit21 rel21
  obtain ⟨n79,n78,_,rel23,_,fit24,fit79,kept⟩ := multiplicationThroughPacketTracked k F rows rb history
    a21 r21 u21 m79 mWalk m78 mUn tFp fit21 rel21 raw
  let a79 := run (liftF row395PacketsMul) m79 a21
  let r79 := run (liftF (WindowFieldCosts.ogroup false 79 6)) n79 r21
  let a395 := run (liftF multiplicationWalk425To395) mWalk a79
  let a22 := run (liftF (group78SignExt false)) m78 a395
  let r22 := run (liftF (WindowFieldCosts.ogroup false 1 78)) n78 r79
  let un := StairSchedule.fieldRename FourScratchWindow.unprefix
  let a23 := run un mUn a22
  let r23 := run un mUn r22
  let u22 := joinTapes (cut (xps k) 21) u21 (joinTapes (liftF (WindowFieldCosts.ogroup false 79 6)) n79 n78)
  let u23 := joinTapes (cut (xps k) 22) u22 mUn
  let u24 := joinTapes (cut (xps k) 23) u23 tFp
  let a24 := run (StairSchedule.fieldRename (firstPacketQ1524 false)) tFp a23
  let r24 := run (StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf false)) tFp r23
  have value := multiplicationFirstLogical24 k F r23 u23 tFp rel23
  have meeting := trackedReturnMeeting k F r21 u21 n79 mWalk u24 a79 a24 r24 rel21 fit79 fit24 value.1 kept
  have field := multiplicationRegisterKept rows _ a24 r24 fit24
  have eq : run (StairSchedule.fieldRename exitLowSuffixQ1524) m a = a24 := by
    rw [multiplicationLowSuffixProgram, run_append lateMultiplicationSpan,
      run_append (liftF row395PacketsMul), run_append (liftF multiplicationWalk425To395),
      run_append (liftF (group78SignExt false)), run_append (StairSchedule.fieldRename FourScratchWindow.unprefix)]
  exact ⟨u24, eq.symm ▸ meeting, eq.symm ▸ (field.trans value.2)⟩


end ECDSAAdd.Entrant.W3_ContractsB3
end

section
-- MultiplicationBeforeUnpack
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open W3_ContractsB2 WindowFieldView ExteriorPorts


def multiplicationBeforeUnpack := multiplicationThroughXps10 ++ StairSchedule.fieldRename exitLowSuffixQ1524
def multiplicationStockBeforeUnpack := Stair44Kernel.mulLead ++ StairHostsSchedule.exitFieldHosted checkpointPrimitives hostPlan

theorem beforeUnpackStockCut (k : Nat) {s : State} (F : ExitFrame k s) (m : List Bool) :
    run multiplicationStockBeforeUnpack m s = run (cut (xps k) 24) m s := by
  have before : run multiplicationStockBeforeUnpack m s = run (Stair44MultiplyCut.beforeClose hostPlan) m s := by
    rw [multiplicationStockBeforeUnpack, Stair44MultiplyCut.beforeClose,run_append,run_append,WindowStockHead.countM,
      WindowStockHead.leadM k F]
  rw [before,←Stair44MultiplyCut.selected k hostPlan]
  unfold cut
  exact Stair44HostedCut.exit k 24 s ⟨F⟩ m

theorem beforeUnpackMeeting (k : Nat) {o s : State} (F : ExitFrame k s) (ag : AgreeOutsideR o s)
    (value : regValue fieldR o.basis = P1Life.oddWord (F.Y/2)) (m : List Bool) :
    ∃ u : List Bool, MultiplicationMeeting F.x (run multiplicationBeforeUnpack m o)
        (run multiplicationStockBeforeUnpack u s) ∧
      regValue fieldR (run multiplicationBeforeUnpack m o).basis = P1Life.oddWord (F.Y * (F.x : Fp) / 2) := by
  let t := m.take (measurementCount multiplicationThroughXps10)
  let tail := m.drop (measurementCount multiplicationThroughXps10)
  obtain ⟨u10,n10,fit,frames,rel⟩ := actualMultiplicationAt10 k F ag value t
  obtain ⟨_,pair⟩ := multiplicationOpening425_pair k F ag []
  obtain ⟨rb,hist⟩ := ExteriorEntryCut.history pair.labels
  obtain ⟨u,meet,odd⟩ := multiplicationSuffixMeeting k F rb hist (run multiplicationThroughXps10 t o)
    (run multiplicationReferenceThroughXps10 n10 o) u10 tail fit frames rel
  refine ⟨u, ?_⟩
  rw [beforeUnpackStockCut k F, multiplicationBeforeUnpack,run_append]
  exact ⟨meet,odd⟩

theorem rawMulPieces (k : Nat) : multiplicationQ1524Raw k =
    multiplicationBeforeUnpack ++ renameProgram phaseHost (firstUnpack395Head ++ mulAfterQ1524 k) := by
  rw [multiplicationQ1524Raw,mulHeadQ1524_prefix_xps10, Six505.rename_append]
  simp only [multiplicationBeforeUnpack,List.append_assoc]

theorem stockMulPieces (k : Nat) : Stair44Kernel.multiplication k =
    multiplicationStockBeforeUnpack ++ renameProgram phaseHost (WindowWalkCosts.firstUnpackHead ++
      ((WindowWalkCosts.firstUnpackTail ++ Stair44WalkRun.backward true 409) ++
      renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k))) := by
  rw [WindowMiddleContract.old_mul_head_split425]
  simp only [WindowMiddleContract.oldMulHead425, multiplicationStockBeforeUnpack, Six505.rename_append, List.append_assoc]




end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- MultiplicationRestUnpack
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open W3_ContractsB2 WindowFieldView ExteriorPorts


theorem restUnpack395Fixed : renameProgram Stair44WalkMap.rest firstUnpack395Head = firstUnpack395Head := by
  have checkedHead : (dSite117 116 :: dSite117 117 :: realSites117).all (fun v =>
      decide (Stair44WalkMap.rest (StairPhysicalLayout.phaseRelabel v) = StairPhysicalLayout.phaseRelabel v)) = true := by
    rw [realSites117_lit]; decide +kernel
  have checkedReturn : StairWireCheck.allSites (fun q => decide (Stair44WalkMap.rest q = q)) phaseBReturn117 = true := by
    decide +kernel
  have fixed : ∀ q ∈ wires firstUnpack395Head, Stair44WalkMap.rest q = q := by
    intro q hq
    rw [firstUnpack395Head, wires_append, Finset.mem_union, renameProgram_support] at hq
    rcases hq with head | ret
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp head
      have site : v ∈ dSite117 116 :: dSite117 117 :: realSites117 := by
        rw [unpack117Full, wires_append, wires_append, Finset.mem_union, Finset.mem_union] at hv
        rcases hv with (hr | hc) | hs
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_toFinset.mp (relocate117_wires_sub.2 hr)))
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_toFinset.mp (codec117_wires_sub.2 hc)))
        · rw [signExt117, StairBridgeSign.signExtend_support, List.mem_toFinset] at hs
          rcases List.mem_cons.mp hs with h | h
          · exact h ▸ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_singleton.mp h ▸ List.mem_cons_self)
      exact of_decide_eq_true (List.all_eq_true.mp checkedHead v site)
    · exact of_decide_eq_true (StairWireCheck.allSites_sound _ _ checkedReturn q ret)
  exact (renameProgram_congr_support _ id _ fixed).trans (StairField2V3Win.renameProgram_id' _)

theorem restFixedNative (x : Nat) (a b : State) (rows : Bank → Nat) (pair : Paired true x a b rows)
    (fixed : pullState Stair44WalkMap.rest a = a) : pullState Stair44WalkMap.rest b = b := by
  apply State.extensionality
  · rfl
  · funext q
    change b.basis (Stair44WalkMap.rest q) = b.basis q
    by_cases site : q ∈ archives
    · obtain ⟨k,j,rfl⟩ := StockArchiveBanks.bank_rep _ site
      rw [StockPlacedWindow.fixed]
    · have movedOff : Stair44WalkMap.rest q ∉ archives := by
        intro mem
        obtain ⟨k,j,eq⟩ := StockArchiveBanks.bank_rep _ mem
        have eq' := Stair44WalkMap.rest.injective ((StockPlacedWindow.fixed k j).trans eq)
        exact site (eq' ▸ StockArchiveBanks.mem k j)
      exact (pair.equality.2 _ movedOff).symm.trans
        ((congrArg (fun v : State => v.basis q) fixed).trans (pair.equality.2 _ site))



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- MultiplicationCanonicalUndo
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open W3_ContractsB2 WindowFieldView ExteriorPorts


private theorem replayIdentityAtOther (P : Program) (m : List Bool) (a r : State)
    (agree : ∀ q ∈ wires P, a.basis q = r.basis q) (returns : run P m a = a) : run P m r = r := by
  have same := Arithmetic.run_local_increment P a r m agree
  rw [returns] at same
  apply State.extensionality
  · have delta := same.1
    cases h : r.phase <;> cases v : a.phase <;> simpa [h,v] using delta.symm
  · funext q
    by_cases hit : q ∈ wires P
    · exact (same.2 q hit).symm.trans (agree q hit)
    · exact run_preserves_outside P m r q hit

private theorem stockUndoFromShadow (P Q : Program) (x : Nat) (a r : State) (m : List Bool)
    (pair : Paired true x a r (StockRowVector.rows x p)) (pc : Clear P) (qc : Clear Q)
    (inverse : run Q m (run P [] a) = a) : run Q m (run P [] r) = r := by
  have clear := both pc qc
  have back : run (P ++ Q) (joinTapes P [] m) a = a := (joined P Q [] m a).trans inverse
  have use := replayIdentityAtOther (P ++ Q) (joinTapes P [] m) a r
    (fun q hit => pair.equality.2 q (fun site => clear q site hit)) back
  rwa [joined] at use

theorem multiplicationStock425Undo (x : Nat) (good : WideReference.Bounds x p) (raw : State)
    (stage : Rolling1588.Integer.Stage base true x p 45 raw.basis) (m : List Bool) :
    run WindowWalkCosts.firstUnpackHead m (multiplicationNative425 raw) = StockBackWindow.stock true raw := by
  let pair := StockBackWindow.shadow true x good raw stage (StockNativeCompare.normalized true x good)
  exact stockUndoFromShadow WindowWalkCosts.firstPackTail WindowWalkCosts.firstUnpackHead x
    (StockBackWindow.real true raw) (StockBackWindow.stock true raw) m pair firstPackTail_free firstUnpackHead_free
    (firstPackTail_unpack_id x good raw stage (StockNativeCompare.normalized true x good)
      (stage45_clear01 x raw stage) [] [] m)

theorem multiplication395Undo (x : Nat) (good : WideReference.Bounds x p) (raw : State)
    (stage : Rolling1588.Integer.Stage base true x p 45 raw.basis) (m : List Bool) :
    run (firstUnpack395Head ++ mixedTrue395R) m (openingPacked395 [] raw) = pullState (OB5.sig 44) raw := by
  have norm := StockNativeCompare.normalized true x good
  have clear := stage45_clear01 x raw stage
  have frame := mixedTrue395_pack_state x good raw stage norm clear [] [] [] []
  have undo := cut395WalkR_mixedTrue395R_eq_425 x good raw stage norm clear [] [] m
  rw [frame.1, frame.2.2.1] at undo
  exact undo



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- MultiplicationPlacedInverse
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open W3_ContractsB2 WindowFieldView ExteriorPorts


def undo395Placed : Program := firstUnpack395Head ++ StockPlacedBack.R mixedTrue395R
def undo425Placed : Program := WindowWalkCosts.firstUnpackHead ++
  StockPlacedBack.R (WindowWalkCosts.firstUnpackTail ++ Rolling1588.reverse true 45 380)

private theorem fixedFirstRun (p : Equiv.Perm Wire) (P : Program) (s : State) (t : List Bool)
    (shape : renameProgram p P = P) (fix : pullState p s = s) : pullState p (run P t s) = run P t s := by
  have e := run_rename p p.injective P t s
  rwa [shape,fix] at e

private theorem twoPlaced (p : Equiv.Perm Wire) (P Q : Program) (s goal : State) (t : List Bool)
    (same : ∀ v, pullState p (run P v s) = run P v s)
    (undo : run (P ++ Q) t s = goal) : pullState p (run (P ++ renameProgram p Q) t s) = goal := by
  rw [run_append P,run_rename _ p.injective,same,←run_append P]
  exact undo

theorem placedInverseMeeting (x : Nat) (good : WideReference.Bounds x p) (raw : State)
    (st : Rolling1588.Integer.Stage base true x p 45 raw.basis) (a b : List Bool) :
    run undo395Placed a (openingPacked395 [] raw) = run undo425Placed b (multiplicationNative425 raw) := by
  let norm := StockNativeCompare.normalized true x good
  have stable : pullState Stair44WalkMap.rest (openingPacked395 [] raw) = openingPacked395 [] raw :=
    (mixedTrue395_pack_state x good raw st norm (stage45_clear01 x raw st) [] [] [] []).2.2.2.2.2.2.2.1
  have shadow := StockBackWindow.shadow true x good raw st norm
  have stableStock : pullState Stair44WalkMap.rest (StockBackWindow.stock true raw) = StockBackWindow.stock true raw :=
    restFixedNative x (StockBackWindow.real true raw) (StockBackWindow.stock true raw) _ shadow
      (stockBeforePackingRest x good raw st [])
  have left := twoPlaced Stair44WalkMap.rest firstUnpack395Head mixedTrue395R (openingPacked395 [] raw)
    (pullState (OB5.sig 44) raw) a (fun t => fixedFirstRun _ _ _ t restUnpack395Fixed stable)
    (multiplication395Undo x good raw st a)
  have right : pullState Stair44WalkMap.rest (run undo425Placed b (multiplicationNative425 raw)) =
      pullState (OB5.sig 44) raw := by
    rw [undo425Placed,run_append,StockPlacedBack.R,run_rename _ Stair44WalkMap.rest.injective,
      multiplicationStock425Undo x good raw st, stableStock]
    exact StockBackWindow.stock_undo_true x good raw _ st
  exact MappedCompressed.pullState_perm_injective Stair44WalkMap.rest (left.trans right.symm)


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- MultiplicationUnpackClear
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open W3_ContractsB2 WindowFieldView ExteriorPorts


private theorem closingUnpack117Support : wires unpack117Full ⊆ (d117List ++ realSites117).toFinset := by

  have fromD : d117List.toFinset ⊆ (d117List ++ realSites117).toFinset := by
    intro w used
    exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp used))
  have fromReal : realSites117.toFinset ⊆ (d117List ++ realSites117).toFinset := by
    intro w used
    exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp used))

  unfold unpack117Full
  simp only [wires_append, Finset.union_subset_iff]
  exact ⟨⟨relocate117_wires_sub.2.trans fromReal, codec117_wires_sub.2.trans fromReal⟩,
    signExt117_wires_sub.trans fromD⟩

theorem unplaced395NoR : ∀ q ∈ wires firstUnpack395Head, q ∉ fieldR := by
  have moving : StairWireCheck.allSites notFieldR phaseBReturn117 = true := by decide +kernel
  have clear : (d117List ++ realSites117).all (fun w => notFieldR (phaseRelabel w)) = true := by
    rw [d117List_lit, realSites117_lit]; decide +kernel
  intro q used
  apply (notFieldR_iff q).mp
  simp only [firstUnpack395Head, wires_append, Finset.mem_union] at used
  rcases used with rehosted | move
  · rw [renameProgram_support, Finset.mem_image] at rehosted
    obtain ⟨w, member, rfl⟩ := rehosted
    exact List.all_eq_true.mp clear w (List.mem_toFinset.mp (closingUnpack117Support member))
  · exact StairWireCheck.allSites_sound _ _ moving q move

theorem restFixesR : ∀ q ∈ fieldR, Stair44WalkMap.rest q = q := by
  have checked : fieldR.all (fun q => decide (Stair44WalkMap.rest q = q)) = true := by decide +kernel
  exact fun q h => of_decide_eq_true (List.all_eq_true.mp checked q h)



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- MultiplicationInverseSupport
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open W3_ContractsB2 WindowFieldView ExteriorPorts


theorem inverse395NoR : ∀ q ∈ wires (firstUnpack395Head ++ StockPlacedBack.R mixedTrue395R), q ∉ fieldR := by
  intro q hit
  rw [wires_append, Finset.mem_union] at hit
  rcases hit with first | walk
  · exact unplaced395NoR q first
  rw [StockPlacedBack.R,renameProgram_support] at walk
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp walk
  intro inR
  have baseR : w ∈ fieldR := (Stair44WalkMap.rest.injective (restFixesR _ inR)) ▸ inR
  have range := (WindowCovered.dom_iff w).mp (mixedTrue395_cov_good.2.1 w hw)
  have upper : w ≤ 1812 := range.elim (fun h => Nat.le_trans h.2 (by decide : 529 ≤ 1812))
    (fun rest => rest.elim (fun h => Nat.le_trans h.2 (by decide : 1045 ≤ 1812))
      (fun last => last.elim (fun h => Nat.le_trans h.2 (by decide : 1300 ≤ 1812)) (fun h => h.2)))
  have bounded : ¬ (2072 ≤ w ∧ w < 2328) := fun h => (by decide : ¬ (2072 ≤ 1812)) (h.1.trans upper)
  have h : notFieldR w = true := (Bool.not_eq_true' _).mpr (decide_eq_false_iff_not.mpr bounded)
  exact (notFieldR_iff w).mp h baseR

def commonReturn (k : Nat) := StockPlacedBack.remaining true ++
  renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k)

theorem stockReturnSplit (k : Nat) :
    WindowWalkCosts.firstUnpackHead ++ ((WindowWalkCosts.firstUnpackTail ++ Stair44WalkRun.backward true 409) ++
      renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k)) =
    (WindowWalkCosts.firstUnpackHead ++ StockPlacedBack.R (WindowWalkCosts.firstUnpackTail ++ Rolling1588.reverse true 45 380)) ++
      commonReturn k := by rw [StockPlacedBack.old_split_true]; simp only [commonReturn, List.append_assoc]

theorem candidateReturnSplit (k : Nat) : firstUnpack395Head ++ mulAfterQ1524 k =
    (firstUnpack395Head ++ StockPlacedBack.R mixedTrue395R) ++ commonReturn k := by
  simp only [mulAfterQ1524, walkTrue395R, StockPlacedBack.R, StockPlacedBack.remaining, commonReturn,
    Six505.rename_append,List.append_assoc]

theorem commonNoR (k : Nat) : ∀ q ∈ wires (commonReturn k), q ∉ fieldR := by
  intro q hit hr
  have used : q ∈ wires ((WindowWalkCosts.firstUnpackTail ++ Stair44WalkRun.backward true 409) ++
      renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k)) := by
    rw [StockPlacedBack.old_split_true]
    simp only [commonReturn, wires_append, Finset.mem_union] at hit ⊢
    exact hit.elim (fun w => Or.inl (Or.inr w)) Or.inr
  have mapped : phaseHost q ∈ wires (renameProgram phaseHost
      ((WindowWalkCosts.firstUnpackTail ++ Stair44WalkRun.backward true 409) ++
        renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k))) := by
    rw [renameProgram_support]
    exact Finset.mem_image.mpr ⟨q,used,rfl⟩
  apply mulRawTail425_notFieldR k (phaseHost q) mapped
  rwa [phaseHost_fix_fieldR q hr]



end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- MultiplicationActualInverse
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open W3_ContractsB2 WindowFieldView ExteriorPorts


private theorem phasePullReflect (a b : State) (rel : AgreeOutsideR (pullState phaseHost a) (pullState phaseHost b)) :
    AgreeOutsideR a b := by
  refine ⟨rel.1, ?_⟩
  intro q hq
  let w := phaseHost.symm q
  have eq : phaseHost w = q := phaseHost.apply_symm_apply q
  have ow : w ∉ fieldR := fun h => hq (eq ▸ ((phaseHost_fix_fieldR w h).symm ▸ h))
  have h := rel.2 w ow
  change a.basis (phaseHost w) = b.basis (phaseHost w) at h
  rwa [eq] at h

private theorem projectedReturn (k x : Nat) (good : WideReference.Bounds x p) (a b : State)
    (meeting : MultiplicationMeeting x a b) (m : List Bool) :
    ∃ u : List Bool,
      AgreeOutsideR (run (undo395Placed ++ commonReturn k) m (pullState phaseHost a))
        (run (undo425Placed ++ commonReturn k) u (pullState phaseHost b)) ∧
      regValue fieldR (run (undo395Placed ++ commonReturn k) m (pullState phaseHost a)).basis =
        regValue fieldR (pullState phaseHost a).basis := by
  let v := m.take (measurementCount undo395Placed)
  let tail := m.drop (measurementCount undo395Placed)
  obtain ⟨raw,stage,matched,rel⟩ := meeting
  have step := agreeOutsideR_disjoint undo395Placed inverse395NoR rel v
  rw [placedInverseMeeting x good raw stage v [],←matched] at step
  have endEq := agreeOutsideR_disjoint (commonReturn k) (commonNoR k) step tail
  let u := joinTapes undo425Placed [] tail
  refine ⟨u, ?_, ?_⟩
  · rw [run_append undo395Placed, joined]
    exact endEq
  · rw [run_append undo395Placed,regValue_fieldR_disjoint _ (commonNoR k)]
    exact regValue_fieldR_disjoint undo395Placed inverse395NoR _ _

theorem actualReturnTapes (k x : Nat) (good : WideReference.Bounds x p) (a b : State)
    (meeting : MultiplicationMeeting x a b) (m : List Bool) :
    ∃ u : List Bool,
      let final := run (renameProgram phaseHost (firstUnpack395Head ++ mulAfterQ1524 k)) m a
      let old := run (renameProgram phaseHost (WindowWalkCosts.firstUnpackHead ++
        ((WindowWalkCosts.firstUnpackTail ++ Stair44WalkRun.backward true 409) ++
        renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k)))) u b
      AgreeOutsideR final old ∧ regValue fieldR final.basis = regValue fieldR a.basis := by
  obtain ⟨u,ag,val⟩ := projectedReturn k x good a b meeting m
  refine ⟨u, ?_⟩
  dsimp only
  rw [candidateReturnSplit k,stockReturnSplit k]
  change AgreeOutsideR (run (renameProgram phaseHost (undo395Placed ++ commonReturn k)) m a)
    (run (renameProgram phaseHost (undo425Placed ++ commonReturn k)) u b) ∧ _
  have left := run_rename phaseHost phaseHost.injective (undo395Placed ++ commonReturn k) m a
  have right := run_rename phaseHost phaseHost.injective (undo425Placed ++ commonReturn k) u b
  constructor
  · apply phasePullReflect
    rw [left,right]
    exact ag
  · have val' := (congrArg (fun st : State => regValue fieldR st.basis) left).trans val
    simpa only [WindowKernelReplay.regValue_pull_eq_R_tail (⇑phaseHost) phaseHost_fix_fieldR] using val'


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- ActualMultiplicationKernel
section
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsB3

open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog
open StairPhysicalLayout StairSiteAvoidance Stair44PointMap Stair44Outer
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3LastRecX StairField2V3Entry StairField2V3ExitRec
open StairField2V3EntryPlanR StairField2V3ExitPlanR StairField2V3Couple StairField2V3RecScratch
open StairField13V3 StairField13V3Clean StairSemanticFinal Rolling1588Lifetime
open StairLoanExitReachX StairLoanField7Transport StairOuterPlacement
open StairPacket StockArchiveBanks WindowFieldMask WindowFieldJourney StairArchiveTen
open W3_Roles W3_Walk395 W3_OuterSquare W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a


open OddStockLockstep
attribute [local irreducible] run wires measurementCount renameProgram cut


open W3_ContractsB2 WindowFieldView ExteriorPorts


theorem actualMultiplicationKernel (k : Nat) (hk : k < p) :
    SqOddContract.ExitMatchesOddNC (renameProgram Stair44Kernel.outMap.symm (multiplicationQ1524Raw k)) k := by
  apply multiplicationContractFromWhole k hk
  intro s o F agree value m
  let t := m.take (measurementCount multiplicationBeforeUnpack)
  let tail := m.drop (measurementCount multiplicationBeforeUnpack)
  obtain ⟨u,meeting,odd⟩ := beforeUnpackMeeting k F agree value t
  obtain ⟨v,returned,field⟩ := actualReturnTapes k F.x (StockWalkEndpoints.bounds F.x F.x_pos F.x_lt)
    (run multiplicationBeforeUnpack t o) (run multiplicationStockBeforeUnpack u s) meeting tail
  refine ⟨joinTapes multiplicationStockBeforeUnpack u v, ?_⟩
  rw [rawMulPieces k,stockMulPieces k,joined,run_append multiplicationBeforeUnpack]
  exact ⟨returned,field.trans odd⟩


end ECDSAAdd.Entrant.W3_ContractsB3
end
end

section
-- W3_SquareB
/-!
# Wave 3 Stage 2 (`W3_SquareB`): Thin Adapter over Verified `W4_Q1518_SquareB` (`+72 T / +0 M`)

Re-exports `W4_Q1518_SquareB.squareQ1518B` as `squareQ1524B` and restricts `PieceOK holes68 UG`
to `PieceOK W3_Roles.holes62 UG` via the finite inclusion `W3_Roles.holes62 ⊆ W4_Q1518_SquareB.holes68`.
Zero `sorry`, zero axioms, compiles in ~3 seconds.
-/

section
set_option autoImplicit false

namespace ECDSAAdd.Entrant.W3_SquareB

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Entrant ECDSAAdd.Arithmetic
open StairSquareContract

attribute [local irreducible] ECDSAAdd.wires ECDSAAdd.run ECDSAAdd.toffoliCount
  ECDSAAdd.measurementCount Challenge.gateSlots GatePhysical W4_Q1518_SquareB.squareQ1518B

def squareQ1524B (k : Fp) : Program := W4_Q1518_SquareB.squareQ1518B k

theorem holes62_sub_holes68 : ∀ h ∈ W3_Roles.holes62, h ∈ W4_Q1518_SquareB.holes68 := by
  have h1 : W3_Roles.omit18Phys.all (fun w => W4_Q1518_SquareB.omit24Phys.contains w) = true := by
    decide +kernel
  intro h hh
  rcases List.mem_append.mp hh with hnew | hom
  · exact List.mem_append_left _ hnew
  · exact List.mem_append_right _ (List.contains_iff_mem.mp (List.all_eq_true.mp h1 h hom))

theorem squareQ1524B_correct (k : Fp) : SqOddContract.SquareOddNC (squareQ1524B k) k :=
  W4_Q1518_SquareB.squareQ1518B_correct k

theorem squareQ1524B_sites (k : Fp) :
    StairSiteAvoidance.PieceOK W3_Roles.holes62 StairSiteAvoidance.UG (squareQ1524B k) := by
  have h68 := W4_Q1518_SquareB.squareQ1518B_sites k
  exact ⟨h68.1, fun x hx hh => h68.2 x hx (holes62_sub_holes68 _ hh)⟩

theorem squareQ1524B_physical (k : Fp) : GatePhysical (squareQ1524B k) :=
  W4_Q1518_SquareB.squareQ1518B_physical k

theorem squareQ1524B_rc (k : Fp) : 1 ≤ Baselines.repeatedControls (squareQ1524B k) :=
  W4_Q1518_SquareB.squareQ1518B_rc k

theorem squareQ1524B_counts (k : Fp) :
    toffoliCount (squareQ1524B k) = toffoliCount (StairPacket.WindowParityCaller.squareNC k) + 72 ∧
    measurementCount (squareQ1524B k) = measurementCount (StairPacket.WindowParityCaller.squareNC k) :=
  W4_Q1518_SquareB.squareQ1518B_counts k

theorem squareQ1524B_slots_le (k : Fp) :
    Challenge.gateSlots (squareQ1524B k) ≤ Challenge.gateSlots (A161Generic.squareEntry L0 k) + 5490550 :=
  W4_Q1518_SquareB.squareQ1518B_slots_le k

end ECDSAAdd.Entrant.W3_SquareB

end
end

section
-- ConditionalCertificate
open private ECDSAAdd.Entrant.Stair44TailBounds.pmB
  ECDSAAdd.Entrant.Stair44TailBounds.pmapR_fast from ECDSAAdd.Submission.Entrant.MainP1


/-!
# Wave 3 conditional correctness

The two premises in `RequiredKernels` describe the division and multiplication stages.
The resource bounds for `entryQ1524 sqBStage` are 2,024,902 Toffolis, 1,462,946 measurements,
1,524 qubits and 72,000,000 slots. Their Q × T product is 3,085,950,648.
The program has 2,024,903 `CCX` slots; the square's one repeated-control `CCX G0 G0 _`
(`squareQ1524B_rc`) is turned into a `CX` by the entry's normalization.
-/

section
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.W3_ContractsC

open ECDSAAdd Arithmetic RecordedQuantum MeasuredCodec5 Baselines Secp256k1 ControlledPointLayout
  InputSentinel CompressedPointDialog CompressedAllocation CompressedFieldSupport
  EntryFuse EntryFuseFinite ExitFusionResearch FrontierEntry1591Callers BalancedField
  Challenge ParityCarry FlagEntry ParityFinalBothInverse23Out ParityEven ParityUniform
open FlagExit FlagTop FlagTop2 ControlPointEncodingDevelop ControlGenericPointDevelop
open ParityXExitInverse23Kernel ParityStageBothInverse23 A161Generic ParityXEntry
open MappedCompressed Stair44PointMap StairSiteAvoidance StairSiteEasy
open Stair44Kernel Stair44PlacedHead Stair44PointDivision Stair44PointSecond
open StairSemanticFinal StairConcreteAssembly
open AboveFieldTagDevelop.LT11Final AboveFieldPointDevelop.LT11Final
open W3_Roles W3_Walk395 W3_OuterSquare W3_SquareB W3_Assembly
open W3_ContractsA W3_ContractsB1 W3_ContractsB3a

attribute [local irreducible] run toffoliCount measurementCount Challenge.gateSlots wires renameProgram fastConstAdd fusedY W3_SquareB.squareQ1524B

private theorem sqBStage_counts : ∀ k : Fp,
    toffoliCount (W3_SquareB.squareQ1524B k) ≤ toffoliCount (StairPacket.WindowParityCaller.squareNC k) + 72 ∧
    measurementCount (W3_SquareB.squareQ1524B k) ≤ measurementCount (StairPacket.WindowParityCaller.squareNC k) + 0 ∧
    Challenge.gateSlots (W3_SquareB.squareQ1524B k) ≤ Challenge.gateSlots (A161Generic.squareEntry StairSquareContract.L0 k) + 5490550 :=
  fun k =>
    ⟨Nat.le_of_eq (W3_SquareB.squareQ1524B_counts k).1,
     by rw [(W3_SquareB.squareQ1524B_counts k).2]; exact Nat.le_add_right _ 0,
     W3_SquareB.squareQ1524B_slots_le k⟩

/-- Exact Stage 2 `SquareStage` wiring `W3_SquareB.squareQ1524B` (`Q = 1,524`, `+72 T`, `+0 M`,
    `gateSlots ≤ squareEntry L0 k + 5,490,550`). -/
def sqBStage : SquareStage :=
  SquareStage.mk W3_SquareB.squareQ1524B 72 0 5490550
    W3_SquareB.squareQ1524B_correct
    W3_SquareB.squareQ1524B_physical
    W3_SquareB.squareQ1524B_sites
    sqBStage_counts

private def partQ1524 (cx cy : Fp) : Program :=
  encodeY (EntryFuseOdd.entryYAllOdd layout (-cy)) ++ entryX1524 (-cx) ++ divideQ1524

private def secondQ1524 (P : Program) (cy cx : Fp) : Program :=
  P ++ multiplyQ1524 cx.val ++ encodeY (EntryFuseOdd.exitYAllOdd layout cy)

private def logicalQ1524 (cx cy : Fp) : Program :=
  renameProgram outer.symm (genericQ1524 sqBStage cx cy)

private def blockQ1524 (cx cy : Fp) : Program :=
  renameProgram (FlagTop.rho layout) (logicalQ1524 cx cy)

private def borrowQ1524 (cx cy : Fp) : Program :=
  renameProgram (Equiv.swap layout.doubleSelect layout.control) (blockQ1524 cx cy)

private def middleQ1524 (C : Point) (cx cy : Fp) : Program :=
  AboveFieldPointDevelop.encode C ++ AboveFieldPointDevelop.eraseB ++ borrowQ1524 cx cy ++
    AboveFieldPointDevelop.loadB ++ AboveFieldPointDevelop.decode C

private def finiteLogQ1524 (C : Point) (cx cy : Fp) : Program :=
  FlagTop.stageNew layout C (pkW layout) ++ middleQ1524 C cx cy ++ ControlPointEncodingDevelop.borrowOut C

private def wrapperQ1524 (C : Point) (cx cy : Fp) : Program :=
  renameProgram (Wrapper5.U layout) (finiteLogQ1524 C cx cy)

/-! ## 1. `omit18Phys ++ xSwap18Targets` Cleanliness Lemmas -/

private theorem xSwap18_outer_pool :
    ∀ q ∈ omit18Phys ++ xSwap18Targets,
      outer.symm q ∈ layout.dialogPool ∧ outer.symm q ≠ pkW layout ∧ outer.symm q ∉ layout.point.y := by
  have hc : (omit18Phys ++ xSwap18Targets).all (fun q =>
      layout.dialogPool.contains (outer.symm q) && decide (outer.symm q ≠ pkW layout) &&
      !(layout.point.y.contains (outer.symm q))) = true := by
    decide +kernel
  intro q hq
  have h := List.all_eq_true.mp hc q hq
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, fun hm => Bool.false_ne_true (h.2.symm.trans (List.contains_iff_mem.mpr hm))⟩

section
attribute [local irreducible] NativeFirstDirect.forward

private theorem checked_tick_labels :
    (NativeFirstDirect.prefixSites base).all
      (fun z => !omit18B (ECDSAAdd.Entrant.Stair44TailBounds.pmB z)) = true := by
  decide +kernel

private theorem omitted_tick_prefix (w : Wire) (hw : w ∈ NativeFirstDirect.prefixSites base) :
    E1QubitPlacement.pmapR layout w ∉ omit18Phys := by
  have h := List.all_eq_true.mp checked_tick_labels w hw
  rw [Bool.not_eq_true'] at h
  rw [ECDSAAdd.Entrant.Stair44TailBounds.pmapR_fast]
  exact fun member => Bool.false_ne_true (h.symm.trans ((omit18B_iff _).mpr member))

private theorem image_misses (p : Program) (f : Wire → Wire) (labels avoided : List Wire)
    (support : wires p ⊆ labels.toFinset) (safe : ∀ w ∈ labels, f w ∉ avoided) :
    ∀ q ∈ avoided, q ∉ wires (renameProgram f p) := by
  intro q hq hit
  rw [renameProgram_support, Finset.mem_image] at hit
  obtain ⟨w, hw, rfl⟩ := hit
  exact safe w (List.mem_toFinset.mp (support hw)) hq

private theorem omit18_tick_avoid :
    ∀ q ∈ omit18Phys, q ∉ wires (E1QubitPlacement.tickF layout) := by
  unfold E1QubitPlacement.tickF
  exact image_misses (NativeFirstDirect.forward base) (E1QubitPlacement.pmapR layout)
    (NativeFirstDirect.prefixSites base) omit18Phys (NativeFirstDirect.prefix_support base).1 omitted_tick_prefix

private theorem omit18_intFirst_pool :
    ∀ q ∈ omit18Phys,
      integerFirst.symm q ∈ layout.dialogPool ∧
      integerFirst.symm q ∉ wires (E1QubitPlacement.tickF layout) := by
  have pool : omit18Phys.all (fun q => layout.dialogPool.contains (integerFirst.symm q)) = true := by
    decide +kernel
  have fixed : omit18Phys.all (fun q => decide (integerFirst.symm q = q)) = true := by
    decide +kernel
  intro q hq
  refine ⟨List.contains_iff_mem.mp (List.all_eq_true.mp pool q hq), ?_⟩
  rw [of_decide_eq_true (List.all_eq_true.mp fixed q hq)]
  exact omit18_tick_avoid q hq
end

private theorem omit18_fix_UG : ∀ q ∈ omit18Phys, UG q = q := by
  have hc : omit18Phys.all (fun q => StairPlaceFast.ugB q == q) = true := by decide +kernel
  intro q hq
  rw [UG_fast]
  exact beq_iff_eq.mp (List.all_eq_true.mp hc q hq)

private theorem mulBody_avoids_omit18 : ∀ q ∈ omit18Phys, q ∉ wires mulBodyQ1524 := by
  have hmul := W3_ContractsA.mul_pieceOK 0
  rw [multiplyQ1524_eq_body_exit] at hmul
  intro q hq hw
  have hno := hmul.2 q (by rw [wires_append, Finset.mem_union]; exact Or.inl hw)
  rw [omit18_fix_UG q hq] at hno
  exact hno (List.mem_append_right _ hq)

/-! ## 2. Stage 1 (`partQ1524`) & Stage 2 (`multiplyQ1524` + `squareQ1524B`) Replay -/

class RequiredKernels : Prop where
  division : SqOddContract.EntryCorrectOddNC divisionQ1524
  multiplication (k : Nat) (hk : k < p) :
    SqOddContract.ExitMatchesOddNC (renameProgram Stair44Kernel.outMap.symm (multiplicationQ1524Raw k)) k

variable [kernels : RequiredKernels]
include kernels

theorem stageQ1524 (cx cy X Y : Fp) (G : Bool) (s : State) (m : List Bool)
    (v : PointDialogValues layout X Y G s.basis s.basis) (hx : X + (if G then -cx else 0) ≠ 0) :
    let e := if s.basis layout.core.generic then decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false
    let u := run (partQ1524 cx cy) m (pullState Stair44PointMap.outer.symm (put s (pkW layout) e))
    u.phase = s.phase ∧ SqOddContract.PointDialogValuesOdd layout (X + (if G then -cx else 0))
      ((Y + (if G then -cy else 0)) / (X + (if G then -cx else 0))) G s.basis u.basis := by
  dsimp only
  obtain ⟨e, he_def⟩ : ∃ b : Bool,
      (if s.basis layout.core.generic then decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false) = b := ⟨_, rfl⟩
  rw [he_def]
  obtain ⟨s0, hs0⟩ : ∃ z : State, pullState Stair44PointMap.outer.symm (put s (pkW layout) e) = z := ⟨_, rfl⟩
  rw [hs0]
  obtain ⟨P, hP⟩ : ∃ pr : Program, fastConstAdd layout layout.point.x (-cx) ++ EntryFuseOdd.entryYAllOdd layout (-cy) = pr := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ pr : Program, E1QubitPlacement.tickF layout = pr := ⟨_, rfl⟩
  obtain ⟨Hy, hHy⟩ : ∃ pr : Program, encodeY (EntryFuseOdd.entryYAllOdd layout (-cy)) = pr := ⟨_, rfl⟩
  obtain ⟨Hx18, hHx18⟩ : ∃ pr : Program, entryX1524 (-cx) = pr := ⟨_, rfl⟩
  obtain ⟨Hx, hHx⟩ : ∃ pr : Program, switchX (FlagEntry.entryXNew layout (pkW layout) (-cx)) = pr := ⟨_, rfl⟩
  obtain ⟨Hm, hHm⟩ : ∃ pr : Program, Stair44PlacedHead.routed (-cx) (-cy) = pr := ⟨_, rfl⟩
  have hHm_split : Hm = Hy ++ Hx := by
    rw [← hHm, ← hHy, ← hHx]; rfl
  have hmc_eq : measurementCount (Hy ++ Hx18) = measurementCount Hm := by
    rw [hHm_split, ← hHx18, ← hHx, measurementCount_append, measurementCount_append, (entryX1524_counts (-cx)).2.1]
  let r := m.drop (measurementCount Hm)
  have config := MappedCompressed.LaneA.laneLogical_config
  have above : History5.HistoryAbove base := by intro j hj; simp [base]
  have add := fastStep_addX layout layout_widths layout_nodup X Y G s.basis (-cx)
  have div := OddOuterBridge.division_stepD_oddNC divisionQ1524 divSitesQ1524 kernels.division
    layout layout_widths layout_nodup config.1 above config.2.1 config.2.2
    (X + (if G then -cx else 0)) Y (-cy) G s.basis hx
  have joint := add.seq div
  have equiv : (fastConstAdd layout layout.point.x (-cx) ++
      (EntryFuseOdd.entryYAllOdd layout (-cy) ++ FrontierEntry1591Callers.entry divisionQ1524 layout)) =
      P ++ FrontierEntry1591Callers.entry divisionQ1524 layout := by
    rw [← hP, List.append_assoc]
  rw [equiv] at joint
  have hcleanP : regValue layout.dialogPool (run P [] s).basis = 0 := by
    rw [← hP]; exact OddOuterBridge.prepClean_odd layout layout_widths layout_nodup (-cx) (-cy) X Y G s v
  have ans := joint s (pfx (measurementCount P) [] ++ (pfx (measurementCount Stair44Splits.tick) [] ++ r)) v
  rw [run_pre, show FrontierEntry1591Callers.entry divisionQ1524 layout = Stair44Splits.tick ++ divideQ1524 from divQ1524_split,
    run_pre, show Stair44Splits.tick = renameProgram Stair44PointMap.integerFirst (E1QubitPlacement.tickF layout) from rfl,
    encodedTick _ _ hcleanP, hF] at ans
  obtain ⟨sMid, hsMid⟩ : ∃ z : State, run F [] (run P [] s) = z := ⟨_, rfl⟩
  rw [hsMid] at ans
  have tr := encoded_head X Y (-cx) (-cy) s (m.take (measurementCount Hm)) v.x v.y v.clean
  dsimp only at tr
  rw [← hHm, show plain (-cx) (-cy) = EntryFuseOdd.entryYAllOdd layout (-cy) ++ entryXNew layout (pkW layout) (-cx) from rfl,
    OddOuterBridge.head_eq_odd layout layout_widths layout_nodup cx cy X Y G s _ v.x v.y v.generic v.clean (by decide +kernel)] at tr
  rw [he_def, hs0] at tr
  have tr' : run Hm (m.take (measurementCount Hm)) s0 = pullState integerFirst.symm sMid := by
    simpa only [← hHm, ← hsMid, ← hF, ← hP] using tr
  -- Replace `entryX1524 (-cx)` with `switchX (entryXNew ... (-cx))` via `entryX1524_run`:
  obtain ⟨sHy, hsHy⟩ : ∃ z : State, run Hy ((m.take (measurementCount Hm)).take (measurementCount Hy)) s0 = z := ⟨_, rfl⟩
  have hsHy_clean : ∀ q ∈ omit18Phys ++ xSwap18Targets, sHy.basis q = false := by
    intro q hq
    have hpool := xSwap18_outer_pool q hq
    have hpull_s0 : pullState outer s0 = put s (pkW layout) e := by
      rw [← hs0]
      exact StairPacket.WindowKernelReplay.unpull_symm outer (put s (pkW layout) e)
    let mY := (m.take (measurementCount Hm)).take (measurementCount Hy)
    have hoy := OddOuterBridge.outerY_entry_odd Y (-cy) s s0 mY e v.y v.clean hpull_s0
    rw [hHy, hsHy] at hoy
    have hputY : run (EntryFuseOdd.entryYAllOdd layout (-cy)) mY (put s (pkW layout) e) =
        put (run (EntryFuseOdd.entryYAllOdd layout (-cy)) mY s) (pkW layout) e :=
      ParityEven.run_put _ _ _ _ _ (OddOuterBridge.pk_not_Y_odd layout layout_widths layout_nodup (-cy) (by decide +kernel))
    have fy := EntryFuseOdd.entryYAllOdd_correct layout layout_widths layout_nodup Y (-cy) s mY v.y v.clean
    have h1 := congrArg (fun x : State => x.basis (outer.symm q)) hoy
    change sHy.basis (outer (outer.symm q)) =
      (run (EntryFuseOdd.entryYAllOdd layout (-cy)) mY (put s (pkW layout) e)).basis (outer.symm q) at h1
    rw [outer.apply_symm_apply, hputY, put_away _ _ _ _ hpool.2.1] at h1
    exact (h1.trans (fy.2.2 _ hpool.2.2)).trans ((regValue_zero _ _).mp v.clean _ hpool.1)
  have hhead_eq : run (Hy ++ Hx18) (m.take (measurementCount Hm)) s0 = run Hm (m.take (measurementCount Hm)) s0 := by
    conv_rhs => arg 1; rw [hHm_split]
    rw [run_append, run_append, hsHy, ← hHx18]
    have hex_eq := entryX1524_run (-cx) sHy ((m.take (measurementCount Hm)).drop (measurementCount Hy)) hsHy_clean
      (fun q hq => by
        rw [hHx]
        have hrun_eq : run Hx ((m.take (measurementCount Hm)).drop (measurementCount Hy)) sHy =
            pullState integerFirst.symm sMid := by
          rw [← hsHy, ← run_append, ← hHm_split]; exact tr'
        rw [hrun_eq]
        change sMid.basis (integerFirst.symm q) = false
        have hi := omit18_intFirst_pool q hq
        rw [← hsMid, ← hF, run_preserves_outside _ [] _ _ hi.2]
        exact (regValue_zero _ _).mp hcleanP _ hi.1)
    rw [hHx] at hex_eq
    exact hex_eq
  have hpart : partQ1524 cx cy = (Hy ++ Hx18) ++ divideQ1524 := by
    rw [← hHy, ← hHx18]; rfl
  rw [hpart, run_append, hmc_eq, hhead_eq, tr']
  exact ans

theorem fullWordQ1524Raw (k X : Nat) (Y : Fp) (hk : k < p) (hp : 0 < X) (hx : X < p)
    (s t : State) (m : List Bool)
    (sx : regValue layout.point.x s.basis = X) (sy : regValue layout.point.y s.basis = Y.val)
    (sc : regValue layout.dialogPool s.basis = 0)
    (phase : t.phase = s.phase) (same : ∀ q, q ∉ layout.point.y → t.basis q = s.basis q)
    (half : regValue layout.point.y t.basis = EntryFuseOdd.oddWord (Y / 2)) :
    let C := FrontierEntry1591Callers.exit (multiplicationQ1524Raw k) layout
    let out := pullState outer (run C m t)
    let ref := put (run (FrontierEntry1591Callers.exit (kernelX k) layout) m s)
      (wireFn2 layout pkP) (s.basis layout.core.generic && decide (k < X))
    out.phase = ref.phase ∧ regValue layout.point.y out.basis = EntryFuseOdd.oddWord (Y * (X : Fp) / 2) ∧
      ∀ q, q ∉ layout.point.y → out.basis q = ref.basis q := by
  dsimp only
  obtain ⟨C, hC⟩ : ∃ pr : Program, FrontierEntry1591Callers.exit (multiplicationQ1524Raw k) layout = pr := ⟨_, rfl⟩
  rw [hC]
  obtain ⟨out0, hout0⟩ : ∃ z : State, pullState outer (run C m t) = z := ⟨_, rfl⟩
  obtain ⟨ref0, href0⟩ : ∃ z : State,
      put (run (FrontierEntry1591Callers.exit (kernelX k) layout) m s)
        (wireFn2 layout pkP) (s.basis layout.core.generic && decide (k < X)) = z := ⟨_, rfl⟩
  rw [hout0, href0]
  rcases placement2 layout layout_widths layout_nodup with ⟨_, dx, dy, g, _, sg, ss, _⟩
  have pk : pkP ∈ callerDomain := by
    have a := E1QubitPlacement.sw_logical 724 (by unfold E1QubitPlacement.Rng; omega)
    exact logical_sub_caller (by simpa [E1QubitPlacement.sw, pkP] using a)
  have config := MappedCompressed.LaneA.laneLogical_config
  have above : History5.HistoryAbove base := by intro j hj; simp [base]
  obtain ⟨normRaw, hnormRaw⟩ : ∃ pr : Program, renameProgram outMap.symm (multiplicationQ1524Raw k) = pr := ⟨_, rfl⟩
  have hnormSub : wires normRaw ⊆ callerDomain := by
    rw [← hnormRaw]
    exact StairSemanticFinal.rename_caller outMap.symm ECDSAAdd.Entrant.StairPacket.WindowPointWord.keep
      (multiplicationQ1524Raw k) (mulSitesQ1524Raw k)
  have W := OddOuterBridge.wordTransferOddNC layout (wireFn2 layout) k callerDomain
    (wireFn2_injOn_caller layout layout_widths layout_nodup) dx dy g (sharedWork_caller layout layout_widths)
    sg ss divisor_caller numerator_caller generic_caller pk X Y s t m sx sy sc phase same half
    normRaw (kernelX k) hnormSub ((kernelX_support k).trans logical_sub_caller)
    (fun a b records input hg hs hph hsame hval => by
      rw [← hnormRaw]
      exact kernels.multiplication k hk config.1 above config.2.1 config.2.2 X Y hp hx a b records input hg hs hph hsame hval)
  have place : renameProgram (wireFn2 layout) normRaw = renameProgram outer.symm C := by
    rw [← hnormRaw, ← hC]
    exact StairPacket.WindowPointWord.transport (wireFn2 layout) outMap.symm outer.symm (multiplicationQ1524Raw k)
      StairPacket.WindowPointWord.physInv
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
  rw [unp, hout0] at e2
  dsimp only at W
  rw [← e2, show renameProgram (wireFn2 layout) (kernelX k) = FrontierEntry1591Callers.exit (kernelX k) layout from rfl, href0] at W
  exact W

omit kernels in
private theorem productCutQ1524_pullState_basis (f : Wire → Wire) (s : State) (q : Wire) :
    (pullState f s).basis q = s.basis (f q) := rfl

theorem productCutQ1524 (cx X Y : Fp) (G : Bool) (origin : BasisState)
    (w v v' : State) (rm : List Bool)
    (values : PointDialogValues layout X Y G origin w.basis) (hp : 0 < X.val)
    (eq : v = pullState integerFirst.symm (run (E1QubitPlacement.tickF layout) [] w))
    (hph : v'.phase = v.phase) (hout : ∀ q, q ∉ layout.point.y → v'.basis q = v.basis q)
    (hy : regValue layout.point.y v'.basis = EntryFuseOdd.oddWord (Y / 2)) :
    let F := E1QubitPlacement.tickF layout
    let d := pfx (measurementCount F) [] ++ rm
    let a := run (FrontierEntry1591Callers.exit (kernelX cx.val) layout) d w
    let out := pullState outer (run (multiplyQ1524 cx.val) rm v')
    out.phase = a.phase ∧ regValue layout.point.y out.basis = EntryFuseOdd.oddWord (Y * X / 2) ∧
      ∀ q, q ∉ layout.point.y → out.basis q = (put a (pkW layout) (G && decide (cx.val < X.val))).basis q := by
  dsimp only
  obtain ⟨F, hF⟩ : ∃ pr : Program, E1QubitPlacement.tickF layout = pr := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ tp : List Bool, pfx (measurementCount F) [] ++ rm = tp := ⟨_, rfl⟩
  rw [hF, hd]
  obtain ⟨a0, ha0⟩ : ∃ z : State, run (FrontierEntry1591Callers.exit (kernelX cx.val) layout) d w = z := ⟨_, rfl⟩
  obtain ⟨rawOut, hrawOut⟩ : ∃ z : State, run (multiplyQ1524Raw cx.val) rm v' = z := ⟨_, rfl⟩
  obtain ⟨mulOut, hmulOut⟩ : ∃ z : State, run (multiplyQ1524 cx.val) rm v' = z := ⟨_, rfl⟩
  rw [ha0, hmulOut]
  obtain ⟨w', hw'⟩ : ∃ z : State,
      (⟨w.phase, fun q => if q ∈ layout.point.y then v'.basis q else w.basis q⟩ : State) = z := ⟨_, rfl⟩
  have w'ph : w'.phase = w.phase := by rw [← hw']
  have w'same : ∀ q, q ∉ layout.point.y → w'.basis q = w.basis q := fun q hq => by rw [← hw']; simp only [if_neg hq]
  have w'y : regValue layout.point.y w'.basis = EntryFuseOdd.oddWord (Y / 2) :=
    (regValue_congr _ _ v'.basis (fun q hq => by rw [← hw']; simp only [if_pos hq])).trans hy
  have ww := fullWordQ1524Raw cx.val X.val Y cx.isLt hp X.isLt w w' d values.x values.y values.clean w'ph w'same w'y
  dsimp only at ww
  have dt : d = pfx (measurementCount Stair44Splits.tick) [] ++ rm := by
    rw [← hd, ← hF]; exact congrArg (fun z => pfx z [] ++ rm) (renameProgram_counts _ _).2.symm
  have tickv : run Stair44Splits.tick [] w = v := by
    rw [show Stair44Splits.tick = renameProgram integerFirst (E1QubitPlacement.tickF layout) from rfl, eq]
    exact encodedTick w [] values.clean
  have hmulSites0 : wires (StairPacket.WindowKernelPrograms.multiplication 0) ⊆ callerDomain :=
    StairPacket.WindowReleaseProof.multiplication 0 StairPacket.ExteriorCaller.exitFieldHosted_corrected
  have tickv' : run Stair44Splits.tick [] w' = v' := by
    have ag := StairPacket.WindowPointSecond.agreeOff_run layout.point.y Stair44Splits.tick
      (StairPacket.WindowPointSecond.tick_notY hmulSites0) (a := w') (b := w) w'ph w'same []
    apply State.extensionality
    · rw [ag.1, tickv]; exact hph.symm
    · funext q
      by_cases hq : q ∈ layout.point.y
      · rw [run_preserves_outside _ [] w' q (fun hw => StairPacket.WindowPointSecond.tick_notY hmulSites0 q hw hq), ← hw']
        simp only [if_pos hq]
      · rw [ag.2 q hq, tickv, hout q hq]
  have hrun_raw : run (FrontierEntry1591Callers.exit (multiplicationQ1524Raw cx.val) layout) d w' = rawOut := by
    rw [← hrawOut, mulQ1524Raw_split, dt, run_pre, tickv']
  have hX : ((X.val : Nat) : Fp) = X := ZMod.natCast_zmod_val X
  have hput_ph : ∀ (st : State) (q : Wire) (b : Bool), (put st q b).phase = st.phase := fun _ _ _ => rfl
  rcases ww with ⟨h1, h2, h3⟩
  rw [hrun_raw] at h1 h2 h3
  rw [ha0] at h1 h3
  -- Prove `mulOut = rawOut` via `exitX1524_run`:
  have ho := exitX_correct layout layout_widths layout_nodup cx.val cx.isLt X.val Y.val X.isLt hp Y.isLt w d values.x values.y values.clean
  rw [ha0] at ho
  have ha_clean : regValue layout.dialogPool a0.basis = 0 := (regValue_congr _ _ _ (fun q hq =>
    ho.2.2.2 q (((E1QubitPlacement.lay layout layout_widths layout_nodup q).2.1 hq).2)
      (((E1QubitPlacement.lay layout layout_widths layout_nodup q).2.1 hq).1))).trans values.clean
  have hraw_clean : ∀ q ∈ omit18Phys ++ xSwap18Targets, rawOut.basis q = false := by
    intro q hq
    have hp_q := xSwap18_outer_pool q hq
    have h3q := h3 (outer.symm q) hp_q.2.2
    change rawOut.basis (outer (outer.symm q)) = _ at h3q
    rw [outer.apply_symm_apply, pk_wire] at h3q
    rw [h3q, put_away _ _ _ _ hp_q.2.1]
    exact (regValue_zero _ _).mp ha_clean _ hp_q.1
  obtain ⟨midOut, hmidOut⟩ : ∃ z : State, run mulBodyQ1524 (rm.take (measurementCount mulBodyQ1524)) v' = z := ⟨_, rfl⟩
  have hraw_split : run (switchX (Stair44Outer.phasePlace (ParityXExitInverse23Kernel.x1N cx.val)))
      (rm.drop (measurementCount mulBodyQ1524)) midOut = rawOut := by
    rw [← hmidOut, ← run_append, ← multiplyQ1524Raw, hrawOut]
  have hmul_eq : mulOut = rawOut := by
    rw [← hmulOut, multiplyQ1524_eq_body_exit, run_append, hmidOut, ← hraw_split]
    apply exitX1524_run cx.val
    · intro q hq
      rcases List.mem_append.mp hq with h18 | h18t
      · rw [← hmidOut, run_preserves_outside mulBodyQ1524 _ v' q (mulBody_avoids_omit18 q h18)]
        have hny : q ∉ layout.point.y := by
          have hc : omit18Phys.all (fun x => !(layout.point.y.contains x)) = true := by decide +kernel
          intro hm; exact Bool.false_ne_true ((Bool.not_eq_true' _).mp (List.all_eq_true.mp hc q h18) |>.symm.trans (List.contains_iff_mem.mpr hm))
        rw [hout q hny, eq]
        rw [productCutQ1524_pullState_basis]
        have hi := omit18_intFirst_pool q h18
        rw [run_preserves_outside _ [] w _ hi.2]
        exact (regValue_zero _ _).mp values.clean _ hi.1
      · have h1 := run_preserves_outside (switchX (Stair44Outer.phasePlace (ParityXExitInverse23Kernel.x1N cx.val)))
          (rm.drop (measurementCount mulBodyQ1524)) midOut q (exitX_avoids_xSwap18Targets cx.val q h18t)
        rw [← h1, hraw_split]
        exact hraw_clean q (List.mem_append_right _ h18t)
    · intro q hq
      rw [hraw_split]
      exact hraw_clean q (List.mem_append_left _ hq)
  rw [← hmul_eq] at h1 h2 h3
  rw [hput_ph] at h1
  rw [hX] at h2
  rw [values.generic, pk_wire] at h3
  exact ⟨h1, h2, h3⟩

theorem actualQ1524 (P : Program) (k : Fp) (sq : SqOddContract.SquareOddNC P k)
    (cy cx X Y : Fp) (G : Bool) (origin : BasisState) (s s' : State)
    (v : PointDialogValues layout X Y G origin s.basis)
    (hph : s'.phase = s.phase) (hout : ∀ q, q ∉ layout.point.y → s'.basis q = s.basis q)
    (hy : regValue layout.point.y s'.basis = EntryFuseOdd.oddWord (Y / 2))
    (hx : X - (if G then Y * Y else 0) + (if G then (SquareCarryLoan719BF.K : Fp) else 0) + (if G then k else 0) ≠ 0)
    (m : List Bool) :
    ∃ n, run (secondQ1524 P cy cx) m s' = pullState outer.symm (run (secondStageN layout k cy cx) n s) := by
  obtain ⟨square, hsquare⟩ : ∃ pr : Program, Stair44Square.program k = pr := ⟨_, rfl⟩
  obtain ⟨mul, hmul⟩ : ∃ pr : Program, multiplyQ1524 cx.val = pr := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ pr : Program, SquareCarryLoan719BF.program layout ++ fastConstAdd layout layout.point.x k = pr := ⟨_, rfl⟩
  let Z := X - (if G then Y * Y else 0) + (if G then (SquareCarryLoan719BF.K : Fp) else 0)
  let X' := Z + (if G then k else 0)
  obtain ⟨w, ew⟩ : ∃ z : State, run A [] s = z := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ pr : Program, E1QubitPlacement.tickF layout = pr := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ z : State, run F [] w = z := ⟨_, rfl⟩
  let sm := m.take (measurementCount P)
  let tail := m.drop (measurementCount P)
  let rm := tail.take (measurementCount mul)
  let ym := tail.drop (measurementCount mul)
  obtain ⟨d, hd⟩ : ∃ tp : List Bool, pfx (measurementCount F) [] ++ rm = tp := ⟨_, rfl⟩
  obtain ⟨plainOut, ep⟩ : ∃ z : State, run (FrontierEntry1591Callers.exit (kernelX cx.val) layout) d w = z := ⟨_, rfl⟩
  let flag := G && decide (cx.val < X'.val)
  obtain ⟨oldSq, holdSq⟩ : ∃ pr : Program, squareEntry layout k = pr := ⟨_, rfl⟩
  obtain ⟨oldMul, holdMul⟩ : ∃ pr : Program, restXXN layout cx.val = pr := ⟨_, rfl⟩
  have sqA := SquareCarryLoan719BF.step layout layout_widths layout_nodup X Y G origin
  have add := fastStep_addX layout layout_widths layout_nodup Z Y G origin k
  have vw : PointDialogValues layout X' Y G origin w.basis := by rw [← ew, ← hA]; exact ((sqA.seq add) s [] v).2
  have hp : 0 < X'.val := Nat.pos_of_ne_zero (fun eq => hx ((ZMod.val_eq_zero X').mp eq))
  have core : run oldSq [] s = u := by rw [← holdSq, ← hu, ← hF]; exact stockCut k X Y G origin s w v (hA ▸ ew)
  have realSquare : run square sm s = pullState integerFirst.symm u := by
    rw [← hsquare, ← hu, ← hF]; exact squareCut k X Y G origin s w sm v (hA ▸ ew) X'.val vw.x X'.isLt vw.clean
  have sqo := sq X Y G origin s s' sm v hph hout hy
  obtain ⟨pOut, hpOut⟩ : ∃ z : State, run P sm s' = z := ⟨_, rfl⟩
  rw [hpOut, hsquare] at sqo
  obtain ⟨actual, hactual⟩ : ∃ z : State, run mul rm pOut = z := ⟨_, rfl⟩
  have nw : (pullState outer actual).phase = plainOut.phase ∧
      regValue layout.point.y (pullState outer actual).basis = EntryFuseOdd.oddWord (Y * X' / 2) ∧
      ∀ q, q ∉ layout.point.y → (pullState outer actual).basis q = (put plainOut (pkW layout) flag).basis q := by
    have hpc := productCutQ1524 cx X' Y G origin w (run square sm s) pOut rm vw hp
      (by rw [hF, hu]; exact realSquare) sqo.1 sqo.2.2 sqo.2.1
    dsimp only at hpc
    rwa [hF, hd, ep, hmul, hactual] at hpc
  have o := exitX_correct layout layout_widths layout_nodup cx.val cx.isLt X'.val Y.val X'.isLt hp Y.isLt w d vw.x vw.y vw.clean
  rw [ep] at o
  have oc : regValue layout.dialogPool plainOut.basis = 0 := (regValue_congr _ _ _ (fun q hq =>
    o.2.2.2 q (((E1QubitPlacement.lay layout layout_widths layout_nodup q).2.1 hq).2)
      (((E1QubitPlacement.lay layout layout_widths layout_nodup q).2.1 hq).1))).trans vw.clean
  have oy : regValue layout.point.y plainOut.basis = centerWord ((Y * X') / 2) := by simpa only [ZMod.natCast_zmod_val] using o.2.1
  have stock := rest_pw layout layout_widths layout_nodup k cx X Y G origin s v hx [] rm
  have oldRest : run (restXX layout cx.val) rm (run oldSq [] s) = plainOut := by
    rw [← ep, exit_splitX, ← hd, ← hF, run_pre, hF, hu, core]
  rw [holdSq] at stock
  rw [oldRest] at stock
  rw [holdMul] at stock
  have final := OddOuterBridge.pointSecond_rejoin_odd ((Y * X') / 2) cy plainOut actual ym flag oy oc nw.1 nw.2.1 nw.2.2
  refine ⟨pfx (measurementCount oldSq) [] ++ (pfx (measurementCount oldMul) rm ++ ym), ?_⟩
  change run ((P ++ multiplyQ1524 cx.val) ++ _) m s' = pullState outer.symm (run ((squareEntry layout k ++ restXXN layout cx.val) ++ _) _ s)
  rw [hmul, holdSq, holdMul, tripleRun P mul, chosenRun oldSq oldMul, stock]
  dsimp only [sm, tail, rm, ym] at hpOut hactual final ⊢
  rw [hpOut, hactual]
  exact final

theorem genericQ1524_replay (cx cy X Y : Fp) (G : Bool)
    (s : State) (e : Bool) (hv : PointDialogValues layout X Y G s.basis s.basis)
    (he : e = (if s.basis layout.core.generic then decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false))
    (hg : pkW layout ≠ layout.core.generic)
    (hx1 : X + (if G then -cx else 0) ≠ 0)
    (hx2 : (X + (if G then -cx else 0)) -
      (if G then ((Y + (if G then -cy else 0)) / (X + (if G then -cx else 0))) *
        ((Y + (if G then -cy else 0)) / (X + (if G then -cx else 0))) else 0) +
      (if G then (SquareCarryLoan719BF.K : Fp) else 0) + (if G then ReflectionE1.correction cx else 0) ≠ 0)
    (m : List Bool) :
    ∃ m', run (genericQ1524 sqBStage cx cy) m (pullState outer.symm (put s (pkW layout) e)) =
      pullState outer.symm (run (genericN layout cx cy) m' (put s (pkW layout) e)) := by
  subst e
  obtain ⟨Hm, hHm⟩ : ∃ pr : Program, partQ1524 cx cy = pr := ⟨_, rfl⟩
  obtain ⟨H0, hH0⟩ : ∃ pr : Program, (entryYAll layout (-cy) ++ entryXNew layout (pkW layout) (-cx)) ++ restEntry layout = pr := ⟨_, rfl⟩
  obtain ⟨flag, hflag⟩ : ∃ b : Bool,
      (if s.basis layout.core.generic then decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false) = b := ⟨_, rfl⟩
  rw [hflag]
  obtain ⟨s0, hs0⟩ : ∃ z : State, put s (pkW layout) flag = z := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ z : State, run H0 [] s0 = z := ⟨_, rfl⟩
  obtain ⟨s1', hs1'⟩ : ∃ z : State, run Hm (m.take (measurementCount Hm)) (pullState outer.symm s0) = z := ⟨_, rfl⟩
  have hv0 := entryStageAll_step layout layout_widths layout_nodup X Y (-cx) (-cy) G s.basis hx1 s (padE layout cy cx []) hv
  rw [← (head_pad layout layout_widths layout_nodup cx cy X Y s hv.x hv.y hv.clean hg).run_eq []] at hv0
  rw [hflag, hs0, hH0, hs1] at hv0
  have hv1 := stageQ1524 cx cy X Y G s (m.take (measurementCount Hm)) hv hx1
  dsimp only at hv1
  rw [hflag, hs0, hHm, hs1'] at hv1
  have ag := SqOddContract.agree_of_valuesOdd hv1 hv0
  obtain ⟨n, hn⟩ := actualQ1524 (sqBStage.sqProg (ReflectionE1.correction cx))
    (ReflectionE1.correction cx) (sqBStage.odd_ok _) cy cx _ _ G s.basis s1 s1' hv0.2 ag.1 ag.2.1 ag.2.2 hx2
    (m.drop (measurementCount Hm))
  refine ⟨pfx (measurementCount H0) [] ++ n, ?_⟩
  have structureEq : genericQ1524 sqBStage cx cy = Hm ++ secondQ1524 (sqBStage.sqProg (ReflectionE1.correction cx)) cy cx := by
    rw [← hHm]; simp only [partQ1524, secondQ1524, genericQ1524, List.append_assoc]
  rw [hs0, structureEq, run_append, hs1', genericN, hH0, run_pre, hs1]
  exact hn

private theorem routed_genericQ1524_true (X Y cx cy : Fp) (s : State) (e : Bool)
    (hv : PointDialogValues layout X Y true s.basis s.basis)
    (he : e = (if s.basis layout.core.generic then decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false))
    (hXc : X ≠ cx) (hd : cx - genericX X Y cx cy ≠ 0) (hg : pkW layout ≠ layout.core.generic) (m : List Bool) :
    ∃ m', run (logicalQ1524 cx cy) m (put s (pkW layout) e) = run (genericN layout cx cy) m' (put s (pkW layout) e) := by
  let a := genericSlope X Y cx cy; let d := cx - genericX X Y cx cy
  have hvv := generic_inplace_values X Y cx cy hXc
  have hd4 : (X - cx) - a * a + (SquareCarryLoan719BF.K : Nat) + ReflectionE1.correction cx = d := by
    have e' := hvv.2.1; change (X - cx) - a * a + 3 * cx = d at e'; rw [← e']; unfold ReflectionE1.correction; ring
  obtain ⟨m', hm'⟩ := genericQ1524_replay cx cy X Y true s e hv he hg
    (by simpa only [if_true, ← sub_eq_add_neg] using sub_ne_zero.mpr hXc)
    (by simp only [if_true, ← sub_eq_add_neg]; rw [show (Y - cy) / (X - cx) = a from rfl, hd4]; exact hd) m
  exact ⟨m', MappedCompressed.pullState_perm_injective outer.symm (by rw [logicalQ1524, run_rename _ outer.symm.injective]; exact hm')⟩

private theorem routed_genericQ1524_false (X Y cx cy : Fp) (s : State) (e : Bool)
    (hv : PointDialogValues layout X Y false s.basis s.basis)
    (he : e = (if s.basis layout.core.generic then decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false))
    (hX0 : X ≠ 0) (hg : pkW layout ≠ layout.core.generic) (m : List Bool) :
    ∃ m', run (logicalQ1524 cx cy) m (put s (pkW layout) e) = run (genericN layout cx cy) m' (put s (pkW layout) e) := by
  obtain ⟨m', hm'⟩ := genericQ1524_replay cx cy X Y false s e hv he hg
    (by simpa only [Bool.false_eq_true, if_false, add_zero] using hX0)
    (by simpa only [Bool.false_eq_true, if_false, add_zero, sub_zero] using hX0) m
  exact ⟨m', MappedCompressed.pullState_perm_injective outer.symm (by rw [logicalQ1524, run_rename _ outer.symm.injective]; exact hm')⟩

open Classical in
private theorem routed_blockQ1524_eq {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (b : Bool) (R : Point) (t1 : State) (m2 : regValue layout.point.x t1.basis = codeX R)
    (t1y : regValue layout.point.y t1.basis = pointY R) (m3 : t1.basis layout.point.finite = false)
    (m4 : t1.basis layout.genericSelect = dialogOrdinary b R (.some hc))
    (hE' : t1.basis layout.core.equalNegY = false) (hD : t1.basis layout.doubleSelect = false)
    (hclean : regValue layout.dialogPool t1.basis = 0) (m : List Bool) :
    ∃ m', run (blockQ1524 cx cy) m (put t1 (pkW layout) (dialogOrdinary b R (.some hc) && decide ((triOf (.some hc)).A < codeX R))) =
      run (renameProgram (rho layout) (genericN layout cx cy)) m'
        (put t1 (pkW layout) (dialogOrdinary b R (.some hc) && decide ((triOf (.some hc)).A < codeX R))) := by
  have hC : (.some hc : Point) ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hc
  have hgen : pkW layout ≠ layout.core.generic := pk_flag _ (by simp [ControlledPointLayout.inPlaceFlags])
  have wrap : ∀ (X Y : Fp), X.val = codeX R → Y.val = pointY R →
      (PointDialogValues layout X Y (dialogOrdinary b R (.some hc)) (pullState (rho layout) t1).basis (pullState (rho layout) t1).basis →
        ∃ m', run (logicalQ1524 cx cy) m (put (pullState (rho layout) t1) (pkW layout)
            (if dialogOrdinary b R (.some hc) then decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false)) =
          run (genericN layout cx cy) m' (put (pullState (rho layout) t1) (pkW layout)
            (if dialogOrdinary b R (.some hc) then decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false))) →
      ∃ m', run (blockQ1524 cx cy) m (put t1 (pkW layout) (dialogOrdinary b R (.some hc) && decide ((triOf (.some hc)).A < codeX R))) =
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
      exact routed_genericQ1524_true x y cx cy _ _ hv (by rw [hv.generic, hG]) den.1 den.2 hgen m
  · have hG' : dialogOrdinary b R (.some hc) = false := by simpa using hG
    cases R with
    | zero =>
      apply wrap (FiniteFlagInterval.sentinel : Fp) 0 FiniteFlagInterval.sentinel_val rfl
      intro hv; rw [hG'] at hv
      exact routed_genericQ1524_false _ 0 cx cy _ _ hv (by rw [hv.generic, hG']) FiniteFlagInterval.sentinel_ne_zero hgen m
    | @some x y hr =>
      apply wrap x y rfl rfl; intro hv; rw [hG'] at hv
      exact routed_genericQ1524_false x y cx cy _ _ hv (by rw [hv.generic, hG']) (curve_x_ne_zero hr) hgen m

open Classical in
private theorem routed_formatQ1524 {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (b : Bool) (R : Point) (s : State) (m : List Bool)
    (hx : regValue layout.point.x s.basis = formatX (.some hc) b (dialogOrdinary b R (.some hc)) R)
    (hy : regValue layout.point.y s.basis = AboveFieldTagDevelop.formatY (.some hc) b (dialogOrdinary b R (.some hc)) R)
    (hf : s.basis layout.point.finite = false) (hg : s.basis layout.genericSelect = dialogOrdinary b R (.some hc))
    (he : s.basis layout.core.equalNegY = false) (hd : s.basis layout.doubleSelect = false)
    (hz : ∀ q ∈ layout.dialogPool, q ≠ pkW layout → s.basis q = false)
    (hpk : s.basis (pkW layout) = (dialogOrdinary b R (.some hc) && decide ((triOf (.some hc)).A < ControlSentinelDevelop.ordinaryX R))) :
    let G := dialogOrdinary b R (.some hc)
    let O := if G then R + .some hc else R
    let t := run (blockQ1524 cx cy) m s
    t.phase = s.phase ∧ regValue layout.point.x t.basis = formatX (.some hc) b G O ∧
      regValue layout.point.y t.basis = AboveFieldTagDevelop.formatY (.some hc) b G O ∧ t.basis (pkW layout) = vB hc b R ∧
      ∀ q, q ∉ layout.point.x ++ layout.point.y → q ≠ pkW layout → t.basis q = s.basis q := by
  dsimp only
  obtain ⟨tOut, htOut⟩ : ∃ z : State, run (blockQ1524 cx cy) m s = z := ⟨_, rfl⟩
  rw [htOut]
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
    obtain ⟨m', eq⟩ := routed_genericQ1524_false X Y cx cy (pullState (rho layout) s) false ⟨pv.1, pv.2.1, pv.2.2.1, pv.2.2.2, fun _ _ => rfl⟩
      (by rw [pv.2.2.1]; rfl) (formatX_fp_ne_zero (.some hc) b false R) hgen m
    have hid : tOut = s := by
      rw [← htOut]
      have lifted := rename_put_eqD (rho layout) rho_injective (pkW layout) rho_pk _ _ s false m m' eq
      rw [hput] at lifted; rw [blockQ1524, lifted]
      exact GenericFalseDevelop.mapped_false X Y cx cy s m' (by simpa only [hXv, hG] using hx) (by simpa only [hYv, hG] using hy) hf (hg.trans hG) he hd hclean (formatX_fp_ne_zero (.some hc) b false R)
    rw [hid]
    rw [hG] at hx hy
    refine ⟨rfl, ?_, ?_, ?_, fun _ _ _ => rfl⟩
    · simpa only [Bool.false_eq_true, if_false] using hx
    · simpa only [Bool.false_eq_true, if_false] using hy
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
    obtain ⟨m', eq⟩ := routed_blockQ1524_eq hc b R a ax ay af ag ae ad az m
    rw [restore, htOut] at eq
    have h := generic_point_run hc b R a m' ax ay af ag ae ad az
    dsimp only at h; rw [eq]; rw [restore] at h
    have h' : (run (renameProgram (rho layout) (genericN layout cx cy)) m' s).phase = s.phase ∧
        regValue layout.point.x (run (renameProgram (rho layout) (genericN layout cx cy)) m' s).basis = codeX (if dialogOrdinary b R (.some hc) then R + .some hc else R) ∧
        regValue layout.point.y (run (renameProgram (rho layout) (genericN layout cx cy)) m' s).basis = pointY (if dialogOrdinary b R (.some hc) then R + .some hc else R) ∧
        (run (renameProgram (rho layout) (genericN layout cx cy)) m' s).basis (pkW layout) = vB hc b R ∧
        ∀ q, q ∉ layout.point.x ++ layout.point.y → q ≠ pkW layout → (run (renameProgram (rho layout) (genericN layout cx cy)) m' s).basis q = s.basis q :=
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun q hq hp => (h.2.2.2.2 q hq hp).trans (by simp [a, put, writeBit, hp])⟩
    simpa [hG, formatX, AboveFieldTagDevelop.formatY, codeX_ordinary] using h'

open Classical in
theorem routed_finiteQ1524 {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy)
    (b : Bool) (R : Point) (s : State) (fresh : List Bool) (hs : encodes b R s.basis) :
    ∃ old, run (wrapperQ1524 (.some hc) cx cy) fresh s = run (AboveFieldPointDevelop.wrapperBorrow (.some hc) cx cy) old s := by
  let C : Point := .some hc
  let U : Equiv.Perm Wire := Wrapper5.U layout
  have midReplay : ∀ st, ControlPointEncodingDevelop.Staged C R b st → ∀ tape,
      ∃ old, run (middleQ1524 C cx cy) tape st = run (AboveFieldPointDevelop.middle C cx cy) old st := by
    intro st hv tape
    have eqH : middleQ1524 C cx cy = (AboveFieldPointDevelop.encode C ++ AboveFieldPointDevelop.eraseB) ++
        (borrowQ1524 cx cy ++ (AboveFieldPointDevelop.loadB ++ AboveFieldPointDevelop.decode C)) := by simp only [middleQ1524, List.append_assoc]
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
    have ht := routed_formatQ1524 hc b R u b' ux uy uf ug ue ud upool upk
    dsimp only at gt ht
    obtain ⟨bOut, hbOut⟩ : ∃ z : State, run (blockQ1524 cx cy) b' u = z := ⟨_, rfl⟩
    obtain ⟨gOut, hgOut⟩ : ∃ z : State, run (ControlPointEncodingDevelop.genericBlock cx cy) b' u = z := ⟨_, rfl⟩
    rw [hbOut] at ht
    rw [hgOut] at gt
    have gd : gOut.basis layout.doubleSelect = false :=
      (gt.2.2.2.2 _ ControlPointEncodingDevelop.double_off_xy ControlPointEncodingDevelop.double_off_pk).trans ud
    have hd' : bOut.basis layout.doubleSelect = false :=
      (ht.2.2.2.2 _ ControlPointEncodingDevelop.double_off_xy ControlPointEncodingDevelop.double_off_pk).trans ud
    rw [ControlPointEncodingDevelop.borrowGeneric_run cx cy u b' ub ud (hgOut ▸ gd), hgOut]
    have hsw : run (borrowQ1524 cx cy) b' u = bOut := by
      let perm := Equiv.swap layout.doubleSelect layout.control
      have pre : pullState perm u = u := FieldFrameOB5.pull_swap_zero _ _ u ud ub
      have postC := (ht.2.2.2.2 _ ControlPointEncodingDevelop.control_off_xy (by decide +kernel)).trans ub
      have post := FieldFrameOB5.pull_swap_zero _ _ _ hd' postC
      apply MappedCompressed.pullState_perm_injective perm
      rw [borrowQ1524, run_rename _ perm.injective, pre, hbOut]; exact post.symm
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
      ∃ old, run (finiteLogQ1524 C cx cy) tape t = run (AboveFieldPointDevelop.finiteBorrow C cx cy) old t := fun t ht tape => by
    have hi := StairCallerMiddle.boundary_of_encodes b R t ht
    simpa only [finiteLogQ1524, AboveFieldPointDevelop.finiteBorrow, List.append_assoc] using
      (AboveFieldPointDevelop.LT11Final.append_replayD (FlagTop.stageNew layout C (pkW layout))
        (middleQ1524 C cx cy) (AboveFieldPointDevelop.middle C cx cy) (ControlPointEncodingDevelop.borrowOut C)
        (fun st => ControlPointEncodingDevelop.Staged C R b st) midReplay t tape
        (fun prefixTape => ControlPointEncodingDevelop.stage_values hc b R t prefixTape hi))
  have pulled_eq : pullState U s = s :=
    FieldFrameOB5.pull_swap_zero _ _ s (hs.2.2 _ (by decide +kernel)) (hs.2.2 _ (by decide +kernel))
  obtain ⟨old, outerEq⟩ := AboveFieldPointDevelop.LT11Final.rename_replayD U
    (finiteLogQ1524 C cx cy) (AboveFieldPointDevelop.finiteBorrow C cx cy) (fun t => encodes b R t.basis)
    finiteReplay s (by rw [pulled_eq]; exact hs) fresh
  exact ⟨old, outerEq⟩

theorem semanticQ1524B (C : Point) (b : Bool) (R : Point) :
    Triple (encodes b R) (programQ1524 sqBStage C) (encodes b (if b then R + C else R)) := by
  intro s fresh hs
  cases C with
  | zero => exact AboveFieldPointDevelop.program_correct_Q .zero b R s fresh hs
  | @some cx cy hc =>
    let C : Point := .some hc
    obtain ⟨old, eq⟩ := routed_finiteQ1524 hc b R s fresh hs
    have spec := AboveFieldPointDevelop.program_correct_Q C b R s old hs
    have hplaced : Stair44PointMap.encode (wrapperQ1524 C cx cy) =
        renameProgram (Wrapper5.U layout) (finiteQ1524 sqBStage C cx cy) := by
      have hbor : Stair44PointMap.encode (borrowQ1524 cx cy) = borrowGenericQ1524 sqBStage cx cy := by
        unfold borrowQ1524 blockQ1524 logicalQ1524
        rw [ECDSAAdd.Entrant.Window45Dialog.placed (Equiv.swap layout.doubleSelect layout.control) (Equiv.swap _ _).injective (by decide +kernel),
            ECDSAAdd.Entrant.Window45Dialog.placed (rho layout) rho_injective (by decide +kernel)]
        have undo (P : Program) : Stair44PointMap.encode (renameProgram outer.symm P) = P := by
          rw [Stair44PointMap.encode, renameProgram_comp]
          have idMap : (outer : Wire → Wire) ∘ outer.symm = id := funext outer.apply_symm_apply
          rw [idMap]; exact StairField2V3Win.renameProgram_id' P
        rw [undo]; rfl
      dsimp only [wrapperQ1524]
      rw [ECDSAAdd.Entrant.Window45Dialog.placed (Wrapper5.U layout) (Wrapper5.U _).injective (by decide +kernel)]
      congr 1
      simp only [finiteLogQ1524, middleQ1524, finiteQ1524, ECDSAAdd.Entrant.Window45Dialog.app, hbor, List.append_assoc]
    have same := run_rename outer outer.injective (wrapperQ1524 C cx cy) fresh s
    rw [ECDSAAdd.Entrant.Window45Dialog.outerClean hs, eq] at same
    change pullState outer (run (Stair44PointMap.encode (wrapperQ1524 C cx cy)) fresh s) = _ at same
    rw [hplaced] at same
    have strong := MappedCompressed.pullState_perm_injective outer
      (same.trans (ECDSAAdd.Entrant.Window45Dialog.outerClean spec.2).symm)
    exact strong ▸ spec

/-! ## 3. Complete `boundsQ1524B72` & Final `certificateQ1524B` -/

omit kernels

/-- Exact Wave 3 Stage 2 `SqB` bounds (`Q = 1,524`, `T ≤ 2,024,902`, `M ≤ 1,462,946`, `S ≤ 72,000,000`):
    **`Q × T = 3,085,950,648`** (`-3,814,890 Q × T` below promoted Wave 2A #1 `3,089,765,538`).
    The Toffoli bound counts the normalized entry: one repeated-control `CCX` of the square becomes a `CX`. -/
def boundsQ1524B72 : Challenge.Bounds := ⟨2024902, 1462946, 1524, 72000000⟩

private theorem programQ1524B_pieceOK (C : Point) :
    PieceOK holes62 id (programQ1524 sqBStage C) := by
  cases C with
  | zero => exact pieceOK_nil holes62 id
  | @some cx cy hc =>
    have hgen : PieceOK holes62 UG (genericQ1524 sqBStage cx cy) :=
      (((((entryY_1524 (-cy)).append (entryX1524_pieceOK (-cx))).append W3_ContractsA.div_pieceOK).append
        (sqBStage.piece_ok (ReflectionE1.correction cx))).append (W3_ContractsA.mul_pieceOK cx.val)).append
        (exitY_1524 cy)
    have hfin : PieceOK holes62 StairSiteAvoidance.U (finiteQ1524 sqBStage (.some hc) cx cy) :=
      ((initial_1524 hc).append (ok_generic hgen)).append (finalPart_1524 hc)
    exact ok_wrapper hfin

private theorem entryQ1524B_qubits_le (C : Point) :
    Challenge.qubits (entryQ1524 sqBStage C) ≤ 1524 := by
  change Challenge.qubits (normalizeProgram (programQ1524 sqBStage C)) ≤ 1524
  rw [Baselines.normalize_qubits]
  exact qubits_le_1524 (programQ1524B_pieceOK C)

private theorem entryQ1524B_physical (C : Point) :
    ∀ i ∈ entryQ1524 sqBStage C, Challenge.instructionValid i := by
  have hGP : GatePhysical (programQ1524 sqBStage C) := by
    cases C with
    | zero => unfold programQ1524 GatePhysical; exact fun _ h => nomatch h
    | @some cx cy hc =>
      let C' : Point := .some hc
      have m := AboveFieldPointDevelop.middle_physical C' cx cy
      simp only [AboveFieldPointDevelop.middle, gatePhysical_append] at m
      have hgenP : GatePhysical (genericQ1524 sqBStage cx cy) := by
        simp only [genericQ1524, gatePhysical_append]
        exact ⟨⟨⟨⟨⟨gatePhysical_rename _ Stair44PointMap.duringY.injective _
              (EntryFuseOdd.entryYAllOdd_physical layout layout_widths layout_nodup (-cy)),
            entryX1524_physical (-cx)
              (FlagTop.entryXNew_physical layout layout_widths layout_nodup (FlagEntry.pkW layout) (-cx)
                (FlagEntry.pk_ne_flag layout layout_widths layout_nodup))⟩, W3_ContractsA.div_physical⟩,
          sqBStage.phys (ReflectionE1.correction cx)⟩, W3_ContractsA.mul_physical cx.val⟩,
          gatePhysical_rename _ Stair44PointMap.duringY.injective _
            (EntryFuseOdd.exitYAllOdd_physical layout layout_widths layout_nodup cy)⟩
      apply gatePhysical_rename _ (Wrapper5.U layout).injective
      simp only [finiteQ1524, gatePhysical_append]
      refine ⟨⟨gatePhysical_rename _ Stair44PointMap.outer.injective _ ?_, ?_⟩,
        gatePhysical_rename _ Stair44PointMap.outer.injective _ ?_⟩
      · simp only [gatePhysical_append]
        exact ⟨⟨FlagTop.stageNew_physical hc, m.1.1.1.1⟩, m.1.1.1.2⟩
      · exact gatePhysical_rename _ (Equiv.swap _ _).injective _
          (gatePhysical_rename _ FlagTop.rho_injective _ hgenP)
      · simp only [gatePhysical_append]
        exact ⟨⟨m.1.2, m.2⟩, ControlPointEncodingDevelop.borrowOut_physical hc⟩
  exact Baselines.normalize_physical (programQ1524 sqBStage C) (by unfold GatePhysical at hGP; exact hGP)

private theorem entryQ1524B_tm_le (C : Point) :
    toffoliCount (entryQ1524 sqBStage C) ≤ 2024902 ∧
    measurementCount (entryQ1524 sqBStage C) ≤ 1462946 := by
  have h0 := StairPacket.WindowParityCaller.metricsNC C
  cases C with
  | zero =>
    change toffoliCount (normalizeProgram []) ≤ _ ∧ measurementCount (normalizeProgram []) ≤ _
    exact ⟨le_trans (Baselines.normalize_toffoli []) (by unfold toffoliCount; decide),
      by rw [Baselines.normalize_measurements]; unfold measurementCount; decide⟩
  | @some cx cy hc =>
    change toffoliCount (normalizeProgram (programQ1524 sqBStage (.some hc))) ≤ 2024902 ∧
      measurementCount (normalizeProgram (programQ1524 sqBStage (.some hc))) ≤ 1462946
    have hne := Baselines.normalize_toffoli_exact (programQ1524 sqBStage (.some hc))
    have hnm := Baselines.normalize_measurements (programQ1524 sqBStage (.some hc))
    have hsq := sqBStage.counts (ReflectionE1.correction cx)
    have hdm := W3_ContractsA.div_mul_counts cx.val
    have hex := entryX1524_counts (-cx)
    have hT0 := h0.1
    have hM0 := h0.2.1
    -- The square's `CCX G0 G0 _` survives every rename, so normalization removes one Toffoli.
    have hrc : 1 ≤ Baselines.repeatedControls (programQ1524 sqBStage (.some hc)) := by
      have s := W3_SquareB.squareQ1524B_rc (ReflectionE1.correction cx)
      have hg : 1 ≤ Baselines.repeatedControls (genericQ1524 sqBStage cx cy) := by
        simp only [genericQ1524, SquareOdd.rc_append]
        dsimp only [sqBStage]
        omega
      have hb : 1 ≤ Baselines.repeatedControls (borrowGenericQ1524 sqBStage cx cy) :=
        hg.trans ((SquareOdd.rc_rename _ _).trans (SquareOdd.rc_rename _ _))
      have hf : 1 ≤ Baselines.repeatedControls (finiteQ1524 sqBStage (.some hc) cx cy) := by
        simp only [finiteQ1524, SquareOdd.rc_append]
        omega
      exact hf.trans (SquareOdd.rc_rename _ _)
    have hT : toffoliCount (programQ1524 sqBStage (.some hc)) ≤ 2024903 := by
      simp only [programQ1524, finiteQ1524, borrowGenericQ1524, genericQ1524,
        StairPacket.WindowParityCaller.programNC, StairPacket.WindowParityCaller.finiteNC,
        StairPacket.WindowParityCaller.borrowGenericNC, StairPacket.WindowParityCaller.genericNC,
        toffoliCount_append, (renameProgram_counts _ _).1, hex.1] at hT0 ⊢
      dsimp only [sqBStage] at hsq ⊢
      omega
    rw [hnm]
    refine ⟨by omega, ?_⟩
    · simp only [programQ1524, finiteQ1524, borrowGenericQ1524, genericQ1524,
        StairPacket.WindowParityCaller.programNC, StairPacket.WindowParityCaller.finiteNC,
        StairPacket.WindowParityCaller.borrowGenericNC, StairPacket.WindowParityCaller.genericNC,
        measurementCount_append, (renameProgram_counts _ _).2, hex.2.1] at hM0 ⊢
      dsimp only [sqBStage] at hsq ⊢
      omega

private theorem entryQ1524B_slots_le (C : Point) :
    Challenge.gateSlots (entryQ1524 sqBStage C) ≤ 72000000 := by
  change Challenge.gateSlots (normalizeProgram (programQ1524 sqBStage C)) ≤ 72000000
  rw [Baselines.normalize_slots]
  cases C with
  | zero => change Challenge.gateSlots [] ≤ 72000000; unfold Challenge.gateSlots; decide
  | @some cx cy hc =>
    have hsq := (sqBStage.counts (ReflectionE1.correction cx)).2.2
    have hL0 : StairSquareContract.L0 = layout := rfl
    rw [hL0] at hsq
    have hdm := (W3_ContractsA.div_mul_counts cx.val).2.2
    have hex := (entryX1524_counts (-cx)).2.2
    rw [Stair44PointMap.switchX, Baselines.rename_gateSlots] at hex
    have hy := OddOuterBridge.outerY_slots_delta cy
    have hA161 := AboveFieldPointDevelop.program_slots_Q (.some hc)
    have hdE := Stair44Resources.divide_eq Stair44Resources.slots
    have hdX := Stair44Resources.multiply_eq Stair44Resources.slots cx.val
    have hde : Challenge.gateSlots Stair44Outer.divide ≤
        Challenge.gateSlots (ParityStageBothInverse23.restEntry layout) +
          StairSlotsPlan.v3Plan.entryDelta StairSlotsPlan.v3Costs StairSlotsPlan.v3Boundary1806 := by
      change Challenge.gateSlots Stair44Outer.divide =
        Challenge.gateSlots (StairConcreteAssembly.hostedEntryRest layout) at hdE
      rw [hdE]
      exact StairSlotsPlan.entryRestOf_slots_le checkpointPrimitives hostPlan _ _
        StairSlotsPlan.v3WalkFacts (StairSlotsPlan.v3GroupFacts _)
        (StairSlotsPlan.v3BoundaryFacts _) layout
    have hdx : Challenge.gateSlots (Stair44Outer.multiply cx.val) ≤
        Challenge.gateSlots (ParityXExitInverse23Kernel.restXXN layout cx.val) +
          StairSlotsPlan.v3Plan.exitDelta StairSlotsPlan.v3Costs StairSlotsPlan.v3Boundary1806 := by
      change Challenge.gateSlots (Stair44Outer.multiply cx.val) =
        Challenge.gateSlots (StairConcreteAssembly.hostedExitRest layout cx.val) at hdX
      rw [hdX]
      exact StairSlotsPlan.exitRestOf_slots_le checkpointPrimitives hostPlan _ _
        StairSlotsPlan.v3WalkFacts (StairSlotsPlan.v3GroupFacts _)
        (StairSlotsPlan.v3BoundaryFacts _) layout cx.val
    have hsum : StairSlotsPlan.v3Plan.entryDelta StairSlotsPlan.v3Costs StairSlotsPlan.v3Boundary1806 +
        StairSlotsPlan.v3Plan.exitDelta StairSlotsPlan.v3Costs StairSlotsPlan.v3Boundary1806 = 335174 :=
      StairSlotsPlan.v3_slotDelta_1806
    dsimp only [sqBStage] at hsq ⊢
    simp only [programQ1524, finiteQ1524, borrowGenericQ1524, genericQ1524,
      AboveFieldPointDevelop.programQ, AboveFieldPointDevelop.wrapperBorrow,
      AboveFieldPointDevelop.finiteBorrow, AboveFieldPointDevelop.middle,
      ControlPointEncodingDevelop.borrowGeneric, ControlPointEncodingDevelop.genericBlock,
      FlagExit.genericN, FlagExit.secondStageN,
      Stair44PointMap.encode, Stair44PointMap.encodeY, Stair44PointMap.switchX,
      Challenge.gateSlots_append, Baselines.rename_gateSlots, hex] at hA161 hy ⊢
    omega

include kernels

theorem certificateQ1524B : Challenge.Certificate (entryQ1524 sqBStage) boundsQ1524B72 where
  correct C b R := (Baselines.normalize_triple _ _ _).mpr (semanticQ1524B C b R)
  physical C := entryQ1524B_physical C
  toffoli_le C := (entryQ1524B_tm_le C).1
  measurements_le C := (entryQ1524B_tm_le C).2
  qubits_le C := entryQ1524B_qubits_le C
  gateSlots_le C := entryQ1524B_slots_le C




end ECDSAAdd.Entrant.W3_ContractsC
end
end

section
-- Wave3Certificate
namespace ECDSAAdd.Entrant
open W3_Assembly W3_ContractsB3 W3_ContractsC

private instance checkedKernels : RequiredKernels where
  division := actualDivisionKernel
  multiplication := actualMultiplicationKernel

def entry : Challenge.Entry := entryQ1524 sqBStage
def bounds : Challenge.Bounds := boundsQ1524B72
theorem certificate : Challenge.Certificate entry bounds := certificateQ1524B


end ECDSAAdd.Entrant
end
-- build 1
-- build 2
-- build 2
-- build 3
